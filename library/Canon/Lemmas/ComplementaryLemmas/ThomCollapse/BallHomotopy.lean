import Canon.Lemmas.ComplementaryLemmas.ThomCollapse.BallCollapse
import Canon.Lemmas.Topology.SuspensionHomotopy

/-!
# The collapse onto one ball is homotopic to the identity

Over each point of a space let there be one ball in Euclidean space, which varies continuously.  The
collapse onto these balls is a map of the iterated suspension to itself.  It is homotopic to the
identity: the balls grow until they fill the whole Euclidean space, while their centres move to the
origin.

## Main results

* `ComplementaryLemmas.homotopic_id_of_ball_collapse`: the collapse onto one ball in each fibre is
  homotopic to the identity.
-/

universe u

open CategoryTheory Set Filter Topology
open scoped unitInterval
open PointedTopCat (iteratedSuspension)
open FurtherProofs.ReflectionComparison (cubeSuspend cubeSuspend_eq_pt exists_cubeSuspend_eq
  surjective_cubeSuspend)

namespace ComplementaryLemmas

namespace ThomCollapse

variable {N : ℕ}

/-- Only the boundary of the cube and the base point go to the base point of the suspension. -/
theorem cubeSuspend_eq_pt_iff {X : PointedTopCat.{u}} (k : ℕ) (s : Fin k → I) (x : X.right) :
    cubeSuspend X k (s, x) = ((iteratedSuspension k).obj X).pt ↔
      s ∈ Cube.boundary (Fin k) ∨ x = X.pt := by
  refine ⟨fun h => ?_, cubeSuspend_eq_pt k s x⟩
  induction k with
  | zero => exact Or.inr h
  | succ k ih =>
    rcases (PointedTopCat.suspension_mk_eq_pt_iff _ _).1 h with h | h
    · exact (ih _ h).imp (fun ⟨i, hi⟩ => ⟨i.succ, hi⟩) id
    · exact Or.inl ⟨0, h⟩

/-- Off the boundary of the cube and the base point, points of the suspension have well-defined
coordinates. -/
theorem eq_of_cubeSuspend_eq {X : PointedTopCat.{u}} (k : ℕ) {s s' : Fin k → I} {x x' : X.right}
    (hs : s ∉ Cube.boundary (Fin k)) (hx : x ≠ X.pt)
    (h : cubeSuspend X k (s, x) = cubeSuspend X k (s', x')) : s = s' ∧ x = x' := by
  induction k with
  | zero => exact ⟨Subsingleton.elim _ _, h⟩
  | succ k ih =>
    rcases (PointedTopCat.suspension_mk_eq_mk_iff _ _ _).1 h with h | h
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      obtain ⟨h3, h4⟩ := ih (fun ⟨i, hi⟩ => hs ⟨i.succ, hi⟩) h1
      exact ⟨funext (Fin.cases h2 (congrFun h3)), h4⟩
    · rcases h.1 with h | h
      · exact ((cubeSuspend_eq_pt_iff k _ x).1 h).elim (fun ⟨i, hi⟩ => (hs ⟨i.succ, hi⟩).elim)
          fun h => (hx h).elim
      · exact (hs ⟨0, h⟩).elim

/-- The coordinates in Euclidean space of a point of the cube. -/
noncomputable def ofCube (s : Fin N → I) : EuclideanSpace ℝ (Fin N) :=
  (isOpenEmbedding_toCube.toOpenPartialHomeomorph toCube).symm s

theorem ofCube_toCube (z : EuclideanSpace ℝ (Fin N)) : ofCube (toCube z) = z :=
  (isOpenEmbedding_toCube.toOpenPartialHomeomorph toCube).left_inv (mem_univ z)

theorem continuousOn_ofCube : ContinuousOn (ofCube (N := N)) (range toCube) := by
  have h := (isOpenEmbedding_toCube (N := N).toOpenPartialHomeomorph toCube).continuousOn_symm
  rwa [IsOpenEmbedding.toOpenPartialHomeomorph_target] at h

/-- The square of the radius of the ball at time `t`, minus that of the distance to its centre,
scaled so that it makes sense at time zero, where the ball is the whole space. -/
noncomputable def gap (r : ℝ) (t : I) (z c : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (1 - t) + t * (r ^ 2 - ‖z - (t : ℝ) • c‖ ^ 2)

/-- The map which stretches the ball at time `t` to the whole space. -/
noncomputable def stretch (r : ℝ) (t : I) (z c : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  (√(gap r t z c))⁻¹ • (z - (t : ℝ) • c)

theorem norm_sub_sq_eq {r : ℝ} {t : I} {z c : EuclideanSpace ℝ (Fin N)} (h : 0 < gap r t z c) :
    ‖z - (t : ℝ) • c‖ ^ 2 = gap r t z c * ‖stretch r t z c‖ ^ 2 := by
  rw [stretch, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt h.le, mul_inv_cancel_left₀ h.ne']

/-- Where the stretched vector is not long, the gap is not small and the vector itself is not
long. -/
theorem le_gap_of_norm_stretch_le {r : ℝ} (hr : 0 < r) {t : I} {z c : EuclideanSpace ℝ (Fin N)}
    (h : 0 < gap r t z c) {R : ℝ} (hR : ‖stretch r t z c‖ ≤ R) :
    min 1 (r ^ 2) / (1 + R ^ 2) ≤ gap r t z c ∧ ‖z‖ ≤ R * (1 + r) + ‖c‖ := by
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have ha := norm_sub_sq_eq h
  have hR2 : ‖stretch r t z c‖ ^ 2 ≤ R ^ 2 := by gcongr
  have haR : ‖z - (t : ℝ) • c‖ ^ 2 ≤ gap r t z c * R ^ 2 := by
    rw [ha]
    gcongr
  have hgap : gap r t z c = (1 - t) + t * r ^ 2 - t * ‖z - (t : ℝ) • c‖ ^ 2 := by
    rw [gap]
    ring
  have hm : min 1 (r ^ 2) ≤ (1 - t) + t * r ^ 2 := by
    have h1 : (1 - (t : ℝ)) * min 1 (r ^ 2) ≤ (1 - t) * 1 :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)
    have h2 : (t : ℝ) * min 1 (r ^ 2) ≤ t * r ^ 2 :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
    linarith
  have hta : (t : ℝ) * ‖z - (t : ℝ) • c‖ ^ 2 ≤ ‖z - (t : ℝ) • c‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) ht1
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · have hle : gap r t z c ≤ (1 + r) ^ 2 := by
      have h1 : (t : ℝ) * r ^ 2 ≤ r ^ 2 := mul_le_of_le_one_left (sq_nonneg _) ht1
      have h2 : 0 ≤ (t : ℝ) * ‖z - (t : ℝ) • c‖ ^ 2 := by positivity
      nlinarith
    have h3 : ‖z - (t : ℝ) • c‖ ^ 2 ≤ (R * (1 + r)) ^ 2 := by
      refine haR.trans ?_
      rw [mul_pow, mul_comm]
      gcongr
    have h4 : ‖z - (t : ℝ) • c‖ ≤ R * (1 + r) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      exact h3
    have h5 : ‖(t : ℝ) • c‖ ≤ ‖c‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
      exact mul_le_of_le_one_left (norm_nonneg _) ht1
    calc ‖z‖ = ‖(z - (t : ℝ) • c) + (t : ℝ) • c‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - (t : ℝ) • c‖ + ‖(t : ℝ) • c‖ := norm_add_le _ _
      _ ≤ R * (1 + r) + ‖c‖ := add_le_add h4 h5

theorem gap_zero (r : ℝ) (z c : EuclideanSpace ℝ (Fin N)) : gap r 0 z c = 1 := by
  simp [gap]

theorem stretch_zero (r : ℝ) (z c : EuclideanSpace ℝ (Fin N)) : stretch r 0 z c = z := by
  simp [stretch, gap_zero]

theorem gap_one (r : ℝ) (z c : EuclideanSpace ℝ (Fin N)) :
    gap r 1 z c = r ^ 2 - ‖z - c‖ ^ 2 := by
  simp [gap]

theorem gap_one_pos_iff {r : ℝ} (hr : 0 < r) (z c : EuclideanSpace ℝ (Fin N)) :
    0 < gap r 1 z c ↔ z ∈ Metric.ball c r := by
  rw [gap_one, sub_pos, sq_lt_sq₀ (norm_nonneg _) hr.le, Metric.mem_ball, dist_eq_norm]

/-- At time one the ball is stretched as by `univBall`. -/
theorem univBall_stretch_one {r : ℝ} (hr : 0 < r) {z c : EuclideanSpace ℝ (Fin N)}
    (h : 0 < gap r 1 z c) : OpenPartialHomeomorph.univBall c r (stretch r 1 z c) = z := by
  have h1 : 1 + ‖stretch r 1 z c‖ ^ 2 = r ^ 2 / gap r 1 z c := by
    have h2 := norm_sub_sq_eq h
    rw [eq_div_iff h.ne', add_mul, one_mul, mul_comm (_ ^ 2), ← h2]
    simp [gap_one]
  rw [univBall_apply c hr, OpenPartialHomeomorph.univUnitBall_apply, h1,
    Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le, stretch, smul_smul, smul_smul]
  have h3 : r * (r / √(gap r 1 z c))⁻¹ * (√(gap r 1 z c))⁻¹ = 1 := by
    have := (Real.sqrt_pos.2 h).ne'
    field_simp
  rw [h3]
  simp

variable {X : PointedTopCat.{u}} {Q : Type*} {π : Q → X.right}
  {c : Q → EuclideanSpace ℝ (Fin N)} {r : ℝ}

open Classical in
/-- The collapse onto the balls at time `t`. -/
noncomputable def grow (π : Q → X.right) (c : Q → EuclideanSpace ℝ (Fin N)) (r : ℝ)
    (p : (I × (Fin N → I)) × Q) : ((iteratedSuspension N).obj X).right :=
  if p.1.2 ∈ range toCube ∧ 0 < gap r p.1.1 (ofCube p.1.2) (c p.2) then
    cubeSuspend X N (toCube (stretch r p.1.1 (ofCube p.1.2) (c p.2)), π p.2)
  else PointedTopCat.pt _

theorem grow_eq_pt {p : (I × (Fin N → I)) × Q}
    (h : p.1.2 ∈ Cube.boundary (Fin N) ∨ π p.2 = X.pt) :
    grow π c r p = PointedTopCat.pt _ := by
  unfold grow
  split_ifs with h'
  · have h1 := h'.1
    rw [range_toCube] at h1
    exact cubeSuspend_eq_pt N _ _ (Or.inr (h.resolve_left h1))
  · rfl

/-- At time zero the collapse does nothing. -/
theorem grow_zero (s : Fin N → I) (q : Q) :
    grow π c r ((0, s), q) = cubeSuspend X N (s, π q) := by
  by_cases hs : s ∈ Cube.boundary (Fin N)
  · rw [grow_eq_pt (Or.inl hs), cubeSuspend_eq_pt N _ _ (Or.inl hs)]
  · have h : s ∈ range toCube := by rwa [range_toCube]
    refine (if_pos ⟨h, by rw [gap_zero]; exact one_pos⟩).trans ?_
    obtain ⟨z, rfl⟩ := h
    change cubeSuspend X N (toCube (stretch r 0 (ofCube (toCube z)) (c q)), π q) = _
    rw [stretch_zero, ofCube_toCube]

theorem continuousOn_gap [TopologicalSpace Q] (hc : Continuous c) :
    ContinuousOn (fun p : (I × (Fin N → I)) × Q => gap r p.1.1 (ofCube p.1.2) (c p.2))
      {p | p.1.2 ∈ range toCube} := by
  have h1 : ContinuousOn (fun p : (I × (Fin N → I)) × Q => ofCube p.1.2)
      {p | p.1.2 ∈ range toCube} :=
    continuousOn_ofCube.comp (by fun_prop) fun p hp => hp
  have h2 : Continuous fun p : (I × (Fin N → I)) × Q => c p.2 := hc.comp continuous_snd
  unfold gap
  fun_prop

theorem continuousOn_stretch [TopologicalSpace Q] (hc : Continuous c) :
    ContinuousOn (fun p : (I × (Fin N → I)) × Q => stretch r p.1.1 (ofCube p.1.2) (c p.2))
      {p | p.1.2 ∈ range toCube ∧ 0 < gap r p.1.1 (ofCube p.1.2) (c p.2)} := by
  have h1 : ContinuousOn (fun p : (I × (Fin N → I)) × Q => ofCube p.1.2)
      {p | p.1.2 ∈ range toCube ∧ 0 < gap r p.1.1 (ofCube p.1.2) (c p.2)} :=
    continuousOn_ofCube.comp (by fun_prop) fun p hp => hp.1
  have h2 : Continuous fun p : (I × (Fin N → I)) × Q => c p.2 := hc.comp continuous_snd
  have h3 : ContinuousOn (fun p : (I × (Fin N → I)) × Q => gap r p.1.1 (ofCube p.1.2) (c p.2))
      {p | p.1.2 ∈ range toCube ∧ 0 < gap r p.1.1 (ofCube p.1.2) (c p.2)} :=
    (continuousOn_gap hc).mono fun p hp => hp.1
  unfold stretch
  exact (h3.sqrt.inv₀ fun p hp => (Real.sqrt_pos.2 hp.2).ne').smul (by fun_prop)

theorem isOpen_gap_pos [TopologicalSpace Q] (hc : Continuous c) :
    IsOpen {p : (I × (Fin N → I)) × Q |
      p.1.2 ∈ range toCube ∧ 0 < gap r p.1.1 (ofCube p.1.2) (c p.2)} :=
  (continuousOn_gap hc).isOpen_inter_preimage
    (isOpenEmbedding_toCube.isOpen_range.preimage (by fun_prop)) isOpen_Ioi

/-- The collapse is continuous in the time as well. -/
theorem continuous_grow [TopologicalSpace Q] [CompactSpace Q] (hπ : Continuous π)
    (hc : Continuous c) (hr : 0 < r) : Continuous (grow π c r) := by
  refine continuous_of_infinity hπ (U := {p | p.1.2 ∈ range toCube ∧
    0 < gap r p.1.1 (ofCube p.1.2) (c p.2)}) (fun p hp => ?_) (fun p hp => if_neg hp) fun R => ?_
  · have h1 : ContinuousAt (fun p : (I × (Fin N → I)) × Q =>
        stretch r p.1.1 (ofCube p.1.2) (c p.2)) p :=
      (continuousOn_stretch hc).continuousAt ((isOpen_gap_pos hc).mem_nhds hp)
    have h2 : ContinuousAt (fun p : (I × (Fin N → I)) × Q =>
        cubeSuspend X N (toCube (stretch r p.1.1 (ofCube p.1.2) (c p.2)), π p.2)) p :=
      (cubeSuspend X N).continuous.continuousAt.comp
        ((continuous_toCube.continuousAt.comp h1).prodMk (hπ.comp continuous_snd).continuousAt)
    exact h2.congr (eventually_of_mem ((isOpen_gap_pos hc).mem_nhds hp) fun p hp =>
      (if_pos hp).symm)
  · obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
    have hK : IsClosed (toCube '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin N))
        (R * (1 + r) + C)) :=
      ((isCompact_closedBall _ _).image continuous_toCube).isClosed
    have hK' : IsClosed {p : (I × (Fin N → I)) × Q | p.1.2 ∈ toCube '' Metric.closedBall
        (0 : EuclideanSpace ℝ (Fin N)) (R * (1 + r) + C)} := hK.preimage (by fun_prop)
    refine ⟨_, ?_, ((continuousOn_gap (r := r) hc).mono fun p hp =>
      image_subset_range _ _ hp).preimage_isClosed_of_isClosed hK'
        (isClosed_Ici (a := min 1 (r ^ 2) / (1 + R ^ 2))), fun p hp hpA => ?_⟩
    · rintro p ⟨hp, hp'⟩
      exact ⟨image_subset_range _ _ hp, lt_of_lt_of_le (by positivity) hp'⟩
    · refine ⟨_, p.2, ?_, if_pos hp⟩
      by_contra hR
      obtain ⟨h1, h2⟩ := le_gap_of_norm_stretch_le hr hp.2 (not_lt.1 hR)
      refine hpA ⟨?_, h1⟩
      obtain ⟨z, hz⟩ := hp.1
      rw [← hz, ofCube_toCube] at h2
      exact ⟨z, mem_closedBall_zero_iff.2 (h2.trans (by gcongr; exact hC _ (mem_range_self _))), hz⟩

end ThomCollapse

open ThomCollapse

/-- **The collapse onto one ball in each fibre is homotopic to the identity.**  Here `Q` is a
compact space with a quotient map to `X`, and the ball over `π q` has the radius `r` and the centre
`c q`.  A pointed map of the iterated suspension of `X` to itself which stretches each ball to the
whole Euclidean space, and takes the base point as its value outside the balls, is homotopic to the
identity through pointed maps. -/
theorem homotopic_id_of_ball_collapse {N : ℕ} {X : PointedTopCat.{u}} {Q : Type*}
    [TopologicalSpace Q] [CompactSpace Q] {π : Q → X.right} (hπ : IsQuotientMap π)
    {c : Q → EuclideanSpace ℝ (Fin N)} (hc : Continuous c) {r : ℝ} (hr : 0 < r)
    (m : (iteratedSuspension N).obj X ⟶ (iteratedSuspension N).obj X)
    (hin : ∀ q y, m.right.hom (cubeSuspend X N
        (fun i => unitInterval.sigmoid (OpenPartialHomeomorph.univBall (c q) r y i), π q)) =
      cubeSuspend X N (fun i => unitInterval.sigmoid (y i), π q))
    (hout : ∀ q, ∀ z ∉ Metric.ball (c q) r,
      m.right.hom (cubeSuspend X N (fun i => unitInterval.sigmoid (z i), π q)) =
        PointedTopCat.pt _) :
    PointedTopCat.homotopic m (𝟙 _) := by
  have hcentre : ∀ q q', π q = π q' → π q ≠ X.pt → c q = c q' := fun q q' hqq hpt => by
    have h1 := hin q 0
    rw [OpenPartialHomeomorph.univBall_apply_zero] at h1
    by_cases hc : c q ∈ Metric.ball (c q') r
    · rw [← OpenPartialHomeomorph.univBall_target (c q') hr] at hc
      have h2 := hin q' ((OpenPartialHomeomorph.univBall (c q') r).symm (c q))
      rw [(OpenPartialHomeomorph.univBall (c q') r).right_inv hc, ← hqq] at h2
      have h3 := injective_toCube (eq_of_cubeSuspend_eq N (toCube_notMem_boundary 0) hpt
        (h1.symm.trans h2)).1
      rw [← (OpenPartialHomeomorph.univBall (c q') r).right_inv hc, ← h3,
        OpenPartialHomeomorph.univBall_apply_zero]
    · have h2 := hout q' (c q) hc
      rw [← hqq] at h2
      exact (((cubeSuspend_eq_pt_iff N _ _).1 (h1.symm.trans h2)).elim
        (toCube_notMem_boundary 0) hpt).elim
  have hgrow : ∀ p q q', π q = π q' → grow π c r (p, q) = grow π c r (p, q') := by
    intro p q q' hqq
    by_cases hpt : π q = X.pt
    · rw [grow_eq_pt (Or.inr hpt), grow_eq_pt (Or.inr (hqq.symm.trans hpt))]
    · unfold grow
      dsimp only
      rw [hcentre q q' hqq hpt, hqq]
  let G : (I × (Fin N → I)) × X.right → ((iteratedSuspension N).obj X).right := fun p =>
    grow π c r (p.1, Function.surjInv hπ.surjective p.2)
  have hG : ∀ p q, G (p, π q) = grow π c r (p, q) := fun p q =>
    hgrow _ _ _ (Function.surjInv_eq hπ.surjective _)
  have hGc : Continuous G := hπ.continuous_lift_prod_right
    ((continuous_grow hπ.continuous hc hr).congr fun p => (hG p.1 p.2).symm)
  let Γ : (Fin N → I) × X.right → C(I, ((iteratedSuspension N).obj X).right) := fun p =>
    ⟨fun t => G ((t, p.1), p.2), by fun_prop⟩
  have hΓ : Continuous Γ := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : ((Fin N → I) × X.right) × I => G ((p.2, p.1.1), p.1.2)
    fun_prop)
  obtain ⟨g, hg⟩ := exists_cubeSuspend_eq N
    (Y := PointedTopCat.of C(I, ((iteratedSuspension N).obj X).right)
      (ContinuousMap.const I (PointedTopCat.pt _))) ⟨Γ, hΓ⟩ fun s x h => by
    obtain ⟨q, rfl⟩ := hπ.surjective x
    exact ContinuousMap.ext fun t => (hG _ q).trans (grow_eq_pt h)
  let H : C(((iteratedSuspension N).obj X).right, C(I, ((iteratedSuspension N).obj X).right)) :=
    g.right.hom
  have hH : ∀ t s q, H (cubeSuspend X N (s, π q)) t = grow π c r ((t, s), q) := fun t s q =>
    (congrArg (fun f : C(I, ((iteratedSuspension N).obj X).right) => f t) (hg s (π q))).trans
      (hG _ q)
  have hsurj : ∀ z, ∃ s q, cubeSuspend X N (s, π q) = z := fun z => by
    obtain ⟨⟨s, x⟩, rfl⟩ := surjective_cubeSuspend N z
    obtain ⟨q, rfl⟩ := hπ.surjective x
    exact ⟨s, q, rfl⟩
  refine PointedTopCat.congruence_homotopic.equivalence.symm
    (ContinuousMap.homotopicOfPairs_of_map ⟨fun p => H p.2 p.1,
      (ContinuousMap.continuous_uncurry_of_continuous H).comp continuous_swap⟩ ?_ ?_ ?_)
  · intro z
    obtain ⟨s, q, rfl⟩ := hsurj z
    exact (hH 0 s q).trans (grow_zero s q)
  · intro z
    obtain ⟨s, q, rfl⟩ := hsurj z
    refine (hH 1 s q).trans ?_
    by_cases hs : s ∈ Cube.boundary (Fin N)
    · rw [grow_eq_pt (Or.inl hs), cubeSuspend_eq_pt N _ _ (Or.inl hs), PointedTopCat.hom_pt]
    · have h : s ∈ range toCube := by rwa [range_toCube]
      obtain ⟨z, rfl⟩ := h
      by_cases hz : 0 < gap r 1 z (c q)
      · have h1 := hin q (stretch r 1 z (c q))
        rw [univBall_stretch_one hr hz] at h1
        refine (if_pos ⟨mem_range_self z, by rwa [ofCube_toCube]⟩).trans ?_
        change cubeSuspend X N (toCube (stretch r 1 (ofCube (toCube z)) (c q)), π q) = _
        rw [ofCube_toCube]
        exact h1.symm
      · refine (if_neg fun h => hz ?_).trans
          (hout q z fun h => hz ((gap_one_pos_iff hr z (c q)).2 h)).symm
        have h1 := h.2
        rwa [ofCube_toCube] at h1
  · intro t z hz
    rw [mem_singleton_iff.1 hz]
    exact congrArg (fun f : C(I, ((iteratedSuspension N).obj X).right) => f t)
      (PointedTopCat.hom_pt g)

end ComplementaryLemmas
