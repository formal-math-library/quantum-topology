/-
Newman's theorem for maps of prime period of open pieces of Euclidean space.
-/
import Canon.Lemmas.ComplementaryLemmas.Newman.Degree
import Canon.Lemmas.ComplementaryLemmas.Newman.Orientation
import Canon.Lemmas.ComplementaryLemmas.Newman.Touching

/-!
# Newman's theorem for maps of prime period

A map `f` of a connected open piece of `ℝⁿ`, `n > 0`, with `f^p = id` for a prime `p`, which is the
identity on a non-empty open set, is the identity.  The proof is that of A. Dress: near a fixed
point `w` at which a ball of fixed points touches the points that `f` moves, the average of the
orbits, after the inversion in the sphere of the ball, is an invariant map which takes the value `w`
at `w` only.

## Main results

* `ComplementaryLemmas.Newman.eq_self_of_prime`
-/

open AlgebraicTopology Function Metric Set Topology
open EuclideanGeometry (inversion)

namespace ComplementaryLemmas.Newman

variable {p : ℕ} {d : ℕ} {X : Type}

/-- The weights of the homotopy from the average of `p` points to the first of them. -/
noncomputable def weight (p i : ℕ) (t : ℝ) : ℝ :=
  (1 - t) / p + if i = 0 then t else 0

/-- The weights have sum one. -/
theorem sum_weight (hp : 0 < p) (t : ℝ) : ∑ i ∈ Finset.range p, weight p i t = 1 := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  simp only [weight]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ hp', Finset.sum_ite_eq' (Finset.range p) 0 fun _ => t,
    if_pos (Finset.mem_range.2 hp), sub_add_cancel]

/-- The weights are not negative. -/
theorem weight_nonneg {i : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ weight p i t := by
  have h1 : 0 ≤ (1 - t) / p := div_nonneg (sub_nonneg.2 ht.2) (Nat.cast_nonneg p)
  have h2 : 0 ≤ if i = 0 then t else 0 := by split_ifs; exacts [ht.1, le_rfl]
  exact add_nonneg h1 h2

/-- The weight of the first point is positive. -/
theorem weight_zero_pos (hp : 0 < p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < weight p 0 t := by
  have hp' : (0 : ℝ) < p := by positivity
  rw [weight, if_pos rfl]
  rcases ht.1.eq_or_lt with rfl | h
  · simpa using hp'
  · exact add_pos_of_nonneg_of_pos (div_nonneg (sub_nonneg.2 ht.2) hp'.le) h

/-- The weighted average of the inverted orbit of a point. -/
noncomputable def orbitAverage {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : ℕ)
    (f : X → X) (j : X → V) (c : V) (r t : ℝ) (x : X) : V :=
  ∑ i ∈ Finset.range p, weight p i t • inversion c r (j (f^[i] x))

/-- The averages are continuous as long as the orbits avoid the centre of the inversion. -/
theorem continuous_orbitAverage [TopologicalSpace X] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    {f : X → X} (hf : Continuous f) {j : X → V} (hj : Continuous j) {c : V} {r : ℝ} {Z : Type*}
    [TopologicalSpace Z] {ι : Z → X} (hι : Continuous ι) {t : Z → ℝ} (ht : Continuous t)
    (hne : ∀ z, ∀ i ∈ Finset.range p, j (f^[i] (ι z)) ≠ c) :
    Continuous fun z => orbitAverage p f j c r (t z) (ι z) :=
  continuous_finsetSum _ fun i hi => Continuous.smul
    (((continuous_const.sub ht).div_const _).add (by split_ifs; exacts [ht, continuous_const]))
    (continuous_const.inversion continuous_const ((hj.comp (hf.iterate i)).comp hι)
      fun z => hne z i hi)

/-- At time zero the average is invariant. -/
theorem orbitAverage_zero_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : X → X} {j : X → V} {c : V} {r : ℝ} {x : X} (hper : f^[p] x = x) :
    orbitAverage p f j c r 0 (f x) = orbitAverage p f j c r 0 x := by
  have h1 : ∀ i, weight p i 0 = 1 / p := fun i => by simp [weight]
  simp only [orbitAverage, h1, ← Finset.smul_sum, ← iterate_succ_apply]
  congr 1
  have h2 := Finset.sum_range_succ (fun i => inversion c r (j (f^[i] x))) p
  rw [Finset.sum_range_succ', hper, iterate_zero_apply] at h2
  exact add_right_cancel h2

/-- At time one the average is the inversion. -/
theorem orbitAverage_one (hp : 0 < p) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : X → X} {j : X → V} {c : V} {r : ℝ} {x : X} :
    orbitAverage p f j c r 1 x = inversion c r (j x) := by
  rw [orbitAverage, Finset.sum_eq_single 0]
  · simp [weight]
  · intro i _ hi
    simp [weight, hi]
  · exact fun h => (h (Finset.mem_range.2 hp)).elim

/-- **Newman's theorem for maps of prime period.** -/
theorem eq_self_of_prime [Fact p.Prime] [TopologicalSpace X] [PreconnectedSpace X]
    {j : C(X, EuclideanSpace ℝ (Fin (d + 1)))} (hj : IsOpenEmbedding j) {f : C(X, X)}
    (hper : ∀ x, f^[p] x = x) (hfix : (interior {x | f x = x}).Nonempty) (x : X) : f x = x := by
  by_contra hx
  have hp := (Fact.out : p.Prime).pos
  have : T2Space X := hj.isEmbedding.t2Space
  have : T3Space X := hj.isEmbedding.t3Space
  have hmem : ∀ x ∈ interior {x | f x = x}, f x = x := fun x hx =>
    (interior_subset hx : x ∈ {x | f x = x})
  obtain ⟨c, hc, w, hwO, hwO', hcw⟩ := exists_touching_ball hj isOpen_interior hfix fun h =>
    hx (hmem x (by rw [h]; exact mem_univ x))
  have hF : IsClosed {x | f x = x} := isClosed_eq f.continuous continuous_id
  have hw : f w = w := hF.closure_interior_subset hwO'
  set r := dist (j w) (j c) with hr
  have hr0 : 0 < r := dist_pos.2 fun h => hwO (hj.injective h ▸ hc)
  have hout : ∀ x, f x ≠ x → r ≤ dist (j x) (j c) := fun x hx => by
    by_contra! h
    exact hx (hmem x (hcw x h))
  -- the map is a homeomorphism that keeps local orientations
  let e : X ≃ₜ X :=
    { toFun := f
      invFun := f^[p - 1]
      left_inv := fun x => by
        rw [← iterate_succ_apply f, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, hper]
      right_inv := fun x => by
        rw [← iterate_succ_apply' f, Nat.succ_eq_add_one, Nat.sub_add_cancel hp, hper]
      continuous_toFun := f.continuous
      continuous_invFun := f.continuous.iterate _ }
  have hf : IsOpenEmbedding f := e.isOpenEmbedding
  obtain ⟨μ, hμ, hμ0, hfμ⟩ := exists_family_push_eq (R := ZMod p) hj hf isOpen_interior hfix hmem
  -- the averages take the value `w` only at `w`
  have hjw : inversion (j c) r (j w) = j w := EuclideanGeometry.inversion_of_mem_sphere rfl
  have hfixed : ∀ t x, f x = x → orbitAverage p f j (j c) r t x = inversion (j c) r (j x) := by
    intro t x hfx
    have h1 : ∀ i, f^[i] x = x := fun i => iterate_fixed hfx i
    simp only [orbitAverage, h1, ← Finset.sum_smul, sum_weight hp, one_smul]
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, orbitAverage p f j (j c) r t x = j w → x = w := by
    intro t ht x hxw
    suffices h : inversion (j c) r (j x) = j w from
      hj.injective (EuclideanGeometry.inversion_injective (j c) hr0.ne' (h.trans hjw.symm))
    by_cases hfx : f x = x
    · exact (hfixed t x hfx).symm.trans hxw
    · have hle : ∀ i ∈ Finset.range p, dist (inversion (j c) r (j (f^[i] x))) (j c) ≤ r := by
        intro i _
        have h1 : r ≤ dist (j (f^[i] x)) (j c) := hout _ fun h => hfx (hf.injective.iterate i (by
          rw [← iterate_succ_apply, iterate_succ_apply', h]))
        rw [EuclideanGeometry.dist_inversion_center, div_le_iff₀ (hr0.trans_le h1), sq]
        exact mul_le_mul_of_nonneg_left h1 hr0.le
      exact eq_of_sum_smul_eq (i := 0) (fun i _ => weight_nonneg ht) (sum_weight hp t) hle hr.symm
        hxw (Finset.mem_range.2 hp) (weight_zero_pos hp ht)
  -- an invariant neighbourhood of `w` with compact closure
  obtain ⟨ρ, hρ, hρr, hρj⟩ : ∃ ρ, 0 < ρ ∧ ρ < r ∧ closedBall (j w) ρ ⊆ range j := by
    obtain ⟨ρ, hρ, h⟩ := nhds_basis_closedBall.mem_iff.1
      (hj.isOpen_range.mem_nhds (mem_range_self w))
    exact ⟨min ρ (r / 2), lt_min hρ (half_pos hr0), (min_le_right _ _).trans_lt (half_lt_self hr0),
      (closedBall_subset_closedBall (min_le_left _ _)).trans h⟩
  let N : Set X := ⋂ i ∈ Finset.range p, f^[i] ⁻¹' (j ⁻¹' closedBall (j w) ρ)
  let Y : Set X := ⋂ i ∈ Finset.range p, f^[i] ⁻¹' (j ⁻¹' ball (j w) ρ)
  have hY : IsOpen Y := isOpen_biInter_finset fun i _ =>
    (isOpen_ball.preimage j.continuous).preimage (f.continuous.iterate i)
  have hN : IsCompact N :=
    ((hj.isInducing.isCompact_preimage_iff hρj).2 (isCompact_closedBall _ _)).of_isClosed_subset
      (isClosed_biInter fun i _ =>
        (isClosed_closedBall.preimage j.continuous).preimage (f.continuous.iterate i))
      fun x hx => mem_iInter₂.1 hx 0 (Finset.mem_range.2 hp)
  have hYN : Y ⊆ N := fun x hx => mem_iInter₂.2 fun i hi =>
    ball_subset_closedBall (mem_iInter₂.1 hx i hi)
  have hNc : ∀ x ∈ N, ∀ i ∈ Finset.range p, j (f^[i] x) ≠ j c := fun x hx i hi h => by
    have h1 : j (f^[i] x) ∈ closedBall (j w) ρ := mem_iInter₂.1 hx i hi
    rw [h, mem_closedBall, dist_comm] at h1
    exact not_lt.2 h1 hρr
  have hfY : MapsTo f Y Y := fun x hx => mem_iInter₂.2 fun i _ => by
    have h1 := mem_iInter₂.1 hx ((i + 1) % p) (Finset.mem_range.2 (Nat.mod_lt _ hp))
    rw [mem_preimage, IsPeriodicPt.iterate_mod_apply (hper x)] at h1
    exact h1
  have hwY : w ∈ Y := mem_iInter₂.2 fun i _ => by
    rw [mem_preimage, iterate_fixed hw]
    exact mem_ball_self hρ
  -- a ball about `w` over which the average is proper
  have hcont : ContinuousOn (orbitAverage p f j (j c) r 0) N :=
    continuousOn_iff_continuous_domRestrict.2 (continuous_orbitAverage f.continuous j.continuous
      continuous_subtype_val continuous_const fun z => hNc z z.2)
  obtain ⟨ε, hε, hεN⟩ := (hN.diff hY).exists_forall_le'
    (f := fun x => dist (orbitAverage p f j (j c) r 0 x) (j w))
    ((continuous_id.dist continuous_const).comp_continuousOn (hcont.mono sdiff_subset))
    (a := 0) fun x hx =>
      dist_pos.2 fun h => hx.2 (hval 0 ⟨le_rfl, zero_le_one⟩ x h ▸ hwY)
  have hK : IsCompact (N ∩ orbitAverage p f j (j c) r 0 ⁻¹' closedBall (j w) (ε / 2)) :=
    hN.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hN.isClosed isClosed_closedBall)
      inter_subset_left
  have hKY : N ∩ orbitAverage p f j (j c) r 0 ⁻¹' closedBall (j w) (ε / 2) ⊆ Y := by
    rintro x ⟨hxN, hxε⟩
    by_contra hxY
    linarith [hεN x ⟨hxN, hxY⟩, show dist (orbitAverage p f j (j c) r 0 x) (j w) ≤ ε / 2 from hxε]
  -- a point near `w` that moves
  obtain ⟨x₁, hx₁Y, hx₁ε, hx₁⟩ : ∃ x₁ ∈ Y,
      inversion (j c) r (j x₁) ∈ closedBall (j w) (ε / 2) ∧ f x₁ ≠ x₁ := by
    by_contra! h
    refine hwO (mem_interior_iff_mem_nhds.2 ?_)
    have h1 : ContinuousAt (fun x => inversion (j c) r (j x)) w :=
      continuousAt_const.inversion continuousAt_const j.continuous.continuousAt
        (dist_pos.1 hr0)
    have h2 := h1.preimage_mem_nhds (closedBall_mem_nhds (inversion (j c) r (j w)) (half_pos hε))
    rw [hjw] at h2
    filter_upwards [hY.mem_nhds hwY, h2] with x hxY hxε
    exact h x hxY hxε
  -- the average takes the value at this point also at a fixed point
  let ι : C(Y, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := hY.isOpenEmbedding_subtypeVal
  let fY : C(Y, Y) := ⟨hfY.restrict f Y Y, f.continuous.restrict hfY⟩
  have hiter : ∀ i (y : Y), ((fY^[i] y : Y) : X) = f^[i] y := fun i y => by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply', iterate_succ_apply', ← ih]; rfl
  obtain ⟨ν, hν, hν0, hfν⟩ := exists_family_restrict hf.injective hμ hμ0 hfμ hι (f' := fY)
    fun _ => rfl
  have hYc : ∀ y : Y, ∀ i ∈ Finset.range p, j (f^[i] y) ≠ j c := fun y => hNc y (hYN y.2)
  have hg := isOpenEmbedding_inversion_comp (hj.comp hι) hr0.ne' fun y =>
    hYc y 0 (Finset.mem_range.2 hp)
  have hgw : inversion (j c) r (j (⟨w, hwY⟩ : Y)) = j w := hjw
  obtain ⟨y, hy, hyΦ⟩ := exists_fixed_apply_eq (g := ⟨_, hg.continuous⟩) hg (f := fY)
    (fun y => Subtype.ext ((hiter p y).trans (hper y))) hν hν0 hfν
    (Φ := ⟨fun y => orbitAverage p f j (j c) r 0 y, continuous_orbitAverage f.continuous
      j.continuous continuous_subtype_val continuous_const hYc⟩)
    (fun y => orbitAverage_zero_apply (hper y)) (w := ⟨w, hwY⟩)
    (hfixed 0 w hw)
    (H := ⟨fun q => orbitAverage p f j (j c) r q.2 q.1, continuous_orbitAverage f.continuous
      j.continuous (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd) fun q => hYc q.1⟩)
    (fun y => rfl) (fun y => orbitAverage_one hp)
    (fun y hy t h => hy (Subtype.ext (hval t t.2 y (h.trans hgw)))) (ε := ε / 2)
    (by
      refine ((hι.isInducing.isCompact_preimage_iff
        (hKY.trans_eq Subtype.range_val.symm)).2 hK).of_isClosed_subset
        (isClosed_closedBall.preimage (ContinuousMap.continuous _)) fun y hy => ⟨hYN y.2, ?_⟩
      rw [← hjw]
      exact hy)
    (e := inversion (j c) r (j x₁)) (by
      change inversion (j c) r (j x₁) ∈ closedBall (inversion (j c) r (j w)) (ε / 2)
      rwa [hjw])
  have hyf : f y = y := congrArg Subtype.val hy
  have hyx : (y : X) = x₁ := hj.injective (EuclideanGeometry.inversion_injective (j c) hr0.ne'
    ((hfixed 0 y hyf).symm.trans hyΦ))
  exact hx₁ (hyx ▸ hyf)

end ComplementaryLemmas.Newman
