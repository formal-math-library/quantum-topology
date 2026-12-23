/-
The complement of the tube about a sphere is composed of three bordisms.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.SphereRingPieces
import Canon.Lemmas.Bordism.GluckCriterion.DomainSum

/-!
# The complement of the tube about a sphere

A band of spheres in a closed 3-manifold `K` divides it into two sides, up to the band.  In
`K × S¹` the complement of the tube about the middle sphere is composed of the first side times the
circle, the sphere times the pair of pants and the second side times the circle.

## Main definitions

* `RefinedNotions.holedRing r`: the region of the plane below the pair of pants.
* `RefinedNotions.shellBand β e c`: the band about a sphere of the tube.

## Main results

* `RefinedNotions.exists_comp_legs`: the first side and a cylinder in the legs of the pair of pants.
* `RefinedNotions.exists_comp_ring`: the complement of the tube.
-/

open Set Function Filter Topology BordismB BordismB.HandleCalculus.RoundAlgebra
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

/-- The plane ring with an exponential hole of radius `r`. -/
def holedRing (r : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 1 \ (Metric.ball 0 (Real.exp (-8)) ∪ ringExp '' Metric.ball 0 r)

/-- The origin is not in the ring. -/
theorem zero_notMem_holedRing (r : ℝ) : (0 : EuclideanSpace ℝ (Fin 2)) ∉ holedRing r :=
  fun h0 => h0.2 (Or.inl (Metric.mem_ball_self (Real.exp_pos _)))

/-- The moved exponential on a small ball, relative to a subset. -/
theorem ringExp_mem_image_iff {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ Metric.ball 0 2)
    {Q : Set (EuclideanSpace ℝ (Fin 2))} (hQ : Q ⊆ Metric.ball 0 2) :
    ringExp w ∈ ringExp '' Q ↔ w ∈ Q :=
  (ringExp_injOn.mono (Metric.ball_subset_ball (by norm_num))).mem_image_iff hQ hw

/-- The moved exponential of a small ball in the ring. -/
theorem ringExp_mem_holedRing_iff {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ Metric.ball 0 2)
    {r : ℝ} (hr : r ≤ 2) : ringExp w ∈ holedRing r ↔ r ≤ ‖w‖ := by
  have h := abs_lt.1 (abs_apply_lt hw 0)
  constructor
  · rintro ⟨-, h2⟩
    by_contra hc
    exact h2 (Or.inr ⟨w, mem_ball_zero_iff.2 (not_le.1 hc), rfl⟩)
  · intro hle
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_ringExp, ← Real.exp_zero, Real.exp_le_exp]
      linarith [h.2]
    · rintro (h2 | h2)
      · rw [mem_ball_zero_iff, norm_ringExp, Real.exp_lt_exp] at h2
        linarith [h.1]
      · rw [ringExp_mem_image_iff hw (Metric.ball_subset_ball hr), mem_ball_zero_iff] at h2
        exact absurd hle (not_le.2 h2)

/-- A point near the inner circle is not in the hole. -/
theorem notMem_image_ringExp {v : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : |s| < 1 / 4)
    (hv : ‖v‖ = Real.exp (-8 + s)) : v ∉ ringExp '' Metric.ball 0 2 := by
  rintro ⟨w, hw, rfl⟩
  rw [norm_ringExp] at hv
  linarith [Real.exp_injective hv, (abs_lt.1 (abs_apply_lt hw 0)).1, (abs_lt.1 hs).2]

/-- A point near the inner circle in the ring. -/
theorem mem_holedRing_iff {v : EuclideanSpace ℝ (Fin 2)} {s r : ℝ} (hs : |s| < 1 / 4)
    (hv : ‖v‖ = Real.exp (-8 + s)) (hr : r ≤ 2) : v ∈ holedRing r ↔ 0 ≤ s := by
  constructor
  · rintro ⟨-, h⟩
    by_contra hc
    refine h (Or.inl (mem_ball_zero_iff.2 ?_))
    rw [hv, Real.exp_lt_exp]
    linarith
  · intro ht
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [hv, ← Real.exp_zero, Real.exp_le_exp]
      linarith [(abs_lt.1 hs).2]
    · rintro (h | h)
      · rw [mem_ball_zero_iff, hv, Real.exp_lt_exp] at h
        linarith
      · exact notMem_image_ringExp hs hv (image_mono (Metric.ball_subset_ball hr) h)

/-- The shell fills a part of the hole. -/
theorem image_annulus_union_holedRing :
    ringExp '' annulus 0 1 (3 / 2) ∪ holedRing (3 / 2) = holedRing 1 := by
  ext x
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨h1, h2⟩)
    · refine (ringExp_mem_holedRing_iff (Metric.mem_ball.2 (hw.2.trans_lt (by norm_num)))
        (by norm_num)).2 ?_
      rw [← dist_zero_right]
      exact hw.1
    · exact ⟨h1, fun h => h2 (h.imp id
        fun h' => image_mono (Metric.ball_subset_ball (by norm_num)) h')⟩
  · rintro ⟨h1, h2⟩
    by_cases hx : x ∈ ringExp '' Metric.ball 0 (3 / 2)
    · obtain ⟨w, hw, rfl⟩ := hx
      exact Or.inl ⟨w, ⟨not_lt.1 fun h => h2 (Or.inr ⟨w, Metric.mem_ball.2 h, rfl⟩),
        (Metric.mem_ball.1 hw).le⟩, rfl⟩
    · exact Or.inr ⟨h1, fun h => h.elim (fun h' => h2 (Or.inl h')) hx⟩

variable {Y K : ClosedOrientedManifold 3} {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
  {β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier}

/-- The band about a sphere of the tube. -/
def shellBand (β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) (c : ℝ) (p : ℝ × Y.carrier) :
    K.carrier × Circle :=
  sphereTube β ((e p.2).1,
    (c * (1 + squash p.1)) • Complex.orthonormalBasisOneI.repr ((e p.2).2 : ℂ))

/-- The band about a sphere of the tube, in the ring. -/
theorem shellBand_eq (c : ℝ) (p : ℝ × Y.carrier) : shellBand β e c p =
    ringMap β ((e p.2).1, ringExp ((c * (1 + squash p.1)) •
      Complex.orthonormalBasisOneI.repr ((e p.2).2 : ℂ))) :=
  (ringMap_planeExp _ _).symm

/-- The radius in the band about a sphere of the tube. -/
theorem norm_shell {c : ℝ} (hc : |c| = 3 / 2) (t : ℝ) (z : Circle) :
    ‖(c * (1 + squash t)) • Complex.orthonormalBasisOneI.repr (z : ℂ)‖ =
      3 / 2 * (1 + squash t) := by
  have h := abs_lt.1 (abs_squash_lt t)
  rw [norm_smul, LinearIsometryEquiv.norm_map, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_mul,
    hc, abs_of_pos (by linarith [h.1])]

/-- The band about a sphere of the tube lies in a small ball. -/
theorem shell_mem_ball {c : ℝ} (hc : |c| = 3 / 2) (t : ℝ) (z : Circle) :
    (c * (1 + squash t)) • Complex.orthonormalBasisOneI.repr (z : ℂ) ∈
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
  rw [mem_ball_zero_iff, norm_shell hc]
  linarith [(abs_lt.1 (abs_squash_lt t)).2]

/-- A map of `ℝⁿ` which is an embedding near a band carries it to a band. -/
theorem isBand_lift {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X} (M : RoundModel n Y o)
    {γ : ℝ × Y.carrier → X} (h : IsBand o γ)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hfi : InjOn f U) (hf : ∀ v ∈ U, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ f v ∧
      (Manifold.Orientation.euclidean n).PreservesAt (Manifold.Orientation.euclidean n) f v)
    (hU : ∀ p, M.proj (γ p) ∈ U) : IsBand o fun p => M.lift f (γ p) :=
  ⟨fun p => (h.1 p).comp _ _ (M.isLocalDiffeomorphAt_lift (hf _ (hU p)).1),
    fun p q hpq => h.2.1 (M.injOn_lift hfi (hU p) (hU q) hpq),
    fun p => Manifold.Orientation.PreservesAt.comp
      (M.preservesAt_lift ((hf _ (hU p)).1.mdifferentiableAt (by simp)) (hf _ (hU p)).2)
      (h.2.2 p) ((M.isLocalDiffeomorphAt_lift (hf _ (hU p)).1).mdifferentiableAt (by simp))
      ((h.1 p).mdifferentiableAt (by simp))⟩

/-- **The band about a sphere of the tube is a band.** -/
theorem isBand_shellBand (hβ : IsSphereBand K β) (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) {c : ℝ}
    (hc : |c| = 3 / 2) :
    IsBand (I := (𝓡 3).prod (𝓡 1)) (K.orientation.prod Surface.circleOrientation)
      (shellBand β e c) := by
  have hc0 : c ≠ 0 := fun h => by
    rw [h, abs_zero] at hc
    norm_num at hc
  have h1 : ∀ p : ℝ × Y.carrier, (tubeModel he).posBand (fun v => c • v) p =
      ((e p.2).1, (c * (1 + squash p.1)) •
        Complex.orthonormalBasisOneI.repr ((e p.2).2 : ℂ)) := fun p => by
    show Prod.map id (fun v => c • v) (tubeBand e (squash p.1, p.2)) = _
    rw [tubeBand_apply (by linarith [(abs_lt.1 (abs_squash_lt p.1)).1]), Prod.map, smul_smul]
    rfl
  have h2 := isBand_lift (tubeModel he) ((tubeModel he).band_pos (isEmb_smul hc0))
    (ringExp_injOn.mono (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3)))
    (fun v _ => ringExp_spec v) fun p => by
      show ((tubeModel he).posBand (fun v => c • v) p).2 ∈ _
      rw [h1]
      exact shell_mem_ball hc p.1 (e p.2).2
  refine Eq.mp (congrArg _ (funext fun p => ?_)) (isBand_ringMap hβ he h2
    fun p h0 => zero_notMem_image_ringExp univ ⟨_, mem_univ _, h0⟩)
  show ringMap β (Prod.map id ringExp ((tubeModel he).posBand (fun v => c • v) p)) = _
  rw [h1, shellBand_eq]
  rfl

/-- Membership of a point of the ring in a set over the closed 3-manifold. -/
theorem ringBand_mem_iff {S : Set K.carrier} {J : Set ℝ} (hS : ∀ p, β p ∈ S ↔ p.1 ∈ J) (t : ℝ)
    (y : Y.carrier) : ringBand β e (t, y) ∈ S ×ˢ (univ : Set Circle) ↔ t ∈ J :=
  (and_iff_left (mem_univ _)).trans (hS _)

/-- The bands in polar coordinates. -/
theorem ringBand_eq (t : ℝ) (y : Y.carrier) :
    ringBand β e (-4 + t, y) = ringMap β (polar e (-8 + t, y)) := by
  rw [ringMap_polar]
  congr 2
  ring

/-- Polar coordinates avoid the axis. -/
theorem polar_ne_zero (p : ℝ × Y.carrier) : (polar e p).2 ≠ 0 := fun h0 =>
  (Real.exp_pos p.1).ne' (by rw [← norm_polar (e := e), h0, norm_zero])

/-- The tube misses a set below the ring. -/
theorem ringMap_ringExp_notMem {S : Set K.carrier} (hS : ∀ p, β p ∈ S ↔ p.1 ≤ -4)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ Metric.ball 0 2)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ringMap β (x, ringExp w) ∉ S ×ˢ (univ : Set Circle) := by
  rw [show ringMap β (x, ringExp w) = sphereTube β (x, w) from ringMap_planeExp x w]
  rintro ⟨h, -⟩
  have h1 : w 0 ≤ -4 := (hS _).1 h
  linarith [(abs_lt.1 (abs_apply_lt hw 0)).1]

/-- **The first bordism and a cylinder in the legs of the pair of pants.** -/
theorem exists_comp_legs (hβ : IsSphereBand K β) (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    {S : Set K.carrier} (hS : ∀ p, β p ∈ S ↔ p.1 ≤ -4) {P : BordismB (Y.sum Y) Y}
    {ι : P.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hP : IsSphereTimesPants P e ι) {δ : ℝ} (hδ : |δ| = 1)
    {A : BordismB (ClosedOrientedManifold.empty 3) Y}
    {a : (ClosedOrientedManifold.empty 3).carrier → K.carrier × Circle}
    (hA : IsDrawn (I := (𝓡 3).prod (𝓡 1)) (K.orientation.prod Surface.circleOrientation) A
      (S ×ˢ univ) a fun y => ringBand β e (-4, y))
    (hf : Y.orientation.Preserves ((ClosedOrientedManifold.empty 3).sum Y).orientation
      (ClosedOrientedManifold.emptySum Y).symm) :
    ∃ U : BordismB Y Y, (Hom.mk ((A.sum (cylinder Y)).relabelIn
        (ClosedOrientedManifold.emptySum Y).symm hf)).comp (Hom.mk P) = Hom.mk U ∧
      IsDrawn (I := (𝓡 3).prod (𝓡 1)) (K.orientation.prod Surface.circleOrientation) U
        (S ×ˢ univ ∪ ringPart β (holedRing 1))
        (fun y => sphereTube β ((e y).1, δ • Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ)))
        fun y => ringBand β e (4, y) := by
  have hc : |3 / 2 * δ| = 3 / 2 := by rw [abs_mul, hδ, mul_one, abs_of_pos (by norm_num)]
  have hc0 : 3 / 2 * δ ≠ 0 := fun h => by
    rw [h, abs_zero] at hc
    norm_num at hc
  have hann : annulus (0 : EuclideanSpace ℝ (Fin 2)) 1 (3 / 2) ⊆ Metric.ball 0 2 := fun w hw =>
    Metric.mem_ball.2 (hw.2.trans_lt (by norm_num))
  have h0 := zero_notMem_image_ringExp (annulus 0 1 (3 / 2))
  have hD := (hA.sum (isDrawn_shell hβ he hδ) (by
    rw [Set.disjoint_left]
    rintro _ hx ⟨q, ⟨w, hw, hwq⟩, rfl⟩
    rw [show q = (q.1, q.2) from rfl, ← hwq] at hx
    exact ringMap_ringExp_notMem hS (hann hw) q.1 hx)).relabelIn
      (ClosedOrientedManifold.emptySum Y).symm hf
  have hsq : ∀ t, |squash t| < 1 / 4 := abs_squash_lt
  have hband := IsBand.sum (isBand_squash (isBand_ringBand hβ he) (-4)) (isBand_shellBand hβ he hc)
    (by
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨p', h⟩
      dsimp only at h
      rw [ringBand_eq, shellBand_eq] at h
      have h1 := congrArg Prod.snd (ringMap_injOn hβ e
        (fun h0 => zero_notMem_image_ringExp univ ⟨_, mem_univ _, h0⟩) (polar_ne_zero _) h)
      exact notMem_image_ringExp (hsq p.1) (norm_polar _) ⟨_, shell_mem_ball hc _ _, h1⟩)
  have hne : ∀ (t : ℝ) (y : Y.carrier), (((e y).1, ringExp ((3 / 2 * δ * (1 + squash t)) •
      Complex.orthonormalBasisOneI.repr ((e y).2 : ℂ))) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)).2 ≠ 0 :=
    fun t y h => zero_notMem_image_ringExp univ ⟨_, mem_univ _, h⟩
  obtain ⟨U, hU, hUd⟩ := hD.comp (isDrawn_pants hβ he hP hδ) hband
    (by
      rintro (y | y)
      · show ringBand β e (-4 + squash 0, y) = ringBand β e (-4, y)
        simp [squash]
      · show shellBand β e (3 / 2 * δ) (0, y) = _
        simp [shellBand, squash])
    (by
      rintro ⟨t, y | y⟩
      · show ringBand β e (-4 + squash t, y) ∈ _ ↔ t ≤ 0
        rw [← squash_nonpos_iff]
        constructor
        · rintro (h | h)
          · have h1 : -4 + squash t ≤ -4 := (ringBand_mem_iff (J := Iic (-4)) hS _ y).1 h
            linarith
          · rw [ringBand_eq] at h
            exact (notMem_image_ringExp (hsq t) (norm_polar _)
              (image_mono hann ((mem_ringPart hβ e h0 (polar_ne_zero _)).1 h))).elim
        · intro ht
          exact Or.inl ((ringBand_mem_iff (J := Iic (-4)) hS _ y).2
            (show -4 + squash t ≤ -4 by linarith))
      · show shellBand β e (3 / 2 * δ) (t, y) ∈ _ ↔ t ≤ 0
        rw [← squash_nonpos_iff, shellBand_eq]
        refine ((or_iff_right (ringMap_ringExp_notMem hS (shell_mem_ball hc t (e y).2) _)).trans
          ((mem_ringPart hβ e h0 (hne t y)).trans
            (ringExp_mem_image_iff (shell_mem_ball hc t (e y).2) hann))).trans ?_
        show 1 ≤ dist _ _ ∧ dist _ _ ≤ 3 / 2 ↔ _
        rw [dist_zero_right, norm_shell hc]
        constructor
        · rintro ⟨-, h⟩
          linarith
        · intro h
          constructor <;> linarith [(abs_lt.1 (hsq t)).1])
    (by
      rintro ⟨t, y | y⟩
      · show ringBand β e (-4 + squash t, y) ∈ ringPart β (holedRing (3 / 2)) ↔ 0 ≤ t
        rw [ringBand_eq, mem_ringPart hβ e (zero_notMem_holedRing _) (polar_ne_zero _),
          mem_holedRing_iff (hsq t) (norm_polar _) (by norm_num), squash_nonneg_iff]
      · show shellBand β e (3 / 2 * δ) (t, y) ∈ ringPart β (holedRing (3 / 2)) ↔ 0 ≤ t
        rw [← squash_nonneg_iff, shellBand_eq,
          mem_ringPart hβ e (zero_notMem_holedRing _) (hne t y),
          ringExp_mem_holedRing_iff (shell_mem_ball hc t (e y).2) (by norm_num), norm_shell hc]
        constructor <;> intro h <;> linarith)
    (by
      rintro _ ⟨hx, q, hq, rfl⟩
      have hq' : q.2 ∈ holedRing (3 / 2) := hq
      have hq0 : q.2 ≠ 0 := fun h => zero_notMem_holedRing (3 / 2) (h ▸ hq')
      rcases hx with hx | hx
      · obtain ⟨⟨t, y⟩, rfl⟩ := exists_polar_eq e hq0
        have h1 : t + 4 ≤ -4 := by
          rw [ringMap_polar] at hx
          exact (ringBand_mem_iff (J := Iic (-4)) hS _ y).1 hx
        have h2 : ¬ (polar e (t, y)).2 ∈ Metric.ball 0 (Real.exp (-8)) := fun h => hq'.2 (Or.inl h)
        rw [mem_ball_zero_iff, norm_polar, Real.exp_lt_exp] at h2
        refine ⟨Sum.inl y, ?_⟩
        show ringBand β e (-4, y) = _
        rw [ringMap_polar]
        congr 2
        linarith
      · obtain ⟨w, hw, hwq⟩ := (mem_ringPart hβ e h0 hq0).1 hx
        have hw3 : 3 / 2 ≤ ‖w‖ :=
          (ringExp_mem_holedRing_iff (hann hw) (by norm_num)).1 (hwq ▸ hq')
        obtain ⟨y, hy⟩ : (q.1, w) ∈ range ((tubeModel he).boundary fun v => (3 / 2 * δ) • v) := by
          rw [(tubeModel he).range_boundary_round (isRound_smul hc0) (isEmb_smul hc0).2.1, hc]
          exact Metric.mem_sphere.2 (le_antisymm hw.2 (by rwa [dist_zero_right]))
        refine ⟨Sum.inr y, ?_⟩
        show sphereTube β ((e y).1, _) = ringMap β q
        rw [tubeModel_boundary] at hy
        rw [hy, ← ringMap_planeExp]
        exact congrArg (ringMap β) (Prod.ext rfl hwq))
  refine ⟨U, hU, hUd.congr ?_ rfl rfl⟩
  rw [union_assoc, ringPart, ringPart, ← image_union, ← preimage_union]
  exact congrArg (fun Q => S ×ˢ univ ∪ ringPart β Q) image_annulus_union_holedRing

/-- A point near the outer circle in the ring. -/
theorem mem_holedRing_iff_nonpos {v : EuclideanSpace ℝ (Fin 2)} {s : ℝ} (hs : |s| < 1 / 4)
    (hv : ‖v‖ = Real.exp s) : v ∈ holedRing 1 ↔ s ≤ 0 := by
  constructor
  · rintro ⟨h, -⟩
    rwa [mem_closedBall_zero_iff, hv, ← Real.exp_zero, Real.exp_le_exp] at h
  · intro ht
    refine ⟨?_, ?_⟩
    · rwa [mem_closedBall_zero_iff, hv, ← Real.exp_zero, Real.exp_le_exp]
    · rintro (h | ⟨w, hw, rfl⟩)
      · rw [mem_ball_zero_iff, hv, Real.exp_lt_exp] at h
        linarith [(abs_lt.1 hs).1]
      · rw [norm_ringExp] at hv
        linarith [Real.exp_injective hv, (abs_lt.1 (abs_apply_lt hw 0)).2, (abs_lt.1 hs).1]

/-- **The complement of the tube is composed of its two sides and the pair of pants.** -/
theorem exists_comp_ring (hβ : IsSphereBand K β) (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    {S T : Set K.carrier} (hS : ∀ p, β p ∈ S ↔ p.1 ≤ -4) (hT : ∀ p, β p ∈ T ↔ 4 ≤ p.1)
    (hd : Disjoint S T) (hcov : S ∪ T ∪ range β = univ) {U : BordismB Y Y}
    {u : Y.carrier → K.carrier × Circle}
    (hU : IsDrawn (I := (𝓡 3).prod (𝓡 1)) (K.orientation.prod Surface.circleOrientation) U
      (S ×ˢ univ ∪ ringPart β (holedRing 1)) u fun y => ringBand β e (4, y))
    {B : BordismB Y (ClosedOrientedManifold.empty 3)}
    {b : (ClosedOrientedManifold.empty 3).carrier → K.carrier × Circle}
    (hB : IsDrawn (I := (𝓡 3).prod (𝓡 1)) (K.orientation.prod Surface.circleOrientation) B
      (T ×ˢ univ) (fun y => ringBand β e (4, y)) b) :
    ∃ C : BordismB Y (ClosedOrientedManifold.empty 3),
      (Hom.mk U).comp (Hom.mk B) = Hom.mk C ∧
      IsDrawn (I := (𝓡 3).prod (𝓡 1)) (K.orientation.prod Surface.circleOrientation) C
        (sphereTube β '' {q | ‖q.2‖ < 1})ᶜ u b := by
  have hsq : ∀ t, |squash t| < 1 / 4 := abs_squash_lt
  have hr4 : ∀ (t : ℝ) (y : Y.carrier), ringBand β e (4 + t, y) = ringMap β (polar e (t, y)) :=
    fun t y => by rw [ringMap_polar, add_comm]
  obtain ⟨C, hC, hCd⟩ := hU.comp hB (isBand_squash (isBand_ringBand hβ he) 4)
    (fun y => by simp [squash])
    (by
      rintro ⟨t, y⟩
      show ringBand β e (4 + squash t, y) ∈ _ ↔ t ≤ 0
      have h1 : ringBand β e (4 + squash t, y) ∉ S ×ˢ (univ : Set Circle) := fun h => by
        have h2 : 4 + squash t ≤ -4 := (ringBand_mem_iff (J := Iic (-4)) hS _ y).1 h
        linarith [(abs_lt.1 (hsq t)).1]
      rw [mem_union, or_iff_right h1, hr4, mem_ringPart hβ e (zero_notMem_holedRing 1)
        (polar_ne_zero _), mem_holedRing_iff_nonpos (hsq t) (norm_polar _), squash_nonpos_iff])
    (by
      rintro ⟨t, y⟩
      rw [← squash_nonneg_iff]
      refine (ringBand_mem_iff (J := Ici 4) hT (4 + squash t) y).trans ?_
      show 4 ≤ 4 + squash t ↔ _
      constructor <;> intro h <;> linarith)
    (by
      rintro _ ⟨hx | ⟨q, hq, rfl⟩, hx'⟩
      · exact (Set.disjoint_left.1 hd hx.1 hx'.1).elim
      · have hq' : q.2 ∈ holedRing 1 := hq
        obtain ⟨⟨t, y⟩, rfl⟩ := exists_polar_eq e fun h => zero_notMem_holedRing 1 (h ▸ hq')
        have h1 := hq'.1
        rw [mem_closedBall_zero_iff, norm_polar, ← Real.exp_zero, Real.exp_le_exp] at h1
        rw [ringMap_polar] at hx'
        have h2 : 4 ≤ t + 4 := (ringBand_mem_iff (J := Ici 4) hT _ y).1 hx'
        refine ⟨y, ?_⟩
        dsimp only
        rw [ringMap_polar]
        congr 2
        linarith)
  refine ⟨C, hC, hCd.congr ?_ rfl rfl⟩
  have htube : ∀ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2),
      sphereTube β q = ringMap β (q.1, ringExp q.2) := fun q => (ringMap_planeExp q.1 q.2).symm
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro x hx ⟨q, hq, rfl⟩
    have hq' : q.2 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := mem_ball_zero_iff.2 hq
    have h0 := abs_lt.1 (abs_apply_lt hq' 0)
    rcases hx with (hx | hx) | hx
    · have h1 : q.2 0 ≤ -4 := (hS _).1 hx.1
      linarith [h0.1]
    · rw [htube] at hx
      exact ((mem_ringPart hβ e (zero_notMem_holedRing 1) fun h =>
        zero_notMem_image_ringExp univ ⟨_, mem_univ _, h⟩).1 hx).2 (Or.inr ⟨_, hq', rfl⟩)
    · have h1 : 4 ≤ q.2 0 := (hT _).1 hx.1
      linarith [h0.2]
  · obtain ⟨k, z⟩ := x
    rcases (eq_univ_iff_forall.1 hcov k) with (hk | hk) | ⟨⟨t, v⟩, rfl⟩
    · exact Or.inl (Or.inl ⟨hk, mem_univ _⟩)
    · exact Or.inr ⟨hk, mem_univ _⟩
    · rcases le_or_gt t (-4) with ht | ht
      · exact Or.inl (Or.inl ⟨(hS _).2 ht, mem_univ _⟩)
      rcases le_or_gt 4 t with ht' | ht'
      · exact Or.inr ⟨(hT _).2 ht', mem_univ _⟩
      have h1 : (β (t, v), z) = ringMap β (polar e (t - 4, e.symm (v, z))) := by
        rw [ringMap_polar, sub_add_cancel, ringBand, e.apply_symm_apply]
      rw [h1] at hx ⊢
      refine Or.inl (Or.inr ⟨_, ⟨?_, ?_⟩, rfl⟩)
      · rw [mem_closedBall_zero_iff, norm_polar]
        exact Real.exp_le_one_iff.2 (by linarith)
      · rintro (h | ⟨w, hw, hwe⟩)
        · rw [mem_ball_zero_iff, norm_polar, Real.exp_lt_exp] at h
          linarith
        · exact hx ⟨((polar e (t - 4, e.symm (v, z))).1, w), mem_ball_zero_iff.1 hw,
            (htube _).trans (congrArg (ringMap β) (Prod.ext rfl hwe))⟩

end RefinedNotions
