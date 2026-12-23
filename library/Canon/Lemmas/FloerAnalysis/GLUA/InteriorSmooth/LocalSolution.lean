/-
A quasilinear solution near one point and the estimates of its difference quotients.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth.Absorption
import Canon.Lemmas.FloerAnalysis.LP.SobolevBasic
import Canon.Lemmas.FloerAnalysis.LP.WeakMultiplier
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# A solution near a point

Near a point of a solution of `∂ₛu + A(z, u) ∂ₜu = B(z, u)` with `A = i` at that point, the
solution is cut off to a map of the whole plane that solves the equation on a small disc, on which
`A` is close to `i` and the derivatives of the coefficients are bounded.  There the difference
quotients in `t`, cut off, are bounded by absorption.
-/

open MeasureTheory Filter Set Metric
open Complex (I)
open scoped Topology ENNReal NNReal ContDiff

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace FloerAnalysis.GLUA

attribute [local instance] isAddHaarMeasure_plane

variable {d : ℕ} {p : ℝ≥0∞}
  {A : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ}

/-- The time direction of the plane. -/
abbrev timeVec : ℝ × ℝ := (0, 1)

/-- A map of the plane that solves the equation on the disc of radius `ρ` about `z₀`, with values
within `ε` of `u₀` there, and coefficients `δ`-close to `i` and with derivatives bounded by `L`. -/
structure IsLocalSolution (p : ℝ≥0∞) (A : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (B : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ) (z₀ : ℝ × ℝ) (u₀ : Fin d → ℂ) (ρ ε δ L : ℝ)
    (f fs ft : ℝ × ℝ → Fin d → ℂ) : Prop where
  pos : 0 < ρ
  delta_nonneg : 0 ≤ δ
  bound_nonneg : 0 ≤ L
  continuous : Continuous f
  compactSupport : HasCompactSupport f
  memLp_s : MemLp fs p volume
  memLp_t : MemLp ft p volume
  weak_s : HasWeakPartial univ (1, 0) f fs
  weak_t : HasWeakPartial univ timeVec f ft
  mapsTo : ∀ z ∈ closedBall z₀ ρ, f z ∈ closedBall u₀ ε
  equation : ∀ᵐ z, z ∈ ball z₀ ρ → fs z + A (z, f z) (ft z) = B (z, f z)
  differentiable : ∀ X ∈ closedBall z₀ ρ ×ˢ closedBall u₀ ε,
    DifferentiableAt ℝ A X ∧ DifferentiableAt ℝ B X
  continuous_coeff : ContinuousOn A (closedBall z₀ ρ ×ˢ closedBall u₀ ε)
  bound : ∀ X ∈ closedBall z₀ ρ ×ˢ closedBall u₀ ε, ‖fderiv ℝ A X‖ ≤ L ∧ ‖fderiv ℝ B X‖ ≤ L
  near : ∀ X ∈ closedBall z₀ ρ ×ˢ closedBall u₀ ε, ∀ x, ‖I • x - A X x‖ ≤ δ * ‖x‖
  continuous_deriv : ContinuousOn (fderiv ℝ A) (closedBall z₀ ρ ×ˢ closedBall u₀ ε) ∧
    ContinuousOn (fderiv ℝ B) (closedBall z₀ ρ ×ˢ closedBall u₀ ε)

/-- A map on a set, times a test function supported in a compact part of it, is in `L^p`. -/
theorem memLp_smul_of_restrict {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ : ℝ × ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) {g : ℝ × ℝ → V}
    (hg : MemLp g p (volume.restrict (tsupport χ))) : MemLp (fun x => χ x • g x) p volume := by
  obtain ⟨M, hM⟩ := hχc.exists_bound_of_continuous hχ
  have hm : MeasurableSet (tsupport χ) := (isClosed_tsupport χ).measurableSet
  have h := (memLp_indicator_iff_restrict hm).2 hg
  have e : (fun x => χ x • g x) = fun x => χ x • (tsupport χ).indicator g x := funext fun x => by
    by_cases hx : x ∈ tsupport χ
    · rw [indicator_of_mem hx]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, zero_smul]
  rw [e]
  exact h.of_le_mul (hχ.aestronglyMeasurable.smul h.1) (c := M) (.of_forall fun x => by
    rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))

/-- A solution times a bump supported in the set is weakly differentiable on the plane. -/
theorem hasWeakPartial_bump_smul {U : Set (ℝ × ℝ)} {u g : ℝ × ℝ → Fin d → ℂ} {v c : ℝ × ℝ}
    (χ : ContDiffBump c) {R : ℝ} (hRout : χ.rOut < R) (hRU : closedBall c R ⊆ U)
    (hu : ContinuousOn u U) (hw : HasWeakPartial U v u g)
    (hg : ∀ K, IsCompact K → K ⊆ U → MemLp g p (volume.restrict K)) :
    HasWeakPartial univ v (fun x => χ x • u x) (fun x => χ x • g x + fderiv ℝ χ x v • u x) ∧
      MemLp (fun x => χ x • g x + fderiv ℝ χ x v • u x) p volume := by
  have hχ : ContDiff ℝ ∞ (χ : ℝ × ℝ → ℝ) := χ.contDiff
  have hsupp : tsupport (χ : ℝ × ℝ → ℝ) = closedBall c χ.rOut := χ.tsupport_eq
  have h3 : closedBall c χ.rOut ⊆ ball c R := closedBall_subset_ball hRout
  have h3U : ball c R ⊆ U := ball_subset_closedBall.trans hRU
  have h2U : closedBall c χ.rOut ⊆ U := h3.trans h3U
  have hint : LocallyIntegrable u (volume.restrict (ball c R)) := by
    refine Integrable.locallyIntegrable ?_
    exact ((hu.mono hRU).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hd : Continuous fun x => fderiv ℝ (χ : ℝ × ℝ → ℝ) x v :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport fun x => fderiv ℝ (χ : ℝ × ℝ → ℝ) x v :=
    χ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) v
  have hwU : HasWeakPartial (ball c R) v u g := HasWeakPartial.mono hw h3U
  have hKU' : closedBall c χ.rOut ∩ interior univ ⊆ interior (ball c R) := by
    rw [interior_univ, inter_univ, isOpen_ball.interior_eq]; exact h3
  have hχ0 : ∀ x ∉ closedBall c χ.rOut, χ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (by rwa [hsupp])
  refine ⟨LP.hasWeakPartial_smul (U := ball c R) (U' := univ) (K := closedBall c χ.rOut)
    (v := v) (f := u) (g := g) MeasurableSet.univ (subset_univ _) isClosed_closedBall hKU' hχ hχ0
    hint hwU, MemLp.add (memLp_smul_of_restrict (g := g) χ.continuous χ.hasCompactSupport ?_)
      (memLp_smul_of_restrict (g := u) hd hdc ?_)⟩
  · rw [hsupp]; exact hg _ (isCompact_closedBall _ _) h2U
  · have hK := hdc.isCompact
    have hKU : tsupport (fun x => fderiv ℝ (χ : ℝ × ℝ → ℝ) x v) ⊆ U :=
      ((tsupport_fderiv_apply_subset ℝ v).trans hsupp.le).trans h2U
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hu.mono hKU)
    have : IsFiniteMeasure (volume.restrict (tsupport fun x => fderiv ℝ (χ : ℝ × ℝ → ℝ) x v)) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact MemLp.of_bound ((hu.mono hKU).aestronglyMeasurable hK.measurableSet) M
      ((ae_restrict_mem hK.measurableSet).mono hM)

/-- Localisation of a solution at a point where `A` is multiplication by `i`. -/
theorem exists_isLocalSolution {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    {O : Set ((ℝ × ℝ) × (Fin d → ℂ))} (hO : IsOpen O) (hA : ContDiffOn ℝ 1 A O)
    (hB : ContDiffOn ℝ 1 B O) {u gs gt : ℝ × ℝ → Fin d → ℂ} (hu : ContinuousOn u U)
    (hmem : ∀ z ∈ U, (z, u z) ∈ O)
    (hgs : ∀ K, IsCompact K → K ⊆ U → MemLp gs p (volume.restrict K))
    (hgt : ∀ K, IsCompact K → K ⊆ U → MemLp gt p (volume.restrict K))
    (hws : HasWeakPartial U (1, 0) u gs) (hwt : HasWeakPartial U (0, 1) u gt)
    (heq : ∀ᵐ z ∂volume.restrict U, gs z + A (z, u z) (gt z) = B (z, u z))
    {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ U) (hI : ∀ x, A (z₀, u z₀) x = I • x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ρ ε L : ℝ) (f fs ft : ℝ × ℝ → Fin d → ℂ),
      IsLocalSolution p A B z₀ (u z₀) ρ ε δ L f fs ft ∧ closedBall z₀ ρ ⊆ U ∧
      (∀ z ∈ closedBall z₀ ρ, f z = u z) ∧ ∀ᵐ z, z ∈ ball z₀ ρ → ft z = gt z := by
  set X₀ : (ℝ × ℝ) × (Fin d → ℂ) := (z₀, u z₀) with hX₀
  have hX₀O : X₀ ∈ O := hmem z₀ hz₀
  obtain ⟨ε, hε, hεO⟩ : ∃ ε > 0, ∀ X, dist X X₀ ≤ ε → X ∈ O ∧ ‖A X - A X₀‖ ≤ δ := by
    have h1 : ∀ᶠ X in 𝓝 X₀, X ∈ O ∧ ‖A X - A X₀‖ ≤ δ := by
      refine (hO.eventually_mem hX₀O).and ?_
      have := (hA.continuousOn.continuousAt (hO.mem_nhds hX₀O)).eventually
        (closedBall_mem_nhds _ hδ)
      exact this.mono fun X hX => (dist_eq_norm (A X) (A X₀)).symm.trans_le hX
    obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.eventually_iff.1 h1
    exact ⟨ε, hε, fun X hX => h hX⟩
  obtain ⟨ρ, hρ, hρε, hρU, hρu⟩ : ∃ ρ > 0, ρ ≤ ε ∧ closedBall z₀ (3 * ρ) ⊆ U ∧
      ∀ z ∈ closedBall z₀ ρ, dist (u z) (u z₀) ≤ ε := by
    obtain ⟨a, ha, haU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hz₀)
    obtain ⟨b, hb, hbu⟩ := Metric.continuousAt_iff.1 (hu.continuousAt (hU.mem_nhds hz₀)) ε hε
    refine ⟨min ε (min (a / 3) (b / 2)), lt_min hε (lt_min (by positivity) (by positivity)),
      min_le_left _ _, (closedBall_subset_closedBall ?_).trans haU, fun z hz => (hbu ?_).le⟩
    · linarith [((min_le_right ε _).trans (min_le_left (a / 3) (b / 2)))]
    · linarith [mem_closedBall.1 hz, ((min_le_right ε _).trans (min_le_right (a / 3) (b / 2)))]
  set P := closedBall z₀ ρ ×ˢ closedBall (u z₀) ε
  have hP : ∀ X ∈ P, X ∈ O ∧ ‖A X - A X₀‖ ≤ δ := fun X hX =>
    hεO X (by rw [hX₀, Prod.dist_eq]; exact max_le ((mem_closedBall.1 hX.1).trans hρε) hX.2)
  have hPc : IsCompact P := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hDA : ContinuousOn (fderiv ℝ A) P :=
    (hA.continuousOn_fderiv_of_isOpen hO le_rfl).mono fun X hX => (hP X hX).1
  have hDB : ContinuousOn (fderiv ℝ B) P :=
    (hB.continuousOn_fderiv_of_isOpen hO le_rfl).mono fun X hX => (hP X hX).1
  obtain ⟨LA, hLA⟩ := hPc.exists_bound_of_continuousOn
    (show ContinuousOn (fun X => ‖fderiv ℝ A X‖) P from
      ContinuousOn.norm (E := (ℝ × ℝ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) hDA)
  obtain ⟨LB, hLB⟩ := hPc.exists_bound_of_continuousOn
    (show ContinuousOn (fun X => ‖fderiv ℝ B X‖) P from
      ContinuousOn.norm (E := (ℝ × ℝ) × (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) hDB)
  set χ : ContDiffBump z₀ := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  have hχ : ContDiff ℝ ∞ (χ : ℝ × ℝ → ℝ) := χ.contDiff
  have hsupp : tsupport (χ : ℝ × ℝ → ℝ) = closedBall z₀ (2 * ρ) := χ.tsupport_eq
  have h3 : closedBall z₀ (2 * ρ) ⊆ ball z₀ (3 * ρ) := closedBall_subset_ball (by linarith)
  have h3U : ball z₀ (3 * ρ) ⊆ U := ball_subset_closedBall.trans hρU
  have h2U : closedBall z₀ (2 * ρ) ⊆ U := h3.trans h3U
  have hone : ∀ z ∈ closedBall z₀ ρ, χ z = 1 := fun z hz => χ.one_of_mem_closedBall hz
  have hd0 : ∀ z ∈ ball z₀ ρ, fderiv ℝ (χ : ℝ × ℝ → ℝ) z = 0 := fun z hz => by
    rw [(χ.eventuallyEq_one_of_mem_ball hz).fderiv_eq]
    exact fderiv_const_apply 1
  obtain ⟨hs1, hs2⟩ := hasWeakPartial_bump_smul χ (R := 3 * ρ) (show 2 * ρ < 3 * ρ by linarith)
    hρU hu hws hgs
  obtain ⟨ht1, ht2⟩ := hasWeakPartial_bump_smul χ (R := 3 * ρ) (show 2 * ρ < 3 * ρ by linarith)
    hρU hu hwt hgt
  have hfc : Continuous fun x => χ x • u x := continuous_of_tsupport fun x hx =>
    χ.continuous.continuousAt.smul (hu.continuousAt (hU.mem_nhds (h2U
      (hsupp ▸ tsupport_smul_subset_left _ _ hx))))
  refine ⟨ρ, ε, max (max LA LB) 0, fun x => χ x • u x,
    fun x => χ x • gs x + fderiv ℝ χ x (1, 0) • u x,
    fun x => χ x • gt x + fderiv ℝ χ x (0, 1) • u x,
    ⟨hρ, hδ.le, le_max_right _ _, hfc, χ.hasCompactSupport.smul_right, hs2, ht2, hs1, ht1,
      fun z hz => ?_, ?_, fun X hX => ?_, hA.continuousOn.mono fun X hX => (hP X hX).1,
      fun X hX =>
        ⟨(le_abs_self _).trans ((hLA X hX).trans ((le_max_left _ _).trans (le_max_left _ _))),
        (le_abs_self _).trans ((hLB X hX).trans ((le_max_right _ _).trans (le_max_left _ _)))⟩,
      fun X hX x => ?_, hDA, hDB⟩,
    fun z hz => hρU (closedBall_subset_closedBall (by linarith) hz),
    fun z hz => by simp [hone z hz],
    .of_forall fun z hz => by simp [hone z (ball_subset_closedBall hz), hd0 z hz]⟩
  · simpa [hone z hz] using hρu z hz
  · rw [ae_restrict_iff' hU.measurableSet] at heq
    filter_upwards [heq] with z hz hzb
    simpa [hone z (ball_subset_closedBall hzb), hd0 z hzb] using
      hz (hρU (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hzb)))
  · exact ⟨(hA.contDiffAt (hO.mem_nhds (hP X hX).1)).differentiableAt one_ne_zero,
      (hB.contDiffAt (hO.mem_nhds (hP X hX).1)).differentiableAt one_ne_zero⟩
  · have h1 := ContinuousLinearMap.le_of_opNorm_le _ (hP X hX).2 x
    rw [sub_apply, hI] at h1
    rwa [norm_sub_rev]

variable {z₀ : ℝ × ℝ} {u₀ : Fin d → ℂ} {ρ ε δ L : ℝ} {f fs ft : ℝ × ℝ → Fin d → ℂ}

/-- The increment of the argument of the coefficients, divided by the step. -/
abbrev quotientDir (f : ℝ × ℝ → Fin d → ℂ) (h : ℝ) (z : ℝ × ℝ) : (ℝ × ℝ) × (Fin d → ℂ) :=
  (timeVec, diffQuotient timeVec h f z)

/-- The right hand side of the equation of the difference quotient. -/
abbrev quotientSide (A : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (B : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ) (f ft : ℝ × ℝ → Fin d → ℂ) (h : ℝ) (z : ℝ × ℝ) :
    Fin d → ℂ :=
  h⁻¹ • (B (z + h • timeVec, f (z + h • timeVec)) - B (z, f z) -
    (A (z + h • timeVec, f (z + h • timeVec)) - A (z, f z)) (ft (z + h • timeVec)))

/-- The linearisation of that side. -/
abbrev linearSide (A : (ℝ × ℝ) × (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (B : (ℝ × ℝ) × (Fin d → ℂ) → Fin d → ℂ) (f : ℝ × ℝ → Fin d → ℂ) (g w : Fin d → ℂ)
    (z : ℝ × ℝ) : Fin d → ℂ :=
  fderiv ℝ B (z, f z) (timeVec, w) - fderiv ℝ A (z, f z) (timeVec, w) g

namespace IsLocalSolution

variable (H : IsLocalSolution p A B z₀ u₀ ρ ε δ L f fs ft)
include H

/-- Two nearby points of the disc give two points of the domain of the estimates. -/
theorem mem_domain {z : ℝ × ℝ} {r h : ℝ} (hz : z ∈ closedBall z₀ r) (hrh : r + |h| < ρ) :
    (z, f z) ∈ closedBall z₀ ρ ×ˢ closedBall u₀ ε ∧
      (z + h • timeVec, f (z + h • timeVec)) ∈ closedBall z₀ ρ ×ˢ closedBall u₀ ε ∧
      z ∈ ball z₀ ρ ∧ z + h • timeVec ∈ ball z₀ ρ := by
  have h1 : z ∈ ball z₀ ρ := by
    rw [mem_ball]; linarith [mem_closedBall.1 hz, abs_nonneg h]
  have h2 : z + h • timeVec ∈ ball z₀ ρ := by
    rw [mem_ball]
    refine lt_of_le_of_lt (dist_triangle _ z _) ?_
    have : dist (z + h • timeVec) z = |h| := by simp [dist_eq_norm, timeVec, Prod.norm_def]
    linarith [mem_closedBall.1 hz]
  exact ⟨⟨ball_subset_closedBall h1, H.mapsTo z (ball_subset_closedBall h1)⟩,
    ⟨ball_subset_closedBall h2, H.mapsTo _ (ball_subset_closedBall h2)⟩, h1, h2⟩

/-- The equation of the difference quotient. -/
theorem quotient_equation {r h : ℝ} (hrh : r + |h| < ρ) :
    ∀ᵐ z, z ∈ closedBall z₀ r → diffQuotient timeVec h fs z +
      A (z, f z) (diffQuotient timeVec h ft z) = quotientSide A B f ft h z := by
  have he := (measurePreserving_add_right (volume : Measure (ℝ × ℝ))
    (h • timeVec)).quasiMeasurePreserving.ae H.equation
  filter_upwards [H.equation, he] with z h₀ h₁ hz
  obtain ⟨-, -, hb, hb'⟩ := H.mem_domain hz hrh
  simp only [diffQuotient, quotientSide, map_smul, map_sub, ← smul_add]
  congr 1
  rw [← h₁ hb', ← h₀ hb, sub_apply]
  abel

/-- The side of the difference quotient is bounded by the quotient and the translated derivative. -/
theorem norm_quotientSide_le {z : ℝ × ℝ} {r h : ℝ} (hz : z ∈ closedBall z₀ r)
    (hrh : r + |h| < ρ) (hh : h ≠ 0) :
    ‖quotientSide A B f ft h z‖ ≤
      L * (1 + ‖diffQuotient timeVec h f z‖) * (1 + ‖ft (z + h • timeVec)‖) := by
  obtain ⟨h₀, h₁, -, -⟩ := H.mem_domain hz hrh
  have := norm_quotient_sub_linear_le ((convex_closedBall z₀ ρ).prod (convex_closedBall u₀ ε))
    (DA := fderiv ℝ A) (DB := fderiv ℝ B)
    (fun X hX => (H.differentiable X hX).1.hasFDerivAt.hasFDerivWithinAt)
    (fun X hX => (H.differentiable X hX).2.hasFDerivAt.hasFDerivWithinAt) (A₀ := 0) (B₀ := 0)
    (fun X hX => by simpa only [sub_zero] using H.bound X hX) hh h₁ h₀ (ξ := quotientDir f h z)
    (Prod.ext (by simp [quotientDir]) (by simp [quotientDir, diffQuotient, smul_inv_smul₀ hh]))
    (ft (z + h • timeVec))
  simp only [zero_apply, sub_zero] at this
  refine this.trans ?_
  have hL := H.bound_nonneg
  gcongr
  simp [quotientDir, timeVec, Prod.norm_def]

/-- The side of the difference quotient is close to its linearisation. -/
theorem norm_quotientSide_sub_linearSide_le {z : ℝ × ℝ} {r h η M : ℝ}
    (hz : z ∈ closedBall z₀ r) (hrh : r + |h| < ρ) (hh : h ≠ 0) (hη : 0 ≤ η)
    (hM : ‖diffQuotient timeVec h f z‖ ≤ M)
    (hosc : ∀ X ∈ closedBall z₀ ρ ×ˢ closedBall u₀ ε, dist X (z, f z) ≤ |h| * (1 + M) →
      ‖fderiv ℝ A X - fderiv ℝ A (z, f z)‖ ≤ η ∧ ‖fderiv ℝ B X - fderiv ℝ B (z, f z)‖ ≤ η) :
    ‖quotientSide A B f ft h z -
        linearSide A B f (ft (z + h • timeVec)) (diffQuotient timeVec h f z) z‖ ≤
      η * (1 + M) * (1 + ‖ft (z + h • timeVec)‖) := by
  obtain ⟨h₀, h₁, -, -⟩ := H.mem_domain hz hrh
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hξ : ‖quotientDir f h z‖ ≤ 1 + M := by
    simp [quotientDir, timeVec, Prod.norm_def]; constructor <;> linarith
  have hxy : (z + h • timeVec, f (z + h • timeVec)) - (z, f z) = h • quotientDir f h z :=
    Prod.ext (by simp [quotientDir]) (by simp [quotientDir, diffQuotient, smul_inv_smul₀ hh])
  have := norm_quotient_sub_linear_le
    (((convex_closedBall z₀ ρ).prod (convex_closedBall u₀ ε)).inter
      (convex_closedBall (z, f z) (|h| * (1 + M))))
    (DA := fderiv ℝ A) (DB := fderiv ℝ B)
    (fun X hX => (H.differentiable X hX.1).1.hasFDerivAt.hasFDerivWithinAt)
    (fun X hX => (H.differentiable X hX.1).2.hasFDerivAt.hasFDerivWithinAt)
    (fun X hX => hosc X hX.1 hX.2) hh
    ⟨h₁, by
      rw [mem_closedBall, dist_eq_norm, hxy, norm_smul, Real.norm_eq_abs]
      gcongr⟩
    ⟨h₀, mem_closedBall_self (by positivity)⟩ hxy (ft (z + h • timeVec))
  refine this.trans ?_
  gcongr

/-- Absorption for a cut off solution of the linearised equation with a bounded side. -/
theorem exists_bound_cut {C : ℝ} (hC : IsAbsorptionConstant p d C)
    (hC0 : 0 ≤ C) (hp : 1 ≤ p) {r : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hδ : C * δ ≤ 1 / 4)
    {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ closedBall z₀ r)
    (hχ1 : ∀ x, |χ x| ≤ 1) {M : ℝ}
    (hM : ∀ x, (1 + δ) * (|fderiv ℝ χ x (1, 0)| + |fderiv ℝ χ x (0, 1)|) ≤ M)
    {w ws wt R : ℝ × ℝ → Fin d → ℂ} (hw : Continuous w) (hwp : MemLp w p volume)
    (hws : MemLp ws p volume) (hwt : MemLp wt p volume)
    (hwws : HasWeakPartial univ (1, 0) w ws) (hwwt : HasWeakPartial univ (0, 1) w wt)
    {k G : ℝ × ℝ → ℝ} (hk : MemLp k p volume) (hG : MemLp G p volume)
    (hks : C * r ^ (1 - 2 / p.toReal) * (eLpNorm k p volume).toReal ≤ 1 / 4)
    (hR : ∀ᵐ z, z ∈ closedBall z₀ r → ws z + A (z, f z) (wt z) = R z ∧
      ‖R z‖ ≤ |k z| * ‖w z‖ + |G z|) :
    MemLp (fun z => χ z • ws z + fderiv ℝ χ z (1, 0) • w z) p volume ∧
    MemLp (fun z => χ z • wt z + fderiv ℝ χ z (0, 1) • w z) p volume ∧
    HasWeakPartial univ (1, 0) (fun z => χ z • w z)
      (fun z => χ z • ws z + fderiv ℝ χ z (1, 0) • w z) ∧
    HasWeakPartial univ (0, 1) (fun z => χ z • w z)
      (fun z => χ z • wt z + fderiv ℝ χ z (0, 1) • w z) ∧
    (∀ z, ‖χ z • w z‖ ≤ C * r ^ (1 - 2 / p.toReal) *
      ((eLpNorm G p volume).toReal + M * (eLpNorm w p volume).toReal)) ∧
    (eLpNorm (fun z => χ z • ws z + fderiv ℝ χ z (1, 0) • w z) p volume).toReal ≤
      C * ((eLpNorm G p volume).toReal + M * (eLpNorm w p volume).toReal) ∧
    (eLpNorm (fun z => χ z • wt z + fderiv ℝ χ z (0, 1) • w z) p volume).toReal ≤
      C * ((eLpNorm G p volume).toReal + M * (eLpNorm w p volume).toReal) := by
  have hδ0 := H.delta_nonneg
  have hχc : HasCompactSupport χ :=
    (isCompact_closedBall z₀ r).of_isClosed_subset (isClosed_tsupport χ) hχs
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
  have hd : ∀ v, Continuous fun z => fderiv ℝ χ z v := fun v =>
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hprod : ∀ {v : ℝ × ℝ} {g : ℝ × ℝ → Fin d → ℂ}, MemLp g p volume →
      HasWeakPartial univ v w g →
      MemLp (fun z => χ z • g z + fderiv ℝ χ z v • w z) p volume ∧
      HasWeakPartial univ v (fun z => χ z • w z) (fun z => χ z • g z + fderiv ℝ χ z v • w z) :=
    fun {v g} hg hgw => ⟨(memLp_smul_of_restrict hχ.continuous hχc (hg.restrict _)).add
        (memLp_smul_of_restrict (hd v) (hχc.fderiv_apply (𝕜 := ℝ) v) (hwp.restrict _)),
      LP.hasWeakPartial_smul (K := tsupport χ) MeasurableSet.univ subset_rfl (isClosed_tsupport χ)
        inter_subset_right hχ (fun x hx => image_eq_zero_of_notMem_tsupport hx)
        (by simpa using hw.locallyIntegrable) hgw⟩
  obtain ⟨hs₁, hs₂⟩ := hprod hws hwws
  obtain ⟨ht₁, ht₂⟩ := hprod hwt hwwt
  set F : ℝ × ℝ → ℝ := fun z => |G z| + M * ‖w z‖
  have hF : MemLp F p volume := hG.norm.add (hwp.norm.const_mul M)
  have hFle : (eLpNorm F p volume).toReal ≤
      (eLpNorm G p volume).toReal + M * (eLpNorm w p volume).toReal := by
    refine (toReal_eLpNorm_le_add hp hG (hwp.norm.const_mul M) (.of_forall fun z => ?_)).trans
      (le_of_eq ?_)
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (abs_add_le _ _).trans_eq (by rw [abs_abs])
    · rw [toReal_eLpNorm_const_mul hM0, eLpNorm_norm]
  have hpt : ∀ᵐ z, ‖(χ z • ws z + fderiv ℝ χ z (1, 0) • w z) +
      I • (χ z • wt z + fderiv ℝ χ z (0, 1) • w z)‖ ≤
      δ * ‖χ z • wt z + fderiv ℝ χ z (0, 1) • w z‖ + |k z| * ‖χ z • w z‖ + |F z| := by
    filter_upwards [hR] with z hz
    have hFz : |F z| = |G z| + M * ‖w z‖ := abs_of_nonneg (by positivity)
    rw [hFz]
    by_cases hzr : z ∈ closedBall z₀ r
    · obtain ⟨heq, hRle⟩ := hz hzr
      have hX : (z, f z) ∈ closedBall z₀ ρ ×ˢ closedBall u₀ ε :=
        ⟨closedBall_subset_closedBall hrρ.le hzr,
          H.mapsTo z (closedBall_subset_closedBall hrρ.le hzr)⟩
      refine (norm_cut_dbar_le hδ0 (H.near _ hX) heq).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs]
      nlinarith [mul_le_mul_of_nonneg_left hRle (abs_nonneg (χ z)),
        mul_le_mul_of_nonneg_right (hχ1 z) (abs_nonneg (G z)),
        mul_le_mul_of_nonneg_right (hM z) (norm_nonneg (w z))]
    · have hout : z ∉ tsupport χ := fun hh => hzr (hχs hh)
      simp only [image_eq_zero_of_notMem_tsupport hout, fderiv_of_notMem_tsupport ℝ hout,
        zero_apply, zero_smul, smul_zero, add_zero, norm_zero]
      positivity
  obtain ⟨b₁, b₂, b₃⟩ := hC z₀ r δ (fun z => χ z • w z) _ _ k F hr hδ0 hδ hk hF hks
    (hχ.continuous.smul hw) ((tsupport_smul_subset_left _ _).trans hχs) hs₁ ht₁ hs₂ ht₂ hpt
  have hρ' := Real.rpow_nonneg hr.le (1 - 2 / p.toReal)
  exact ⟨hs₁, ht₁, hs₂, ht₂, fun z => (b₁ z).trans (by gcongr), b₂.trans (by gcongr),
    b₃.trans (by gcongr)⟩

end IsLocalSolution

end FloerAnalysis.GLUA
