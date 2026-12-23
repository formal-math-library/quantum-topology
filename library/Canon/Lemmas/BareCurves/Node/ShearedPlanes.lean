/-
Lemmas only: tangent planes over the sheets of a curve, for sheared structures.
-/
import Canon.Lemmas.BareCurves.Node.NearSheets
import Canon.Lemmas.BareCurves.Node.Shear
import Canon.Lemmas.BareCurves.Node.Tailless
import Mathlib.Analysis.Complex.Conformal

/-!
# Tangent planes for sheared structures

A sheet of a surface has complex tangent planes for a sheared structure if and only if it becomes
holomorphic when the function of the shear is added.

## Main results

* `BareCurves.HasSheets.forall_mem_range_iff`: the statement at a point of the disc.
* `BareCurves.HasSheets.forall_mem_range_iff_sheared`: the structures for surfaces with tails.
* `BareCurves.HasSheets.mfderivWithin_I_mul`: the sheets of a holomorphic curve are holomorphic.
-/

open Complex Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.HasSheets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {u : S → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S} {a : ℂ}

/-- The sheets of a holomorphic curve are holomorphic. -/
theorem mfderivWithin_I_mul (h : HasSheets J' i t₀ u φ U Ω κ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (huJ : ∀ p v, curveDeriv (E := E) u p (turn v) = structureAt (J' t₀) (u p) (curveDeriv u p v))
    (k : Fin n) (ha : a ∈ Ω) (ξ : ℂ) :
    (show EuclideanSpace ℝ (Fin 2) from mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (κ k) Ω a (I * ξ)) =
      turn (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (κ k) Ω a ξ) := by
  let K : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (κ k) Ω a
  let d : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t₀) (u (κ k a))
  have h1 : d (curveDeriv (E := E) u (κ k a) (K ξ)) 0 = ξ := by
    obtain ⟨h2, h3⟩ := h.fderivWithin_apply k ha (hu.mdifferentiableAt (by simp)) (h.mem k a ha).1
    have h4 := (hasFDerivWithinAt_pi'.1 h2.hasFDerivWithinAt 0).congr
      (fun b hb => (h.apply_zero k b hb).symm) (h.apply_zero k a ha).symm
    exact (congrFun (h3 ξ) 0).symm.trans
      (DFunLike.congr_fun ((h.uniqueDiffOn a ha).eq h4 (hasFDerivWithinAt_id a Ω)) ξ)
  have h2 : d (curveDeriv (E := E) u (κ k a) (turn (K ξ))) 0 = I * ξ := by
    rw [huJ]
    refine (congrFun (h.isFlatChart.mfderiv_structure _ (h.mem k a ha).1 _) 0).trans ?_
    exact congrArg (I * ·) h1
  refine (congrArg K h2).symm.trans (h.mfderivWithin_apply hu k ha (turn (K ξ)))

/-- The tangent planes over a point of the disc are complex for a sheared structure if and only if
the sheet becomes holomorphic there when the function of the shear is added. -/
theorem forall_mem_range_iff (h : HasSheets J' i t₀ u φ U Ω κ) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    (k : Fin n) (ha : a ∈ Ω) {t : ℝ} {f : S → X} (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) f (κ k a))
    (hfU : (t, f (κ k a)) ∈ U) (h0 : ∀ᶠ b in 𝓝[Ω] a, φ t (f (κ k b)) 0 = b) {J : EndoField E X}
    {τ : ℂ → Fin 3 → ℂ} (hτ : DifferentiableAt ℝ τ a) (hτ0 : ∀ v, fderiv ℝ τ a v 0 = 0)
    (hJ : ∀ v : E, let d : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) (f (κ k a))
      d (structureAt J (f (κ k a)) v) =
        I • d v + I • fderiv ℝ τ a (d v 0) - fderiv ℝ τ a (I * d v 0)) :
    (∀ v, structureAt J (f (κ k a)) (curveDeriv (E := E) f (κ k a) v) ∈
      range (curveDeriv (E := E) f (κ k a))) ↔
      DifferentiableWithinAt ℂ (fun b => φ t (f (κ k b)) + τ b) Ω a := by
  let d : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ t) (f (κ k a))
  let K : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) (κ k) Ω a
  have hd : Injective d := h.isFlatChart.injective_mfderiv _ hfU
  have hu1 := h.uniqueDiffOn a ha
  obtain ⟨h1, h2⟩ := h.fderivWithin_apply k ha hf hfU
  set D := fderivWithin ℝ (fun a => φ t (f (κ k a))) Ω a
  replace h2 (ξ : ℂ) : D ξ = d (curveDeriv (E := E) f (κ k a) (K ξ)) := h2 ξ
  have h3 (ξ : ℂ) : D ξ 0 = ξ := by
    have h4 := (hasFDerivWithinAt_pi'.1 h1.hasFDerivWithinAt 0).congr_of_eventuallyEq
      (h0.mono fun b hb => hb.symm) (h0.self_of_nhdsWithin ha).symm
    exact (DFunLike.congr_fun (hu1.eq h4 (hasFDerivWithinAt_id a Ω)) ξ :)
  have hK (v) : ∃ ξ, K ξ = v := ⟨_, h.mfderivWithin_apply hu k ha v⟩
  set L := fderiv ℝ τ a
  have hF := h1.hasFDerivWithinAt.add hτ.hasFDerivAt.hasFDerivWithinAt
  constructor
  · intro h4
    obtain ⟨w, hw⟩ := h4 (K 1)
    obtain ⟨ξ, rfl⟩ := hK w
    have h5 : D ξ = I • D 1 + I • L 1 - L I := by
      have h6 := (congrArg d hw).trans (hJ _)
      rwa [← h2, ← h2, h3, mul_one] at h6
    have h6 : ξ = I := by
      have h7 := congrFun h5 0
      simpa [h3, hτ0] using h7
    refine (HasFDerivWithinAt.complexOfReal hF ?_).differentiableWithinAt
    rw [h6] at h5
    rw [add_apply, add_apply, h5, smul_add]
    abel
  · intro h4 v
    obtain ⟨ξ, rfl⟩ := hK v
    refine ⟨K (I * ξ), hd (Eq.trans ?_ (hJ _).symm)⟩
    have h5 := hu1.eq hF (h4.hasFDerivWithinAt.restrictScalars ℝ)
    have h6 : D (I * ξ) + L (I * ξ) = I • (D ξ + L ξ) := by
      refine (DFunLike.congr_fun h5 (I * ξ)).trans ?_
      refine Eq.trans ?_ (congrArg (I • ·) (DFunLike.congr_fun h5 ξ)).symm
      exact map_smul (fderivWithin ℂ (fun b => φ t (f (κ k b)) + τ b) Ω a) I ξ
    rw [← h2, ← h2, h3, eq_sub_iff_add_eq, h6, smul_add]

/-- Smooth functions on the disc, or half disc, that are holomorphic in the interior are holomorphic
at the boundary. -/
theorem differentiableWithinAt (h : HasSheets J' i t₀ u φ U Ω κ) {R : Set ℂ} (hR : IsOpen R)
    {F : ℂ → Fin 3 → ℂ} (hF : ContDiffOn ℝ 1 F (Ω ∩ R))
    (hF' : DifferentiableOn ℂ F (interior Ω ∩ R)) (ha : a ∈ Ω ∩ R) :
    DifferentiableWithinAt ℂ F Ω a := by
  have hu := h.uniqueDiffOn.inter hR
  have hG := hF.continuousOn_fderivWithin hu le_rfl
  have h1 : EqOn (fun a => fderivWithin ℝ F (Ω ∩ R) a I)
      (fun a => I • fderivWithin ℝ F (Ω ∩ R) a 1) (Ω ∩ R) := by
    refine EqOn.of_subset_closure (s := interior Ω ∩ R) (fun a ha => ?_)
      (hG.clm_apply continuousOn_const) ((continuous_const_smul I).comp_continuousOn
        (hG.clm_apply continuousOn_const)) (inter_subset_inter_left _ interior_subset) ?_
    · have h2 := (hF'.differentiableAt ((isOpen_interior.inter hR).mem_nhds ha))
      rw [fderivWithin_of_mem_nhds
        (inter_mem (mem_interior_iff_mem_nhds.1 ha.1) (hR.mem_nhds ha.2))]
      exact (differentiableAt_complex_iff_differentiableAt_real.1 h2).2
    · rw [inter_comm, inter_comm _ R]
      refine Subset.trans (inter_subset_inter_right _ (subset_closure.trans_eq ?_)) hR.inter_closure
      exact (h.convex.closure_interior_eq_closure_of_nonempty_interior
        (h.nonempty_interior.mono inter_subset_left)).symm
  exact (differentiableWithinAt_inter (hR.mem_nhds ha.2)).1
    ((differentiableWithinAt_complex_iff_differentiableWithinAt_real (hu a ha)).2
      ⟨hF.differentiableOn (by simp) a ha, h1 ha⟩)

/-- The structures for surfaces with tails over a sheet. -/
theorem mfderiv_sheared (h : HasSheets J' i t₀ u φ U Ω κ) {ε : Fin n → ℂ} {e : ℝ × Series × Series}
    {J : EndoField E X} {k : Fin n} (ha : a ∈ Ω) {x : X} (hx : (e.1, x) ∈ U) (hx0 : φ e.1 x 0 = a)
    (hJ : ((∀ l, ∀ b ∈ Ω, 1 ≤ ‖b‖ → ‖b‖ ≤ 7 / 4 → κ k a ≠ κ l b) → J x = J' e.1 x) ∧
      ∀ l, ∀ b ∈ Ω, 1 ≤ ‖b‖ → ‖b‖ ≤ 7 / 4 → κ k a = κ l b → (e.1, x) ∈ U ∧ ∀ v,
        let d : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ e.1) x
        let L : ℂ →L[ℝ] Fin 3 → ℂ := fderiv ℝ (cutTail (ε l) e.2) (φ e.1 x 0)
        d (structureAt J x v) = I • d v + I • L (d v 0) - L (I * d v 0)) :
    let d : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ e.1) x
    let L : ℂ →L[ℝ] Fin 3 → ℂ := fderiv ℝ (cutTail (ε k) e.2) a
    (1 / 2 < ‖a‖ → ∀ v, d (structureAt J x v) = I • d v + I • L (d v 0) - L (I * d v 0)) ∧
      (‖a‖ ^ 2 < 2 → ∀ v, d (structureAt J x v) = I • d v) := by
  intro d L
  by_cases ha' : 1 ≤ ‖a‖ ∧ ‖a‖ ≤ 7 / 4
  · have h1 := (hJ.2 k a ha ha'.1 ha'.2 rfl).2
    simp only [hx0] at h1
    refine ⟨fun _ => h1, fun h2 v => (h1 v).trans ?_⟩
    rw [fderiv_cutTail_I_mul (ε k) e.2 (lt_of_lt_of_le (by norm_num) ha'.1) fun h3 =>
      h2.not_ge h3.1, add_sub_cancel_right]
  · have h1 (v : E) : d (structureAt J x v) = I • d v := by
      rw [structureAt, hJ.1 fun l b hb hb1 hb2 hab => ha' ?_]
      · exact h.isFlatChart.mfderiv_structure _ hx v
      · obtain ⟨-, rfl⟩ := h.eq_and_eq ha hb hab
        exact ⟨hb1, hb2⟩
    refine ⟨fun h2 v => (h1 v).trans ?_, fun _ => h1⟩
    rw [fderiv_cutTail_I_mul (ε k) e.2 h2 fun h3 => ha' ⟨?_, ?_⟩, add_sub_cancel_right]
    · nlinarith [h3.1, norm_nonneg a]
    · nlinarith [h3.2, norm_nonneg a]

/-- Over the disc the tangent planes of a surface are complex for the sheared structures if and only
if the sheets become holomorphic when the tails are added. -/
theorem forall_mem_range_iff_sheared (h : HasSheets J' i t₀ u φ U Ω κ)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {ε : Fin n → ℂ} {e : ℝ × Series × Series}
    {J : EndoField E X} {k : Fin n} (ha : a ∈ Ω) (ha' : ‖a‖ < 15 / 8) {f : S → X}
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) f (κ k a)) (hfU : (e.1, f (κ k a)) ∈ U)
    (h0 : ∀ b ∈ Ω, ‖b‖ < 15 / 8 → φ e.1 (f (κ k b)) 0 = b)
    (hJ : ((∀ l, ∀ b ∈ Ω, 1 ≤ ‖b‖ → ‖b‖ ≤ 7 / 4 → κ k a ≠ κ l b) →
        J (f (κ k a)) = J' e.1 (f (κ k a))) ∧
      ∀ l, ∀ b ∈ Ω, 1 ≤ ‖b‖ → ‖b‖ ≤ 7 / 4 → κ k a = κ l b → (e.1, f (κ k a)) ∈ U ∧ ∀ v,
        let d : E →L[ℝ] Fin 3 → ℂ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) (φ e.1) (f (κ k a))
        let L : ℂ →L[ℝ] Fin 3 → ℂ := fderiv ℝ (cutTail (ε l) e.2) (φ e.1 (f (κ k a)) 0)
        d (structureAt J (f (κ k a)) v) = I • d v + I • L (d v 0) - L (I * d v 0)) :
    (1 / 2 < ‖a‖ → ((∀ v, structureAt J (f (κ k a)) (curveDeriv (E := E) f (κ k a) v) ∈
      range (curveDeriv (E := E) f (κ k a))) ↔
        DifferentiableWithinAt ℂ (fun b => φ e.1 (f (κ k b)) + cutTail (ε k) e.2 b) Ω a)) ∧
    (‖a‖ ^ 2 < 2 → ((∀ v, structureAt J (f (κ k a)) (curveDeriv (E := E) f (κ k a) v) ∈
      range (curveDeriv (E := E) f (κ k a))) ↔
        DifferentiableWithinAt ℂ (fun b => φ e.1 (f (κ k b))) Ω a)) := by
  have h1 := h.mfderiv_sheared ha hfU (h0 a ha ha') hJ
  have h2 : ∀ᶠ b in 𝓝[Ω] a, φ e.1 (f (κ k b)) 0 = b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ha'))] with b hb hb'
        using h0 b hb (mem_ball_zero_iff.1 hb')
  refine ⟨fun h3 => ?_, fun h3 => ?_⟩
  · exact h.forall_mem_range_iff hu k ha hf hfU h2 (((contDiffAt_cutTail (ε k) e.2 h3).comp a
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
        (fderiv_cutTail_apply_zero (ε k) e.2 h3) (h1.1 h3)
  · have h4 := h.forall_mem_range_iff hu k ha hf hfU h2 (τ := fun _ => 0)
      (differentiableAt_const 0) (by simp) (J := J) fun v => (h1.2 h3 v).trans (by simp)
    simpa using h4

end BareCurves.HasSheets
