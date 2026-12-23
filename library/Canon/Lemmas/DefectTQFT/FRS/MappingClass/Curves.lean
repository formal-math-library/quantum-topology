/-
Short pieces of regular curves are embedded; homotopies through homeomorphisms one after the other.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.UnitInterval

/-!
# Curves and homotopies

## Main results

* `Manifold.exists_injOn_of_mfderiv_ne_zero`: a smooth curve with a velocity is injective on a short
  interval.
* `Homeomorph.exists_trans_homotopy`: homotopies through homeomorphisms are put together.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

/-- A smooth curve in a manifold with a velocity at `0` is injective near `0`. -/
theorem Manifold.exists_injOn_of_mfderiv_ne_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {a : ℝ → M}
    (ha : ContMDiff 𝓘(ℝ, ℝ) I ∞ a) (hv : (mfderiv 𝓘(ℝ, ℝ) I a 0 (1 : ℝ) : E) ≠ 0) :
    ∃ δ > 0, InjOn a (Icc (-δ) δ) := by
  obtain ⟨l, hl⟩ : ∃ l : E →L[ℝ] ℝ, l (mfderiv 𝓘(ℝ, ℝ) I a 0 (1 : ℝ)) = 1 :=
    SeparatingDual.exists_eq_one hv
  let c : ℝ → ℝ := fun s => l (extChartAt I (a 0) (a s))
  have hc : ContDiffAt ℝ ∞ c 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s => extChartAt I (a 0) (a s)) 0 :=
      ContMDiffAt.comp (0 : ℝ) (g := extChartAt I (a 0)) contMDiffAt_extChartAt ha.contMDiffAt
    exact l.contDiff.contDiffAt.comp _ h1.contDiffAt
  have hd : HasDerivAt c 1 0 := by
    let D : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I a 0
    have h1 : HasFDerivAt (fun s => extChartAt I (a 0) (a s)) D 0 :=
      ((ha.mdifferentiableAt (by simp)).hasMFDerivAt).2.hasFDerivAt
        (by rw [ModelWithCorners.range_eq_univ]; exact univ_mem)
    exact (l.hasFDerivAt.comp_hasDerivAt 0 h1.hasDerivAt).congr_deriv hl
  have hs : HasStrictDerivAt c 1 0 := hd.deriv ▸ hc.hasStrictDerivAt (by simp)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1
    (hs.eventually_left_inverse one_ne_zero)
  refine ⟨δ / 2, half_pos hδ, fun s hs' t ht hst => ?_⟩
  have hmem : ∀ r ∈ Icc (-(δ / 2)) (δ / 2), r ∈ Metric.ball (0 : ℝ) δ := fun r hr => by
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    exact (abs_le.2 hr).trans_lt (half_lt_self hδ)
  rw [← h s (hmem s hs'), ← h t (hmem t ht)]
  exact congrArg (fun x => hs.localInverse c 1 0 one_ne_zero (l (extChartAt I (a 0) x))) hst

/-- Homotopies through homeomorphisms may be made one after the other. -/
theorem Homeomorph.exists_trans_homotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F G : unitInterval → X ≃ₜ Y} (hF : Continuous fun p : unitInterval × X => F p.1 p.2)
    (hG : Continuous fun p : unitInterval × X => G p.1 p.2) (h : F 1 = G 0) :
    ∃ K : unitInterval → X ≃ₜ Y, K 0 = F 0 ∧ K 1 = G 1 ∧
      Continuous (fun p : unitInterval × X => K p.1 p.2) ∧ ∀ t, K t ∈ range F ∪ range G := by
  classical
  let a : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ))
  let b : unitInterval → unitInterval := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)
  have ha : Continuous a := continuous_projIcc.comp (by fun_prop)
  have hb : Continuous b := continuous_projIcc.comp (by fun_prop)
  refine ⟨fun t => if (t : ℝ) ≤ 1 / 2 then F (a t) else G (b t), ?_, ?_, ?_, fun t => ?_⟩
  · simp [a]
  · simp only [b]
    rw [if_neg (by norm_num), Set.Icc.coe_one, projIcc_of_right_le _ (by norm_num)]
    rfl
  · have h1 : (fun p : unitInterval × X => (if (p.1 : ℝ) ≤ 1 / 2 then F (a p.1) else G (b p.1)) p.2) =
        fun p => if (p.1 : ℝ) ≤ 1 / 2 then F (a p.1) p.2 else G (b p.1) p.2 := by
      funext p
      split_ifs <;> rfl
    rw [h1]
    refine Continuous.if_le (hF.comp ((ha.comp continuous_fst).prodMk continuous_snd))
      (hG.comp ((hb.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp => ?_
    have h2 : a p.1 = 1 := by
      simp only [a]
      rw [hp, projIcc_of_right_le _ (by norm_num)]
      rfl
    have h3 : b p.1 = 0 := by
      simp only [b]
      rw [hp, projIcc_of_le_left _ (by norm_num)]
      rfl
    rw [h2, h3, h]
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · exact Or.inl ⟨a t, (if_pos ht).symm⟩
    · exact Or.inr ⟨b t, (if_neg ht).symm⟩

end
