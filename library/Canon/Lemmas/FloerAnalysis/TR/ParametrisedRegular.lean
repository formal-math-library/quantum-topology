/-
Regular parameters of a family of Fredholm problems with finitely many parameters.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Canon.Lemmas.FloerAnalysis.SS.Straightening
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Regular parameters in a finite dimensional family

Let `F` be a smooth map on an open subset of `P × W`, with `P` finite dimensional, whose
derivative at a zero is onto and whose derivative in the direction of `W` there has finite
dimensional kernel.  Near that zero the parameters `c` for which some zero of `F (c, ·)` has a
derivative that is not onto form a null set.

## Main result

* `FloerAnalysis.exists_nhds_null_singular_parameters`
-/

open Set Function MeasureTheory
open scoped ContDiff

namespace FloerAnalysis

variable {P W L : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

omit [CompleteSpace W] [CompleteSpace L] in
/-- A map on `P × W` whose restriction to `W` has finite dimensional kernel has finite
dimensional kernel, when `P` is finite dimensional. -/
theorem finiteDimensional_ker_of_comp_inr (A : P × W →L[ℝ] L)
    [FiniteDimensional ℝ (A.comp (ContinuousLinearMap.inr ℝ P W)).ker] :
    FiniteDimensional ℝ A.ker := by
  let f : A.ker →ₗ[ℝ] P := (LinearMap.fst ℝ P W).comp A.ker.subtype
  let g : f.ker →ₗ[ℝ] (A.comp (ContinuousLinearMap.inr ℝ P W)).ker :=
    ((LinearMap.snd ℝ P W).comp (A.ker.subtype.comp f.ker.subtype)).codRestrict _ fun v => by
      have h1 : (v.1.1).1 = 0 := v.2
      have h2 : A v.1.1 = 0 := v.1.2
      change A (0, (v.1.1).2) = 0
      rwa [← h1, Prod.mk.eta]
  have hg : Injective g := fun v w h => by
    have h1 : (v.1.1).1 = 0 := v.2
    have h2 : (w.1.1).1 = 0 := w.2
    exact Subtype.ext (Subtype.ext (Prod.ext (h1.trans h2.symm) (congrArg Subtype.val h)))
  have : Module.Finite ℝ f.ker := Module.Finite.of_injective g hg
  have : Module.Finite ℝ (A.ker ⧸ f.ker) := Module.Finite.equiv f.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient f.ker

/-- **Regular parameters.**  Near a zero at which the derivative of `F` is onto and its part in
`W` has finite dimensional kernel, the parameters with a zero at which the part in `W` is not
onto form a null set. -/
theorem exists_nhds_null_singular_parameters [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] {U : Set (P × W)} (hU : IsOpen U) {F : P × W → L}
    (hF : ContDiffOn ℝ ∞ F U) {z₀ : P × W} (hz₀ : z₀ ∈ U)
    (hsurj : Surjective (fderiv ℝ F z₀))
    [FiniteDimensional ℝ ((fderiv ℝ F z₀).comp (ContinuousLinearMap.inr ℝ P W)).ker] :
    ∃ N : Set (P × W), IsOpen N ∧ z₀ ∈ N ∧ N ⊆ U ∧ μ (Prod.fst '' {z ∈ N | F z = 0 ∧
      ¬ Surjective ((fderiv ℝ F z).comp (ContinuousLinearMap.inr ℝ P W))}) = 0 := by
  have := finiteDimensional_ker_of_comp_inr (fderiv ℝ F z₀)
  obtain ⟨Φ, hz₀Φ, hsub, -, hsymm, hfst, -, honto⟩ := exists_straightening (r := ∞) (by simp) hU hF
    hz₀ (LinearMap.range_eq_top.2 hsurj) (Submodule.ClosedComplemented.of_finiteDimensional _)
  let K := (fderiv ℝ F z₀).ker
  let O : Set K := {κ | ((0 : L), κ) ∈ Φ.target}
  have hO : IsOpen O := Φ.open_target.preimage (by fun_prop)
  let g : K → P := fun κ => (Φ.symm (0, κ)).1
  have hg : ContDiffOn ℝ (Module.finrank ℝ K + 1 : ℕ) g O :=
    ((contDiff_fst.comp_contDiffOn hsymm).comp (contDiff_prodMk_right (0 : L)).contDiffOn
      fun κ hκ => hκ).of_le (by exact_mod_cast le_top)
  have hnull := MorseSard.addHaar_image_not_surjective_fderiv_eq_zero μ
    (r := Module.finrank ℝ K + 1)
    (by omega) (by omega) hO hg
  refine ⟨Φ.source, Φ.open_source, hz₀Φ, hsub, measure_mono_null ?_ hnull⟩
  rintro _ ⟨z, ⟨hzN, hz0, hzD⟩, rfl⟩
  have hΦ : Φ z = (0, (Φ z).2) := Prod.ext ((hfst z hzN).trans hz0) rfl
  have hmem : ((0 : L), (Φ z).2) ∈ Φ.target := hΦ ▸ Φ.map_source hzN
  have hback : Φ.symm (0, (Φ z).2) = z := by rw [← hΦ, Φ.left_inv hzN]
  refine ⟨(Φ z).2, ⟨hmem, fun hs => hzD fun l => ?_⟩, congrArg Prod.fst hback⟩
  set p : L × K := ((0 : L), (Φ z).2) with hp
  have hS : HasFDerivAt Φ.symm (fderiv ℝ Φ.symm p) p :=
    ((hsymm.contDiffAt (Φ.open_target.mem_nhds hmem)).differentiableAt (by simp)).hasFDerivAt
  have hFd : HasFDerivAt F (fderiv ℝ F z) (Φ.symm p) := by
    rw [hback]
    exact ((hF.contDiffAt (hU.mem_nhds (hsub hzN))).differentiableAt (by simp)).hasFDerivAt
  have heq : (fderiv ℝ F z).comp (fderiv ℝ Φ.symm p) = ContinuousLinearMap.fst ℝ L K := by
    refine (hFd.comp p hS).unique ((hasFDerivAt_fst).congr_of_eventuallyEq ?_)
    filter_upwards [Φ.open_target.mem_nhds hmem] with q hq
    rw [comp_apply, ← hfst _ (Φ.map_target hq), Φ.right_inv hq]
  have hgd : fderiv ℝ g (Φ z).2 = ((ContinuousLinearMap.fst ℝ P W).comp
      (fderiv ℝ Φ.symm p)).comp (ContinuousLinearMap.inr ℝ L K) :=
    ((hasFDerivAt_fst.comp p hS).comp (Φ z).2 (hasFDerivAt_prodMk_right (0 : L) _)).fderiv
  obtain ⟨u, hu⟩ := honto z hzN l
  obtain ⟨δ, hδ⟩ := hs u.1
  rw [hgd] at hδ
  set v : P × W := fderiv ℝ Φ.symm p (0, δ) with hv
  have hv0 : fderiv ℝ F z v = 0 := by
    have h := congrArg (fun T : L × K →L[ℝ] L => T (0, δ)) heq
    simpa using h
  have hv1 : v.1 = u.1 := by simpa [hv] using hδ
  refine ⟨(u - v).2, ?_⟩
  have h : ((0 : P), (u - v).2) = u - v := Prod.ext (by simp [hv1]) rfl
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, h, map_sub, hu, hv0,
    sub_zero]

end FloerAnalysis
