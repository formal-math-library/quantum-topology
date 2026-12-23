/-
Homotopies of classifying maps for all real parameters and on the unit interval.
-/
import Canon.Lemmas.ChernSimons.ConnectionFamilies
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Homotopies of classifying maps on the unit interval

Two classifying maps of a connection are joined by a family with real parameters exactly when they
are joined by one whose parameters run through the unit interval: a smooth change of parameter that
is constant near the ends leads from the one to the other.

## Main results

* `PrincipalBundle.IsConnectionFamily.comp`
* `PrincipalBundle.exists_isConnectionFamily_iff_unitInterval`
-/

open MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace PrincipalBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  {EP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {B : Type} [TopologicalSpace B] {P : PrincipalBundle.{0} G B}
  [ChartedSpace HP P.E]
  {EQ : Type} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] {HQ : Type} [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} {Y : Type} [TopologicalSpace Y] {Q : PrincipalBundle.{0} G Y}
  [ChartedSpace HQ Q.E]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  {EX' : Type} [NormedAddCommGroup EX'] [NormedSpace ℝ EX'] {HX' : Type} [TopologicalSpace HX']
  {IX' : ModelWithCorners ℝ EX' HX'} {X' : Type} [TopologicalSpace X'] [ChartedSpace HX' X']
  {Θ : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G}
  {A : ∀ q : Q.E, TangentSpace IQ q →L[ℝ] GroupLieAlgebra I G}

/-- A smooth change of the parameters gives a family again. -/
theorem IsConnectionFamily.comp {K : X × Q.E → P.E} (hK : IsConnectionFamily IX Θ A K)
    {f : X' → X} (hf : ContMDiff IX' IX ∞ f) :
    IsConnectionFamily IX' Θ A fun z : X' × Q.E => K (f z.1, z.2) := by
  obtain ⟨hs, hv⟩ := (isConnectionFamily_iff_slice hK.1).1 hK
  refine (isConnectionFamily_iff_slice
    (hK.1.comp ((hf.comp contMDiff_fst).prodMk contMDiff_snd))).2 ⟨fun x => hs (f x),
      fun x q v => ?_⟩
  have hq : MDifferentiableAt IX IP (fun x => K (x, q)) (f x) :=
    (hK.1.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  refine Eq.trans (congrArg (Θ (K (f x, q))) ?_) (hv (f x) q (mfderiv IX' IX f x v))
  exact DFunLike.congr_fun (mfderiv_comp x hq (hf.mdifferentiableAt (by simp))) v

/-- **Homotopies on the unit interval.** Two maps are joined by a family of classifying maps with
real parameters exactly when they are joined by one with parameters in the unit interval. -/
theorem exists_isConnectionFamily_iff_unitInterval {F₀ F₁ : Q.E → P.E} :
    (∃ K : ℝ × Q.E → P.E, IsConnectionFamily 𝓘(ℝ, ℝ) Θ A K ∧ (∀ q, K (0, q) = F₀ q) ∧
        ∀ q, K (1, q) = F₁ q) ↔
      ∃ K : unitInterval × Q.E → P.E, IsConnectionFamily (𝓡∂ 1) Θ A K ∧ (∀ q, K (0, q) = F₀ q) ∧
        ∀ q, K (1, q) = F₁ q := by
  refine ⟨fun ⟨K, hK, h0, h1⟩ => ⟨_, hK.comp contMDiff_subtypeVal_Icc, h0, h1⟩,
    fun ⟨K, hK, h0, h1⟩ => ?_⟩
  let ρ (t : ℝ) : unitInterval := ⟨t.smoothTransition, Real.smoothTransition.nonneg t,
    Real.smoothTransition.le_one t⟩
  have hρ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ ρ :=
    contMDiff_iff_comp_subtypeVal_Icc.2 ⟨Real.smoothTransition.continuous.subtype_mk _,
      Real.smoothTransition.contDiff.contMDiff⟩
  have e0 : ρ 0 = 0 := Subtype.ext Real.smoothTransition.zero
  have e1 : ρ 1 = 1 := Subtype.ext Real.smoothTransition.one
  exact ⟨_, hK.comp hρ, fun q => by simpa only [e0] using h0 q,
    fun q => by simpa only [e1] using h1 q⟩

end PrincipalBundle
