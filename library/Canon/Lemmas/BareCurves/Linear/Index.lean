/-
The index of the operators of the normal bundle of a holomorphic curve.
-/
import Canon.Lemmas.BareCurves.Linear.BundleRealisation
import Canon.Lemmas.BareCurves.Linear.FlatFrames
import Canon.Lemmas.BareCurves.Linear.FlatIndex
import Canon.Lemmas.BareCurves.Linear.NormalBundle
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm

/-!
# The index of the normal operators

Along a holomorphic curve with a complex volume form that is real on the threefold at the boundary,
the normal bundle has an operator with flat frames, whose index is zero.  The other operators of the
bundle are joined to it by a path of Fredholm operators.

## Main result

* `BareCurves.index_eq_zero`: the operators of the normal bundle have the index zero.
-/

open Manifold Set SkeinCount SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {π : S → E →L[ℝ] E} {I : S → E →L[ℝ] E}

/-- **The index of the operators of a bundle** does not depend on the term of order zero. -/
theorem index_operatorMap_eq (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    {A A' : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hA : A ∈ bundlePotentials J u π)
    (hA' : A' ∈ bundlePotentials J u π) :
    (operatorMap hu hπ hA).index = (operatorMap hu hπ hA').index := by
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hR, hL, -⟩ := exists_bundleRealisation hu hπ
  obtain rfl : U0 = sectionSpace hu π := SetLike.coe_injective hU
  obtain rfl : T0 = formSpace hu π := SetLike.coe_injective hT
  have hmem (t : ℝ) : (fun p => A p + t • (A' p - A p)) ∈ bundlePotentials J u π := fun w hw =>
    (formSpace hu π).add_mem (hA w hw) ((formSpace hu π).smul_mem t
      ((formSpace hu π).sub_mem (hA' w hw) (hA w hw)))
  let B (t : ℝ) : bundlePotentials J u π := ⟨_, hmem t⟩
  have hc : Continuous fun t => L (B t) := hL B fun w hw => by
    have h1 := (hA w hw).1.comp (contMDiff_snd (I := 𝓘(ℝ)) (J := (𝓡∂ 2).tangent) (M := ℝ))
    have h2 := ((formSpace hu π).sub_mem (hA' w hw) (hA w hw)).1.comp
      (contMDiff_snd (I := 𝓘(ℝ)) (J := (𝓡∂ 2).tangent) (M := ℝ))
    exact (contMDiff_field_add h1 (contMDiff_field_mul contMDiff_fst h2)).continuous
  have h0 : (B 0).1 = A := funext fun p =>
    (congrArg (A p + ·) (zero_smul ℝ (A' p - A p))).trans (add_zero _)
  have h1 : (B 1).1 = A' := funext fun p =>
    (congrArg (A p + ·) (one_smul ℝ (A' p - A p))).trans (add_sub_cancel _ _)
  have h2 (t : ℝ) {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hB : (B t).1 = A)
      (hA : A ∈ bundlePotentials J u π) :
      (L (B t)).toLinearMap.index = (operatorMap hu hπ hA).index := by
    subst hB
    exact R.index_eq (hR _).1 (hR _).2 fun w => rfl
  rw [← h2 0 h0, ← h2 1 h1]
  exact (isFredholm_index_eq_of_preconnected hc (fun t => ⟨(hR _).2.finite_ker,
    (hR _).2.isClosed_range⟩) (t₀ := 1) (hR _).2 0).2

/-- **The operators of the normal bundle have the index zero.** -/
theorem index_eq_zero (hu : IsBorderedCurve J i u) (hI : IsNormalRotation J u I)
    {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolume J i u Ω)
    {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : A ∈ bundlePotentials J u (fun p => -(I p).comp (I p))) {U0 : Submodule ℝ (S → E)}
    {T0 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
    (hU : (U0 : Set (S → E)) = normalSections u i I)
    (hT : (T0 : Set _) = bundleForms J u (fun p => -(I p).comp (I p))) {Q : Set ((S → E) → ℝ)}
    {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : Realisation U0 T0 Q W V) {L : W →L[ℝ] V}
    (hL : R.Realises (bundleOperator J u (fun p => -(I p).comp (I p)) A) L) (hF : IsFredholm L) :
    L.toLinearMap.index = 0 := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI
  obtain rfl : U0 = sectionSpace hu _ := SetLike.coe_injective (hU.trans hsec)
  obtain rfl : T0 = formSpace hu _ := SetLike.coe_injective hT
  obtain ⟨A₀, hA₀, hflat⟩ := exists_flatFrames hu hI hΩ
  rw [R.index_eq hL hF (D₀ := operatorMap hu hπ hA) fun w => rfl, index_operatorMap_eq hu hπ hA hA₀]
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hR, -, hd, hc, -⟩ :=
    exists_bundleRealisation hu hπ
  obtain rfl : U0 = sectionSpace hu _ := SetLike.coe_injective hU
  obtain rfl : T0 = formSpace hu _ := SetLike.coe_injective hT
  obtain ⟨h1, h2⟩ := hR ⟨A₀, hA₀⟩
  rw [← R.index_eq h1 h2 (D₀ := operatorMap hu hπ hA₀) fun w => rfl]
  exact index_eq_zero_of_flat hu hπ (neg_comp_apply_eq_zero_iff hI) hΩ hA₀ (hsec ▸ hflat) R h1 h2
    hd hc

end BareCurves
