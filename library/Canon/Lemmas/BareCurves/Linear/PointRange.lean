/-
The range of the operators of a bundle along a curve on sections that vanish at given points.
-/
import Canon.Lemmas.BareCurves.Linear.FormRange
import Canon.Lemmas.BareCurves.Linear.Realisation

/-!
# The range of the operators of a bundle along a curve

## Main results

* `BareCurves.exists_bundleOperator_add_eq_of_finite`: every form is the image of a section that
  vanishes at given points, up to a form with small support.
* `BareCurves.exists_bundleOperator_add_eq`: the same without points.
-/

open Set SkeinCount
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {π : S → E →L[ℝ] E} {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}

/-- **Every form is the image of a section** that vanishes at given points, up to a form with
support in a given open set that meets all components. -/
theorem exists_bundleOperator_add_eq_of_finite (hu : IsBorderedCurve J i u)
    (hπ : IsSubbundle J i u π) (hA : A ∈ bundlePotentials J u π) {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) {P : Set S} (hP : P.Finite)
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hf : f ∈ bundleForms J u π) :
    ∃ w ∈ bundleSections i u π, (∀ p ∈ P, w p = 0) ∧ ∃ h ∈ bundleForms J u π, tsupport h ⊆ O ∧
      ∀ p, bundleOperator J u π A w p + h p = f p := by
  obtain ⟨n, a, b, h1, h2, h3, h4, h5⟩ := exists_isSummand hu hπ
  have h : IsSummand J i u π a b := ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨B, hB, -, hb, -⟩ := h.exists_potential hu hπ hA
  obtain ⟨W, V, _, _, _, _, _, _, R, L, hL, hc, hd⟩ := exists_dbarRealisation S n
  obtain ⟨z, hz, hzP, g, hg, hgO, hzg⟩ := exists_dbar_add_eq_of_finite R hL hc (fun f ε hε =>
    let ⟨_, g, _, hg⟩ := hd f ε hε
    ⟨g, hg⟩) ⟨B, hB⟩ hO hne hP (h.toForm hu ⟨f, hf⟩).2
  refine ⟨_, (h.toSection hu ⟨z, hz⟩).2, fun p hp => ?_, _, (h.toBundleForm hu ⟨g, hg⟩).2,
    (closure_mono (Function.support_subset_iff'.2 fun p hp => ?_)).trans hgO,
    fun p => ContinuousLinearMap.ext fun v => ?_⟩
  · change b p (z p) = 0
    rw [hzP p hp, map_zero]
  · change (b p).comp (g p) = 0
    rw [Function.notMem_support.1 hp, ContinuousLinearMap.comp_zero]
  · have h6 : dbar z p v + B p (z p) v + g p v = a p (f p v) :=
      congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) => L v) (hzg p)
    refine (congrArg (· + b p (g p v)) (hb z hz.1 p v)).symm.trans ?_
    rw [← map_add, h6, (h3 p _).1, (hf.2 p v).1]

/-- Every form is the image of a section up to a form with support in a given open set that meets
all components. -/
theorem exists_bundleOperator_add_eq (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hA : A ∈ bundlePotentials J u π) {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty)
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hf : f ∈ bundleForms J u π) :
    ∃ w ∈ bundleSections i u π, ∃ h ∈ bundleForms J u π, tsupport h ⊆ O ∧
      ∀ p, bundleOperator J u π A w p + h p = f p :=
  let ⟨w, hw, _, h⟩ := exists_bundleOperator_add_eq_of_finite hu hπ hA hO hne finite_empty hf
  ⟨w, hw, h⟩

end BareCurves
