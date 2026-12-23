/-
Functionals on forms with values in a bundle with flat frames.
-/
import Canon.Lemmas.BareCurves.Linear.BundleFunctions
import Canon.Lemmas.BareCurves.Linear.ChartIntegral
import Canon.Lemmas.BareCurves.Linear.ComplexVolume
import Canon.Lemmas.BareCurves.Linear.LocalDensity
import Canon.Lemmas.BareCurves.Linear.TangentLines

/-!
# Functionals that kill the range of an operator with flat frames

Let a bundle along a curve have, near a point, a frame that its operator kills, together with the
image of the frame under the complex structure.  Then a functional on forms that kills the range of
the operator is, near this point, the pairing with a section that the operator kills.

## Main definitions

* `BareCurves.pairMap`: the combinations of two fields with complex coefficients.
* `BareCurves.frameCoefficients`: the coefficients of vectors in a frame.
* `BareCurves.chartPairing`: the pairing of a form and a field in a chart.

## Main results

* `BareCurves.bundleOperator_pairMap`: the operator on combinations of the frame.
* `BareCurves.exists_local_section`: the section of a functional near a point.
-/

open Manifold Filter MeasureTheory Metric Set SkeinCount SingularInstanton
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

section Pair

variable {S : Type} {u : S → X} {e : Fin 2 → S → E}

/-- The combinations of two fields along a curve with complex coefficients. -/
def pairMap (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (u : S → X)
    (e : Fin 2 → S → E) (p : S) : (Fin 2 → ℂ) →L[ℝ] E :=
  coordMap (fun k => e k p) fun k => structureAt J (u p) (e k p)

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
theorem pairMap_apply (p : S) (z : Fin 2 → ℂ) : pairMap J u e p z =
    (z 0).re • e 0 p + (z 0).im • structureAt J (u p) (e 0 p) +
      ((z 1).re • e 1 p + (z 1).im • structureAt J (u p) (e 1 p)) := by
  rw [pairMap, coordMap_apply, Fin.sum_univ_two]

/-- The combinations depend complex linearly on the coefficients. -/
theorem pairMap_I_smul (hJ : IsAlmostComplexStructure J) (p : S) (z : Fin 2 → ℂ) :
    pairMap J u e p (Complex.I • z) = structureAt J (u p) (pairMap J u e p z) := by
  simp only [pairMap_apply, Pi.smul_apply, smul_eq_mul, map_add, map_smul,
    structureAt_structureAt hJ, Complex.I_mul_re, Complex.I_mul_im]
  module

end Pair

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  {u : S → X} {π : S → E →L[ℝ] E} {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
  {e : Fin 2 → S → E}

theorem isSmoothAlong_pairMap (hu : IsBorderedCurve J i u)
    (he : ∀ k, IsSmoothAlong u (e k)) (c : Fin 2 → ℂ) :
    IsSmoothAlong u fun p => pairMap J u e p c := by
  have h (k : Fin 2) := contMDiff_field_add (contMDiff_field_smul (c k).re (he k))
    (contMDiff_field_smul (c k).im (isSmoothAlong_structureAt hu (he k)))
  exact (contMDiff_field_add (h 0) (h 1)).congr fun p => congrArg _ (pairMap_apply p c)

omit [IsManifold 𝓘(ℝ, E) ∞ X] [ChartedSpace (EuclideanHalfSpace 2) S] [TopologicalSpace S] in
/-- The combinations of fields with values in a bundle are in the bundle. -/
theorem apply_pairMap {p : S} (hπ : ∀ x, π p (structureAt J (u p) x) = structureAt J (u p) (π p x))
    (hp : ∀ k, π p (e k p) = e k p) (c : Fin 2 → ℂ) :
    π p (pairMap J u e p c) = pairMap J u e p c := by
  simp only [pairMap_apply, map_add, map_smul, hπ, hp]

/-- **The operator on combinations of fields** that it kills is the operator on functions. -/
theorem bundleOperator_pairMap [BorderedRiemannSurface S] (hu : IsBorderedCurve J i u)
    (hπ : IsSubbundle J i u π) (he : ∀ k, IsSmoothAlong u (e k)) {p : S}
    (hp : ∀ k, π p (e k p) = e k p) {z : S → Fin 2 → ℂ}
    (hD : z p = 0 ∨ ∀ k, bundleOperator J u π A (e k) p = 0 ∧
      bundleOperator J u π A (fun r => structureAt J (u r) (e k r)) p = 0)
    (hz : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) z p)
    (v : EuclideanSpace ℝ (Fin 2)) :
    bundleOperator J u π A (fun r => pairMap J u e r (z r)) p v = pairMap J u e p (dbar z p v) := by
  have hs := isSmoothAlong_pairMap hu he
  have hJ (k : Fin 2) := isSmoothAlong_structureAt hu (he k)
  have h2 : linearisedEquation J u (fun r => pairMap J u e r (z p)) p =
      (z p 0).re • linearisedEquation J u (e 0) p +
        (z p 0).im • linearisedEquation J u (fun r => structureAt J (u r) (e 0 r)) p +
      ((z p 1).re • linearisedEquation J u (e 1) p +
        (z p 1).im • linearisedEquation J u (fun r => structureAt J (u r) (e 1 r)) p) := by
    have h (k : Fin 2) (a b : ℝ) :=
      (linearisedEquation_add (J := J) (contMDiff_field_smul a (he k))
        (contMDiff_field_smul b (hJ k)) p).trans
          (congrArg₂ (· + ·) (linearisedEquation_smul (he k) a p)
            (linearisedEquation_smul (hJ k) b p))
    have h' (k : Fin 2) (a b : ℝ) := contMDiff_field_add (contMDiff_field_smul a (he k))
      (contMDiff_field_smul b (hJ k))
    exact (congrArg (linearisedEquation J u · p) (funext fun r => pairMap_apply r (z p))).trans
      ((linearisedEquation_add (h' 0 _ _) (h' 1 _ _) p).trans
        (congrArg₂ (· + ·) (h 0 _ _) (h 1 _ _)))
  have h3 : bundleOperator J u π A (fun r => pairMap J u e r (z r)) p v =
    π p (linearisedEquation J u (fun r => pairMap J u e r (z r)) p v) +
      A p (pairMap J u e p (z p)) v := rfl
  have h4 : pairMap J u e p (dbar z p v) = pairMap J u e p (mvfderiv (𝓡∂ 2) z p v) +
      structureAt J (u p) (pairMap J u e p (mvfderiv (𝓡∂ 2) z p (turn v))) :=
    (map_add (pairMap J u e p) _ _).trans
      (congrArg _ (pairMap_I_smul hu.isAlmostComplexStructure p _))
  rw [h3, linearisedEquation_clm_apply hs hz v, h2, pairMap_apply p (z p), h4]
  simp only [map_add, map_smul, add_apply, smul_apply, hπ.map_structure,
    apply_pairMap (hπ.map_structure p) hp]
  rcases hD with h | hD
  · simp [h]
  have h5 (k : Fin 2) : π p (linearisedEquation J u (e k) p v) + A p (e k p) v = 0 :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v) (hD k).1
  have h6 (k : Fin 2) : π p (linearisedEquation J u (fun r => structureAt J (u r) (e k r)) p v) +
      A p (structureAt J (u p) (e k p)) v = 0 :=
    congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v) (hD k).2
  linear_combination (norm := module) (z p 0).re • h5 0 + (z p 0).im • h6 0 + (z p 1).re • h5 1 +
    (z p 1).im • h6 1

/-- Real combinations of sections with the boundary condition satisfy it. -/
theorem pairMap_mem_bundleSections [BorderedRiemannSurface S] (hu : IsBorderedCurve J i u)
    (hπ : IsSubbundle J i u π) (he : ∀ k, e k ∈ bundleSections i u π) {z : S → Fin 2 → ℂ}
    (hz : z ∈ realFunctions S 2) : (fun p => pairMap J u e p (z p)) ∈ bundleSections i u π := by
  refine ⟨contMDiff_field_of_apply (isSmoothAlong_pairMap hu fun k => (he k).1) contMDiff_id hz.1,
    fun p => apply_pairMap (hπ.map_structure p) (fun k => (he k).2.1 p) _, fun p hp => ?_⟩
  obtain ⟨m, hm, v, hv⟩ := (he 0).2.2 p hp
  obtain ⟨m', hm', v', hv'⟩ := (he 1).2.2 p hp
  obtain rfl := hu.isSmoothEmbedding.isEmbedding.injective (hm.trans hm'.symm)
  refine ⟨m, hm, (z p 0).re • v + (z p 1).re • v', ?_⟩
  simp only [pairMap_apply, hz.2 p hp, hv, hv', map_add, map_smul, zero_smul, add_zero]

/-- Pairs of forms as forms with values in a bundle. -/
def pairForm [BorderedRiemannSurface S] (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (he : ∀ k, IsSmoothAlong u (e k)) (hp : ∀ k p, π p (e k p) = e k p) :
    antilinearForms S 2 →ₗ[ℝ] formSpace hu π where
  toFun g := ⟨fun p => (pairMap J u e p).comp (g.1 p), contMDiff_field_of_apply
    (isSmoothAlong_pairMap hu he) (Bundle.contMDiff_proj _) g.2.1, fun p v =>
      ⟨apply_pairMap (hπ.map_structure p) (fun k => hp k p) _, by
        rw [ContinuousLinearMap.comp_apply, g.2.2 p v, neg_smul, map_neg,
          pairMap_I_smul hu.isAlmostComplexStructure]
        rfl⟩⟩
  map_add' _ _ := Subtype.ext (funext fun _ => ContinuousLinearMap.comp_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => ContinuousLinearMap.comp_smul _ _ _)

/-- Continuous families of pairs of forms give continuous families. -/
theorem continuous_pairForm [BorderedRiemannSurface S] (hu : IsBorderedCurve J i u)
    (hπ : IsSubbundle J i u π) (he : ∀ k, IsSmoothAlong u (e k))
    (hp : ∀ k p, π p (e k p) = e k p) {Θ : Type} [TopologicalSpace Θ] {g : Θ → antilinearForms S 2}
    (hg : Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S => (g q.1).1 q.2.1 q.2.2) :
    Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S =>
      (⟨u q.2.1, (pairForm hu hπ he hp (g q.1)).1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X) :=
  (contMDiff_field_of_apply (isSmoothAlong_pairMap hu he) (K := (𝓡∂ 2).prod 𝓘(ℝ, Fin 2 → ℂ))
    contMDiff_fst contMDiff_snd).continuous.comp
      ((contMDiff_tangentProj.continuous.comp continuous_snd).prodMk hg)

/-- A smooth vector field with support in a chart that is the unit vector near `q`. -/
theorem exists_eventually_eq_unitVector [BorderedRiemannSurface S] (q : S) :
    ∃ x : S → EuclideanSpace ℝ (Fin 2), ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      (fun p => (⟨p, x p⟩ : TangentBundle (𝓡∂ 2) S)) ∧
        tsupport x ⊆ (extChartAt (𝓡∂ 2) q).source ∧ ∀ᶠ p in 𝓝 q, x p = unitVector q p := by
  obtain ⟨ψ⟩ : Nonempty (SmoothBumpFunction (𝓡∂ 2) q) := inferInstance
  refine ⟨fun p => ψ p • unitVector q p, ?_, ?_, ?_⟩
  · refine ContMDiffOn.smul_section_of_tsupport (V := TangentSpace (𝓡∂ 2)) (s := unitVector q)
      ψ.contMDiff.contMDiffOn (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2))
        q).open_baseSet ?_ ?_
    · rw [TangentBundle.trivializationAt_baseSet]
      exact ψ.tsupport_subset_chartAt_source
    · refine (Bundle.Trivialization.contMDiffOn_section_baseSet_iff _).2 ?_
      refine (contMDiffOn_const (c := planeEquiv.symm 1)).congr fun p hp => ?_
      have hp' : p ∈ (extChartAt (𝓡∂ 2) q).source := by
        rw [extChartAt_source]
        exact hp
      exact (tangentCoordChange_comp ⟨⟨hp', mem_extChartAt_source _⟩, hp'⟩).trans
        (tangentCoordChange_self hp')
  · rw [extChartAt_source]
    exact (tsupport_smul_subset_left ψ (unitVector q)).trans ψ.tsupport_subset_chartAt_source
  · filter_upwards [ψ.eventuallyEq_one] with p hp
    rw [hp, Pi.one_apply, one_smul]

section Coefficients

variable {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ} {d : S → E}

/-- The values of the volume form on smooth fields are smooth. -/
theorem contMDiff_volume (hΩ : IsRealVolume J i u Ω) {a b c : S → E} (ha : IsSmoothAlong u a)
    (hb : IsSmoothAlong u b) (hc : IsSmoothAlong u c) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => Ω p ![a p, b p, c p] := by
  refine (hΩ.contMDiff ![a, b, c] fun k => ?_).congr fun p => congrArg (Ω p) (funext fun k => ?_)
  · fin_cases k
    exacts [ha, hb, hc]
  · fin_cases k <;> rfl

/-- The coefficients of vectors in a frame, by Cramer's rule. -/
def frameCoefficients (Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ) (d : S → E) (e : Fin 2 → S → E) (p : S) :
    E →L[ℝ] (Fin 2 → ℂ) :=
  .pi fun k => (Ω p).toContinuousMultilinearMap.toContinuousLinearMap ![d p, e 0 p, e 1 p] k.succ

omit [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] in
theorem frameCoefficients_apply (p : S) (y : E) (k : Fin 2) : frameCoefficients Ω d e p y k =
    Ω p (Function.update ![d p, e 0 p, e 1 p] k.succ y) := rfl

/-- The coefficients of smooth fields are smooth. -/
theorem contMDiff_frameCoefficients (hΩ : IsRealVolume J i u Ω) (hd : IsSmoothAlong u d)
    (he : ∀ k, IsSmoothAlong u (e k)) {w : S → E} (hw : IsSmoothAlong u w) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 2 → ℂ) ∞ fun p => frameCoefficients Ω d e p (w p) := by
  refine contMDiff_pi_space.2 fun k => ?_
  refine (hΩ.contMDiff (Function.update ![d, e 0, e 1] k.succ w) fun l => ?_).congr fun p => ?_
  · rcases eq_or_ne l k.succ with rfl | hl
    · rwa [Function.update_self]
    · rw [Function.update_of_ne hl]
      fin_cases l
      exacts [hd, he 0, he 1]
  · refine congrArg (Ω p) (funext fun l => ?_)
    rcases eq_or_ne l k.succ with rfl | hl
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hl, Function.update_of_ne hl]
      fin_cases l <;> rfl

/-- The coefficients depend complex linearly on the vector. -/
theorem frameCoefficients_structure (hΩ : IsRealVolume J i u Ω) (p : S) (y : E) :
    frameCoefficients Ω d e p (structureAt J (u p) y) =
      Complex.I • frameCoefficients Ω d e p y := by
  funext k
  have h := apply_update_structure (hΩ.map_structure p) k.succ
    (Function.update ![d p, e 0 p, e 1 p] k.succ y)
  simpa [frameCoefficients_apply] using h

/-- **The coefficients of a vector** in a bundle with a frame. -/
theorem pairMap_frameCoefficients (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hΩ : IsRealVolume J i u Ω) {p : S} (hp : ∀ k, π p (e k p) = e k p) (hd : π p (d p) = 0)
    (h1 : Ω p ![d p, e 0 p, e 1 p] = 1) {y : E} (hy : π p y = y) :
    pairMap J u e p (frameCoefficients Ω d e p y) = y := by
  obtain ⟨z, rfl⟩ := surjective_coordMap (hΩ.map_structure p) hu.finrank_eq (h1 ▸ one_ne_zero) y
  have h2 : frameCoefficients Ω d e p (coordMap ![d p, e 0 p, e 1 p]
      (fun l => structureAt J (u p) (![d p, e 0 p, e 1 p] l)) z) = fun k => z k.succ := by
    funext k
    rw [frameCoefficients_apply, apply_update_coordMap_self (hΩ.map_structure p), h1, mul_one]
  rw [h2, ← hy, coordMap_apply, pairMap_apply, Fin.sum_univ_three]
  simp [hπ.map_structure, hp, hd]

/-- The coefficients of a form, as a pair of forms. -/
def coefficientForm [BorderedRiemannSurface S] [FiniteDimensional ℝ E] (hu : IsBorderedCurve J i u)
    (hΩ : IsRealVolume J i u Ω) (hd : IsSmoothAlong u d) (he : ∀ k, IsSmoothAlong u (e k))
    (f : formSpace hu π) : antilinearForms S 2 :=
  ⟨fun p => (frameCoefficients Ω d e p).comp (f.1 p), contMDiff_apply_field hu.contMDiff
    (fun _ => contMDiff_frameCoefficients hΩ hd he) (Bundle.contMDiff_proj _) f.2.1, fun p v => by
      rw [ContinuousLinearMap.comp_apply, (f.2.2 p v).2, map_neg, frameCoefficients_structure hΩ,
        neg_smul]
      rfl⟩

end Coefficients

/-- The pairing of a form with values in a bundle and a field, integrated in the chart at `q`. -/
def chartPairing [BorderedRiemannSurface S] (u : S → X) (Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ) (q : S)
    (f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (w : S → E) : ℝ :=
  chartArea q fun p v => (Ω p ![curveDeriv u p v, f p v, w p]).re

/-- **The section of a functional near a point.** -/
theorem exists_local_section [BorderedRiemannSurface S] [FiniteDimensional ℝ E] [CompactSpace S]
    {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ} (hu : IsBorderedCurve J i u) (hπ : IsSubbundle J i u π)
    (hπu : ∀ p v, π p (curveDeriv u p v) = 0) (hΩ : IsRealVolume J i u Ω) {q : S}
    (he : ∀ k, e k ∈ bundleSections i u π)
    (hD : ∀ᶠ p in 𝓝 q, (∀ k, bundleOperator J u π A (e k) p = 0 ∧
      bundleOperator J u π A (fun r => structureAt J (u r) (e k r)) p = 0) ∧
        ∀ v, Ω p ![curveDeriv u p v, e 0 p, e 1 p] = chartDeriv q p v)
    {φ : formSpace hu π →ₗ[ℝ] ℝ}
    (hφ : ∀ {Θ : Type} [TopologicalSpace Θ] (f : Θ → formSpace hu π),
      (Continuous fun q : Θ × TangentBundle (𝓡∂ 2) S =>
        (⟨u q.2.1, (f q.1).1 q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) → Continuous fun τ => φ (f τ))
    (hker : ∀ w ∈ bundleSections i u π, ∀ f : formSpace hu π,
      f.1 = bundleOperator J u π A w → φ f = 0) :
    ∃ w ∈ bundleSections i u π, ∃ N ∈ 𝓝 q, (∀ p ∈ N, bundleOperator J u π A w p = 0) ∧
      ∀ f : formSpace hu π, tsupport f.1 ⊆ N ∩ (𝓡∂ 2).interior S →
        φ f = chartPairing u Ω q f.1 w := by
  have hes (k : Fin 2) := (he k).1
  have hep (k : Fin 2) := (he k).2.1
  have hw0 {w : S → Fin 2 → ℂ} (hw : w ∈ realFunctions S 2) (hwN : tsupport w ⊆
      {p | ∀ k, bundleOperator J u π A (e k) p = 0 ∧
        bundleOperator J u π A (fun r => structureAt J (u r) (e k r)) p = 0}) (p : S)
      (v : EuclideanSpace ℝ (Fin 2)) : pairMap J u e p (dbar w p v) =
        bundleOperator J u π A (fun r => pairMap J u e r (w r)) p v := by
    refine (bundleOperator_pairMap hu hπ hes (fun k => hep k p) ?_
      (hw.1.mdifferentiable (by simp) p) v).symm
    by_cases hp : p ∈ tsupport w
    · exact .inr (hwN hp)
    · exact .inl (image_eq_zero_of_notMem_tsupport hp)
  obtain ⟨r, hr, hrq, H, hH, hg'⟩ := exists_densities (q := q)
    (T := φ ∘ₗ pairForm hu hπ hes hep) (N := {p | ∀ k, bundleOperator J u π A (e k) p = 0 ∧
      bundleOperator J u π A (fun r => structureAt J (u r) (e k r)) p = 0})
    (fun f hf => hφ _ (continuous_pairForm hu hπ hes hep hf))
    (fun w hw hwN f hf => hker _ (pairMap_mem_bundleSections hu hπ he hw) _ (funext fun p =>
      ContinuousLinearMap.ext fun v => (congrArg (fun g => pairMap J u e p (g p v)) hf).trans
        (hw0 hw hwN p v))) (hD.mono fun p hp => hp.1)
  obtain ⟨ξ, hξ, hξr, hξH⟩ := exists_realFunction_eq (n := 2) hr hrq (H := ![fun z => -H 1 z, H 0])
    (Fin.forall_fin_two.2 ⟨⟨(hH 1).1.neg, fun z hz h => by simp [(hH 1).2 z hz h]⟩, hH 0⟩)
  obtain ⟨x, hx, -, hxq⟩ := exists_eventually_eq_unitVector q
  have hd := isSmoothAlong_curveDeriv hu.contMDiff hx
  set d : S → E := fun p => curveDeriv u p (x p) with hd'
  have hqs := mem_extChartAt_source (I := 𝓡∂ 2) q
  have hN : ∀ᶠ p in 𝓝 q, p ∈ (extChartAt (𝓡∂ 2) q).source ∧
      chartCoord q p ∈ ball (chartCoord q q) (r / 3) :=
    Filter.inter_mem ((isOpen_extChartAt_source q).mem_nhds hqs)
      ((contMDiffAt_chartCoord hqs).continuousAt.preimage_mem_nhds
        (ball_mem_nhds _ (by positivity)))
  refine ⟨_, pairMap_mem_bundleSections hu hπ he hξr, _, (hN.and hxq).and hD,
    fun p ⟨⟨⟨hps, hpr⟩, _⟩, hpD, _⟩ => ContinuousLinearMap.ext fun v => ?_, fun f hf => ?_⟩
  · rw [bundleOperator_pairMap hu hπ hes (fun k => hep k p) (.inr hpD)
      (hξr.1.mdifferentiable (by simp) p), dbar_ofChart hξ, formOfChart_apply, ofChart_apply hps,
      (hξH _ hpr).2, smul_zero, map_zero]
    rfl
  · have hf' : tsupport (coefficientForm hu hΩ hd hes f).1 ⊆ tsupport f.1 :=
      closure_mono fun p hp h => hp (ContinuousLinearMap.ext fun v =>
        (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => frameCoefficients Ω d e p (L v))
          h).trans (map_zero _))
    let U := ball (chartCoord q q) (r / 3) ∩
      BorderedRiemannSurface.insideTarget (chartAt (EuclideanHalfSpace 2) q)
    have hU : tsupport f.1 ⊆ (extChartAt (𝓡∂ 2) q).source ∩ chartCoord q ⁻¹' U := fun p hp =>
      ⟨(hf hp).1.1.1.1, (hf hp).1.1.1.2, BorderedRiemannSurface.toComplex_mem_insideTarget
        (chart_mem_atlas _ q) (by simpa [extChartAt_source] using (hf hp).1.1.1.1) (hf hp).2⟩
    obtain ⟨g, hg, hgf⟩ := exists_formOfChart_eq (coefficientForm hu hΩ hd hes f).2 (q := q)
      (isOpen_ball.inter (BorderedRiemannSurface.isOpen_insideTarget _)) inter_subset_right
      (hf'.trans hU)
    have hdp (p : S) (hp : p ∈ tsupport f.1) : d p = curveDeriv u p (unitVector q p) :=
      congrArg (curveDeriv u p) (hf hp).1.1.2
    have h1 (p : S) (hp : p ∈ tsupport f.1) : Ω p ![d p, e 0 p, e 1 p] = 1 := by
      rw [hdp p hp, (hf hp).1.2.2, chartDeriv_unitVector (hf hp).1.1.1.1]
    have h2 : pairForm hu hπ hes hep (coefficientForm hu hΩ hd hes f) = f := by
      refine Subtype.ext (funext fun p => ContinuousLinearMap.ext fun v => ?_)
      by_cases hp : p ∈ tsupport f.1
      · exact pairMap_frameCoefficients hu hπ hΩ (fun k => hep k p) (hπu p (x p)) (h1 p hp)
          (f.2.2 p v).1
      · have h0 : f.1 p v = 0 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L v)
          (image_eq_zero_of_notMem_tsupport hp)
        rw [h0]
        exact (congrArg (fun y => pairMap J u e p (frameCoefficients Ω d e p y)) h0).trans
          ((congrArg _ (map_zero _)).trans (map_zero _))
    have h3 : tsupport g ⊆ ball (chartCoord q q) r ∩ {z | 0 < z.im} := fun z hz =>
      ⟨ball_subset_ball (by linarith) (hg.2.2 hz).1, (hg.2.2 hz).2.1⟩
    have h4 : φ f = ∫ z, ∑ k, (H k z * g z k).re := by
      refine Eq.trans (congrArg φ (h2.symm.trans (congrArg (pairForm hu hπ hes hep) ?_)))
        (hg' ⟨g, hg.1, hg.2.1, (h3.trans inter_subset_left).trans hrq⟩ h3)
      exact Subtype.ext hgf.symm
    rw [h4, chartPairing, chartArea, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := planeEquiv.symm ⁻¹' (extChartAt (𝓡∂ 2) q).target) fun z hz => ?_]
    · refine setIntegral_congr_fun ((Manifold.measurableSet_extChartAt_target (𝓡∂ 2) q).preimage
        planeEquiv.symm.continuous.measurable) fun z hz => ?_
      have hz' : chartCoord q (chartPoint q z) = z := by
        rw [chartCoord, chartPoint, (extChartAt (𝓡∂ 2) q).right_inv hz,
          planeEquiv.apply_symm_apply]
      have hps : chartPoint q z ∈ (extChartAt (𝓡∂ 2) q).source :=
        (extChartAt (𝓡∂ 2) q).map_target hz
      set p := chartPoint q z with hp
      have h5 (k : Fin 2) : g z k = Ω p (Function.update ![d p, e 0 p, e 1 p] k.succ
          (f.1 p (unitVector q p))) := by
        have h := congrArg (fun F : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℂ) =>
          F p (unitVector q p) k) hgf
        rw [formOfChart_apply, chartDeriv_unitVector hps, ofChart_apply hps, hz', map_one,
          one_smul] at h
        exact h
      beta_reduce
      by_cases hpf : p ∈ tsupport f.1
      · have h6 := hξH z (hz' ▸ (hU hpf).2.1)
        have h7 := apply_coordMap_pair (hΩ.map_structure p) (curveDeriv u p (unitVector q p))
          (f.1 p (unitVector q p)) (fun k => e k p) (z := ξ z) (h := fun k => H k z) (h6.1 0)
          (h6.1 1)
        rw [pairMap, ofChart_apply hps, hz', h7, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [h5, hdp p hpf]
      · have h0 : f.1 p (unitVector q p) = 0 :=
          congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L _)
            (image_eq_zero_of_notMem_tsupport hpf)
        have h6 (k : Fin 2) : g z k = 0 :=
          (h5 k).trans ((Ω p).map_coord_zero k.succ (by simp [h0]))
        rw [(Ω p).map_coord_zero 1 h0]
        simp [h6]
    · have h0 : g z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hz (interior_subset (chartPoint_mem (hg.2.2 h).2) :
          planeEquiv.symm z ∈ (extChartAt (𝓡∂ 2) q).target)
      simp [h0]

end BareCurves
