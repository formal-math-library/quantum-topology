/-
A stabilisation map followed by a change of path.
-/
import Canon.FloerApplications.ContactIndependence.SignedStabilisation
import Canon.Lemmas.FloerApplications.Taubes.ConstantTransport
import Canon.Lemmas.FloerTheory.OrientationTransport.SplitOff
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# A stabilisation map followed by a change of path

The stabilisation map over the integers appends the common point of the two new circles to the
generators. Followed by a change of the path of almost complex structures it is a map of the edge
from a diagram to its stabilisation.

## Main results

* `FarFloer.ContactIndependence.carriesOrientation_of_hasProductSigns`: a system with the signs of
  the products is a carried one.
* `FarFloer.ContactIndependence.isSignedStabilisation_comp`: the map of the edge.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis SingularInstanton

noncomputable section

namespace FarFloer.ContactIndependence

/-- A system of orientations with the signs of the products `x × c` is carried, with no signs at the
generators. -/
theorem carriesOrientation_of_hasProductSigns {d d' : ℕ} {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace M']
    [ChartedSpace (Fin d' → ℂ) M'] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ M']
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) M')} {Tα Tβ : Set M} {Tα' Tβ' : Set M'}
    {U : Set M} {F : M → M'} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) M'} {o : CoherentOrientation 𝒥 Tα Tβ}
    {o' : CoherentOrientation 𝒥' Tα' Tβ'} (hJ : J ∈ 𝒥) (hJ' : J' ∈ 𝒥')
    (h : IsStabilisedOrientation.HasProductSigns U F J J' o o') :
    CarriesOrientation U F (fun _ => J) J' o o' 1 := by
  refine ⟨hJ, hJ', fun x y x' y' hx hy φ φ' e r r' f b σ hr hr' him hsp hf hσ hb' => ?_⟩
  have hlin := Orientation.isLinearMap_operator r J
  have hb := (FloerTheory.OrientationTransport.isFraming_extendBorder_iff hsp
    (Orientation.isLinearMap_operator r' J') hb' b).1 hb'
  have hs : σ = relSign (r.operator J) (stripSections d) (stripTargets d) (stripForms d) f b :=
    hσ.eq_sign (Taubes.transportSign_const (U0 := Orientation.sectionSubmodule d)
      (T0 := Orientation.targetSubmodule d) hlin hb)
  rw [h x y x' y' hx hy φ φ' e r r' b hr hr' (fun p hp _ => (him p hp).2) hsp hb hb',
    o.sign_mul_relSign φ J r f b hJ hr hf hb, hs]
  simp [mul_comm]

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n n' : FloerVertex X f s} {K : StabilisationDatum n.diagram n.path} {η : ℝ}
  {J' : n'.diagram.StructurePath} {o : n.diagram.Orientations} {o' o'' : n'.diagram.Orientations}

/-- The stabilisation map over the integers, followed by a map of the change of path, is a map of
the edge from a diagram to its stabilisation. -/
theorem isSignedStabilisation_comp
    {m : n.diagram.integralHomology o n.path f (n.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o'' J' f (n'.diagram.spinGenerators s)}
    {c : n'.diagram.integralHomology o'' J' f (n'.diagram.spinGenerators s) →ₗ[ℤ[X]]
      n'.diagram.integralHomology o' n'.path f (n'.diagram.spinGenerators s)}
    (hs : IsStretchedStabilisation K η n'.diagram J') (hm : IsSignedStabilisationMap K η J' o o'' m)
    (hc : IsSignedContinuation o'' o' f s J' n'.path c) :
    IsSignedStabilisation K η J' o o' (c ∘ₗ m) := by
  have hJ (D : AnalyticDiagram X.orientation) : IsNearlySymmetricPathFor SymmetricProductSpace.mk
      D.nearDiagonal D.metric (complexStructurePath D.SymProduct) :=
    let ⟨_, h, _⟩ := D.exists_isNearlySymmetric
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.2.2.2.1 D.metric
  obtain ⟨-, hη, h, hp, ⟨F, hF, ho⟩, hi⟩ := hm
  exact ⟨hη, h, o'', F, 1, m, c, hs, hp, hF, carriesOrientation_of_hasProductSigns (hJ _) (hJ _) ho,
    hi, hc, rfl⟩

end FarFloer.ContactIndependence

end
