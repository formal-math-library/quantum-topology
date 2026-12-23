/-
The class of the trace of P(3, -3, -8) that reaches the trace of the unknot, from the image of the
core filling.
-/
import Canon.Kirby.KnotTrace
import Canon.Knot.Pretzel
import Canon.Lasagna.HandleCoordinates
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Kirby.OrientedTube
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Lasagna.Decomposition.HasClass
import Canon.Lemmas.Lasagna.HandleClass.Coordinates
import Canon.Lemmas.Lasagna.Transport.Embedding

/-!
# The class from the image of the core filling

A trace of a knot has handle maps along a tube of the standard orientation, and the filling by
one core has a generator of the second homology as class.  So when the core filling of a trace of
`P(3, -3, -8)`, labelled suitably, is carried to each labelled core filling of the trace of the
unknot, the trace has the classes asked for in the separation.

## Main results

* `Kirby.IsKnotTrace.exists_isHandleMaps_preservesOrientation`: the handle maps.
* `Lasagna.exists_pretzel_class_of_coreImage`: the classes from the image of the core filling.
-/

open scoped Manifold ContDiff
open Metric AlgebraicTopology

noncomputable section

namespace Kirby

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {n : ℤ}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {o : Manifold.Orientation (𝓡∂ 4) X}

omit [T2Space X] in
/-- **A trace has handle maps along a tube of the standard orientation.** -/
theorem IsKnotTrace.exists_isHandleMaps_preservesOrientation (h : IsKnotTrace K n X o) :
    ∃ (T : Knot.Tube K) (g : EuclideanSpace ℝ (Fin 4) → X) (η : Fin 1 → ℂ × ℂ → X),
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        (T.corePair 0).sphereLinkingNumber 0 1 = n ∧ Lasagna.IsHandleMaps o T g η := by
  obtain ⟨T, hT, hlk, φ, g, η, hd⟩ := IsTwoHandlebody.exists_preservesOrientation h
  exact ⟨T, g, η, hT, hlk 0, φ, hd⟩

end Kirby

namespace Lasagna

/-- **The class from the image of the core filling.**  If every class `u` of the row `0` of one
strand of the unknot labels a core filling of its trace with the class of the image of a labelled
core filling of a trace of `P(3, -3, -8)`, then `u` comes from a generator of the second homology
of that trace. -/
theorem exists_pretzel_class_of_coreImage
    (coreImage : ∀ A : Theory.{0} ℚ 2, A.IsKhRTwo →
      ∀ K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Knot.IsPretzel [3, -3, -8] K → ∀ T : Knot.Tube K,
      T.PreservesOrientation (Manifold.sphereOrientation 3) →
      (T.corePair 0).sphereLinkingNumber 0 1 = -1 →
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
        [IsManifold (𝓡∂ 4) ∞ X] (o₂ : Manifold.Orientation (𝓡∂ 4) X)
        (g₂ : EuclideanSpace ℝ (Fin 4) → X) (η₂ : Fin 1 → ℂ × ℂ → X),
      IsHandleMaps o₂ T g₂ η₂ →
      ∃ (T₁ : Knot.Tube Knot.SphereTube.greatCircle) (W : Type) (_ : TopologicalSpace W)
        (_ : T2Space W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
        (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
        (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin 1 → ℂ × ℂ → W) (f : X → W),
        (T₁.corePair 0).sphereLinkingNumber 0 1 = -1 ∧ IsHandleMaps o T₁ g η ∧
        ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ f ((𝓡∂ 4).interior X) ∧
        Set.InjOn f ((𝓡∂ 4).interior X) ∧
        (∀ p ∈ (𝓡∂ 4).interior X, o₂.PreservesAt o f p) ∧
        (∀ p ∈ (𝓡∂ 4).interior X, (𝓡∂ 4).IsInteriorPoint (f p)) ∧
        ∀ u : A.space (cable T₁ (fun _ => 1, fun _ => 0)) (0, 0),
        ∃ (v : A.space (cable T (fun _ => 1, fun _ => 0)) (0, 0))
          (F : Filling o₂ (OrientedFramedLink.empty (𝓡∂ 4) X)
            (fun _ : Fin 1 => cable T (fun _ => 1, fun _ => 0)))
          (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
            (fun _ : Fin 1 => cable T (fun _ => 1, fun _ => 0)))
          (C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
            (fun _ : Fin 1 => cable T₁ (fun _ => 1, fun _ => 0))),
          IsCoreFilling g₂ η₂ T F ∧ IsImageUnder f F.ball F.surface G.ball G.surface ∧
          IsCoreFilling g η T₁ C ∧
          (SkeinModule.mk ⟨1, fun _ => cable T (fun _ => 1, fun _ => 0), G, fun _ => (0, 0),
              fun _ => v⟩ : SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W)) =
            SkeinModule.mk ⟨1, fun _ => cable T₁ (fun _ => 1, fun _ => 0), C, fun _ => (0, 0),
              fun _ => u⟩)
    (A : Theory.{0} ℚ 2) (hA : A.IsKhRTwo)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Knot.IsPretzel [3, -3, -8] K)
    (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X] (o₂ : Manifold.Orientation (𝓡∂ 4) X)
    (hX : Kirby.IsKnotTrace K (-1) X o₂) :
    ∃ (T : Knot.Tube Knot.SphereTube.greatCircle) (W : Type) (_ : TopologicalSpace W)
      (_ : T2Space W) (_ : SigmaCompactSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin 1 → ℂ × ℂ → W) (f : X → W),
      (T.corePair 0).sphereLinkingNumber 0 1 = -1 ∧ IsHandleMaps o T g η ∧
      ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ f ((𝓡∂ 4).interior X) ∧
      Set.InjOn f ((𝓡∂ 4).interior X) ∧
      (∀ p ∈ (𝓡∂ 4).interior X, o₂.PreservesAt o f p) ∧
      (∀ p ∈ (𝓡∂ 4).interior X, (𝓡∂ 4).IsInteriorPoint (f p)) ∧
      ∀ u : A.space (cable T (fun _ => 1, fun _ => 0)) (0, 0),
      ∃ (F₂ : LabelledFilling A o₂ (OrientedFramedLink.empty (𝓡∂ 4) X))
        (z : (singularHomologyB ℤ 2).obj (TopCat.of X))
        (κ₂ : (singularHomologyB ℤ 2).obj (TopCat.of X) ≃ₗ[ℤ] ℤ)
        (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) F₂.link)
        (C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
          (fun _ : Fin 1 => cable T (fun _ => 1, fun _ => 0))),
        F₂.filling.HasClass z ∧ (κ₂ z = 1 ∨ κ₂ z = -1) ∧
        IsImageUnder f F₂.filling.ball F₂.filling.surface G.ball G.surface ∧
        IsCoreFilling g η T C ∧
        (SkeinModule.mk ⟨F₂.numBalls, F₂.link, G, F₂.labelDegree, F₂.label⟩ :
            SkeinModule A o (OrientedFramedLink.empty (𝓡∂ 4) W)) =
          SkeinModule.mk ⟨1, fun _ => cable T (fun _ => 1, fun _ => 0), C, fun _ => (0, 0),
            fun _ => u⟩ := by
  obtain ⟨T, g₂, η₂, hT, hlk, hX'⟩ := hX.exists_isHandleMaps_preservesOrientation
  obtain ⟨T₁, W, _, _, _, _, o, g, η, f, hlk₁, hW, hf, hinj, hor, hint, himage⟩ :=
    coreImage A hA K hK T hT hlk X o₂ g₂ η₂ hX'
  obtain ⟨κ, hκ, -⟩ := hX'.exists_isHandleCoordinates
  have : CompactSpace W := by
    obtain ⟨φ, -⟩ := hW
    exact φ.compactSpace
  refine ⟨T₁, W, _, inferInstance, inferInstance, _, inferInstance, o, g, η, f, hlk₁, hW, hf,
    hinj, hor, hint, fun u => ?_⟩
  obtain ⟨v, F, G, C, hF, hG, hC, hGC⟩ := himage u
  obtain ⟨z, hz⟩ := F.exists_hasClass
  refine ⟨⟨1, fun _ => cable T (fun _ => 1, fun _ => 0), F, fun _ => (0, 0), fun _ => v⟩, z,
    κ.trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ), G, C, hz, Or.inl ?_, hG, hC, hGC⟩
  simp [hκ.2.2 _ F z hF hz]

end Lasagna

end
