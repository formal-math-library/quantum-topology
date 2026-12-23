/-
Values of decorated cobordisms between surfaces without points in the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.FigureValue
import Canon.Bridge.Proofs.CGP.Picture.WordsDrawn
import Canon.Bridge.Proofs.CGP.State.Cobordism.ToOtherReading
import Canon.Bridge.Proofs.CGP.State.ValueFormula
import Canon.Bridge.Proofs.CGP.State.ValueImage
import Canon.Bridge.Proofs.CGP.State.ValueSurgery

/-!
# The values of closed decorated cobordisms in the other part of the library

At a level not divisible by `4` the other part of the library has one value on every closed decorated
cobordism.  So the values of a decorated cobordism between surfaces without points are those of
every reading of it with both ends made the empty surface, as soon as it has a value and values
of triples are values of their readings.

## Main results

* `CGP.IsTripleDiffeomorphism.isCGPInvariant_of_isSurgeryValue`: surgery values of triples are
  values of readings of diffeomorphic triples.
* `CGP.DecoratedCobordism.IsReading.isValue_iff`: the values of a cobordism and of a reading.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2 BordismB RibbonGraphB

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- **A surgery value of a triple is a value of a reading of a diffeomorphic triple.** -/
theorem IsTripleDiffeomorphism.isCGPInvariant_of_isSurgeryValue {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
    {o : Manifold.Orientation (𝓡∂ (2 + 1)) M} {T : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {Z : Canon.ColouredTriple r}
    {T₀ : InManifold (WeightModuleB r) (Manifold.Orientation.ofOther Z.manifold.orientation)}
    {w₀ : singularCohomologyB ℤ ↥(T₀.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {f : M ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ Z.manifold.carrier}
    (h : IsTripleDiffeomorphism f T w T₀ w₀) (hZ : IsTripleReading Z T₀ w₀) {x : ℂ}
    (hx : IsSurgeryValue r T w x) : Z.IsCGPInvariant x :=
  hZ.isCGPInvariant (figuresHaveValues_of_wordsAreDrawn (wordsAreDrawn r))
    ((h.isSurgeryValue_iff x).2 hx)

namespace DecoratedCobordism

variable {E E' : DecoratedSurface r} [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]
  {M : DecoratedCobordism E E'} {W : Canon.DecoratedCobordism E.toOther E'.toOther}
  {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.Carrier}

/-- **The values of a cobordism are those of a reading**, when it has a value and values of
triples are values of their readings. -/
theorem IsReading.isValue_iff (hr : ¬ 4 ∣ r) (h : M.IsReading W J)
    (hext : ∀ (Z : Canon.ColouredTriple r), ConnectedSpace Z.manifold.carrier → Z.IsAdmissible →
      ∀ {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
        [IsManifold (𝓡∂ (2 + 1)) ∞ M] {o : Manifold.Orientation (𝓡∂ (2 + 1)) M}
        {T : InManifold (WeightModuleB r) o}
        {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
        (f : M ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡 3⟯ Z.manifold.carrier)
        {T₀ : InManifold (WeightModuleB r) (Manifold.Orientation.ofOther Z.manifold.orientation)}
        {w₀ : singularCohomologyB ℤ ↥(T₀.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1},
        IsTripleDiffeomorphism f T w T₀ w₀ → IsTripleReading Z T₀ w₀ →
          ∀ {x : ℂ}, IsTripleValue T w x → Z.IsExtendedCGPInvariant x)
    (hex : ∃ z, M.IsValue z) (z : ℂ) :
    M.IsValue z ↔ ((W.changeEmptyIn (B := Canon.DecoratedSurface.empty r)).relabel
      E'.toOtherEmpty).IsZValue z := by
  refine ⟨h.isClosedImage.isZValue hext, fun hz => ?_⟩
  obtain ⟨z₀, hz₀⟩ := hex
  rwa [(Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr _).unique hz
    (h.isClosedImage.isZValue hext hz₀)]

end DecoratedCobordism

end CGP

end
