import Canon.AlgebraicTopology.SimplicialSpace.SegalSpace

open CategoryTheory Limits HomotopicalAlgebra

namespace CategoryTheory.GammaObject

/-- The model structure on Γ-spaces, `PSh∆(Γ)^local`: the left Bousfield localisation of the
injective model structure on `PSh∆(Γ)` at the maps `t_{κ,ℓ}` and `τ : ∅ → Y_⟨0⟩`, recorded by its
classes: the weak equivalences are the local weak equivalences for `localizingMaps`, the
cofibrations are those of the injective structure (objectwise monomorphisms), and the fibrations
are the local fibrations, the maps with the right lifting property against the monomorphic local
weak equivalences.
That these classes form a model structure is not proved here.
Differences from the print: values in `SSet.{0}`; locality is `SimplicialPresheaf.IsLocal`
(injectively fibrant target, strict mapping space).
See more: Grady–Pavlov, Extended field theories are local, Definition 2.2.11, p. 10.
Catalogue: qt-def-model-structure-on-spaces. -/
def localModelStructure : ModelStructureClasses (GammaObject SSet.{0}) :=
  ⟨SimplicialPresheaf.localWeakEquivalences localizingMaps,
    SimplicialPresheaf.injectiveCofibrations FinPointed,
    SimplicialPresheaf.localFibrations localizingMaps⟩

end CategoryTheory.GammaObject
