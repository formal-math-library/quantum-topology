import Canon.AlgebraicTopology.Reedy.Latching
import Mathlib.AlgebraicTopology.ModelCategory.Cylinder
/-!
# Cosimplicial frames

Cosimplicial frames on an object of a model category and on a diagram of objects.
-/

universe u v u₁ v₁

open CategoryTheory Limits Opposite Simplicial

namespace HomotopicalAlgebra

variable {M : Type u} [Category.{v} M] [ModelCategory M] [HasColimitsOfSize.{0, 0} M]

/-- A map `π : X̂ ⟶ cX` from a cosimplicial object to the constant cosimplicial object at `X`
exhibits `X̂` as a cosimplicial frame on `X`: `π` is an objectwise weak equivalence, it is an
isomorphism in level `0`, and if `X` is cofibrant then `X̂` is Reedy cofibrant, i.e. every
latching map `L_n X̂ = ∂Δⁿ ⊗_Δ X̂ ⟶ X̂^n` is a cofibration.
See more: Dugger, A primer on homotopy colimits, §19.7, unnumbered.
Catalogue: ht-def-cosimplicial-frame. -/
structure IsCosimplicialFrame {X : M} {Y : CosimplicialObject M}
    (π : Y ⟶ (CosimplicialObject.const M).obj X) : Prop where
  /-- each component `X̂^n ⟶ X` is a weak equivalence -/
  weakEquivalence_app (n : SimplexCategory) : WeakEquivalence (π.app n)
  /-- the component in level `0` is an isomorphism `X̂^0 ≅ X` -/
  isIso_app_zero : IsIso (π.app ⦋0⦌)
  /-- if `X` is cofibrant, every latching map `L_n X̂ ⟶ X̂^n` is a cofibration -/
  cofibration_latchingMap :
    IsCofibrant X → ∀ n : ℕ, cofibrations M (SimplicialObject.matchingMap n Y.op).unop

/-- A cosimplicial frame on an object `X` of a model category: a cosimplicial object `X̂` with a map
`X̂ ⟶ cX` to the constant cosimplicial object that is an objectwise weak equivalence, an isomorphism
in level `0`, and such that `X̂` is Reedy cofibrant when `X` is cofibrant.
See more: Dugger, A primer on homotopy colimits, §19.7, unnumbered.
Catalogue: ht-def-cosimplicial-frame. -/
structure CosimplicialFrame (X : M) where
  /-- the underlying cosimplicial object `X̂` -/
  obj : CosimplicialObject M
  /-- the augmentation `X̂ ⟶ cX` to the constant cosimplicial object -/
  π : obj ⟶ (CosimplicialObject.const M).obj X
  /-- the frame conditions -/
  isCosimplicialFrame : IsCosimplicialFrame π

/-- A cosimplicial frame on a diagram `D : I ⥤ M` with `I` small: a diagram `D̂ : I ⥤ cM` of
cosimplicial objects with a natural transformation `D̂ ⟶ c ∘ D` whose component at each `i`
exhibits `D̂(i)` as a cosimplicial frame on `D(i)`.
See more: Dugger, A primer on homotopy colimits, §19.7, unnumbered.
Catalogue: ht-def-cosimplicial-frame-on-a-diagram. -/
structure DiagramCosimplicialFrame {I : Type u₁} [Category.{v₁} I] (D : I ⥤ M) where
  /-- the diagram `D̂` of cosimplicial objects -/
  obj : I ⥤ CosimplicialObject M
  /-- the natural map `D̂ ⟶ c ∘ D` -/
  π : obj ⟶ D ⋙ CosimplicialObject.const M
  /-- each component is a cosimplicial frame -/
  isCosimplicialFrame (i : I) : IsCosimplicialFrame (π.app i)

/-- The cosimplicial frame on `D(i)` carried by a cosimplicial frame on a diagram `D`.
See more: Dugger, A primer on homotopy colimits, §19.7, unnumbered.
Catalogue: ht-def-cosimplicial-frame-on-a-diagram. -/
@[simps]
def DiagramCosimplicialFrame.frame {I : Type u₁} [Category.{v₁} I] {D : I ⥤ M}
    (F : DiagramCosimplicialFrame D) (i : I) : CosimplicialFrame (D.obj i) where
  obj := F.obj.obj i
  π := F.π.app i
  isCosimplicialFrame := F.isCosimplicialFrame i

end HomotopicalAlgebra
