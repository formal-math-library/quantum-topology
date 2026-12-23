import Canon.AlgebraicTopology.TQFT.PathIntegralData
import Canon.CategoryTheory.Monoidal.ConnectedObject
import Mathlib.CategoryTheory.Monoidal.Free.Basic

/-!
# Equivalence of path integral data

Two sets of path integral data are equivalent when their state spaces at the connected objects can
be identified in such a way that every bordism out of the empty manifold has the same state in both.

## Main definitions

* `PathIntegralData.unionIso`: identifications at the connected objects, extended to their disjoint
  unions.
* `PathIntegralData.Equivalence`: an equivalence of path integral data.
* `PathIntegralData.Equivalent`: the relation that there is one.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe v u₁ v₁

variable {K : Type v} [Field K] {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]

namespace PathIntegralData

/-- The disjoint union `E₁ ⊔ … ⊔ E_k` of connected objects; the union of no objects is the empty
manifold.  The brackets are those of the formal product `w`. -/
abbrev unionObj (w : FreeMonoidalCategory {E : B // IsConnectedObject E}) : B :=
  FreeMonoidalCategory.projectObj (·.1) w

/-- Isomorphisms `χ_E : Y(E) ≅ Y'(E)` at the connected objects `E`, extended to their disjoint
unions by `χ_{E₁ ⊔ … ⊔ E_k} = χ_{E₁} ⊗ … ⊗ χ_{E_k}`. -/
def unionIso {Y Y' : PathIntegralData K B}
    (χ : ∀ E : B, IsConnectedObject E → (Y.space E ≅ Y'.space E)) :
    ∀ w : FreeMonoidalCategory {E : B // IsConnectedObject E},
      Y.space (unionObj w) ≅ Y'.space (unionObj w)
  | .of E => χ E.1 E.2
  | .unit => Y.unitIso ≪≫ Y'.unitIso.symm
  | .tensor w w' => Y.tensorIso _ _ ≪≫ (unionIso χ w ⊗ᵢ unionIso χ w') ≪≫ (Y'.tensorIso _ _).symm

/-- An equivalence `χ : Y ⇒ Y'` of path integral data on a category `B` of bordisms: a family of
isomorphisms `χ_E : Y(E) ≅ Y'(E)`, where `E` is connected, such that `χ_E (Y(M)) = Y'(M)` for all
`E` and every bordism `M : ∅ → E`.  Here `E` may have several components, and then `χ_E` is the
tensor product of the isomorphisms of the components; or it may be empty, and then `M` is a closed
manifold, which gets the same number from `Y` and from `Y'`.

See more: carqueville-runkel-introductory-lectures-tqft p.16
See more: carqueville-runkel-introductory-lectures-tqft p.17
Convention: `B` is any monoidal category in the place of Bord_n, as for the data themselves, and the data need not satisfy the conditions of Lemma 2.4 (ii). -/
structure Equivalence (Y Y' : PathIntegralData K B) where
  /-- The isomorphism `χ_E : Y(E) ≅ Y'(E)` for connected `E`. -/
  iso : ∀ E : B, IsConnectedObject E → (Y.space E ≅ Y'.space E)
  /-- `χ_E (Y(M)) = Y'(M)` for all `E = E₁ ⊔ … ⊔ E_k` and every bordism `M : ∅ → E`. -/
  state_comp_iso : ∀ w (M : 𝟙_ B ⟶ unionObj w), Y.state M ≫ (unionIso iso w).hom = Y'.state M

/-- Path integral data `Y` and `Y'` on `B` are equivalent: there is a family of isomorphisms
`χ_E : Y(E) ≅ Y'(E)`, where `E` is connected, such that `χ_E (Y(M)) = Y'(M)` for all `E` and every
bordism `M : ∅ → E`, closed manifolds included.

See more: carqueville-runkel-introductory-lectures-tqft p.16
See more: carqueville-runkel-introductory-lectures-tqft p.17
Convention: `B` is any monoidal category in the place of Bord_n, as for the data themselves, and the data need not satisfy the conditions of Lemma 2.4 (ii). -/
def Equivalent (Y Y' : PathIntegralData K B) : Prop :=
  Nonempty (Y.Equivalence Y')

end PathIntegralData
