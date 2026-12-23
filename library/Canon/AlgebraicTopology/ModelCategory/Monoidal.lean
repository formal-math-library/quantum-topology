import Canon.AlgebraicTopology.ModelCategory.Quillen
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Data.Finset.Preimage
/-!
# Monoidal model categories

Corner maps, iterated pushout-products and monoidal model categories.
-/

universe v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The corner map `C⟨f, g⟩ : C(V, X) ⟶ C(U, X) ×_{C(U, Y)} C(V, Y)` of `f : U ⟶ V` and
`g : X ⟶ Y`, sending `h` to the commutative square `(f ≫ h, h ≫ g)`; an element of the fibre
product is a commutative square from `f` to `g`, and `(f, g)` has the lifting property iff this map
is surjective.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.6.
Catalogue: ht-def-lifting-property-2. -/
def cornerMap {U V X Y : C} (f : U ⟶ V) (g : X ⟶ Y) :
    (V ⟶ X) → {p : (U ⟶ X) × (V ⟶ Y) // p.1 ≫ g = f ≫ p.2} :=
  fun h ↦ ⟨(f ≫ h, h ≫ g), Category.assoc f h g⟩

namespace MonoidalCategory.Arrow

variable [MonoidalCategory C] {A B : C}

/-- The `n`-cube `K^n(i) : P(n) ⥤ C` of `i : A ⟶ B`, `P(n)` the subsets of `{0, …, n-1}`: the vertex
at `S` is the tensor power left-bracketed from `𝟙_ C`, `((𝟙_ C ⊗ C₀) ⊗ C₁) ⊗ ⋯ ⊗ C_{n-1}`, with
`Cⱼ = B` for `j ∈ S` and `Cⱼ = A` otherwise, and the edges are tensor products of identities and
copies of `i`.
See more: Schwede, Global homotopy theory, p. 101-103, prose.
Catalogue: ht-def-pullback-power. -/
noncomputable def pushoutProductCube (i : A ⟶ B) : (n : ℕ) → Finset (Fin n) ⥤ C
  | 0 => (Functor.const _).obj (𝟙_ C)
  | n + 1 =>
    Functor.prod' ((Finset.monotone_preimage (Fin.castSucc_injective n)).functor ⋙
        pushoutProductCube i n)
      ((show Monotone fun S : Finset (Fin (n + 1)) ↦ if Fin.last n ∈ S then (1 : Fin 2) else 0 from
        fun S T h ↦ by
          dsimp only
          split_ifs with hS hT hT
          · exact le_rfl
          · exact absurd (h hS) hT
          · decide
          · exact le_rfl).functor ⋙ ComposableArrows.mk₁ i) ⋙ tensor C

/-- The punctured `n`-cube of `i : A ⟶ B`: the cube `K^n(i)` with its terminal vertex
`B^{⊗n}` (at the full subset) removed.
See more: Schwede, Global homotopy theory, p. 101-103, prose.
Catalogue: ht-def-pullback-power. -/
noncomputable abbrev puncturedPushoutProductCube (i : A ⟶ B) (n : ℕ) :
    {S : Finset (Fin n) // S ≠ Finset.univ} ⥤ C :=
  (show Monotone (Subtype.val : {S : Finset (Fin n) // S ≠ Finset.univ} → Finset (Fin n)) from
    fun _ _ h ↦ h).functor ⋙ pushoutProductCube i n

/-- The iterated pushout-product `i^{□n} : Q^n(i) ⟶ B^{⊗n}` of `i : A ⟶ B`, the canonical map […]
 the cube `K^n(i)`.
See more: Schwede, Global homotopy theory, p. 101-103, prose.
Catalogue: ht-def-pullback-power. -/
noncomputable def iteratedPushoutProduct (i : A ⟶ B) (n : ℕ)
    [HasColimit (puncturedPushoutProductCube i n)] : Arrow C :=
  Arrow.mk (colimit.desc (puncturedPushoutProductCube i n)
    ((coconeOfDiagramTerminal isTerminalTop (pushoutProductCube i n)).whisker _))

end MonoidalCategory.Arrow

end CategoryTheory

namespace HomotopicalAlgebra

/-- A monoidal model category: a monoidal category with a model structure satisfying the
pushout-product property, i.e. for cofibrations `f` and `g` the pushout-product `f □ g` is a
cofibration, which is moreover a weak equivalence if `f` or `g` is. This is the only field: no
unit condition, closedness or symmetry is imposed. The Schwede citation below is for the
pushout-product property alone.
See more: Schwede, Global homotopy theory, p. 71, unnumbered.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 5.3.2.
Catalogue: ht-def-monoidal-model-category. -/
class MonoidalModelCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [ModelCategory C] : Prop where
  /-- the pushout-product property for the tensor product -/
  isLeftQuillenBifunctor_tensor : HomotopicalAlgebra.IsLeftQuillenBifunctor (curriedTensor C)

end HomotopicalAlgebra
