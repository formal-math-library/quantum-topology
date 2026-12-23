import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Equivalences of infinity-categories

Invertible edges of a simplicial set, invertible natural transformations, and the resulting
notion of an equivalence: a map of quasicategories with an inverse up to invertible natural
transformations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {K X Y : SSet.{u}}

/-- An edge `f` from `x` to `y` of a simplicial set is *invertible* if there are edges `g` and
`l` from `y` to `x` and two `2`-simplices, one exhibiting the degenerate edge at `x` as a
composite of `f` followed by `g`, the other exhibiting the degenerate edge at `y` as a
composite of `l` followed by `f`. -/
def IsInvertibleEdge {x y : X _⦋0⦌} (f : Edge x y) : Prop :=
  ∃ g l : Edge y x, Nonempty (Edge.CompStruct f g (Edge.id x)) ∧
    Nonempty (Edge.CompStruct l f (Edge.id y))

/-- A map `h : K ⊗ Δ[1] ⟶ X`, seen as a natural transformation from `ι₀ ≫ h` to `ι₁ ≫ h`, is
*invertible* if for every vertex `k` of `K` the edge of `X` obtained by restricting `h` to
`{k} × Δ[1]` is invertible. -/
def IsInvertibleTransformation (h : K ⊗ Δ[1] ⟶ X) : Prop :=
  ∀ k : K _⦋0⦌, IsInvertibleEdge (Edge.mk' (yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ h)))

/-- Two maps `f g : X ⟶ Y` of simplicial sets are *naturally equivalent* if there is an
invertible natural transformation from `f` to `g`: a map `h : X ⊗ Δ[1] ⟶ Y` that restricts to
`f` over the vertex `0` of `Δ[1]` and to `g` over the vertex `1`, all of whose component edges
are invertible. -/
def AreNaturallyEquivalent (f g : X ⟶ Y) : Prop :=
  ∃ h : X ⊗ Δ[1] ⟶ Y, ι₀ ≫ h = f ∧ ι₁ ≫ h = g ∧ IsInvertibleTransformation h

/-- A map `F : X ⟶ Y` of simplicial sets is an *equivalence of infinity-categories* if `X`
and `Y` are quasicategories and there are a map `G : Y ⟶ X`, an invertible natural
transformation from the identity of `X` to `F ≫ G`, and an invertible natural transformation
from `G ≫ F` to the identity of `Y`.

Convention: between simplicial sets that are not both quasicategories no map is an equivalence.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.42; Cisinski (2019), Higher Categories and Homotopical Algebra, p.35.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
6.4.16, 2.5.4(iv); Riehl, Homotopical categories, arXiv:1904.00886 -/
def IsEquivalence (F : X ⟶ Y) : Prop :=
  Quasicategory X ∧ Quasicategory Y ∧
    ∃ G : Y ⟶ X, AreNaturallyEquivalent (𝟙 X) (F ≫ G) ∧ AreNaturallyEquivalent (G ≫ F) (𝟙 Y)

end InfinityCat
