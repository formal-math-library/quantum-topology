/-
Graphs of loops acting on lattices, and their composition.
-/
import Canon.LanglandsSatake.GraphAmbient
import Canon.Lemmas.LanglandsSatake.GraphComposition.Morphisms

/-!
# Graphs acting on windows

Write `W_a = t⁻ᵃ Λ₀ / tᵃ Λ₀`.  A point `Γ` of the graph ambient of levels `a`, `b` is a relation
between `W_a` and `W_b`; it carries a subspace `V` of `W_a` to `Γ ∘ V ⊆ W_b`, and it composes
with the relations between `W_b` and `W_c`.  On the graph of a loop `g` and the window of a lattice
`h Λ₀` these give `g h Λ₀`, and on two loops the product: they stand for the action of `LG` on the
affine Grassmannian, for its multiplication, and, at `h = 1`, for the projection `LG → Gr`.

The functor of points of the Grassmannian records a subspace by the forms vanishing on it; on
these, image and composite are `relationImage` and `relationComp`.

## Main definitions

* `LanglandsSatake.graphAct ρ a b`, `LanglandsSatake.graphLattice ρ a b`.
* `LanglandsSatake.graphPair ρ a b`: the pair of the projection and the action.
* `LanglandsSatake.graphComp ρ a b c`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

namespace LanglandsSatake

section Factor

variable (K : Type u) [CommRing K] (ι κ ν : Type u) [Fintype ι] [Fintype κ] [Fintype ν]

/-- The unique morphism that takes a graph and a subspace to the image of the subspace under the
graph. -/
def imageHom : graphFactor K ι κ ⨯ latticeFactor K ι ⟶ latticeFactor K κ :=
  (existsUnique_imageHom K ι κ).choose

/-- The unique morphism that takes two composable graphs to their composite. -/
def compHom : graphFactor K κ ν ⨯ graphFactor K ι κ ⟶ graphFactor K ι ν :=
  (existsUnique_compHom K ι κ ν).choose

variable {K ι κ ν} {A : Type u} [CommRing A] [Algebra K A]

/-- The value of `imageHom` at a point. -/
theorem isPointOf_imageHom
    {x : Spec (CommRingCat.of A) ⟶ (graphFactor K ι κ ⨯ latticeFactor K ι).left}
    {N : Submodule A (ι ⊕ κ → A)} {V : Submodule A (ι → A)}
    (hN : IsPointOf (x ≫ (prod.fst ≫ graphFactorι K ι κ).left) N)
    (hV : IsPointOf (x ≫ (prod.snd : _ ⟶ latticeFactor K ι).left) V) :
    IsPointOf (x ≫ (imageHom K ι κ).left) (relationImage N V) :=
  (existsUnique_imageHom K ι κ).choose_spec.1 A x N V hN hV

/-- The value of `compHom` at a point. -/
theorem isPointOf_compHom
    {x : Spec (CommRingCat.of A) ⟶ (graphFactor K κ ν ⨯ graphFactor K ι κ).left}
    {N' : Submodule A (κ ⊕ ν → A)} {N : Submodule A (ι ⊕ κ → A)}
    (hN' : IsPointOf (x ≫ (prod.fst ≫ graphFactorι K κ ν).left) N')
    (hN : IsPointOf (x ≫ (prod.snd ≫ graphFactorι K ι κ).left) N) :
    IsPointOf (x ≫ (compHom K ι κ ν ≫ graphFactorι K ι ν).left) (relationComp N' N) :=
  (existsUnique_compHom K ι κ ν).choose_spec.1 A x N' N hN' hN

end Factor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The **action of graphs on lattices**: a graph `Γ` between the windows of levels `a` and `b`
and a subspace `V` of the window of level `a` go to `Γ ∘ V` in the window of level `b`, the
window of `g h Λ₀` for the graph of a loop `g` and the lattice `h Λ₀`. -/
def graphAct (a b : ℕ) :
    graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ ρ.latticeAmbient b k :=
  Pi.lift fun j => prod.map (Pi.π _ j) (Pi.π _ j) ≫ imageHom k (ρ.Slots j a) (ρ.Slots j b)

/-- The constant map to the point of the lattice `Λ₀` in the window of level `a`. -/
def originMap (X : Over (Spec (CommRingCat.of k))) (a : ℕ) : X ⟶ ρ.latticeAmbient a k :=
  (Over.homMk X.hom (by simp) :
    X ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))) ≫ ρ.loopPoint a 1

/-- The **lattice of a graph**: `Γ ↦ Γ ∘ Λ₀`, which takes the graph of a loop `g` to the window
of `g Λ₀`; the projection of the loop group to the affine Grassmannian on windows. -/
def graphLattice (a b : ℕ) : graphAmbient ρ a b ⟶ ρ.latticeAmbient b k :=
  prod.lift (𝟙 _) (originMap ρ _ a) ≫ graphAct ρ a b

/-- The **map to pairs**: `(Γ, V) ↦ (Γ ∘ Λ₀, Γ ∘ V)`, which takes the graph of a loop `g` and
the lattice `h Λ₀` to `(g Λ₀, g h Λ₀)`: projection and convolution on windows. -/
def graphPair (a b : ℕ) :
    graphAmbient ρ a b ⨯ ρ.latticeAmbient a k ⟶ ρ.latticeAmbient b k ⨯ ρ.latticeAmbient b k :=
  prod.lift (prod.fst ≫ graphLattice ρ a b) (graphAct ρ a b)

/-- The **composition of graphs**: graphs between the windows of levels `b`, `c` and `a`, `b` go
to the composite relation between those of levels `a` and `c` (on the kernels recorded by the
functor of points it is `relationComp`), the graph of `g h` for those of
loops `g` and `h` of levels `c - b` and `b - a`: the multiplication of the loop group on windows,
from which the convolution map `(β₁, β₂) ↦ β₁ β₂` is formed.

See more: standard notion (the composition of linear relations, here of graphs between windows)
Convention: a relation is the row span of the matrix of its point and the second factor acts first; on the kernels, which are its annihilators, the composite is therefore `relationComp`, with a sign on the middle coordinates; defined for all levels. -/
def graphComp (a b c : ℕ) : graphAmbient ρ b c ⨯ graphAmbient ρ a b ⟶ graphAmbient ρ a c :=
  Pi.lift fun j =>
    prod.map (Pi.π _ j) (Pi.π _ j) ≫ compHom k (ρ.Slots j a) (ρ.Slots j b) (ρ.Slots j c)

end LanglandsSatake

end
