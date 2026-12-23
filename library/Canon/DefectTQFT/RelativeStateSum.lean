import Canon.StateSum.Spherical
import Canon.StateSum.SphericalTrace
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The state sum of a triangulated cobordism relative to its two ends

The state sum of Turaev–Viro and Barrett–Westbury of a triangulated 3-manifold with boundary is a
matrix between the colourings of the two parts of its boundary.  The colours of the edges are
taken from a family of simple objects; on every edge a finite set of them is allowed, all of them
in the theory of a fusion category and those of one degree in that of a graded one.

## Main definitions

* `DefectTQFT.Colouring`: an allowed object on every edge and, on every triangle, an index of a
  basis of its state space.
* `DefectTQFT.colourDim`: the sum of the squared dimensions of a finite set of colours.
* `DefectTQFT.relativeStateSum`: the state sum as a matrix from the colourings of the incoming
  end to those of the outgoing one.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex

universe u v u₁ w'

noncomputable section

namespace DefectTQFT

variable (k : Type u) [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {J : Type w'} (S : J → {X : C // IsSimpleObject k X})
  {V U₀ U₁ : Type} [LinearOrder V] [Fintype V] [LinearOrder U₀] [Fintype U₀] [LinearOrder U₁]
  [Fintype U₁]

/-- A colouring of the ordered complex `K`, with the objects `S j`, `j ∈ A e`, allowed on the
edge `e`: an allowed object on every edge and, for every triangle `i < j < l` with the objects
`a`, `b`, `c` on `jl`, `il`, `ij`, an index of a basis of its state space `Hom(b, a ⊗ c)`.  The
colourings index a basis of the state space of `K`. -/
abbrev Colouring (K : PreAbstractSimplicialComplex V) (A : K.OrdEdge → Finset J) : Type w' :=
  Σ ℓ : ∀ e, {j // j ∈ A e}, ∀ t : K.OrdTriangle,
    Fin (Module.finrank k ((StateSum.categoryModel k C).H
      (S (ℓ t.edge0).1) (S (ℓ t.edge1).1) (S (ℓ t.edge2).1)))

instance (K : PreAbstractSimplicialComplex V) (A : K.OrdEdge → Finset J) :
    Fintype (Colouring k S K A) :=
  haveI : Finite K.OrdEdge := Subtype.finite
  haveI : Finite K.OrdTriangle := Subtype.finite
  Fintype.ofFinite _

variable {k S}

/-- The colouring `c₀` of `K₀` is the restriction of the colouring `c` of `K` along the map of
vertices `ι`: the image of an edge has the same object and the image of a triangle the same
index. -/
def Restricts {K : PreAbstractSimplicialComplex V} {A : K.OrdEdge → Finset J}
    {K₀ : PreAbstractSimplicialComplex U₀} {A₀ : K₀.OrdEdge → Finset J} (ι : U₀ → V)
    (c : Colouring k S K A) (c₀ : Colouring k S K₀ A₀) : Prop :=
  (∀ (e : K₀.OrdEdge) (e' : K.OrdEdge), e'.1 = (ι e.1.1, ι e.1.2) →
      (c.1 e').1 = (c₀.1 e).1) ∧
    ∀ (t : K₀.OrdTriangle) (t' : K.OrdTriangle), t'.1 = (ι t.1.1, ι t.1.2.1, ι t.1.2.2) →
      (c.2 t' : ℕ) = c₀.2 t

variable (k S)

/-- The sum of the squared dimensions of the objects with the colours in `J₁`.  On all colours of
a fusion category it is the dimension of the category, and on those of degree one in a graded
category the dimension of the neutral component. -/
def colourDim (J₁ : Finset J) : k :=
  PivotalCategoryB.categoryDim k fun j : {j // j ∈ J₁} => (S j.1 : C)

open Classical in
/-- The Turaev–Viro state sum of a triangulated 3-cobordism relative to its ends, for the skeleton
dual to the triangulation, as a matrix from colourings of the incoming end to those of the
outgoing end: `K` is the ordered complex on the vertices `V`, `P` the positive orderings of
tetrahedra, `K₀`, `K₁` the ends, carried in by `ι₀`, `ι₁`.  The entry at `(c₁, c₀)` is, over the
colourings of `K` restricting to them, the sum of the products of the tetrahedra's coefficients in
the model, times the dimension on each edge and `(colourDim k S J₁)⁻¹` at each vertex outside
the outgoing end, `J₁` the colours of the neutral component.  The model puts on a triangle
`i < j < l` the space of the triangle oriented `i, l, j`.

See more: crs-orbifolds-reshetikhin-turaev p.68
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.54
See more: carqueville-meusburger-schaumann-3d-defect-tqft p.55
Convention: dual of a triangulation `K`, ends `K₀`, `K₁`, in bases; meant: `S` one per simple class, `J₁` all or those of `A₁` (`dim S`, `dim A₁`), `A e` of degree of `e`, `P` the orderings negative in `M`, `ι₀`, `ι₁` injective, order-keeping, disjoint; any `K`, `P`, `S`, `J₁`, `A`: a default; `0⁻¹` is `0`. -/
def relativeStateSum (J₁ : Finset J) (K : PreAbstractSimplicialComplex V) (A : K.OrdEdge → Finset J)
    (P : Set (Fin 4 → V)) (K₀ : PreAbstractSimplicialComplex U₀) (A₀ : K₀.OrdEdge → Finset J)
    (ι₀ : U₀ → V) (K₁ : PreAbstractSimplicialComplex U₁) (A₁ : K₁.OrdEdge → Finset J)
    (ι₁ : U₁ → V) : Matrix (Colouring k S K₁ A₁) (Colouring k S K₀ A₀) k :=
  fun c₁ c₀ => (colourDim k S J₁)⁻¹ ^ (Fintype.card V - Fintype.card U₁) *
    ∑ c : Colouring k S K A,
      if Restricts ι₀ c c₀ ∧ Restricts ι₁ c c₁ then
        (∏ᶠ σ : K.OrdTetrahedron, (StateSum.categoryModel k C).tetrahedronWeight
          (fun a b d => Module.finBasis k ((StateSum.categoryModel k C).H a b d)) P
          (fun e => S (c.1 e).1) c.2 σ) *
          ∏ᶠ e : K.OrdEdge, if ∃ e₁ : K₁.OrdEdge, e.1 = (ι₁ e₁.1.1, ι₁ e₁.1.2) then 1
            else StateSum.sphericalTrace k (S (c.1 e).1 : C) (𝟙 _)
      else 0

end DefectTQFT

end
