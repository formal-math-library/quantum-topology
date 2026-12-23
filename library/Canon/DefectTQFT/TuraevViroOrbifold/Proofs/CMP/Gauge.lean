import Canon.DefectTQFT.TuraevViro
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.DualCells
import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.Weights

/-!
# The comparison of the colourings of a dual object and of a triangulated surface

The indices on the edges and at the points of the dual of a triangulated surface are read in the
standard bases at the colours of the edges and triangles; an edge then has the weight `ψ` of its
colour and a vertex the weight `φ`.

Everything here is a helper for the comparison of the orbifold with the Turaev–Viro theory.

## Main definitions

* `DefectTQFT.Comparison.toColourings`: from functions on the colourings of the object to
  functions on the colourings of the triangulation.
* `DefectTQFT.Comparison.ofColourings`: the other way.
-/

open CategoryTheory MonoidalCategory Finset PreAbstractSimplicialComplex

noncomputable section

universe u v₁ u₁

namespace DefectTQFT.Comparison

open Diagonal DualCells

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {n : ℕ} {S : Fin n → C}
  {hS : ∀ i, IsSimpleObject k (S i)}

/-- The family of simple objects with their simplicity. -/
abbrev simples (hS : ∀ i, IsSimpleObject k (S i)) : Fin n → {Y : C // IsSimpleObject k Y} :=
  fun i => ⟨S i, hS i⟩

/-- The colour of the line label that a colouring puts on a triangle. -/
def triangleColour {V : Type} [LinearOrder V] [Fintype V] {K : PreAbstractSimplicialComplex V}
    (c : Colouring k (simples hS) K fun _ => (Finset.univ : Finset (Fin n))) (t : K.OrdTriangle) :
    TriangleColour k S :=
  ⟨((c.1 t.edge0).1, (c.1 t.edge1).1, (c.1 t.edge2).1), c.2 t⟩

variable (ψ : Fin n → kˣ) (φ : kˣ) {X : BordismB.ClosedOrientedManifold 2}
  (τ : OrderedTriangulation X) {O : StratifiedComplex (trivialRTLabel k) 1}
  (col : ObjectColouring O) (c : τ.Colouring k (simples hS))

/-- An edge of the object in the stratum dual to an edge of the triangulation. -/
abbrev EdgeCell (τ : OrderedTriangulation X) (O : StratifiedComplex (trivialRTLabel k) 1) :=
  {q : SurfaceCell O × τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge //
    dualCell (chainOf _ q.1.cell) = {q.2.1.1, q.2.1.2}}

/-- A point of the object and the triangle to which it is dual. -/
abbrev PointCell (τ : OrderedTriangulation X) (O : StratifiedComplex (trivialRTLabel k) 1) :=
  {q : LineCell O × τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle //
    q.1.cell = chainCell {{q.2.1.1, q.2.1.2.1, q.2.1.2.2}}}

/-- The value at colours of the basis element of indices at an incoming end: at a positive
triangle a vector, at a negative one a coordinate. -/
def inKernel : k :=
  (∏ᶠ q : EdgeCell τ O, flagVec n (col.1 q.1.1) (c.1 q.1.2).1) *
    ∏ᶠ q : PointCell τ O,
      if extendSign τ.sign {q.1.2.1.1, q.1.2.1.2.1, q.1.2.1.2.2} = 1 then
        lineVec ψ φ S (col.2 q.1.1) (triangleColour c q.1.2)
      else lineCoord ψ φ S (col.2 q.1.1) (triangleColour c q.1.2)

/-- The coefficient of indices in colours at an outgoing end: dual to `inKernel`. -/
def outKernel : k :=
  (∏ᶠ q : EdgeCell τ O, flagCoord n (col.1 q.1.1) (c.1 q.1.2).1) *
    ∏ᶠ q : PointCell τ O,
      if extendSign τ.sign {q.1.2.1.1, q.1.2.1.2.1, q.1.2.1.2.2} = 1 then
        lineCoord ψ φ S (col.2 q.1.1) (triangleColour c q.1.2)
      else lineVec ψ φ S (col.2 q.1.1) (triangleColour c q.1.2)

/-- The weight of a colouring of a triangulated surface: `ψ` of the colour of each edge and `φ`
for each vertex. -/
def surfaceWeight : kˣ :=
  φ ^ τ.toTriangulation.numVertices *
    ∏ᶠ e : τ.toTriangulation.complex.toPreAbstractSimplicialComplex.OrdEdge, ψ (c.1 e).1

variable (hS) (O)

/-- From functions on the colourings of the dual object to functions on those of the
triangulation. -/
def toColourings : (ObjectColouring O → k) →ₗ[k] (τ.Colouring k (simples hS) → k) where
  toFun g c := (((surfaceWeight ψ φ τ c)⁻¹ : kˣ) : k) * ∑ᶠ col, inKernel ψ φ τ col c * g col
  map_add' g g' := funext fun c => by
    simp only [Pi.add_apply]
    rw [← mul_add, ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
    simp only [mul_add]
  map_smul' r g := funext fun c => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ r]
    rw [← mul_finsum, mul_left_comm]

/-- From functions on the colourings of a triangulated surface to functions on those of the dual
object. -/
def ofColourings : (τ.Colouring k (simples hS) → k) →ₗ[k] (ObjectColouring O → k) where
  toFun h col := ∑ c, outKernel ψ φ τ col c * (surfaceWeight ψ φ τ c : k) * h c
  map_add' h h' := funext fun col => by simp [mul_add, sum_add_distrib]
  map_smul' r h := funext fun col => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_left_comm _ r]

end DefectTQFT.Comparison
