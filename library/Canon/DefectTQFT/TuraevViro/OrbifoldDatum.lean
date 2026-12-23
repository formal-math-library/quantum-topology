import Canon.DefectTQFT.Orbifold.Decoration
import Canon.DefectTQFT.TrivialRT.PointedData
import Canon.DefectTQFT.TrivialRT.SphericalPoint
import Canon.TensorCat.SemisimpleSpherical
import Canon.TensorCat.SphericalFusion

/-!
# The orbifold datum of a spherical fusion category

The labels of the trivial Reshetikhin–Turaev defect theory that Carqueville, Runkel and Schaumann
make from a spherical fusion category.  Its two point labels are states on the sphere around a point
dual to a tetrahedron.

## Main definitions

* `DefectTQFT.HasEulerWeights S ψ φ`: the weights of the surfaces and regions.
* `DefectTQFT.sphericalPointState`: the states of the two points.
* `DefectTQFT.IsSphericalOrbifoldDatum S hS A`: the labels `A` are those of the simple objects `S`.
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {N : ℕ} (S : Fin N → C)
  (hS : ∀ i, IsSimpleObject k (S i))

/-- The objects `S i` represent the simple objects of the spherical fusion category `C`, each class
once, and `ψ` and `φ` are Euler weights for them: square roots of their dimensions and of the
inverse of the dimension of `C`.  Simple objects are those whose endomorphisms are the scalars; over
an algebraically closed field, as in the source, they are all the simple objects. -/
def HasEulerWeights (ψ : Fin N → kˣ) (φ : kˣ) : Prop :=
  TensorCat.IsSphericalFusion k C ∧ (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
  (∀ X : C, IsSimpleObject k X ↔ ∃ i, Nonempty (X ≅ S i)) ∧
  (∀ i, PivotalCategoryB.dim (S i) = ((ψ i : k) ^ 2) • 𝟙 (𝟙_ C)) ∧
  (φ : k) ^ 2 * IsAdditiveSpherical.categoryDim k C = 1

/-- The state of the label `A₀⁺` (`ε = 1`) or `A₀⁻` (`ε = -1`) of the orbifold datum of the simple
objects `S`, on the dual `K` of the boundary of a tetrahedron in the labels of the datum.  It is a
sum over the colours `s i` of the faces of the tetrahedron, opposite to its vertices `i`, that is of
basis vectors of the spaces of triangles.  The summand is `sphericalPointWeight` times the weights
of the ball, `φ` for each of its four regions and `ψ` for each of its six surfaces, in the
coordinates given by the basis indices `a` of the sphere: at a point those of the vector of its
face, or of the covector if the line arrives at the point defect, and at an edge beside it those of
the idempotent of the colour of the edge of that face. -/
def sphericalPointState (ψ : Fin N → kˣ) (φ : kˣ) (ε : ℤˣ)
    {K : StratifiedComplex (eulerRTData k).Label 1} (μ : Ribbonisation.EndFraming K)
    (a : Ribbonisation.EndColouring K) : k :=
  φ ^ 4 * ∑ s : Fin 4 → TriangleColour k S,
    sphericalPointWeight S hS ε s * ((∏ i, ψ ((s 3).edge S i)) * ψ ((s 0).edge S 0) *
      ψ ((s 0).edge S 2) * ψ ((s 1).edge S 0) : kˣ) *
    ∏ᶠ q : {q : Fin 4 × LineCell K // q.2.cell = {oppositeFace q.1}},
      (if K.orient q.1.2.cell = 1 then
        (sphericalLine S ψ φ).coord (a.2 q.1.2) (Pi.single (s q.1.1) 1 : TriangleColour k S → k)
      else ((sphericalLine S ψ φ).vec (a.2 q.1.2) : TriangleColour k S → k) (s q.1.1)) *
      ∏ᶠ t : {t : SurfaceCell K // q.1.2.cell ⊆ t.cell},
        (functionAlgebra k N).coord (a.1 t.1)
          (Pi.single ((s q.1.1).edge S (Fin.ofNat 3 ((μ q.1.2).number t))) 1 : Fin N → k)

/-- The point defect `x` is the label `A₀⁺` (`ε = 1`) or `A₀⁻` (`ε = -1`) of the orbifold datum of
the simple objects `S`: it lives on the dual of the boundary of a tetrahedron in the labels of the
datum, around a negative point the reversed one, and has the state `sphericalPointState` there. -/
def IsSphericalPointDefect (ψ : Fin N → kˣ) (φ : kˣ) (ε : ℤˣ) (x : PointDefect k) : Prop :=
  ∃ (T : DefectObj (eulerRTData k)) (hT : .mk T.complex = x.sphere),
    T.complex = (if ε = 1 then id else .reverse) (tetrahedronSphere (ULift.up φ)
      (sphericalSurface ψ φ) (sphericalLine S ψ φ)) ∧
    ∀ μ a, x.state T hT μ a = sphericalPointState S hS ψ φ ε μ a

/-- The labels `A` of the Euler-completed trivial Reshetikhin–Turaev theory are **the orbifold
datum `(φ, A, T, A₀⁺, A₀⁻)` of the spherical fusion category** `C` with the representatives `S`
of its classes of simple objects.  By `DefectTQFT.IsSphericalOrbifoldDatum.apply_eq_fMatrix` its
points are the maps `α` and `ᾱ` of the source, written with the F-matrix, and the weights of the
ball around them.

* Regions carry a square root `φ` of the inverse of the dimension of the category.
* Surfaces carry the sum of one copy of `k` for each `S i`, an algebra, with a square root `ψ i` of
  each dimension as insertion.
* Lines, dual to triangles with sides `i`, `j` and `l`, carry the sum of the `Hom(S i ⊗ S j, S l)`,
  as functions on bases of the `Hom(S l, S i ⊗ S j)`, dual by the trace pairing.
* The two points, dual to tetrahedra, carry the associator and its inverse in these bases, each
  block divided by the dimension of the object of the new inner edge.

Here `k` is any field; in the source it is algebraically closed of characteristic zero.

See more: crs-orbifolds-reshetikhin-turaev p.69
Convention: any square roots; points have the weight of the dual tetrahedron in Barrett and Westbury's model, in bases dual for the trace pairing, positive points being negative tetrahedra (Turaev–Virelizier), and the Euler weights of the ball; point labels are states on their spheres, zero for the other sign. -/
def IsSphericalOrbifoldDatum (A : OrbifoldLabels (trivialRTData k)) : Prop :=
  ∃ (ψ : Fin N → kˣ) (φ : kˣ) (p : ℤˣ → SignedPointDefect k), HasEulerWeights S ψ φ ∧
    A = .mk (fun | 0 => sphericalLine S ψ φ | 1 => sphericalSurface ψ φ | 2 => ULift.up φ)
      (p 1) (p (-1)) ∧
    ∀ ε, IsSphericalPointDefect S hS ψ φ ε ((p ε).1 ε) ∧
      ∀ T hT μ, ((p ε).1 (-ε)).state T hT μ = 0

end DefectTQFT
