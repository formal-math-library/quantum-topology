import Canon.DefectTQFT.Bord.Category
import Canon.DefectTQFT.Orbifold.Decoration
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Orbifold data

For labels `A` and a sign `ε` the boundary of the simplex on `n + 2` ordered vertices, oriented
as the boundary of that simplex with sign `ε`, has a decorated dual; so do the two sides of each
oriented Pachner move inside it and the sphere along which they meet.

An orbifold datum for a theory consists of labels for which the first dual is admissible and the
two sides of each move give the theory the same vector.

## Main definitions

* `DefectTQFT.OrbifoldDatum Z`: the labels with the two conditions.
* `DefectTQFT.OrbifoldLabels.sphereComplex`, `DefectTQFT.OrbifoldLabels.ballComplex`,
  `DefectTQFT.OrbifoldLabels.seamComplex`: these decorated duals.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace DefectTQFT

universe u w

/-- The sign induced on an increasingly listed facet of the common boundary of the side `S` and
the opposite side: that of the facet of `S` containing it, listed with the new vertex first. -/
def seamSign (n : ℕ) (S : Finset (Fin (n + 2))) (ε : ℤˣ) (f : Finset (Fin (n + 2))) : ℤˣ :=
  simplexBoundaryOrientation n ε
    ((Sᶜ \ f).sort (· ≤ ·) ++ f.sort (· ≤ ·))

/-- The common boundary of the side `S` of a move and the opposite side: the simplices that omit
a member of `S` and a member of its complement. -/
def simplexBoundarySeam (n : ℕ) (S : Finset (Fin (n + 2))) :
    PreAbstractSimplicialComplex (Fin (n + 2)) where
  faces := (simplexBoundaryBall n S).faces ∩ (simplexBoundaryBall n Sᶜ).faces
  isRelLowerSet_faces := fun _ h => ⟨h.1.1, fun _ hts ht =>
    ⟨((simplexBoundaryBall n S).isRelLowerSet_faces h.1).2 hts ht,
      ((simplexBoundaryBall n Sᶜ).isRelLowerSet_faces h.2).2 hts ht⟩⟩

namespace OrbifoldLabels

variable {n : ℕ} {D : DefectData.{u} n} (A : OrbifoldLabels D)

/-- The decorated dual of the whole boundary of the simplex on `n + 2` vertices. -/
def sphereComplex (ε : ℤˣ) : StratifiedComplex D.Label 0 :=
  A.dualComplex 0 (simplexBoundaryBall n Finset.univ)
    fun s => simplexBoundaryOrientation n ε (s.sort (· ≤ ·))

/-- The decorated dual of the side `S` of a move. -/
def ballComplex (S : Finset (Fin (n + 2))) (ε : ℤˣ) : StratifiedComplex D.Label 0 :=
  A.dualComplex 0 (simplexBoundaryBall n S)
    fun s => simplexBoundaryOrientation n ε (s.sort (· ≤ ·))

/-- The decorated dual of the common boundary of the two sides, as an outgoing end. -/
def seamComplex (S : Finset (Fin (n + 2))) (ε : ℤˣ) : StratifiedComplex D.Label 1 :=
  A.dualComplex 1 (simplexBoundarySeam n S) (seamSign n S ε)

end OrbifoldLabels

/-- An orbifold datum for the defect theory `Z`: labels for the strata of each positive dimension
and for the two kinds of points, with
* compatibility: in the decorated dual of the boundary of the simplex on `n + 2` ordered
  vertices, of either orientation, every point has a neighbourhood allowed by the defect data, so
  that around each label the data allow the sphere that this dual has there;
* invariance: for every oriented Pachner move, given by a nonempty proper set `S` of facets of
  this boundary and the sign of the simplex, the decorated duals of the two sides are bordisms
  from the empty set to one decorated sphere, and `Z` gives both the same vector.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.47
Convention: compatibility is asked at all points of the top simplex boundary's dual, so for all simplices; vertices keep their numbers, so any vertex order and move orientation is an `S` with a sign, the other side with the opposite; sides must be bordisms, as invariance needs; strata are piecewise linear; `n = 0`, outside the source's range, is not excluded. -/
structure OrbifoldDatum {n : ℕ} {D : DefectData.{u} n} {k : Type w} [Field k]
    (Z : DefectObj D ⥤ ModuleCat.{w} k) [Z.Braided] where
  /-- The labels `A_n, …, A_1` and `A_0^+`, `A_0^-`. -/
  toOrbifoldLabels : OrbifoldLabels D
  isModelledAt : ∀ (ε : ℤˣ), ∀ v ∈ (toOrbifoldLabels.sphereComplex ε).vertices,
    StratifiedComplex.IsModelledAt D.adjacency (toOrbifoldLabels.sphereComplex ε) v
  map_move : ∀ (S : Finset (Fin (n + 2))), S.Nonempty → S ≠ Finset.univ → ∀ ε : ℤˣ,
    ∃ (E : DefectObj D) (B B' : DefectBordism (𝟙_ (DefectObj D)) E),
      E.complex = toOrbifoldLabels.seamComplex S ε ∧
      B.complex = toOrbifoldLabels.ballComplex S ε ∧ Set.EqOn B.outMap id E.complex.vertices ∧
      B'.complex = toOrbifoldLabels.ballComplex Sᶜ (-ε) ∧
      Set.EqOn B'.outMap id E.complex.vertices ∧
      Z.map B.toHom = Z.map B'.toHom

end DefectTQFT

end
