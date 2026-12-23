import Canon.DerivedGeometry.ConnectiveComplexes
import Canon.DerivedGeometry.DiscreteAlgebras

/-!
# Polynomial algebras and discrete objects on the animated and on the dg side

## Main definitions

* `DerivedGeometry.polynomialIncl k`: the inclusion of polynomial algebras in commutative
  algebras, on nerves;
* `DerivedGeometry.discreteAnimatedObjects k`: the discrete animated algebras;
* `DerivedGeometry.discreteConnectiveComplexes k`: the connective complexes with homology in
  degree zero alone.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory InfinityCat

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The functor from polynomial algebras to commutative algebras. -/
noncomputable def polynomialToCommAlg : PolynomialAlgebraCat k ⥤ CommAlgCat.{u} k where
  obj R := CommAlgCat.of k R.Ring
  map f := CommAlgCat.ofHom f

/-- The inclusion of polynomial algebras in commutative algebras, on nerves.

See more: lurie-sag, Construction 25.1.1.1 -/
noncomputable def polynomialIncl :
    (nerve (AsSmall.{u + 1} (PolynomialAlgebraCat k)) : SSet.{u + 1}) ⟶
      nerve (CommAlgCat.{u} k) where
  app d := ↾fun (x : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)) d.unop.len) =>
    (x ⋙ AsSmall.down ⋙ polynomialToCommAlg k : ComposableArrows (CommAlgCat.{u} k) d.unop.len)
  naturality _ _ _ := rfl

/-- The animated algebras all of whose spaces are discrete: every homotopy group of positive
degree of every value vanishes.

See more: standard textbooks
Convention: this is discreteness of an object of the infinity-category, tested on the values at polynomial algebras, which are the mapping spaces out of these. -/
def discreteAnimatedObjects : Set ((animatedAlgebras k) _⦋0⦌) :=
  {A | ∀ R : PolynomialAlgebraCat k, SSet.infinityCategoryOfSpaces.IsDiscrete
    ((SSet.homOfVertex ((animatedAlgebras.ι k).app _ A)).app _ (opVertex R))}

/-- A connective complex, as a module over the ground ring. -/
noncomputable def connectiveToModules :
    (underlying (connectiveVectProj k) : SSet.{u + 1}) ⟶ moduleCategory (groundSemifree k) :=
  SSet.Subcomplex.lift ((underlying (connectiveVectProj k)).ι ≫ (connectiveVect k).ι) (by
    rintro d _ ⟨x, rfl⟩
    exact x.2)

/-- The connective complexes whose homology is in degree zero alone, as objects of the underlying
infinity-category of the connective part of `Vect`: those in the heart of the modules over the
ground ring.  A commutative algebra object is discrete when its underlying complex is one.

See more: standard textbooks
Convention: homological degrees. -/
def discreteConnectiveComplexes :
    Set ((underlying (connectiveVectProj k) : SSet.{u + 1}) _⦋0⦌) :=
  (connectiveToModules k).app _ ⁻¹' heartObjects (groundSemifree k)

end DerivedGeometry
