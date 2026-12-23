import Canon.AlgebraicGeometry.Spectral.Pi0Algebra
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Discrete
import Canon.Lemmas.ComplementaryLemmas.Spectral.HomotopyModule
import Canon.Lemmas.HomotopyGroup.Basic

/-!
# Ordinary algebras as `E∞`-algebras

A commutative algebra over an ordinary ring `k` is a discrete `E∞`-algebra over the discrete
`E∞`-ring `k`. It is flat if the algebra is, and its path components give the algebra back.

## Main results

* `ComplementaryLemmas.discreteAlgebra P k`: the functor to `E∞`-algebras.
* `ComplementaryLemmas.discreteAlgebraPathComponents`: its path components.
* `ComplementaryLemmas.isFlat_discreteAlgebra`: flatness.
-/

universe u

open CategoryTheory EInfinityRingSpace
open scoped TensorProduct Topology Topology.Homotopy

noncomputable section

namespace ComplementaryLemmas

variable (P : Operad.EInfinityPair.{u})

private theorem hom_ext {A B : EInfinityRingSpace P} {f g : A ⟶ B}
    (h : ∀ x, Hom.toContinuousMap f x = Hom.toContinuousMap g x) : f = g := by
  obtain ⟨f, _, _⟩ := f
  obtain ⟨g, _, _⟩ := g
  obtain rfl : f = g := ContinuousMap.ext h
  rfl

variable (k : Type u) [CommRing k]

/-- Commutative algebras over a ring `k` as discrete `E∞`-algebras over the discrete `E∞`-ring
`k`. -/
def discreteAlgebra : CommAlgCat.{u} k ⥤ Under (ofCommRing P k) where
  obj B := Under.mk (show ofCommRing P k ⟶ ofCommRing P B from ofCommRingMap P (algebraMap k B))
  map {B C} f := Under.homMk
    (show ofCommRing P B ⟶ ofCommRing P C from ofCommRingMap P f.hom.toRingHom)
    (hom_ext P fun x => f.hom.commutes x)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An algebra is the set of path components of the discrete algebra. -/
def discreteAlgebraEquiv (B : CommAlgCat.{u} k) :
    B ≃ₐ[k] (pathComponentsFunctor (discretePi0 P k)).obj ((discreteAlgebra P k).obj B) :=
  { (discretePi0 P B).equiv with
    map_mul' := fun x y => (discretePi0 P B).map_mul x y
    map_add' := fun x y => (discretePi0 P B).map_add x y
    commutes' := fun _ => rfl }

/-- The path components of a discrete algebra give the algebra back. -/
def discreteAlgebraPathComponents :
    𝟭 _ ≅ discreteAlgebra P k ⋙ pathComponentsFunctor (discretePi0 P k) :=
  NatIso.ofComponents (fun B => CommAlgCat.isoMk (discreteAlgebraEquiv P k B)) fun _ => rfl

/-- The higher homotopy groups of a discrete ring vanish. -/
theorem subsingleton_homotopyGroup_ofCommRing (n : ℕ) :
    Subsingleton (π_ (n + 1) (ofCommRing P k).carrier (ofCommRing P k).zero) :=
  haveI : DiscreteTopology (ofCommRing P k).carrier := ⟨rfl⟩
  HomotopyGroup.subsingleton_of_totallyDisconnected _

/-- A flat algebra over an ordinary ring is a flat `E∞`-algebra. -/
theorem isFlat_discreteAlgebra (B : CommAlgCat.{u} k) [Module.Flat k B] :
    Hom.IsFlat ((discreteAlgebra P k).obj B).hom := by
  have hs (A : Type u) [CommRing A] (n : ℕ) :
      Subsingleton (Spectral.homotopyModule (discretePi0 P A) n).mod :=
    haveI := subsingleton_homotopyGroup_ofCommRing P A n
    (Spectral.homotopyModule (discretePi0 P A) n).equiv.subsingleton
  exact ⟨{
    R := discretePi0 P k
    S := discretePi0 P B
    φ := CommRingCat.ofHom (algebraMap k B)
    φ_mk := fun _ => rfl
    flat := RingHom.flat_algebraMap_iff.2 ‹_›
    M := Spectral.homotopyModule _
    N := Spectral.homotopyModule _
    tensorMap := fun _ => 0
    tensorMap_tmul := fun n _ _ _ _ => (hs B n).elim _ _
    bijective := fun n => ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, (hs B n).elim _ _⟩⟩ }⟩

end ComplementaryLemmas
