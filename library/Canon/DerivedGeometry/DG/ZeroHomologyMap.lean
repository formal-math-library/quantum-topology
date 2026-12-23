import Canon.DerivedGeometry.DG.Homology

/-!
# Functoriality of homology in degree zero

## Main definitions

* `CommDGAlgCat.zeroHomologyMap f`: the map `H₀(A) → H₀(B)` of a map of commutative dg algebras.
-/

universe u v

open CategoryTheory

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{v} k}

/-- The map `H₀(A) → H₀(B)` of a map of commutative dg algebras: the class of a cycle goes to
the class of its image. -/
noncomputable def zeroHomologyMap (f : A ⟶ B) : A.zeroHomology →ₐ[k] B.zeroHomology :=
  Ideal.quotientMapₐ (zeroBoundaries B) (zeroCyclesMap f) fun x ⟨y, hy, e⟩ =>
    ⟨f.hom.toAlgHom y, f.hom.map_mem hy, by
      rw [← f.hom.map_d, e]
      rfl⟩

/-- The map on homology carries the class of a cycle to the class of its image. -/
@[simp]
theorem zeroHomologyMap_toZeroHomology (f : A ⟶ B) (a : zeroCycles A) :
    zeroHomologyMap f (toZeroHomology A a) = toZeroHomology B (zeroCyclesMap f a) :=
  rfl

end CommDGAlgCat
