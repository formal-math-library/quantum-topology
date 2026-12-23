import Canon.AlgebraicTopology.Quasicategory.DGAlgebra
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Flat and faithfully flat maps of commutative dg algebras

The homology of degree `0` of a commutative dg algebra is a commutative ring and the homology of
each degree is a module over it.  A map is flat when it is flat on homology of degree `0` and the
homology of its target is, degree by degree, the base change of the homology of its source.

## Main definitions

* `CommDGAlgCat.homologyZero A`: the ring `H₀(A)`;
* `CommDGAlgCat.homologyModule A n`: the `H₀(A)`-module `Hₙ(A)`;
* `CommDGAlgCat.homologyZeroMap f`, `CommDGAlgCat.homologyModuleMap f n`: the maps induced by a
  morphism;
* `CommDGAlgCat.IsFlatMap`, `CommDGAlgCat.IsFaithfullyFlatMap`.
-/

universe v u

open CategoryTheory

/-- A map `g : M → N` semilinear over a map `φ : R → S` of commutative rings exhibits `N` as the
base change of `M`: with `S` and `N` seen over `R` through `φ`, the map `S ⊗ M → N`,
`s ⊗ m ↦ s • g m`, is bijective. -/
def LinearMap.IsSemilinearBaseChange {R S M N : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] (g : M →ₛₗ[φ] N) : Prop :=
  letI := φ.toAlgebra
  letI := Module.compHom N φ
  haveI : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  IsBaseChange S
    ({ toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x } : M →ₗ[R] N)

namespace CommDGAlgCat

variable {R : Type u} [CommRing R] {A B C : CommDGAlgCat.{v} R}

/-- The product of homology classes of degrees `m` and `n` has degree `m + n`. -/
theorem homologyDeg_mul_mem {m n : ℤ} {a b : A.obj.homology} (ha : a ∈ A.obj.homologyDeg m)
    (hb : b ∈ A.obj.homologyDeg n) : a * b ∈ A.obj.homologyDeg (m + n) := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact ⟨x * y, SetLike.GradedMul.mul_mem (A := A.obj.deg) hx hy,
    map_mul (RingCon.mkₐ R _) x y⟩

/-- Homology classes of degree `0` commute with all homogeneous classes. -/
theorem homologyDeg_zero_commute {n : ℤ} {a b : A.obj.homology} (ha : a ∈ A.obj.homologyDeg 0)
    (hb : b ∈ A.obj.homologyDeg n) : a * b = b * a := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  have h : x * y = y * x := Subtype.ext (by
    have h := A.property hx hy
    rwa [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h)
  exact ((map_mul (RingCon.mkₐ R _) x y).symm.trans (congrArg _ h)).trans (map_mul _ y x)

variable (A)

/-- `H₀(A)` of a commutative dg algebra `A`, read inside the homology algebra as its classes of
degree `0`, so that it acts on every `Hₙ(A)`.  As an algebra it is `CommDGAlgCat.zeroHomology A`. -/
def homologyZero : Subalgebra R A.obj.homology :=
  Submodule.toSubalgebra (A.obj.homologyDeg 0)
    ⟨1, SetLike.GradedOne.one_mem (A := A.obj.deg), map_one (RingCon.mkₐ R _)⟩
    fun _ _ ha hb => by simpa using homologyDeg_mul_mem ha hb

/-- `H₀(A)` is a commutative ring. -/
instance : CommRing A.homologyZero :=
  { (inferInstance : Ring A.homologyZero) with
    mul_comm := fun a b => Subtype.ext (homologyDeg_zero_commute a.2 b.2) }

/-- The module `Hₙ(A)` over `H₀(A)`: the homology classes of degree `n`, under multiplication by
classes of degree `0`. -/
def homologyModule (n : ℤ) : Submodule A.homologyZero A.obj.homology where
  carrier := A.obj.homologyDeg n
  add_mem' := add_mem
  zero_mem' := zero_mem _
  smul_mem' a _ hb := by simpa [Subalgebra.smul_def] using homologyDeg_mul_mem a.2 hb

/-- The module structure of `Hₙ(A)` over `H₀(A)`, found directly. -/
instance (n : ℤ) : Module A.homologyZero (A.homologyModule n) :=
  (A.homologyModule n).module

variable {A}

/-- The map induced on homology by a morphism preserves degrees. -/
theorem homologyMap_mem (f : A ⟶ B) {n : ℤ} {h : A.obj.homology}
    (hh : h ∈ A.obj.homologyDeg n) :
    DGAlgCat.homologyMap f.hom h ∈ B.obj.homologyDeg n := by
  obtain ⟨z, hz, rfl⟩ := hh
  exact ⟨_, f.hom.map_mem hz, rfl⟩

/-- The ring map `H₀(A) → H₀(B)` induced by a morphism. -/
noncomputable def homologyZeroMap (f : A ⟶ B) : A.homologyZero →+* B.homologyZero :=
  (((DGAlgCat.homologyMap f.hom).comp A.homologyZero.val).codRestrict B.homologyZero
    fun x => homologyMap_mem f x.2).toRingHom

/-- The map `Hₙ(A) → Hₙ(B)` induced by a morphism, semilinear over `H₀(A) → H₀(B)`. -/
noncomputable def homologyModuleMap (f : A ⟶ B) (n : ℤ) :
    A.homologyModule n →ₛₗ[homologyZeroMap f] B.homologyModule n where
  toFun x := ⟨DGAlgCat.homologyMap f.hom x, homologyMap_mem f x.2⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := Subtype.ext
    (map_mul (DGAlgCat.homologyMap f.hom) (a : A.obj.homology) (x : A.obj.homology))

/-- In every degree `n` the homology of the target of `f` is the base change of that of its
source: the map `H₀(B) ⊗ Hₙ(A) → Hₙ(B)` over `H₀(A)`, `b ⊗ a ↦ b · f(a)`, is bijective. -/
def IsHomologyBaseChange (f : A ⟶ B) : Prop :=
  ∀ n : ℤ, (homologyModuleMap f n).IsSemilinearBaseChange

/-- A map `f : A → B` of commutative dg algebras is *flat* if `H₀(A) → H₀(B)` is flat and, in
every degree `n`, the natural map `Hₙ(A) ⊗ H₀(B) → Hₙ(B)` over `H₀(A)` is bijective.

See more: gaitsgory-rozenblyum-vol1 p.147
See more: lurie-ha p.1240
Convention: maps of commutative dg algebras model maps of animated algebras over a field of characteristic zero, with homology for homotopy groups; all integers `n` are asked, only those `n ≥ 0` mattering in the source's connective case. -/
def IsFlatMap (f : A ⟶ B) : Prop :=
  (homologyZeroMap f).Flat ∧ IsHomologyBaseChange f

/-- A map `f : A → B` of commutative dg algebras is *faithfully flat* if `H₀(A) → H₀(B)` is
faithfully flat and, in every degree `n`, the natural map `Hₙ(A) ⊗ H₀(B) → Hₙ(B)` over `H₀(A)`
is bijective.

See more: gaitsgory-rozenblyum-vol1 p.148
Convention: maps of commutative dg algebras model maps of animated algebras over a field of characteristic zero, with homology for homotopy groups; all integers `n` are asked, only those `n ≥ 0` mattering in the source's connective case. -/
def IsFaithfullyFlatMap (f : A ⟶ B) : Prop :=
  (homologyZeroMap f).FaithfullyFlat ∧ IsHomologyBaseChange f

end CommDGAlgCat
