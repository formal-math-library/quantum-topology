/-
Points of the spectrum of a group algebra.
-/
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Points of the spectrum of a group algebra

For a commutative ring `R` and an abelian group `G`, the spectrum of the group algebra `R[G]` is
a group scheme over `Spec R`, and its points with values in an `R`-algebra `T` are the
homomorphisms from `G` to the units of `T`. This file gives that isomorphism of groups, its
behaviour under homomorphisms `G → H`, and the sets of homomorphisms to a commutative group `M`
from the integers, from a cyclic group and from a free abelian group with a basis.
-/

open CategoryTheory Opposite

open scoped MonObj

universe u

namespace AlgebraicGeometry

section Points

variable (R : Type u) [CommRing R] (G : Type u) [AddCommGroup G] (T : Type u) [CommRing T]
  [Algebra R T]

/-- The points with values in an `R`-algebra `T` of the spectrum of the group algebra `R[G]`, a
group scheme over `Spec R`, form the group of homomorphisms from `G` to the units of `T` with the
pointwise product. -/
noncomputable def groupAlgebraPointsMulEquiv :
    ((Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶
      (Spec (CommRingCat.of (AddMonoidAlgebra R G))).asOver (Spec (CommRingCat.of R))) ≃*
      (Multiplicative G →* Tˣ) :=
  ((Spec.mapMulEquiv (R := R) (S := AddMonoidAlgebra R G) (T := T)).symm.trans
    (AddMonoidAlgebra.liftMulEquiv (R := R) (M := G) (A := T)).symm).trans
      MonoidHom.toHomUnitsMulEquiv

variable {R G T}

/-- The homomorphism of a point sends `v` to the image of the basis element of `v` under the
ring homomorphism of the point. -/
theorem groupAlgebraPointsMulEquiv_apply
    (x : (Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶
      (Spec (CommRingCat.of (AddMonoidAlgebra R G))).asOver (Spec (CommRingCat.of R))) (v : G) :
    (groupAlgebraPointsMulEquiv R G T x (Multiplicative.ofAdd v) : T) =
      (Spec.preimage (R := CommRingCat.of (AddMonoidAlgebra R G)) (S := CommRingCat.of T)
        x.left).hom (AddMonoidAlgebra.single v 1) :=
  rfl

/-- A homomorphism `f : G → H` gives a morphism `Spec R[H] → Spec R[G]`, which on points is
composition with `f`. -/
theorem groupAlgebraPointsMulEquiv_comp {H : Type u} [AddCommGroup H] (f : G →+ H)
    (φ : (Spec (CommRingCat.of (AddMonoidAlgebra R H))).asOver (Spec (CommRingCat.of R)) ⟶
      (Spec (CommRingCat.of (AddMonoidAlgebra R G))).asOver (Spec (CommRingCat.of R)))
    (hφ : φ.left = Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R f)))
    (x : (Spec (CommRingCat.of T)).asOver (Spec (CommRingCat.of R)) ⟶
      (Spec (CommRingCat.of (AddMonoidAlgebra R H))).asOver (Spec (CommRingCat.of R))) :
    groupAlgebraPointsMulEquiv R G T (x ≫ φ) =
      (groupAlgebraPointsMulEquiv R H T x).comp (AddMonoidHom.toMultiplicative f) := by
  have h1 : Spec.preimage (R := CommRingCat.of (AddMonoidAlgebra R G)) (S := CommRingCat.of T)
      (x ≫ φ).left = CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R f) ≫
        Spec.preimage (R := CommRingCat.of (AddMonoidAlgebra R H)) (S := CommRingCat.of T)
          x.left := by
    apply Spec.map_injective
    refine (Spec.map_preimage _).trans (Eq.trans ?_ (Spec.map_comp _ _).symm)
    exact (congrArg (fun ψ => x.left ≫ ψ) hφ).trans
      (congrArg
        (fun ψ => ψ ≫ Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R f)))
        (Spec.map_preimage (R := CommRingCat.of (AddMonoidAlgebra R H))
          (S := CommRingCat.of T) x.left).symm)
  refine MonoidHom.ext fun v => Units.ext ?_
  obtain ⟨v, rfl⟩ := Multiplicative.ofAdd.surjective v
  rw [groupAlgebraPointsMulEquiv_apply, h1]
  show (Spec.preimage x.left).hom (AddMonoidAlgebra.mapDomain f (AddMonoidAlgebra.single v 1)) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

end Points

section Homomorphisms

variable (M : Type*) [CommGroup M]

/-- The homomorphisms from the cyclic group of order `n` to a commutative group `M` are the
elements of `M` whose `n`-th power is one: a homomorphism goes to the image of `1`. -/
def zmodHomEquiv (n : ℕ) : (Multiplicative (ZMod n) →* M) ≃ {a : M // a ^ n = 1} :=
  (AddMonoidHom.toMultiplicativeLeft.symm.trans (ZMod.lift n).symm).trans
    (((zmultiplesHom (Additive M)).symm.subtypeEquiv
      (q := fun a : Additive M => (n : ℤ) • a = 0) fun f => by
        rw [zmultiplesHom_symm_apply, ← map_zsmul]
        simp).trans
      (Additive.toMul.subtypeEquiv (p := fun a : Additive M => (n : ℤ) • a = 0)
        (q := fun a : M => a ^ n = 1) fun a => by
          rw [natCast_zsmul]
          exact Iff.rfl))

theorem zmodHomEquiv_apply (n : ℕ) (f : Multiplicative (ZMod n) →* M) :
    (zmodHomEquiv M n f : M) = f (Multiplicative.ofAdd 1) := by
  show f (Multiplicative.ofAdd ((1 : ℤ) : ZMod n)) = _
  rw [Int.cast_one]

/-- The homomorphisms from a free abelian group with basis `b` to a commutative group `M` are
the families of elements of `M` indexed by the basis, with the pointwise products: a
homomorphism goes to the images of the basis elements. -/
noncomputable def basisHomMulEquiv {I A : Type*} [AddCommGroup A] (b : Module.Basis I ℤ A) :
    (Multiplicative A →* M) ≃* (I → M) where
  toEquiv := AddMonoidHom.toMultiplicativeLeft.symm.trans
    (((addMonoidHomLequivInt ℤ).toEquiv.trans (b.constr ℤ).symm.toEquiv).trans
      (Equiv.piCongrRight fun _ => Additive.toMul))
  map_mul' _ _ := rfl

theorem basisHomMulEquiv_apply {I A : Type*} [AddCommGroup A] (b : Module.Basis I ℤ A)
    (f : Multiplicative A →* M) (i : I) :
    basisHomMulEquiv M b f i = f (Multiplicative.ofAdd (b i)) :=
  rfl

end Homomorphisms

end AlgebraicGeometry
