import Canon.AlgebraicGeometry.Group.Torsor
import Canon.AlgebraicGeometry.Group.Torsor.Sanity
import Mathlib.CategoryTheory.Monoidal.Internal.Types.Grp
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open scoped MonObj

namespace HT.Witnesses.AlgebraicGeometry.Group.Torsor

/-- The multiplicative group scheme `𝔾_m = Spec ℤ[T, T⁻¹]` over `Spec ℤ`. -/
abbrev Gm : Over (Spec (CommRingCat.of ℤ)) :=
  (Spec (CommRingCat.of (LaurentPolynomial ℤ))).asOver (Spec (CommRingCat.of ℤ))

/-- `𝔾_m` over `Spec ℤ` with its right translation action on itself. -/
@[instance_reducible]
def gmRightAct : RightActObj Gm Gm := RightActObj.rightRegular Gm

attribute [local instance] RightActObj.rightRegular

/-- `𝔾_m = Spec ℤ[T, T⁻¹]` is an affine group scheme over `Spec ℤ`. -/
theorem isAffineGroupScheme_gm : Scheme.IsAffineGroupScheme Gm :=
  Scheme.isAffineGroupScheme_spec

/-- The trivial `𝔾_m`-torsor over `Spec ℤ`: `𝔾_m` with its right translation action. -/
theorem isTorsor_gm : Scheme.IsTorsor Gm Gm :=
  Scheme.isTorsor_self Gm

/-- The trivial `𝔾_m`-torsor induced along the inversion automorphism `ι : 𝔾_m ⟶ 𝔾_m`: the
total space is `𝔾_m`, with `x ↦ x⁻¹` as the `ι`-equivariant map, `(x b)⁻¹ = x⁻¹ b⁻¹`. -/
def inducedTorsorGmInv :
    haveI := isTorsor_gm
    Scheme.InducedTorsor ι[Gm] Gm :=
  haveI := isTorsor_gm
  { obj := Gm
    isTorsor := isTorsor_gm
    incl := ι[Gm]
    act_comp := fun x b => by
      change (x * b) ≫ ι[Gm] = (x ≫ ι[Gm]) * (b ≫ ι[Gm])
      rw [MonObj.mul_comp] }

section Conj

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] (G : C) [GrpObj G]

/-- The right action of a group object on itself by conjugation, `g^u = u⁻¹ g u`. -/
@[instance_reducible]
def conjAct : RightMulDistribModObj G G where
  act := (snd G G)⁻¹ * fst G G * snd G G
  act_one x := by
    simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, inv_one, one_mul, mul_one]
  act_mul x g h := by
    simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, mul_inv_rev, mul_assoc]
  mul_act g g' u := by
    simp only [MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd, mul_assoc,
      mul_inv_cancel_left]

end Conj

/-- The symmetric group `S₃ = Perm (Fin 3)` as a group object in `Type`. -/
abbrev S3 : Grp (Type) := GrpTypeEquivalenceGrp.inverse.obj (GrpCat.of (Equiv.Perm (Fin 3)))

/-- `S₃` acting on itself by conjugation `g^u = u⁻¹ g u`, by group automorphisms. -/
@[instance_reducible]
def s3ConjAct : RightMulDistribModObj S3.X S3.X := conjAct S3.X

/-- The conjugation action on `S₃` is not trivial: `(0 1)` conjugated by `(1 2)` is `(0 2)`. -/
theorem s3ConjAct_ne_trivial :
    ∃ g u : S3.X, (s3ConjAct.act : S3.X ⊗ S3.X ⟶ S3.X) (g, u) ≠ g :=
  ⟨Equiv.swap 0 1, Equiv.swap 1 2, by
    change (Equiv.swap 1 2)⁻¹ * Equiv.swap 0 1 * Equiv.swap 1 2 ≠
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3))
    decide⟩

end HT.Witnesses.AlgebraicGeometry.Group.Torsor

