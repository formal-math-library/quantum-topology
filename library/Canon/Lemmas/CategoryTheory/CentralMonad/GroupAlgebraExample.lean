/-
The representations of the group of order two as a centralizable category with two half-braidings.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.Centralizer
import Canon.Hopf.FDRep.InductionOpmonoidal
import Canon.Lemmas.Hopf.DoubleCenter.FreeCentralizer
import Canon.Lemmas.Hopf.DoubleCenter.FreeStructure
import Canon.Lemmas.TensorCat.ModuleAdjoint.RightAction
import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The representations of the group algebra of order two over `ℚ`

* `CategoryTheory.GroupAlgebraExample.sample`: a centralizer of these representations, taken with
  the reversed tensor product.
* `CategoryTheory.GroupAlgebraExample.signUnit`: the unit object with the generator of the group
  as half-braiding.
* `CategoryTheory.GroupAlgebraExample.regularSwap`: the regular representation with the flip as
  half-braiding.
-/

noncomputable section

namespace CategoryTheory.GroupAlgebraExample

open MonoidalCategory Limits Opposite CentralMonad Hopf Hopf.DoubleCenter

open scoped TensorProduct

/-- The group algebra of the group of order two over the rationals. -/
abbrev H : Type := MonoidAlgebra ℚ (Multiplicative (ZMod 2))

/-- Its representations, with the tensor product reversed. -/
abbrev R : Type 1 := (FDRep ℚ H)ᴹᵒᵖ

/-- The chosen duals of the representations. -/
@[instance_reducible]
def rigid : RigidCategory R :=
  letI : LeftRigidCategory (FDRep ℚ H) := FDRep.rigidCategory.toLeftRigidCategory
  letI : RightRigidCategory R := MonoidalOpposite.rightRigidCategory (FDRep ℚ H)
  letI : LeftRigidCategory R := TensorCat.leftRigidCategoryMop (FDRep ℚ H)
  { }

attribute [local instance] rigid

/-- A centralizer of the representations. -/
def sample : Centralizer R :=
  centralizerOfConjCoend fun V => freeCoends ℚ H V

/-- The regular representation. -/
abbrev regular : R := MonoidalOpposite.mop (FDRep.regCoord ℚ H)

/-- Isomorphic representations have the same dimension. -/
theorem finrank_eq_of_iso {M N : R} (e : M ≅ N) :
    Module.finrank ℚ M.unmop.V = Module.finrank ℚ N.unmop.V :=
  (LinearEquiv.ofLinearMap (FDRep.underlyingMap e.hom.unmop) (FDRep.underlyingMap e.inv.unmop)
    (congrArg (fun f : N ⟶ N => FDRep.underlyingMap f.unmop) e.inv_hom_id)
    (congrArg (fun f : M ⟶ M => FDRep.underlyingMap f.unmop) e.hom_inv_id)).finrank_eq

/-- The coend of `V` has twice the dimension of `V`, for every centralizer. -/
theorem finrank_coend (Z : Centralizer R) (V : R) :
    Module.finrank ℚ (Z.cowedge V).pt.unmop.V = 2 * Module.finrank ℚ V.unmop.V := by
  rw [finrank_eq_of_iso ((Z.isColimit V).coconePointUniqueUpToIso (sample.isColimit V))]
  change Module.finrank ℚ
    (TensorProduct ℚ (Fin (Module.finrank ℚ H) → ℚ) V.unmop.V) = _
  rw [Module.finrank_tensorProduct, Module.finrank_fin_fun]
  congr 1
  rw [(MonoidAlgebra.coeffLinearEquiv ℚ).finrank_eq]
  simp

/-- The generator of the group. -/
def gen : H := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1

/-- The generator is an involution. -/
theorem gen_mul_gen : gen * gen = 1 := by
  rw [gen, MonoidAlgebra.single_mul_single, one_mul,
    show Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 by decide]
  rfl

/-- The generator, acting on a representation: an automorphism of it, since the group is
commutative. -/
def signIso (M : FDRep ℚ H) : M ≅ M :=
  FDRep.isoOfLinearEquiv
    (LinearEquiv.ofLinearMap (M.ρ gen) (M.ρ gen)
      (by change M.ρ _ * M.ρ _ = 1; rw [← map_mul, gen_mul_gen, map_one])
      (by change M.ρ _ * M.ρ _ = 1; rw [← map_mul, gen_mul_gen, map_one]))
    fun a => by
      change M.ρ _ * M.ρ a = M.ρ a * M.ρ _
      rw [← map_mul, ← map_mul, mul_comm]

/-- The generator gives an automorphism of the identity functor. -/
theorem signIso_natural {M N : R} (f : M ⟶ N) :
    f ≫ (signIso N.unmop).mop.hom = (signIso M.unmop).mop.hom ≫ f :=
  Quiver.Hom.unmop_inj (FDRep.hom_ext (f.unmop.2 _).symm)

/-- It is monoidal. -/
theorem signIso_tensor (M N : R) :
    (signIso (M ⊗ N).unmop).mop.hom =
      (signIso M.unmop).mop.hom ⊗ₘ (signIso N.unmop).mop.hom := by
  refine Quiver.Hom.unmop_inj (FDRep.hom_ext (TensorProduct.ext' fun x y => ?_))
  change tensorRep N.unmop.ρ M.unmop.ρ _ (x ⊗ₜ[ℚ] y) = _
  rw [tensorRep_apply, gen, MonoidAlgebra.comul_single]
  simp
  rfl

/-- The unit object with the generator as half-braiding. -/
def signUnit : Center R :=
  ⟨𝟙_ R,
    { β := fun X => λ_ X ≪≫ (signIso X.unmop).mop ≪≫ (ρ_ X).symm
      monoidal := fun X Y => by
        simp only [Iso.trans_hom, Iso.symm_hom]
        rw [signIso_tensor, tensorHom_def]
        monoidal
      naturality := fun {X Y} f => by
        simp only [Iso.trans_hom, Iso.symm_hom, leftUnitor_naturality_assoc, Category.assoc]
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
        rw [Category.assoc (λ_ X).hom, signIso_natural]
        simp }⟩

/-- The generator moves the regular representation. -/
theorem signIso_regular_ne : (signIso regular.unmop).mop.hom ≠ 𝟙 regular := by
  intro h
  have h1 := congrArg
    (fun f : regular ⟶ regular =>
      FDRep.underlyingMap f.unmop (FDRep.regCoordEquiv ℚ H 1)) h
  change (FDRep.regCoord ℚ H).ρ gen (FDRep.regCoordEquiv ℚ H 1) = FDRep.regCoordEquiv ℚ H 1 at h1
  rw [FDRep.regCoord_apply, mul_one] at h1
  have h2 := congrArg (fun x : H => x.coeff 1) ((FDRep.regCoordEquiv ℚ H).injective h1)
  simp [gen, MonoidAlgebra.one_def] at h2

/-- The flip of two representations: an isomorphism, since the group algebra is cocommutative. -/
def flip (M N : R) : M ⊗ N ≅ N ⊗ M :=
  Iso.mop (FDRep.isoOfLinearEquiv (M := N.unmop ⊗ M.unmop) (N := M.unmop ⊗ N.unmop)
    (TensorProduct.comm ℚ N.unmop.V M.unmop.V) fun a => by
      refine TensorProduct.ext' fun x y => ?_
      induction a using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp_all
      | single g r =>
        rw [show MonoidAlgebra.single g r = r • (MonoidAlgebra.single g 1 : H) by simp,
          map_smul, map_smul]
        change TensorProduct.comm ℚ _ _ (r • tensorRep N.unmop.ρ M.unmop.ρ _ (x ⊗ₜ[ℚ] y)) =
          r • tensorRep M.unmop.ρ N.unmop.ρ _ (y ⊗ₜ[ℚ] x)
        rw [tensorRep_apply, tensorRep_apply, MonoidAlgebra.comul_single]
        simp
        rfl)

/-- The regular representation with the flip as half-braiding. -/
def regularSwap : Center R :=
  ⟨regular,
    { β := fun X => flip regular X
      monoidal := fun _ _ =>
        Quiver.Hom.unmop_inj (FDRep.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
      naturality := fun _ =>
        Quiver.Hom.unmop_inj (FDRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)) }⟩

end CategoryTheory.GroupAlgebraExample

end
