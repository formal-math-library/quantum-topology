import Canon.Lemmas.TensorCat.ModularRep
import Canon.FurtherTheorems.LocalModules.Proofs.SMatrix
import Canon.TensorCat.Condensation.Proofs.LocalDim

/-!
# The modular data of a category and of its local modules

Let `C` be a modular tensor category with twist `θ` and `A` a condensable algebra with `θ_A = 𝟙`.
Let `G` be the matrix of the multiplicities of the simple objects of `C` in the simple local
modules, and `F` that of the multiplicities of the simple local modules in the free modules on the
simple objects of `C`.  They intertwine the S-matrices up to the factor `d(A)`, and the matrices of
the twists (Kirillov–Ostrik, Theorem 4.1).

* `FurtherTheorems.Condensation.dualSMatrix_mul_eq`, `FurtherTheorems.Condensation.twistMatrix_mul_eq`:
  this for `G`.
* `FurtherTheorems.Condensation.mul_dualSMatrix_eq`, `FurtherTheorems.Condensation.mul_twistMatrix_eq`:
  this for `F`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Matrix

namespace FurtherTheorems.Condensation

open TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] {A : C} [MonObj A]
  [IsCommMonObj A] {θ : 𝟭 C ≅ 𝟭 C} [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass (LocalMod A))]
  {G : Matrix (SimpleClass C) (SimpleClass (LocalMod A)) k}
  {F : Matrix (SimpleClass (LocalMod A)) (SimpleClass C) k}

section Twist

variable [IsFusion k (LocalMod A)] [DecidableEq (SimpleClass C)]
  [DecidableEq (SimpleClass (LocalMod A))]

/-- The multiplicities of the objects in the local modules intertwine the twists. -/
theorem twistMatrix_mul_eq (hθ : IsTwist θ) (hθA : θ.hom.app A = 𝟙 A)
    (hG : ∀ V N, G V N = Module.finrank k (V.out ⟶ N.out.X)) :
    twistMatrix k θ * G = G * twistMatrix k (LocalMod.twistIso (A := A) hθ hθA) := by
  ext V N
  rw [twistMatrix, twistMatrix, diagonal_mul, mul_diagonal, hG]
  by_cases h0 : Module.finrank k (V.out ⟶ N.out.X) = 0
  · rw [h0, Nat.cast_zero, mul_zero, zero_mul]
  · rw [eq_of_finrank_hom_ne_zero (twistScalar_smul_id k θ
      (IsLocallyFinite.bijective_algebraMap_end k V.out)).symm
      (congrArg Subtype.val (twistScalar_smul_id k (LocalMod.twistIso (A := A) hθ hθA)
        (IsLocallyFinite.bijective_algebraMap_end k N.out)).symm) h0, mul_comm]

/-- The multiplicities of the local modules in the free modules intertwine the twists. -/
theorem mul_twistMatrix_eq (hA : IsCondensable k A) (hθ : IsTwist θ) (hθA : θ.hom.app A = 𝟙 A)
    (hF : ∀ N V, F N V =
      Module.finrank k ((LocalMod.toRightMod A).obj N.out ⟶ RightMod.free A V.out)) :
    F * twistMatrix k θ = twistMatrix k (LocalMod.twistIso (A := A) hθ hθA) * F := by
  have h := congrArg transpose (twistMatrix_mul_eq hθ hθA (G := Fᵀ) fun V N => by
    rw [transpose_apply, hF, finrank_toRightMod_hom_free k hA V.out N.out])
  rwa [transpose_mul, transpose_mul, transpose_transpose, twistMatrix, twistMatrix,
    diagonal_transpose, diagonal_transpose] at h

end Twist

variable [RightRigidCategory C] [RightRigidCategory (LocalMod A)]

/-- The multiplicities of the objects in the local modules intertwine the S-matrices `(s_{V, W})` up
to the factor `d(A)`. -/
theorem sMatrix_mul_eq [IsFusion k (LocalMod A)] (hA : IsCondensable k A) (hθ : IsRibbon θ)
    (hθA : θ.hom.app A = 𝟙 A) (hG : ∀ V N, G V N = Module.finrank k (V.out ⟶ N.out.X)) :
    sMatrix k θ * G = ribbonScalarDim k θ A •
      (G * sMatrix k (LocalMod.twistIso (A := A) hθ.1 hθA)) := by
  ext V N
  rw [Matrix.smul_apply, mul_apply, mul_apply, smul_eq_mul]
  simp only [hG]
  refine Eq.trans ?_ ((endScalar_sPairing_eq_sum k θ V.out N.out.X).symm.trans
    (endScalar_sPairing_forget k hA hθ hθA V.out N.out))
  exact Finset.sum_congr rfl fun W _ => mul_comm _ _

variable [CharZero k] [DecidableEq (SimpleClass C)] [DecidableEq (SimpleClass (LocalMod A))]

/-- **The multiplicities of the objects in the local modules intertwine the S-matrices**
`(s_{V^*, W})` up to the factor `d(A)`: up to the dimensions of the two categories, these are the
inverses of the matrices `(s_{V, W})`. -/
theorem dualSMatrix_mul_eq (hC : IsModularTensorCategory k θ) (hA : IsCondensable k A)
    (hθA : θ.hom.app A = 𝟙 A) (hG : ∀ V N, G V N = Module.finrank k (V.out ⟶ N.out.X)) :
    dualSMatrix k θ * G = ribbonScalarDim k θ A •
      (G * dualSMatrix k (LocalMod.twistIso (A := A) hC.1.2.1 hθA)) := by
  have hM : HasTrivialMugerCenter C := hC.hasTrivialMugerCenter k
  have hL := LocalMod.isModularTensorCategory_twistIso k hM hA hC.1.2 hθA
  have : IsFusion k (LocalMod A) := hL.1.1
  have hd := hA.ribbonScalarDim_ne_zero (θ := θ) hθA
  have hdet := (hC.isModular k).isUnit_det_sMatrix k
  have h : sMatrix k θ * (dualSMatrix k θ * G) = sMatrix k θ * (ribbonScalarDim k θ A •
      (G * dualSMatrix k (LocalMod.twistIso (A := A) hC.1.2.1 hθA))) := by
    rw [← Matrix.mul_assoc, (hC.isModular k).sMatrix_mul_dualSMatrix k, Matrix.mul_smul,
      ← Matrix.mul_assoc, sMatrix_mul_eq hA hC.1.2 hθA hG, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc, (hL.isModular k).sMatrix_mul_dualSMatrix k,
      LocalMod.premodularDim_twistIso k hM hA hC.1.2 hθA, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, smul_smul]
    congr 1
    field_simp
  rw [← nonsing_inv_mul_cancel_left (sMatrix k θ) (dualSMatrix k θ * G) hdet, h,
    nonsing_inv_mul_cancel_left _ _ hdet]

/-- **The multiplicities of the local modules in the free modules intertwine the S-matrices**
`(s_{V^*, W})` up to the factor `d(A)`. -/
theorem mul_dualSMatrix_eq (hC : IsModularTensorCategory k θ) (hA : IsCondensable k A)
    (hθA : θ.hom.app A = 𝟙 A) (hF : ∀ N V, F N V =
      Module.finrank k ((LocalMod.toRightMod A).obj N.out ⟶ RightMod.free A V.out)) :
    F * dualSMatrix k θ = ribbonScalarDim k θ A •
      (dualSMatrix k (LocalMod.twistIso (A := A) hC.1.2.1 hθA) * F) := by
  have hL := LocalMod.isModularTensorCategory_twistIso k (hC.hasTrivialMugerCenter k) hA hC.1.2 hθA
  have : IsFusion k (LocalMod A) := hL.1.1
  have h1 : (dualSMatrix k θ)ᵀ = dualSMatrix k θ :=
    ext fun a b => hC.1.2.dualSMatrix_symm k b a
  have h2 : (dualSMatrix k (LocalMod.twistIso (A := A) hC.1.2.1 hθA))ᵀ =
      dualSMatrix k (LocalMod.twistIso (A := A) hC.1.2.1 hθA) :=
    ext fun a b => hL.1.2.dualSMatrix_symm k b a
  have h := congrArg transpose (dualSMatrix_mul_eq hC hA hθA (G := Fᵀ) fun V N => by
    rw [transpose_apply, hF, finrank_toRightMod_hom_free k hA V.out N.out])
  rwa [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, h1, h2] at h

end FurtherTheorems.Condensation
