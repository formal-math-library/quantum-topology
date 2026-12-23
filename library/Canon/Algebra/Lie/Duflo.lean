import Canon.Algebra.Lie.Metrized.Casimir
import Canon.Algebra.Lie.UniversalEnveloping
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Substitution


open Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace SymmetricAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

noncomputable def mkDerivationEquiv :
    (M →ₗ[R] SymmetricAlgebra R M) ≃ₗ[R]
      Derivation R (SymmetricAlgebra R M) (SymmetricAlgebra R M) :=
  let φ (f : M →ₗ[R] SymmetricAlgebra R M) :
      SymmetricAlgebra R M →ₐ[R] TrivSqZeroExt (SymmetricAlgebra R M) (SymmetricAlgebra R M) :=
    lift { toFun := fun m => .inl (ι R M m) + .inr (f m)
           map_add' := fun m n => by
             ext <;> simp only [map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add,
               TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
               TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero,
               zero_add, add_add_add_comm]
           map_smul' := fun r m => by
             ext <;> simp only [map_smul, TrivSqZeroExt.inl_smul, TrivSqZeroExt.inr_smul,
               TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_smul,
               TrivSqZeroExt.snd_smul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
               TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, smul_zero, add_zero, zero_add,
               RingHom.id_apply, smul_add] }
  have hfst (f : M →ₗ[R] SymmetricAlgebra R M) (a : SymmetricAlgebra R M) : (φ f a).fst = a := by
    have h : (TrivSqZeroExt.fstHom R _ _).comp (φ f) = AlgHom.id R _ :=
      algHom_ext <| LinearMap.ext fun m => by
        simp only [LinearMap.coe_comp, LinearMap.coe_coe, AlgHom.coe_comp, Function.comp_apply,
          lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.fstHom_apply,
          TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
          AlgHom.coe_id, id_eq, φ]
    exact AlgHom.congr_fun h a
  let D (f : M →ₗ[R] SymmetricAlgebra R M) :
      Derivation R (SymmetricAlgebra R M) (SymmetricAlgebra R M) :=
    Derivation.mk' { toFun := fun a => (φ f a).snd
                     map_add' := by simp only [map_add, TrivSqZeroExt.snd_add, implies_true]
                     map_smul' := by
                       simp only [map_smul, TrivSqZeroExt.snd_smul, RingHom.id_apply,
                         implies_true] }
      fun a b => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, hfst,
          op_smul_eq_mul, smul_eq_mul]
        ring
  have hD (f : M →ₗ[R] SymmetricAlgebra R M) (m : M) : D f (ι R M m) = f m := by
    simp only [Derivation.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, lift_ι_apply,
      TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, D, φ]
  have hext (D₁ D₂ : Derivation R (SymmetricAlgebra R M) (SymmetricAlgebra R M))
      (h : ∀ m, D₁ (ι R M m) = D₂ (ι R M m)) : D₁ = D₂ := by
    ext a
    induction a using SymmetricAlgebra.induction with
    | algebraMap r => simp only [Derivation.map_algebraMap]
    | ι m => exact h m
    | mul a b ha hb => simp only [Derivation.leibniz, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  { toFun := D
    map_add' := fun f g => hext _ _ fun m => by
      simp only [hD, LinearMap.add_apply, Derivation.coe_add, Pi.add_apply]
    map_smul' := fun r f => hext _ _ fun m => by
      simp only [hD, LinearMap.smul_apply, RingHom.id_apply, Derivation.coe_smul, Pi.smul_apply]
    invFun := fun D' => (D' : SymmetricAlgebra R M →ₗ[R] SymmetricAlgebra R M) ∘ₗ ι R M
    left_inv := fun f => LinearMap.ext fun m => hD f m
    right_inv := fun D' => hext _ _ fun m => hD _ m }

noncomputable def diffOp :
    SymmetricAlgebra R (Dual R M) →ₐ[R] Module.End R (SymmetricAlgebra R M) :=
  let e := mkDerivationEquiv (R := R) (M := M)
  let d : Dual R M →ₗ[R] Module.End R (SymmetricAlgebra R M) :=
    { toFun := fun ξ => (e (Algebra.linearMap R _ ∘ₗ ξ) :
        SymmetricAlgebra R M →ₗ[R] SymmetricAlgebra R M)
      map_add' := fun ξ η => by
        simp only [LinearMap.comp_add, map_add, Derivation.coe_add_linearMap]
      map_smul' := fun r ξ => by
        simp only [LinearMap.comp_smul, map_smul, Derivation.coe_smul_linearMap,
          RingHom.id_apply] }
  have hinv (D' : Derivation R _ _) (m : M) : e.symm D' m = D' (ι R M m) := id rfl
  have hD (f : M →ₗ[R] SymmetricAlgebra R M) (m : M) : e f (ι R M m) = f m :=
    (hinv _ m).symm.trans (LinearMap.congr_fun (e.symm_apply_apply f) m)
  have hcomm (ξ η : Dual R M) : d ξ * d η = d η * d ξ := by
    have h : ⁅e (Algebra.linearMap R _ ∘ₗ ξ), e (Algebra.linearMap R _ ∘ₗ η)⁆ = 0 :=
      e.symm.injective <| LinearMap.ext fun m => by
        simp only [hinv, Derivation.commutator_apply, hD, LinearMap.coe_comp, Function.comp_apply,
          Algebra.linearMap_apply, Derivation.map_algebraMap, sub_self, map_zero,
          LinearMap.zero_apply]
    refine LinearMap.ext fun a => ?_
    have ha := DFunLike.congr_fun h a
    rw [Derivation.commutator_apply, Derivation.zero_apply, sub_eq_zero] at ha
    exact ha
  RingCon.liftₐ (TensorAlgebra.symRingCon R (Dual R M)) (TensorAlgebra.lift R d) <|
    @id (TensorAlgebra.symRingCon R (Dual R M) ≤ RingCon.ker (TensorAlgebra.lift R d).toRingHom) <|
    RingCon.ringConGen_le.2 fun x y h => by
      cases h with
      | mul_comm ξ η =>
        simpa only [AlgHom.toRingHom_eq_coe, RingCon.ker_apply, RingHom.coe_coe, map_mul,
          TensorAlgebra.lift_ι_apply] using hcomm ξ η

end SymmetricAlgebra

namespace LieAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

noncomputable def adSymmetricAlgebra :
    L →ₗ⁅R⁆ Derivation R (SymmetricAlgebra R L) (SymmetricAlgebra R L) :=
  let e := SymmetricAlgebra.mkDerivationEquiv (R := R) (M := L)
  have hinv (D' : Derivation R _ _) (m : L) : e.symm D' m = D' (SymmetricAlgebra.ι R L m) :=
    id rfl
  have hD (f : L →ₗ[R] SymmetricAlgebra R L) (m : L) : e f (SymmetricAlgebra.ι R L m) = f m :=
    (hinv _ m).symm.trans (LinearMap.congr_fun (e.symm_apply_apply f) m)
  { toFun := fun x => e (SymmetricAlgebra.ι R L ∘ₗ (ad R L x : Module.End R L))
    map_add' := fun x y => by simp only [map_add, LinearMap.comp_add]
    map_smul' := fun r x => by simp only [map_smul, LinearMap.comp_smul, RingHom.id_apply]
    map_lie' := fun {x y} => e.symm.injective <| LinearMap.ext fun m => by
      simp only [LieHom.map_lie, LinearEquiv.symm_apply_apply, LinearMap.coe_comp,
        Function.comp_apply, LieHom.lie_apply, ad_apply, End.lie_apply, map_sub, hinv,
        Derivation.commutator_apply, hD] }

noncomputable def adUniversalEnvelopingAlgebra :
    L →ₗ⁅R⁆ Module.End R (UniversalEnvelopingAlgebra R L) :=
  (ad R (UniversalEnvelopingAlgebra R L)).comp (UniversalEnvelopingAlgebra.ι R)

end LieAlgebra

noncomputable def LinearMap.BilinForm.diffOp {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] (B : LinearMap.BilinForm R V) :
    SymmetricAlgebra R V →ₐ[R] Module.End R (SymmetricAlgebra R V) :=
  SymmetricAlgebra.diffOp.comp (SymmetricAlgebra.lift (SymmetricAlgebra.ι R (Dual R V) ∘ₗ B))

namespace LieAlgebra

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι] [DecidableEq ι]

noncomputable def jSeries [CharZero K] (b : Basis ι K L) : MvPowerSeries ι K :=
  let A : Matrix ι ι (MvPolynomial ι K) :=
    Matrix.of fun k l => ∑ i, MvPolynomial.X i * MvPolynomial.C (structureConstants b i l k)
  let E : Matrix ι ι (MvPowerSeries ι K) := Matrix.of fun k l α =>
    (if Even α.degree then ((2 : K) ^ α.degree * (α.degree + 1).factorial)⁻¹ else 0) *
      MvPolynomial.coeff α ((A ^ α.degree) k l)
  E.det

end LieAlgebra
