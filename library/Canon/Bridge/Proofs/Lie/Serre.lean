import Canon.Bridge.Proofs.Lie.DefiningForm
import Canon.Bridge.Proofs.QuantumGroup.Hadic.Deformation
import Canon.Bridge.Proofs.QuantumLie.Datum
import Canon.Lemmas.Lie.BlockForm
import Canon.Lemmas.Lie.CasimirSymm
import Canon.Lemmas.Lie.NormalisedCasimir
import Canon.Lemmas.Lie.Split.Serre
import Canon.Lie.Casimir
import Canon.Other.Proofs.FiniteType.StandardCasimir
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Casimir
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.InvariantForm

/-!
# A simple Lie algebra with a defining form and Serre's Lie algebra

Chevalley generators indexed through `e : I ≃ ι` give a homomorphism from Serre's Lie algebra of
the Cartan datum onto the simple Lie algebra. For a defining form it carries a standard Casimir
tensor to the Casimir tensor of the form, and the linear forms with integral values on the
coroots are the weight lattice, with half the form on the dual as the pairing.

## Main results

* `Bridge.SimpleLie.serreHom`: Serre's Lie algebra maps onto the simple Lie algebra.
* `Bridge.SimpleLie.exists_isStandardCasimir_map_eq`: the Casimir tensors correspond.
* `Bridge.SimpleLie.isRootMatch`: the weight lattice.
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra QuantumGroup Canon.SerreAlgebra

namespace Bridge.SimpleLie

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {H : LieSubalgebra ℂ g} (b : LieAlgebra.Basis ι H) (C : CartanDatum ι) {I : Type} (e : I ≃ ι)

/-- The Cartan datum numbered by `I`, as a datum of the other part of the library. -/
@[simps]
def datum : Canon.CartanDatum I where
  a i j := C.cartan (e i) (e j)
  d i := C.d (e i)
  d_pos i := C.d_pos (e i)
  a_self i := C.cartan_diag (e i)
  a_nonpos _ _ hij := C.cartan_nonpos _ _ (e.injective.ne hij)
  symmetrizable i j := C.symm (e i) (e j)

variable [DecidableEq I] {b C} (hA : ∀ i j, C.cartan i j = b.A j i)

section Hom

variable [FiniteDimensional ℂ g]

omit [DecidableEq I] in
include hA in
/-- The Chevalley generators satisfy Serre's relations of the datum. -/
theorem isSerreFamily : IsSerreFamily (Matrix.of (datum C e).a) g
    (fun i => b.h (e i)) (fun i => b.e (e i)) (fun i => b.f (e i)) where
  lie_H_H i j := b.lie_h_h _ _
  lie_E_F_self i := (b.sl2 _).lie_e_f
  lie_E_F_ne i j hij := b.lie_e_f_ne _ _ (e.injective.ne hij)
  lie_H_E i j := by rw [b.lie_h_e, Matrix.of_apply, datum_a, hA]
  lie_H_F i j := by rw [b.lie_h_f, neg_smul, Matrix.of_apply, datum_a, hA]
  serre_E i j := by
    rcases eq_or_ne i j with rfl | hij
    · rw [lie_self]
      exact Function.iterate_fixed (lie_zero _) _
    have h := b.ad_e_pow_apply_e (e.injective.ne hij)
    have hn := C.cartan_nonpos _ _ (e.injective.ne hij)
    rw [hA] at hn
    rw [show (1 - b.A (e j) (e i)).toNat = (-b.A (e j) (e i)).toNat + 1 by omega, pow_succ,
      Module.End.mul_apply, Module.End.pow_apply] at h
    rw [Matrix.of_apply, datum_a, hA]
    exact h
  serre_F i j := by
    rcases eq_or_ne i j with rfl | hij
    · rw [lie_self]
      exact Function.iterate_fixed (lie_zero _) _
    have h := b.ad_f_pow_apply_f (e.injective.ne hij)
    have hn := C.cartan_nonpos _ _ (e.injective.ne hij)
    rw [hA] at hn
    rw [show (1 - b.A (e j) (e i)).toNat = (-b.A (e j) (e i)).toNat + 1 by omega, pow_succ,
      Module.End.mul_apply, Module.End.pow_apply] at h
    rw [Matrix.of_apply, datum_a, hA]
    exact h

/-- The homomorphism of Serre's Lie algebra of the datum to the Lie algebra. -/
def serreHom : (datum C e).lieAlgebra ℂ →ₗ⁅ℂ⁆ g := lift (isSerreFamily e hA)

/-- The values of the homomorphism on the generators. -/
theorem serreHom_gen (i : I) : serreHom e hA ((datum C e).lieH ℂ i) = b.h (e i) ∧
    serreHom e hA ((datum C e).lieE ℂ i) = b.e (e i) ∧
    serreHom e hA ((datum C e).lieF ℂ i) = b.f (e i) :=
  lift_gen (isSerreFamily e hA) i

/-- The homomorphism is onto, as the `e i` and `f i` generate. -/
theorem serreHom_surjective : Function.Surjective (serreHom e hA) := by
  rw [← LieHom.range_eq_top, eq_top_iff, ← b.span_ef, LieSubalgebra.lieSpan_le]
  rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> obtain ⟨i, rfl⟩ := e.surjective j
  · exact ⟨_, (serreHom_gen e hA i).2.1⟩
  · exact ⟨_, (serreHom_gen e hA i).2.2⟩

end Hom

variable [FiniteDimensional ℂ g] [IsSimple ℂ g] {B : LinearMap.BilinForm ℂ g}

omit [DecidableEq I] in
include hA in
/-- The datum is of finite type. -/
theorem isFiniteType_datum : (datum C e).IsFiniteType := by
  classical
  have : Finite I := Finite.of_equiv ι e.symm
  cases nonempty_fintype I
  let C' : CartanDatum I :=
    { cartan := fun i j => C.cartan (e i) (e j)
      d := fun i => C.d (e i)
      cartan_diag := fun i => C.cartan_diag (e i)
      cartan_nonpos := fun _ _ hij => C.cartan_nonpos _ _ (e.injective.ne hij)
      d_pos := fun i => C.d_pos (e i)
      symm := fun i j => C.symm (e i) (e j) }
  exact C'.isFiniteType_toOther (isFiniteType (reindex b e) fun i j => hA (e i) (e j))

variable (hB : IsDefiningForm b C B)

include hB

omit [DecidableEq I] in
/-- A defining form has `d i * B (f i) (e i) = 1`. -/
theorem d_mul_apply_f_e (i : ι) : (C.d i : ℂ) * B (b.f i) (b.e i) = 1 := by
  have hdual := dualForm_baseSupp b hB
  obtain ⟨hA, -, -, hinv, -, -, i₀, hi₀⟩ := hB
  have hbij : Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g)) :=
    H.bijective_of_dualForm_ne_zero fun h0 => by
      have h1 := hdual i₀ i₀
      rw [h0, C.cartan_diag, hi₀] at h1
      norm_num at h1
  have hc := b.apply_f_e_ne_zero_of_bijective hinv hbij
  have h1 := b.dualForm_baseSupp_of_lieInvariant hinv hc i i
  rw [hdual, C.cartan_diag, ← hA i i, C.cartan_diag, eq_div_iff (hc i)] at h1
  push_cast at h1
  linear_combination h1 / 2

omit [DecidableEq I] in
/-- A simple root is represented by `d i • h i`. -/
theorem dualForm_baseSupp_eq (l : Module.Dual ℂ H) (i : ι) :
    H.dualForm B l (b.baseSupp i) = C.d i * l (b.h' i) := by
  have hd := d_mul_apply_f_e hB
  have hdual := dualForm_baseSupp b hB
  obtain ⟨hA, -, -, hinv, -, -, i₀, hi₀⟩ := hB
  have hbij : Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g)) :=
    H.bijective_of_dualForm_ne_zero fun h0 => by
      have h1 := hdual i₀ i₀
      rw [h0, C.cartan_diag, hi₀] at h1
      norm_num at h1
  obtain ⟨x, hx⟩ := hbij.2 l
  rw [H.dualForm_eq_apply_of_forall_apply_eq hbij (x := x) (y := (C.d i : ℂ) • b.h' i)
    (fun z => LinearMap.congr_fun hx z) fun z => by
      change B ((C.d i : ℂ) • b.h i) z = _
      rw [map_smul, LinearMap.smul_apply, b.apply_h_of_lieInvariant hinv, smul_eq_mul,
        mul_left_comm, hd, mul_one]]
  change B x ((C.d i : ℂ) • b.h i) = _
  rw [map_smul, smul_eq_mul]
  congr 1
  exact LinearMap.congr_fun hx (b.h' i)

/-- **The Casimir tensor of a defining form is a standard Casimir tensor.** -/
theorem exists_isStandardCasimir_map_eq [Fintype I] :
    ∃ t : (datum C e).lieAlgebra ℂ ⊗[ℂ] (datum C e).lieAlgebra ℂ,
      Canon.FiniteType.IsStandardCasimir (datum C e) t ∧
        TensorProduct.map (serreHom e hB.1).toLinearMap (serreHom e hB.1).toLinearMap t =
          casimirTensor B := by
  have hd := d_mul_apply_f_e hB
  obtain ⟨hA, -, hsymm, hinv, hnd, -⟩ := hB
  let Ψ := (serreHom e hA).toLinearMap
  let B' := B.compl₁₂ Ψ Ψ
  have hs : ∀ x y, B' x y = B' y x := fun _ _ => hsymm.eq _ _
  have hi : ∀ x y z, B' ⁅x, y⁆ z = B' x ⁅y, z⁆ := fun a c d => by
    simp only [B', Ψ, LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap, LieHom.map_lie]
    exact (B.lieInvariant_iff_forall_apply_lie.1 hinv) _ _ _
  have hef : ∀ i, B' ((datum C e).lieE ℂ i) ((datum C e).lieF ℂ i) = (C.d (e i) : ℂ)⁻¹ := fun i => by
    change B (serreHom e hA _) (serreHom e hA _) = _
    rw [(serreHom_gen e hA i).2.1, (serreHom_gen e hA i).2.2, hsymm.eq]
    exact eq_inv_of_mul_eq_one_right (hd _)
  have hd0 : ∀ i, (C.d (e i) : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (C.d_pos _).ne'
  obtain ⟨t, ht, -, -, -⟩ := exists_casimirTensor.{0} (isFiniteType_datum e hA) hs hi
    (w := fun i => (C.d (e i) : ℂ)⁻¹) hef fun i => inv_ne_zero (hd0 i)
  refine ⟨t, ⟨B', hs, hi, fun i => ?_, ht⟩, ?_⟩
  · rw [hef i, datum_d, mul_inv_cancel₀ (hd0 i)]
  have hbij := bijective_of_nondegenerate hnd
  have hc : TensorProduct.comm ℂ g g (TensorProduct.map Ψ Ψ t) = casimirTensor B := by
    refine tensor_ext_of_lid_rTensor_flip B hbij fun z => ?_
    obtain ⟨z, rfl⟩ := serreHom_surjective e hA z
    have key : ∀ u, TensorProduct.lid ℂ g ((B.flip (Ψ z)).rTensor g
        (TensorProduct.comm ℂ g g (TensorProduct.map Ψ Ψ u))) =
        Ψ (TensorProduct.rid ℂ _ ((B'.flip z).lTensor _ u)) := fun u => by
      induction u using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => simp [B']
      | add x y hx hy => simp [map_add, hx, hy]
    rw [lid_rTensor_flip_casimirTensor B hbij]
    exact (key t).trans (congrArg Ψ (ht z))
  have hsym := (isSymmInvariantTensor_casimirTensor_of_isSymm B hsymm hinv).1
  rw [← hsym, ← hc]
  exact (TensorProduct.comm_comm ℂ g g _).symm

omit hB

/-- The linear form with the given integral values on the coroots. -/
def weightMap (b : LieAlgebra.Basis ι H) : (I → ℤ) →+ Module.Dual ℂ H :=
  AddMonoidHom.mk' (fun μ => b.corootBasis.constr ℂ fun j => (μ (e.symm j) : ℂ)) fun μ ν =>
    b.corootBasis.ext fun j => by simp only [LinearMap.add_apply, Module.Basis.constr_basis,
      Pi.add_apply, Int.cast_add]

omit [DecidableEq I] [FiniteDimensional ℂ g] [IsSimple ℂ g] in
/-- Its values on the coroots. -/
theorem weightMap_h' (μ : I → ℤ) (i : I) : weightMap e b μ (b.h' (e i)) = (μ i : ℂ) := by
  rw [← b.corootBasis_apply, weightMap, AddMonoidHom.mk'_apply, Module.Basis.constr_basis,
    e.symm_apply_apply]

include hB

omit [DecidableEq I] in
/-- Half the form on the dual pairs a linear form with a simple root by half of `d i` times the
value on the coroot. -/
theorem pairing_half_dualForm (l : Module.Dual ℂ H) (i : ι) :
    HadicWeightRep.pairing ((1 / 2 : ℂ) • H.dualForm B) l (b.baseSupp i) =
      C.d i / 2 * l (b.h' i) := by
  have hs : ∀ x y, B x y = B y x := fun x y => hB.2.2.1.eq x y
  rw [HadicWeightRep.pairing]
  simp only [LinearMap.smul_apply, smul_eq_mul, dualForm_comm hs (b.baseSupp i) l,
    dualForm_baseSupp_eq hB]
  ring

omit [DecidableEq I] in
/-- The form of the h-adic quantum group of a defining form is a form of the Lie algebra. -/
theorem form_baseSupp (i : ι) :
    ((1 / 2 : ℂ) • H.dualForm B) (b.baseSupp i) (b.baseSupp i) ≠ 0 ∧
      ∀ l : Module.Dual ℂ H,
        HadicWeightRep.pairing ((1 / 2 : ℂ) • H.dualForm B) l (b.baseSupp i) =
          ((1 / 2 : ℂ) • H.dualForm B) (b.baseSupp i) (b.baseSupp i) / 2 * l (b.h' i) := by
  have h : ((1 / 2 : ℂ) • H.dualForm B) (b.baseSupp i) (b.baseSupp i) = C.d i := by
    simp [dualForm_baseSupp b hB i i, C.cartan_diag]
    ring
  rw [h]
  exact ⟨Nat.cast_ne_zero.2 (C.d_pos i).ne', fun l => pairing_half_dualForm hB l i⟩

omit [DecidableEq I] in
/-- Half the form on the dual of a defining form gives the data of a symmetrizable Cartan
matrix. -/
theorem isCartanForm_half_dualForm :
    IsCartanForm ((1 / 2 : ℂ) • H.dualForm B) b.baseSupp where
  isSymm := ⟨fun l m => by
    simp only [LinearMap.smul_apply,
      dualForm_comm (fun x y => hB.2.2.1.eq x y) l m]⟩
  linearIndependent := b.linearIndependent_baseSupp
  root_self_ne_zero i := (form_baseSupp hB i).1
  exists_coroot i := ⟨b.h' i, fun l => by
    rw [← (form_baseSupp hB i).2 l]
    simp only [HadicWeightRep.pairing, LinearMap.smul_apply,
      dualForm_comm (fun x y => hB.2.2.1.eq x y) (b.baseSupp i) l, add_self_div_two]⟩
  cartan_nonpos i j hij := by
    have h : ((1 / 2 : ℂ) • H.dualForm B) (b.baseSupp i) (b.baseSupp j) =
        C.d i / 2 * (C.cartan i j : ℂ) := by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
        dualForm_baseSupp b hB i j]
      ring
    have hi : ((1 / 2 : ℂ) • H.dualForm B) (b.baseSupp i) (b.baseSupp i) = C.d i := by
      simp [dualForm_baseSupp b hB i i, C.cartan_diag]
      ring
    refine ⟨(-C.cartan i j).toNat, ?_⟩
    have hc : ((-C.cartan i j).toNat : ℂ) = -(C.cartan i j : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (neg_nonneg.2 (C.cartan_nonpos i j hij)),
        Int.cast_neg]
    have hd : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
    rw [h, hi, hc, neg_neg]
    field_simp

omit [DecidableEq I] in
/-- **The weight lattice of the datum is the group of linear forms integral on the coroots.** -/
theorem isRootMatch : HadicWeight.IsRootMatch (ι := ι) (weightMap e b).range
    ((1 / 2 : ℂ) • H.dualForm B) b.baseSupp (datum C e).weightLattice (weightMap e b) (1 / 2) e where
  injective μ ν h := funext fun i => Int.cast_injective (α := ℂ) (by
    rw [← weightMap_h' (b := b) e μ i, h, weightMap_h'])
  range_eq := rfl
  map_root i := b.corootBasis.ext fun j => by
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [b.corootBasis_apply, weightMap_h', b.baseSupp_apply_h']
    exact congrArg Int.cast (hB.1 (e j) (e i))
  pairing_root i μ := by
    rw [pairing_half_dualForm hB, weightMap_h']
    simp [Canon.CartanDatum.weightLattice, div_eq_inv_mul]
  ne_zero := by norm_num

end Bridge.SimpleLie
