import Canon.Bridge.Proofs.Lie.SerreModule
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Casimir

/-!
# The standard Casimir tensor of a semisimple Lie algebra with Chevalley generators

A nondegenerate invariant symmetric form with `d i * B (e i) (f i) = 1` has as its Casimir tensor
the image of the standard Casimir tensor of Serre's Lie algebra of the Cartan datum.

## Main results

* `Export.StandardCasimir.exists_isStandardCasimir_map_eq`
* `Export.StandardCasimir.isFiniteType_datum`
-/

noncomputable section

open scoped TensorProduct
open LieAlgebra QuantumGroup Bridge.SimpleLie Canon.SerreAlgebra

namespace Export.StandardCasimir

variable {ι : Type*} [Fintype ι] {C : CartanDatum ι} {I : Type} (e : I ≃ ι)

/-- A datum of finite type, numbered by `I`, is a datum of finite type of the older part of the library. -/
theorem isFiniteType_datum (hC : C.IsFiniteType) : (datum C e).IsFiniteType := by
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
  refine C'.isFiniteType_toOther fun β hβ => ?_
  have := hC (β ∘ e.symm) fun h0 => hβ (funext fun i => by simpa using congrFun h0 (e i))
  rw [CartanDatum.rootNorm_eq_sum, ← e.sum_comp] at this
  simp only [← e.sum_comp (fun j => (β ∘ e.symm) (e _) * (β ∘ e.symm) j * _)] at this
  simpa [CartanDatum.rootNorm_eq_sum, C', ← e.sum_comp] using this

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {H : LieSubalgebra ℂ g} {b : LieAlgebra.Basis ι H} [DecidableEq I]

/-- The Casimir tensor of a normalised form is the image of a standard Casimir tensor. -/
theorem exists_isStandardCasimir_map_eq [Fintype I] (hA : ∀ i j, C.cartan i j = b.A j i)
    (hC : C.IsFiniteType) {B : LinearMap.BilinForm ℂ g} (hsymm : B.IsSymm)
    (hinv : B.lieInvariant g) (hnd : B.Nondegenerate)
    (hd : ∀ i, (C.d i : ℂ) * B (b.e i) (b.f i) = 1) :
    ∃ t : (datum C e).lieAlgebra ℂ ⊗[ℂ] (datum C e).lieAlgebra ℂ,
      Canon.FiniteType.IsStandardCasimir (datum C e) t ∧
        TensorProduct.map (serreHom e hA).toLinearMap (serreHom e hA).toLinearMap t =
          casimirTensor B := by
  let Ψ := (serreHom e hA).toLinearMap
  let B' := B.compl₁₂ Ψ Ψ
  have hs : ∀ x y, B' x y = B' y x := fun _ _ => hsymm.eq _ _
  have hi : ∀ x y z, B' ⁅x, y⁆ z = B' x ⁅y, z⁆ := fun a c d => by
    simp only [B', Ψ, LinearMap.compl₁₂_apply, LieHom.coe_toLinearMap, LieHom.map_lie]
    exact (B.lieInvariant_iff_forall_apply_lie.1 hinv) _ _ _
  have hef : ∀ i, B' ((datum C e).lieE ℂ i) ((datum C e).lieF ℂ i) = (C.d (e i) : ℂ)⁻¹ :=
    fun i => by
      change B (serreHom e hA _) (serreHom e hA _) = _
      rw [(serreHom_gen e hA i).2.1, (serreHom_gen e hA i).2.2]
      exact eq_inv_of_mul_eq_one_right (hd _)
  have hd0 : ∀ i, (C.d (e i) : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (C.d_pos _).ne'
  obtain ⟨t, ht, -, -, -⟩ := exists_casimirTensor.{0} (isFiniteType_datum e hC) hs hi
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

end Export.StandardCasimir

end
