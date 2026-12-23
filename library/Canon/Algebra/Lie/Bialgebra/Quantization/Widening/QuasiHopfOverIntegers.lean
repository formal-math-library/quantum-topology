import Canon.Algebra.Lie.Bialgebra.Quantization
import Mathlib.RingTheory.HopfAlgebra.Convolution


noncomputable section

open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst)
open TensorProduct (lid rid)

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

universe u v

namespace QuasiHopfOverIntegers

section Series

variable {k : Type u} [CommRing k] {V W X V' W' : Type*} [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid X] [Module k X] [AddCommMonoid V'] [Module k V']
  [AddCommMonoid W'] [Module k W']

theorem seriesComp_const (f : W →ₗ[k] X) (f' : V →ₗ[k] W) :
    seriesComp (seriesConst f) (seriesConst f') = seriesConst (f ∘ₗ f') := by
  funext n
  rcases n with _ | n
  · simp [seriesComp, seriesConst]
  · simp [seriesComp, seriesConst, Finset.Nat.antidiagonal_succ]

theorem seriesTensor_const (f : V →ₗ[k] W) (f' : V' →ₗ[k] W') :
    seriesTensor (seriesConst f) (seriesConst f') = seriesConst (TensorProduct.map f f') := by
  funext n
  rcases n with _ | n
  · simp [seriesTensor, seriesConst]
  · simp [seriesTensor, seriesConst, Finset.Nat.antidiagonal_succ]

end Series

section Shuffle

variable {k : Type u} [CommRing k] {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

theorem map_mul_shuffle (f : B ⊗[k] B →ₗ[k] B) (hf : ∀ x y, f (x ⊗ₜ y) = x * y)
    (X Y : A ⊗[k] B) : TensorProduct.map (LinearMap.mul' k A) f
      (TensorProduct.tensorTensorTensorComm k A B A B (X ⊗ₜ Y)) = X * Y := by
  induction X with
  | zero => simp
  | add a b ha hb => simp [TensorProduct.add_tmul, add_mul, ha, hb]
  | tmul a b =>
    induction Y with
    | zero => simp
    | add c d hc hd => simp [TensorProduct.tmul_add, mul_add, hc, hd]
    | tmul c d => simp [hf]

end Shuffle

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

theorem m₂_tmul (X Y : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) :
    TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
      (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
      (TensorProduct.tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g) (X ⊗ₜ Y)) = X * Y :=
  map_mul_shuffle _ (fun _ _ => LinearMap.mul'_apply) X Y

theorem m₃_tmul (X Y : UniversalEnvelopingAlgebra k g ⊗[k]
    (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) :
    TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
      (TensorProduct.map (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
        (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) ∘ₗ
        (TensorProduct.tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g) (UniversalEnvelopingAlgebra k g)
          (UniversalEnvelopingAlgebra k g)).toLinearMap)
      (TensorProduct.tensorTensorTensorComm k (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g)
        (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) (X ⊗ₜ Y)) =
      X * Y :=
  map_mul_shuffle _ (fun x y => by simpa using m₂_tmul k g x y) X Y

theorem antipode_involutive :
    Function.Involutive
      (HopfAlgebra.antipode k :
        UniversalEnvelopingAlgebra k g →ₗ[k] UniversalEnvelopingAlgebra k g) := by
  have hι : ∀ x : g, HopfAlgebra.antipode k
      (UniversalEnvelopingAlgebra.ι k x : UniversalEnvelopingAlgebra k g) =
      -UniversalEnvelopingAlgebra.ι k x := fun x => by
    change UniversalEnvelopingAlgebra.antipode k g _ = _
    simp [UniversalEnvelopingAlgebra.antipode, UniversalEnvelopingAlgebra.antipodeLieHom]
  let T : UniversalEnvelopingAlgebra k g →ₐ[k] UniversalEnvelopingAlgebra k g :=
    AlgHom.ofLinearMap (HopfAlgebra.antipode k ∘ₗ HopfAlgebra.antipode k)
      (by simp) (fun x y => by simp [HopfAlgebra.antipode_mul_antidistrib])
  have hT : T = AlgHom.id k _ := UniversalEnvelopingAlgebra.hom_ext k <| LieHom.ext fun x => by
    change HopfAlgebra.antipode k (HopfAlgebra.antipode k
      (UniversalEnvelopingAlgebra.ι k x : UniversalEnvelopingAlgebra k g)) =
      UniversalEnvelopingAlgebra.ι k x
    rw [hι, map_neg, hι, neg_neg]
  intro a
  simpa [T] using congr($hT a)

theorem exists_undeformed :
    ∃ A : QuasiHopfQUEAlgebra k g,
      (A.mul = seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g)) ∧
        A.unit = seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)) ∧
        A.comul = seriesConst Coalgebra.comul ∧ A.counit = seriesConst Coalgebra.counit) ∧
      A.assoc = seriesConst (Algebra.linearMap k _) := by
  have hr : LinearMap.mul' k (UniversalEnvelopingAlgebra k g) ∘ₗ
      (TensorProduct.map LinearMap.id (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)) ∘ₗ
      (rid k (UniversalEnvelopingAlgebra k g)).symm.toLinearMap) = LinearMap.id :=
    LinearMap.ext fun x => by simp
  refine ⟨{ mul := seriesConst (LinearMap.mul' k (UniversalEnvelopingAlgebra k g))
            unit := seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g))
            comul := seriesConst Coalgebra.comul
            counit := seriesConst Coalgebra.counit
            mul_zero := Pi.single_eq_same _ _
            unit_zero := Pi.single_eq_same _ _
            comul_zero := Pi.single_eq_same _ _
            counit_zero := Pi.single_eq_same _ _
            mul_assoc := by
              simp only [seriesTensor_const, seriesComp_const]; congr 1
              exact TensorProduct.ext_threefold fun x y z => by simp [mul_assoc]
            unit_mul := by
              simp only [seriesTensor_const, seriesComp_const]; congr 1
              exact TensorProduct.ext' fun r x => by simp [Algebra.smul_def]
            mul_unit := by
              simp only [seriesTensor_const, seriesComp_const]; congr 1
              exact TensorProduct.ext' fun x r => by simp [Algebra.smul_def, Algebra.commutes]
            comul_mul := by
              simp only [seriesTensor_const, seriesComp_const]; congr 1
              exact TensorProduct.ext' fun x y => by simp [m₂_tmul]
            comul_unit := by
              simp only [seriesTensor_const, seriesComp_const]; congr 1
              exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
            counit_mul := by
              simp only [seriesTensor_const, seriesComp_const]; congr 1
              exact TensorProduct.ext' fun x y => by simp
            counit_unit := by
              simp only [seriesComp_const]; congr 1
              exact LinearMap.ext_ring (by simp)
            counit_comul := by
              simp only [seriesTensor_const, seriesComp_const]; congr 1
              refine (Coalgebra.rTensor_counit_comp_comul (R := k)
                (A := UniversalEnvelopingAlgebra k g)).trans ?_
              exact LinearMap.ext fun x => by simp
            comul_counit := by
              simp only [seriesTensor_const, seriesComp_const]; congr 1
              refine (Coalgebra.lTensor_counit_comp_comul (R := k)
                (A := UniversalEnvelopingAlgebra k g)).trans ?_
              exact LinearMap.ext fun x => by simp
            assoc := seriesConst (Algebra.linearMap k _)
            assocInv := seriesConst (Algebra.linearMap k _)
            assoc_zero := Pi.single_eq_same _ _
            assoc_inv := ?_
            comul_comul := ?_
            pentagon := ?_
            assoc_counit := ?_
            exists_antipode := ⟨seriesConst (HopfAlgebra.antipode k),
              seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)),
              seriesConst (Algebra.linearMap k (UniversalEnvelopingAlgebra k g)), ?_⟩ },
    ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ <;>
    (try dsimp only) <;>
    simp only [seriesTensor_const, seriesComp_const]
  · constructor <;> congr 1 <;> exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
  · congr 1
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
      TensorProduct.lid_symm_apply, TensorProduct.map_tmul, Algebra.linearMap_apply, map_one,
      m₃_tmul, mul_one, one_mul]
    exact (Coalgebra.coassoc_apply x).symm
  · congr 1
    exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
  · congr 1
    exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
  · simp only [hr, LinearMap.id_comp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · congr 1
      exact TensorProduct.ext' fun x y => by simp [HopfAlgebra.antipode_mul_antidistrib]
    · congr 1
      exact LinearMap.ext_ring (by simp)
    · congr 1
      exact HopfAlgebra.mul_antipode_rTensor_comul
    · congr 1
      exact HopfAlgebra.mul_antipode_lTensor_comul
    · congr 1
      exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
    · congr 1
      exact LinearMap.ext_ring (by simp [Algebra.TensorProduct.one_def])
    · simpa [seriesConst] using (antipode_involutive k g).bijective

def quasiHopfOverInt : QuasiHopfQUEAlgebra ℤ ℤ := (exists_undeformed ℤ ℤ).choose

theorem quasiHopfOverInt_spec :
    (quasiHopfOverInt.mul = seriesConst (LinearMap.mul' ℤ (UniversalEnvelopingAlgebra ℤ ℤ)) ∧
      quasiHopfOverInt.unit = seriesConst (Algebra.linearMap ℤ (UniversalEnvelopingAlgebra ℤ ℤ)) ∧
      quasiHopfOverInt.comul = seriesConst Coalgebra.comul ∧
      quasiHopfOverInt.counit = seriesConst Coalgebra.counit) ∧
      quasiHopfOverInt.assoc = seriesConst (Algebra.linearMap ℤ _) :=
  (exists_undeformed ℤ ℤ).choose_spec

theorem not_isField_int : ¬ IsField ℤ := by
  intro h
  obtain ⟨b, hb⟩ := h.mul_inv_cancel (show (2 : ℤ) ≠ 0 by norm_num)
  omega

theorem exists_zmod_two :
    Nonempty (QuasiHopfQUEAlgebra (ZMod 2) (ZMod 2)) ∧ ¬ CharZero (ZMod 2) := by
  refine ⟨⟨(exists_undeformed (ZMod 2) (ZMod 2)).choose⟩, fun h => ?_⟩
  have h2 : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := by decide
  exact absurd (Nat.cast_injective h2) (by norm_num)

theorem exists_rat :
    IsField ℚ ∧ CharZero ℚ ∧ ∃ A : QuasiHopfQUEAlgebra ℚ ℚ,
      A.assoc = seriesConst (Algebra.linearMap ℚ _) :=
  ⟨Field.toIsField ℚ, inferInstance, (exists_undeformed ℚ ℚ).imp fun _ h => h.2⟩

end QuasiHopfOverIntegers
