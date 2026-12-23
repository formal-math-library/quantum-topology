/-
The quantum Frobenius homomorphism on Lusztig's quantum group with `K_i ^ ℓ = 1`.
-/
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.Lemmas.QuantumGroup.SemisimpleFrobenius
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.QuantumGroup.ReducedLusztigHopf
import Canon.QuantumGroup.SemisimpleFrobenius.Proofs.Kernel

/-!
# The Hopf algebra structure of the reduced quantum group and the quantum Frobenius map

Let `q` be a complex root of unity of odd order `ℓ > 1`.  Lusztig's quantum group with
`K_i ^ ℓ = 1` is a Hopf algebra with the small quantum group as a Hopf subalgebra, and its quotient
by the augmentation ideal of the small quantum group is the enveloping algebra.

* `Checks.ReducedFrobenius.isShortExact_map`: a short exact sequence of Hopf algebras with a
  finite-dimensional normal kernel gives one for each quotient through which it factors.
* `Checks.ReducedFrobenius.exists_isShortExact`: the exact sequence of Hopf algebras
  `u_q(𝔤) → U_q(𝔤) → U(𝔤)` for a semisimple `𝔤`.
* `Checks.ReducedFrobenius.exists_isShortExact_sl_two`: the case of `𝔰𝔩₂`.
-/

noncomputable section

namespace Checks.ReducedFrobenius

open QuantumGroup QuantumGroup.CartanDatum Coalgebra
open scoped TensorProduct

section General

variable {k A A' B : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Ring A'] [HopfAlgebra k A']
  [Ring B] [HopfAlgebra k B]

/-- The image of a Hopf subalgebra is a Hopf subalgebra. -/
theorem isHopfSubalgebra_map {K : Subalgebra k A} (hK : HopfAlgebra.IsHopfSubalgebra K)
    (p : A →ₐc[k] A') : HopfAlgebra.IsHopfSubalgebra (K.map (p : A →ₐ[k] A')) where
  comul_mem := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨t, ht⟩ := hK.comul_mem y hy
    let f : K →ₐ[k] K.map (p : A →ₐ[k] A') :=
      ((p : A →ₐ[k] A').comp K.val).codRestrict _ fun z => ⟨z, z.2, rfl⟩
    refine ⟨Algebra.TensorProduct.map f f t, ?_⟩
    refine Eq.trans ?_ (CoalgHomClass.map_comp_comul_apply p y)
    rw [← ht]
    clear ht
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  antipode_mem := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hK.antipode_mem y hy, Hopf.bialgHom_antipode p y⟩

/-- Let `K` be a finite-dimensional normal Hopf subalgebra of `A` and `K → A → B` a short exact
sequence of Hopf algebras.  If `A → B` factors through a quotient Hopf algebra `A'` of `A`, then
the image of `K` and `A' → B` form a short exact sequence. -/
theorem isShortExact_map {K : Subalgebra k A} [FiniteDimensional k K]
    (hN : Hopf.IsNormalSubalgebra K) (p : A →ₐc[k] A') (hp : Function.Surjective p)
    (Φ : A' →ₐc[k] B) (h : Hopf.IsShortExact K (Φ.comp p)) :
    Hopf.IsShortExact (K.map (p : A →ₐ[k] A')) Φ := by
  have hK' := isHopfSubalgebra_map h.isHopfSubalgebra p
  have hsurj : Function.Surjective Φ := Function.Surjective.of_comp (g := p) h.surjective
  have hfin : FiniteDimensional k (K.map (p : A →ₐ[k] A')) := inferInstanceAs
    (FiniteDimensional k ((Subalgebra.toSubmodule K).map (p : A →ₐ[k] A').toLinearMap))
  have hε : ∀ y ∈ K.map (p : A →ₐ[k] A'), Φ y = counit (R := k) y • (1 : B) := by
    rintro _ ⟨y, hy, rfl⟩
    have h0 : (Φ.comp p) (y - algebraMap k A (counit (R := k) y)) = 0 :=
      (h.eq_zero_iff _).2 (Submodule.subset_span ⟨1, _,
        sub_mem hy (K.algebraMap_mem _), by simp, (one_mul _).symm⟩)
    rw [map_sub, sub_eq_zero] at h0
    refine h0.trans ?_
    rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
    exact congrArg (· • (1 : B)) (CoalgHomClass.counit_comp_apply p y).symm
  refine ⟨hK', hsurj, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, Submodule.ext fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := hp x
    have hx' := (h.eq_zero_iff x).1 hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, y, hy, hy0, rfl⟩ := hw
      refine Submodule.subset_span ⟨p a, p y, ⟨y, hy, rfl⟩, ?_, map_mul p a y⟩
      rw [CoalgHomClass.counit_comp_apply, hy0]
    | zero => rw [map_zero]; exact zero_mem _
    | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
    | smul c w _ hw => rw [map_smul]; exact Submodule.smul_mem _ c hw
  · induction hx using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨a, y, hy, hy0, rfl⟩ := hw
      rw [map_mul, hε y hy, hy0, zero_smul, mul_zero]
    | zero => exact map_zero Φ
    | add v w _ _ hv hw => rw [map_add, hv, hw, add_zero]
    | smul c w _ hw => rw [map_smul, hw, smul_zero]
  · have h1 := hK'.lTensor_comul_eq_tmul_iff_mem (Φ : A' →ₗ[k] B) hsurj
      (fun y hy => (hε y hy).trans (congrArg _ (map_one Φ).symm)) (fun a ha => by
        obtain ⟨a, rfl⟩ := hp a
        have ha' := (h.eq_zero_iff a).1 ha
        simp only [← and_assoc] at ha'
        have hmem := hN.span_mul_augmentation_comm.le ha'
        clear ha ha'
        induction hmem using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨y, ⟨hy, hy0⟩, b, rfl⟩ := hw
          refine Submodule.subset_span ⟨p y, ⟨⟨y, hy, rfl⟩, ?_⟩, p b, map_mul p y b⟩
          rw [CoalgHomClass.counit_comp_apply, hy0]
        | zero => rw [map_zero]; exact zero_mem _
        | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
        | smul c w _ hw => rw [map_smul]; exact Submodule.smul_mem _ c hw) x
    refine BialgHom.mem_hopfKernel.trans (Iff.trans (Eq.congr_right (congrArg (x ⊗ₜ[k] ·) ?_)) h1)
    exact (map_one Φ).symm

end General

section Quotient

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ) (p : ℕ)

/-- The quotient map by `K_i ^ p = 1` is a homomorphism of Hopf algebras. -/
def mkHom : C.lusztigQuantumGroup ℂ q →ₐc[ℂ] C.reducedLusztigQuantumGroup ℂ q p :=
  BialgHom.ofAlgHom (reducedLusztigQuantumGroup.mk C ℂ q p)
    (AlgHom.ext fun x => reducedLusztigQuantumGroup.counit_mk C q p x)
    (AlgHom.ext fun x => (reducedLusztigQuantumGroup.comul_mk C q p x).symm)

/-- The quotient map by `K_i ^ p = 1` is surjective. -/
theorem mkHom_surjective : Function.Surjective (mkHom C q p) :=
  RingQuot.mkAlgHom_surjective ℂ _

/-- A homomorphism of Hopf algebras out of Lusztig's quantum group that sends every `K_i ^ p` to
`1` factors through the quotient as a homomorphism of Hopf algebras. -/
theorem exists_comp_mkHom_eq {B : Type*} [Ring B] [HopfAlgebra ℂ B]
    (f : C.lusztigQuantumGroup ℂ q →ₐc[ℂ] B)
    (hf : ∀ i, f (lusztigQuantumGroup.K C ℂ q i) ^ p = 1) :
    ∃ Φ : C.reducedLusztigQuantumGroup ℂ q p →ₐc[ℂ] B, Φ.comp (mkHom C q p) = f := by
  have hrel : ∀ ⦃x y⦄, TorusPowRel C ℂ q p x y → f.toAlgHom x = f.toAlgHom y := by
    rintro _ _ ⟨i⟩
    rw [map_pow, map_one]
    exact hf i
  let ψ : C.reducedLusztigQuantumGroup ℂ q p →ₐ[ℂ] B := RingQuot.liftAlgHom ℂ ⟨f.toAlgHom, hrel⟩
  have hψ : ∀ x, ψ (mkHom C q p x) = f x := fun x =>
    RingQuot.liftAlgHom_mkAlgHom_apply ℂ f.toAlgHom hrel x
  refine ⟨BialgHom.ofAlgHom ψ (AlgHom.ext fun y => ?_) (AlgHom.ext fun y => ?_),
    DFunLike.ext _ _ hψ⟩
  · obtain ⟨x, rfl⟩ := mkHom_surjective C q p y
    calc counit (R := ℂ) (ψ (mkHom C q p x)) = counit (R := ℂ) x := by
          rw [hψ, CoalgHomClass.counit_comp_apply]
      _ = _ := (CoalgHomClass.counit_comp_apply (mkHom C q p) x).symm
  · obtain ⟨x, rfl⟩ := mkHom_surjective C q p y
    have h1 : ∀ t : C.lusztigQuantumGroup ℂ q ⊗[ℂ] C.lusztigQuantumGroup ℂ q,
        TensorProduct.map ψ.toLinearMap ψ.toLinearMap
          (TensorProduct.map (mkHom C q p : _ →ₗ[ℂ] _) (mkHom C q p : _ →ₗ[ℂ] _) t) =
            TensorProduct.map (f : _ →ₗ[ℂ] B) (f : _ →ₗ[ℂ] B) t := fun t => by
      rw [TensorProduct.map_map]
      exact congrArg₂ (fun g h => TensorProduct.map g h t) (LinearMap.ext hψ) (LinearMap.ext hψ)
    calc TensorProduct.map ψ.toLinearMap ψ.toLinearMap (comul (mkHom C q p x)) =
          comul (f x) := by
          rw [← CoalgHomClass.map_comp_comul_apply (mkHom C q p), h1,
            CoalgHomClass.map_comp_comul_apply]
      _ = _ := congrArg comul (hψ x).symm

end Quotient

/-- **The quantum Frobenius homomorphism of the reduced quantum group.**  At a complex root of unity
`q` of odd order `ℓ > 1`, not divisible by `3` in type `G₂`, the quantum Frobenius homomorphism
factors through Lusztig's quantum group with `K_i ^ ℓ = 1`, and with the small quantum group in it
this gives a short exact sequence of Hopf algebras `u_q(𝔤) → U_q(𝔤) → U(𝔤)`. -/
theorem exists_isShortExact {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
    {ℓ : ℕ} (hC : C.IsSemisimple) (hl : Odd ℓ) (hl1 : 1 < ℓ) (hG2 : C.HasFactorG2 → ¬3 ∣ ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    ∃ Φ : C.reducedLusztigQuantumGroup ℂ q ℓ →ₐc[ℂ] C.Enveloping,
      C.IsQuantumFrobenius q (Φ.comp (mkHom C q ℓ)) ∧
        Hopf.IsShortExact (C.reducedSmallQuantumGroup ℂ q ℓ) Φ := by
  obtain ⟨-, hN, Fr, hFr, -, h, -⟩ :=
    isNormal_smallQuantumGroup_and_ker_quantumFrobenius_proved C hC ℓ hl hl1 hG2 q hq
  obtain ⟨Φ, rfl⟩ := exists_comp_mkHom_eq C q ℓ Fr fun i => by
    rw [show Fr (lusztigQuantumGroup.K C ℂ q i) = 1 from map_K_eq_one Fr _, one_pow]
  have := finiteDimensional_smallQuantumGroup q hC.1
    (fun i => hC.isPrimitiveRoot_units_pow_d hl hG2 hq i) hl hl1
    (fun i j hij => by have := hC.neg_cartan_lt hl hl1 hG2 hij; omega)
  exact ⟨Φ, hFr, isShortExact_map hN (mkHom C q ℓ) (mkHom_surjective C q ℓ) Φ h⟩

/-- For `𝔰𝔩₂` the quotient of Lusztig's quantum group with `K ^ ℓ = 1` by the augmentation ideal of
the small quantum group is the Hopf algebra `U(𝔰𝔩₂)`, with `e` and `f` the classes of `E^(ℓ)` and
`F^(ℓ)`. -/
theorem exists_isShortExact_sl_two {q : ℂˣ} {ℓ : ℕ} (hl : Odd ℓ) (hl1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    ∃ Φ : (typeA 1).reducedLusztigQuantumGroup ℂ q ℓ →ₐc[ℂ] (typeA 1).Enveloping,
      Φ (mkHom _ q ℓ (lusztigQuantumGroup.E _ ℂ q 0 ℓ)) = Enveloping.e _ 0 ∧
        Φ (mkHom _ q ℓ (lusztigQuantumGroup.F _ ℂ q 0 ℓ)) = Enveloping.f _ 0 ∧
        Hopf.IsShortExact ((typeA 1).reducedSmallQuantumGroup ℂ q ℓ) Φ := by
  obtain ⟨Φ, hΦ, h⟩ := exists_isShortExact (C := typeA 1) ⟨isFiniteType_typeA 1, by decide⟩ hl hl1
    (fun h => absurd h (by decide)) hq
  have hord : orderOf q = ℓ := (IsPrimitiveRoot.coe_units_iff.1 hq).eq_orderOf.symm
  have hdiv : ℓ / ℓ = 1 := Nat.div_self (by omega)
  refine ⟨Φ, (hΦ.1 0 ℓ).trans ?_, (hΦ.2 0 ℓ).trans ?_, h⟩ <;>
    rw [if_pos (by rw [hord]), hord, hdiv, pow_one, Nat.factorial_one, Nat.cast_one, inv_one,
      one_smul]

end Checks.ReducedFrobenius

end
