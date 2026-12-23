/-
The proof that the Drinfeld double has only one quasitriangular product.
-/
import Canon.Lemmas.Hopf.DoubleRMatrix
import Canon.Lemmas.FurtherTheorems.DrinfeldDouble.HopfAlgebraOfEquiv
import Canon.Lemmas.FurtherTheorems.DrinfeldDouble.UniqueProduct
import Canon.FurtherTheorems.DoubleProduct.Statements

/-!
# The product of the Drinfeld double is determined by its R-matrix: proof

Main result: `FurtherTheorems.DoubleProduct.map_mul_iff_proved`.
-/

universe u v w

open TensorProduct

namespace FurtherTheorems.DoubleProduct

open Hopf Hopf.DrinfeldDouble

/-- The claim for the product of a Hopf algebra `A`, where the quasitriangular structures are the
universal R-matrices. -/
theorem map_mul_iff_of_hopfAlgebra (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] (A : Type w) [Ring A] [HopfAlgebra k A]
    (e : DrinfeldDouble k H ≃ₗc[k] A) :
    (∀ x y : DrinfeldDouble k H, e (x * y) = e x * e y) ↔
      (∃ i : Dual k H →ₐ[k] A, Function.Injective i ∧ ∀ f : Dual k H, i f = e (f ⊗ₜ[k] (1 : H))) ∧
      (∃ j : H →ₐ[k] A, Function.Injective j ∧ ∀ a : H, j a = e ((1 : Dual k H) ⊗ₜ[k] a)) ∧
      (∀ (f : Dual k H) (a : H),
        e (f ⊗ₜ[k] (1 : H)) * e ((1 : Dual k H) ⊗ₜ[k] a) = e (f ⊗ₜ[k] a)) ∧
      IsUniversalRMatrix k
        (TensorProduct.map (e : DrinfeldDouble k H →ₗ[k] A) (e : DrinfeldDouble k H →ₗ[k] A)
          (DrinfeldDouble.rMatrix k H)) := by
  have inj : Function.Injective e := EquivLike.injective e
  have comul_map (x : DrinfeldDouble k H) : Coalgebra.comul (R := k) (e x) =
      TensorProduct.map (e : DrinfeldDouble k H →ₗ[k] A) (e : DrinfeldDouble k H →ₗ[k] A)
        (Coalgebra.comul x) :=
    (LinearMap.congr_fun (CoalgHomClass.map_comp_comul e) x).symm
  constructor
  · intro he
    let E : DrinfeldDouble k H ≃ₐc[k] A := { e with map_mul' := he }
    refine ⟨⟨(E : DrinfeldDouble k H →ₐ[k] A).comp
        (AlgHom.ofLinearMap (inl k H) (inl_one k H) fun f g => (inl_mul_inl k H f g).symm),
        inj.comp (Function.LeftInverse.injective (g := projLeft k H) (projLeft_inl k H)),
        fun f => rfl⟩,
      ⟨(E : DrinfeldDouble k H →ₐ[k] A).comp
        (AlgHom.ofLinearMap (inr k H) (inr_one k H) fun f g => (inr_mul_inr k H f g).symm),
        inj.comp (Function.LeftInverse.injective (g := projRight k H) (projRight_inr k H)),
        fun a => rfl⟩,
      fun f a => (he _ _).symm.trans (congrArg e (inl_mul_inr k H f a)),
      (isUniversalRMatrix_rMatrix k H).map (E : DrinfeldDouble k H →ₐ[k] A) comul_map fun y => ?_⟩
    obtain ⟨x, rfl⟩ := EquivLike.surjective e y
    have h := congrArg (Algebra.TensorProduct.map (E : DrinfeldDouble k H →ₐ[k] A)
      (E : DrinfeldDouble k H →ₐ[k] A)) ((isUniversalRMatrix_rMatrix k H).mul_comul x)
    rw [map_mul, map_mul, ← comm_map] at h
    rw [comul_map]
    exact h
  · rintro ⟨⟨i, -, hi⟩, ⟨j, -, hj⟩, hlr, hR⟩
    let μ : DrinfeldDouble k H →ₗ[k] DrinfeldDouble k H →ₗ[k] DrinfeldDouble k H :=
      ((LinearMap.mul k A).compl₁₂ (e : DrinfeldDouble k H →ₗ[k] A)
        (e : DrinfeldDouble k H →ₗ[k] A)).compr₂ (e.symm : A →ₗ[k] DrinfeldDouble k H)
    have hμ : ∀ x y, e (μ x y) = e x * e y := fun x y => e.apply_symm_apply _
    let E : DrinfeldDouble k H ⊗[k] DrinfeldDouble k H ≃ₗ[k] A ⊗[k] A :=
      TensorProduct.congr e.toLinearEquiv e.toLinearEquiv
    have hE : ∀ s t, E (TensorProduct.map₂ μ μ s t) = E s * E t := by
      intro s t
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [add_mul, map_add, LinearMap.add_apply, hx, hy]
      | tmul x y =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add z w hz hw => simp only [mul_add, map_add, hz, hw]
        | tmul z w =>
          exact (congrArg₂ (· ⊗ₜ[k] ·) (hμ x z) (hμ y w)).trans
            (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm
    have h : μ = mul k H := by
      refine FurtherTheorems.DrinfeldDouble.eq_mul_of_intertwines
        (fun x y z => inj (by rw [hμ, hμ, hμ, hμ, mul_assoc])) (fun f g => inj ?_)
        (fun a b => inj ?_) (fun f a => inj ((hμ _ _).trans (hlr f a))) (fun a => E.injective ?_)
      · exact (hμ _ _).trans ((congrArg₂ (· * ·) (hi f) (hi g)).symm.trans
          ((map_mul i f g).symm.trans (hi _)))
      · exact (hμ _ _).trans ((congrArg₂ (· * ·) (hj a) (hj b)).symm.trans
          ((map_mul j a b).symm.trans (hj _)))
      · have h := hR.mul_comul (e (inr k H a))
        rw [comul_map, ← TensorProduct.map_comm] at h
        rw [hE, hE]
        exact h
    exact fun x y => (congrArg e (LinearMap.congr_fun₂ h x y)).symm.trans (hμ x y)

/-- The product of the Drinfeld double is determined by its subalgebras, the coproduct and the
R-matrix.

Route: The page refers to the construction of the double and gives no proof. That the double has
these properties is `Hopf.DrinfeldDouble.isUniversalRMatrix_rMatrix` with the products of the two
subalgebras. For the uniqueness the relation `R Δ(a) = Δᵒᵖ(a) R` is evaluated in the left factor of
`A ⊗ A`; it gives the straightening rule for the products `(ε ⊗ a) (f ⊗ 1)`:
`FurtherTheorems.DrinfeldDouble.eq_mul_of_intertwines`. -/
theorem map_mul_iff_proved (k : Type u) (H : Type v) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] (A : Type w) [Ring A] [Algebra k A] [Coalgebra k A]
    (e : DrinfeldDouble k H ≃ₗc[k] A) :
    (∀ x y : DrinfeldDouble k H, e (x * y) = e x * e y) ↔
      (∃ i : Dual k H →ₐ[k] A, Function.Injective i ∧ ∀ f : Dual k H, i f = e (f ⊗ₜ[k] (1 : H))) ∧
      (∃ j : H →ₐ[k] A, Function.Injective j ∧ ∀ a : H, j a = e ((1 : Dual k H) ⊗ₜ[k] a)) ∧
      (∀ (f : Dual k H) (a : H),
        e (f ⊗ₜ[k] (1 : H)) * e ((1 : Dual k H) ⊗ₜ[k] a) = e (f ⊗ₜ[k] a)) ∧
      IsQuasitriangularStructure k
        (TensorProduct.map (e : DrinfeldDouble k H →ₗ[k] A) (e : DrinfeldDouble k H →ₗ[k] A)
          (DrinfeldDouble.rMatrix k H)) := by
  constructor
  · intro he
    let _ : HopfAlgebra k A :=
      hopfAlgebraOfEquiv (D := DrinfeldDouble k H) { e with map_mul' := he }
    obtain ⟨hi, hj, hlr, hR⟩ := (map_mul_iff_of_hopfAlgebra k H A e).mp he
    exact ⟨hi, hj, hlr, A, inferInstance, inferInstance, BialgEquiv.refl k A,
      isUniversalRMatrix_map_equiv _ hR⟩
  · rintro ⟨⟨i, hi, hie⟩, ⟨j, hj, hje⟩, hlr, B, _, _, φ, hR⟩ x y
    have h := (map_mul_iff_of_hopfAlgebra k H B (e.trans (φ : A ≃ₗc[k] B))).mpr
      ⟨⟨(φ : A →ₐ[k] B).comp i, (EquivLike.injective φ).comp hi, fun f => congrArg φ (hie f)⟩,
        ⟨(φ : A →ₐ[k] B).comp j, (EquivLike.injective φ).comp hj, fun a => congrArg φ (hje a)⟩,
        fun f a => (map_mul φ _ _).symm.trans (congrArg φ (hlr f a)), by
          rwa [← LinearMap.comp_apply, ← TensorProduct.map_comp] at hR⟩
    exact EquivLike.injective φ ((h x y).trans (map_mul φ _ _).symm)

end FurtherTheorems.DoubleProduct
