import Canon.Lemmas.ChainFactorization.ClassicalGroupFunctions
import Canon.Lemmas.Frobenius.DualBases
import Canon.Lemmas.LinearAlgebra.DualTensor

/-!
# The Hopf algebra structure of a coordinate ring

Functions on a group form a Hopf algebra whose coproduct is the transpose of the product.  For a
connected reductive group of matrices this is the structure that
`ChainFactorization.ClassicalFunctions.hopfAlgebra` transposes from the enveloping algebra.

## Main results

* `Coalgebra.eq_of_comul_eq`: the coproduct determines the counit.
* `ChainFactorization.ClassicalFunctions.exists_eq_hopfAlgebra_iff`: the coproduct of the functions
  on a reductive group.
-/

noncomputable section

open LinearAlgebraicGroup Published2.ReductiveGroup QuantumGroup TensorProduct

/-- Two coalgebra structures with the same coproduct are equal. -/
theorem Coalgebra.eq_of_comul_eq {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    {C C' : Coalgebra R A} (h : C.comul = C'.comul) : C = C' := by
  refine Frobenius.coalgebra_ext C C' h (LinearMap.ext fun a => ?_)
  have key : ∀ z : A ⊗[R] A, C'.counit (_root_.TensorProduct.lid R A (C.counit.rTensor A z)) =
      C.counit (_root_.TensorProduct.rid R A (C'.counit.lTensor A z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => simp [mul_comm]
  have h₁ := LinearMap.congr_fun C.rTensor_counit_comp_comul a
  have h₂ := LinearMap.congr_fun C'.lTensor_counit_comp_comul a
  simp only [LinearMap.comp_apply, ← h] at h₁ h₂
  simpa [h₁, h₂] using (key (C.comul a)).symm

/-- Tensors of functions are equal if their values at all pairs of points are. -/
theorem TensorProduct.eq_of_forall_mul'_map_proj {k A X : Type*} [Field k] [AddCommMonoid A]
    [Module k A] {e : A →ₗ[k] X → k} (he : Function.Injective e) {s t : A ⊗[k] A}
    (h : ∀ x y, LinearMap.mul' k k (TensorProduct.map (LinearMap.proj x ∘ₗ e)
      (LinearMap.proj y ∘ₗ e) s) = LinearMap.mul' k k (TensorProduct.map (LinearMap.proj x ∘ₗ e)
        (LinearMap.proj y ∘ₗ e) t)) : s = t := by
  let f := (Finsupp.llift k k k X).toLinearMap ∘ₗ e
  have hf : Function.Injective f := (Finsupp.llift k k k X).injective.comp he
  have key : ∀ z x y, dualDistrib k _ _ (map f f z) (.single x 1 ⊗ₜ .single y 1) =
      LinearMap.mul' k k (map (LinearMap.proj x ∘ₗ e) (LinearMap.proj y ∘ₗ e) z) := fun z x y => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
    | tmul u v => simp [f]
  refine dualDistrib_map_injective hf hf (ext ?_)
  ext x y
  exact (key s x y).trans ((h x y).trans (key t x y).symm)

namespace ChainFactorization

variable {n : Type*} [Fintype n] [DecidableEq n] {I : Type*} [Fintype I] {Λ : Type*}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G T : Subgroup (GL n ℂ)}
  {D : ReductiveDatum I Λ} {w : Λ →+ Module.Dual ℂ (lieSubalgebra G T)}
  {φ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G}

/-- **The Hopf algebra structure of the functions on a reductive group.**  Let `G` be a connected
reductive group of matrices with root datum `D`.  Then `ClassicalFunctions D` is the algebra of the
regular functions on `G`, and `hopfAlgebra D` has the only coproduct that is the transpose of the
product of `G`. -/
theorem ClassicalFunctions.exists_eq_hopfAlgebra_iff (h : HasRootDatum G T D w φ) :
    ∃ e : ClassicalFunctions D →ₐ[ℂ] (G → ℂ), Function.Injective e ∧
      (∀ f, f ∈ e.range ↔ ∃ F ∈ regularFunctions n ℂ, ∀ g : G, f g = F g) ∧
      ∀ C : Coalgebra ℂ (ClassicalFunctions D), C = (hopfAlgebra D).toCoalgebra ↔
        ∀ a g k, e a (g * k) = LinearMap.mul' ℂ ℂ (TensorProduct.map
          (LinearMap.proj g ∘ₗ e.toLinearMap) (LinearMap.proj k ∘ₗ e.toLinearMap) (C.comul a)) := by
  obtain ⟨e, he, hr, hmul, -⟩ := exists_algHom_groupFunctions h
  refine ⟨e, he, hr, fun C => ⟨by rintro rfl; exact hmul, fun hC => ?_⟩⟩
  exact Coalgebra.eq_of_comul_eq <| LinearMap.ext fun a =>
    TensorProduct.eq_of_forall_mul'_map_proj (e := e.toLinearMap) he fun g k =>
      (hC a g k).symm.trans (hmul a g k)

end ChainFactorization
