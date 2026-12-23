/-
The coproduct, the counit and the antipode of the Drinfeld double as the ones induced by the
two halves.
-/
import Canon.Lemmas.Checks.Hopf.DrinfeldDouble

/-!
# The Hopf structure that the halves of the Drinfeld double induce

A finite-dimensional Hopf algebra `H` and its dual with the opposite coproduct generate the double
`D(H)` as an algebra. So at most one coproduct, one counit and one antipode on `D(H)` are compatible
with the products and restrict to those of the two halves. The structure maps of the library do.

## Main statements

* `Checks.DrinfeldDouble.algHom_eq_comul_iff`: the coproduct.
* `Checks.DrinfeldDouble.algHom_eq_counit_iff`: the counit.
* `Checks.DrinfeldDouble.eq_antipode_iff`: the antipode.
-/

open TensorProduct Hopf Hopf.DrinfeldDouble

namespace Checks.DrinfeldDouble

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- A homomorphism on the double is determined by its values on `H` and on the dual. -/
theorem algHom_eq_iff {B : Type*} [Semiring B] [Algebra k B] (χ : DrinfeldDouble k H →ₐ[k] B)
    (χ' : DrinfeldDouble k H →ₐ[k] B) :
    χ = χ' ↔ (∀ h, χ (inr k H h) = χ' (inr k H h)) ∧ ∀ f, χ (inl k H f) = χ' (inl k H f) := by
  refine ⟨fun h => h ▸ ⟨fun _ => rfl, fun _ => rfl⟩, fun h => ?_⟩
  refine AlgHom.toLinearMap_injective (ext_inl_mul_inr fun f a => ?_)
  exact (map_mul χ _ _).trans ((congrArg₂ (· * ·) (h.2 f) (h.1 a)).trans (map_mul χ' _ _).symm)

/-- The coproduct of the double is the only homomorphism to the square of the double that restricts
to the coproduct of `H` and to the opposite of the coproduct of the dual. -/
theorem algHom_eq_comul_iff
    (χ : DrinfeldDouble k H →ₐ[k] DrinfeldDouble k H ⊗[k] DrinfeldDouble k H) :
    χ.toLinearMap = comul k H ↔
      (∀ h, χ (inr k H h) = TensorProduct.map (inr k H) (inr k H) (Coalgebra.comul h)) ∧
        ∀ f, χ (inl k H f) =
          TensorProduct.map (inl k H) (inl k H) (TensorProduct.comm k _ _ (Dual.comul k H f)) := by
  simp only [← comul_inr, ← comul_inl]
  exact (AlgHom.toLinearMap_injective.eq_iff (a := χ)
    (b := Bialgebra.comulAlgHom k (DrinfeldDouble k H))).trans (algHom_eq_iff χ _)

/-- The counit of the double is the only character that restricts to the counit of `H` and to the
evaluation of the linear forms at `1`. -/
theorem algHom_eq_counit_iff (χ : DrinfeldDouble k H →ₐ[k] k) :
    χ.toLinearMap = counit k H ↔
      (∀ h : H, χ (inr k H h) = Coalgebra.counit (R := k) h) ∧ ∀ f, χ (inl k H f) = f 1 := by
  have h1 : ∀ h : H, counit k H (inr k H h) = Coalgebra.counit (R := k) h := fun h => by
    change (1 : Dual k H) 1 * Coalgebra.counit (R := k) h = _
    simp [Dual.one_apply]
  have h2 : ∀ f : Dual k H, counit k H (inl k H f) = f 1 := fun f => by
    change f 1 * Coalgebra.counit (R := k) (1 : H) = f 1
    simp
  simp only [← h1, ← h2]
  exact (AlgHom.toLinearMap_injective.eq_iff (a := χ)
    (b := Bialgebra.counitAlgHom k (DrinfeldDouble k H))).trans (algHom_eq_iff χ _)

/-- The antipode of the double is the only linear map that reverses products, restricts to the
antipode of `H` and inverts on the dual the transpose of this antipode. -/
theorem eq_antipode_iff (σ : DrinfeldDouble k H →ₗ[k] DrinfeldDouble k H) :
    σ = antipode k H ↔ (∀ s t, σ (s * t) = σ t * σ s) ∧
      (∀ h : H, σ (inr k H h) = inr k H (HopfAlgebra.antipode k h)) ∧
        ∀ f : Dual k H, σ (inl k H (Dual.antipode k H f)) = inl k H f := by
  have h1 : ∀ f : Dual k H, antipode k H (inl k H (Dual.antipode k H f)) = inl k H f := fun f => by
    rw [antipode_inl]
    refine congrArg (inl k H) (Dual.ext fun y => ?_)
    exact congrArg f (antipode_antipodeInv k H y)
  refine ⟨fun h => h ▸ ⟨fun s t => HopfAlgebra.antipode_mul_antidistrib (R := k) s t,
    antipode_inr k H, h1⟩, fun h => ext_inl_mul_inr fun f a => ?_⟩
  have h2 : ∃ g, Dual.antipode k H g = f := by
    refine ⟨dualPrecomp k (antipodeInv k H) f, Dual.ext fun y => ?_⟩
    exact congrArg f (antipodeInv_antipode k H y)
  obtain ⟨g, rfl⟩ := h2
  refine (h.1 _ _).trans ((congrArg₂ (· * ·) (h.2.1 a) (h.2.2 g)).trans ?_)
  refine Eq.trans ?_ (HopfAlgebra.antipode_mul_antidistrib (R := k)
    (inl k H (Dual.antipode k H g)) (inr k H a)).symm
  exact (congrArg₂ (· * ·) (antipode_inr k H a) (h1 g)).symm

end Checks.DrinfeldDouble
