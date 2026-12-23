import Canon.AlgebraicTopology.DoldKan.GammaLax.Defs

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace DGNerve

/-- The unit of `forgetLax` sends the point to `1 : ℤ`. -/
theorem forgetLax_ε_apply (u : 𝟙_ (Type)) :
    (forgetLax.ε : 𝟙_ (Type) ⟶ _) u = (1 : ℤ) := by
  change (ModuleCat.adj ℤ).homEquiv _ _ (η (ModuleCat.free ℤ)) u = _
  rw [ModuleCat.adj_homEquiv]
  exact ModuleCat.free_η_freeMk ℤ u

/-- The product of `forgetLax` sends `(m, n)` to `m ⊗ₜ n`. -/
theorem forgetLax_μ_apply (M N : A) (m : M) (n : N) :
    (forgetLax.μ M N : (_ : Type) ⟶ _) (m, n) = (m ⊗ₜ[ℤ] n : TensorProduct ℤ M N) := by
  change (ModuleCat.adj ℤ).homEquiv _ _ (δ (ModuleCat.free ℤ) _ _ ≫
    ((ModuleCat.adj ℤ).counit.app M ⊗ₘ (ModuleCat.adj ℤ).counit.app N)) (m, n) = _
  rw [ModuleCat.adj_homEquiv]
  simp [ModuleCat.adj]

/-- `ForgetPin` holds. -/
theorem forgetPin : ForgetPin := ⟨forgetLax_ε_apply, forgetLax_μ_apply⟩

end DGNerve
