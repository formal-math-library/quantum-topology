import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb


noncomputable section

namespace HoneycombAgreement

open HoneycombLattice

variable {L M : ℕ}

theorem evenEnd_ne_oddEnd (e : Link L M) : evenEnd e ≠ oddEnd e := fun h =>
  absurd (congrArg Prod.snd h) (by simp [evenEnd, oddEnd])

theorem pauliAt_commute {J : Type*} [Fintype J] [DecidableEq J] {j k : J} (hjk : j ≠ k)
    (α β : Fin 3) : Commute (pauliAt j α) (pauliAt k β) := by
  have key : ∀ {a b : J}, a ≠ b → ∀ (γ δ : Fin 3) (σ τ : J → Fin 2),
      (pauliAt a γ * pauliAt b δ) σ τ =
        if ∀ m, m ≠ a → m ≠ b → σ m = τ m then
          pauliAt a γ σ (Function.update σ a (τ a)) *
            pauliAt b δ (Function.update σ a (τ a)) τ
        else 0 := by
    intro a b hab γ δ σ τ
    rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update σ a (τ a))]
    · by_cases h : ∀ m, m ≠ a → m ≠ b → σ m = τ m
      · rw [if_pos h]
      · rw [if_neg h]
        have c2 : ¬ ∀ m, m ≠ b → Function.update σ a (τ a) m = τ m := by
          intro c2; apply h; intro m hma hmb
          have := c2 m hmb
          rwa [Function.update_of_ne hma] at this
        simp only [pauliAt, Matrix.of_apply]
        rw [if_neg c2, mul_zero]
    · intro ρ _ hρ
      simp only [pauliAt, Matrix.of_apply]
      by_cases h1 : ∀ m, m ≠ a → σ m = ρ m
      · by_cases h2 : ∀ m, m ≠ b → ρ m = τ m
        · exfalso; apply hρ; funext m
          by_cases hm : m = a
          · subst hm; simpa using h2 m hab
          · rw [Function.update_of_ne hm]; exact (h1 m hm).symm
        · rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  show pauliAt j α * pauliAt k β = pauliAt k β * pauliAt j α
  ext σ τ
  rw [key hjk, key hjk.symm]
  by_cases h : ∀ m, m ≠ j → m ≠ k → σ m = τ m
  · rw [if_pos h, if_pos (fun m hk hj => h m hj hk)]
    have c1 : ∀ {a : J}, ∀ m, m ≠ a → σ m = Function.update σ a (τ a) m :=
      fun m hm => (Function.update_of_ne hm _ _).symm
    have c2 : ∀ {a b : J}, a ≠ b → (∀ m, m ≠ a → m ≠ b → σ m = τ m) →
        ∀ m, m ≠ b → Function.update σ a (τ a) m = τ m := by
      intro a b _ hab m hm
      by_cases hma : m = a
      · subst hma; simp
      · rw [Function.update_of_ne hma]; exact hab m hma hm
    simp only [pauliAt, Matrix.of_apply]
    rw [if_pos c1, if_pos (c2 hjk h), if_pos c1, if_pos (c2 hjk.symm fun m hk hj => h m hj hk),
      Function.update_self, Function.update_of_ne hjk.symm, Function.update_self,
      Function.update_of_ne hjk, mul_comm]
  · rw [if_neg h, if_neg (fun h' => h fun m hj hk => h' m hk hj)]

variable [NeZero L] [NeZero M]

theorem pauliEval_bondPoly (e : Link L M) :
    pauliEval (bondPoly e) = pauliAt (evenEnd e) e.2 * pauliAt (oddEnd e) e.2 := by
  simp only [bondPoly, pauliEval, map_mul, FreeAlgebra.lift_ι_apply]

theorem pauliEval_bondPoly_swap (e : Link L M) :
    pauliEval (FreeAlgebra.ι ℂ (oddEnd e, e.2) * FreeAlgebra.ι ℂ (evenEnd e, e.2)) =
      pauliEval (bondPoly e) := by
  rw [pauliEval_bondPoly]
  simp only [pauliEval, map_mul, FreeAlgebra.lift_ι_apply]
  exact (pauliAt_commute (evenEnd_ne_oddEnd e) e.2 e.2).symm.eq

end HoneycombAgreement

end
