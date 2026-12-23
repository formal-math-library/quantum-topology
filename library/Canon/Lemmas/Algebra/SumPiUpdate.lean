/-
A sum over the functions on a finite type, changed one coordinate at a time.
-/
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Sums over choice functions, one coordinate at a time

A sum `∑_b Φ (x ∘ b) (y ∘ b)` over the choice functions `b` of a finite family of finite types,
where `x τ i` and `y τ i` are the values of two families at the chosen index of the coordinate
`τ`, does not change when the families `x`, `y` are replaced by families `x'`, `y'` such that
the replacement in one coordinate, all the others held fixed at any values, does not change
the sum over the indices of that coordinate.

* `Fintype.sum_pi_apply_eq_of_forall_sum_update`
-/

/-- The case of one coordinate: the families `x`, `x'` and `y`, `y'` agree off `τ₀`, and the
replacement at `τ₀` does not change the sum over the indices of `τ₀`. -/
private theorem Fintype.sum_pi_apply_eq_of_sum_update {𝒯 : Type*} [Fintype 𝒯] [DecidableEq 𝒯]
    {n : 𝒯 → Type*} [∀ τ, Fintype (n τ)] {V W : 𝒯 → Type*} {R : Type*} [AddCommMonoid R]
    (Φ : (∀ τ, V τ) → (∀ τ, W τ) → R) (τ₀ : 𝒯) (x x' : ∀ τ, n τ → V τ) (y y' : ∀ τ, n τ → W τ)
    (hx : ∀ τ, τ ≠ τ₀ → x τ = x' τ) (hy : ∀ τ, τ ≠ τ₀ → y τ = y' τ)
    (H : ∀ (u : ∀ τ, V τ) (g : ∀ τ, W τ),
      ∑ i, Φ (Function.update u τ₀ (x τ₀ i)) (Function.update g τ₀ (y τ₀ i)) =
        ∑ i, Φ (Function.update u τ₀ (x' τ₀ i)) (Function.update g τ₀ (y' τ₀ i))) :
    ∑ b : ∀ τ, n τ, Φ (fun τ => x τ (b τ)) (fun τ => y τ (b τ)) =
      ∑ b : ∀ τ, n τ, Φ (fun τ => x' τ (b τ)) (fun τ => y' τ (b τ)) := by
  rw [← (Equiv.piSplitAt τ₀ n).symm.sum_comp,
    ← (Equiv.piSplitAt τ₀ n).symm.sum_comp fun b => Φ (fun τ => x' τ (b τ)) fun τ => y' τ (b τ),
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Fintype.sum_congr _ _ fun c => ?_
  rcases isEmpty_or_nonempty (n τ₀) with h | ⟨⟨i₀⟩⟩
  · simp
  · set b₀ : ∀ τ, n τ := (Equiv.piSplitAt τ₀ n).symm (i₀, c) with hb₀
    have key : ∀ i, (Equiv.piSplitAt τ₀ n).symm (i, c) = Function.update b₀ τ₀ i := by
      intro i
      funext τ
      by_cases hτ : τ = τ₀
      · subst hτ
        simp [Equiv.piSplitAt]
      · simp [hb₀, Equiv.piSplitAt, hτ]
    have hX : ∀ (z : ∀ τ, n τ → V τ) (i : n τ₀), (fun τ => z τ (Function.update b₀ τ₀ i τ)) =
        Function.update (fun τ => z τ (b₀ τ)) τ₀ (z τ₀ i) := by
      intro z i
      funext τ
      by_cases hτ : τ = τ₀
      · subst hτ
        simp
      · simp [hτ]
    have hY : ∀ (z : ∀ τ, n τ → W τ) (i : n τ₀), (fun τ => z τ (Function.update b₀ τ₀ i τ)) =
        Function.update (fun τ => z τ (b₀ τ)) τ₀ (z τ₀ i) := by
      intro z i
      funext τ
      by_cases hτ : τ = τ₀
      · subst hτ
        simp
      · simp [hτ]
    have hu : ∀ v : V τ₀, Function.update (fun τ => x' τ (b₀ τ)) τ₀ v =
        Function.update (fun τ => x τ (b₀ τ)) τ₀ v := by
      intro v
      funext τ
      by_cases hτ : τ = τ₀
      · subst hτ
        simp
      · simp [hτ, hx τ hτ]
    have hg : ∀ w : W τ₀, Function.update (fun τ => y' τ (b₀ τ)) τ₀ w =
        Function.update (fun τ => y τ (b₀ τ)) τ₀ w := by
      intro w
      funext τ
      by_cases hτ : τ = τ₀
      · subst hτ
        simp
      · simp [hτ, hy τ hτ]
    simp only [key, hX, hY, hu, hg]
    exact H _ _

/-- Let `Φ` be a function of two families `u τ : V τ` and `g τ : W τ` on a finite type, and
let `x τ i`, `x' τ i : V τ` and `y τ i`, `y' τ i : W τ` be indexed by `i : n τ`. If for every
coordinate `τ₀` and all `u`, `g` the sum over `i` of `Φ` at `u`, `g` with the `τ₀`-th values
replaced by `x τ₀ i`, `y τ₀ i` is the sum with `x' τ₀ i`, `y' τ₀ i`, then the sum over all
choice functions `b` of `Φ (fun τ => x τ (b τ)) (fun τ => y τ (b τ))` is the sum with `x'`,
`y'`. -/
theorem Fintype.sum_pi_apply_eq_of_forall_sum_update {𝒯 : Type*} [Fintype 𝒯] [DecidableEq 𝒯]
    {n : 𝒯 → Type*} [∀ τ, Fintype (n τ)] {V W : 𝒯 → Type*} {R : Type*} [AddCommMonoid R]
    (Φ : (∀ τ, V τ) → (∀ τ, W τ) → R) (x x' : ∀ τ, n τ → V τ) (y y' : ∀ τ, n τ → W τ)
    (H : ∀ (τ₀ : 𝒯) (u : ∀ τ, V τ) (g : ∀ τ, W τ),
      ∑ i, Φ (Function.update u τ₀ (x τ₀ i)) (Function.update g τ₀ (y τ₀ i)) =
        ∑ i, Φ (Function.update u τ₀ (x' τ₀ i)) (Function.update g τ₀ (y' τ₀ i))) :
    ∑ b : ∀ τ, n τ, Φ (fun τ => x τ (b τ)) (fun τ => y τ (b τ)) =
      ∑ b : ∀ τ, n τ, Φ (fun τ => x' τ (b τ)) (fun τ => y' τ (b τ)) := by
  -- the hybrid argument: replace the coordinates of a finite set `s` one at a time
  have hs : ∀ (s : Finset 𝒯) (x₁ x₂ : ∀ τ, n τ → V τ) (y₁ y₂ : ∀ τ, n τ → W τ),
      (∀ τ, τ ∉ s → x₁ τ = x₂ τ) → (∀ τ, τ ∉ s → y₁ τ = y₂ τ) →
      (∀ τ₀ ∈ s, ∀ (u : ∀ τ, V τ) (g : ∀ τ, W τ),
        ∑ i, Φ (Function.update u τ₀ (x₁ τ₀ i)) (Function.update g τ₀ (y₁ τ₀ i)) =
          ∑ i, Φ (Function.update u τ₀ (x₂ τ₀ i)) (Function.update g τ₀ (y₂ τ₀ i))) →
      ∑ b : ∀ τ, n τ, Φ (fun τ => x₁ τ (b τ)) (fun τ => y₁ τ (b τ)) =
        ∑ b : ∀ τ, n τ, Φ (fun τ => x₂ τ (b τ)) (fun τ => y₂ τ (b τ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x₁ x₂ y₁ y₂ hx hy _
      have hx' : x₁ = x₂ := funext fun τ => hx τ (Finset.notMem_empty τ)
      have hy' : y₁ = y₂ := funext fun τ => hy τ (Finset.notMem_empty τ)
      rw [hx', hy']
    | insert τ₀ s hτ₀ ih =>
      intro x₁ x₂ y₁ y₂ hx hy hH
      have h1 := Fintype.sum_pi_apply_eq_of_sum_update Φ τ₀ x₁ (Function.update x₁ τ₀ (x₂ τ₀))
        y₁ (Function.update y₁ τ₀ (y₂ τ₀))
        (fun τ hτ => (Function.update_of_ne hτ _ _).symm)
        (fun τ hτ => (Function.update_of_ne hτ _ _).symm)
        (by simpa using hH τ₀ (Finset.mem_insert_self τ₀ s))
      refine h1.trans (ih _ _ _ _ (fun τ hτ => ?_) (fun τ hτ => ?_) fun τ hτ u g => ?_)
      · by_cases h : τ = τ₀
        · subst h
          simp
        · rw [Function.update_of_ne h]
          exact hx τ (by simp [h, hτ])
      · by_cases h : τ = τ₀
        · subst h
          simp
        · rw [Function.update_of_ne h]
          exact hy τ (by simp [h, hτ])
      · have h : τ ≠ τ₀ := fun h => hτ₀ (h ▸ hτ)
        rw [Function.update_of_ne h, Function.update_of_ne h]
        exact hH τ (Finset.mem_insert_of_mem hτ) u g
  exact hs Finset.univ x x' y y' (fun τ hτ => absurd (Finset.mem_univ τ) hτ)
    (fun τ hτ => absurd (Finset.mem_univ τ) hτ) fun τ₀ _ => H τ₀
