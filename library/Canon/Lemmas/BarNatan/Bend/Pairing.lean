/-
Homotopies of a matrix of morphisms read off a pairing with a dual cube.
-/
import Canon.Lemmas.BarNatan.CubeReorder

/-!
# Homotopies read off a pairing

An algebraic lemma on cubes: a matrix of morphisms between two cubes is null-homotopic when the
matrix that it induces between the cubes paired with a dual cube is.
-/

open CategoryTheory

namespace BarNatan

section Complement

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Complements of the two ends of an edge of the cube are the ends of an edge. -/
theorem isCubeEdge_not_iff (a b : ι → Bool) :
    IsCubeEdge (fun c => !b c) (fun c => !a c) ↔ IsCubeEdge a b := by
  have key : ∀ a b : ι → Bool, IsCubeEdge a b → IsCubeEdge (fun c => !b c) fun c => !a c := by
    intro a b h
    obtain ⟨c, hc, rfl⟩ := h.exists_update
    have h1 : (fun i => !a i) = Function.update (fun i => !Function.update a c true i) c true := by
      funext i
      by_cases hi : i = c
      · subst hi
        simp [hc]
      · simp [hi]
    rw [h1]
    exact isCubeEdge_update (by simp)
  refine ⟨fun h => ?_, key a b⟩
  have h' := key _ _ h
  simpa only [Bool.not_not] using h'

/-- **The signs of the edges of the cube and of the complementary edges** differ by the signs of a
function of the vertices and by those of the heights. -/
theorem exists_sign_mul_cubeSign_not (lo : LinearOrder ι) : ∃ σ : (ι → Bool) → ℤ,
    (∀ a, σ a * σ a = 1) ∧ ∀ a b, IsCubeEdge a b → σ a * cubeSign lo a b +
      σ b * ((-1) ^ cubeHeight b * cubeSign lo (fun c => !b c) fun c => !a c) = 0 := by
  let N : ι → ℕ := fun c => (Finset.univ.filter fun i => lo.lt i c).card
  refine ⟨fun a => (-1) ^ (∑ i with a i = true, N i) * (-1) ^ (cubeHeight a).choose 2,
    fun a => ?_, fun a b h => ?_⟩
  · rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_pow, one_mul]
  obtain ⟨c, hc, rfl⟩ := h.exists_update
  have h1 : (fun i => !a i) = Function.update (fun i => !Function.update a c true i) c true := by
    funext i
    by_cases hi : i = c
    · subst hi
      simp [hc]
    · simp [hi]
  have h2 : (Finset.univ.filter fun i => Function.update a c true i = true) =
      insert c (Finset.univ.filter fun i => a i = true) := by
    ext i
    by_cases hi : i = c
    · subst hi
      simp
    · simp [hi]
  have h3 : N c = (Finset.univ.filter fun i => a i = true ∧ lo.lt i c).card +
      (Finset.univ.filter fun i => (!Function.update a c true i) = true ∧ lo.lt i c).card := by
    rw [← Finset.card_union_of_disjoint]
    · refine congrArg Finset.card (Finset.ext fun i => ?_)
      by_cases hi : i = c
      · subst hi
        simp
      · cases h : a i <;> simp [hi, h]
    · refine Finset.disjoint_left.2 fun i hi hi' => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
      have hic : i ≠ c := fun h => by simp [h, hc] at hi
      simp [hic, hi.1] at hi'
  beta_reduce
  rw [cubeSign_update lo hc, h1, cubeSign_update lo (by simp), h2,
    Finset.sum_insert (by simp [hc]), h3, cubeHeight_update_true hc, Nat.choose_succ_succ',
    Nat.choose_one_right]
  simp only [pow_add, pow_one]
  have h4 : ∀ n : ℕ, ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := fun n => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (-(-1) ^ (∑ i with a i = true, N i) * (-1) ^ (cubeHeight a).choose 2 *
    (-1) ^ (Finset.univ.filter fun i => a i = true ∧ lo.lt i c).card *
    (-1) ^ cubeHeight a * (-1) ^ cubeHeight a) * h4 (Finset.univ.filter fun i =>
      (!Function.update a c true i) = true ∧ lo.lt i c).card +
    (-(-1) ^ (∑ i with a i = true, N i) * (-1) ^ (cubeHeight a).choose 2 *
    (-1) ^ (Finset.univ.filter fun i => a i = true ∧ lo.lt i c).card) * h4 (cubeHeight a)
end Complement

section Pairing

variable {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
  {A A' : Type*} [Fintype A] [Fintype A'] {x : A → C} {y : A' → C} {P : A → A → D}
  {Q : A' → A → D} {E : D}

/-- **Homotopies read off a pairing.** -/
theorem exists_eq_sum_comp_add_sum_comp (d : ∀ a a₂, x a ⟶ x a₂) (d' : ∀ a a₂, y a ⟶ y a₂)
    (L : ∀ a a₂ b, P a b ⟶ P a₂ b) (M : ∀ a b b₂, P a b ⟶ P a b₂)
    (L' : ∀ a a₂ b, Q a b ⟶ Q a₂ b) (M' : ∀ a b b₂, Q a b ⟶ Q a b₂)
    (Φ : ∀ a a' b, (x a ⟶ y a') →+ (P a b ⟶ Q a' b)) (s : A → A' → ℤ)
    (hL : ∀ a a₂ a' b g, Φ a a' b (d a a₂ ≫ g) = L a a₂ b ≫ Φ a₂ a' b g)
    (hL' : ∀ a a₂ a' b g, Φ a a' b (g ≫ d' a₂ a') = Φ a a₂ b g ≫ L' a₂ a' b)
    (hM : ∀ a a' b b₂ g, Φ a a' b g ≫ M' a' b b₂ = s a a' • (M a b b₂ ≫ Φ a a' b₂ g))
    (κ : ∀ a, E ⟶ P a a) (hκ : ∀ a a', Function.Bijective fun g => κ a ≫ Φ a a' a g)
    (hκ' : ∀ a a₂, κ a ≫ L a a₂ a + κ a₂ ≫ M a₂ a₂ a = 0) (r : A → A' → Prop) (ε : A → ℤ)
    (hε : ∀ a, ε a * ε a = 1)
    (hs : ∀ a a₂ a', r a a' → d a a₂ = 0 ∨ ε a = -(ε a₂ * s a₂ a'))
    (f : ∀ a a', x a ⟶ y a') (F h : ∀ a b a' b', P a b ⟶ Q a' b')
    (hF₀ : ∀ a b a', a ≠ b → F a a a' b = 0)
    (hF₁ : ∀ a a', F a a a' a = ε a • Φ a a' a (f a a'))
    (hF : ∀ a b a', r b a' → F a a a' b =
      (∑ a₂, L a a₂ a ≫ h a₂ a a' b + ∑ b₂, M a a b₂ ≫ h a b₂ a' b) +
        (∑ a₂, h a a a₂ b ≫ L' a₂ a' b + ∑ b₂, h a a a' b₂ ≫ M' a' b₂ b)) :
    ∃ H : ∀ a a', x a ⟶ y a', ∀ a a', r a a' →
      f a a' = ∑ a₂, d a a₂ ≫ H a₂ a' + ∑ a₂, H a a₂ ≫ d' a₂ a' := by
  classical
  let k : ∀ a' b, E ⟶ Q a' b := fun a' b => ∑ a, κ a ≫ h a a a' b
  choose H hH using fun a a' => (hκ a a').2 (ε a • k a' a)
  have hk : ∀ a a', k a' a = ε a • (κ a ≫ Φ a a' a (H a a')) := fun a a' => by
    rw [show κ a ≫ Φ a a' a (H a a') = ε a • k a' a from hH a a', smul_smul, hε, one_smul]
  refine ⟨H, fun a a' haa' => (hκ a a').1 ?_⟩
  have h1 : ∑ a₁, κ a₁ ≫ F a₁ a₁ a' a = ε a • (κ a ≫ Φ a a' a (f a a')) := by
    rw [Finset.sum_eq_single a (fun a₁ _ h => by rw [hF₀ _ _ _ h, Limits.comp_zero])
      fun h => (h (Finset.mem_univ a)).elim, hF₁, Preadditive.comp_zsmul]
  have h2 : ∑ a₁, κ a₁ ≫ (∑ a₂, L a₁ a₂ a₁ ≫ h a₂ a₁ a' a + ∑ b₂, M a₁ a₁ b₂ ≫ h a₁ b₂ a' a) =
      0 := by
    simp only [Preadditive.comp_add, Preadditive.comp_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun a₁ b₂ => κ a₁ ≫ M a₁ a₁ b₂ ≫ h a₁ b₂ a' a),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a₂ _ => ?_
    rw [← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, hκ', Limits.zero_comp]
  have h3 : ∑ a₁, κ a₁ ≫ (∑ a₂, h a₁ a₁ a₂ a ≫ L' a₂ a' a + ∑ b₂, h a₁ a₁ a' b₂ ≫ M' a' b₂ a) =
      ∑ a₂, k a₂ a ≫ L' a₂ a' a + ∑ b₂, k a' b₂ ≫ M' a' b₂ a := by
    simp only [k, Preadditive.comp_add, Preadditive.comp_sum, Preadditive.sum_comp,
      Finset.sum_add_distrib, Category.assoc]
    rw [Finset.sum_comm (f := fun a₁ a₂ => κ a₁ ≫ h a₁ a₁ a₂ a ≫ L' a₂ a' a),
      Finset.sum_comm (f := fun a₁ b₂ => κ a₁ ≫ h a₁ a₁ a' b₂ ≫ M' a' b₂ a)]
  have h4 : ε a • (κ a ≫ Φ a a' a (f a a')) =
      ∑ a₂, k a₂ a ≫ L' a₂ a' a + ∑ b₂, k a' b₂ ≫ M' a' b₂ a := by
    rw [← h1, ← h3, ← zero_add (∑ a₁, κ a₁ ≫ (_ + _)), ← h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [← Preadditive.comp_add, hF a₁ a a' haa']
  have h5 : ∀ a₂, k a₂ a ≫ L' a₂ a' a = ε a • (κ a ≫ Φ a a' a (H a a₂ ≫ d' a₂ a')) := fun a₂ => by
    rw [hk, Preadditive.zsmul_comp, hL', Category.assoc]
  have h6 : ∀ a₂, k a' a₂ ≫ M' a' a₂ a = ε a • (κ a ≫ Φ a a' a (d a a₂ ≫ H a₂ a')) := fun a₂ => by
    have h7 : κ a₂ ≫ M a₂ a₂ a ≫ Φ a₂ a' a (H a₂ a') =
        -(κ a ≫ Φ a a' a (d a a₂ ≫ H a₂ a')) := by
      rw [hL, ← Category.assoc, ← Category.assoc, ← Preadditive.neg_comp,
        eq_neg_of_add_eq_zero_right (hκ' a a₂)]
    rw [hk, Preadditive.zsmul_comp, Category.assoc, hM, Preadditive.comp_zsmul, smul_smul, h7,
      smul_neg, ← neg_smul]
    rcases hs a a₂ a' haa' with h | h
    · rw [h, Limits.zero_comp, map_zero, Limits.comp_zero, smul_zero, smul_zero]
    · rw [← h]
  have h8 : ε a • (κ a ≫ Φ a a' a (f a a')) =
      ε a • (κ a ≫ Φ a a' a (∑ a₂, d a a₂ ≫ H a₂ a' + ∑ a₂, H a a₂ ≫ d' a₂ a')) := by
    rw [h4, Finset.sum_congr rfl fun a₂ _ => h5 a₂, Finset.sum_congr rfl fun a₂ _ => h6 a₂, map_add,
      map_sum, map_sum, Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_sum, smul_add,
      Finset.smul_sum, Finset.smul_sum, add_comm]
  have h9 := congrArg (ε a • ·) h8
  simp only [smul_smul, hε, one_smul] at h9
  exact h9

end Pairing

end BarNatan
