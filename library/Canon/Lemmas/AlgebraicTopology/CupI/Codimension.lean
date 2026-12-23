import Canon.Lemmas.AlgebraicTopology.CupI.LowDegree

/-!
# The cup-`i` product of two cochains of one degree, in the next degree

For two cochains `u` and `v` modulo 2 of degree `k + 1` on a simplicial set, the cup-`k` product
`u ⌣ₖ v` has degree `k + 2`.  On a simplex `σ` with the vertices `0, …, k + 2` its value is a sum
over the pairs `a < b` of vertices of the same parity:

`(u ⌣ₖ v)(σ) = ∑_{a < b even} u(δ_b σ) v(δ_a σ) + ∑_{a < b odd} u(δ_a σ) v(δ_b σ)`,

where `δ_j σ` is the face of `σ` opposite to the vertex `j`.  The cut vertices are all the
vertices but `a` and `b`; the vertex `a` has `a` cut vertices before it and `b` has `b - 1`.

## Main results

* `AlgebraicTopology.cochainCupI_succ_succ`: the formula for `u ⌣ₖ v`.
* `AlgebraicTopology.cochainCupI_succ_succ_self`: the formula for `u ⌣ₖ u`, the sum of the
  products `u(δ_a σ) u(δ_b σ)` over the pairs `a < b` with `a + b` even.
-/

universe u

open CategoryTheory Simplicial Opposite Finset

namespace AlgebraicTopology

section Vertices

variable {m : ℕ} {a b : Fin m}

/-- Among the vertices other than `a` and a later vertex `b`, exactly `a` come before `a`. -/
theorem card_filter_lt_compl_pair_left (hab : a < b) :
    ((({a, b} : Finset (Fin m))ᶜ).filter (· < a)).card = a := by
  have h : (({a, b} : Finset (Fin m))ᶜ).filter (· < a) = Iio a := by
    ext x
    simp only [mem_filter, mem_compl, mem_insert, mem_singleton, mem_Iio, not_or]
    exact ⟨fun h => h.2, fun h => ⟨⟨h.ne, (h.trans hab).ne⟩, h⟩⟩
  rw [h, Fin.card_Iio]

/-- Among the vertices other than `a` and a later vertex `b`, exactly `b - 1` come before
`b`. -/
theorem card_filter_lt_compl_pair_right (hab : a < b) :
    ((({a, b} : Finset (Fin m))ᶜ).filter (· < b)).card + 1 = b := by
  have h : (({a, b} : Finset (Fin m))ᶜ).filter (· < b) = (Iio b).erase a := by
    ext x
    simp only [mem_filter, mem_compl, mem_insert, mem_singleton, mem_Iio, not_or, mem_erase]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.ne⟩, h.2⟩⟩
  rw [h, card_erase_of_mem (mem_Iio.2 hab), Fin.card_Iio]
  have := Fin.lt_def.1 hab
  omega

/-- With all vertices but `a < b` as cut vertices, the first set of vertices contains `a` exactly
when `a` is even, and `b` exactly when `b` is odd. -/
theorem mem_cupIFront_compl_pair (hab : a < b) (x : Fin m) :
    x ∈ cupIFront univ ({a, b} : Finset (Fin m))ᶜ ↔
      (x = a → Even (a : ℕ)) ∧ (x = b → Odd (b : ℕ)) := by
  simp only [cupIFront, mem_filter, mem_univ, true_and, mem_compl, mem_insert, mem_singleton]
  by_cases hxa : x = a
  · subst hxa
    rw [card_filter_lt_compl_pair_left hab]
    simp [hab.ne]
  · by_cases hxb : x = b
    · subst hxb
      have h := card_filter_lt_compl_pair_right hab
      have h' : Even ((({a, x} : Finset (Fin m))ᶜ).filter (· < x)).card ↔ Odd (x : ℕ) := by
        rw [← h, Nat.odd_add_one, Nat.not_odd_iff_even]
      rw [h']
      simp [hab.ne']
    · simp [hxa, hxb]

/-- With all vertices but `a < b` as cut vertices, the second set of vertices contains `a`
exactly when `a` is odd, and `b` exactly when `b` is even. -/
theorem mem_cupIBack_compl_pair (hab : a < b) (x : Fin m) :
    x ∈ cupIBack univ ({a, b} : Finset (Fin m))ᶜ ↔
      (x = a → Odd (a : ℕ)) ∧ (x = b → Even (b : ℕ)) := by
  simp only [cupIBack, mem_filter, mem_univ, true_and, mem_compl, mem_insert, mem_singleton]
  by_cases hxa : x = a
  · subst hxa
    rw [card_filter_lt_compl_pair_left hab]
    simp [hab.ne]
  · by_cases hxb : x = b
    · subst hxb
      have h := card_filter_lt_compl_pair_right hab
      have h' : Odd ((({a, x} : Finset (Fin m))ᶜ).filter (· < x)).card ↔ Even (x : ℕ) := by
        rw [← h, Nat.even_add_one, Nat.not_even_iff_odd]
      rw [h']
      simp [hab.ne']
    · simp [hxa, hxb]

/-- The sets of `m` vertices among `m + 2` are the complements of the pairs `a < b`. -/
theorem powersetCard_eq_image_compl_pair (m : ℕ) :
    (univ : Finset (Fin (m + 2))).powersetCard m =
      ((univ : Finset (Fin (m + 2) × Fin (m + 2))).filter fun p => p.1 < p.2).image
        fun p => ({p.1, p.2} : Finset (Fin (m + 2)))ᶜ := by
  ext J
  simp only [mem_powersetCard, subset_univ, true_and, mem_image, mem_filter, mem_univ,
    Prod.exists]
  constructor
  · intro hJ
    have h2 : Jᶜ.card = 2 := by
      rw [card_compl, hJ, Fintype.card_fin]
      omega
    obtain ⟨x, y, hxy, hJc⟩ := card_eq_two.1 h2
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, h, by rw [← hJc, compl_compl]⟩
    · exact ⟨y, x, h, by rw [pair_comm, ← hJc, compl_compl]⟩
  · rintro ⟨x, y, hxy, rfl⟩
    rw [card_compl, card_pair hxy.ne, Fintype.card_fin]
    omega

/-- Two pairs `a < b` with the same complement are equal. -/
theorem injOn_compl_pair (m : ℕ) :
    Set.InjOn (fun p : Fin m × Fin m => ({p.1, p.2} : Finset (Fin m))ᶜ)
      ((univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2) := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hab hcd
  have h' : ({a, b} : Finset (Fin m)) = {c, d} := compl_injective h
  have ha : a = c ∨ a = d := by
    have : a ∈ ({c, d} : Finset (Fin m)) := h' ▸ mem_insert_self a {b}
    simpa using this
  have hb : b = c ∨ b = d := by
    have : b ∈ ({c, d} : Finset (Fin m)) := h' ▸ mem_insert_of_mem (mem_singleton_self b)
    simpa using this
  have hc : c = a ∨ c = b := by
    have : c ∈ ({a, b} : Finset (Fin m)) := h'.symm ▸ mem_insert_self c {d}
    simpa using this
  rcases ha with rfl | rfl
  · rcases hb with rfl | rfl
    · exact absurd hab (lt_irrefl _)
    · rfl
  · rcases hb with rfl | rfl
    · exact absurd (hab.trans hcd) (lt_irrefl _)
    · exact absurd hab (lt_irrefl _)

end Vertices

variable {S : SSet.{u}}

/-- The summand of the cup-`k` product of two `(k + 1)`-cochains on a `(k + 2)`-simplex given by
the cut vertices other than `a < b`: it is `u(δ_b σ) v(δ_a σ)` when `a` and `b` are even,
`u(δ_a σ) v(δ_b σ)` when they are odd, and `0` when their parities differ. -/
theorem cochainOnFace_cupI_compl_pair {k : ℕ} (u v : S _⦋k + 1⦌ → ZMod 2) (σ : S _⦋k + 2⦌)
    {a b : Fin (k + 3)} (hab : a < b) :
    cochainOnFace u (cupIFront univ ({a, b} : Finset (Fin (k + 3)))ᶜ) σ *
        cochainOnFace v (cupIBack univ ({a, b} : Finset (Fin (k + 3)))ᶜ) σ =
      if Even (a : ℕ) ∧ Even (b : ℕ) then u (S.δ b σ) * v (S.δ a σ)
      else if Odd (a : ℕ) ∧ Odd (b : ℕ) then u (S.δ a σ) * v (S.δ b σ) else 0 := by
  rcases Nat.even_or_odd (a : ℕ) with ha | ha <;> rcases Nat.even_or_odd (b : ℕ) with hb | hb
  · have hF : cupIFront univ ({a, b} : Finset (Fin (k + 3)))ᶜ = univ.erase b := by
      ext x
      rw [mem_cupIFront_compl_pair hab, mem_erase]
      simp [ha, Nat.not_odd_iff_even.2 hb]
    have hB : cupIBack univ ({a, b} : Finset (Fin (k + 3)))ᶜ = univ.erase a := by
      ext x
      rw [mem_cupIBack_compl_pair hab, mem_erase]
      simp [hb, Nat.not_odd_iff_even.2 ha]
    rw [hF, hB, cochainOnFace_erase, cochainOnFace_erase, if_pos ⟨ha, hb⟩]
  · have hF : cupIFront univ ({a, b} : Finset (Fin (k + 3)))ᶜ = univ := by
      ext x
      rw [mem_cupIFront_compl_pair hab]
      simp [ha, hb]
    have hc : (cupIFront univ ({a, b} : Finset (Fin (k + 3)))ᶜ).card ≠ k + 1 + 1 := by
      rw [hF, card_univ, Fintype.card_fin]
      omega
    rw [cochainOnFace_mul_eq_zero u v _ _ σ (Or.inl hc),
      if_neg fun h => Nat.not_even_iff_odd.2 hb h.2,
      if_neg fun h => Nat.not_odd_iff_even.2 ha h.1]
  · have hB : cupIBack univ ({a, b} : Finset (Fin (k + 3)))ᶜ = univ := by
      ext x
      rw [mem_cupIBack_compl_pair hab]
      simp [ha, hb]
    have hc : (cupIBack univ ({a, b} : Finset (Fin (k + 3)))ᶜ).card ≠ k + 1 + 1 := by
      rw [hB, card_univ, Fintype.card_fin]
      omega
    rw [cochainOnFace_mul_eq_zero u v _ _ σ (Or.inr hc),
      if_neg fun h => Nat.not_even_iff_odd.2 ha h.1,
      if_neg fun h => Nat.not_odd_iff_even.2 hb h.2]
  · have hF : cupIFront univ ({a, b} : Finset (Fin (k + 3)))ᶜ = univ.erase a := by
      ext x
      rw [mem_cupIFront_compl_pair hab, mem_erase]
      simp [hb, Nat.not_even_iff_odd.2 ha]
    have hB : cupIBack univ ({a, b} : Finset (Fin (k + 3)))ᶜ = univ.erase b := by
      ext x
      rw [mem_cupIBack_compl_pair hab, mem_erase]
      simp [ha, Nat.not_even_iff_odd.2 hb]
    rw [hF, hB, cochainOnFace_erase, cochainOnFace_erase,
      if_neg fun h => Nat.not_even_iff_odd.2 ha h.1, if_pos ⟨ha, hb⟩]

/-- **The cup-`k` product of two `(k + 1)`-cochains**: on a `(k + 2)`-simplex `σ` it is the sum
over the pairs `a < b` of vertices of `σ` of `u(δ_b σ) v(δ_a σ)` when `a` and `b` are even, and
of `u(δ_a σ) v(δ_b σ)` when they are odd. -/
theorem cochainCupI_succ_succ (k : ℕ) (u v : S _⦋k + 1⦌ → ZMod 2) (σ : S _⦋k + 2⦌) :
    cochainCupI k (k + 1) (k + 1) (k + 2) u v σ =
      ∑ a : Fin (k + 3), ∑ b : Fin (k + 3),
        if a < b then
          if Even (a : ℕ) ∧ Even (b : ℕ) then u (S.δ b σ) * v (S.δ a σ)
          else if Odd (a : ℕ) ∧ Odd (b : ℕ) then u (S.δ a σ) * v (S.δ b σ) else 0
        else 0 := by
  rw [cochainCupI_apply]
  show ∑ J ∈ (univ : Finset (Fin (k + 3))).powersetCard (k + 1),
    cochainOnFace u (cupIFront univ J) σ * cochainOnFace v (cupIBack univ J) σ = _
  rw [powersetCard_eq_image_compl_pair (k + 1), sum_image (injOn_compl_pair (k + 3)),
    sum_filter, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  split_ifs with hab h1 h2
  · rw [cochainOnFace_cupI_compl_pair u v σ hab, if_pos h1]
  · rw [cochainOnFace_cupI_compl_pair u v σ hab, if_neg h1, if_pos h2]
  · rw [cochainOnFace_cupI_compl_pair u v σ hab, if_neg h1, if_neg h2]
  · rfl

/-- **The cup-`k` square of a `(k + 1)`-cochain** `u`: on a `(k + 2)`-simplex `σ` it is the sum
of the products `u(δ_a σ) u(δ_b σ)` over the pairs `a < b` of vertices of `σ` of the same
parity. -/
theorem cochainCupI_succ_succ_self (k : ℕ) (u : S _⦋k + 1⦌ → ZMod 2) (σ : S _⦋k + 2⦌) :
    cochainCupI k (k + 1) (k + 1) (k + 2) u u σ =
      ∑ a : Fin (k + 3), ∑ b : Fin (k + 3),
        if a < b ∧ Even ((a : ℕ) + b) then u (S.δ a σ) * u (S.δ b σ) else 0 := by
  rw [cochainCupI_succ_succ]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · rw [if_pos hab]
    rcases Nat.even_or_odd (a : ℕ) with ha | ha <;> rcases Nat.even_or_odd (b : ℕ) with hb | hb
    · rw [if_pos ⟨ha, hb⟩, if_pos ⟨hab, ha.add hb⟩, mul_comm]
    · rw [if_neg fun h => Nat.not_even_iff_odd.2 hb h.2,
        if_neg fun h => Nat.not_odd_iff_even.2 ha h.1,
        if_neg fun h => Nat.not_even_iff_odd.2 (ha.add_odd hb) h.2]
    · rw [if_neg fun h => Nat.not_even_iff_odd.2 ha h.1,
        if_neg fun h => Nat.not_odd_iff_even.2 hb h.2,
        if_neg fun h => Nat.not_even_iff_odd.2 (ha.add_even hb) h.2]
    · rw [if_neg fun h => Nat.not_even_iff_odd.2 ha h.1, if_pos ⟨ha, hb⟩,
        if_pos ⟨hab, ha.add_odd hb⟩]
  · rw [if_neg hab, if_neg fun h => hab h.1]

end AlgebraicTopology
