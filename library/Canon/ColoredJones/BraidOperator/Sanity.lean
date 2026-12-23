import Canon.ColoredJones.BraidOperator
import Canon.ColoredJones.StateSum.Sanity
import Canon.Lemmas.ColoredJones.BraidWord

/-!
# Tests for `ColoredJones.braidOperator`

The tests read an operator between tensor products of the spaces `V(k)` through its
coordinates (`ColoredJones.coordinate`): the coefficient of `e_b` in the image of `e_a`.  An
operator is determined by its coordinates.

* Words: the operator of a braid is computed by every word that represents the braid; its
  coordinates are the entries `ColoredJones.tau` of the word, the common value of the entries
  of all words of the braid.
* The two rules: a generator `σ_i` acts on the strands `i`, `i + 1` as the generator of the
  braid group on two strands acts on two strands of their colours, and by the identity on the
  other strands, and so does its inverse; the operator of a product of braids is the composite
  of the operators, the right factor acting first, at the colours that the strands have then.
  The trivial braid acts by the identity.  A family of operators with these three properties is
  the family `τ`.
* Two strands: the generator acts by `B₊(n₁, n₂)`, whose entry from `e_a ⊗ e_b` to
  `e_{b+k} ⊗ e_{a-k}` is `f₊(n₁, n₂; a, b, k)`, written out, and its inverse by `B₋(n₁, n₂)`,
  whose entry from `e_a ⊗ e_b` to `e_{b-k} ⊗ e_{a+k}` is `f₋(n₁, n₂; a, b, k)`; they have no
  other entries; `B₋(n₂, n₁)` is a left inverse of `B₊(n₁, n₂)`.
* Values: the six entries of `τ(σ)` for two strands of colour `2`, where the operators satisfy
  the skein relation `v^{1/2} τ(σ⁻¹) - v^{-1/2} τ(σ) = (v - v⁻¹) id` of the Jones polynomial;
  entries for the colours `(3, 2)` and `(2, 3)`, which differ; an entry with the binomial
  coefficient `[2 choose 1]`; a strand of colour `1` is exchanged with its neighbour without a
  coefficient.
* Three strands: `τ(σ₀ σ₁)` and `τ(σ₁ σ₀)` have different entries, which fixes the order of the
  factors; with the colours `(1, 1, 2)` the braid `σ₀ σ₁` moves the strand of colour `2` to the
  first position, which fixes the order of the factors of the target.
* No strand: the operator is the identity of the field.
-/

namespace ColoredJones

open LaurentPolynomial Finset

open scoped TensorProduct

noncomputable section

/-- The coordinate `A^b_a` of an operator `A` between tensor products of the spaces `V(k)`:
the coefficient of `e_b` in `A e_a`, for label tuples `a` and `b` below the colours of the
source and of the target of `A`, and `0` for other tuples. -/
def coordinate {m : ℕ} {n n' : Fin m → ℕ}
    (A : (⨂[FractionRing ℤ[T;T⁻¹]] j, (Fin (n j) → FractionRing ℤ[T;T⁻¹]))
      →ₗ[FractionRing ℤ[T;T⁻¹]] ⨂[FractionRing ℤ[T;T⁻¹]] j, (Fin (n' j) → FractionRing ℤ[T;T⁻¹]))
    (a b : Fin m → ℕ) : FractionRing ℤ[T;T⁻¹] :=
  if h : (∀ j, a j < n j) ∧ ∀ j, b j < n' j then
    LinearMap.toMatrix
      (Basis.piTensorProduct fun j => Pi.basisFun (FractionRing ℤ[T;T⁻¹]) (Fin (n j)))
      (Basis.piTensorProduct fun j => Pi.basisFun (FractionRing ℤ[T;T⁻¹]) (Fin (n' j))) A
      (fun j => ⟨b j, h.2 j⟩) (fun j => ⟨a j, h.1 j⟩)
  else 0

/-- An operator between tensor products of the spaces `V(k)` is determined by its
coordinates. -/
theorem eq_of_coordinate_eq {m : ℕ} {n n' : Fin m → ℕ}
    {A B : (⨂[FractionRing ℤ[T;T⁻¹]] j, (Fin (n j) → FractionRing ℤ[T;T⁻¹]))
      →ₗ[FractionRing ℤ[T;T⁻¹]] ⨂[FractionRing ℤ[T;T⁻¹]] j, (Fin (n' j) → FractionRing ℤ[T;T⁻¹])}
    (h : ∀ a b, coordinate A a b = coordinate B a b) : A = B := by
  refine (LinearMap.toMatrix
    (Basis.piTensorProduct fun j => Pi.basisFun (FractionRing ℤ[T;T⁻¹]) (Fin (n j)))
    (Basis.piTensorProduct fun j => Pi.basisFun (FractionRing ℤ[T;T⁻¹]) (Fin (n' j)))).injective ?_
  ext i k
  have hik := h (fun j => (k j : ℕ)) (fun j => (i j : ℕ))
  rw [coordinate, coordinate, dif_pos ⟨fun j => (k j).isLt, fun j => (i j).isLt⟩,
    dif_pos ⟨fun j => (k j).isLt, fun j => (i j).isLt⟩] at hik
  exact hik

/-! ### Words -/

/-- **The operator of a braid is computed by each of its words.**  For a word `w`, the
coordinates of the operator of the braid of `w` are the entries `τ(w)^b_a` of the word, for
label tuples `a` below the colours at the start and `b` below the colours at the end of the
word.  Two words of one braid therefore have the same entries. -/
theorem coordinate_braidOperator_mk {m : ℕ} (w : List (Fin (m - 1) × Bool))
    (n a b : Fin m → ℕ) :
    coordinate (braidOperator (Braid.BraidGroup.mk m (FreeGroup.mk w)) n) a b =
      if a ∈ states n ∧ b ∈ states (colourAfter w n) then
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (tau w n a b)
      else 0 := by
  have hcol := colourAfter_eq_comp_toPerm w n
  by_cases h : a ∈ states n ∧ b ∈ states (colourAfter w n)
  · have h' : (∀ j, a j < n j) ∧ ∀ j, b j <
        n ((Braid.BraidGroup.toPerm m (Braid.BraidGroup.mk m (FreeGroup.mk w)))⁻¹ j) := by
      refine ⟨mem_states_iff.1 h.1, fun j => ?_⟩
      have := mem_states_iff.1 h.2 j
      rw [hcol] at this
      exact this
    rw [if_pos h, coordinate, dif_pos h', braidOperator, LinearMap.toMatrix_toLin, Matrix.of_apply]
    exact congrArg _ ((Exists.choose_spec (existsUnique_tau_of_braid_fin
      (Braid.BraidGroup.mk m (FreeGroup.mk w)) n (fun j => ⟨a j, h'.1 j⟩)
      (fun j => ⟨b j, h'.2 j⟩))).1 w rfl).symm
  · rw [if_neg h, coordinate, dif_neg]
    rintro ⟨h1, h2⟩
    refine h ⟨mem_states_iff.2 h1, mem_states_iff.2 fun j => ?_⟩
    rw [hcol]
    exact h2 j

/-- **The coordinates are the common values of the entries of the words.**  For label tuples
`a` below the colours `n` and `b` below the colours at the end of the braid `β`, the entries
`τ(w)^b_a` of all words `w` of `β` have a common value, and the coordinate of the operator of
`β` is that value. -/
theorem exists_tau_eq_coordinate_braidOperator {m : ℕ} (β : Braid.BraidGroup m)
    (n a b : Fin m → ℕ) (ha : a ∈ states n)
    (hb : b ∈ states (n ∘ ⇑(Braid.BraidGroup.toPerm m β)⁻¹)) :
    ∃ x : ℤ[T;T⁻¹],
      (∀ w : List (Fin (m - 1) × Bool),
        Braid.BraidGroup.mk m (FreeGroup.mk w) = β → tau w n a b = x) ∧
      coordinate (braidOperator β n) a b = algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) x := by
  obtain ⟨w₀, rfl⟩ := exists_word_of_braid β
  have hb' : b ∈ states (colourAfter w₀ n) := by
    rw [colourAfter_eq_comp_toPerm]
    exact hb
  refine ⟨tau w₀ n a b, fun w hw => ?_, ?_⟩
  · refine tau_congr hw n a b ha ?_
    rw [colourAfter_congr hw]
    exact hb'
  · rw [coordinate_braidOperator_mk, if_pos ⟨ha, hb'⟩]

/-! ### The two rules -/

/-- The trivial braid acts by the identity. -/
theorem coordinate_braidOperator_one {m : ℕ} (n a b : Fin m → ℕ) :
    coordinate (braidOperator (1 : Braid.BraidGroup m) n) a b =
      if a ∈ states n ∧ a = b then 1 else 0 := by
  have h1 : (1 : Braid.BraidGroup m) = Braid.BraidGroup.mk m (FreeGroup.mk []) :=
    (map_one (Braid.BraidGroup.mk m)).symm
  have htau : tau ([] : List (Fin (m - 1) × Bool)) n a b = if a = b then 1 else 0 := by
    rw [tau]
  rw [h1, coordinate_braidOperator_mk, colourAfter_nil_eq, htau]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a ∈ states n
    · simp [ha]
    · simp [ha]
  · simp [hab]

/-- **Rule (2): `τ(β' β'') = τ(β') τ(β'')`.**  The coordinates of the operator of a product of
two braids are those of the composite of the operators of the factors: the right factor acts
first, at the colours `n`, and the left factor acts at the colours that the strands have at the
end of the right factor. -/
theorem coordinate_braidOperator_mul {m : ℕ} (β' β'' : Braid.BraidGroup m) (n a b : Fin m → ℕ) :
    coordinate (braidOperator (β' * β'') n) a b =
      ∑ c ∈ states (n ∘ ⇑(Braid.BraidGroup.toPerm m β'')⁻¹),
        coordinate (braidOperator β'' n) a c *
          coordinate (braidOperator β' (n ∘ ⇑(Braid.BraidGroup.toPerm m β'')⁻¹)) c b := by
  obtain ⟨w', rfl⟩ := exists_word_of_braid β'
  obtain ⟨w'', rfl⟩ := exists_word_of_braid β''
  have hmul : Braid.BraidGroup.mk m (FreeGroup.mk w') * Braid.BraidGroup.mk m (FreeGroup.mk w'') =
      Braid.BraidGroup.mk m (FreeGroup.mk (w' ++ w'')) := by
    rw [← map_mul, FreeGroup.mul_mk]
  rw [hmul, ← colourAfter_eq_comp_toPerm w'' n, coordinate_braidOperator_mk]
  simp only [coordinate_braidOperator_mk, ← colourAfter_append_eq]
  by_cases h : a ∈ states n ∧ b ∈ states (colourAfter (w' ++ w'') n)
  · rw [if_pos h, tau_append_eq w' w'' n a b h.2, map_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [if_pos ⟨h.1, hc⟩, if_pos ⟨hc, h.2⟩, map_mul]
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun c hc => ?_).symm
    by_cases ha : a ∈ states n
    · have hb : b ∉ states (colourAfter (w' ++ w'') n) := fun hb => h ⟨ha, hb⟩
      rw [if_neg (c := c ∈ states (colourAfter w'' n) ∧ b ∈ states (colourAfter (w' ++ w'') n))
        (fun h' => hb h'.2), mul_zero]
    · rw [if_neg (c := a ∈ states n ∧ c ∈ states (colourAfter w'' n)) (fun h' => ha h'.1),
        zero_mul]

/-- The coordinates of the operator of the braid of a word of one letter are the entries of the
letter. -/
theorem coordinate_braidOperator_letter {m : ℕ} (g : Fin (m - 1) × Bool) (n a b : Fin m → ℕ) :
    coordinate (braidOperator (Braid.BraidGroup.mk m (FreeGroup.mk [g])) n) a b =
      if a ∈ states n ∧ b ∈ states (n ∘ Equiv.swap (leftStrand g.1) (rightStrand g.1)) then
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (letterEntry g n a b)
      else 0 := by
  rw [coordinate_braidOperator_mk]
  have hcol : colourAfter [g] n = n ∘ Equiv.swap (leftStrand g.1) (rightStrand g.1) := rfl
  rw [hcol]
  by_cases h : a ∈ states n ∧ b ∈ states (n ∘ Equiv.swap (leftStrand g.1) (rightStrand g.1))
  · rw [if_pos h, if_pos h, tau_singleton_eq _ _ _ _ h.1]
  · rw [if_neg h, if_neg h]

/-- On two strands of colours `n₁`, `n₂` the coordinates of the operator of the braid of a word
of one letter are the entries of `B₊(n₁, n₂)` or of `B₋(n₁, n₂)`. -/
theorem coordinate_braidOperator_letter_pair (s : Bool) (n₁ n₂ a b c d : ℕ) :
    coordinate (braidOperator (Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), s)]))
        ![n₁, n₂]) ![a, b] ![c, d] =
      if (a < n₁ ∧ b < n₂) ∧ c < n₂ ∧ d < n₁ then
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
          ((if s then bPlus else bMinus) n₁ n₂ a b c d)
      else 0 := by
  rw [coordinate_braidOperator_letter, letterEntry_pair]
  have h1 : (![a, b] : Fin 2 → ℕ) ∈ states ![n₁, n₂] ↔ a < n₁ ∧ b < n₂ := by
    rw [mem_states_iff]
    exact ⟨fun h => ⟨h 0, h 1⟩, fun h j => by fin_cases j; exacts [h.1, h.2]⟩
  have h2 : (![c, d] : Fin 2 → ℕ) ∈ states ((![n₁, n₂] : Fin 2 → ℕ) ∘
      Equiv.swap (leftStrand (m := 2) (0 : Fin (2 - 1))) (rightStrand (m := 2) 0)) ↔
      c < n₂ ∧ d < n₁ := by
    rw [mem_states_iff, leftStrand_pair, rightStrand_pair]
    exact ⟨fun h => ⟨h 0, h 1⟩, fun h j => by fin_cases j; exacts [h.1, h.2]⟩
  simp only [h1, h2]
  rfl

/-- A letter acts on the two strands that it crosses as the same letter acts on two strands of
their colours, and by the identity on the other strands. -/
theorem coordinate_braidOperator_letter_local {m : ℕ} (g : Fin (m - 1) × Bool)
    (n a b : Fin m → ℕ) :
    coordinate (braidOperator (Braid.BraidGroup.mk m (FreeGroup.mk [g])) n) a b =
      if a ∈ states n ∧ ∀ j, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → b j = a j then
        coordinate (braidOperator (Braid.BraidGroup.mk 2 (FreeGroup.mk [((0 : Fin (2 - 1)), g.2)]))
          ![n (leftStrand g.1), n (rightStrand g.1)])
          ![a (leftStrand g.1), a (rightStrand g.1)] ![b (leftStrand g.1), b (rightStrand g.1)]
      else 0 := by
  rw [coordinate_braidOperator_letter, coordinate_braidOperator_letter_pair]
  by_cases ha : a ∈ states n
  · by_cases hloc : ∀ j, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → b j = a j
    · have ha' := mem_states_iff.1 ha
      have hb : b ∈ states (n ∘ Equiv.swap (leftStrand g.1) (rightStrand g.1)) ↔
          b (leftStrand g.1) < n (rightStrand g.1) ∧ b (rightStrand g.1) < n (leftStrand g.1) := by
        rw [mem_states_iff]
        constructor
        · intro h
          have h1 := h (leftStrand g.1)
          have h2 := h (rightStrand g.1)
          rw [Function.comp_apply, Equiv.swap_apply_left] at h1
          rw [Function.comp_apply, Equiv.swap_apply_right] at h2
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩ j
          by_cases hj1 : j = leftStrand g.1
          · rw [hj1, Function.comp_apply, Equiv.swap_apply_left]
            exact h1
          · by_cases hj2 : j = rightStrand g.1
            · rw [hj2, Function.comp_apply, Equiv.swap_apply_right]
              exact h2
            · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hj1 hj2, hloc j hj1 hj2]
              exact ha' j
      rw [if_pos (show a ∈ states n ∧ ∀ j, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → b j = a j
        from ⟨ha, hloc⟩)]
      by_cases hb' : b (leftStrand g.1) < n (rightStrand g.1) ∧
          b (rightStrand g.1) < n (leftStrand g.1)
      · rw [if_pos (show a ∈ states n ∧
            b ∈ states (n ∘ Equiv.swap (leftStrand g.1) (rightStrand g.1)) from ⟨ha, hb.2 hb'⟩),
          if_pos (show (a (leftStrand g.1) < n (leftStrand g.1) ∧
            a (rightStrand g.1) < n (rightStrand g.1)) ∧ b (leftStrand g.1) < n (rightStrand g.1) ∧
            b (rightStrand g.1) < n (leftStrand g.1) from ⟨⟨ha' _, ha' _⟩, hb'⟩),
          letterEntry, if_pos hloc]
        rfl
      · rw [if_neg (show ¬(a ∈ states n ∧
            b ∈ states (n ∘ Equiv.swap (leftStrand g.1) (rightStrand g.1))) from
            fun h => hb' (hb.1 h.2)),
          if_neg (show ¬((a (leftStrand g.1) < n (leftStrand g.1) ∧
            a (rightStrand g.1) < n (rightStrand g.1)) ∧ b (leftStrand g.1) < n (rightStrand g.1) ∧
            b (rightStrand g.1) < n (leftStrand g.1)) from fun h => hb' h.2)]
    · rw [if_neg (show ¬(a ∈ states n ∧
          ∀ j, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → b j = a j) from fun h => hloc h.2),
        letterEntry, if_neg hloc, map_zero, ite_self]
  · rw [if_neg (show ¬(a ∈ states n ∧
        b ∈ states (n ∘ Equiv.swap (leftStrand g.1) (rightStrand g.1))) from fun h => ha h.1),
      if_neg (show ¬(a ∈ states n ∧
        ∀ j, j ≠ leftStrand g.1 → j ≠ rightStrand g.1 → b j = a j) from fun h => ha h.1)]

/-- **Rule (1): `τ(σ_i) = id ⊗ B₊(n_i, n_{i+1}) ⊗ id`.**  The generator `σ i` acts on the
strands `i` and `i + 1`, of colours `n_i` and `n_{i+1}`, as the generator of the braid group on
two strands acts on two strands of these colours, and does not change the labels of the other
strands. -/
theorem coordinate_braidOperator_σ {m : ℕ} (i : Fin (m - 1)) (n a b : Fin m → ℕ) :
    coordinate (braidOperator (Braid.BraidGroup.σ i) n) a b =
      if a ∈ states n ∧ ∀ j, j ≠ leftStrand i → j ≠ rightStrand i → b j = a j then
        coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1)))
          ![n (leftStrand i), n (rightStrand i)])
          ![a (leftStrand i), a (rightStrand i)] ![b (leftStrand i), b (rightStrand i)]
      else 0 := by
  rw [σ_eq_mk_letter, σ_eq_mk_letter]
  exact coordinate_braidOperator_letter_local (i, true) n a b

/-- **Rule (1): `τ(σ_i⁻¹) = id ⊗ B₋(n_i, n_{i+1}) ⊗ id`.**  The inverse of the generator `σ i`
acts on the strands `i` and `i + 1` as the inverse of the generator of the braid group on two
strands acts on two strands of their colours, and does not change the labels of the other
strands. -/
theorem coordinate_braidOperator_σ_inv {m : ℕ} (i : Fin (m - 1)) (n a b : Fin m → ℕ) :
    coordinate (braidOperator (Braid.BraidGroup.σ i)⁻¹ n) a b =
      if a ∈ states n ∧ ∀ j, j ≠ leftStrand i → j ≠ rightStrand i → b j = a j then
        coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1)))⁻¹
          ![n (leftStrand i), n (rightStrand i)])
          ![a (leftStrand i), a (rightStrand i)] ![b (leftStrand i), b (rightStrand i)]
      else 0 := by
  rw [σ_inv_eq_mk_letter, σ_inv_eq_mk_letter]
  exact coordinate_braidOperator_letter_local (i, false) n a b

/-- An operator with the coordinates of the operator of a braid is that operator. -/
theorem eq_braidOperator_of_coordinate_eq {m : ℕ} (β : Braid.BraidGroup m) (n : Fin m → ℕ)
    (A : (⨂[FractionRing ℤ[T;T⁻¹]] j, (Fin (n j) → FractionRing ℤ[T;T⁻¹]))
      →ₗ[FractionRing ℤ[T;T⁻¹]] ⨂[FractionRing ℤ[T;T⁻¹]] j,
        (Fin (n ((Braid.BraidGroup.toPerm m β)⁻¹ j)) → FractionRing ℤ[T;T⁻¹]))
    (h : ∀ a b, coordinate A a b = coordinate (braidOperator β n) a b) :
    A = braidOperator β n :=
  eq_of_coordinate_eq h

/-- **The two rules determine the operators.**  A family of operators `S β n` with the sources
and targets of the operators `τ(β)(n)` that is the identity on the trivial braid, acts as `τ` on
the generators and their inverses, and takes a product of braids to the composite of the
operators of the factors, is the family `τ`. -/
theorem eq_braidOperator_of_rules {m : ℕ}
    (S : ∀ (β : Braid.BraidGroup m) (n : Fin m → ℕ),
      (⨂[FractionRing ℤ[T;T⁻¹]] j, (Fin (n j) → FractionRing ℤ[T;T⁻¹]))
        →ₗ[FractionRing ℤ[T;T⁻¹]] ⨂[FractionRing ℤ[T;T⁻¹]] j,
          (Fin (n ((Braid.BraidGroup.toPerm m β)⁻¹ j)) → FractionRing ℤ[T;T⁻¹]))
    (h0 : ∀ n, S 1 n = braidOperator 1 n)
    (h1 : ∀ i n, S (Braid.BraidGroup.σ i) n = braidOperator (Braid.BraidGroup.σ i) n)
    (h1' : ∀ i n, S (Braid.BraidGroup.σ i)⁻¹ n = braidOperator (Braid.BraidGroup.σ i)⁻¹ n)
    (h2 : ∀ β' β'' n a b, coordinate (S (β' * β'') n) a b =
      ∑ c ∈ states (n ∘ ⇑(Braid.BraidGroup.toPerm m β'')⁻¹),
        coordinate (S β'' n) a c *
          coordinate (S β' (n ∘ ⇑(Braid.BraidGroup.toPerm m β'')⁻¹)) c b)
    (β : Braid.BraidGroup m) (n : Fin m → ℕ) : S β n = braidOperator β n := by
  obtain ⟨w, rfl⟩ := exists_word_of_braid β
  induction w generalizing n with
  | nil =>
    have h : Braid.BraidGroup.mk m (FreeGroup.mk []) = 1 := map_one _
    rw [h]
    exact h0 n
  | cons g w ih =>
    have hg : S (Braid.BraidGroup.mk m (FreeGroup.mk [g])) =
        braidOperator (Braid.BraidGroup.mk m (FreeGroup.mk [g])) := by
      obtain ⟨i, s⟩ := g
      cases s
      · rw [← σ_inv_eq_mk_letter]
        exact funext (h1' i)
      · rw [← σ_eq_mk_letter]
        exact funext (h1 i)
    have hmul : Braid.BraidGroup.mk m (FreeGroup.mk (g :: w)) =
        Braid.BraidGroup.mk m (FreeGroup.mk [g]) * Braid.BraidGroup.mk m (FreeGroup.mk w) := by
      rw [← map_mul, FreeGroup.mul_mk]
      rfl
    rw [hmul]
    refine eq_of_coordinate_eq fun a b => ?_
    rw [h2, coordinate_braidOperator_mul, hg]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih]

/-! ### Two strands -/

/-- **On two strands the generator acts by `B₊(n₁, n₂)`.**  For strands of colours `n₁`, `n₂`
the entry of `τ(σ)` from `e_a ⊗ e_b` to `e_{b+k} ⊗ e_{a-k}` is
`f₊(n₁, n₂; a, b, k) = (-1)^k v^{-((n₁-1-2a)(n₂-1-2b) + k(k-1))/2} [b+k choose k] {n₁-1+k-a}_k`,
where `{x}_k = {x} {x-1} ⋯ {x-k+1}` and `{x} = v^x - v^{-x}`. -/
theorem coordinate_braidOperator_σ_pair (n₁ n₂ a b k : ℕ) (ha : a < n₁) (hk : k ≤ a)
    (hb : b + k < n₂) :
    coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1))) ![n₁, n₂]) ![a, b]
        ![b + k, a - k] =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
        ((-1) ^ k * T (-(((n₁ : ℤ) - 1 - 2 * a) * ((n₂ : ℤ) - 1 - 2 * b) + k * ((k : ℤ) - 1))) *
          QuantumGroup.qBinomial v (b + k) k *
          ∏ i ∈ Finset.range k,
            (T (2 * ((n₁ : ℤ) - 1 + k - a - i)) - T (-(2 * ((n₁ : ℤ) - 1 + k - a - i))))) := by
  rw [σ_eq_mk_letter, coordinate_braidOperator_letter_pair,
    if_pos ⟨⟨ha, by omega⟩, hb, by omega⟩]
  have h : bPlus n₁ n₂ a b (b + k) (a - k) = fPlus n₁ n₂ a b k := by
    rw [bPlus, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  simp only [if_true, h]
  rfl

/-- On two strands the generator has no other entries: the entry from `e_a ⊗ e_b` to
`e_c ⊗ e_d` is zero unless `c - b = a - d ≥ 0`. -/
theorem coordinate_braidOperator_σ_pair_eq_zero (n₁ n₂ a b c d : ℕ)
    (h : ¬(b ≤ c ∧ c + d = a + b)) :
    coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1))) ![n₁, n₂]) ![a, b]
        ![c, d] = 0 := by
  rw [σ_eq_mk_letter, coordinate_braidOperator_letter_pair]
  simp only [if_true, bPlus, if_neg h, map_zero, ite_self]

/-- **On two strands the inverse of the generator acts by `B₋(n₁, n₂)`.**  For strands of
colours `n₁`, `n₂` the entry of `τ(σ⁻¹)` from `e_a ⊗ e_b` to `e_{b-k} ⊗ e_{a+k}` is
`f₋(n₁, n₂; a, b, k) = v^{((n₁-1-2a-2k)(n₂-1-2b+2k) + k(k-1))/2} [a+k choose k] {n₂-1+k-b}_k`. -/
theorem coordinate_braidOperator_σ_inv_pair (n₁ n₂ a b k : ℕ) (hb : b < n₂) (hk : k ≤ b)
    (ha : a + k < n₁) :
    coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1)))⁻¹ ![n₁, n₂]) ![a, b]
        ![b - k, a + k] =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
        (T (((n₁ : ℤ) - 1 - 2 * a - 2 * k) * ((n₂ : ℤ) - 1 - 2 * b + 2 * k) + k * ((k : ℤ) - 1)) *
          QuantumGroup.qBinomial v (a + k) k *
          ∏ i ∈ Finset.range k,
            (T (2 * ((n₂ : ℤ) - 1 + k - b - i)) - T (-(2 * ((n₂ : ℤ) - 1 + k - b - i))))) := by
  rw [σ_inv_eq_mk_letter, coordinate_braidOperator_letter_pair,
    if_pos ⟨⟨by omega, hb⟩, by omega, ha⟩]
  have h : bMinus n₁ n₂ a b (b - k) (a + k) = fMinus n₁ n₂ a b k := by
    rw [bMinus, if_pos ⟨by omega, by omega⟩, Nat.sub_sub_self hk]
  simp only [Bool.false_eq_true, if_false, h]
  rfl

/-- On two strands the inverse of the generator has no other entries: the entry from
`e_a ⊗ e_b` to `e_c ⊗ e_d` is zero unless `b - c = d - a ≥ 0`. -/
theorem coordinate_braidOperator_σ_inv_pair_eq_zero (n₁ n₂ a b c d : ℕ)
    (h : ¬(c ≤ b ∧ c + d = a + b)) :
    coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1)))⁻¹ ![n₁, n₂]) ![a, b]
        ![c, d] = 0 := by
  rw [σ_inv_eq_mk_letter, coordinate_braidOperator_letter_pair]
  simp only [Bool.false_eq_true, if_false, bMinus, if_neg h, map_zero, ite_self]

/-- **`B₋(n₂, n₁)` is a left inverse of `B₊(n₁, n₂)`.**  On two strands of colours `n₁`, `n₂`
the generator, from `V(n₁) ⊗ V(n₂)` to `V(n₂) ⊗ V(n₁)`, followed by its inverse at the colours
`n₂`, `n₁` is the identity. -/
theorem sum_coordinate_braidOperator_σ_mul_σ_inv (n₁ n₂ : ℕ) (a b : Fin 2 → ℕ) :
    ∑ c ∈ states ![n₂, n₁],
        coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1))) ![n₁, n₂]) a c *
          coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1)))⁻¹ ![n₂, n₁]) c b =
      if a ∈ states ![n₁, n₂] ∧ a = b then 1 else 0 := by
  have h := coordinate_braidOperator_mul (Braid.BraidGroup.σ (0 : Fin (2 - 1)))⁻¹
    (Braid.BraidGroup.σ (0 : Fin (2 - 1))) ![n₁, n₂] a b
  have hcol : (![n₁, n₂] : Fin 2 → ℕ) ∘
      ⇑(Braid.BraidGroup.toPerm 2 (Braid.BraidGroup.σ (0 : Fin (2 - 1))))⁻¹ = ![n₂, n₁] := by
    rw [σ_eq_mk_letter, ← colourAfter_eq_comp_toPerm, colourAfter_cons_pair, colourAfter_nil_eq]
    rfl
  rw [inv_mul_cancel, coordinate_braidOperator_one, hcol] at h
  exact h.symm

/-! ### Values -/

/-- The entries of `τ(σ)` on two strands of colour `2`: `e₀ ⊗ e₀` and `e₁ ⊗ e₁` are multiplied
by `v^{-1/2}`, `e₀ ⊗ e₁` goes to `v^{1/2} e₁ ⊗ e₀`, and `e₁ ⊗ e₀` to
`v^{1/2} e₀ ⊗ e₁ + (v^{-1/2} - v^{3/2}) e₁ ⊗ e₀`. -/
theorem coordinate_braidOperator_σ_two_two :
    coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1))) ![2, 2]) ![0, 0] ![0, 0] =
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T (-1)) ∧
    coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1))) ![2, 2]) ![1, 1] ![1, 1] =
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T (-1)) ∧
    coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1))) ![2, 2]) ![0, 1] ![1, 0] =
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1) ∧
    coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1))) ![2, 2]) ![1, 0] ![0, 1] =
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1) ∧
    coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1))) ![2, 2]) ![1, 0] ![1, 0] =
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T (-1) - T 3) ∧
    coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1))) ![2, 2]) ![0, 1] ![0, 1] =
        0 := by
  rw [σ_eq_mk_letter]
  simp only [coordinate_braidOperator_letter_pair]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [-T_mul, bPlus, fPlus_at_zero, fPlus_two_two_one]

/-- **The skein relation of the Jones polynomial.**  On two strands of colour `2` the
operators of the generator and of its inverse satisfy
`v^{1/2} τ(σ⁻¹) - v^{-1/2} τ(σ) = (v - v⁻¹) id`. -/
theorem coordinate_braidOperator_skein (a b : Fin 2 → ℕ) :
    algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 1) *
          coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1)))⁻¹ ![2, 2]) a b -
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T (-1)) *
          coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1))) ![2, 2]) a b =
      if a ∈ states ![2, 2] ∧ a = b then
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T 2 - T (-2))
      else 0 := by
  have key : ∀ x y z w : ℕ, x < 2 → y < 2 → z < 2 → w < 2 →
      T 1 * bMinus 2 2 x y z w - T (-1) * bPlus 2 2 x y z w =
        if x = z ∧ y = w then T 2 - T (-2) else 0 := by
    intro x y z w hx hy hz hw
    interval_cases x <;> interval_cases y <;> interval_cases z <;> interval_cases w <;>
      norm_num [-T_mul, bPlus, bMinus, fPlus_at_zero, fMinus_at_zero, fPlus_two_two_one,
        fMinus_two_two_one, mul_sub, ← T_add]
  obtain ⟨x, y, rfl⟩ : ∃ x y, a = ![x, y] := ⟨a 0, a 1, by funext j; fin_cases j <;> rfl⟩
  obtain ⟨z, w, rfl⟩ : ∃ z w, b = ![z, w] := ⟨b 0, b 1, by funext j; fin_cases j <;> rfl⟩
  have hmem : (![x, y] : Fin 2 → ℕ) ∈ states ![2, 2] ↔ x < 2 ∧ y < 2 := by
    rw [mem_states_iff]
    exact ⟨fun h => ⟨h 0, h 1⟩, fun h j => by fin_cases j; exacts [h.1, h.2]⟩
  have heq : (![x, y] : Fin 2 → ℕ) = ![z, w] ↔ x = z ∧ y = w :=
    ⟨fun h => ⟨congrFun h 0, congrFun h 1⟩, fun h => by rw [h.1, h.2]⟩
  rw [σ_inv_eq_mk_letter, σ_eq_mk_letter]
  simp only [coordinate_braidOperator_letter_pair, hmem, heq]
  by_cases h : (x < 2 ∧ y < 2) ∧ z < 2 ∧ w < 2
  · rw [if_pos h, if_pos h, ← map_mul, ← map_mul, ← map_sub]
    simp only [Bool.false_eq_true, if_false, if_true]
    rw [key x y z w h.1.1 h.1.2 h.2.1 h.2.2]
    by_cases h' : x = z ∧ y = w
    · rw [if_pos h', if_pos ⟨h.1, h'⟩]
    · rw [if_neg h', if_neg (fun h'' => h' h''.2), map_zero]
  · rw [if_neg h, if_neg h, mul_zero, mul_zero, sub_zero, if_neg]
    rintro ⟨hxy, rfl, rfl⟩
    exact h ⟨hxy, hxy⟩

/-- **The colours matter.**  On strands of colours `(3, 2)` the entry of `τ(σ)` from `e₁ ⊗ e₀`
to `e₁ ⊗ e₀` is `v⁻² - v²`; on strands of colours `(2, 3)` it is `1 - v²`. -/
theorem coordinate_braidOperator_σ_three_two :
    coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1))) ![3, 2]) ![1, 0] ![1, 0] =
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T (-4) - T 4) ∧
      coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1))) ![2, 3]) ![1, 0] ![1, 0] =
        algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (1 - T 4) := by
  rw [σ_eq_mk_letter]
  simp only [coordinate_braidOperator_letter_pair]
  constructor <;> norm_num [-T_mul, bPlus, fPlus_three_two_one, fPlus_two_three_one_zero]

/-- **A value with a binomial coefficient that is not `1`.**  On strands of colours `(2, 3)` the
entry of `τ(σ)` from `e₁ ⊗ e₁` to `e₂ ⊗ e₀` is
`f₊(2, 3; 1, 1, 1) = -[2 choose 1] {1} = -(v + v⁻¹)(v - v⁻¹) = v⁻² - v²`. -/
theorem coordinate_braidOperator_σ_two_three_binomial :
    coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1))) ![2, 3]) ![1, 1] ![2, 0] =
      algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (T (-4) - T 4) := by
  rw [σ_eq_mk_letter]
  simp only [coordinate_braidOperator_letter_pair]
  norm_num [-T_mul, bPlus, fPlus_two_three_one_one]

/-- A strand of colour `1` carries the trivial module: the generator exchanges it with a strand
of colour `n`, mapping `e₀ ⊗ e_b` to `e_b ⊗ e₀`. -/
theorem coordinate_braidOperator_σ_one (n b : ℕ) (hb : b < n) :
    coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (2 - 1))) ![1, n]) ![0, b] ![b, 0] =
      1 := by
  rw [σ_eq_mk_letter, coordinate_braidOperator_letter_pair,
    if_pos ⟨⟨Nat.zero_lt_one, hb⟩, hb, Nat.zero_lt_one⟩]
  norm_num [-T_mul, bPlus, fPlus_at_zero]

/-! ### Three strands -/

/-- **The right factor of a product acts first.**  On three strands of colour `2` the entry of
`τ(σ₀ σ₁)` from `e₁ ⊗ e₀ ⊗ e₀` to `e₀ ⊗ e₁ ⊗ e₀` is `1`, and that of `τ(σ₁ σ₀)` is `1 - v²`. -/
theorem coordinate_braidOperator_σ_mul_σ :
    coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (3 - 1)) * Braid.BraidGroup.σ 1)
        ![2, 2, 2]) ![1, 0, 0] ![0, 1, 0] = 1 ∧
      coordinate (braidOperator (Braid.BraidGroup.σ (1 : Fin (3 - 1)) * Braid.BraidGroup.σ 0)
        ![2, 2, 2]) ![1, 0, 0] ![0, 1, 0] =
          algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹]) (1 - T 4) := by
  have h1 : (![1, 0, 0] : Fin 3 → ℕ) ∈ states ![2, 2, 2] :=
    triple_mem_states (by norm_num) (by norm_num) (by norm_num)
  have h2 : (![0, 1, 0] : Fin 3 → ℕ) ∈ states ![2, 2, 2] :=
    triple_mem_states (by norm_num) (by norm_num) (by norm_num)
  rw [σ_mul_σ_eq_mk, σ_mul_σ_eq_mk, coordinate_braidOperator_mk, coordinate_braidOperator_mk,
    colourAfter_triple_const, colourAfter_triple_const, if_pos ⟨h1, h2⟩, if_pos ⟨h1, h2⟩,
    tau_last_letter_first, tau_reversed_word, map_one]
  exact ⟨rfl, rfl⟩

/-- **The strands end in the order given by the inverse of the permutation of the braid.**  On
three strands of colours `(1, 1, 2)` the braid `σ₀ σ₁` carries the strand of colour `2` to the
first position: its operator maps `e₀ ⊗ e₀ ⊗ e₁` to `e₁ ⊗ e₀ ⊗ e₀` in `V(2) ⊗ V(1) ⊗ V(1)`. -/
theorem coordinate_braidOperator_σ_mul_σ_colours :
    coordinate (braidOperator (Braid.BraidGroup.σ (0 : Fin (3 - 1)) * Braid.BraidGroup.σ 1)
        ![1, 1, 2]) ![0, 0, 1] ![1, 0, 0] = 1 := by
  have h1 : (![0, 0, 1] : Fin 3 → ℕ) ∈ states ![1, 1, 2] :=
    triple_mem_states (by norm_num) (by norm_num) (by norm_num)
  have hc : colourAfter (m := 3) [(0, true), (1, true)] ![1, 1, 2] = ![2, 1, 1] := by
    funext k
    fin_cases k <;> rfl
  have hc' : colourAfter (m := 3) [(1, true)] ![1, 1, 2] = ![1, 2, 1] := by
    funext k
    fin_cases k <;> rfl
  have h2 : (![1, 0, 0] : Fin 3 → ℕ) ∈ states (colourAfter (m := 3) [(0, true), (1, true)]
      ![1, 1, 2]) := by
    rw [hc]
    exact triple_mem_states (by norm_num) (by norm_num) (by norm_num)
  rw [σ_mul_σ_eq_mk, coordinate_braidOperator_mk, if_pos ⟨h1, h2⟩, tau_pair_eq _ _ _ _ _ h1, hc',
    sum_states_triple]
  simp only [letterEntry_triple_left, letterEntry_triple_right, Finset.sum_range_succ,
    Finset.sum_range_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    if_true, zero_add]
  norm_num [-T_mul, bPlus, fPlus_at_zero]

/-! ### No strand -/

/-- On no strand the operator of the only braid is the identity of the field. -/
theorem coordinate_braidOperator_no_strand (n a b : Fin 0 → ℕ) :
    coordinate (braidOperator (1 : Braid.BraidGroup 0) n) a b = 1 := by
  rw [coordinate_braidOperator_one,
    if_pos ⟨mem_states_iff.2 fun j => j.elim0, Subsingleton.elim a b⟩]

end

end ColoredJones
