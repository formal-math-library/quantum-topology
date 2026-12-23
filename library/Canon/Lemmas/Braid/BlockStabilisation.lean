/-
A block of a braid word followed by a crossing with one bare strand.
-/
import Canon.Lemmas.Braid.BlockSum
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Braid.MarkovWord
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation

/-!
# A block and one bare strand

Let `w` be a braid word on `n` strands.  Placed on the first `n` of `n + 1` strands and followed
by a crossing of the last two strands, it is a stabilisation of `w`.  Placed on the last `n` of
`n + 1` strands and followed by a crossing of the first two strands, it is Markov equivalent to
`w`: conjugation by the Garside element flips the strands and turns the word into a
stabilisation of the flipped word, which is conjugate to `w`.  In both cases the closures are
those of `w`.

These are the two degenerate cases of the braid `(b₁ ⊗ b₂) σ` whose closure is a connected sum
of the closures of `b₁` and `b₂`: one of the two blocks is the trivial braid on one strand.

* `Braid.isStabilisation_shiftLetter_append`, `Braid.markovEquiv_shiftLetter_append`: the two
  statements for words.
* `Braid.isStabilisation_blockCrossing_nil_right`, `Braid.markovEquiv_blockCrossing_nil_left`,
  `Braid.isClosure_blockCrossing_nil_right_iff`, `Braid.isClosure_blockCrossing_nil_left_iff`:
  the same in the shape of the word `(w₁ ⊗ w₂) σ`.
-/

open scoped Manifold

namespace Braid

open BraidGroup

/-- The braid of a word with one letter is a generator or the inverse of a generator. -/
theorem BraidGroup.mk_mk_singleton {n : ℕ} (i : Fin (n - 1)) (b : Bool) :
    mk n (FreeGroup.mk [(i, b)]) = if b then σ i else (σ i)⁻¹ := by
  cases b
  · have h : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
    rw [h, map_inv, mk_of]
    rfl
  · exact mk_of i

/-- Conjugation by the Garside element flips the generators: `Δ⁻¹ * σ i * Δ = σ (n - 2 - i)`. -/
theorem inv_garside_mul_σ_mul_garside {n : ℕ} (i : Fin (n - 1)) :
    (garside n)⁻¹ * σ i * garside n = σ i.rev := by
  rw [mul_assoc, σ_mul_garside, inv_mul_cancel_left]

/-- **A word followed by a crossing with a bare last strand is a stabilisation.**  The braid on
`n + 1` strands of a word `w` on the first `n` strands followed by one letter that crosses the
last two strands is a stabilisation of the braid of `w`. -/
theorem isStabilisation_shiftLetter_append {n N : ℕ} (hN : N = n + 1)
    (w : List (Fin (n - 1) × Bool)) (i : Fin (N - 1)) (hi : i.val + 1 = n) (b : Bool) :
    IsStabilisation ⟨n, mk n (FreeGroup.mk w)⟩
      ⟨N, mk N (FreeGroup.mk (w.map (shiftLetter 0 (by omega)) ++ [(i, b)]))⟩ := by
  subst hN
  have h1 : w.map (shiftLetter 0 (by omega : 0 + n ≤ n + 1)) =
      w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2) :=
    List.map_congr_left fun a _ => Prod.ext (Fin.ext (Nat.zero_add _)) rfl
  have h2 : mk (n + 1) (FreeGroup.mk (w.map (shiftLetter 0 (by omega)) ++ [(i, b)])) =
      inclSucc n (mk n (FreeGroup.mk w)) * (if b then σ i else (σ i)⁻¹) := by
    rw [← FreeGroup.mul_mk, map_mul, mk_mk_singleton, inclSucc_mk_mk, h1]
  refine ⟨i, hi, ?_⟩
  cases b
  · exact Or.inr (by rw [h2]; rfl)
  · exact Or.inl (by rw [h2]; rfl)

/-- **A word preceded by a bare strand and followed by a crossing with it is Markov equivalent
to the word.**  The braid on `n + 1` strands of a word `w` on the last `n` strands followed by
one letter that crosses the first two strands is Markov equivalent to the braid of `w`:
conjugation by the Garside element turns it into a stabilisation of the conjugate of `w` by the
Garside element. -/
theorem markovEquiv_shiftLetter_append {n N : ℕ} (hN : N = n + 1)
    (w : List (Fin (n - 1) × Bool)) (i : Fin (N - 1)) (hi : i.val = 0) (b : Bool) :
    MarkovEquiv ⟨N, mk N (FreeGroup.mk (w.map (shiftLetter 1 (by omega)) ++ [(i, b)]))⟩
      ⟨n, mk n (FreeGroup.mk w)⟩ := by
  subst hN
  have hn : 1 ≤ n := by have := i.isLt; omega
  -- conjugation by the Garside elements carries the shift by one strand to the inclusion
  have hconj : ∀ x : FreeGroup (Fin (n - 1)),
      (garside (n + 1))⁻¹ * mk (n + 1) (FreeGroup.map
        (fun j : Fin (n - 1) => (⟨1 + j.val, by omega⟩ : Fin (n + 1 - 1))) x) * garside (n + 1) =
      inclSucc n ((garside n)⁻¹ * mk n x * garside n) := by
    have h : ((MulAut.conj (garside (n + 1))⁻¹).toMonoidHom.comp ((mk (n + 1)).comp
          (FreeGroup.map (fun j : Fin (n - 1) => (⟨1 + j.val, by omega⟩ : Fin (n + 1 - 1)))))) =
        (inclSucc n).comp ((MulAut.conj (garside n)⁻¹).toMonoidHom.comp (mk n)) := by
      refine FreeGroup.ext_hom _ _ fun j => ?_
      have hj := j.isLt
      simp only [MonoidHom.comp_apply, FreeGroup.map.of, mk_of, MulEquiv.coe_toMonoidHom,
        MulAut.conj_apply, inv_inv, inv_garside_mul_σ_mul_garside, inclSucc_σ]
      congr 1
      ext
      simp only [Fin.val_rev]
      omega
    intro x
    have := DFunLike.congr_fun h x
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      using this
  have h1 : mk (n + 1) (FreeGroup.mk (w.map (shiftLetter 1 (by omega)) ++ [(i, b)])) =
      mk (n + 1) (FreeGroup.map (fun j : Fin (n - 1) => (⟨1 + j.val, by omega⟩ : Fin (n + 1 - 1)))
        (FreeGroup.mk w)) * (if b then σ i else (σ i)⁻¹) := by
    rw [← FreeGroup.mul_mk, map_mul, mk_mk_singleton, FreeGroup.map.mk]
    rfl
  have h2 : (garside (n + 1))⁻¹ *
      mk (n + 1) (FreeGroup.mk (w.map (shiftLetter 1 (by omega)) ++ [(i, b)])) * garside (n + 1) =
      inclSucc n ((garside n)⁻¹ * mk n (FreeGroup.mk w) * garside n) *
        (if b then σ i.rev else (σ i.rev)⁻¹) := by
    rw [h1, ← hconj]
    cases b
    · simp only [Bool.false_eq_true, if_false, ← inv_garside_mul_σ_mul_garside]
      group
    · simp only [if_true, ← inv_garside_mul_σ_mul_garside]
      group
  have hrev : (i.rev : Fin (n + 1 - 1)).val + 1 = n := by
    rw [Fin.val_rev, hi]
    omega
  have hstab : IsStabilisation ⟨n, (garside n)⁻¹ * mk n (FreeGroup.mk w) * garside n⟩
      ⟨n + 1, (garside (n + 1))⁻¹ *
        mk (n + 1) (FreeGroup.mk (w.map (shiftLetter 1 (by omega)) ++ [(i, b)])) *
          garside (n + 1)⟩ := by
    refine ⟨i.rev, hrev, ?_⟩
    cases b
    · exact Or.inr (by rw [h2]; rfl)
    · exact Or.inl (by rw [h2]; rfl)
  exact (MarkovEquiv.conj (garside (n + 1)) _).trans
    ((MarkovEquiv.of_move (MarkovMove.of_isStabilisation_rev hstab)).trans
      (MarkovEquiv.conj (garside n) _).symm)

/-- **`(b₁ ⊗ 1) σ^{±1}` is a stabilisation of `b₁`.**  The braid of a word `w₁` on `k + 1`
strands, placed beside the empty word on one strand and followed by the crossing of the last
strand of the first block with the strand of the second, is a stabilisation of the braid of
`w₁`. -/
theorem isStabilisation_blockCrossing_nil_right {k : ℕ} (w₁ : List (Fin (k + 1 - 1) × Bool))
    (b : Bool) :
    IsStabilisation ⟨k + 1, mk (k + 1) (FreeGroup.mk w₁)⟩
      ⟨k + 1 + (0 + 1), mk (k + 1 + (0 + 1)) (FreeGroup.mk
        (w₁.map (shiftLetter 0 (by omega)) ++
          ([] : List (Fin (0 + 1 - 1) × Bool)).map (shiftLetter (k + 1) (by omega)) ++
          [((⟨k, by omega⟩ : Fin (k + 1 + (0 + 1) - 1)), b)]))⟩ := by
  rw [List.map_nil, List.append_nil]
  exact isStabilisation_shiftLetter_append (N := k + 1 + (0 + 1)) rfl w₁ ⟨k, by omega⟩ rfl b

/-- **`(1 ⊗ b₂) σ^{±1}` is Markov equivalent to `b₂`.**  The braid of the empty word on one
strand placed beside a word `w₂` on `l + 1` strands and followed by the crossing of the strand
of the first block with the first strand of the second is Markov equivalent to the braid of
`w₂`. -/
theorem markovEquiv_blockCrossing_nil_left {l : ℕ} (w₂ : List (Fin (l + 1 - 1) × Bool))
    (b : Bool) :
    MarkovEquiv ⟨0 + 1 + (l + 1), mk (0 + 1 + (l + 1)) (FreeGroup.mk
        (([] : List (Fin (0 + 1 - 1) × Bool)).map (shiftLetter 0 (by omega)) ++
          w₂.map (shiftLetter (0 + 1) (by omega)) ++
          [((⟨0, by omega⟩ : Fin (0 + 1 + (l + 1) - 1)), b)]))⟩
      ⟨l + 1, mk (l + 1) (FreeGroup.mk w₂)⟩ :=
  markovEquiv_shiftLetter_append (N := 0 + 1 + (l + 1)) (by omega) w₂ ⟨0, by omega⟩ rfl b

/-- The closures of `(b₁ ⊗ 1) σ^{±1}` are the closures of `b₁`. -/
theorem isClosure_blockCrossing_nil_right_iff {k : ℕ} (w₁ : List (Fin (k + 1 - 1) × Bool))
    (b : Bool) {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} :
    IsClosure (mk (k + 1 + (0 + 1)) (FreeGroup.mk
        (w₁.map (shiftLetter 0 (by omega)) ++
          ([] : List (Fin (0 + 1 - 1) × Bool)).map (shiftLetter (k + 1) (by omega)) ++
          [((⟨k, by omega⟩ : Fin (k + 1 + (0 + 1) - 1)), b)]))) L ↔
      IsClosure (mk (k + 1) (FreeGroup.mk w₁)) L :=
  isClosure_stabilisation_iff (isStabilisation_blockCrossing_nil_right w₁ b)

/-- The closures of `(1 ⊗ b₂) σ^{±1}` are the closures of `b₂`. -/
theorem isClosure_blockCrossing_nil_left_iff {l : ℕ} (w₂ : List (Fin (l + 1 - 1) × Bool))
    (b : Bool) {m : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m} :
    IsClosure (mk (0 + 1 + (l + 1)) (FreeGroup.mk
        (([] : List (Fin (0 + 1 - 1) × Bool)).map (shiftLetter 0 (by omega)) ++
          w₂.map (shiftLetter (0 + 1) (by omega)) ++
          [((⟨0, by omega⟩ : Fin (0 + 1 + (l + 1) - 1)), b)]))) L ↔
      IsClosure (mk (l + 1) (FreeGroup.mk w₂)) L :=
  (markovEquiv_blockCrossing_nil_left w₂ b).isClosure_iff

end Braid
