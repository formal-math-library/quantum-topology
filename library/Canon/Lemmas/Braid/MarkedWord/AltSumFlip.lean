/-
The change of sign of a letter without a mark in an alternating sum over a marked braid word.
-/
import Canon.Lemmas.Braid.MarkedWord.Realise

/-!
# Alternating sums and the change of sign of a letter

The alternating sums of a function of braid words over two marked words that differ in the sign
of one letter without a mark differ by the alternating sum over the word in which that letter
carries one more mark. Hence the change of sign does not change the alternating sum of a function
whose alternating sums over the words with one more mark vanish.
-/

namespace Braid

namespace MarkedWord

variable {n : ℕ}

/-- Every mark is carried by exactly one letter if and only if every mark is counted once among
the letters of the word. -/
private theorem isMarked_iff_countP {k : ℕ} (w : MarkedWord n k) :
    w.IsMarked ↔ ∀ j : Fin k, w.countP (fun l => decide (l.2 = Sum.inr j)) = 1 :=
  forall_congr' fun j => existsUnique_get_iff_countP (fun l => l.2 = Sum.inr j) w

/-- The letter of a word with `d` marks, as a letter of a word with `d + 1` marks. -/
private def castLetter {d : ℕ} (l : Fin (n - 1) × (Bool ⊕ Fin d)) :
    Fin (n - 1) × (Bool ⊕ Fin (d + 1)) :=
  (l.1, Sum.map id Fin.castSucc l.2)

/-- The word with `d + 1` marks obtained from two words with `d` marks by putting between them a
letter that carries the new mark. -/
private def insertMark {d : ℕ} (u v : MarkedWord n d) (i : Fin (n - 1)) : MarkedWord n (d + 1) :=
  u.map castLetter ++ [(i, Sum.inr (Fin.last d))] ++ v.map castLetter

/-- The braid words of the word with one more mark: the signs of the old marks are used in the two
parts, and the sign of the new mark is the sign of the new letter. -/
private theorem resolve_insertMark {d : ℕ} (u v : MarkedWord n d) (i : Fin (n - 1))
    (ε : Fin d → Bool) (e : Bool) :
    (insertMark u v i).resolve (Fin.snoc ε e) =
      (u ++ [(i, Sum.inl e)] ++ v : MarkedWord n d).resolve ε := by
  have h : ∀ l : Fin (n - 1) × (Bool ⊕ Fin d),
      (l.1, Sum.elim id (Fin.snoc (α := fun _ => Bool) ε e) (Sum.map id Fin.castSucc l.2)) =
        (l.1, Sum.elim id ε l.2) := by
    rintro ⟨a, x | j⟩ <;> simp
  simp [insertMark, resolve, castLetter, Function.comp_def, h]

/-- The number of marks with the sign `false` when the new mark has the sign `e`. -/
private theorem card_filter_snoc {d : ℕ} (ε : Fin d → Bool) (e : Bool) :
    (Finset.univ.filter fun j : Fin (d + 1) =>
        Fin.snoc (α := fun _ => Bool) ε e j = false).card =
      (Finset.univ.filter fun j : Fin d => ε j = false).card + if e = false then 1 else 0 := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp

/-- The alternating sum over the word in which a letter carries one more mark is the difference
of the alternating sums over the words in which this letter is a generator and the inverse of a
generator. -/
private theorem altSum_insertMark {A : Type*} [AddCommGroup A] {d : ℕ}
    (g : List (Fin (n - 1) × Bool) → A) (u v : MarkedWord n d) (i : Fin (n - 1)) :
    (insertMark u v i).altSum g =
      (u ++ [(i, Sum.inl true)] ++ v : MarkedWord n d).altSum g -
        (u ++ [(i, Sum.inl false)] ++ v : MarkedWord n d).altSum g := by
  unfold altSum
  rw [← Finset.sum_sub_distrib,
    ← Equiv.sum_comp (Fin.snocEquiv fun _ : Fin (d + 1) => Bool)
      (fun ε : Fin (d + 1) → Bool =>
        (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
          g ((insertMark u v i).resolve ε)),
    Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have hs : ∀ e : Bool, (Fin.snocEquiv fun _ : Fin (d + 1) => Bool) (e, ε) = Fin.snoc ε e :=
    fun _ => rfl
  rw [hs, hs, resolve_insertMark, resolve_insertMark, card_filter_snoc, card_filter_snoc]
  simp [pow_succ, sub_eq_add_neg]

/-- In the word with one more mark every mark is carried by exactly one letter. -/
private theorem isMarked_insertMark {d : ℕ} (u v : MarkedWord n d) (i : Fin (n - 1)) (b : Bool)
    (h : (u ++ [(i, Sum.inl b)] ++ v : MarkedWord n d).IsMarked) :
    (insertMark u v i).IsMarked := by
  rw [isMarked_iff_countP] at h ⊢
  intro j
  simp only [insertMark, List.countP_append, List.countP_map]
  induction j using Fin.lastCases with
  | last =>
    have h0 : ∀ w : MarkedWord n d,
        w.countP ((fun l : Fin (n - 1) × (Bool ⊕ Fin (d + 1)) =>
          decide (l.2 = Sum.inr (Fin.last d))) ∘ castLetter) = 0 := by
      intro w
      refine List.countP_eq_zero.2 fun l _ hl => ?_
      rcases l with ⟨a, x | j⟩
      · simp [castLetter] at hl
      · simp [castLetter, (Fin.castSucc_lt_last j).ne] at hl
    rw [h0, h0]
    simp
  | cast j =>
    have hj := h j
    simp only [List.countP_append] at hj
    have h1 : ∀ w : MarkedWord n d,
        w.countP ((fun l : Fin (n - 1) × (Bool ⊕ Fin (d + 1)) =>
          decide (l.2 = Sum.inr j.castSucc)) ∘ castLetter) =
          w.countP (fun l => decide (l.2 = Sum.inr j)) := by
      intro w
      refine List.countP_congr fun l _ => ?_
      rcases l with ⟨a, x | j'⟩
      · simp [castLetter]
      · simp [castLetter]
    rw [h1, h1]
    have h2 : ([((i, Sum.inr (Fin.last d)) : Fin (n - 1) × (Bool ⊕ Fin (d + 1)))]).countP
        (fun l => decide (l.2 = Sum.inr j.castSucc)) = 0 :=
      List.countP_eq_zero.2 (by simp [(Fin.castSucc_lt_last j).ne'])
    have h3 : ([((i, Sum.inl b) : Fin (n - 1) × (Bool ⊕ Fin d))]).countP
        (fun l => decide (l.2 = Sum.inr j)) = 0 :=
      List.countP_eq_zero.2 (by simp)
    omega

/-- The word with one more mark has the permutation of the strands of the words with `d`
marks. -/
private theorem perm_insertMark {d : ℕ} (u v : MarkedWord n d) (i : Fin (n - 1)) (b : Bool) :
    (insertMark u v i).perm = (u ++ [(i, Sum.inl b)] ++ v : MarkedWord n d).perm :=
  strandPerm_eq_of_map_fst_eq (by
    simp [insertMark, top, resolve, castLetter, Function.comp_def])

/-- The change of sign of a letter without a mark does not change the alternating sum of a
function whose alternating sums over the marked words with more marks vanish. -/
theorem altSum_eq_of_flip {A : Type*} [AddCommGroup A] (d : ℕ) (f : (Σ n, BraidGroup n) → A)
    (hvan : ∀ (n k : ℕ) (w : MarkedWord n k) (x₀ : Fin n), w.IsMarked →
      (∀ x, w.perm.SameCycle x₀ x) → d < k →
        w.altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) = 0)
    (u v : MarkedWord n d) (i : Fin (n - 1)) (b : Bool)
    (hx : IsKnotWord (⟨n, u ++ [(i, Sum.inl b)] ++ v⟩ : Σ n, MarkedWord n d)) :
    (u ++ [(i, Sum.inl b)] ++ v).altSum (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) =
      (u ++ [(i, Sum.inl !b)] ++ v).altSum
        (fun u => f ⟨n, BraidGroup.mk n (FreeGroup.mk u)⟩) := by
  obtain ⟨hm, k₀, hk₀⟩ := hx
  have h0 := hvan n (d + 1) (insertMark u v i) k₀ (isMarked_insertMark u v i b hm)
    (fun x => by rw [perm_insertMark u v i b]; exact hk₀ x) (Nat.lt_succ_self d)
  rw [altSum_insertMark, sub_eq_zero] at h0
  cases b
  · exact h0.symm
  · exact h0

end MarkedWord

end Braid
