/-
Convex orders of the positive roots come from reduced words of the longest element.
-/
import Canon.Lemmas.RootSystem.LongestLength
import Canon.Lemmas.RootSystem.RootSum

/-!
# Convex orders of the positive roots

A total order of the positive roots is convex when a positive root that is the sum of two others
lies between them.  The roots `γ_r = s_{i_1} ⋯ s_{i_{r-1}} (α_{i_r})` of a reduced word of the
longest element are the positive roots in a convex order (`IsLongestWord.range_coe_wordRoot` and
`IsReducedWord.lt_and_lt_of_wordRoot_add_eq`).  Here the converse in Garoufalidis and Lê, Section
7.1.4, is proved: every convex order comes from exactly one such word.

The word is built letter by letter.  If the first `n` positive roots are the roots of the reduced
word `w`, then `w⁻¹` sends the next root to a positive root, and this root is simple: otherwise it
is the sum of two positive roots, and the images of the two under `w` contradict convexity.

## Main statements

* `Checks.ConvexOrder.exists_wordRoot_eq`: the positive roots that the inverse of a word makes
  negative are roots of the word.
* `Checks.ConvexOrder.existsUnique_isLongestWord`: every convex enumeration of the positive roots is
  that of exactly one longest reduced word.
-/

open Finsupp QuantumGroup QuantumGroup.CartanDatum

namespace Checks.ConvexOrder

variable {I : Type*} (C : CartanDatum I)

/-! ### The list of the roots of a word -/

/-- The roots of a word with one more letter in front. -/
theorem ofFn_wordRoot_cons (k : I) (u : List I) : List.ofFn (C.wordRoot (k :: u)) =
    single k 1 :: (List.ofFn (C.wordRoot u)).map (C.rootLatticeReflection k) := by
  rw [List.map_ofFn]
  exact List.ofFn_succ

/-- The roots of a word with one more letter at the end. -/
theorem ofFn_wordRoot_append_singleton (w : List I) (l : I) : List.ofFn (C.wordRoot (w ++ [l])) =
    List.ofFn (C.wordRoot w) ++ [C.wordProd w (single l 1)] := by
  induction w with
  | nil => exact ofFn_wordRoot_cons C l []
  | cons k u ih =>
    rw [List.cons_append, ofFn_wordRoot_cons, ih, ofFn_wordRoot_cons, List.map_append,
      List.cons_append]
    rfl

/-- The list of its roots determines a word. -/
theorem eq_of_ofFn_wordRoot_eq : ∀ {w w' : List I},
    List.ofFn (C.wordRoot w) = List.ofFn (C.wordRoot w') → w = w'
  | [], [], _ => rfl
  | [], k :: u, h => by simp at h
  | k :: u, [], h => by simp at h
  | k :: u, k' :: u', h => by
    rw [ofFn_wordRoot_cons, ofFn_wordRoot_cons, List.cons.injEq, single_left_inj one_ne_zero] at h
    obtain ⟨rfl, h⟩ := h
    rw [eq_of_ofFn_wordRoot_eq (List.map_injective_iff.mpr (Function.LeftInverse.injective
      (C.rootLatticeReflection_rootLatticeReflection k)) h)]

/-- A positive root that the inverse of a word sends to a negative one is a root of the word. -/
theorem exists_wordRoot_eq (w : List I) : ∀ (x : List I) (i : I), 0 ≤ C.wordProd x (single i 1) →
    C.wordProd w.reverse (C.wordProd x (single i 1)) ≤ 0 →
      C.wordProd x (single i 1) ∈ List.ofFn (C.wordRoot w) := by
  induction w with
  | nil => exact fun x i h0 h1 => absurd (le_antisymm h1 h0) (C.wordProd_single_ne_zero x i)
  | cons k u ih =>
    intro x i h0 h1
    rw [ofFn_wordRoot_cons, List.mem_cons]
    refine (C.wordProd_single_nonneg_or_nonpos (k :: x) i).elim (fun h => Or.inr ?_)
      fun h => Or.inl (C.wordProd_single_eq_single_of_nonneg_of_nonpos x i k h0 h)
    rw [List.reverse_cons, wordProd_append_singleton, AddMonoidHom.comp_apply] at h1
    exact List.mem_map.mpr
      ⟨_, ih (k :: x) i h h1, C.rootLatticeReflection_rootLatticeReflection k _⟩

/-! ### Roots that are not simple -/

variable [Fintype I] {C}

/-- A positive root of a datum of finite type that is not simple is the sum of a positive root and
of another root that is simple. -/
theorem exists_eq_add_single (hC : C.IsFiniteType) (x : List I) (i : I)
    (h0 : 0 ≤ C.wordProd x (single i 1)) (h1 : ∀ l, C.wordProd x (single i 1) ≠ single l 1) :
    ∃ (y : List I) (k l : I), 0 ≤ C.wordProd y (single k 1) ∧
      C.wordProd y (single k 1) ≠ single l 1 ∧
      C.wordProd x (single i 1) = C.wordProd y (single k 1) + single l 1 := by
  classical
  have hx : ⇑(C.wordProd x (single i 1)) ∈ C.roots :=
    C.mem_roots_iff_exists_wordProd.mpr ⟨x, i, rfl⟩
  generalize C.wordProd x (single i 1) = β at *
  have hpos : 0 < ∑ l, β l * ((C.d l : ℤ) * C.toWeight β l) := C.rootNorm_pos_of_mem_roots hx
  obtain ⟨l, -, hl⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : I => (0 : ℤ))
    (by simpa using hpos)
  have hl0 : 0 < β l := (h0 l).lt_of_ne fun h => by simp [← h] at hl
  have hform : 0 < C.form β (C.toWeight (single l 1 : I →₀ ℤ)) := by
    rw [C.form_toWeight_comm, single_eq_pi_single, form_single_left]
    exact (pos_iff_pos_of_mul_pos hl).mp hl0
  have hl' : ⇑(single l 1 : I →₀ ℤ) ∈ C.roots := C.mem_roots_iff_exists_wordProd.mpr ⟨[], l, rfl⟩
  obtain ⟨y, k, hy⟩ := C.mem_roots_iff_exists_wordProd.mp
    (hC.sub_mem_roots hx hl' hform fun h => h1 l (DFunLike.coe_injective h))
  rw [← Finsupp.coe_sub, DFunLike.coe_fn_eq] at hy
  refine ⟨y, k, l, (C.wordProd_single_nonneg_or_nonpos y k).resolve_right fun h => h1 l ?_,
    fun h => ?_, by rw [hy, sub_add_cancel]⟩
  · rw [hy, sub_nonpos] at h
    ext j
    have hj := h j
    have hj0 := h0 j
    obtain rfl | hne := eq_or_ne l j
    · simp only [single_eq_same] at hj ⊢
      omega
    · simp only [single_eq_of_ne' hne] at hj ⊢
      exact le_antisymm hj hj0
  · rw [h, eq_sub_iff_add_eq] at hy
    have h2 := hC.eq_one_or_neg_one_of_smul_single_mem_roots (c := 2) (i := l)
      (by rwa [← single_eq_pi_single, two_smul, ← Finsupp.coe_add, hy])
    omega

/-! ### Convex orders -/

variable {t : ℕ} {β : Fin t → I →₀ ℤ}

/-- Let the first `n` positive roots be the roots of a reduced word `w`.  Then `w` sends a positive
root to one of the later positive roots or to the negative of one of the first `n`. -/
theorem exists_eq_or_eq_neg (hrange : Set.range (fun r => ⇑(β r)) = C.positiveRoots) {w : List I}
    (hw : C.IsReducedWord w) {n : ℕ} (hn : List.ofFn (C.wordRoot w) = (List.ofFn β).take n)
    (z : List I) (j : I) (h0 : 0 ≤ C.wordProd z (single j 1)) :
    ∃ p : Fin t, n ≤ p ∧ β p = C.wordProd w (C.wordProd z (single j 1)) ∨
      p < n ∧ β p = -C.wordProd w (C.wordProd z (single j 1)) := by
  have hmem (x : List I) (i : I) (h : 0 ≤ C.wordProd x (single i 1)) :
      ∃ p, β p = C.wordProd x (single i 1) := by
    obtain ⟨p, hp⟩ := hrange.ge ⟨C.mem_roots_iff_exists_wordProd.mpr ⟨x, i, rfl⟩, h⟩
    exact ⟨p, DFunLike.coe_injective hp⟩
  have hroot : C.wordProd w (C.wordProd z (single j 1)) = C.wordProd (w ++ z) (single j 1) := by
    rw [wordProd_append]
    rfl
  rw [hroot]
  rcases C.wordProd_single_nonneg_or_nonpos (w ++ z) j with h | h
  · obtain ⟨p, hp⟩ := hmem _ _ h
    refine ⟨p, Or.inl ⟨not_lt.mp fun hlt => ?_, hp⟩⟩
    have h1 : β p ∈ List.ofFn (C.wordRoot w) := by
      rw [hn, List.mem_take_iff_getElem]
      exact ⟨p, by simp [hlt], by simp⟩
    obtain ⟨r, hr⟩ := List.mem_ofFn.mp h1
    have h2 := IsReducedWord.wordProd_reverse_take_wordRoot_nonpos C hw r r.2
    rw [List.take_length, hr, hp, ← hroot, wordProd_reverse_apply] at h2
    exact C.wordProd_single_ne_zero z j (le_antisymm h2 h0)
  · have h1 : -C.wordProd (w ++ z) (single j 1) = C.wordProd (w ++ z ++ [j]) (single j 1) := by
      rw [wordProd_append_singleton, AddMonoidHom.comp_apply, rootLatticeReflection_single_self,
        single_neg, map_neg]
    have h2 : 0 ≤ C.wordProd (w ++ z ++ [j]) (single j 1) := h1 ▸ neg_nonneg.mpr h
    have h3 := exists_wordRoot_eq C w _ _ h2 (by
      rw [← h1, map_neg, ← hroot, wordProd_reverse_apply]
      exact neg_nonpos.mpr h0)
    rw [hn, List.mem_take_iff_getElem] at h3
    obtain ⟨p, hp, hp'⟩ := h3
    rw [List.length_ofFn, lt_min_iff] at hp
    exact ⟨⟨p, hp.2⟩, Or.inr ⟨hp.1, by rw [h1, ← hp', List.getElem_ofFn]⟩⟩

/-- Let the first `n` positive roots of a convex order be the roots of a reduced word `w`.  Then `w`
sends a simple root to the next positive root. -/
theorem exists_wordProd_single_eq (hC : C.IsFiniteType) (hβ : Function.Injective β)
    (hrange : Set.range (fun r => ⇑(β r)) = C.positiveRoots)
    (hconv : ∀ r s m, r < s → β r + β s = β m → r < m ∧ m < s) {w : List I}
    (hw : C.IsReducedWord w) {n : Fin t} (hn : List.ofFn (C.wordRoot w) = (List.ofFn β).take n) :
    ∃ l, C.wordProd w (single l 1) = β n := by
  have hpos (r : Fin t) : 0 ≤ β r := (hrange.le (Set.mem_range_self r)).2
  obtain ⟨x, i, hx⟩ := C.mem_roots_iff_exists_wordProd.mp (hrange.le (Set.mem_range_self n)).1
  replace hx := DFunLike.coe_injective hx
  have hv : C.wordProd (w.reverse ++ x) (single i 1) = C.wordProd w.reverse (β n) := by
    rw [← hx, wordProd_append]
    rfl
  have hv0 : 0 ≤ C.wordProd (w.reverse ++ x) (single i 1) := by
    refine (C.wordProd_single_nonneg_or_nonpos _ i).resolve_right fun h => ?_
    have h1 := exists_wordRoot_eq C w x i (hx ▸ hpos n) (by rwa [hx, ← hv])
    rw [hn, List.mem_take_iff_getElem] at h1
    obtain ⟨p, hp, hp'⟩ := h1
    rw [List.getElem_ofFn, hx] at hp'
    have := Fin.val_eq_of_eq (hβ hp')
    simp only at this
    omega
  by_contra! hl
  obtain ⟨y, k, l, hy0, hyl, hsum⟩ := exists_eq_add_single hC _ i hv0 fun l h =>
    hl l (by rw [← h, hv, wordProd_apply_reverse])
  replace hsum := congrArg (C.wordProd w) hsum
  rw [hv, wordProd_apply_reverse, map_add] at hsum
  obtain ⟨p, hp⟩ := exists_eq_or_eq_neg hrange hw hn y k hy0
  obtain ⟨q, hq⟩ := exists_eq_or_eq_neg hrange hw hn [] l (single_nonneg.mpr zero_le_one)
  rw [wordProd_nil, AddMonoidHom.id_apply] at hq
  rcases hp with ⟨hp, hp'⟩ | ⟨hp, hp'⟩ <;> rcases hq with ⟨hq, hq'⟩ | ⟨hq, hq'⟩
  · rw [← hp', ← hq'] at hsum
    have hpq : p ≠ q := fun h => hyl (C.wordProd_injective w (by rw [← hp', ← hq', h]))
    rcases hpq.lt_or_gt with h | h
    · exact hp.not_gt (hconv p q n h hsum.symm).1
    · exact hq.not_gt (hconv q p n h (by rw [add_comm, hsum])).1
  · exact hp.not_gt (hconv q n p hq (by rw [hsum, hp', hq']; abel)).2
  · exact hq.not_gt (hconv p n q hp (by rw [hsum, hp', hq']; abel)).2
  · have h : β n = -(β p + β q) := by rw [hsum, hp', hq']; abel
    have h1 : β n = 0 :=
      le_antisymm (h ▸ neg_nonpos.mpr (add_nonneg (hpos p) (hpos q))) (hpos n)
    exact C.wordProd_single_ne_zero x i (hx.trans h1)

/-- **Convex orders come from reduced words.**  Every enumeration of the positive roots in a convex
order is the list of the roots of exactly one longest reduced word. -/
theorem existsUnique_isLongestWord (hC : C.IsFiniteType) (hβ : Function.Injective β)
    (hrange : Set.range (fun r => ⇑(β r)) = C.positiveRoots)
    (hconv : ∀ r s m, r < s → β r + β s = β m → r < m ∧ m < s) :
    ∃! w : List I, C.IsLongestWord w ∧ List.ofFn (C.wordRoot w) = List.ofFn β := by
  have key (n : ℕ) (hnt : n ≤ t) :
      ∃ w, C.IsReducedWord w ∧ List.ofFn (C.wordRoot w) = (List.ofFn β).take n := by
    induction n with
    | zero => exact ⟨[], C.isReducedWord_nil, by simp⟩
    | succ n ih =>
      obtain ⟨w, hw, hn⟩ := ih (Nat.le_of_succ_le hnt)
      have hlt : n < t := hnt
      obtain ⟨l, hl⟩ := exists_wordProd_single_eq hC hβ hrange hconv hw (n := ⟨n, hlt⟩) hn
      refine ⟨w ++ [l], IsReducedWord.append_singleton C hw l
        (hl ▸ (hrange.le (Set.mem_range_self _)).2), ?_⟩
      rw [ofFn_wordRoot_append_singleton, hn, hl, List.take_add_one, List.getElem?_ofFn,
        dif_pos hlt]
      rfl
  obtain ⟨w, hw, h⟩ := key t le_rfl
  rw [List.take_of_length_le List.length_ofFn.le] at h
  refine ⟨w, ⟨C.isLongestWord_iff_length_eq_encard_positiveRoots.mpr ⟨hw, ?_⟩, h⟩,
    fun w' hw' => eq_of_ofFn_wordRoot_eq C (hw'.2.trans h.symm)⟩
  have hlen : w.length = t := by simpa using congrArg List.length h
  have hinj : Function.Injective fun r => (⇑(β r) : I → ℤ) := DFunLike.coe_injective.comp hβ
  rw [← hrange, ← Set.image_univ, hinj.encard_image, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, hlen]

end Checks.ConvexOrder
