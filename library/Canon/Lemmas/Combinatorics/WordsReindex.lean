import Canon.Lemmas.Combinatorics.WordsSwap
import Mathlib.Data.List.Permutation

/-!
# Descents, Eulerian coefficients and sums over arrangements under maps of the letters

Small facts on the notions of `Canon.Lemmas.Combinatorics.EulerianWords`: the symmetry of the
Eulerian coefficients, the behaviour of the number of descents of a word under increasing and
decreasing maps of the letters and under reversal, and the reindexing of sums over the
arrangements of a word along an injective map of the letters and along the first letter.
-/

namespace EulerianWords

variable {α β : Type*}

section order

variable [LinearOrder α] [LinearOrder β]

/-- The symmetry of the Eulerian coefficients. -/
theorem eul_symm {n d : ℕ} (h : d + 1 ≤ n) : eul n (n - 1 - d) = (-1) ^ (n - 1) * eul n d := by
  have hd : d ≤ n - 1 := by omega
  have h2 : (-1 : ℚ) ^ (n - 1 - d) = (-1) ^ (n - 1) * (-1) ^ d := by
    have h3 : (-1 : ℚ) ^ (n - 1) = (-1) ^ (n - 1 - d) * (-1) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hd]
    rw [h3, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  rw [eul, eul, Nat.choose_symm hd, h2, mul_div_assoc]

/-- A map that is increasing on the letters of a word keeps its descents. -/
theorem des_map_of_strictMonoOn (f : α → β) (w : List α)
    (hf : ∀ a ∈ w, ∀ b ∈ w, a < b → f a < f b) : des (w.map f) = des w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      have ih' := ih fun c hc d hd => hf c (List.mem_cons_of_mem a hc) d (List.mem_cons_of_mem a hd)
      simp only [List.map_cons] at ih' ⊢
      rw [des_cons_cons, des_cons_cons, ih']
      have ha : a ∈ a :: b :: w := List.mem_cons_self
      have hb : b ∈ a :: b :: w := List.mem_cons_of_mem a List.mem_cons_self
      have hiff : f b < f a ↔ b < a := by
        refine ⟨fun h => ?_, hf b hb a ha⟩
        by_contra hba
        rcases (not_lt.mp hba).lt_or_eq with hlt | heq
        · exact lt_asymm h (hf a ha b hb hlt)
        · exact lt_irrefl _ (heq ▸ h)
      simp only [hiff]

/-- A map that is decreasing on the letters of a word without repetitions exchanges descents and
ascents. -/
theorem des_map_of_strictAntiOn (f : α → β) (w : List α) (hw : w.Nodup)
    (hf : ∀ a ∈ w, ∀ b ∈ w, a < b → f b < f a) :
    des (w.map f) + des w = w.length - 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      have ih' := ih (List.nodup_cons.mp hw).2
        fun c hc d hd => hf c (List.mem_cons_of_mem a hc) d (List.mem_cons_of_mem a hd)
      have hab : a ≠ b := fun e => (List.nodup_cons.mp hw).1 (e ▸ List.mem_cons_self)
      have ha : a ∈ a :: b :: w := List.mem_cons_self
      have hb : b ∈ a :: b :: w := List.mem_cons_of_mem a List.mem_cons_self
      simp only [List.map_cons, List.length_cons] at ih' ⊢
      rw [des_cons_cons, des_cons_cons]
      rcases lt_or_gt_of_ne hab with h | h
      · rw [if_pos (hf a ha b hb h), if_neg (not_lt.mpr h.le)]
        omega
      · rw [if_neg (not_lt.mpr (hf b hb a ha h).le), if_pos h]
        omega

/-- Reversing a word and applying a decreasing map keeps the descents. -/
theorem des_reverse_map_of_strictAntiOn (f : α → β) (w : List α)
    (hf : ∀ a ∈ w, ∀ b ∈ w, a < b → f b < f a) : des (w.map f).reverse = des w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases w with
    | nil => rfl
    | cons b w =>
      have ih' := ih fun c hc d hd => hf c (List.mem_cons_of_mem a hc) d (List.mem_cons_of_mem a hd)
      have ha : a ∈ a :: b :: w := List.mem_cons_self
      have hb : b ∈ a :: b :: w := List.mem_cons_of_mem a List.mem_cons_self
      have e : ((a :: b :: w).map f).reverse = (w.map f).reverse ++ f b :: [f a] := by
        rw [List.map_cons, List.map_cons, List.reverse_cons, List.reverse_cons, List.append_assoc]
        rfl
      rw [e, des_append_cons, ← List.reverse_cons, ← List.map_cons, ih', des_cons_cons,
        des_cons_cons, des_singleton, add_zero, add_comm]
      have hiff : f a < f b ↔ b < a := by
        refine ⟨fun h => ?_, hf b hb a ha⟩
        by_contra hba
        rcases (not_lt.mp hba).lt_or_eq with hlt | heq
        · exact lt_asymm h (hf a ha b hb hlt)
        · exact lt_irrefl _ (heq ▸ h)
      simp only [hiff]

/-- A letter smaller than all the others in front of a word adds no descent. -/
theorem des_cons_of_forall_lt (a : α) (w : List α) (h : ∀ b ∈ w, a < b) :
    des (a :: w) = des w := by
  cases w with
  | nil => rfl
  | cons b w => rw [des_cons_cons, if_neg (not_lt.mpr (h b List.mem_cons_self).le), zero_add]

end order

variable [DecidableEq α] [DecidableEq β]

/-- The arrangements depend only on the letters. -/
theorem words_congr {ℓ ℓ' : List α} (h : ℓ.Perm ℓ') : words ℓ = words ℓ' := by
  ext W
  rw [mem_words, mem_words]
  exact ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

/-- The arrangements of the image of a word under a map of the letters are the images of its
arrangements. -/
theorem words_map (f : α → β) (ℓ : List α) :
    words (ℓ.map f) = (words ℓ).image (List.map f) := by
  rw [words, words, ← List.map_permutations]
  ext W
  simp

/-- A sum over the arrangements of the image of a word under an injective map of the letters. -/
theorem sum_words_map_all {M : Type*} [AddCommMonoid M] (f : α → β) (hf : Function.Injective f)
    (ℓ : List α) (F : List β → M) :
    ∑ W ∈ words (ℓ.map f), F W = ∑ W ∈ words ℓ, F (W.map f) := by
  rw [words_map, Finset.sum_image fun _ _ _ _ h => List.map_injective_iff.2 hf h]

/-- A sum over the arrangements, beginning with `f z`, of the image of a word under an injective
map of the letters. -/
theorem sum_words_map {M : Type*} [AddCommMonoid M] (f : α → β) (hf : Function.Injective f)
    (ℓ : List α) (z : α) (F : List β → M) :
    ∑ W ∈ (words (ℓ.map f)).filter (fun W => W.head? = some (f z)), F W =
      ∑ W ∈ (words ℓ).filter (fun W => W.head? = some z), F (W.map f) := by
  rw [words_map, Finset.filter_image,
    Finset.sum_image fun _ _ _ _ h => List.map_injective_iff.2 hf h]
  refine Finset.sum_congr (Finset.filter_congr fun W _ => ?_) fun _ _ => rfl
  cases W with
  | nil => simp
  | cons a W => simp [hf.eq_iff]

/-- A sum over the arrangements beginning with `z`, as a sum over the arrangements of the other
letters. -/
theorem sum_words_head_eq {M : Type*} [AddCommMonoid M] (ℓ : List α) {z : α} (hz : z ∈ ℓ)
    (F : List α → M) :
    ∑ W ∈ (words ℓ).filter (fun W => W.head? = some z), F W =
      ∑ W ∈ words (ℓ.erase z), F (z :: W) := by
  have himg : (words ℓ).filter (fun W => W.head? = some z) =
      (words (ℓ.erase z)).image (z :: ·) := by
    ext W
    simp only [Finset.mem_filter, mem_words, Finset.mem_image]
    constructor
    · rintro ⟨hW, hhead⟩
      obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hhead
      refine ⟨t, ?_, rfl⟩
      have := hW.erase z
      rwa [List.erase_cons_head] at this
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(ht.cons z).trans (List.perm_cons_erase hz).symm, rfl⟩
  rw [himg, Finset.sum_image fun _ _ _ _ h => List.tail_eq_of_cons_eq h]

end EulerianWords
