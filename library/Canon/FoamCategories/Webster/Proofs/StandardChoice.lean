/-
The choices of strands that stay right of the last red strand.
-/
import Canon.FoamCategories.Webster.Proofs.StandardSpan
import Canon.Lemmas.FloerLinks.Webster.StandardSplit
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.CycleDegree

/-!
# Choices of strands at the last red strand

The black strands right of the last red strand of a triple split into those that stay there and
those that cross it; each split gives one word of crossings, of a known degree, with a known row
on top. These are all the cut words that survive between two vertical strands, and the sum over
the splittings of a word into blocks factors over them.

## Main statements

* `FloerLinks.Webster.splitSum_cut`: the factorisation of the splitting sum.
* `FloerLinks.Webster.CutSetting.exists_row_of_mem_cutChoices`: the row and the degree.
* `FloerLinks.Webster.CutSetting.e_mul_mem_choiceSpan`: the spanning by the choices.
-/

noncomputable section

namespace FloerLinks.Webster

open Canon Canon.Stendhal Canon.IsCrossingFamily
open LaurentPolynomial (T)

universe u v

variable {I : Type u}

/-- A split of the strands behind a red strand: those that stay, those that cross it, the degree
and the word of crossings. -/
structure CutChoice (I : Type u) (A : Type v) : Type (max u v) where
  /-- The strands that stay. -/
  sel : List I
  /-- The strands that cross. -/
  unsel : List I
  /-- The degree of the word. -/
  deg : ℤ
  /-- The word of crossings. -/
  word : A

/-- The choices for the black strands `bs`, newest first, behind a red strand in position `P₀`
of weight `μ`. -/
def cutChoices (d : I → ℤ) (a : I → I → ℤ) (μ : I → ℤ) {A : Type v} [Monoid A]
    (word : ℕ → ℕ → A) (P₀ : ℕ) : List I → List (CutChoice I A)
  | [] => [⟨[], [], 0, 1⟩]
  | b :: r => (cutChoices d a μ word P₀ r).flatMap fun c =>
      [⟨c.sel ++ [b], c.unsel, c.deg, c.word⟩,
        ⟨c.sel, c.unsel ++ [b], d b * blockWeight a μ c.sel b + c.deg,
          word (P₀ + c.unsel.length) (c.sel.length + 1) * c.word⟩]

/-- A choice splits the strands. -/
lemma perm_of_mem_cutChoices {d : I → ℤ} {a : I → I → ℤ} {μ : I → ℤ} {A : Type v} [Monoid A]
    {word : ℕ → ℕ → A} {P₀ : ℕ} : ∀ {bs : List I}, ∀ c ∈ cutChoices d a μ word P₀ bs,
      (c.sel ++ c.unsel).Perm bs
  | [], c, hc => by simp [cutChoices] at hc; subst hc; rfl
  | b :: r, c, hc => by
    obtain ⟨c', hc', h⟩ := List.mem_flatMap.1 hc
    have ih := perm_of_mem_cutChoices c' hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · rw [List.append_assoc, List.singleton_append]
      exact List.perm_middle.trans (ih.cons b)
    · rw [← List.append_assoc]
      exact (List.perm_append_singleton b _).trans (ih.cons b)

/-- The numbers of strands of a choice. -/
lemma length_of_mem_cutChoices {d : I → ℤ} {a : I → I → ℤ} {μ : I → ℤ} {A : Type v} [Monoid A]
    {word : ℕ → ℕ → A} {P₀ : ℕ} {bs : List I} {c : CutChoice I A}
    (hc : c ∈ cutChoices d a μ word P₀ bs) : c.sel.length + c.unsel.length = bs.length := by
  simpa using (perm_of_mem_cutChoices c hc).length_eq

/-- The splitting sum factors over the choices at the last red strand. -/
theorem splitSum_cut [DecidableEq I] {d : I → ℤ} {a : I → I → ℤ} {L : ℕ → I → ℤ} {A : Type v}
    [Monoid A] {word : ℕ → ℕ → A} {P₀ : ℕ} (z₁ : List (Option I)) :
    ∀ (bs : List I) (F : List (List I) → LaurentPolynomial ℤ),
      splitSum d a L (z₁ ++ none :: bs.reverse.map some) F =
        ((cutChoices d a (L (z₁.countP Option.isNone)) word P₀ bs).map fun c =>
          T c.deg * splitSum d a L (z₁ ++ c.unsel.map some) fun X => F (c.sel :: X)).sum
  | [], F => by
    rw [List.reverse_nil, List.map_nil, splitSum_append_singleton]
    simp [cutChoices, splitStep]
    rfl
  | b :: r, F => by
    rw [show z₁ ++ none :: (b :: r).reverse.map some =
        (z₁ ++ none :: r.reverse.map some) ++ [some b] by simp,
      splitSum_append_singleton,
      show splitStep d a L (some b) F = addBlack d a L b F from rfl,
      splitSum_cut (word := word) (P₀ := P₀) z₁ r (addBlack d a L b F), cutChoices,
      List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    simp only [Function.comp_def]
    refine congrArg List.sum (List.map_congr_left fun c _ => ?_)
    rw [splitSum_congr (z₁ ++ c.unsel.map some) (G := (fun X => F ((c.sel ++ [b]) :: X)) +
      (T (d b * blockWeight a (L (z₁.countP Option.isNone)) c.sel b) : LaurentPolynomial ℤ) •
        addBlack d a L b fun X => F (c.sel :: X))
      fun X hX _ => ?_, map_add, map_smul, smul_eq_mul]
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add,
        List.map_append, ← List.append_assoc, splitSum_append_singleton, LaurentPolynomial.T_add]
      rw [show splitStep d a L (some b) = addBlack d a L b from rfl]
      ring
    · have hX' : X.length = z₁.countP Option.isNone := by
        rw [hX, List.countP_append, List.countP_map]
        simp
      show addBlack d a L b F (c.sel :: X) = _
      rw [addBlack_cons, hX', Pi.add_apply, Pi.smul_apply, smul_eq_mul]

namespace CutSetting

variable {k : Type v} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {m : ℕ} {ν : I →₀ ℕ}
  (S : CutSetting k A (Triple ν m))

/-- The setting reads rows as triples. -/
structure IsOfTriples : Prop where
  size_eq : S.size = KLR.size ν + m
  red_iff : ∀ w i, S.red w i ↔ w.1[i]? = some none
  swap_eq : ∀ w a, S.swap w a = w.swap a
  span_eq_top : strandSpan S.dots S.τ S.size = ⊤

/-- The setting has the degrees of diagrams. -/
structure IsGraded (D : CartanDatum I) (lam : Fin m → I → ℕ) (Deg : ℤ → Submodule k A) : Prop where
  e_mem : ∀ w, S.e w ∈ Deg 0
  tau_mem : ∀ a w, S.τ a * S.e w ∈ Deg (crossingDegree D lam w.1 a)
  mul_mem : ∀ {i j a b}, a ∈ Deg i → b ∈ Deg j → a * b ∈ Deg (i + j)

variable {S}

lemma IsOfTriples.op (h : S.IsOfTriples) : S.op.IsOfTriples where
  size_eq := h.size_eq
  red_iff := h.red_iff
  swap_eq := h.swap_eq
  span_eq_top := by
    rw [eq_top_iff]
    rintro p -
    obtain ⟨p, rfl⟩ := MulOpposite.op_surjective p
    have hp : p ∈ strandSpan S.dots S.τ S.size := by rw [h.span_eq_top]; trivial
    induction hp using Algebra.adjoin_induction with
    | mem p hp =>
      rcases hp with hp | ⟨j, hj, rfl⟩
      · exact le_strandSpan _ (CutSetting.op.mem_op_dots S hp)
      · exact mem_strandSpan hj
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add p q _ _ hp hq => rw [MulOpposite.op_add]; exact add_mem hp hq
    | mul p q _ _ hp hq => rw [MulOpposite.op_mul]; exact mul_mem hq hp

/-- The row on top of a word that takes the strand `p` left across the strands `B`. -/
lemma IsOfTriples.exists_upWord_mul_e (h : S.IsOfTriples) :
    ∀ (B : List (Option I)) (s : ℕ) (z : Triple ν m) (A C : List (Option I)) (p : Option I),
      z.1 = A ++ B ++ p :: C → A.length = s →
        ∃ t : Triple ν m, t.1 = A ++ p :: B ++ C ∧
          S.upWord s B.length * S.e z = S.e t * S.upWord s B.length
  | [], s, z, A, C, p, hz, _ => ⟨z, by simpa using hz, by simp [upWord_zero]⟩
  | b :: B, s, z, A, C, p, hz, hs => by
    obtain ⟨t, ht, he⟩ := h.exists_upWord_mul_e B (s + 1) z (A ++ [b]) C p (by simpa using hz)
      (by simp [hs])
    refine ⟨t.swap s, ?_, ?_⟩
    · rw [Triple.swap_val_append (l₁ := A) (p := b) (q := p) (l₂ := B ++ C) (by simpa using ht)
        hs.symm]
      simp
    · rw [List.length_cons, upWord_succ_left, mul_assoc, he, ← mul_assoc, S.tau_mul_e, h.swap_eq,
        mul_assoc]

variable {D : CartanDatum I} {lam : Fin m → I → ℕ} {Deg : ℤ → Submodule k A}

/-- The degree of a black strand crossing a block of black strands. -/
lemma IsGraded.upWord_black_mem (hG : S.IsGraded D lam Deg) (h : S.IsOfTriples) :
    ∀ (B : List I) (s : ℕ) (z : Triple ν m) (A C : List (Option I)) (b : I),
      z.1 = A ++ B.map some ++ some b :: C → A.length = s →
        S.upWord s B.length * S.e z ∈ Deg (-(B.map fun c => D.dot c b).sum)
  | [], s, z, A, C, b, _, _ => by simpa [upWord_zero] using hG.e_mem z
  | c :: B, s, z, A, C, b, hz, hs => by
    have ih := hG.upWord_black_mem h B (s + 1) z (A ++ [some c]) C b (by simpa using hz)
      (by simp [hs])
    obtain ⟨t, ht, he⟩ := h.exists_upWord_mul_e (B.map some) (s + 1) z (A ++ [some c]) C (some b)
      (by simpa using hz) (by simp [hs])
    rw [List.length_map] at he
    have h1 := hG.mul_mem (hG.tau_mem s t) ih
    rw [he, mul_assoc, ← mul_assoc (S.e t), S.e_mul_self, ← he, ← mul_assoc,
      ← upWord_succ_left] at h1
    have hcr : crossingDegree D lam t.1 s = -D.dot c b := by
      simp [crossingDegree, ht, ← hs]
    rw [hcr] at h1
    simpa [add_comm] using h1

/-- The row and the degree of a choice. -/
theorem exists_row_of_mem_cutChoices (hG : S.IsGraded D lam Deg) (h : S.IsOfTriples)
    {z₁ : List (Option I)} {μ : I → ℤ} (hμ : ∀ i, μ i = (redValue lam (redCount z₁) i : ℤ)) :
    ∀ (bs : List I) (z : Triple ν m) (rest : List (Option I)),
      z.1 = z₁ ++ none :: bs.reverse.map some ++ rest →
      ∀ c ∈ cutChoices (fun i => (D.d i : ℤ)) D.a μ S.upWord z₁.length bs,
        ∃ t : Triple ν m, t.1 = z₁ ++ c.unsel.map some ++ none :: c.sel.map some ++ rest ∧
          c.word * S.e z = S.e t * c.word ∧ c.word * S.e z ∈ Deg c.deg
  | [], z, rest, hz, c, hc => by
    simp only [cutChoices, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    exact ⟨z, by simpa using hz, by simp, by simpa using hG.e_mem z⟩
  | b :: r, z, rest, hz, c, hc => by
    obtain ⟨c, hc', hmem⟩ := List.mem_flatMap.1 hc
    obtain ⟨t, ht, he, hdeg⟩ := exists_row_of_mem_cutChoices hG h hμ r z (some b :: rest)
      (by simpa using hz) c hc'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact ⟨t, by simpa using ht, he, hdeg⟩
    · have hlen : c.sel.length + 1 = (none :: c.sel.map some : List (Option I)).length := by simp
      obtain ⟨t', ht', he'⟩ := h.exists_upWord_mul_e (none :: c.sel.map some)
        (z₁.length + c.unsel.length) t (z₁ ++ c.unsel.map some) rest (some b)
        (by simpa using ht) (by simp)
      rw [← hlen] at he'
      refine ⟨t', by simpa using ht', by rw [mul_assoc, he, ← mul_assoc, he', mul_assoc], ?_⟩
      have hblack := hG.upWord_black_mem h c.sel (z₁.length + c.unsel.length + 1) t
        (z₁ ++ c.unsel.map some ++ [none]) rest b (by simpa using ht) (by simp; omega)
      obtain ⟨t₀, ht₀, he₀⟩ := h.exists_upWord_mul_e (c.sel.map some)
        (z₁.length + c.unsel.length + 1) t (z₁ ++ c.unsel.map some ++ [none]) rest (some b)
        (by simpa using ht) (by simp; omega)
      rw [List.length_map] at he₀
      have hfirst := hG.mul_mem (hG.tau_mem (z₁.length + c.unsel.length) t₀) hblack
      rw [he₀, mul_assoc, ← mul_assoc (S.e t₀), S.e_mul_self, ← he₀, ← mul_assoc,
        ← upWord_succ_left] at hfirst
      have hmul := hG.mul_mem hfirst hdeg
      rw [mul_assoc, ← mul_assoc (S.e t), ← he, mul_assoc, S.e_mul_self, ← mul_assoc] at hmul
      show S.upWord _ _ * c.word * S.e z ∈ _
      have hred : crossingDegree D lam t₀.1 (z₁.length + c.unsel.length) =
          (D.d b : ℤ) * μ b := by
        rw [hμ, ht₀]
        have htake : redCount (z₁ ++ c.unsel.map some) = redCount z₁ := by
          rw [redCount_eq_redStrands, redCount_eq_redStrands,
            QuantumGroup.HighestWeightTensor.redStrands,
            QuantumGroup.HighestWeightTensor.redStrands, List.countP_append, List.countP_map]
          simp
        have key : ∀ (X C : List (Option I)),
            crossingDegree D lam (X ++ none :: some b :: C) X.length =
              (D.d b : ℤ) * redValue lam (redCount X) b := fun X C => by
          simp [crossingDegree]
        have := key (z₁ ++ c.unsel.map some) (c.sel.map some ++ rest)
        rw [htake, List.length_append, List.length_map] at this
        rw [← this]
        simp
      rw [hred] at hmul
      convert hmul using 2
      simp only [blockWeight, mul_sub]
      have hdot : (c.sel.map fun i => D.dot i b).sum = (D.d b : ℤ) * (c.sel.map (D.a b)).sum := by
        induction c.sel with
        | nil => simp
        | cons i s ih =>
          rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih, CartanDatum.dot_comm,
            CartanDatum.dot]
          ring
      rw [hdot]
      ring

/-- A row under a word of crossings with the same red strands right of it. -/
lemma exists_upWord_mul_e_red (a : ℕ) : ∀ (d : ℕ) (w : Triple ν m), a + d < S.size →
    ∃ w', S.upWord a d * S.e w = S.e w' * S.upWord a d ∧
      ∀ i, a + d < i → (S.red w' i ↔ S.red w i)
  | 0, w, _ => ⟨w, by simp [upWord_zero], fun _ _ => Iff.rfl⟩
  | d + 1, w, h => by
    obtain ⟨w', hw, hr⟩ := exists_upWord_mul_e_red a d (S.swap w (a + d)) (by omega)
    refine ⟨w', by rw [upWord_succ, mul_assoc, S.tau_mul_e, ← mul_assoc, hw, mul_assoc],
      fun i hi => ?_⟩
    rw [hr i (by omega), S.red_swap _ _ _ (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]

/-- A row under a cut word with the same red strands right of it. -/
lemma exists_cutWords_mul_e : ∀ (n r : ℕ), n ≤ S.size → ∀ θ ∈ S.cutWords n r,
    ∀ w : Triple ν m, ∃ w', θ * S.e w = S.e w' * θ ∧ ∀ i, n ≤ i → (S.red w' i ↔ S.red w i)
  | 0, _, _, θ, hθ, _ => absurd hθ (Set.notMem_empty θ)
  | n + 1, r, hn, θ, hθ, w => by
    rcases hθ with ⟨-, rfl⟩ | ⟨-, h⟩ | ⟨s, θ', -, hs, h, rfl⟩
    · exact ⟨w, by simp, fun _ _ => Iff.rfl⟩
    · obtain ⟨w', hw, hr⟩ := exists_cutWords_mul_e n r (by omega) θ h w
      exact ⟨w', hw, fun i hi => hr i (by omega)⟩
    · obtain ⟨w', hw, hr⟩ := exists_cutWords_mul_e n s (by omega) θ' h w
      obtain ⟨w'', hw', hr'⟩ := exists_upWord_mul_e_red s (n - s) w' (S := S) (by omega)
      exact ⟨w'', by rw [mul_assoc, hw, ← mul_assoc, hw', mul_assoc], fun i hi =>
        (hr' i (by omega)).trans (hr i (by omega))⟩

/-- The cut words that survive between two rows are choices. -/
theorem eq_zero_or_mem_cutChoices (h : S.IsOfTriples) {d : I → ℤ} {a : I → I → ℤ}
    (μ : List (Option I) → I → ℤ) : ∀ (n r : ℕ), n ≤ S.size → ∀ θ ∈ S.cutWords n r,
      ∀ t z : Triple ν m, S.IsCut t n r →
        S.e t * θ * S.e z = 0 ∨ ∃ z₁ bs, z.1.take n = z₁ ++ none :: bs.reverse.map some ∧
          ∃ c ∈ cutChoices d a (μ z₁) S.upWord z₁.length bs,
            c.word = θ ∧ r = z₁.length + c.unsel.length
  | 0, _, _, θ, hθ => absurd hθ (Set.notMem_empty θ)
  | n + 1, r, hn, θ, hθ => by
    intro t z ht
    have hlt : n < z.1.length := by rw [z.length_eq, ← h.size_eq]; omega
    have htake : z.1.take (n + 1) = z.1.take n ++ [z.1[n]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]
      rfl
    have hzero : ∀ (y : A) (u z' : Triple ν m), u ≠ z' → S.e u * (S.e z' * y) = 0 := fun y u z' hu =>
      by rw [← mul_assoc, S.e_mul_of_ne u z' hu, zero_mul]
    rcases hθ with ⟨rfl, rfl⟩ | ⟨hr, hθ⟩ | ⟨s, θ', rfl, hs, hθ, rfl⟩
    · by_cases htz : t = z
      · subst htz
        refine .inr ⟨t.1.take r, [], ?_, _, by rw [cutChoices]; exact List.mem_singleton_self _,
          rfl, ?_⟩
        · have hh := (h.red_iff t r).1 ht.1
          obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.1 hh
          rw [htake, he]
          simp
        · rw [List.length_take, min_eq_left hlt.le, List.length_nil, Nat.add_zero]
      · exact .inl (by rw [mul_one, S.e_mul_of_ne t z htz])
    · rcases hz : z.1[n] with _ | b
      · refine .inl ?_
        obtain ⟨z', hz', hred⟩ := exists_cutWords_mul_e n r (by omega) θ hθ z
        rw [mul_assoc, hz', hzero]
        rintro rfl
        refine ht.2 n hr (Nat.lt_succ_self n) ((hred n le_rfl).2 ((h.red_iff z n).2 ?_))
        rw [List.getElem?_eq_getElem hlt, hz]
      · rcases eq_zero_or_mem_cutChoices h μ n r (by omega) θ hθ t z
          ⟨ht.1, fun i h1 h2 => ht.2 i h1 (by omega)⟩ with h0 | ⟨z₁, bs, hz₁, c, hc, hcθ, hcr⟩
        · exact .inl h0
        · refine .inr ⟨z₁, b :: bs, by rw [htake, hz₁, hz]; simp, _,
            List.mem_flatMap.2 ⟨c, hc, List.mem_cons_self⟩, hcθ, hcr⟩
    · have ht0 : S.IsCut (S.move t s (n - s)) n s := by
        refine ⟨?_, fun i hi hi' => ?_⟩
        · rw [S.red_move t s _ _ (by omega), if_neg (by omega), if_pos (by omega)]
          exact ht.1
        · rw [S.red_move t s _ _ (by omega), if_neg (by omega), if_pos (by omega)]
          exact ht.2 _ (by omega) (by omega)
      have hmove : S.e t * (S.upWord s (n - s) * θ') * S.e z =
          S.upWord s (n - s) * (S.e (S.move t s (n - s)) * θ' * S.e z) := by
        rw [← mul_assoc (S.e t), S.e_mul_upWord]
        simp only [mul_assoc]
      rcases hz : z.1[n] with _ | b
      · refine .inl ?_
        obtain ⟨z', hz', hred⟩ := exists_cutWords_mul_e n s (by omega) θ' hθ z
        by_cases htz : S.move t s (n - s) = z'
        · have hts : S.red t s := by
            have := (S.red_move t s (n - s) n (by omega)).1 (by
              rw [htz]
              exact (hred n le_rfl).2 ((h.red_iff z n).2 (by rw [List.getElem?_eq_getElem hlt, hz])))
            rwa [if_pos (by omega)] at this
          rw [show n - s = (n - s - 1) + 1 by omega, upWord_succ_left, ← mul_assoc (S.e t),
            ← mul_assoc (S.e t), S.tau_red t s (by omega) hts ht.1]
          simp
        · rw [hmove, mul_assoc (S.e _), hz', hzero _ _ _ htz, mul_zero]
      · rcases eq_zero_or_mem_cutChoices h μ n s (by omega) θ' hθ _ z ht0 with
          h0 | ⟨z₁, bs, hz₁, c, hc, hcθ, hcr⟩
        · exact .inl (by rw [hmove, h0, mul_zero])
        · refine .inr ⟨z₁, b :: bs, by rw [htake, hz₁, hz]; simp, _, List.mem_flatMap.2
            ⟨c, hc, List.mem_cons_of_mem _ List.mem_cons_self⟩, ?_, ?_⟩
          · have hn' : n - s = c.sel.length + 1 := by
              have hl := congrArg List.length hz₁
              have hl' := length_of_mem_cutChoices hc
              rw [List.length_take, min_eq_left hlt.le] at hl
              simp at hl
              omega
            rw [hn', hcr, hcθ]
          · simp [hcr]; omega

/-- The last red strand of a list is determined. -/
lemma append_none_inj {z₁ z₁' : List (Option I)} {bs bs' : List I}
    (h : z₁ ++ none :: bs.map some = z₁' ++ none :: bs'.map some) : z₁ = z₁' ∧ bs = bs' := by
  rcases List.append_eq_append_iff.1 h with ⟨as, h1, h2⟩ | ⟨as, h1, h2⟩
  all_goals
    rcases as with _ | ⟨c, as⟩
    · simp at h1 h2
      exact ⟨by simp [h1], List.map_injective_iff.2 (Option.some_injective I) (by simp [h2])⟩
    · simp only [List.cons_append, List.cons.injEq] at h2
      have hmem : none ∈ bs.map some ∨ none ∈ bs'.map some := by
        first
          | exact .inl (by rw [h2.2]; simp)
          | exact .inr (by rw [h2.2]; simp)
      simp at hmem

/-- The elements of the two sides below a cut row have cut rows. -/
lemma e_mul_blocks_mem {n r : ℕ} (hn : n ≤ S.size) {b : A} (hb : b ∈ S.blocks n r) :
    ∀ t, S.IsCut t n r → S.e t * b ∈ Submodule.span k
      {y | ∃ b' ∈ S.blocks n r, ∃ t', S.IsCut t' n r ∧ y = b' * S.e t'} := by
  induction hb using Algebra.adjoin_induction with
  | mem g hg =>
    intro t ht
    refine Submodule.subset_span ?_
    rcases hg with hg | ⟨j, ⟨hj, hj1, hj2⟩, rfl⟩
    · exact ⟨g, S.dots_le_blocks _ _ hg, t, ht, (S.commute_e hg t).eq⟩
    · refine ⟨_, S.tau_mem_blocks hj hj1 hj2, S.swap t j, ⟨?_, fun i hi hi' => ?_⟩,
        S.e_mul_tau t j⟩
      · rw [S.red_swap _ _ _ (by omega), Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
        exact ht.1
      · rw [S.red_swap _ _ _ (by omega), Equiv.swap_apply_def]
        split_ifs <;> exact ht.2 _ (by omega) (by omega)
  | algebraMap c =>
    exact fun t ht => Submodule.subset_span
      ⟨algebraMap k A c, Subalgebra.algebraMap_mem _ c, t, ht, (Algebra.commutes c _).symm⟩
  | add p q _ _ hp hq => intro t ht; rw [mul_add]; exact add_mem (hp t ht) (hq t ht)
  | mul p q _ _ hp hq =>
    intro t ht
    rw [← mul_assoc]
    refine (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span k _).comap (LinearMap.mulRight k q))
      (hp t ht)
    rintro y ⟨b', hb', t', ht', rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mulRight_apply]
    rw [mul_assoc]
    refine (Submodule.span_le.2 ?_ : _ ≤ (Submodule.span k _).comap (LinearMap.mulLeft k b'))
      (hq t' ht')
    rintro y ⟨b'', hb'', t'', ht'', rfl⟩
    exact Submodule.subset_span ⟨b' * b'', mul_mem hb' hb'', t'', ht'', (mul_assoc _ _ _).symm⟩

/-- Between two rows, everything below a row cut at `r` is a combination of block elements times
choices, up to elements through a row cut at `r + 1`. -/
theorem e_mul_mem_choiceSpan (h : S.IsOfTriples) {d : I → ℤ} {a : I → I → ℤ}
    (μ : List (Option I) → I → ℤ) {z : Triple ν m} {z₁ : List (Option I)} {bs : List I}
    (hz : z.1 = z₁ ++ none :: bs.reverse.map some) {r : ℕ} (hr : r < S.size) {w : Triple ν m}
    (hw : S.IsCut w S.size r) (y : A) :
    S.e w * y * S.e z ∈ Submodule.span k
      {x | ∃ b ∈ S.blocks S.size r, ∃ t, S.IsCut t S.size r ∧
        ∃ c ∈ cutChoices d a (μ z₁) S.upWord z₁.length bs,
          r = z₁.length + c.unsel.length ∧ x = S.e w * b * S.e t * (c.word * S.e z)} ⊔
      Submodule.span k {x | ∃ u v t, S.IsCut t S.size (r + 1) ∧ r + 1 < S.size ∧
        x = u * S.e t * v} := by
  have hy : y ∈ strandSpan S.dots S.τ S.size := by rw [h.span_eq_top]; trivial
  have hmem := S.e_mul_mem_cutSpan S.size le_rfl r hr w hw y hy
  rw [show S.e w * y * S.e z = S.e w * (S.e w * y) * S.e z by rw [← mul_assoc, S.e_mul_self]]
  refine (Submodule.mem_comap (f := (LinearMap.mulRight k (S.e z)).comp
    (LinearMap.mulLeft k (S.e w))) (x := S.e w * y)).1
      (S.cutSpan_le (fun b hb θ hθ => ?_) (fun hr' b hb c _ => ?_) hmem)
  · rw [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, show S.e w * (b * θ) * S.e z =
        S.e w * (S.e w * b) * (θ * S.e z) by
          simp only [← mul_assoc, S.e_mul_self]]
    refine (Submodule.mem_comap (f := (LinearMap.mulRight k (θ * S.e z)).comp
      (LinearMap.mulLeft k (S.e w))) (x := S.e w * b)).1
        (Submodule.span_le.2 ?_ (e_mul_blocks_mem le_rfl hb w hw))
    rintro x ⟨b', hb', t', ht', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, ← mul_assoc (S.e w)]
    rcases eq_zero_or_mem_cutChoices h μ S.size r le_rfl θ hθ t' z ht' with
      h0 | ⟨z₁', bs', hz', c, hc, rfl, hcr⟩
    · rw [mul_assoc, ← mul_assoc (S.e t'), h0, mul_zero]
      exact zero_mem _
    · refine Submodule.mem_sup_left (Submodule.subset_span ⟨b', hb', t', ht', c, ?_, ?_, rfl⟩)
      all_goals
        rw [List.take_of_length_le (by rw [z.length_eq, h.size_eq])] at hz'
        obtain ⟨rfl, h2⟩ := append_none_inj (hz'.symm.trans hz)
        obtain rfl := List.reverse_injective h2
      exacts [hc, hcr]
  · rw [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, show S.e w * (b * S.τ r * c) * S.e z =
        S.e w * (S.e w * b) * (S.τ r * c * S.e z) by
          simp only [← mul_assoc, S.e_mul_self]]
    refine (Submodule.mem_comap (f := (LinearMap.mulRight k (S.τ r * c * S.e z)).comp
      (LinearMap.mulLeft k (S.e w))) (x := S.e w * b)).1
        (Submodule.span_le.2 ?_ (e_mul_blocks_mem le_rfl hb w hw))
    rintro x ⟨b', -, t', ht', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply]
    refine Submodule.mem_sup_right (Submodule.subset_span
      ⟨S.e w * b' * S.τ r, c * S.e z, S.swap t' r, ⟨?_, fun i hi hi' => ?_⟩, hr', ?_⟩)
    · rw [S.red_swap _ _ _ hr', Equiv.swap_apply_right]
      exact ht'.1
    · rw [S.red_swap _ _ _ hr', Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      exact ht'.2 i (by omega) hi'
    · calc S.e w * (b' * S.e t') * (S.τ r * c * S.e z)
          = S.e w * b' * (S.e t' * S.τ r) * (c * S.e z) := by simp only [mul_assoc]
        _ = S.e w * b' * S.τ r * S.e (S.swap t' r) * (c * S.e z) := by
            rw [S.e_mul_tau]; simp only [mul_assoc]

end CutSetting

end FloerLinks.Webster

end
