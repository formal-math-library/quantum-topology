/-
The pairing below a word of pieces and words without closed circles.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Directions

/-!
# Pairings below words of pieces

The strands above a line pair its points.  A word has no closed circle when no minimum of it
joins the two points of a pair.  The number of colourings above given colours is zero unless the
colours agree on every pair, and then it is two to the number of closed circles; so local moves
keep both the pairing and the absence of circles.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.pairingBelow`, `BorderedKnot.IsCircleFree`.

## Main results

* `BorderedKnot.colourCount_spec`: colourings count the closed circles.
* `BorderedKnot.PieceMove.isCircleFree_and_pairing`: local moves keep the pairing and the
  absence of circles.
* `BorderedKnot.WordMove.isCircleFree_iff`: so do moves of marked words.
-/

namespace BorderedKnot

open Diagram Finset

/-- The pairing below a piece from the pairing above it. -/
def Piece.pairingBelow : Piece → (ℕ → ℕ) → ℕ → ℕ
  | (.max, c, _), f => maximumPairing c f
  | (.min, c, _), f => minimumPairing c f
  | (.crossPos, c, _), f | (.crossNeg, c, _), f => crossingPairing c f
  | (.id, _, _), f => f

/-- The pairing below a word from the pairing above it. -/
def pairingBelow (w : List Piece) (f : ℕ → ℕ) : ℕ → ℕ :=
  w.foldl (fun g x => x.pairingBelow g) f

/-- No minimum of the word joins two paired points, the points of the line above being paired by
`f`. -/
def IsCircleFree : (ℕ → ℕ) → List Piece → Prop
  | _, [] => True
  | f, x :: w => (x.1 = .min → f x.2.1 ≠ x.2.1 + 1) ∧ IsCircleFree (x.pairingBelow f) w

/-- The pairing below no pieces. -/
@[simp] theorem pairingBelow_nil (f : ℕ → ℕ) : pairingBelow [] f = f := rfl

/-- The pairing below one more piece. -/
@[simp] theorem pairingBelow_cons (x : Piece) (w : List Piece) (f : ℕ → ℕ) :
    pairingBelow (x :: w) f = pairingBelow w (x.pairingBelow f) := rfl

/-- The pairing below two words. -/
theorem pairingBelow_append (v w : List Piece) (f : ℕ → ℕ) :
    pairingBelow (v ++ w) f = pairingBelow w (pairingBelow v f) :=
  List.foldl_append

/-- Circles in two words. -/
theorem isCircleFree_append : ∀ (v w : List Piece) (f : ℕ → ℕ),
    IsCircleFree f (v ++ w) ↔ IsCircleFree f v ∧ IsCircleFree (pairingBelow v f) w
  | [], w, f => by simp [IsCircleFree]
  | x :: v, w, f => by
    simp [IsCircleFree, isCircleFree_append v w, and_assoc]

/-- `f` pairs the points of a line with `m` points. -/
def IsPairedLine (m : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ t ∈ Icc 1 m, f t ∈ Icc 1 m ∧ f (f t) = t ∧ f t ≠ t

/-- The colours agree on every pair. -/
def RespectsPairs (m : ℕ) (f : ℕ → ℕ) (χ : ℕ → Bool) : Prop :=
  ∀ t ∈ Icc 1 m, χ (f t) = χ t

/-- A constant colouring agrees on every pair. -/
theorem respectsPairs_const (m : ℕ) (f : ℕ → ℕ) (b : Bool) : RespectsPairs m f fun _ => b :=
  fun _ _ => rfl

instance (m : ℕ) (f : ℕ → ℕ) (χ : ℕ → Bool) : Decidable (RespectsPairs m f χ) :=
  inferInstanceAs (Decidable (∀ t ∈ Icc 1 m, χ (f t) = χ t))

/-- The function `g` is `N` on the colours that agree on every pair and zero otherwise. -/
def CountsPairs (g : (ℕ → Bool) → ℕ) (m : ℕ) (f : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ χ, g χ = if RespectsPairs m f χ then N else 0

variable {m n c : ℕ} {f : ℕ → ℕ} {g : (ℕ → Bool) → ℕ} {N : ℕ}

/-- A crossing below a pairing. -/
theorem IsPairedLine.crossing (hf : IsPairedLine m f) (hc : 1 ≤ c) (hcm : c + 1 ≤ m)
    (hg : CountsPairs g m f N) :
    IsPairedLine m (crossingPairing c f) ∧
      CountsPairs (fun χ => g (χ ∘ Equiv.swap c (c + 1))) m (crossingPairing c f) N := by
  have hs : ∀ {t}, t ∈ Icc 1 m → Equiv.swap c (c + 1) t ∈ Icc 1 m := fun {t} ht => by
    rw [mem_Icc] at ht ⊢
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  refine ⟨fun t ht => ?_, fun χ => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hf _ (hs ht)
    refine ⟨hs h₁, by simp [crossingPairing, h₂], fun e => h₃ ?_⟩
    have := congrArg (Equiv.swap c (c + 1)) e
    rwa [swap_crossingPairing] at this
  · dsimp only
    rw [hg]
    refine if_congr ⟨fun h t ht => ?_, fun h t ht => ?_⟩ rfl rfl
    · have := h _ (hs ht)
      simpa [crossingPairing] using this
    · have := h _ (hs ht)
      simpa [crossingPairing] using this

/-- A maximum below a pairing. -/
theorem IsPairedLine.maximum (hf : IsPairedLine m f) (hc : 1 ≤ c) (hcm : c ≤ m + 1)
    (hg : CountsPairs g m f N) :
    IsPairedLine (m + 2) (maximumPairing c f) ∧
      CountsPairs (fun χ => if χ c = χ (c + 1) then g (χ ∘ shiftUp c) else 0) (m + 2)
        (maximumPairing c f) N := by
  have hends : maximumPairing c f c = c + 1 ∧ maximumPairing c f (c + 1) = c := by
    simp [maximumPairing]
  refine ⟨fun t ht => ?_, fun χ => ?_⟩
  · rw [mem_Icc] at ht
    by_cases h₁ : t = c
    · subst h₁
      rw [hends.1, hends.2, mem_Icc]
      omega
    by_cases h₂ : t = c + 1
    · subst h₂
      rw [hends.2, hends.1, mem_Icc]
      omega
    obtain ⟨h₃, h₄, h₅⟩ := hf _ (dropEnds_mem_Icc hc hcm (mem_Icc.2 ht) h₁ h₂)
    rw [← shiftUp_dropEnds h₁ h₂, maximumPairing_shiftUp, maximumPairing_shiftUp, h₄]
    exact ⟨shiftUp_mem_Icc h₃, rfl, fun e => h₅ (by
      simpa [dropEnds_shiftUp] using congrArg (dropEnds c) e)⟩
  · simp only [hg _]
    rw [← ite_and]
    refine if_congr ⟨fun ⟨he, h⟩ t ht => ?_, fun h => ⟨?_, fun t ht => ?_⟩⟩ rfl rfl
    · by_cases h₁ : t = c
      · rw [h₁, hends.1, he]
      by_cases h₂ : t = c + 1
      · rw [h₂, hends.2, he]
      rw [← shiftUp_dropEnds h₁ h₂, maximumPairing_shiftUp]
      exact h _ (dropEnds_mem_Icc hc hcm ht h₁ h₂)
    · have := h c (mem_Icc.2 ⟨hc, by omega⟩)
      rw [hends.1] at this
      exact this.symm
    · have := h _ (shiftUp_mem_Icc (c := c) ht)
      rwa [maximumPairing_shiftUp] at this

/-- A minimum below a pairing; the count doubles if it joins the two points of a pair. -/
theorem IsPairedLine.minimum (hf : IsPairedLine (n + 2) f) (hc : 1 ≤ c) (hcn : c ≤ n + 1)
    (hg : CountsPairs g (n + 2) f N) :
    IsPairedLine n (minimumPairing c f) ∧
      CountsPairs (fun χ => ∑ b : Bool, g (fillEnds c b b χ)) n (minimumPairing c f)
        (if f c = c + 1 then 2 * N else N) := by
  have hc₀ := hf c (mem_Icc.2 ⟨hc, by omega⟩)
  have hc₁ := hf (c + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
  obtain ⟨a₁, a₂, a₃⟩ := hc₀
  obtain ⟨b₁, b₂, b₃⟩ := hc₁
  -- the three cases of a point below
  have key : ∀ t ∈ Icc 1 n, shiftUp c t ∈ Icc 1 (n + 2) ∧
      ((f (shiftUp c t) = c ∧ shiftUp c t = f c ∧ f (c + 1) ≠ c ∧
          minimumPairing c f t = dropEnds c (f (c + 1))) ∨
        (f (shiftUp c t) = c + 1 ∧ shiftUp c t = f (c + 1) ∧ f c ≠ c + 1 ∧
          minimumPairing c f t = dropEnds c (f c)) ∨
        (f (shiftUp c t) ≠ c ∧ f (shiftUp c t) ≠ c + 1 ∧
          minimumPairing c f t = dropEnds c (f (shiftUp c t)))) := fun t ht => by
    have hs := shiftUp_mem_Icc (c := c) ht
    obtain ⟨hn₁, hn₂⟩ := shiftUp_ne c t
    refine ⟨hs, ?_⟩
    by_cases h₁ : f (shiftUp c t) = c
    · refine Or.inl ⟨h₁, ?_, fun e => ?_, by rw [minimumPairing, if_pos h₁]⟩
      · conv_rhs => rw [← h₁]
        exact (hf _ hs).2.1.symm
      · rw [e] at b₂
        exact hn₂ ((hf _ hs).2.1.symm.trans (h₁.symm ▸ b₂))
    by_cases h₂ : f (shiftUp c t) = c + 1
    · refine Or.inr (Or.inl ⟨h₂, ?_, fun e => ?_, by rw [minimumPairing, if_neg h₁, if_pos h₂]⟩)
      · conv_rhs => rw [← h₂]
        exact (hf _ hs).2.1.symm
      · rw [e] at a₂
        exact hn₁ ((hf _ hs).2.1.symm.trans (h₂.symm ▸ a₂))
    exact Or.inr (Or.inr ⟨h₁, h₂, by rw [minimumPairing, if_neg h₁, if_neg h₂]⟩)
  have hdrop : ∀ {s}, s ∈ Icc 1 (n + 2) → s ≠ c → s ≠ c + 1 → dropEnds c s ∈ Icc 1 n :=
    fun hs h h' => dropEnds_mem_Icc hc hcn hs h h'
  refine ⟨fun t ht => ?_, fun χ => ?_⟩
  · obtain ⟨hs, hcase⟩ := key t ht
    obtain ⟨g₁, g₂, g₃⟩ := hf _ hs
    obtain ⟨hn₁, hn₂⟩ := shiftUp_ne c t
    rcases hcase with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₄⟩ <;> rw [h₄]
    · refine ⟨hdrop b₁ h₃ b₃, ?_, fun e => ?_⟩
      · have hac : f c ≠ c + 1 := h₂ ▸ hn₂
        rw [minimumPairing, shiftUp_dropEnds h₃ b₃, b₂, if_neg (by omega), if_pos rfl, ← h₂,
          dropEnds_shiftUp]
      · have := congrArg f ((shiftUp_dropEnds h₃ b₃).symm.trans (congrArg (shiftUp c) e))
        rw [b₂, h₁] at this
        omega
    · refine ⟨hdrop a₁ a₃ h₃, ?_, fun e => ?_⟩
      · rw [minimumPairing, shiftUp_dropEnds a₃ h₃, a₂, if_pos rfl, ← h₂, dropEnds_shiftUp]
      · have := congrArg f ((shiftUp_dropEnds a₃ h₃).symm.trans (congrArg (shiftUp c) e))
        rw [a₂, h₁] at this
        omega
    · refine ⟨hdrop g₁ h₁ h₂, ?_, fun e => g₃ ?_⟩
      · rw [minimumPairing, shiftUp_dropEnds h₁ h₂, g₂, if_neg hn₁, if_neg hn₂, dropEnds_shiftUp]
      · rw [← shiftUp_dropEnds h₁ h₂, e]
  -- the colours above that agree on every pair
  have hfill : ∀ b s, s ≠ c → s ≠ c + 1 → fillEnds c b b χ s = χ (dropEnds c s) :=
    fun b s h h' => by rw [fillEnds, if_neg h, if_neg h']
  have hend : ∀ b s, s = c ∨ s = c + 1 → fillEnds c b b χ s = b := fun b s h => by
    rcases h with rfl | rfl <;> simp [fillEnds]
  have hdown : ∀ b, RespectsPairs (n + 2) f (fillEnds c b b χ) →
      RespectsPairs n (minimumPairing c f) χ ∧ (f c ≠ c + 1 → b = χ (dropEnds c (f c))) := by
    intro b h
    refine ⟨fun t ht => ?_, fun hne => ?_⟩
    · obtain ⟨hs, hcase⟩ := key t ht
      obtain ⟨hn₁, hn₂⟩ := shiftUp_ne c t
      have ht' := h _ hs
      rw [hfill b (shiftUp c t) hn₁ hn₂, dropEnds_shiftUp] at ht'
      rcases hcase with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₄⟩ <;> rw [h₄, ← ht']
      · rw [h₁, hend b c (Or.inl rfl), ← hfill b _ h₃ b₃, h _ (mem_Icc.2 ⟨by omega, by omega⟩),
          hend b _ (Or.inr rfl)]
      · rw [h₁, hend b (c + 1) (Or.inr rfl), ← hfill b _ a₃ h₃, h _ (mem_Icc.2 ⟨hc, by omega⟩),
          hend b _ (Or.inl rfl)]
      · rw [hfill b _ h₁ h₂]
    · have := h c (mem_Icc.2 ⟨hc, by omega⟩)
      rw [hend b c (Or.inl rfl), hfill b _ a₃ hne] at this
      exact this.symm
  have hup : ∀ b, RespectsPairs n (minimumPairing c f) χ →
      (f c ≠ c + 1 → b = χ (dropEnds c (f c))) → RespectsPairs (n + 2) f (fillEnds c b b χ) := by
    intro b h hb
    have hsecond : ∀ hne : f c ≠ c + 1, f (c + 1) ≠ c ∧ χ (dropEnds c (f (c + 1))) = b := by
      intro hne
      have h' : f (c + 1) ≠ c := fun e => hne (by rw [← b₂, e])
      refine ⟨h', ?_⟩
      have := h _ (hdrop a₁ a₃ hne)
      rw [minimumPairing, shiftUp_dropEnds a₃ hne, a₂, if_pos rfl] at this
      rw [this, hb hne]
    intro s hs
    by_cases h₁ : s = c
    · subst h₁
      rw [hend b s (Or.inl rfl)]
      by_cases hne : f s = s + 1
      · rw [hend b _ (Or.inr hne)]
      · rw [hfill b _ a₃ hne, hb hne]
    by_cases h₂ : s = c + 1
    · subst h₂
      rw [hend b _ (Or.inr rfl)]
      by_cases hne : f c = c + 1
      · rw [hend b _ (Or.inl (by rw [← hne, a₂]))]
      · rw [hfill b _ (hsecond hne).1 b₃, (hsecond hne).2]
    obtain ⟨g₁, g₂, -⟩ := hf s hs
    rw [hfill b s h₁ h₂]
    by_cases h₃ : f s = c
    · have hne : f c ≠ c + 1 := fun e => h₂ (by rw [← g₂, h₃, e])
      rw [h₃, hend b c (Or.inl rfl), hb hne, ← h₃, g₂]
    by_cases h₄ : f s = c + 1
    · have hne : f c ≠ c + 1 := fun e => h₁ (by rw [← g₂, h₄, ← e, a₂])
      rw [h₄, hend b _ (Or.inr rfl), ← (hsecond hne).2, ← h₄, g₂]
    rw [hfill b _ h₃ h₄]
    have := h _ (hdrop hs h₁ h₂)
    rwa [minimumPairing, shiftUp_dropEnds h₁ h₂, if_neg h₃, if_neg h₄] at this
  dsimp only
  rw [Fintype.sum_bool, hg, hg]
  by_cases h : RespectsPairs n (minimumPairing c f) χ
  · rw [if_pos h]
    by_cases he : f c = c + 1
    · rw [if_pos he, if_pos (hup _ h fun h' => absurd he h'),
        if_pos (hup _ h fun h' => absurd he h'), two_mul]
    · rw [if_neg he]
      cases hb : χ (dropEnds c (f c))
      · rw [if_pos (hup false h fun _ => hb.symm),
          if_neg fun h' => by simpa [hb] using (hdown true h').2 he, zero_add]
      · rw [if_pos (hup true h fun _ => hb.symm),
          if_neg fun h' => by simpa [hb] using (hdown false h').2 he, add_zero]
  · rw [if_neg h, if_neg fun h' => h (hdown _ h').1, if_neg fun h' => h (hdown _ h').1]

/-- A piece below a pairing: the pairing below it and the colourings above. -/
theorem Piece.colourStep_spec {x : Piece} {l l' : List Bool} (h : x.nextLine l = some l')
    (hf : IsPairedLine l.length f) (hg : CountsPairs g l.length f N) :
    IsPairedLine l'.length (x.pairingBelow f) ∧
      CountsPairs (x.colourStep g) l'.length (x.pairingBelow f)
        (if x.1 = .min ∧ f x.2.1 = x.2.1 + 1 then 2 * N else N) := by
  obtain ⟨hid, hc, hcl, hlen, -, -⟩ := Piece.nextLine_spec h
  obtain ⟨e, c, u⟩ := x
  cases e <;> simp only [Elementary.ends, ne_eq, not_true, reduceCtorEq, not_false_eq_true] at *
  case crossPos | crossNeg =>
    rw [show l'.length = l.length by omega]
    simpa [Piece.pairingBelow, Piece.colourStep] using hf.crossing hc (by omega) hg
  case max =>
    rw [show l'.length = l.length + 2 by omega]
    simpa [Piece.pairingBelow, Piece.colourStep] using hf.maximum hc (by omega) hg
  case min =>
    obtain ⟨n, hn⟩ : ∃ n, l.length = n + 2 := ⟨l.length - 2, by omega⟩
    rw [hn] at hf hg
    rw [show l'.length = n by omega]
    simpa [Piece.pairingBelow, Piece.colourStep] using hf.minimum hc (by omega) hg

/-- **Colourings count the closed circles.** -/
theorem colourCount_spec : ∀ {w : List Piece} {l l' : List Bool} {f : ℕ → ℕ}
    {g : (ℕ → Bool) → ℕ} {N : ℕ}, lineAfter w l = some l' → IsPairedLine l.length f →
      CountsPairs g l.length f N → 0 < N →
        IsPairedLine l'.length (pairingBelow w f) ∧ ∃ N', N ≤ N' ∧
          (N' = N ↔ IsCircleFree f w) ∧
            CountsPairs (colourCount w g) l'.length (pairingBelow w f) N'
  | [], l, l', f, g, N, h, hf, hg, _ => by
    obtain rfl : l = l' := Option.some.inj h
    exact ⟨hf, N, le_rfl, iff_of_true rfl trivial, hg⟩
  | x :: w, l, l', f, g, N, h, hf, hg, hN => by
    rw [lineAfter_cons, Option.bind_eq_some_iff] at h
    obtain ⟨n, hn, h⟩ := h
    obtain ⟨hf', hg'⟩ := Piece.colourStep_spec hn hf hg
    obtain ⟨hf'', N', hle, hiff, hg''⟩ := colourCount_spec h hf' hg' (by split_ifs <;> omega)
    refine ⟨hf'', N', le_trans (by split_ifs <;> omega) hle, ?_, hg''⟩
    rw [IsCircleFree]
    by_cases hx : x.1 = .min ∧ f x.2.1 = x.2.1 + 1
    · rw [if_pos hx] at hle
      exact iff_of_false (by omega) fun h => h.1 hx.1 hx.2
    · rw [if_neg hx] at hiff
      rw [hiff]
      exact (and_iff_right fun h h' => hx ⟨h, h'⟩).symm

/-- Two counts of one function have one value and, if it is positive, one pairing. -/
theorem CountsPairs.unique {f' : ℕ → ℕ} {N' : ℕ} (hf : IsPairedLine m f)
    (hf' : IsPairedLine m f') (hg : CountsPairs g m f N) (hg' : CountsPairs g m f' N')
    (hN : 0 < N) : N = N' ∧ ∀ t ∈ Icc 1 m, f t = f' t := by
  have e : N = N' := by
    have h₁ := hg fun _ => true
    rw [hg' fun _ => true, if_pos (respectsPairs_const _ _ _),
      if_pos (respectsPairs_const _ _ _)] at h₁
    exact h₁.symm
  refine ⟨e, fun t ht => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hf t ht
  let χ : ℕ → Bool := fun s => decide (s = t ∨ s = f t)
  have hχ : RespectsPairs m f χ := fun s hs => by
    refine decide_eq_decide.2 ?_
    obtain ⟨-, hs₂, -⟩ := hf s hs
    constructor
    · rintro (h | h)
      · exact Or.inr (by rw [← h, hs₂])
      · exact Or.inl (by rw [← h₂, ← h, hs₂])
    · rintro (rfl | rfl)
      · exact Or.inr rfl
      · exact Or.inl h₂
  have hχ' : RespectsPairs m f' χ := by
    by_contra h
    have := hg χ
    rw [hg' χ, if_pos hχ, if_neg h] at this
    omega
  have := hχ' t ht
  simp only [χ, decide_eq_decide, true_or, iff_true] at this
  exact (this.resolve_left (hf' t ht).2.2).symm

/-- A local move keeps the absence of circles and the pairing below. -/
theorem PieceMove.isCircleFree_and_pairing {x y : List Piece} (h : PieceMove x y)
    {l l' : List Bool} (hx : lineAfter x l = some l') (hy : lineAfter y l = some l')
    (hf : IsPairedLine l.length f) :
    (IsCircleFree f x ↔ IsCircleFree f y) ∧
      ∀ t ∈ Icc 1 l'.length, pairingBelow x f t = pairingBelow y f t := by
  have hg : CountsPairs (fun χ => if RespectsPairs l.length f χ then 1 else 0) l.length f 1 :=
    fun χ => rfl
  obtain ⟨hf₁, N₁, hle₁, hiff₁, hg₁⟩ := colourCount_spec hx hf hg one_pos
  obtain ⟨hf₂, N₂, -, hiff₂, hg₂⟩ := colourCount_spec hy hf hg one_pos
  rw [h.colourCount_eq] at hg₁
  obtain ⟨rfl, hp⟩ := hg₁.unique hf₁ hf₂ hg₂ (by omega)
  exact ⟨hiff₁.symm.trans hiff₂, hp⟩

/-- A move of marked words keeps the absence of circles. -/
theorem WordMove.isCircleFree_iff {v w : List Piece} (h : WordMove v w) (hv : IsMarkedWord v)
    (hw : IsMarkedWord w) (f : ℕ → ℕ) : IsCircleFree f v ↔ IsCircleFree f w := by
  cases h with
  | closing p v =>
    rw [isCircleFree_append]
    cases p <;> simp [IsCircleFree, Piece.crossing]
  | @inside x y h before after =>
    obtain ⟨a, ha⟩ := hv
    obtain ⟨a', ha'⟩ := hw
    have h₀ : IsPairedLine ([] : List Bool).length f := fun t ht => by simp at ht
    have hg : CountsPairs (fun _ => 1) ([] : List Bool).length f 1 := fun χ => by
      rw [if_pos]
      intro t ht
      simp at ht
    obtain ⟨-, N₁, -, hiff₁, hg₁⟩ := colourCount_spec ha h₀ hg one_pos
    obtain ⟨-, N₂, -, hiff₂, hg₂⟩ := colourCount_spec ha' h₀ hg one_pos
    have e₁ := hg₁ fun _ => true
    have e₂ := hg₂ fun _ => true
    rw [if_pos (respectsPairs_const _ _ _)] at e₁ e₂
    simp only [colourCount_append, h.colourCount_eq] at e₁ e₂
    rw [← hiff₁, ← hiff₂, ← e₁, ← e₂]

end BorderedKnot
