/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Turn
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.CouponMove
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.SquareMove

/-!
# The thin set pushed onto the boxes and tubes

A homeomorphism of the drawn book, periodic in time, that takes the chamfered boxes and round
tubes of a layout onto its boxes and square tubes and leaves the rest of the book alone.

## Main definitions

* `FieldTheoryResults.CutExterior.localPush`: the map over the rectangle of a coupon, in its coordinates.
* `FieldTheoryResults.CutExterior.Layout.pushMove`: the homeomorphism.

## Main results

* `FieldTheoryResults.CutExterior.Layout.pushMove_image`: it takes the thin set onto the full one.
* `FieldTheoryResults.CutExterior.Layout.pushMove_local`: its formula over the rectangle of a coupon.
-/

open Set Complex Topology
open DefectTQFT.SurgeryHQFT

noncomputable section

namespace FieldTheoryResults.CutExterior

/-- The discs about the slots `0`, ..., `r - 1` made squares. -/
def squareRow (r : ℕ) (x : ℂ × ℝ) : ℂ × ℝ :=
  (x.1 + ∑ j ∈ Finset.range r, (squareMove (x.1 - j) - (x.1 - j)), x.2)

/-- **The push over the rectangle of a coupon with `r` inputs**, in coordinates from its first
slot. -/
def localPush (r : ℕ) (x : ℂ × ℝ) : ℂ × ℝ :=
  lowerMove r (squareRow r (spreadMove r x))

/-- A homeomorphism moved along the row by a number of slots. -/
def shiftMove (f : ℕ) (e : ℂ × ℝ ≃ₜ ℂ × ℝ) : ℂ × ℝ ≃ₜ ℂ × ℝ :=
  (Homeomorph.addRight (-((f : ℂ), (0 : ℝ)))).trans (e.trans (Homeomorph.addRight ((f : ℂ), 0)))

theorem shiftMove_apply (f : ℕ) (e : ℂ × ℝ ≃ₜ ℂ × ℝ) (x : ℂ × ℝ) :
    shiftMove f e x = ((f : ℂ) + (e (x.1 - f, x.2)).1, (e (x.1 - f, x.2)).2) := by
  have : x + -((f : ℂ), (0 : ℝ)) = (x.1 - f, x.2) := by
    simp [Prod.ext_iff, sub_eq_add_neg]
  simp only [shiftMove, Homeomorph.trans_apply, Homeomorph.coe_addRight, this]
  simp [Prod.ext_iff, add_comm]

theorem shiftMove_eq_self {f : ℕ} {e : ℂ × ℝ ≃ₜ ℂ × ℝ} {x : ℂ × ℝ}
    (h : e (x.1 - f, x.2) = (x.1 - f, x.2)) : shiftMove f e x = x := by
  rw [shiftMove_apply, h]
  simp

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

theorem strandAt_of_timeDist_le (w : List (Fin (n - 1) × Bool)) (k : Fin n) {T : ℝ}
    (h : timeDist T ≤ 1 / 4) :
    strandAt w k T = ((Braid.strandPerm w ^ round T) k : ℕ) :=
  strandAt_of_still w k h

/-- A point near a slot has a low height and lies near it along the row. -/
theorem coords_of_near {q : ℂ} {m : ℕ} {δ : ℝ} (h : ‖q - m‖ ≤ δ) :
    |q.im| ≤ δ ∧ |q.re - m| ≤ δ :=
  ⟨by simpa using (abs_im_le_norm (q - m)).trans h, by simpa using (abs_re_le_norm (q - m)).trans h⟩

namespace Layout

variable (L : Layout w)

/-- The strip of a coupon, half a slot beyond its ends. -/
def strip (c : Fin L.coupons) : Set (ℂ × ℝ) :=
  {x | x.1.re ∈ Ioo ((L.first c : ℝ) - 1 / 2) ((L.first c : ℝ) + L.size c - 1 / 2)}

theorem strip_disjoint : Pairwise fun c c' => Disjoint (L.strip c) (L.strip c') := by
  refine fun c c' hc => disjoint_left.2 fun x ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ => ?_
  rcases L.apart c c' hc with h | h
  · have : (L.first c : ℝ) + L.size c ≤ L.first c' := by exact_mod_cast h
    linarith
  · have : (L.first c' : ℝ) + L.size c' ≤ L.first c := by exact_mod_cast h
    linarith

theorem notMem_strip_cases {c : Fin L.coupons} {x : ℂ × ℝ} (h : x ∉ L.strip c) :
    (x.1 - (L.first c : ℂ)).re ≤ -1 / 2 ∨
      (L.size c : ℝ) - 1 / 2 ≤ (x.1 - (L.first c : ℂ)).re := by
  simp only [strip, mem_ofPred_eq, mem_Ioo, not_and_or, not_lt] at h
  rcases h with h | h <;> simp only [sub_re, natCast_re]
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem notMem_strip_of_notMem_box {x : ℂ × ℝ} (hx : x.1 ∉ OpenBook.box n)
    (him : |x.1.im| < 1) (c : Fin L.coupons) : x ∉ L.strip c := by
  rintro ⟨h₁, h₂⟩
  have h₀ : (0 : ℝ) ≤ L.first c := Nat.cast_nonneg _
  have h₃ : (L.first c : ℝ) + L.size c ≤ n := by exact_mod_cast L.first_add_le c
  exact hx ⟨by linarith, by linarith, him⟩

/-- The chamfered boxes spread. -/
def spreadCoupons : ℂ × ℝ ≃ₜ ℂ × ℝ :=
  glueMoves (fun c => shiftMove (L.first c) (spreadMove (L.size c))) L.strip L.strip_disjoint
    fun c _ hx => shiftMove_eq_self (spreadMove_eq_self (L.size_pos c)
      ((L.notMem_strip_cases hx).elim Or.inl fun h => Or.inr (Or.inl h)))

/-- The spread rectangles bent to boxes. -/
def lowerCoupons : ℂ × ℝ ≃ₜ ℂ × ℝ :=
  glueMoves (fun c => shiftMove (L.first c) (lowerMove (L.size c))) L.strip L.strip_disjoint
    fun _ _ hx => shiftMove_eq_self (lowerMove_eq_self
      ((L.notMem_strip_cases hx).elim Or.inl fun h => Or.inr (Or.inl h)))

/-- The thin set pushed onto the boxes and square tubes. -/
def pushMove : ℂ × ℝ ≃ₜ ℂ × ℝ :=
  (L.spreadCoupons.trans L.squareArcs).trans L.lowerCoupons

theorem pushMove_apply (x : ℂ × ℝ) :
    L.pushMove x = L.lowerCoupons (L.squareArcs (L.spreadCoupons x)) := rfl

theorem spreadCoupons_apply {c : Fin L.coupons} {x : ℂ × ℝ} (hx : x ∈ L.strip c) :
    L.spreadCoupons x = shiftMove (L.first c) (spreadMove (L.size c)) x :=
  glueMoves_apply hx

theorem lowerCoupons_apply {c : Fin L.coupons} {x : ℂ × ℝ} (hx : x ∈ L.strip c) :
    L.lowerCoupons x = shiftMove (L.first c) (lowerMove (L.size c)) x :=
  glueMoves_apply hx

theorem spreadCoupons_mem_strip {c : Fin L.coupons} {x : ℂ × ℝ} :
    L.spreadCoupons x ∈ L.strip c ↔ x ∈ L.strip c :=
  glueMoves_mem_iff

theorem lowerCoupons_mem_strip {c : Fin L.coupons} {x : ℂ × ℝ} :
    L.lowerCoupons x ∈ L.strip c ↔ x ∈ L.strip c :=
  glueMoves_mem_iff

theorem spreadCoupons_eq_self {x : ℂ × ℝ}
    (h : 1 ≤ |x.1.im| ∨ 1 / 4 ≤ timeDist x.2 ∨ (∀ c, x ∉ L.strip c) ∨
      |x.1.im| ≤ 1 / 16 ∧ ∃ m : ℤ, |x.1.re - m| ≤ 1 / 4) : L.spreadCoupons x = x := by
  refine glueMoves_apply_self fun c => shiftMove_eq_self (spreadMove_eq_self (L.size_pos c) ?_)
  simp only [sub_im, natCast_im, sub_zero, sub_re, natCast_re]
  rcases h with h | h | h | ⟨h, m, hm⟩
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases L.notMem_strip_cases (h c) with h' | h' <;>
      simp only [sub_re, natCast_re] at h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨h, m - L.first c, ?_⟩)))
    push_cast
    rwa [sub_sub_sub_cancel_right]

theorem lowerCoupons_eq_self {x : ℂ × ℝ}
    (h : 1 ≤ |x.1.im| ∨ 1 / 4 ≤ timeDist x.2 ∨ (∀ c, x ∉ L.strip c) ∨
      |x.1.im| ≤ 1 / 8 ∧ 1 / 8 ≤ timeDist x.2) : L.lowerCoupons x = x := by
  refine glueMoves_apply_self fun c => shiftMove_eq_self (lowerMove_eq_self ?_)
  simp only [sub_im, natCast_im, sub_zero, sub_re, natCast_re]
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rcases L.notMem_strip_cases (h c) with h' | h' <;>
      simp only [sub_re, natCast_re] at h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem spreadCoupons_add_one (x : ℂ × ℝ) :
    L.spreadCoupons (x.1, x.2 + 1) = L.spreadCoupons x + (0, 1) := by
  by_cases h : ∃ c, x ∈ L.strip c
  · obtain ⟨c, hc⟩ := h
    have hc' : (x.1, x.2 + 1) ∈ L.strip c := hc
    rw [L.spreadCoupons_apply hc, L.spreadCoupons_apply hc', shiftMove_apply, shiftMove_apply]
    have := spreadMove_add_one (L.size c) (x.1 - L.first c, x.2)
    simp only [this, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero]
  · push Not at h
    have h' : ∀ c, ((x.1, x.2 + 1) : ℂ × ℝ) ∉ L.strip c := h
    rw [L.spreadCoupons_eq_self (Or.inr (Or.inr (Or.inl h))),
      L.spreadCoupons_eq_self (Or.inr (Or.inr (Or.inl h')))]
    simp [Prod.ext_iff]

theorem lowerCoupons_add_one (x : ℂ × ℝ) :
    L.lowerCoupons (x.1, x.2 + 1) = L.lowerCoupons x + (0, 1) := by
  by_cases h : ∃ c, x ∈ L.strip c
  · obtain ⟨c, hc⟩ := h
    have hc' : (x.1, x.2 + 1) ∈ L.strip c := hc
    rw [L.lowerCoupons_apply hc, L.lowerCoupons_apply hc', shiftMove_apply, shiftMove_apply]
    have := lowerMove_add_one (L.size c) (x.1 - L.first c, x.2)
    simp only [this, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, add_zero]
  · push Not at h
    have h' : ∀ c, ((x.1, x.2 + 1) : ℂ × ℝ) ∉ L.strip c := h
    rw [L.lowerCoupons_eq_self (Or.inr (Or.inr (Or.inl h))),
      L.lowerCoupons_eq_self (Or.inr (Or.inr (Or.inl h')))]
    simp [Prod.ext_iff]

theorem pushMove_add_one (q : ℂ) (T : ℝ) :
    L.pushMove (q, T + 1) = L.pushMove (q, T) + (0, 1) := by
  have e : ∀ y : ℂ × ℝ, y + (0, 1) = (y.1, y.2 + 1) := fun y => by simp [Prod.ext_iff]
  rw [pushMove_apply, pushMove_apply, L.spreadCoupons_add_one (q, T), e, L.squareArcs_add_one, e,
    L.lowerCoupons_add_one]

/-! ### Slots and strips -/

theorem mem_arcSlots_of_coupon {c : Fin L.coupons} {k : Fin n} (h₁ : L.first c ≤ k)
    (h₂ : k.val < L.first c + L.size c) : k ∈ L.arcSlots := by
  have : L.slot ⟨c, ⟨k - L.first c, by omega⟩⟩ = k :=
    Fin.ext (show L.first c + (k.val - L.first c) = k.val by omega)
  exact this ▸ L.slot_mem_arcSlots _

theorem notMem_strip_of_near {c : Fin L.coupons} {k : ℕ} {δ : ℝ} (hδ : δ ≤ 1 / 4)
    (hk : k < L.first c ∨ L.first c + L.size c ≤ k) {x : ℂ × ℝ} (hx : ‖x.1 - k‖ ≤ δ) :
    x ∉ L.strip c := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨h₃, h₄⟩ := abs_le.1 (coords_of_near hx).2
  rcases hk with hk | hk
  · have : (k : ℝ) + 1 ≤ L.first c := by exact_mod_cast hk
    linarith
  · have : (L.first c : ℝ) + L.size c ≤ k := by exact_mod_cast hk
    linarith

theorem spreadCoupons_near {k : Fin n} {x : ℂ × ℝ}
    (hx : ‖x.1 - strandAt w k x.2‖ ≤ 1 / 20) : L.spreadCoupons x = x := by
  rcases le_or_gt (1 / 4) (timeDist x.2) with ht | ht
  · exact L.spreadCoupons_eq_self (Or.inr (Or.inl ht))
  · rw [strandAt_of_timeDist_le w k ht.le] at hx
    obtain ⟨h₁, h₂⟩ := coords_of_near hx
    refine L.spreadCoupons_eq_self (Or.inr (Or.inr (Or.inr ⟨by linarith,
      (((Braid.strandPerm w ^ round x.2) k : ℕ) : ℤ), ?_⟩)))
    push_cast
    linarith

theorem lowerCoupons_link {k : Fin n} (hk : k ∉ L.arcSlots) {x : ℂ × ℝ}
    (hx : ‖x.1 - strandAt w k x.2‖ ≤ 1 / 20) : L.lowerCoupons x = x := by
  rcases le_or_gt (1 / 4) (timeDist x.2) with ht | ht
  · exact L.lowerCoupons_eq_self (Or.inr (Or.inl ht))
  rw [strandAt_of_timeDist_le w k ht.le] at hx
  refine L.lowerCoupons_eq_self (Or.inr (Or.inr (Or.inl fun c =>
    L.notMem_strip_of_near (δ := 1 / 20) (by norm_num) ?_ hx)))
  by_contra hc
  push Not at hc
  exact hk ((L.zpow_mem_arcSlots_iff _ k).1 (L.mem_arcSlots_of_coupon hc.1 hc.2))

/-- A point of a square tube is fixed by the second map or lies in a box. -/
theorem lowerCoupons_square {k : Fin n} {x : ℂ × ℝ}
    (hx : x.1 - strandAt w k x.2 ∈ square (1 / 8)) :
    L.lowerCoupons x = x ∨ ∃ c, x.1 ∈ L.rect c ∧ timeDist x.2 ≤ 1 / 8 := by
  rcases le_or_gt (1 / 4) (timeDist x.2) with ht | ht
  · exact Or.inl (L.lowerCoupons_eq_self (Or.inr (Or.inl ht)))
  rw [strandAt_of_timeDist_le w k ht.le] at hx
  set m := ((Braid.strandPerm w ^ round x.2) k : ℕ)
  obtain ⟨h₁, h₂⟩ := mem_square_iff.1 hx
  simp only [sub_re, natCast_re, sub_im, natCast_im, sub_zero] at h₁ h₂
  obtain ⟨h₃, h₄⟩ := abs_le.1 h₁
  rcases le_or_gt (1 / 8) (timeDist x.2) with ht' | ht'
  · exact Or.inl (L.lowerCoupons_eq_self (Or.inr (Or.inr (Or.inr ⟨h₂, ht'⟩))))
  by_cases hc : ∃ c, L.first c ≤ m ∧ m < L.first c + L.size c
  · obtain ⟨c, hc₁, hc₂⟩ := hc
    have e₁ : (L.first c : ℝ) ≤ m := by exact_mod_cast hc₁
    have e₂ : (m : ℝ) + 1 ≤ (L.first c : ℝ) + L.size c := by exact_mod_cast hc₂
    refine Or.inr ⟨c, mem_reProdIm.2 ⟨⟨by linarith, by linarith⟩, abs_le.1 h₂⟩, ht'.le⟩
  · push Not at hc
    refine Or.inl (L.lowerCoupons_eq_self (Or.inr (Or.inr (Or.inl fun c => ?_))))
    rintro ⟨g₁, g₂⟩
    rcases lt_or_ge m (L.first c) with hm | hm
    · have : (m : ℝ) + 1 ≤ L.first c := by exact_mod_cast hm
      linarith
    · have : (L.first c : ℝ) + L.size c ≤ m := by exact_mod_cast hc c hm
      linarith

/-! ### The image -/

/-- Over the rectangle of a coupon of half height `1 / 4`, within `1 / 8` of its time. -/
def InSpread (c : Fin L.coupons) (x : ℂ × ℝ) : Prop :=
  x.1.re - L.first c ∈ Icc (-3 / 8 : ℝ) (L.size c - 5 / 8) ∧ |x.1.im| ≤ 1 / 4 ∧
    timeDist x.2 ≤ 1 / 8

theorem mem_strip_of_inSpread {c : Fin L.coupons} {x : ℂ × ℝ} (h : L.InSpread c x) :
    x ∈ L.strip c :=
  ⟨by linarith [h.1.1], by linarith [h.1.2]⟩

theorem mem_rect_inset_iff (c : Fin L.coupons) (x : ℂ × ℝ) :
    x.1 ∈ L.rect c ∧ timeDist x.2 ≤ 1 / 8 * L.ramp c x.1 ↔
      x.1.re - L.first c ∈
          Icc (-3 / 8 + timeDist x.2 / 4) (L.size c - 5 / 8 - timeDist x.2 / 4) ∧
        |x.1.im| ≤ 1 / 8 - timeDist x.2 / 4 ∧ timeDist x.2 ≤ 1 / 8 := by
  have ht := timeDist_nonneg x.2
  simp only [rect, mem_reProdIm, mem_Icc, ramp, abs_le]
  set t := timeDist x.2
  set m := min (min (x.1.re - ((L.first c : ℝ) - 3 / 8))
    ((L.first c : ℝ) + L.size c - 5 / 8 - x.1.re)) (min (1 / 8 - x.1.im) (1 / 8 + x.1.im)) with hm
  constructor
  · rintro ⟨⟨⟨a₁, a₂⟩, a₃, a₄⟩, h⟩
    have h₁ : t ≤ 1 / 8 :=
      h.trans (by nlinarith [max_le zero_le_one (min_le_left (1 : ℝ) (32 * m))])
    have h₂ : t / 4 ≤ m := by
      rcases le_total (min 1 (32 * m)) 0 with h' | h'
      · rw [max_eq_left h'] at h
        have : (0 : ℝ) ≤ m := le_min (le_min (by linarith) (by linarith))
          (le_min (by linarith) (by linarith))
        linarith
      · rw [max_eq_right h'] at h
        linarith [min_le_right (1 : ℝ) (32 * m)]
    simp only [hm, le_min_iff] at h₂
    obtain ⟨⟨b₁, b₂⟩, b₃, b₄⟩ := h₂
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, h₁⟩
  · rintro ⟨⟨a₁, a₂⟩, ⟨a₃, a₄⟩, a₅⟩
    have h₂ : t / 4 ≤ m := le_min (le_min (by linarith) (by linarith))
      (le_min (by linarith) (by linarith))
    refine ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
    have : min (8 * t) 1 ≤ max 0 (min 1 (32 * m)) :=
      le_max_of_le_right (le_min (min_le_right _ _) ((min_le_left _ _).trans (by linarith)))
    rw [min_eq_left (by linarith)] at this
    linarith

/-- The first stage of the image. -/
theorem spreadCoupons_mem_iff (x : ℂ × ℝ) :
    ((∃ c, L.InSpread c (L.spreadCoupons x)) ∨ ∃ k ∈ L.arcSlots,
        ‖(L.spreadCoupons x).1 - strandAt w k (L.spreadCoupons x).2‖ ≤ 1 / 20) ↔
      x ∈ L.thinSet := by
  have key : ∀ c, x ∈ L.strip c → (L.InSpread c (L.spreadCoupons x) ↔
      x.1 ∈ L.rect c ∧ timeDist x.2 ≤ 1 / 8 * L.ramp c x.1) := fun c hc => by
    have h := spreadMove_mem_iff (L.size_pos c) (x.1 - L.first c, x.2)
    simp only [sub_re, natCast_re, sub_im, natCast_im, sub_zero] at h
    rw [InSpread, L.spreadCoupons_apply hc, shiftMove_apply, L.mem_rect_inset_iff, ← h]
    simp
  constructor
  · rintro (⟨c, hc⟩ | ⟨k, hk, hd⟩)
    · exact Or.inl ⟨c, (key c (L.spreadCoupons_mem_strip.1 (L.mem_strip_of_inSpread hc))).1 hc⟩
    · rw [← L.spreadCoupons.injective (L.spreadCoupons_near hd)]
      exact Or.inr ⟨k, hk, hd⟩
  · rintro (⟨c, hc⟩ | ⟨k, hk, hd⟩)
    · refine Or.inl ⟨c, (key c ?_).2 hc⟩
      obtain ⟨⟨a₁, a₂⟩, -, ht⟩ := (L.mem_rect_inset_iff c x).1 hc
      have := timeDist_nonneg x.2
      exact ⟨by linarith, by linarith⟩
    · rw [L.spreadCoupons_near hd]
      exact Or.inr ⟨k, hk, hd⟩

/-- The second stage of the image. -/
theorem squareArcs_mem_iff (x : ℂ × ℝ) :
    ((∃ c, L.InSpread c (L.squareArcs x)) ∨
        ∃ k ∈ L.arcSlots, (L.squareArcs x).1 - strandAt w k (L.squareArcs x).2 ∈ square (1 / 8)) ↔
      ((∃ c, L.InSpread c x) ∨ ∃ k ∈ L.arcSlots, ‖x.1 - strandAt w k x.2‖ ≤ 1 / 20) := by
  refine or_congr (exists_congr fun c => ?_)
    (exists_congr fun k => and_congr_right fun hk => L.squareArcs_sub_strandAt hk x)
  by_cases h : ∃ k ∈ L.arcSlots, ‖x.1 - strandAt w k x.2‖ < 6 / 25
  swap
  · push Not at h
    rw [L.squareArcs_far h]
  obtain ⟨k, hk, hx⟩ := h
  have hy := (L.squareArcs_near_iff hk x).2 hx
  rcases lt_or_ge (1 / 8) (timeDist x.2) with ht | ht
  · have h₁ : ¬timeDist (L.squareArcs x).2 ≤ 1 / 8 := by rw [L.squareArcs_snd]; linarith
    exact iff_of_false (fun h => h₁ h.2.2) fun h => absurd h.2.2 (by linarith)
  rw [L.squareArcs_snd] at hy
  rw [strandAt_of_timeDist_le w k (by linarith)] at hx hy
  set m := ((Braid.strandPerm w ^ round x.2) k : ℕ)
  have key : ∀ y : ℂ × ℝ, timeDist y.2 ≤ 1 / 8 → ‖y.1 - m‖ < 6 / 25 →
      (L.InSpread c y ↔ L.first c ≤ m ∧ m < L.first c + L.size c) := fun y hy₁ hy₂ => by
    obtain ⟨h₁, h₂⟩ := coords_of_near hy₂.le
    obtain ⟨h₃, h₄⟩ := abs_le.1 h₂
    constructor
    · rintro ⟨⟨a₁, a₂⟩, -, -⟩
      constructor
      · by_contra hm
        rw [not_le] at hm
        have : (m : ℝ) + 1 ≤ L.first c := by exact_mod_cast hm
        linarith
      · by_contra hm
        rw [not_lt] at hm
        have : (L.first c : ℝ) + L.size c ≤ m := by exact_mod_cast hm
        linarith
    · rintro ⟨a₁, a₂⟩
      have e₁ : (L.first c : ℝ) ≤ m := by exact_mod_cast a₁
      have e₂ : (m : ℝ) + 1 ≤ (L.first c : ℝ) + L.size c := by exact_mod_cast a₂
      exact ⟨⟨by linarith, by linarith⟩, by linarith, hy₁⟩
  rw [key x ht hx, key _ (by rwa [L.squareArcs_snd]) hy]

/-- The last stage of the image. -/
theorem lowerCoupons_mem_iff (x : ℂ × ℝ) :
    L.lowerCoupons x ∈ L.fullSet ↔
      ((∃ c, L.InSpread c x) ∨ ∃ k ∈ L.arcSlots, x.1 - strandAt w k x.2 ∈ square (1 / 8)) := by
  have key : ∀ c, x ∈ L.strip c → ((L.lowerCoupons x).1 ∈ L.rect c ∧
      timeDist (L.lowerCoupons x).2 ≤ 1 / 8 ↔ L.InSpread c x) := fun c hc => by
    have h := lowerMove_mem_iff (r := L.size c) (x.1 - L.first c, x.2)
    simp only [sub_re, natCast_re, sub_im, natCast_im, sub_zero, mem_Icc, abs_le] at h
    rw [InSpread, L.lowerCoupons_apply hc, shiftMove_apply]
    simp only [rect, mem_reProdIm, add_re, natCast_re, add_im, natCast_im, zero_add, mem_Icc,
      abs_le, ← h]
    constructor
    · rintro ⟨⟨⟨a₁, a₂⟩, a₃⟩, a₄⟩
      exact ⟨⟨by linarith, by linarith⟩, a₃, a₄⟩
    · rintro ⟨⟨a₁, a₂⟩, a₃, a₄⟩
      exact ⟨⟨⟨by linarith, by linarith⟩, a₃⟩, a₄⟩
  have rectStrip : ∀ (c : Fin L.coupons) (y : ℂ × ℝ), y.1 ∈ L.rect c → y ∈ L.strip c :=
    fun c y hy => ⟨by linarith [(mem_reProdIm.1 hy).1.1], by linarith [(mem_reProdIm.1 hy).1.2]⟩
  constructor
  · rintro (⟨c, hc⟩ | ⟨k, hk, hs⟩)
    · exact Or.inl ⟨c, (key c (L.lowerCoupons_mem_strip.1 (rectStrip c _ hc.1))).1 hc⟩
    · rcases L.lowerCoupons_square hs with h | ⟨c, hc⟩
      · rw [← L.lowerCoupons.injective h]
        exact Or.inr ⟨k, hk, hs⟩
      · exact Or.inl ⟨c, (key c (L.lowerCoupons_mem_strip.1 (rectStrip c _ hc.1))).1 hc⟩
  · rintro (⟨c, hc⟩ | ⟨k, hk, hs⟩)
    · exact Or.inl ⟨c, (key c (L.mem_strip_of_inSpread hc)).2 hc⟩
    · rcases L.lowerCoupons_square hs with h | ⟨c, hc₁, hc₂⟩
      · rw [h]
        exact Or.inr ⟨k, hk, hs⟩
      · refine Or.inl ⟨c, (key c (rectStrip c _ hc₁)).2 ?_⟩
        obtain ⟨⟨a₁, a₂⟩, a₃⟩ := mem_reProdIm.1 hc₁
        exact ⟨⟨by linarith, by linarith⟩, (abs_le.2 a₃).trans (by norm_num), hc₂⟩

theorem pushMove_image : L.pushMove '' L.thinSet = L.fullSet := by
  have key : ∀ x, L.pushMove x ∈ L.fullSet ↔ x ∈ L.thinSet := fun x => by
    rw [pushMove_apply, L.lowerCoupons_mem_iff, L.squareArcs_mem_iff, L.spreadCoupons_mem_iff]
  refine subset_antisymm (image_subset_iff.2 fun x hx => (key x).2 hx) fun y hy => ?_
  obtain ⟨x, rfl⟩ := L.pushMove.surjective y
  exact ⟨x, (key x).1 hy, rfl⟩

/-! ### The places where nothing moves -/

theorem pushMove_outside {q : ℂ} (hq : q ∉ OpenBook.box n) (T : ℝ) :
    L.pushMove (q, T) = (q, T) := by
  have hcase : 1 ≤ |q.im| ∨ ∀ c, ((q, T) : ℂ × ℝ) ∉ L.strip c :=
    (le_or_gt 1 |q.im|).imp id fun h => L.notMem_strip_of_notMem_box hq h
  have far : ∀ k ∈ L.arcSlots, 6 / 25 ≤ ‖q - strandAt w k T‖ := fun k _ => by
    obtain ⟨h₁, h₂⟩ := strandAt_re_mem w k T
    have h₃ := abs_le.1 (abs_im_strandAt_le w k T)
    have h₄ := abs_re_le_norm (q - strandAt w k T)
    have h₅ := abs_im_le_norm (q - strandAt w k T)
    rw [sub_re, abs_le] at h₄
    rw [sub_im, abs_le] at h₅
    simp only [OpenBook.box, mem_ofPred_eq, not_and_or, not_lt] at hq
    rcases hq with h | h | h
    · linarith [h₄.1]
    · linarith [h₄.2]
    · rcases le_abs'.1 h with h | h
      · linarith [h₅.1, h₃.1]
      · linarith [h₅.2, h₃.2]
  rw [pushMove_apply, L.spreadCoupons_eq_self (x := (q, T))
      (hcase.imp id fun h => Or.inr (Or.inl h)), L.squareArcs_far far,
    L.lowerCoupons_eq_self (x := (q, T)) (hcase.imp id fun h => Or.inr (Or.inl h))]

theorem pushMove_link {k : Fin n} (hk : k ∉ L.arcSlots) {q : ℂ} {T : ℝ}
    (h : ‖q - strandAt w k T‖ ≤ 1 / 20) : L.pushMove (q, T) = (q, T) := by
  rw [pushMove_apply, L.spreadCoupons_near (x := (q, T)) h, L.squareArcs_far fun k' hk' => ?_,
    L.lowerCoupons_link hk (x := (q, T)) h]
  have := one_le_norm_strandAt_sub w (fun e : k = k' => hk (e ▸ hk')) T
  have := norm_sub_le_norm_sub_add_norm_sub (strandAt w k T) q (strandAt w k' T)
  rw [norm_sub_rev (strandAt w k T) q] at this
  show 6 / 25 ≤ ‖q - strandAt w k' T‖
  linarith

theorem pushMove_away {q : ℂ} {T : ℝ} (hT : 1 / 4 ≤ timeDist T ∨ T = 0)
    (h : ∀ k ∈ L.arcSlots, 6 / 25 ≤ ‖q - strandAt w k T‖) : L.pushMove (q, T) = (q, T) := by
  rcases hT with hT | rfl
  · rw [pushMove_apply, L.spreadCoupons_eq_self (x := (q, T)) (Or.inr (Or.inl hT)),
      L.squareArcs_far h, L.lowerCoupons_eq_self (x := (q, T)) (Or.inr (Or.inl hT))]
  have h0 : timeDist (0 : ℝ) = 0 := by simp [timeDist_eq]
  by_cases hc : ∃ c, ((q, 0) : ℂ × ℝ) ∈ L.strip c
  swap
  · push Not at hc
    rw [pushMove_apply, L.spreadCoupons_eq_self (x := (q, 0)) (Or.inr (Or.inr (Or.inl hc))),
      L.squareArcs_far h, L.lowerCoupons_eq_self (x := (q, 0)) (Or.inr (Or.inr (Or.inl hc)))]
  obtain ⟨c, hc⟩ := hc
  set z : ℂ × ℝ := (q - L.first c, 0) with hz
  have hA : L.spreadCoupons (q, 0) = ((L.first c : ℂ) + (spreadMove (L.size c) z).1, 0) := by
    rw [L.spreadCoupons_apply hc, shiftMove_apply]
    rfl
  have hre : (spreadMove (L.size c) z).1.re = q.re - L.first c := by
    simpa [hz] using (spreadMove_zero (r := L.size c) (z := z) h0).1
  have him := abs_im_le_spreadMove (r := L.size c) (z := z) h0
  rw [pushMove_apply, hA, L.squareArcs_far fun k hk => ?_, L.lowerCoupons_apply (c := c) ?_,
    shiftMove_apply]
  · simp only [add_sub_cancel_left]
    have e : ((spreadMove (L.size c) z).1, (0 : ℝ)) = spreadMove (L.size c) z := rfl
    rw [e, lowerMove_spreadMove (z := z) h0]
    simp [hz]
  · obtain ⟨h₁, h₂⟩ := hc
    show _ ∈ Ioo _ _
    rw [add_re, natCast_re, hre]
    exact ⟨by linarith, by linarith⟩
  · refine (h k hk).trans ?_
    have e : strandAt w k 0 = ((Braid.strandPerm w ^ round (0 : ℝ)) k : ℕ) :=
      strandAt_of_timeDist_le w k (by rw [h0]; norm_num)
    rw [e, Complex.norm_def, Complex.norm_def]
    refine Real.sqrt_le_sqrt ?_
    simp only [normSq_apply, sub_re, sub_im, natCast_re, natCast_im, add_re, add_im, sub_zero,
      zero_add, hre]
    have := sq_le_sq.2 him
    simp only [hz, sub_im, natCast_im, sub_zero] at this
    nlinarith

theorem pushMove_disc {k : Fin n} (hk : k ∈ L.arcSlots) {T : ℝ} (hT : 1 / 8 ≤ timeDist T) {o : ℂ}
    (ho : ‖o‖ = 1 / 20) :
    L.pushMove (strandAt w k T + o, T) = (strandAt w k T + squared o, T) := by
  have h : ‖(strandAt w k T + o, T).1 - strandAt w k (strandAt w k T + o, T).2‖ ≤ 1 / 20 := by
    simp [ho]
  rw [pushMove_apply, L.spreadCoupons_near h, L.squareArcs_near hk (h.trans_lt (by norm_num))]
  simp only [add_sub_cancel_left, squareMove_eq_squared ho]
  rcases le_or_gt (1 / 4) (timeDist T) with ht | ht
  · exact L.lowerCoupons_eq_self (Or.inr (Or.inl ht))
  refine L.lowerCoupons_eq_self (Or.inr (Or.inr (Or.inr ⟨?_, hT⟩)))
  rw [strandAt_of_timeDist_le w k ht.le]
  have := (squareMove_mem_square_iff o).2 ho.le
  rw [squareMove_eq_squared ho] at this
  simpa using (mem_square_iff.1 this).2

theorem squareArcs_eq_squareRow {c : Fin L.coupons} {z : ℂ × ℝ} (hT : |z.2| ≤ 1 / 4)
    (hz : ((L.first c : ℂ) + z.1, z.2) ∈ L.strip c) :
    L.squareArcs ((L.first c : ℂ) + z.1, z.2) =
        ((L.first c : ℂ) + (squareRow (L.size c) z).1, z.2) ∧
      L.squareArcs ((L.first c : ℂ) + z.1, z.2) ∈ L.strip c := by
  have hs : ∀ k, strandAt w k z.2 = (k : ℕ) := fun k => by
    simpa using strandAt_of_still w k (j := 0) (T := z.2) (by simpa using hT)
  by_cases h : ∃ k ∈ L.arcSlots, ‖(L.first c : ℂ) + z.1 - (k : ℕ)‖ < 6 / 25
  · obtain ⟨k, hk, hx⟩ := h
    have hk' : L.first c ≤ k.val ∧ k.val < L.first c + L.size c := by
      by_contra hc
      simp only [not_and_or, not_le, not_lt] at hc
      exact L.notMem_strip_of_near (δ := 6 / 25) (by norm_num) hc
        (x := ((L.first c : ℂ) + z.1, z.2)) hx.le hz
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk'.1
    have hj' : j < L.size c := by omega
    have hkc : ((k : ℕ) : ℂ) = L.first c + j := by rw [hj]; push_cast; ring
    rw [hkc, add_sub_add_left_eq_sub] at hx
    have hrow : (squareRow (L.size c) z).1 = j + squareMove (z.1 - j) := by
      simp only [squareRow]
      rw [Finset.sum_eq_single j (fun i hi hij => ?_) fun h => absurd (Finset.mem_range.2 hj') h]
      · ring
      · rw [squareMove_of_le ?_, sub_self]
        have h1 : (1 : ℝ) ≤ ‖((i : ℂ) - j)‖ := by
          rw [show ((i : ℂ) - j) = (((i : ℤ) - j : ℤ) : ℂ) by push_cast; rfl, Complex.norm_intCast]
          exact_mod_cast Int.one_le_abs (show ((i : ℤ) - j) ≠ 0 by omega)
        have := norm_sub_le_norm_sub_add_norm_sub (i : ℂ) z.1 j
        rw [norm_sub_rev (i : ℂ) z.1] at this
        linarith
    have hnear : ‖((L.first c : ℂ) + z.1, z.2).1 - strandAt w k ((L.first c : ℂ) + z.1, z.2).2‖ <
        6 / 25 := by
      simpa only [hs, hkc, add_sub_add_left_eq_sub] using hx
    rw [L.squareArcs_near hk hnear]
    simp only [hs, hkc, add_sub_add_left_eq_sub, hrow, add_assoc, true_and]
    have e := (L.squareArcs_near_iff hk ((L.first c : ℂ) + z.1, z.2)).2 hnear
    rw [L.squareArcs_near hk hnear] at e
    simp only [hs, hkc, add_sub_add_left_eq_sub, add_assoc] at e
    have e' : ‖squareMove (z.1 - j)‖ < 6 / 25 := by simpa using e
    obtain ⟨e₁, e₂⟩ := abs_le.1 ((abs_re_le_norm _).trans e'.le)
    have : (j : ℝ) + 1 ≤ L.size c := by exact_mod_cast hj'
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    constructor <;> simp <;> linarith
  · push Not at h
    have hrow : (squareRow (L.size c) z).1 = z.1 := by
      simp only [squareRow]
      rw [Finset.sum_eq_zero fun i hi => ?_, add_zero]
      rw [Finset.mem_range] at hi
      have hlt : L.first c + i < n := (Nat.add_lt_add_left hi _).trans_le (L.first_add_le c)
      have := h ⟨L.first c + i, hlt⟩
        (L.mem_arcSlots_of_coupon (c := c) (Nat.le_add_right _ _) (Nat.add_lt_add_left hi _))
      push_cast at this
      rw [add_sub_add_left_eq_sub] at this
      rw [squareMove_of_le this, sub_self]
    rw [L.squareArcs_far (x := ((L.first c : ℂ) + z.1, z.2)) fun k hk => ?_, hrow]
    · exact ⟨rfl, hz⟩
    · simpa only [hs] using h k hk

theorem pushMove_local (c : Fin L.coupons) {z : ℂ} {T : ℝ}
    (hz : (L.first c : ℂ) + z ∈ L.rect c) (hT : |T| ≤ 1 / 8) :
    L.pushMove ((L.first c : ℂ) + z, T) =
      ((L.first c : ℂ) + (localPush (L.size c) (z, T)).1, (localPush (L.size c) (z, T)).2) := by
  obtain ⟨⟨h₁, h₂⟩, -⟩ := mem_reProdIm.1 hz
  have hx : ((L.first c : ℂ) + z, T) ∈ L.strip c := ⟨by linarith, by linarith⟩
  have hA : L.spreadCoupons ((L.first c : ℂ) + z, T) =
      ((L.first c : ℂ) + (spreadMove (L.size c) (z, T)).1, T) := by
    rw [L.spreadCoupons_apply hx, shiftMove_apply]
    simp
  have hA' := (L.spreadCoupons_mem_strip (c := c)).2 hx
  rw [hA] at hA'
  obtain ⟨hS, hS'⟩ := L.squareArcs_eq_squareRow (z := spreadMove (L.size c) (z, T))
    (show |T| ≤ 1 / 4 by linarith) hA'
  simp only [spreadMove_snd] at hS hS'
  rw [hS] at hS'
  rw [pushMove_apply, hA, hS, L.lowerCoupons_apply hS', shiftMove_apply]
  simp only [add_sub_cancel_left, localPush]
  rfl

end Layout

end FieldTheoryResults.CutExterior
