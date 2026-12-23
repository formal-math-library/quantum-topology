/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Branch
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Spans
import Canon.Lemmas.RibbonGraph.StructureDiagrams

/-!
# The straight picture leg by leg

Faces of flips that follow each other at a triangle are joined; a joined pair meets at a time
between the two flips, and the other faces end at the times `ε` and `1 - ε` near the seam.  The
straight picture is the union of the legs continued to these levels, the coupons and the short
stretches at the two ends.

## Main definitions

* `Cell.IsNext`, `Cell.IsJoined`, `Cell.partner`: the joins.
* `Cell.faceLevel`: the time at which the curve of a face ends.
* `Cell.legCurve`, `Cell.legNormal`: the legs continued to these times.

## Main results

* `Cell.straightFigure_eq_legs`: the straight picture leg by leg.
-/

open Set Filter Function CategoryTheory MonoidalCategory RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip after Schedule.after_take_succ)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n N : ℕ}

/-- The flip `m'` is the next one at the triangle on the side `b` of the flip `m`, there on the
side `b'`. -/
def IsNext (l : List (Flip (Vertex n) N)) (m m' : Fin l.length) (b b' : Bool) : Prop :=
  m.1 < m'.1 ∧ l[m'.1].pair b' = l[m.1].pair b ∧
    ∀ p (hp : p < l.length) b'', m.1 < p → p < m'.1 → l[p].pair b'' ≠ l[m.1].pair b

/-- Faces are joined when they follow each other at a triangle. -/
def IsJoined (l : List (Flip (Vertex n) N)) (a a' : Fin l.length × Fin 4) : Prop :=
  ∃ m m' b b', IsNext l m m' b b' ∧
    ((a = (m, upperFace l[m.1].order b) ∧ a' = (m', lowerFace l[m'.1].order b')) ∨
      (a' = (m, upperFace l[m.1].order b) ∧ a = (m', lowerFace l[m'.1].order b')))

open scoped Classical in
/-- The face joined to a face. -/
def partner (l : List (Flip (Vertex n) N)) (a : Fin l.length × Fin 4) :
    Option (Fin l.length × Fin 4) :=
  if h : ∃ a', IsJoined l a a' then some h.choose else none

/-- **The time at which the curve of a face ends**: between two joined flips, otherwise `ε` or
`1 - ε`. -/
def faceLevel (l : List (Flip (Vertex n) N)) (ε : ℝ) (a : Fin l.length × Fin 4) : ℝ :=
  (partner l a).elim (if sense l[a.1.1] a.2 = 1 then ε else 1 - ε)
    fun a' => (((min a.1.1 a'.1.1 : ℕ) : ℝ) + 1) / l.length

/-- Whether the strand leaves a flip by a face. -/
def leaves (f : Flip (Vertex n) N) (j : Fin 4) : Bool :=
  f.positive == DualModel.isUpper j

variable {l : List (Flip (Vertex n) N)} {T : Fin N → Ordered (Vertex n)}

theorem IsJoined.symm {a a' : Fin l.length × Fin 4} (h : IsJoined l a a') : IsJoined l a' a := by
  obtain ⟨m, m', b, b', hn, h⟩ := h
  exact ⟨m, m', b, b', hn, h.symm⟩

theorem lowerFace_ne_upperFace (ρ : Equiv.Perm (Fin 4)) (b b' : Bool) :
    lowerFace ρ b ≠ upperFace ρ b' := fun h => by
  have := ρ.injective h
  cases b <;> cases b' <;> simp at this

theorem upperFace_inj {ρ : Equiv.Perm (Fin 4)} {b b' : Bool}
    (h : upperFace ρ b = upperFace ρ b') :
    b = b' := by
  have := ρ.injective h
  cases b <;> cases b' <;> simp_all

theorem partner_eq_none {a : Fin l.length × Fin 4} :
    partner l a = none ↔ ∀ a', ¬IsJoined l a a' := by
  simp [partner]

section Valid

variable (hvalid : ∀ m : Fin l.length, l[m.1].Valid (after T (l.take m.1)))

include hvalid

theorem pair_inj (m : Fin l.length) {b b' : Bool} (h : l[m.1].pair b = l[m.1].pair b') :
    b = b' := by
  have := (hvalid m).pair_ne
  cases b <;> cases b' <;> first | rfl | exact absurd h this | exact absurd h.symm this

theorem IsJoined.unique {a a' a'' : Fin l.length × Fin 4} (h : IsJoined l a a')
    (h' : IsJoined l a a'') : a' = a'' := by
  obtain ⟨m, p, b, c, hn, ⟨ea, ea'⟩ | ⟨ea', ea⟩⟩ := h <;>
    obtain ⟨m', p', b', c', hn', ⟨eb, eb'⟩ | ⟨eb', eb⟩⟩ := h' <;> rw [ea] at eb
  · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 eb
    obtain rfl := upperFace_inj e
    have hp : p = p' := by
      refine Fin.ext (le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_))
      · exact hn.2.2 p'.1 p'.2 c' hn'.1 h hn'.2.1
      · exact hn'.2.2 p.1 p.2 c hn.1 h hn.2.1
    subst hp
    rw [ea', eb', pair_inj hvalid p (hn.2.1.trans hn'.2.1.symm)]
  · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 eb
    exact absurd e.symm (lowerFace_ne_upperFace _ _ _)
  · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 eb
    exact absurd e (lowerFace_ne_upperFace _ _ _)
  · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 eb
    obtain rfl := lowerFace_injective _ e
    have hm : m = m' := by
      refine Fin.ext (le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_))
      · exact hn'.2.2 m.1 m.2 b h hn.1 (hn.2.1.symm.trans hn'.2.1)
      · exact hn.2.2 m'.1 m'.2 b' h hn'.1 (hn'.2.1.symm.trans hn.2.1)
    subst hm
    rw [ea', eb', pair_inj hvalid m (hn.2.1.symm.trans hn'.2.1)]

theorem partner_eq_some {a a' : Fin l.length × Fin 4} :
    partner l a = some a' ↔ IsJoined l a a' := by
  unfold partner
  split_ifs with h
  · simp only [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun h' => h.choose_spec.unique hvalid h'⟩
  · simp only [false_iff]
    exact fun h' => h ⟨a', h'⟩

theorem partner_symm {a a' : Fin l.length × Fin 4} (h : partner l a = some a') :
    partner l a' = some a :=
  (partner_eq_some hvalid).2 ((partner_eq_some hvalid).1 h).symm

omit hvalid in
theorem IsNext.isJoined {m m' : Fin l.length} {b b' : Bool} (h : IsNext l m m' b b') :
    IsJoined l (m, upperFace l[m.1].order b) (m', lowerFace l[m'.1].order b') :=
  ⟨m, m', b, b', h, Or.inl ⟨rfl, rfl⟩⟩

/-- A lower face follows the last flip before at its triangle. -/
theorem partner_lowerFace (m : Fin l.length) (b : Bool) :
    (partner l (m, lowerFace l[m.1].order b) = none ∧
        ∀ p (hp : p < l.length) b', p < m.1 → l[p].pair b' ≠ l[m.1].pair b) ∨
      ∃ p b', IsNext l p m b' b ∧
        partner l (m, lowerFace l[m.1].order b) = some (p, upperFace l[p.1].order b') := by
  by_cases h : ∃ p : Fin l.length, p.1 < m.1 ∧ ∃ b', l[p.1].pair b' = l[m.1].pair b
  · obtain ⟨p, ⟨hpm, b', hb'⟩, hmax⟩ := exists_last_of_lt h
    refine Or.inr ⟨p, b', ?_⟩
    have hn : IsNext l p m b' b := ⟨hpm, hb'.symm, fun q hq b'' h₁ h₂ e =>
      hmax ⟨q, hq⟩ h₁ h₂ ⟨b'', e.trans hb'⟩⟩
    exact ⟨hn, (partner_eq_some hvalid).2 hn.isJoined.symm⟩
  · push Not at h
    refine Or.inl ⟨partner_eq_none.2 ?_, fun p hp b' hlt => h ⟨p, hp⟩ hlt b'⟩
    rintro a' ⟨p, p', c, c', hn, ⟨e, -⟩ | ⟨-, e⟩⟩
    · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
      exact lowerFace_ne_upperFace _ _ _ e
    · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
      obtain rfl := lowerFace_injective _ e
      exact h p hn.1 c hn.2.1.symm

/-- An upper face is followed by the first flip after at its triangle. -/
theorem partner_upperFace (m : Fin l.length) (b : Bool) :
    (partner l (m, upperFace l[m.1].order b) = none ∧
        ∀ p (hp : p < l.length) b', m.1 < p → l[p].pair b' ≠ l[m.1].pair b) ∨
      ∃ p b', IsNext l m p b b' ∧
        partner l (m, upperFace l[m.1].order b) = some (p, lowerFace l[p.1].order b') := by
  classical
  by_cases h : ∃ q, m.1 < q ∧ ∃ (hq : q < l.length) (b' : Bool), l[q].pair b' = l[m.1].pair b
  · obtain ⟨q, ⟨hmq, hq, b', hb'⟩, hmin⟩ := Nat.findX h
    refine Or.inr ⟨⟨q, hq⟩, b', ?_⟩
    have hn : IsNext l m ⟨q, hq⟩ b b' := ⟨hmq, hb', fun p hp b'' h₁ h₂ e =>
      hmin p h₂ ⟨h₁, hp, b'', e⟩⟩
    exact ⟨hn, (partner_eq_some hvalid).2 hn.isJoined⟩
  · push Not at h
    refine Or.inl ⟨partner_eq_none.2 ?_, fun p hp b' hlt => h p hlt hp b'⟩
    rintro a' ⟨p, p', c, c', hn, ⟨e, -⟩ | ⟨-, e⟩⟩
    · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
      obtain rfl := upperFace_inj e
      exact h p'.1 hn.1 p'.2 c' hn.2.1
    · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
      exact lowerFace_ne_upperFace _ _ _ e.symm

theorem IsNext.faceLevel_eq {m m' : Fin l.length} {b b' : Bool} (h : IsNext l m m' b b') (ε : ℝ) :
    faceLevel l ε (m, upperFace l[m.1].order b) = ((m.1 : ℝ) + 1) / l.length ∧
      faceLevel l ε (m', lowerFace l[m'.1].order b') = ((m.1 : ℝ) + 1) / l.length := by
  simp [faceLevel, (partner_eq_some hvalid).2 h.isJoined,
    (partner_eq_some hvalid).2 h.isJoined.symm, h.1.le]

/-- Joined faces end at one time. -/
theorem faceLevel_partner {a a' : Fin l.length × Fin 4} (h : partner l a = some a') (ε : ℝ) :
    faceLevel l ε a' = faceLevel l ε a := by
  simp [faceLevel, h, partner_symm hvalid h, min_comm]

/-- The levels leave a margin at the windows. -/
theorem faceLevel_gap {ε : ℝ} (hε' : ε ≤ 1 / (4 * l.length))
    (a : Fin l.length × Fin 4) :
    1 / (8 * (l.length : ℝ)) ≤
      sense l[a.1.1] a.2 * (windowEdge l[a.1.1] l.length a.1.1 a.2 - faceLevel l ε a) := by
  obtain ⟨m, j⟩ := a
  have hF : (0 : ℝ) < l.length := Nat.cast_pos.2 m.pos
  have hm : (m.1 : ℝ) + 1 ≤ l.length := by exact_mod_cast m.2
  have hm₀ : (0 : ℝ) ≤ m.1 := Nat.cast_nonneg _
  have hr : MoveBall.rate / 12 ≤ 1 / 600 := by norm_num [MoveBall.rate]
  rw [le_div_iff₀ (by positivity)] at hε'
  rw [div_le_iff₀ (by positivity)]
  rcases eq_lowerFace_or_eq_upperFace l[m.1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · simp only [windowEdge, sense_lowerFace, one_mul]
    rcases partner_lowerFace hvalid m b with ⟨h, -⟩ | ⟨p, b', hn, -⟩
    · simp only [faceLevel, h, Option.elim, sense_lowerFace, if_true]
      field_simp
      linarith
    · rw [(hn.faceLevel_eq hvalid ε).2]
      have : (p.1 : ℝ) + 1 ≤ m.1 := by exact_mod_cast hn.1
      field_simp
      linarith
  · simp only [windowEdge, sense_upperFace]
    rcases partner_upperFace hvalid m b with ⟨h, -⟩ | ⟨p, b', hn, -⟩
    · simp only [faceLevel, h, Option.elim, sense_upperFace, show (-1 : ℝ) ≠ 1 by norm_num,
        if_false]
      field_simp
      linarith
    · rw [(hn.faceLevel_eq hvalid ε).1]
      field_simp
      linarith

omit hvalid in
theorem outward_lower (m : Fin l.length) (b : Bool) :
    outward (l[m.1].lower b).2 = -outward (leaves l[m.1] (lowerFace l[m.1].order b)) *
      sense l[m.1] (lowerFace l[m.1].order b) := by
  simp [leaves, sense_lowerFace, Flip.lower]
  cases l[m.1].positive <;>
    cases DualModel.isUpper (lowerFace l[m.1].order b) <;> simp [outward]

omit hvalid in
theorem outward_upper (m : Fin l.length) (b : Bool) :
    outward (l[m.1].upper b).2 = -outward (leaves l[m.1] (upperFace l[m.1].order b)) *
      sense l[m.1] (upperFace l[m.1].order b) := by
  simp [leaves, sense_upperFace, Flip.upper]

/-- At joined faces the triangle is one. -/
theorem IsNext.lower_eq_upper {m m' : Fin l.length} {b b' : Bool} (h : IsNext l m m' b b') :
    l[m'.1].lower b' = l[m.1].upper b := by
  rw [← after_eq_upper hvalid m b h.1 m'.2.le fun p hp b'' h₁ h₂ => h.2.2 p hp b'' h₁ h₂,
    ← h.2.1, after_eq_lower hvalid m' b' le_rfl fun p _ _ h₁ h₂ => absurd h₂ h₁.not_gt]

/-- Joined faces have the same corners, opposite senses and opposite directions. -/
theorem faceCorners_partner {a a' : Fin l.length × Fin 4} (h : partner l a = some a') :
    faceCorners l[a'.1.1] a'.2 = faceCorners l[a.1.1] a.2 ∧
      sense l[a'.1.1] a'.2 = -sense l[a.1.1] a.2 ∧
      leaves l[a'.1.1] a'.2 = !leaves l[a.1.1] a.2 := by
  obtain ⟨m, m', b, b', hn, hcase⟩ := (partner_eq_some hvalid).1 h
  have e := hn.lower_eq_upper hvalid
  have e₁ : faceCorners l[m'.1] (lowerFace l[m'.1].order b') =
      faceCorners l[m.1] (upperFace l[m.1].order b) := congrArg Prod.fst e
  have e₂ : leaves l[m'.1] (lowerFace l[m'.1].order b') =
      !leaves l[m.1] (upperFace l[m.1].order b) := by
    have h₁ := outward_lower (l := l) m' b'
    rw [e, outward_upper, sense_lowerFace, sense_upperFace] at h₁
    revert h₁
    cases leaves l[m.1] (upperFace l[m.1].order b) <;>
      cases leaves l[m'.1] (lowerFace l[m'.1].order b') <;> norm_num [outward]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨e₁, by simp [sense_lowerFace, sense_upperFace], e₂⟩
  · exact ⟨e₁.symm, by simp [sense_lowerFace, sense_upperFace], by simp [e₂]⟩

variable {C : Type u} (col : ℕ → Fin N → C) (obj : Fin l.length → Fin 4 → C)
  (hloCol : ∀ (k : ℕ) (m : Fin l.length) b, k ≤ m.1 →
    (∀ p (hp : p < l.length) b', k ≤ p → p < m.1 → l[p].pair b' ≠ l[m.1].pair b) →
    obj m (lowerFace l[m.1].order b) = col k (l[m.1].pair b))
  (hhiCol : ∀ (k : ℕ) (m : Fin l.length) b, m.1 < k → k ≤ l.length →
    (∀ p (hp : p < l.length) b', m.1 < p → p < k → l[p].pair b' ≠ l[m.1].pair b) →
    obj m (upperFace l[m.1].order b) = col k (l[m.1].pair b))

include hloCol hhiCol

/-- Joined faces have one colour. -/
theorem obj_partner {a a' : Fin l.length × Fin 4} (h : partner l a = some a') :
    obj a'.1 a'.2 = obj a.1 a.2 := by
  obtain ⟨m, m', b, b', hn, hcase⟩ := (partner_eq_some hvalid).1 h
  have e : obj m (upperFace l[m.1].order b) = obj m' (lowerFace l[m'.1].order b') := by
    rw [hhiCol m'.1 m b hn.1 m'.2.le fun p hp b'' h₁ h₂ => hn.2.2 p hp b'' h₁ h₂,
      hloCol m'.1 m' b' le_rfl fun p _ _ h₁ h₂ => absurd h₂ h₁.not_gt, hn.2.1]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact e.symm
  · exact e

end Valid

/-! ### The picture -/

section Picture

variable {c : ℝ → Fin n → ℂ} {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {r : Fin l.length → Ratios} {δ : Fin l.length → ℝ}

/-- **The curve of a face**: its leg continued to its level. -/
def legCurve (c : ℝ → Fin n → ℂ) (l : List (Flip (Vertex n) N))
    (S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (δ : Fin l.length → ℝ) (ε : ℝ)
    (a : Fin l.length × Fin 4) : ℝ → ℝ × ℝ × ℝ :=
  branch c l[a.1.1] (S a.1) l.length a.1.1 a.2 (δ a.1) (faceLevel l ε a)

/-- Its framing, `e a` times that of the strand at the level. -/
def legNormal (c : ℝ → Fin n → ℂ) (l : List (Flip (Vertex n) N))
    (S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (δ : Fin l.length → ℝ) (ε : ℝ)
    (e : Fin l.length × Fin 4 → ℝ) (a : Fin l.length × Fin 4) : ℝ → ℝ × ℝ × ℝ :=
  branchFraming c l[a.1.1] (S a.1) l.length a.1.1 a.2 (δ a.1) (faceLevel l ε a) (e a)

/-- The times between an end of the picture and the curve of a face that ends near it. -/
def endSpan (l : List (Flip (Vertex n) N)) (ε : ℝ) (a : Fin l.length × Fin 4) : Set ℝ :=
  if sense l[a.1.1] a.2 = 1 then Icc 0 ε else Icc (1 - ε) 1

/-- The strand of a face at the times `I`, directed as at the face. -/
def faceStrand {C : Type u} [Category.{v} C] (c : ℝ → Fin n → ℂ) (l : List (Flip (Vertex n) N))
    (obj : Fin l.length → Fin 4 → C) (a : Fin l.length × Fin 4) (I : Set ℝ) : Figure C :=
  Figure.map (laneMap c (faceCorners l[a.1.1] a.2)) (axisFigure I
    (-outward (leaves l[a.1.1] a.2) * sense l[a.1.1] a.2) (obj a.1 a.2))

/-- The coupons of the straight picture. -/
def spiderSquares {C : Type u} [Category.{v} C] (c : ℝ → Fin n → ℂ)
    (l : List (Flip (Vertex n) N)) (S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (coupon : Fin l.length → Arrow C) : Figure C :=
  (∅, range fun m : Fin l.length => (spider (c ((m + 1 / 2) / l.length)) l[m.1] (S m) l.length m ∘
    unitSquare.domRestrict fun q =>
      DualModel.square (q.1, if l[m.1].positive then q.2 else 1 - q.2), coupon m))

section Spans

variable (hvalid : ∀ m : Fin l.length, l[m.1].Valid (after T (l.take m.1)))

include hvalid

/-- The times at the lower faces as the strands flip by flip want them. -/
theorem faceLevel_lowerFace (m : Fin l.length) (b : Bool) :
    faceLevel l 0 (m, lowerFace l[m.1].order b) ∈ Icc (0 : ℝ) ((m : ℕ) / l.length) ∧
      ((∀ p (hp : p < l.length) b', p < m.1 → l[p].pair b' ≠ l[m.1].pair b) →
        faceLevel l 0 (m, lowerFace l[m.1].order b) = 0) := by
  rcases partner_lowerFace hvalid m b with ⟨h, -⟩ | ⟨p, b', hn, -⟩
  · simp only [faceLevel, h, Option.elim, sense_lowerFace, if_true]
    exact ⟨⟨le_rfl, by positivity⟩, fun _ => trivial⟩
  · rw [(hn.faceLevel_eq hvalid 0).2]
    exact ⟨⟨by positivity, div_le_div_of_nonneg_right (by exact_mod_cast hn.1)
      (Nat.cast_nonneg _)⟩, fun hfirst => absurd hn.2.1.symm (hfirst p p.2 b' hn.1)⟩

/-- The times at the upper faces as the strands flip by flip want them. -/
theorem faceLevel_upperFace (m : Fin l.length) (b : Bool) :
    faceLevel l 0 (m, upperFace l[m.1].order b) ∈ Icc ((((m : ℕ) : ℝ) + 1) / l.length) 1 ∧
      ((∀ p (hp : p < l.length) b', m.1 < p → l[p].pair b' ≠ l[m.1].pair b) →
        faceLevel l 0 (m, upperFace l[m.1].order b) = 1) := by
  have hm : ((m.1 : ℝ) + 1) / l.length ≤ 1 :=
    (div_le_one (Nat.cast_pos.2 m.pos)).2 (by exact_mod_cast m.2)
  rcases partner_upperFace hvalid m b with ⟨h, -⟩ | ⟨p, b', hn, -⟩
  · simp only [faceLevel, h, Option.elim, sense_upperFace, show (-1 : ℝ) ≠ 1 by norm_num,
      if_false, sub_zero]
    exact ⟨⟨hm, le_rfl⟩, fun _ => trivial⟩
  · rw [(hn.faceLevel_eq hvalid 0).1]
    exact ⟨⟨le_rfl, hm⟩, fun hlast => absurd hn.2.1 (hlast p p.2 b' hn.1)⟩

variable {C : Type u} [Category.{v} C] (hc : ContDiff ℝ ∞ c)
  (hcover : ∀ i, ∃ (m : Fin l.length) (b : Bool), l[m.1].pair b = i)
  (col : ℕ → Fin N → C) (obj : Fin l.length → Fin 4 → C)
  (hloCol : ∀ (k : ℕ) (m : Fin l.length) b, k ≤ m.1 →
    (∀ p (hp : p < l.length) b', k ≤ p → p < m.1 → l[p].pair b' ≠ l[m.1].pair b) →
    obj m (lowerFace l[m.1].order b) = col k (l[m.1].pair b))
  (hhiCol : ∀ (k : ℕ) (m : Fin l.length) b, m.1 < k → k ≤ l.length →
    (∀ p (hp : p < l.length) b', m.1 < p → p < k → l[p].pair b' ≠ l[m.1].pair b) →
    obj m (upperFace l[m.1].order b) = col k (l[m.1].pair b))

include hc hcover hloCol hhiCol

/-- The strands of the straight picture face by face. -/
theorem iSup_lane_eq_faceStrand :
    (⨆ (k : Fin (l.length + 1)) (i : Fin N),
        lane c (after T (l.take k) i) (laneSpan l k i) (col k i)) =
      ⨆ a : Fin l.length × Fin 4, faceStrand c l obj a
        (faceSpan l[a.1.1] l.length a.1.1 a.2 (faceLevel l 0 a)) := by
  set G := fun a : Fin l.length × Fin 4 => faceStrand c l obj a
    (faceSpan l[a.1.1] l.length a.1.1 a.2 (faceLevel l 0 a))
  have hlo : ∀ (m : Fin l.length) b,
      lane c (l[m.1].lower b) (Icc (faceLevel l 0 (m, lowerFace l[m.1].order b))
        (((m : ℕ) + 1 / 2 - MoveBall.rate / 12) / l.length))
        (obj m (lowerFace l[m.1].order b)) = G (m, lowerFace l[m.1].order b) := by
    intro m b
    rw [lane_eq_map hc, outward_lower]
    simp [G, faceStrand, faceSpan, windowEdge, sense_lowerFace]
    rfl
  have hhi : ∀ (m : Fin l.length) b,
      lane c (l[m.1].upper b) (Icc (((m : ℕ) + 1 / 2 + MoveBall.rate / 12) / l.length)
        (faceLevel l 0 (m, upperFace l[m.1].order b))) (obj m (upperFace l[m.1].order b)) =
      G (m, upperFace l[m.1].order b) := by
    intro m b
    rw [lane_eq_map hc, outward_upper]
    norm_num [G, faceStrand, faceSpan, windowEdge, sense_upperFace]
    rfl
  rw [iSup_lane_eq c (fun m b => faceLevel l 0 (m, lowerFace l[m.1].order b))
    (fun m b => faceLevel l 0 (m, upperFace l[m.1].order b))
    (fun m b => obj m (lowerFace l[m.1].order b)) (fun m b => obj m (upperFace l[m.1].order b))
    col hvalid hcover (fun m b => (faceLevel_lowerFace hvalid m b).1)
    (fun m b => (faceLevel_upperFace hvalid m b).1)
    (fun m b => (faceLevel_lowerFace hvalid m b).2) (fun m b => (faceLevel_upperFace hvalid m b).2)
    (fun m m' b b' hlt hp hbetween => by
      have hn : IsNext l m m' b b' := ⟨hlt, hp, hbetween⟩
      rw [(hn.faceLevel_eq hvalid 0).1, (hn.faceLevel_eq hvalid 0).2]) hloCol hhiCol]
  simp only [hlo, hhi]
  refine le_antisymm (sup_le (iSup₂_le fun m b => le_iSup G _)
    (iSup₂_le fun m b => le_iSup G _)) (iSup_le fun ⟨m, j⟩ => ?_)
  rcases eq_lowerFace_or_eq_upperFace l[m.1].order j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact le_sup_of_le_left (le_iSup₂_of_le m b le_rfl)
  · exact le_sup_of_le_right (le_iSup₂_of_le m b le_rfl)

omit hc hcover hloCol hhiCol in
/-- A stretch to the end of the picture is one to the level and a short one. -/
theorem faceStrand_split {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / (4 * l.length))
    (a : Fin l.length × Fin 4) :
    faceStrand c l obj a (faceSpan l[a.1.1] l.length a.1.1 a.2 (faceLevel l 0 a)) =
      faceStrand c l obj a (faceSpan l[a.1.1] l.length a.1.1 a.2 (faceLevel l ε a)) ⊔
        ⨆ (_ : partner l a = none), faceStrand c l obj a (endSpan l ε a) := by
  cases hp : partner l a with
  | some a' => simp [faceLevel, hp]
  | none =>
    have hgap := faceLevel_gap hvalid hε' a
    have h8 : 0 < 1 / (8 * (l.length : ℝ)) := by
      have : (0 : ℝ) < l.length := Nat.cast_pos.2 a.1.pos
      positivity
    rw [iSup_pos rfl]
    simp only [faceStrand]
    rw [← Figure.map_sup, ← axisFigure_union]
    congr 2
    rcases sense_eq_or l[a.1.1] a.2 with h | h <;> rw [h] at hgap <;>
      simp only [faceSpan, endSpan, faceLevel, hp, Option.elim, h,
        show (-1 : ℝ) ≠ 1 by norm_num, if_true, if_false] at hgap ⊢
    · rw [union_comm]
      exact (Icc_union_Icc_eq_Icc hε (by linarith)).symm
    · rw [sub_zero]
      exact (Icc_union_Icc_eq_Icc (by linarith) (by linarith)).symm

variable (coupon : Fin l.length → Arrow C)
  (hS : ∀ m, IsStraightening (slope (r m)) (δ m) (S m))
  (hcut : ∀ m : Fin l.length,
    IsCut (r m) (flipCorner (c (((m : ℕ) + 1 / 2) / l.length)) l[m.1]))
  (hwindow : ∀ (m : Fin l.length) (t : ℝ),
    |(l.length : ℝ) * t - ((m : ℕ) + 1 / 2)| ≤ 1 / 10 → c t = c (((m : ℕ) + 1 / 2) / l.length))

include hS hcut hwindow

/-- **The straight picture leg by leg.** -/
theorem straightFigure_eq_legs {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / (4 * l.length))
    {e : Fin l.length × Fin 4 → ℝ} (he : ∀ a, 0 < e a) :
    straightFigure c T l S obj coupon col =
      ((⨆ a : Fin l.length × Fin 4, curveFigureOn (Icc 0 1) (legCurve c l S δ ε a)
          (legNormal c l S δ ε e a) (outward (leaves l[a.1.1] a.2)) (obj a.1 a.2)) ⊔
        ⨆ (a : Fin l.length × Fin 4) (_ : partner l a = none),
          faceStrand c l obj a (endSpan l ε a)) ⊔
        spiderSquares c l S coupon := by
  set leg : Fin l.length × Fin 4 → Figure C := fun a =>
    (curveFigureOn (Ico 0 1) (DualModel.leg a.2) (DualModel.legFraming a.2)
      (outward (leaves l[a.1.1] a.2)) (obj a.1 a.2)).map
        (spider (c (((a.1 : ℕ) + 1 / 2) / l.length)) l[a.1.1] (S a.1) l.length a.1) with hleg
  set Q : Fin l.length → Figure C := fun m =>
    (∅, {(spider (c (((m : ℕ) + 1 / 2) / l.length)) l[m.1] (S m) l.length m ∘
      unitSquare.domRestrict fun q =>
        DualModel.square (q.1, if l[m.1].positive then q.2 else 1 - q.2), coupon m)}) with hQ
  have hbranch : ∀ a : Fin l.length × Fin 4, curveFigureOn (Icc 0 1) (legCurve c l S δ ε a)
      (legNormal c l S δ ε e a) (outward (leaves l[a.1.1] a.2)) (obj a.1 a.2) =
        leg a ⊔ faceStrand c l obj a
          (faceSpan l[a.1.1] l.length a.1.1 a.2 (faceLevel l ε a)) := fun a =>
    curveFigureOn_branch hc (hS a.1) a.1.pos (hcut a.1) (hwindow a.1) _ _ (he a)
      (faceLevel_gap hvalid hε' a)
  have hpiece : ∀ m : Fin l.length,
      Figure.map (spider (c (((m : ℕ) + 1 / 2) / l.length)) l[m.1] (S m) l.length m)
        (DualModel.pieceFigure l[m.1].positive (obj m) (coupon m)) =
      (⨆ j, leg (m, j)) ⊔ Q m := by
    intro m
    refine Prod.ext ?_ ?_
    · show (Figure.map _ _).1 = (⨆ j, Figure.map _ _).1 ∪ ∅
      simp only [union_empty, Prod.fst_iSup, iSup_eq_iUnion, Figure.map]
      rw [show (DualModel.pieceFigure l[m.1].positive (obj m) (coupon m)).1 =
        ⋃ j, (curveFigureOn (Ico 0 1) (DualModel.leg j) (DualModel.legFraming j)
          (outward (leaves l[m.1] j)) (obj m j)).1 from ?_, image_iUnion]
      ext z
      simp only [DualModel.pieceFigure, curveFigureOn, mem_iUnion, leaves, mem_ofPred_eq]
    · simp [hleg, hQ, Figure.map, Prod.snd_iSup, DualModel.pieceFigure]
  have hsquares : (⨆ m, Q m) = spiderSquares c l S coupon :=
    Prod.ext (by simp [hQ, spiderSquares, Prod.fst_iSup])
      (by simp [hQ, spiderSquares, Prod.snd_iSup, iUnion_singleton_eq_range])
  rw [straightFigure, iSup_lane_eq_faceStrand hvalid hc hcover col obj hloCol hhiCol]
  simp only [hpiece, faceStrand_split hvalid obj hε hε', hbranch, iSup_sup_eq,
    iSup_prod (f := fun a => leg a), hsquares, sup_assoc]
  exact congrArg _ (by rw [sup_comm, sup_assoc])

end Spans

end Picture

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
