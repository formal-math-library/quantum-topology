import Canon.CobordismLow.DimensionOne.Proofs.Lists.Walks
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smooth heights of walks

A walk has a smooth height which at the positive integers runs through the levels of its
crossings, in their directions: between two crossings it is a blend of the lines of slope `3 / 4`
through them.  It passes the levels nowhere else and is regular near all levels.

## Main definitions

* `CobordismLow.DimensionOne.crossingLine`: the line through a crossing.
* `CobordismLow.DimensionOne.walkHeight`: the height of a walk.

## Main results

* `CobordismLow.DimensionOne.exists_of_walkHeight_eq`: the height meets levels at crossings only.
* `CobordismLow.DimensionOne.deriv_walkHeight_ne_zero`: the height is regular near the levels.
-/

open Set Real Canon
open scoped ContDiff

namespace CobordismLow.DimensionOne

variable {k : ℕ}

/-- The direction of a crossing. -/
def markDir (p : Lists.Mark k) : ℝ := if p.2 then 1 else -1

/-- The line of slope `3 / 4` through the level of a crossing, in its direction. -/
noncomputable def crossingLine (p : Lists.Mark k) (t : ℝ) : ℝ := p.1 + 3 / 4 * markDir p * t

/-- The height of a walk: it follows the line of a crossing and turns into that of the next. -/
noncomputable def walkHeight : List (Lists.Mark k) → ℝ → ℝ
  | [], _ => 0
  | [p], u => crossingLine p (u - 1)
  | p :: q :: w, u => crossingLine p (u - 1) +
      smoothTransition (u - 1) * (walkHeight (q :: w) (u - 1) - crossingLine p (u - 1))

/-- A crossing and its successor share a slab, not an outer one. -/
def IsStep (p q : Lists.Mark k) : Prop := q.inn = p.out ∧ ¬ Lists.IsEnd k p.out

/-- The steps of a component are steps inside. -/
theorem isChain_of_walk {α : Type*} {a b : ℕ} {w : List (Lists.Crossing k α)}
    (h : Lists.Walk a w b) (hi : ∀ x ∈ w.dropLast, ¬ Lists.IsEnd k x.1.out) :
    (w.map Prod.fst).IsChain IsStep := by
  induction w generalizing a with
  | nil => simp
  | cons p w ih =>
    cases w with
    | nil => simp
    | cons q w =>
      simp only [List.map_cons, List.isChain_cons_cons]
      obtain ⟨-, hq, hw⟩ := h
      exact ⟨⟨hq, hi p (by simp)⟩, ih ⟨hq, hw⟩ fun x hx ↦ hi x (by simp [hx])⟩

/-- A natural number lies between no two consecutive ones. -/
theorem not_natCast_mem_Ioo (i j : ℕ) : (j : ℝ) ∉ Ioo (i : ℝ) (i + 1) := fun h ↦ by
  have h₁ : i < j := by exact_mod_cast h.1
  have h₂ : j < i + 1 := by exact_mod_cast h.2
  omega

/-- A blend of two lines between consecutive crossings of a walk stays within the levels, meets
them only at its ends and is regular near them. -/
theorem blend_cases {p q : Lists.Mark k} (h : IsStep p q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {v d : ℝ}
    (hv : v = crossingLine p t + smoothTransition t * (crossingLine q (t - 1) - crossingLine p t))
    (hd : d = 3 / 4 * markDir p +
      (deriv smoothTransition t * (crossingLine q (t - 1) - crossingLine p t) +
        smoothTransition t * (3 / 4 * markDir q - 3 / 4 * markDir p))) :
    v ∈ Icc 0 (k : ℝ) ∧
      (∀ j : Fin (k + 1), v = j → (t = 0 ∧ j = p.1) ∨ (t = 1 ∧ j = q.1)) ∧
      (∀ j : Fin (k + 1), |v - j| ≤ 1 / 4 → d ≠ 0) := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have hT₀ := smoothTransition.nonneg t
  have hT₁ := smoothTransition.le_one t
  have hT' : 0 ≤ deriv smoothTransition t := smoothTransition.monotone.deriv_nonneg
  -- straight on or back
  have hcases : (q.2 = p.2 ∧ (q.1 : ℝ) = p.1 + markDir p) ∨
      (q.2 = (!p.2) ∧ (q.1 : ℝ) = p.1 ∧ if p.2 then (p.1 : ℝ) + 1 ≤ k else 1 ≤ (p.1 : ℝ)) := by
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨⟨i, hi⟩, b⟩ := p
    obtain ⟨⟨i', hi'⟩, b'⟩ := q
    simp only [Lists.Mark.inn, Lists.Mark.out, Lists.IsEnd, not_or] at h₁ h₂
    cases b <;> cases b' <;> simp [markDir] at h₁ h₂ ⊢
    · rw [← h₁]; push_cast; ring
    · exact ⟨by exact_mod_cast h₁, by exact_mod_cast (show 1 ≤ i by omega)⟩
    · exact ⟨by exact_mod_cast h₁, by exact_mod_cast (show i + 1 ≤ k by omega)⟩
    · rw [h₁]; push_cast; ring
  have hk : ∀ j : Fin (k + 1), 0 ≤ (j : ℝ) ∧ (j : ℝ) ≤ k := fun j ↦
    ⟨Nat.cast_nonneg _, Nat.cast_le.2 (Fin.is_le j)⟩
  -- a point strictly between a level and its neighbour is no level
  have hlevel : ∀ A : ℝ, v = p.1 + markDir p * A → 0 ≤ A → A ≤ 1 → ∀ j : Fin (k + 1), v = j →
      A = 0 ∨ A = 1 := by
    intro A hA h0 h1 j hj
    by_contra hne
    obtain ⟨hne₀, hne₁⟩ := not_or.1 hne
    have h0' : 0 < A := lt_of_le_of_ne h0 (Ne.symm hne₀)
    have h1' : A < 1 := lt_of_le_of_ne h1 hne₁
    cases hb : p.2 <;> simp only [markDir, hb, if_true, Bool.false_eq_true, if_false] at hA
    · exact not_natCast_mem_Ioo j p.1 ⟨by linarith, by linarith⟩
    · exact not_natCast_mem_Ioo p.1 j ⟨by linarith, by linarith⟩
  rcases hcases with ⟨hs, hq⟩ | ⟨hs, hq, hbound⟩
  · -- straight on
    have hdir : markDir q = markDir p := by simp [markDir, hs]
    set A := 3 / 4 * t + 1 / 4 * smoothTransition t
    have hvA : v = p.1 + markDir p * A := by
      simp only [hv, crossingLine, hdir, hq, A]; ring
    have hdA : d = markDir p * (3 / 4 + 1 / 4 * deriv smoothTransition t) := by
      simp only [hd, crossingLine, hdir, hq]; ring
    have hA₀ : 0 ≤ A := by positivity
    have hA₁ : A ≤ 1 := by simp only [A]; linarith
    refine ⟨?_, fun j hj ↦ ?_, fun j _ ↦ ?_⟩
    · obtain ⟨hp₀, hp₁⟩ := hk p.1
      obtain ⟨hq₀, hq₁⟩ := hk q.1
      rw [hvA]
      cases hb : p.2 <;> simp only [markDir, hb, if_true, Bool.false_eq_true, if_false] at hq ⊢ <;>
        constructor <;> linarith
    · rcases hlevel A hvA hA₀ hA₁ j hj with e | e
      · refine Or.inl ⟨by simp only [A] at e; linarith, Fin.ext (Nat.cast_inj (R := ℝ).1 ?_)⟩
        rw [← hj, hvA, e, mul_zero, add_zero]
      · refine Or.inr ⟨by simp only [A] at e; linarith, Fin.ext (Nat.cast_inj (R := ℝ).1 ?_)⟩
        rw [← hj, hvA, e, mul_one, hq]
    · rw [hdA]
      cases hb : p.2 <;> simp only [markDir, hb, if_true, Bool.false_eq_true, if_false] <;> linarith
  · -- back
    have hdir : markDir q = -markDir p := by cases hb : p.2 <;> simp [markDir, hs, hb]
    set B := t + smoothTransition t * (1 - 2 * t)
    have hB : B = t * (1 - smoothTransition t) + (1 - t) * smoothTransition t := by
      simp only [B]; ring
    have hvB : v = p.1 + markDir p * (3 / 4 * B) := by
      simp only [hv, crossingLine, hdir, hq, B]; ring
    have hdB : d = markDir p * (3 / 4) *
        ((1 - 2 * smoothTransition t) + deriv smoothTransition t * (1 - 2 * t)) := by
      simp only [hd, crossingLine, hdir, hq]; ring
    have hB₀ : 0 ≤ B := by rw [hB]; nlinarith
    have hB₁ : B ≤ 1 := by rw [hB]; nlinarith
    refine ⟨?_, fun j hj ↦ ?_, fun j hj hd₀ ↦ ?_⟩
    · obtain ⟨hp₀, hp₁⟩ := hk p.1
      rw [hvB]
      cases hb : p.2 <;>
        simp only [markDir, hb, if_true, Bool.false_eq_true, if_false] at hbound ⊢ <;>
        constructor <;> linarith
    · rcases hlevel (3 / 4 * B) hvB (by linarith) (by linarith) j hj with e | e
      · have hjp : j = p.1 := Fin.ext (Nat.cast_inj (R := ℝ).1 (by rw [← hj, hvB, e]; ring))
        rcases ht₀.eq_or_lt with e₀ | h₀
        · exact Or.inl ⟨e₀.symm, hjp⟩
        rcases ht₁.eq_or_lt with e₁ | h₁
        · exact Or.inr ⟨e₁, hjp.trans (Fin.ext (Nat.cast_inj (R := ℝ).1 hq.symm))⟩
        · have := smoothTransition.pos_of_pos h₀
          rw [hB] at e
          nlinarith [mul_pos (sub_pos.2 h₁) this,
            mul_nonneg ht₀ (sub_nonneg.2 hT₁)]
      · linarith
    · -- it turns in the middle only
      have hdir₀ : markDir p * (3 / 4) ≠ 0 := by cases hb : p.2 <;> simp [markDir, hb]
      have hz := (mul_eq_zero.1 (hdB ▸ hd₀)).resolve_left hdir₀
      rcases lt_trichotomy t (1 / 2) with h' | h' | h'
      · nlinarith [smoothTransition_lt_half h',
          mul_nonneg hT' (show (0 : ℝ) ≤ 1 - 2 * t by linarith)]
      · have hBh : B = 1 / 2 := by simp only [B, h']; ring
        rw [hvB, hBh, abs_le] at hj
        cases hb : p.2 <;> simp only [markDir, hb, if_true, Bool.false_eq_true, if_false] at hj
        · have := not_natCast_mem_Ioo j p.1
          exact this ⟨by linarith, by linarith⟩
        · exact not_natCast_mem_Ioo p.1 j ⟨by linarith, by linarith⟩
      · nlinarith [smoothTransition_lt_half (show 1 - t < 1 / 2 by linarith),
            smoothTransition_one_sub t,
          mul_nonneg hT' (show (0 : ℝ) ≤ 2 * t - 1 by linarith)]

/-- The height is smooth. -/
theorem contDiff_walkHeight : ∀ w : List (Lists.Mark k), ContDiff ℝ ∞ (walkHeight w)
  | [] => contDiff_const
  | [p] => by
    change ContDiff ℝ ∞ fun u ↦ crossingLine p (u - 1)
    unfold crossingLine; fun_prop
  | p :: q :: w => by
    have := (contDiff_walkHeight (q :: w)).comp (contDiff_id.sub (contDiff_const (c := (1 : ℝ))))
    change ContDiff ℝ ∞ fun u ↦ crossingLine p (u - 1) +
      smoothTransition (u - 1) * (walkHeight (q :: w) (u - 1) - crossingLine p (u - 1))
    unfold crossingLine
    exact (by fun_prop : ContDiff ℝ ∞ fun u : ℝ ↦ (p.1 : ℝ) + 3 / 4 * markDir p * (u - 1)).add
      ((smoothTransition.contDiff.comp (by fun_prop)).mul (this.sub (by fun_prop)))

/-- The derivative of the line of a crossing. -/
theorem hasDerivAt_crossingLine (p : Lists.Mark k) (u : ℝ) :
    HasDerivAt (fun u ↦ crossingLine p (u - 1)) (3 / 4 * markDir p) u := by
  simpa [crossingLine] using
    ((((hasDerivAt_id u).sub_const 1).const_mul (3 / 4 * markDir p)).const_add (p.1 : ℝ))

/-- The derivative of the height of a walk. -/
theorem deriv_walkHeight_cons_cons (p q : Lists.Mark k) (w : List (Lists.Mark k)) (u : ℝ) :
    deriv (walkHeight (p :: q :: w)) u = 3 / 4 * markDir p +
      (deriv smoothTransition (u - 1) * (walkHeight (q :: w) (u - 1) - crossingLine p (u - 1)) +
        smoothTransition (u - 1) *
          (deriv (walkHeight (q :: w)) (u - 1) - 3 / 4 * markDir p)) := by
  have hT : HasDerivAt (fun u ↦ smoothTransition (u - 1)) (deriv smoothTransition (u - 1)) u :=
    ((smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
      (u - 1)).hasDerivAt.comp_sub_const u 1
  have hH : HasDerivAt (fun u ↦ walkHeight (q :: w) (u - 1))
      (deriv (walkHeight (q :: w)) (u - 1)) u :=
    ((contDiff_walkHeight (q :: w)).differentiable (by simp) (u - 1)).hasDerivAt.comp_sub_const u 1
  exact ((hasDerivAt_crossingLine p u).add
    (hT.mul (hH.sub (hasDerivAt_crossingLine p u)))).deriv

/-- Up to the first crossing the height is its line. -/
theorem walkHeight_of_le_one (p : Lists.Mark k) : ∀ (w : List (Lists.Mark k)) {u : ℝ}, u ≤ 1 →
    walkHeight (p :: w) u = crossingLine p (u - 1) ∧
      deriv (walkHeight (p :: w)) u = 3 / 4 * markDir p
  | [], u, _ => ⟨rfl, (hasDerivAt_crossingLine p u).deriv⟩
  | q :: w, u, hu => by
    rw [deriv_walkHeight_cons_cons, walkHeight, smoothTransition.zero_of_nonpos (by linarith),
      deriv_smoothTransition_eq_zero (Or.inl (by linarith))]
    constructor <;> ring

/-- After the second crossing the height is that of the rest of the walk. -/
theorem walkHeight_of_two_le (p q : Lists.Mark k) (w : List (Lists.Mark k)) {u : ℝ} (hu : 2 ≤ u) :
    walkHeight (p :: q :: w) u = walkHeight (q :: w) (u - 1) ∧
      deriv (walkHeight (p :: q :: w)) u = deriv (walkHeight (q :: w)) (u - 1) := by
  rw [deriv_walkHeight_cons_cons, walkHeight, smoothTransition.one_of_one_le (by linarith),
    deriv_smoothTransition_eq_zero (Or.inr (by linarith))]
  constructor <;> ring

/-- Between the first two crossings the height is a blend of their lines. -/
theorem walkHeight_between (p q : Lists.Mark k) (w : List (Lists.Mark k)) {u : ℝ} (hu : u ≤ 2) :
    walkHeight (p :: q :: w) u = crossingLine p (u - 1) + smoothTransition (u - 1) *
        (crossingLine q (u - 1 - 1) - crossingLine p (u - 1)) ∧
      deriv (walkHeight (p :: q :: w)) u = 3 / 4 * markDir p +
        (deriv smoothTransition (u - 1) *
            (crossingLine q (u - 1 - 1) - crossingLine p (u - 1)) +
          smoothTransition (u - 1) * (3 / 4 * markDir q - 3 / 4 * markDir p)) := by
  rw [deriv_walkHeight_cons_cons, walkHeight]
  rw [(walkHeight_of_le_one q w (u := u - 1) (by linarith)).1,
    (walkHeight_of_le_one q w (u := u - 1) (by linarith)).2]
  exact ⟨rfl, rfl⟩

/-- At a crossing the height is its level and goes in its direction. -/
theorem walkHeight_natCast : ∀ (w : List (Lists.Mark k)) (r : ℕ) (hr : r < w.length),
    walkHeight w (r + 1) = (w[r].1 : ℕ) ∧
      deriv (walkHeight w) (r + 1) = 3 / 4 * markDir w[r]
  | p :: w, 0, _ => by simpa [crossingLine] using walkHeight_of_le_one p w (u := 1) le_rfl
  | p :: q :: w, r + 1, hr => by
    have h := walkHeight_natCast (q :: w) r (by simpa using hr)
    have h₂ := walkHeight_of_two_le p q w (u := (r : ℝ) + 2) (by linarith [r.cast_nonneg (α := ℝ)])
    rw [show (r : ℝ) + 2 - 1 = r + 1 by ring] at h₂
    push_cast
    rw [add_assoc, one_add_one_eq_two, List.getElem_cons_succ]
    exact ⟨h₂.1.trans h.1, h₂.2.trans h.2⟩

/-- Before the first crossing. -/
theorem walkHeight_zero (p : Lists.Mark k) (w : List (Lists.Mark k)) :
    walkHeight (p :: w) 0 = p.1 - 3 / 4 * markDir p := by
  rw [(walkHeight_of_le_one p w zero_le_one).1, crossingLine]
  ring

/-- After the last crossing. -/
theorem walkHeight_length_add_one : ∀ (w : List (Lists.Mark k)) (p : Lists.Mark k),
    walkHeight (w ++ [p]) ((w ++ [p]).length + 1) = p.1 + 3 / 4 * markDir p
  | [], p => by simp [walkHeight, crossingLine]
  | [p], q => by
    simp only [List.cons_append, List.nil_append]
    rw [(walkHeight_of_two_le p q [] (by norm_num)).1]
    norm_num [walkHeight, crossingLine]
  | p :: q :: w, x => by
    have h := walkHeight_length_add_one (q :: w) x
    simp only [List.cons_append] at h ⊢
    rw [(walkHeight_of_two_le p q (w ++ [x]) (by simp; linarith [w.length.cast_nonneg (α := ℝ)])).1]
    simpa using h

/-- The height is within the levels from the first crossing to the last. -/
theorem walkHeight_mem_Icc : ∀ {w : List (Lists.Mark k)}, w.IsChain IsStep → ∀ {u : ℝ},
    u ∈ Icc (1 : ℝ) w.length → walkHeight w u ∈ Icc 0 (k : ℝ)
  | [], _, u, hu => absurd (hu.1.trans hu.2) (by simp)
  | [p], _, u, hu => by
    obtain rfl : u = 1 := le_antisymm (by simpa using hu.2) hu.1
    rw [(walkHeight_of_le_one p [] le_rfl).1]
    simp [crossingLine, Fin.is_le]
  | p :: q :: w, h, u, hu => by
    rw [List.isChain_cons_cons] at h
    rcases le_or_gt u 2 with h₂ | h₂
    · exact (blend_cases h.1 ⟨by linarith [hu.1], by linarith⟩ (walkHeight_between p q w h₂).1
        (walkHeight_between p q w h₂).2).1
    · rw [(walkHeight_of_two_le p q w h₂.le).1]
      exact walkHeight_mem_Icc h.2 ⟨by linarith, by have := hu.2; simp at this ⊢; linarith⟩

/-- The height meets the levels only at crossings of them. -/
theorem exists_of_walkHeight_eq : ∀ {w : List (Lists.Mark k)}, w.IsChain IsStep → w ≠ [] →
    ∀ {u : ℝ}, u ∈ Icc (0 : ℝ) (w.length + 1) → ∀ j : Fin (k + 1), walkHeight w u = j →
      ∃ (r : ℕ) (hr : r < w.length), u = r + 1 ∧ w[r].1 = j
  | [], _, h, _, _, _, _ => absurd rfl h
  | [p], _, _, u, hu, j, hj => by
    refine ⟨0, by simp, ?_⟩
    have h₂ : u ≤ 2 := by simpa [one_add_one_eq_two] using hu.2
    simp only [walkHeight, crossingLine] at hj
    suffices u = 1 by
      subst this
      exact ⟨by simp, Fin.ext (by simpa using hj)⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h <;> cases hb : p.2 <;>
      simp only [markDir, hb, if_true, Bool.false_eq_true, if_false] at hj <;>
      first
        | exact not_natCast_mem_Ioo p.1 j ⟨by linarith, by linarith [hu.1]⟩
        | exact not_natCast_mem_Ioo j p.1 ⟨by linarith, by linarith [hu.1]⟩
  | p :: q :: w, h, _, u, hu, j, hj => by
    rw [List.isChain_cons_cons] at h
    rcases lt_or_ge u 1 with h₁ | h₁
    · rw [(walkHeight_of_le_one p _ h₁.le).1, crossingLine] at hj
      exfalso
      cases hb : p.2 <;> simp only [markDir, hb, if_true, Bool.false_eq_true, if_false] at hj
      · exact not_natCast_mem_Ioo p.1 j ⟨by linarith, by linarith [hu.1]⟩
      · exact not_natCast_mem_Ioo j p.1 ⟨by linarith, by linarith [hu.1]⟩
    rcases le_or_gt u 2 with h₂ | h₂
    · rcases (blend_cases h.1 ⟨by linarith, by linarith⟩ (walkHeight_between p q w h₂).1
        (walkHeight_between p q w h₂).2).2.1 j hj with ⟨e, e'⟩ | ⟨e, e'⟩
      · exact ⟨0, by simp, by simp; linarith, e'.symm⟩
      · exact ⟨1, by simp, by norm_num; linarith, e'.symm⟩
    · rw [(walkHeight_of_two_le p q w h₂.le).1] at hj
      obtain ⟨r, hr, e, e'⟩ := exists_of_walkHeight_eq h.2 (by simp)
        ⟨by linarith, by have := hu.2; simp at this ⊢; linarith⟩ j hj
      exact ⟨r + 1, by simpa using hr, by push_cast; linarith, e'⟩

/-- Near a level the height is regular. -/
theorem deriv_walkHeight_ne_zero : ∀ {w : List (Lists.Mark k)}, w.IsChain IsStep → w ≠ [] →
    ∀ {u : ℝ} (j : Fin (k + 1)), |walkHeight w u - j| ≤ 1 / 4 → deriv (walkHeight w) u ≠ 0
  | [], _, h, _, _, _ => absurd rfl h
  | [p], _, _, u, _, _ => by
    have e : deriv (walkHeight [p]) u = 3 / 4 * markDir p := (hasDerivAt_crossingLine p u).deriv
    rw [e]
    cases hb : p.2 <;> simp [markDir, hb]
  | p :: q :: w, h, _, u, j, hj => by
    rw [List.isChain_cons_cons] at h
    rcases lt_or_ge u 1 with h₁ | h₁
    · rw [(walkHeight_of_le_one p _ h₁.le).2]
      cases hb : p.2 <;> simp [markDir, hb]
    rcases le_or_gt u 2 with h₂ | h₂
    · exact (blend_cases h.1 ⟨by linarith, by linarith⟩ (walkHeight_between p q w h₂).1
        (walkHeight_between p q w h₂).2).2.2 j hj
    · rw [(walkHeight_of_two_le p q w h₂.le).1] at hj
      rw [(walkHeight_of_two_le p q w h₂.le).2]
      exact deriv_walkHeight_ne_zero h.2 (by simp) j hj

end CobordismLow.DimensionOne
