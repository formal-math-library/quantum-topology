/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.FRS.Sketch.DepthFraming
import Canon.Lemmas.RibbonGraph.Assembly
import Canon.Lemmas.RibbonGraph.EvalLaws.Relabel

/-!
# Passages of framings from the pieces of the ribbons

When the ribbons of an assembly are single pieces or two pieces joined at their ends, each piece
has its framing in front where it is seen along it but for at most one passage through the back,
and of two joined pieces one has none, every ribbon has at most one passage.

## Main definitions

* `RibbonGraphB.IsInFront`, `RibbonGraphB.HasPassage`: the conditions on a framed curve.

## Main results

* `RibbonGraphB.Assembly.front_or_passage`: the condition on the ribbons.
* `RibbonGraphB.Diagram.front_or_passage_relabel`: it holds for ribbons numbered and run otherwise.
-/

open CategoryTheory MonoidalCategory Set
open DefectTQFT.FRS (depthCoord re_depthCoord im_depthCoord)

universe v u

noncomputable section

namespace RibbonGraphB

/-- Where a framed curve is seen along its framing, the framing is in front. -/
def IsInFront (γ ν : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, (depthCoord (deriv γ s) (ν s)).im = 0 →
    0 < (depthCoord (deriv γ s) (ν s)).re

/-- Outside an interval the framing is in front, inside behind, and at the ends of the interval
it is on one side. -/
def HasPassage (γ ν : ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ b < 1 ∧
    0 < (depthCoord (deriv γ a) (ν a)).im * (depthCoord (deriv γ b) (ν b)).im ∧
    (∀ s ∈ Icc a b, (depthCoord (deriv γ s) (ν s)).im = 0 →
      (depthCoord (deriv γ s) (ν s)).re < 0) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, s ∉ Icc a b → (depthCoord (deriv γ s) (ν s)).im = 0 →
      0 < (depthCoord (deriv γ s) (ν s)).re

/-- A multiple of the velocity scales the two coordinates. -/
theorem re_im_depthCoord_smul (k : ℝ) (T ν : ℝ × ℝ × ℝ) :
    (depthCoord (k • T) ν).re = k ^ 2 * (depthCoord T ν).re ∧
      (depthCoord (k • T) ν).im = k * (depthCoord T ν).im := by
  constructor <;>
    simp only [re_depthCoord, im_depthCoord, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- A curve framed in depth is in front where it is seen. -/
theorem isInFront_depth {γ : ℝ → ℝ × ℝ × ℝ} (h : ∀ s ∈ Icc (0 : ℝ) 1, (deriv γ s).2 ≠ 0) :
    IsInFront γ fun _ => (1, 0, 0) := fun s hs _ => by
  have h₀ : (deriv γ s).2.1 ^ 2 + (deriv γ s).2.2 ^ 2 ≠ 0 := fun e => h s hs <| by
    obtain ⟨e₁, e₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 e
    exact Prod.ext (sq_eq_zero_iff.1 e₁) (sq_eq_zero_iff.1 e₂)
  simp only [re_depthCoord]
  simpa using (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne h₀.symm

/-- Run the other way the two coordinates are conjugated. -/
theorem re_im_depthCoord_flipParam (γ ν : ℝ → ℝ × ℝ × ℝ) (f : Bool) (s : ℝ) :
    (depthCoord (deriv (fun u => γ (flipParam f u)) s) (ν (flipParam f s))).re =
        (depthCoord (deriv γ (flipParam f s)) (ν (flipParam f s))).re ∧
      (depthCoord (deriv (fun u => γ (flipParam f u)) s) (ν (flipParam f s))).im =
        outward (!f) * (depthCoord (deriv γ (flipParam f s)) (ν (flipParam f s))).im := by
  rw [deriv_comp_flipParam]
  obtain ⟨e₁, e₂⟩ := re_im_depthCoord_smul (outward (!f)) (deriv γ (flipParam f s))
    (ν (flipParam f s))
  exact ⟨e₁.trans (by cases f <;> simp [outward]), e₂⟩

/-- A curve in front stays so when it is run the other way. -/
theorem IsInFront.flipParam {γ ν : ℝ → ℝ × ℝ × ℝ} (h : IsInFront γ ν) (f : Bool) :
    IsInFront (fun s => γ (flipParam f s)) fun s => ν (flipParam f s) := fun s hs him => by
  obtain ⟨e₁, e₂⟩ := re_im_depthCoord_flipParam γ ν f s
  rw [e₂, mul_eq_zero] at him
  rw [e₁]
  exact h _ (flipParam_mem_Icc hs) (him.resolve_left (by cases f <;> simp [outward]))

/-- A passage stays one when the curve is run the other way. -/
theorem HasPassage.flipParam {γ ν : ℝ → ℝ × ℝ × ℝ} (h : HasPassage γ ν) (f : Bool) :
    HasPassage (fun s => γ (flipParam f s)) fun s => ν (flipParam f s) := by
  cases f
  · exact h
  obtain ⟨a, b, ha, hb, hpos, hin, hout⟩ := h
  have e := re_im_depthCoord_flipParam γ ν true
  simp only [Bool.not_true, flipParam_true] at e
  simp only [outward, Bool.false_eq_true, if_false, neg_one_mul] at e
  refine ⟨1 - b, 1 - a, by linarith, by linarith, ?_, fun s hs him => ?_, fun s hs hns him => ?_⟩
  · show 0 < (depthCoord (deriv (fun u => γ (1 - u)) (1 - b)) (ν (1 - (1 - b)))).im *
      (depthCoord (deriv (fun u => γ (1 - u)) (1 - a)) (ν (1 - (1 - a)))).im
    rw [(e _).2, (e _).2, sub_sub_cancel, sub_sub_cancel]
    linarith
  · simp only [flipParam_true, (e _).1, (e _).2, neg_eq_zero] at him ⊢
    exact hin _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ him
  · simp only [flipParam_true, (e _).1, (e _).2, neg_eq_zero] at him ⊢
    exact hout _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
      (fun h => hns ⟨by linarith [h.2], by linarith [h.1]⟩) him

namespace Assembly

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A D : Boundary C} {P K : Type} [Finite P] [Finite K] (T : Assembly A D P K)

variable {T} in
/-- With free first ends a chain has at most two pieces. -/
theorem len_le_two (hfree : ∀ p, T.M.mate (p, false) = (p, false)) (R : T.M.Chain) :
    T.M.len R ≤ 2 ∧ (T.M.len R = 2 →
      T.M.mate ((T.M.piece R 0).1, true) = ((T.M.piece R 1).1, true)) := by
  have hne : ∀ i j, i < T.M.len R → j < T.M.len R → i ≠ j →
      (T.M.piece R i).1 ≠ (T.M.piece R j).1 :=
    fun i j hi hj hij e => hij (T.M.piece_fst_injective _ hi hj e)
  have h₁ : 1 < T.M.len R →
      (T.M.piece R 0).2 = false ∧ T.M.mate ((T.M.piece R 0).1, true) = ((T.M.piece R 1).1, true) ∧
        (T.M.piece R 1).2 = true := fun h => by
    have e := T.M.piece_succ R 0
    have hn := hne 0 1 (by omega) h (by omega)
    generalize T.M.piece R 0 = x at e hn
    generalize T.M.piece R (0 + 1) = y at e hn ⊢
    obtain ⟨p, b⟩ := x
    obtain ⟨q, c⟩ := y
    cases b with
    | true => exact absurd (congrArg Prod.fst (e.trans (hfree p))).symm hn
    | false =>
      change (q, c) = T.M.mate (p, true) at e
      cases c with
      | false =>
        have := congrArg T.M.mate e
        rw [T.M.mate_mate, hfree] at this
        exact absurd (congrArg Prod.fst this).symm hn
      | true => exact ⟨rfl, e.symm, rfl⟩
  refine ⟨?_, fun h => (h₁ (by omega)).2.1⟩
  by_contra! h
  obtain ⟨-, -, hc⟩ := h₁ (by omega)
  have e := T.M.piece_succ R 1
  have hn := hne 1 2 (by omega) h (by omega)
  generalize T.M.piece R 1 = y at e hn hc
  generalize T.M.piece R (1 + 1) = z at e hn
  obtain ⟨q, c⟩ := y
  obtain rfl : c = true := hc
  exact hn (congrArg Prod.fst (e.trans (hfree q))).symm

/-- **Each ribbon has at most one passage**, when each piece has and of two joined pieces one has
none. -/
theorem front_or_passage (hfree : ∀ p, T.M.mate (p, false) = (p, false))
    (hpiece : ∀ p, IsInFront (T.curve p) (T.frame p) ∨ HasPassage (T.curve p) (T.frame p))
    (hone : ∀ p q, p ≠ q → T.M.mate (p, true) = (q, true) →
      IsInFront (T.curve p) (T.frame p) ∨ IsInFront (T.curve q) (T.frame q))
    (r : Fin (Nat.card T.M.Chain)) :
    IsInFront (T.strand r) (T.framing r) ∨ HasPassage (T.strand r) (T.framing r) := by
  set R := T.chain r
  set L : ℝ := (T.M.len R : ℝ)
  have hL : 0 < L := Nat.cast_pos.2 (T.M.len_pos R)
  let back : ℕ → Bool := fun j => (T.M.piece R j).2
  let pick : ℕ → ℝ → ℝ := fun j u => if back j then 1 - u else u
  let sign : ℕ → ℝ := fun j => L * if back j then -1 else 1
  have hsign : ∀ j, 0 < sign j ^ 2 := fun j => pow_two_pos_of_ne_zero
    (mul_ne_zero hL.ne' (by split_ifs <;> norm_num))
  have pick_pick : ∀ j u, pick j (pick j u) = u := fun j u => by
    simp only [pick]; split_ifs <;> ring
  have value : ∀ j < T.M.len R, ∀ u ∈ Icc (0 : ℝ) 1,
      (depthCoord (deriv (T.strand r) ((j + u) / L)) (T.framing r ((j + u) / L))).re =
          sign j ^ 2 * (depthCoord (deriv (T.curve (T.M.piece R j).1) (pick j u))
            (T.frame (T.M.piece R j).1 (pick j u))).re ∧
        (depthCoord (deriv (T.strand r) ((j + u) / L)) (T.framing r ((j + u) / L))).im =
          sign j * (depthCoord (deriv (T.curve (T.M.piece R j).1) (pick j u))
            (T.frame (T.M.piece R j).1 (pick j u))).im := fun j hj u hu => by
    rw [T.deriv_strand r hj hu, T.framing_apply r hj hu]
    exact re_im_depthCoord_smul _ _ _
  have hfront : ∀ j < T.M.len R,
      IsInFront (T.curve (T.M.piece R j).1) (T.frame (T.M.piece R j).1) → ∀ u ∈ Icc (0 : ℝ) 1,
        (depthCoord (deriv (T.strand r) ((j + u) / L)) (T.framing r ((j + u) / L))).im = 0 →
          0 < (depthCoord (deriv (T.strand r) ((j + u) / L)) (T.framing r ((j + u) / L))).re :=
    fun j hj hf u hu him => by
      obtain ⟨e₁, e₂⟩ := value j hj u hu
      rw [e₂, mul_eq_zero] at him
      rw [e₁]
      exact mul_pos (hsign j) (hf _ (ite_sub_mem_Icc _ hu) (him.resolve_left fun h => by
        have := hsign j
        rw [h] at this
        simp at this))
  by_cases hall : ∀ j < T.M.len R,
      IsInFront (T.curve (T.M.piece R j).1) (T.frame (T.M.piece R j).1)
  · refine Or.inl fun s hs => ?_
    obtain ⟨j, hj, u, hu, rfl, -⟩ := T.exists_local r hs
    exact hfront j hj (hall j hj) u hu
  push Not at hall
  obtain ⟨j, hj, hnot⟩ := hall
  have others : ∀ i < T.M.len R, i ≠ j →
      IsInFront (T.curve (T.M.piece R i).1) (T.frame (T.M.piece R i).1) := fun i hi hij => by
    obtain ⟨hle, htwo⟩ := len_le_two hfree R
    have hm := htwo (by omega)
    have hne : (T.M.piece R 0).1 ≠ (T.M.piece R 1).1 :=
      fun e => by simpa using T.M.piece_fst_injective _ (by omega) (by omega) e
    rcases (show (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hone _ _ hne hm).resolve_left hnot
    · exact (hone _ _ hne hm).resolve_right hnot
  obtain ⟨a, b, ha, hb, hpos, hin, hout⟩ := (hpiece (T.M.piece R j).1).resolve_left hnot
  have hab : a ≤ b := by
    by_contra! hba
    exact hnot fun s hs => hout s hs fun h => (h.1.trans h.2).not_gt hba
  set lo := if back j then 1 - b else a
  set hi := if back j then 1 - a else b
  have hlohi : 0 < lo ∧ lo ≤ hi ∧ hi < 1 := by
    simp only [lo, hi]; split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩
  have mem : ∀ u, u ∈ Icc lo hi ↔ pick j u ∈ Icc a b := fun u => by
    simp only [lo, hi, pick, mem_Icc]
    split_ifs <;> constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have unit : ∀ u ∈ Icc lo hi, u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨hlohi.1.le.trans hu.1, hu.2.trans hlohi.2.2.le⟩
  have hj1 : ((j : ℝ) + 1) ≤ L := by
    simpa [L] using (Nat.cast_le (α := ℝ)).2 (Nat.succ_le_of_lt hj)
  refine Or.inr ⟨(j + lo) / L, (j + hi) / L, ?_, ?_, ?_, fun s hs him => ?_,
    fun s hs hns him => ?_⟩
  · exact div_pos (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]) hL
  · exact (div_lt_one hL).2 (by linarith)
  · rw [(value j hj lo (unit lo ⟨le_rfl, hlohi.2.1⟩)).2,
      (value j hj hi (unit hi ⟨hlohi.2.1, le_rfl⟩)).2]
    have e : pick j lo = (if back j then b else a) ∧ pick j hi = (if back j then a else b) := by
      simp only [pick, lo, hi]; split_ifs <;> constructor <;> ring
    rw [e.1, e.2]
    have := mul_pos (hsign j) hpos
    split_ifs <;> nlinarith
  · have hu : s * L - j ∈ Icc lo hi := by
      obtain ⟨h₁, h₂⟩ := hs
      rw [div_le_iff₀ hL] at h₁
      rw [le_div_iff₀ hL] at h₂
      constructor <;> linarith
    have hs' : s = ((j : ℝ) + (s * L - j)) / L := by field_simp; ring
    rw [hs'] at him ⊢
    obtain ⟨e₁, e₂⟩ := value j hj _ (unit _ hu)
    rw [e₂, mul_eq_zero] at him
    rw [e₁]
    exact mul_neg_of_pos_of_neg (hsign j) (hin _ ((mem _).1 hu) (him.resolve_left fun h => by
      have := hsign j
      rw [h] at this
      simp at this))
  · obtain ⟨i, hi', u, hu, rfl, -⟩ := T.exists_local r hs
    by_cases hij : i = j
    · subst hij
      obtain ⟨e₁, e₂⟩ := value i hi' u hu
      rw [e₂, mul_eq_zero] at him
      rw [e₁]
      refine mul_pos (hsign i) (hout _ (ite_sub_mem_Icc _ hu) (fun h => hns ?_)
        (him.resolve_left fun h => by
          have := hsign i
          rw [h] at this
          simp at this))
      have hmem := (mem u).2 h
      exact ⟨div_le_div_of_nonneg_right (by linarith [hmem.1]) hL.le,
        div_le_div_of_nonneg_right (by linarith [hmem.2]) hL.le⟩
    · exact hfront i hi' (others i hi' hij) u hu him

end Assembly

/-- **The rule of the ribbons is kept** when they are numbered and run in other ways. -/
theorem Diagram.front_or_passage_relabel {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] {A B : Boundary C} {D : Diagram A B} {Γ : RibbonGraphB}
    {col : Γ.Colouring C} (R : D.Relabelling Γ col)
    (h : ∀ q, IsInFront (D.strand q) (D.framing q) ∨ HasPassage (D.strand q) (D.framing q))
    (q : Fin Γ.ribbons) :
    IsInFront ((D.relabel R).strand q) ((D.relabel R).framing q) ∨
      HasPassage ((D.relabel R).strand q) ((D.relabel R).framing q) :=
  (h _).imp (fun h => h.flipParam _) fun h => h.flipParam _

end RibbonGraphB

end
