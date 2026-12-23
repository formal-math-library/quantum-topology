/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CircleCore.Geometry.Glue
import Canon.Lemmas.CircleCore.Geometry.Part
import Canon.Lemmas.CircleCore.Geometry.Steps

/-!
# Sheets over planar surfaces

A planar surface is cut at some levels. A sheet over it has this surface, beside a plain part,
below its highest level, and at the highest level it has passed everything.

## Main definitions

* `AdditionalLemmas.CircleCore.Stack b`: a planar surface with `b + 1` levels.
* `AdditionalLemmas.CircleCore.Site a`: pits with `a + 1` lines.
* `AdditionalLemmas.CircleCore.Stack.over`: the pits of the sheets over a surface.

## Main results

* `AdditionalLemmas.CircleCore.Stack.exists_over`: there is a sheet over a given surface.
-/

open CategoryTheory HigherBord HigherCat HigherCat.NUpleSimplicialSpace HigherFusion Set Simplicial
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- **A planar surface with levels**: the graph of a function that is regular at the levels. -/
structure Stack (b : ℕ) where
  /-- The surface is the graph of this function. -/
  M : ℝ × ℝ → ℝ
  /-- The levels. -/
  c : Fin (b + 1) → ℝ
  contDiff : ContDiff ℝ ∞ M
  mono : Monotone c
  regular : ∀ j q, M q ∈ Icc (c j) (c j + 1) → ∃ v, fderiv ℝ M q v ≠ 0

/-- **Pits with lines** `t₀ = const` between them, in a part of the plane that a sheet passes. -/
structure Site (a : ℕ) where
  /-- The pits. -/
  pit : Set (ℝ × ℝ)
  /-- The part of the plane that the sheet passes. -/
  ground : Set (ℝ × ℝ)
  /-- What lies before a line. -/
  left : Fin (a + 1) → Set (ℝ × ℝ)
  /-- What lies after a line. -/
  right : Fin (a + 1) → Set (ℝ × ℝ)
  /-- A bound for the coordinate `x`. -/
  R : ℝ
  isCompact : IsCompact pit
  subset : pit ⊆ ground
  bounded : ∃ ρ < R, 0 ≤ ρ ∧ ∀ q ∈ ground, |q.1| ≤ ρ
  left_or_right : ∀ j, ∀ q ∈ pit, q ∈ left j ∨ q ∈ right j

/-- The lines run between the pits. -/
structure Site.IsBetween {a : ℕ} (X : Site a) (d : Fin (a + 1) → ℝ × ℝ) : Prop where
  lt : ∀ j, (d j).1 < (d j).2
  mono : Monotone d
  left : ∀ j, ∀ q ∈ X.left j, q.2 < (d j).1
  right : ∀ j, ∀ q ∈ X.right j, (d j).2 < q.2

/-- The cuts with given lines and levels. -/
def cuts {a b : ℕ} (d : Fin (a + 1) → ℝ × ℝ) (c : Fin (b + 1) → ℝ) :
    ∀ i : Fin 3, Fin (steps a b i + 1) → ℝ × ℝ :=
  Fin.cons d (Fin.cons (fun j => (c j, c j + 1)) (Fin.cons (fun _ => (0, 1)) finZeroElim))

namespace Stack

variable {a b : ℕ} (Z : Stack b) (X : Site a)

/-- **The pits of the sheets over a surface.** -/
def over : Pits (steps a (b + 1)) where
  pit := X.pit
  left := X.left
  right := X.right
  low := Fin.snoc (α := fun _ : Fin (b + 2) => Set (ℝ × ℝ)) (fun _ => ∅) X.ground
  high := Fin.snoc (α := fun _ : Fin (b + 2) => Set (ℝ × ℝ)) (fun _ => X.ground) ∅
  level := Fin.snoc (α := fun _ : Fin (b + 2) => Level X.pit) (fun j =>
    .window X.pit Z.M (Z.c 0) (Z.c (Fin.last b) + 1) (Z.c j) (Z.mono (Fin.zero_le j))
      (add_le_add_left (Z.mono (Fin.le_last j)) 1) fun q _ => Z.regular j q)
      (.passed X.pit)
  R := X.R
  isClosed := X.isCompact.isClosed
  bounded q hq :=
    (X.bounded.choose_spec.2.2 q (X.subset hq)).trans X.bounded.choose_spec.1.le
  left_or_right := X.left_or_right

@[simp]
theorem over_low_last : (Z.over X).low (Fin.last (b + 1)) = X.ground := by
  simp [over]

@[simp]
theorem over_low_castSucc (j : Fin (b + 1)) : (Z.over X).low j.castSucc = ∅ := by
  simp [over]

@[simp]
theorem over_high_last : (Z.over X).high (Fin.last (b + 1)) = ∅ := by
  simp [over]

@[simp]
theorem over_high_castSucc (j : Fin (b + 1)) : (Z.over X).high j.castSucc = X.ground := by
  simp [over]

@[simp]
theorem over_level_last : (Z.over X).level (Fin.last (b + 1)) = .passed X.pit := by
  simp [over]

@[simp]
theorem over_level_castSucc (j : Fin (b + 1)) : (Z.over X).level j.castSucc =
    .window X.pit Z.M (Z.c 0) (Z.c (Fin.last b) + 1) (Z.c j) (Z.mono (Fin.zero_le j))
      (add_le_add_left (Z.mono (Fin.le_last j)) 1) fun q _ => Z.regular j q := by
  simp [over]

variable {Z X}

theorem monotone_snoc {c : Fin (b + 1) → ℝ} (hc : Monotone c) {C : ℝ} (h : c (Fin.last b) ≤ C) :
    Monotone (Fin.snoc (α := fun _ => ℝ) c C : Fin (b + 2) → ℝ) := by
  refine Fin.monotone_iff_le_succ.2 fun i => ?_
  induction i using Fin.lastCases with
  | last => simpa using h
  | cast i =>
    simpa [Fin.succ_castSucc, -Fin.castSucc_succ] using hc (Fin.castSucc_lt_succ (i := i)).le

/-- **There is a sheet over a surface**, and it may have any large slope `r`. -/
theorem eventually_exists_over {d : Fin (a + 1) → ℝ × ℝ} (hd : X.IsBetween d) {K : Set (ℝ × ℝ)}
    (hK : IsClosed K) (hKX : K ⊆ interior X.pit)
    (hZ : ∀ q ∈ X.pit, Z.M q ≤ Z.c (Fin.last b) + 1 → q ∈ interior K) :
    ∀ᶠ r in Filter.atTop, ∃ u, IsGlued X.pit K Z.M (Z.c 0 + X.R * r) r u ∧
      (Z.over X).IsSurface (cuts d (Fin.snoc Z.c (Z.c 0 + 2 * X.R * r - 1)), u) := by
  obtain ⟨ρ, hρ, h0, hX⟩ := X.bounded
  obtain ⟨S, hS⟩ : ∃ S : ℝ, ∀ q ∈ X.pit, |Z.M q| ≤ S :=
    X.isCompact.exists_bound_of_continuousOn Z.contDiff.continuous.continuousOn
  filter_upwards [Filter.eventually_gt_atTop 0,
    (Filter.tendsto_id.atTop_mul_const (sub_pos.2 hρ)).eventually_gt_atTop
      (Z.c (Fin.last b) + 1 - Z.c 0), (Filter.tendsto_id.atTop_mul_const
        (sub_pos.2 hρ)).eventually_gt_atTop 1, (Filter.tendsto_id.atTop_mul_const
          (h0.trans_lt hρ)).eventually_gt_atTop (S + 1 + |Z.c 0|)] with r hr h1 h2 h3
  simp only [id] at h1 h2 h3
  obtain ⟨u, hu⟩ := exists_glue Z.contDiff hK hKX (Z.c 0 + X.R * r) r
  have hx {q : ℝ × ℝ} (hq : q ∈ X.ground) : |r * q.1| ≤ r * ρ := by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (hX q hq) hr.le
  have hhigh (j : Fin (b + 1)) {q : ℝ × ℝ} (hq : q ∈ X.ground) :
      Z.c j + 1 < Z.c 0 + X.R * r - r * q.1 := by
    have h4 := (abs_le.1 (hx hq)).2
    have h5 := Z.mono (Fin.le_last j)
    nlinarith
  have hlow {q : ℝ × ℝ} (hq : q ∈ X.ground) :
      Z.c 0 + X.R * r - r * q.1 < Z.c 0 + 2 * X.R * r - 1 := by
    have h4 := (abs_le.1 (hx hq)).1
    nlinarith
  have hS' {q : ℝ × ℝ} (hq : q ∈ X.pit) : Z.M q < Z.c 0 + 2 * X.R * r - 1 := by
    have h4 := (abs_le.1 (hS q hq)).2
    have h5 := neg_abs_le (Z.c 0)
    have h6 := (abs_nonneg _).trans (hS q hq)
    nlinarith [abs_nonneg (Z.c 0)]
  have hc : Z.c (Fin.last b) ≤ Z.c 0 + 2 * X.R * r - 1 := by
    nlinarith
  let C : Fin (b + 2) → ℝ := Fin.snoc (α := fun _ => ℝ) Z.c (Z.c 0 + 2 * X.R * r - 1)
  have e (j : Fin (b + 1)) : C j.castSucc = Z.c j := Fin.snoc_castSucc (α := fun _ => ℝ) _ _ _
  have e' : C (Fin.last _) = Z.c 0 + 2 * X.R * r - 1 := Fin.snoc_last (α := fun _ => ℝ) _ _
  have h₁ (j : Fin (b + 2)) : (∀ q ∈ (Z.over X).low j, Z.c 0 + X.R * r - r * q.1 < C j) ∧
      ∀ q ∈ (Z.over X).high j, C j + 1 < Z.c 0 + X.R * r - r * q.1 := by
    induction j using Fin.lastCases with
    | last =>
      rw [over_low_last, over_high_last, e']
      exact ⟨fun q hq => hlow hq, fun q hq => hq.elim⟩
    | cast j =>
      rw [over_low_castSucc, over_high_castSucc, e]
      exact ⟨fun q hq => hq.elim, fun q hq => hhigh j hq⟩
  have h₂ (j : Fin (b + 2)) : (C j, u) ∈ ((Z.over X).level j).carrier := by
    induction j using Fin.lastCases with
    | last =>
      rw [over_level_last, e']
      exact fun q hq => hu.lt (hlow (X.subset hq)) (hS' hq)
    | cast j =>
      rw [over_level_castSucc, e]
      exact ⟨rfl, hu.agree (Z.contDiff.differentiable (by simp))
        ((Z.mono (Fin.zero_le _)).trans (lt_add_one _).le) hZ
        fun q hq _ => hhigh (Fin.last b) (X.subset hq)⟩
  have h₃ : Z.c 0 + X.R * r - C 0 ≤ X.R * r := by
    rw [show C 0 = Z.c 0 from e 0, add_sub_cancel_left]
  have h₄ : C (Fin.last _) + 1 - (Z.c 0 + X.R * r) ≤ X.R * r := by
    rw [e']
    exact le_of_eq (by ring)
  exact ⟨u, hu,
    { contDiff := hu.contDiff
      lt := hd.lt
      mono := hd.mono
      two := rfl
      one := fun _ => rfl
      mono_one := fun i j h => ⟨monotone_snoc Z.mono hc h,
        add_le_add_left (monotone_snoc Z.mono hc h) 1⟩
      left := hd.left
      right := hd.right
      sheet := ⟨Z.c 0 + X.R * r, r, hr, h₃, h₄, hu.eq_sheet, h₁⟩
      level := h₂ }⟩

end Stack

end AdditionalLemmas.CircleCore

end
