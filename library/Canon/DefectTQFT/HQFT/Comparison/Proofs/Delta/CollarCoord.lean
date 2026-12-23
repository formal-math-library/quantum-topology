/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Model.Plane
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.Pattern

/-!
# The four tetrahedra between a triangle and its subdivision

Over a triangle lie the tetrahedron that stars it at its centre and, for every side, the one on
the side, the centre and the middle of the side.  A point of them is known by its place in the
triangle and its height, the weight on the centre and the middle.  The height runs from `0` to the
least plus twice the middle weight of the place, so only the corners do not move.

## Main definitions

* `FieldTheoryResults.DeltaSurface.collarBase`, `collarHeight`: place and height.
* `FieldTheoryResults.DeltaSurface.collarTop`: the largest height over a place.

## Main results

* `FieldTheoryResults.DeltaSurface.collarHeight_mem`, `exists_collar_eq`: the points are those heights.
* `FieldTheoryResults.DeltaSurface.collar_injective`, `collar_eq_star_side`: and known by them.
* `FieldTheoryResults.DeltaSurface.collarHeight_eq_iff`: open points at the two ends.
-/

open Set Function
open FieldTheoryResults.Orbifold (spanMap spanMap_apply)

noncomputable section

namespace FieldTheoryResults.DeltaSurface

theorem mk_apply {ι : Type*} [Fintype ι] (f : ι → ℝ) (h : f ∈ stdSimplex ℝ ι) (i : ι) :
    (⟨f, h⟩ : stdSimplex ℝ ι) i = f i := rfl

theorem map_perm_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι)
    (x : stdSimplex ℝ ι) (i : ι) : stdSimplex.map σ x i = x (σ.symm i) := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_eq_single (σ.symm i)]
  · exact fun b hb hne => absurd ((Equiv.eq_symm_apply σ).2 (Finset.mem_filter.1 hb).2) hne
  · intro hn
    simp at hn

/-- The middle of the side opposite `m`. -/
def sideMiddlePoint (m : Fin 3) : stdSimplex ℝ (Fin 3) :=
  ⟨fun r => if r = m then 0 else 2⁻¹, fun r => by dsimp only; split_ifs <;> norm_num, by
    fin_cases m <;> simp [Fin.sum_univ_three] <;> norm_num⟩

/-- The centre of the triangle. -/
def centrePoint : stdSimplex ℝ (Fin 3) :=
  ⟨fun _ => 3⁻¹, fun _ => by norm_num, by simp⟩

@[simp]
theorem centrePoint_apply (r : Fin 3) : centrePoint r = 3⁻¹ := rfl

@[simp]
theorem sideMiddlePoint_apply (m r : Fin 3) :
    sideMiddlePoint m r = if r = m then 0 else 2⁻¹ := rfl

/-- The places of the corners of the four tetrahedra. -/
def collarCorner : Option (Fin 3) → Fin 4 → stdSimplex ℝ (Fin 3)
  | none => ![stdSimplex.vertex 0, stdSimplex.vertex 1, stdSimplex.vertex 2, centrePoint]
  | some m => ![stdSimplex.vertex (m.succAbove 0), stdSimplex.vertex (m.succAbove 1), centrePoint,
      sideMiddlePoint m]

/-- The place of a point of a tetrahedron. -/
def collarBase (p : Option (Fin 3)) : C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 3)) :=
  spanMap (collarCorner p)

/-- The height of a point of a tetrahedron: the weight on the new corners. -/
def collarHeight : Option (Fin 3) → stdSimplex ℝ (Fin 4) → ℝ
  | none, y => y 3
  | some _, y => y 2 + y 3

theorem continuous_collarHeight (p : Option (Fin 3)) : Continuous (collarHeight p) := by
  cases p with
  | none => exact (continuous_apply 3).comp continuous_subtype_val
  | some m =>
    exact ((continuous_apply 2).comp continuous_subtype_val).add
      ((continuous_apply 3).comp continuous_subtype_val)

/-- The largest height over a place: its least weight and twice the middle one. -/
def collarTop (x : stdSimplex ℝ (Fin 3)) : ℝ :=
  2 - min (x 0) (min (x 1) (x 2)) - 2 * max (x 0) (max (x 1) (x 2))

/-- The top does not see the names of the corners. -/
theorem collarTop_map (σ : Equiv.Perm (Fin 3)) (x : stdSimplex ℝ (Fin 3)) :
    collarTop (stdSimplex.map σ x) = collarTop x := by
  have h : ∀ i, stdSimplex.map σ x i = x (σ.symm i) := map_perm_apply σ x
  simp only [collarTop, h]
  have key : ∀ (f : Fin 3 → ℝ) (τ : Equiv.Perm (Fin 3)),
      min (f (τ 0)) (min (f (τ 1)) (f (τ 2))) = min (f 0) (min (f 1) (f 2)) ∧
        max (f (τ 0)) (max (f (τ 1)) (f (τ 2))) = max (f 0) (max (f 1) (f 2)) := by
    intro f τ
    have hτ : (τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 2) ∨ (τ 0 = 0 ∧ τ 1 = 2 ∧ τ 2 = 1) ∨
        (τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 2) ∨ (τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0) ∨
        (τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1) ∨ (τ 0 = 2 ∧ τ 1 = 1 ∧ τ 2 = 0) := by
      revert τ
      decide
    rcases hτ with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
      simp only [a, b, c] <;> constructor <;>
      simp only [min_comm, min_left_comm, min_assoc, max_comm, max_left_comm, max_assoc]
  obtain ⟨hmin, hmax⟩ := key (fun i => x i) σ.symm
  rw [hmin, hmax]

theorem collarBase_star (y : stdSimplex ℝ (Fin 4)) (r : Fin 3) :
    collarBase none y r = y r.castSucc + y 3 / 3 := by
  rw [collarBase, spanMap_apply]
  fin_cases r <;> simp [collarCorner, Fin.sum_univ_four] <;> ring

theorem collarBase_side (y : stdSimplex ℝ (Fin 4)) (m : Fin 3) :
    collarBase (some m) y m = y 2 / 3 ∧
      collarBase (some m) y (m.succAbove 0) = y 0 + y 2 / 3 + y 3 / 2 ∧
      collarBase (some m) y (m.succAbove 1) = y 1 + y 2 / 3 + y 3 / 2 := by
  simp only [collarBase, spanMap_apply]
  fin_cases m <;>
    simp [collarCorner, Fin.sum_univ_four,
      Fin.succAbove, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] <;>
    refine ⟨?_, ?_, ?_⟩ <;> ring

theorem sum_four (y : stdSimplex ℝ (Fin 4)) : y 0 + y 1 + y 2 + y 3 = 1 := by
  have h : ∑ i, y i = 1 := stdSimplex.sum_eq_one y
  rwa [Fin.sum_univ_four] at h

/-- A weight of a place and twice another that is not above the third. -/
theorem le_collarTop (x : stdSimplex ℝ (Fin 3)) (m : Fin 3) (h₀ : x m ≤ x (m.succAbove 0))
    (h₁ : x m ≤ x (m.succAbove 1)) :
    collarTop x = x m + 2 * min (x (m.succAbove 0)) (x (m.succAbove 1)) := by
  have hs := DefectTQFT.SurgeryHQFT.OpenBook.Model.sum_simplex x
  fin_cases m <;>
    simp [Fin.succAbove, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at h₀ h₁ ⊢ <;>
    simp only [collarTop, min_def, max_def] <;> split_ifs <;> linarith

theorem side_le (y : stdSimplex ℝ (Fin 4)) (m : Fin 3) :
    collarBase (some m) y m ≤ collarBase (some m) y (m.succAbove 0) ∧
      collarBase (some m) y m ≤ collarBase (some m) y (m.succAbove 1) := by
  obtain ⟨hm, ha, hb⟩ := collarBase_side y m
  rw [hm, ha, hb]
  have h0 := stdSimplex.zero_le y
  constructor <;> linarith [h0 0, h0 1, h0 3]

/-- The top over a point of a side tetrahedron. -/
theorem collarTop_side (y : stdSimplex ℝ (Fin 4)) (m : Fin 3) :
    collarTop (collarBase (some m) y) = y 2 + y 3 + 2 * min (y 0) (y 1) := by
  rw [le_collarTop _ m (side_le y m).1 (side_le y m).2]
  obtain ⟨hm, ha, hb⟩ := collarBase_side y m
  rw [hm, ha, hb]
  simp only [min_def]
  split_ifs <;> linarith

/-- A least weight exists. -/
theorem exists_least (x : stdSimplex ℝ (Fin 3)) :
    ∃ m : Fin 3, x m ≤ x (m.succAbove 0) ∧ x m ≤ x (m.succAbove 1) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ (fun i => x i) Finset.univ_nonempty
  exact ⟨m, hm _ (Finset.mem_univ _), hm _ (Finset.mem_univ _)⟩

theorem star_le_collarTop (y : stdSimplex ℝ (Fin 4)) (m : Fin 3)
    (h₀ : collarBase none y m ≤ collarBase none y (m.succAbove 0))
    (h₁ : collarBase none y m ≤ collarBase none y (m.succAbove 1)) :
    collarTop (collarBase none y) =
      y 3 + y m.castSucc + 2 * min (y (m.succAbove 0).castSucc) (y (m.succAbove 1).castSucc) := by
  rw [le_collarTop _ m h₀ h₁]
  simp only [collarBase_star, min_add_add_right]
  ring

/-- **The height lies between `0` and the top.** -/
theorem collarHeight_mem (p : Option (Fin 3)) (y : stdSimplex ℝ (Fin 4)) :
    0 ≤ collarHeight p y ∧ collarHeight p y ≤ collarTop (collarBase p y) := by
  have h0 := stdSimplex.zero_le y
  cases p with
  | none =>
    refine ⟨h0 3, ?_⟩
    obtain ⟨m, hm⟩ := exists_least (collarBase none y)
    rw [star_le_collarTop y m hm.1 hm.2]
    simp only [collarHeight]
    linarith [h0 m.castSucc, le_min (h0 (m.succAbove 0).castSucc) (h0 (m.succAbove 1).castSucc)]
  | some m =>
    rw [collarTop_side]
    simp only [collarHeight]
    exact ⟨add_nonneg (h0 2) (h0 3), by linarith [le_min (h0 0) (h0 1)]⟩

/-- **Every height between `0` and the top occurs.** -/
theorem exists_collar_eq (x : stdSimplex ℝ (Fin 3)) (h : ℝ) (h₀ : 0 ≤ h) (h₁ : h ≤ collarTop x) :
    ∃ p y, collarBase p y = x ∧ collarHeight p y = h := by
  obtain ⟨m, hm₀, hm₁⟩ := exists_least x
  have hs := DefectTQFT.SurgeryHQFT.OpenBook.Model.sum_simplex x
  by_cases hh : h ≤ 3 * x m
  · have hle : ∀ r, x m ≤ x r := fun r => by
      rcases Fin.eq_self_or_eq_succAbove m r with rfl | ⟨i, rfl⟩
      · exact le_rfl
      · fin_cases i
        exacts [hm₀, hm₁]
    have hmem : ![x 0 - h / 3, x 1 - h / 3, x 2 - h / 3, h] ∈ stdSimplex ℝ (Fin 4) := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> simp <;> linarith [hle 0, hle 1, hle 2]
      · simp [Fin.sum_univ_four]; linarith
    refine ⟨none, ⟨_, hmem⟩, stdSimplex.ext (funext fun r => (collarBase_star _ r).trans ?_), rfl⟩
    simp only [mk_apply]
    fin_cases r <;> simp
  · rw [le_collarTop x m hm₀ hm₁] at h₁
    have hsum : x m + x (m.succAbove 0) + x (m.succAbove 1) = 1 := by
      fin_cases m <;> simp [Fin.succAbove, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] <;>
        linarith
    have ha := min_le_left (x (m.succAbove 0)) (x (m.succAbove 1))
    have hb := min_le_right (x (m.succAbove 0)) (x (m.succAbove 1))
    have hmem : ![x (m.succAbove 0) - x m - (h - 3 * x m) / 2,
        x (m.succAbove 1) - x m - (h - 3 * x m) / 2, 3 * x m, h - 3 * x m] ∈
          stdSimplex ℝ (Fin 4) := by
      have := stdSimplex.zero_le x m
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_four]; linarith
    obtain ⟨e₀, e₁, e₂⟩ := collarBase_side ⟨_, hmem⟩ m
    refine ⟨some m, ⟨_, hmem⟩, stdSimplex.ext (funext fun r => ?_), ?_⟩
    · simp only [mk_apply] at e₀ e₁ e₂
      rcases Fin.eq_self_or_eq_succAbove m r with rfl | ⟨i, rfl⟩
      · exact e₀.trans (by simp)
      · fin_cases i
        · exact e₁.trans (by simp; ring)
        · exact e₂.trans (by simp; ring)
    · simp [collarHeight, mk_apply]

/-- A point of one tetrahedron is known by place and height. -/
theorem collar_injective {p : Option (Fin 3)} {y y' : stdSimplex ℝ (Fin 4)}
    (hb : collarBase p y = collarBase p y') (hh : collarHeight p y = collarHeight p y') :
    y = y' := by
  have hs := sum_four y
  have hs' := sum_four y'
  refine stdSimplex.ext (funext fun i => ?_)
  cases p with
  | none =>
    simp only [collarHeight] at hh
    have e := fun r => (collarBase_star y r).symm.trans
      ((congrArg (fun z : stdSimplex ℝ (Fin 3) => z r) hb).trans (collarBase_star y' r))
    have e0 := e 0; have e1 := e 1; have e2 := e 2
    simp at e0 e1 e2
    fin_cases i <;> simp <;> linarith
  | some m =>
    simp only [collarHeight] at hh
    obtain ⟨a₀, a₁, a₂⟩ := collarBase_side y m
    rw [hb] at a₀ a₁ a₂
    obtain ⟨b₀, b₁, b₂⟩ := collarBase_side y' m
    fin_cases i <;> simp <;> linarith

/-- A common point of the star and a side tetrahedron is on their common face. -/
theorem collar_eq_star_side {m : Fin 3} {y y' : stdSimplex ℝ (Fin 4)}
    (hb : collarBase none y = collarBase (some m) y')
    (hh : collarHeight none y = collarHeight (some m) y') :
    y' 3 = 0 ∧ y m.castSucc = 0 ∧ y (m.succAbove 0).castSucc = y' 0 ∧
      y (m.succAbove 1).castSucc = y' 1 ∧ y 3 = y' 2 := by
  obtain ⟨a₀, a₁, a₂⟩ := collarBase_side y' m
  rw [← hb, collarBase_star] at a₀ a₁ a₂
  have h0 := stdSimplex.zero_le y m.castSucc
  have h3 := stdSimplex.zero_le y' 3
  simp only [collarHeight] at hh
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- A common point of two side tetrahedra has no middle weight. -/
theorem collar_eq_side_side {m m' : Fin 3} (hne : m ≠ m') {y y' : stdSimplex ℝ (Fin 4)}
    (hb : collarBase (some m) y = collarBase (some m') y')
    (hh : collarHeight (some m) y = collarHeight (some m') y') : y 3 = 0 ∧ y' 3 = 0 := by
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne.symm
  obtain ⟨i', hi'⟩ := Fin.exists_succAbove_eq hne
  have hle : ∀ (z : stdSimplex ℝ (Fin 4)) (n : Fin 3) (j : Fin 2),
      z 2 / 3 + z 3 / 2 ≤ collarBase (some n) z (n.succAbove j) := fun z n j => by
    obtain ⟨-, c₁, c₂⟩ := collarBase_side z n
    have h0 := stdSimplex.zero_le z
    fin_cases j <;> simp [c₁, c₂]
  have p := hle y m i
  have q := hle y' m' i'
  rw [hi, hb, (collarBase_side y' m').1] at p
  rw [hi', ← hb, (collarBase_side y m).1] at q
  simp only [collarHeight] at hh
  have h3 := stdSimplex.zero_le y 3
  have h3' := stdSimplex.zero_le y' 3
  constructor <;> linarith

/-- **The ends on open tetrahedra and faces**: the bottom is the face opposite the centre of the
star, the top consists of the pieces. -/
theorem collarHeight_eq_iff (p : Option (Fin 3)) (y : stdSimplex ℝ (Fin 4))
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) :
    (collarHeight p y = 0 ↔ p = none ∧ y 3 = 0) ∧
      (collarHeight p y = collarTop (collarBase p y) ↔ p ≠ none ∧ (y 0 = 0 ∨ y 1 = 0)) := by
  have h0 := stdSimplex.zero_le y
  have two : ∀ {a b : Fin 4}, y a = 0 → y b = 0 → a = b := fun {a b} ha hb =>
    Finset.card_le_one.1 hy a (by simp [ha]) b (by simp [hb])
  cases p with
  | none =>
    refine ⟨⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩, iff_of_false ?_ fun h => h.1 rfl⟩
    obtain ⟨m, hm⟩ := exists_least (collarBase none y)
    rw [star_le_collarTop y m hm.1 hm.2]
    simp only [collarHeight]
    intro e
    have hmin := le_min (h0 (m.succAbove 0).castSucc) (h0 (m.succAbove 1).castSucc)
    have hz : y m.castSucc = 0 := by linarith [h0 m.castSucc]
    have hz' : min (y (m.succAbove 0).castSucc) (y (m.succAbove 1).castSucc) = 0 := by
      linarith [h0 m.castSucc]
    rcases min_choice (y (m.succAbove 0).castSucc) (y (m.succAbove 1).castSucc) with e' | e' <;>
      rw [e'] at hz' <;>
      exact Fin.succAbove_ne m _ (Fin.castSucc_injective _ (two hz' hz))
  | some m =>
    rw [collarTop_side]
    simp only [collarHeight, ne_eq, reduceCtorEq, not_false_eq_true, true_and, false_and,
      iff_false]
    refine ⟨fun e => ?_, ⟨fun e => ?_, fun e => ?_⟩⟩
    · exact absurd (two (a := 2) (b := 3) (by linarith [h0 2, h0 3]) (by linarith [h0 2, h0 3]))
        (by decide)
    · have hz : min (y 0) (y 1) = 0 := by linarith
      rcases min_choice (y 0) (y 1) with e' | e' <;> rw [e'] at hz
      exacts [.inl hz, .inr hz]
    · rcases e with e | e <;> simp [e, h0 0, h0 1]

end FieldTheoryResults.DeltaSurface

end
