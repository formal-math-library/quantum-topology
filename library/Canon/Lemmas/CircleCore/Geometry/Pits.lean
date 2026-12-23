/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.PlanarSpace

/-!
# Sheets with pits

A sheet `t₁ = m - r x` is changed inside a closed part of the plane, the pits. Lines `t₀ = const`
between the pits and levels of `t₁` cut it. At every level the sheet has passed a part of the plane
and not reached another one, and the surface in the pits obeys a convex condition that makes it
regular there: it has given circles, for example. Lines, levels, the position and the slope of the
sheet are free, and all these surfaces form a convex set: any two of them are joined by a straight
path.

## Main definitions

* `AdditionalLemmas.CircleCore.Level P`: conditions at a level on surfaces over a part of the plane.
* `AdditionalLemmas.CircleCore.Pits k`: what is prescribed.
* `AdditionalLemmas.CircleCore.Pits.IsSurface`: the surfaces.
* `AdditionalLemmas.CircleCore.Pits.space`: their convex space.
-/

open HigherBord HigherFusion Set
open scoped ContDiff Topology

noncomputable section

namespace AdditionalLemmas.CircleCore

/-- **Conditions at a level** on surfaces over a part `P` of the plane: a convex set of levels `c`
and heights, which are regular over `P` from `c` to `c + 1`. -/
structure Level (P : Set (ℝ × ℝ)) where
  /-- The levels and heights. -/
  carrier : Set (ℝ × (ℝ × ℝ → ℝ))
  convex : Convex ℝ carrier
  regular : ∀ p ∈ carrier, ∀ q ∈ P, p.2 q ∈ Icc p.1 (p.1 + 1) → ∃ v, fderiv ℝ p.2 q v ≠ 0

namespace Level

variable {P : Set (ℝ × ℝ)} (L : Level P)

/-- Where the surfaces are below the level. -/
def below : Set (ℝ × ℝ) := {q | ∀ p ∈ L.carrier, p.2 q < p.1}

/-- Where the surfaces are above the level. -/
def above : Set (ℝ × ℝ) := {q | ∀ p ∈ L.carrier, p.1 + 1 < p.2 q}

end Level

/-- **Pits of a sheet**: a closed part of the plane; for every line `t₀ = const` a part of the plane
before it and one after it; for every level a part that the sheet has passed, one that it has not
reached, and a condition on the surface in the pits. -/
structure Pits (k : Fin 3 → ℕ) where
  /-- The pits. -/
  pit : Set (ℝ × ℝ)
  /-- What lies before a line. -/
  left : Fin (k 0 + 1) → Set (ℝ × ℝ)
  /-- What lies after a line. -/
  right : Fin (k 0 + 1) → Set (ℝ × ℝ)
  /-- What the sheet has passed at a level. -/
  low : Fin (k 1 + 1) → Set (ℝ × ℝ)
  /-- What the sheet has not reached at a level. -/
  high : Fin (k 1 + 1) → Set (ℝ × ℝ)
  /-- The conditions at the levels. -/
  level : Fin (k 1 + 1) → Level pit
  /-- A bound for the coordinate `x`. -/
  R : ℝ
  isClosed : IsClosed pit
  bounded : ∀ q ∈ pit, |q.1| ≤ R
  left_or_right : ∀ j, ∀ q ∈ pit, q ∈ left j ∨ q ∈ right j

namespace Pits

variable {k : Fin 3 → ℕ} (G : Pits k)

/-- The surfaces with given pits: `c.1` are the cuts, of length `1` in the direction `1`, and `c.2`
is the height. -/
structure IsSurface (c : (∀ i : Fin 3, Fin (k i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ)) : Prop where
  contDiff : ContDiff ℝ ∞ c.2
  lt : ∀ j, (c.1 0 j).1 < (c.1 0 j).2
  mono : Monotone (c.1 0)
  two : c.1 2 = fun _ => (0, 1)
  one : ∀ j, (c.1 1 j).2 = (c.1 1 j).1 + 1
  mono_one : Monotone (c.1 1)
  left : ∀ j, ∀ q ∈ G.left j, q.2 < (c.1 0 j).1
  right : ∀ j, ∀ q ∈ G.right j, (c.1 0 j).2 < q.2
  sheet : ∃ m r : ℝ, 0 < r ∧ m - (c.1 1 0).1 ≤ G.R * r ∧ (c.1 1 (Fin.last _)).2 - m ≤ G.R * r ∧
    (∀ q ∉ G.pit, c.2 q = m - r * q.1) ∧
      ∀ j, (∀ q ∈ G.low j, m - r * q.1 < (c.1 1 j).1) ∧ ∀ q ∈ G.high j, (c.1 1 j).2 < m - r * q.1
  level : ∀ j, ((c.1 1 j).1, c.2) ∈ (G.level j).carrier

/-- The slope of the sheet, read off outside the pits. -/
def slope (u : ℝ × ℝ → ℝ) : ℝ := u (G.R + 1, 0) - u (G.R + 2, 0)

/-- The position of the sheet, read off outside the pits. -/
def position (u : ℝ × ℝ → ℝ) : ℝ := u (G.R + 1, 0) + G.slope u * (G.R + 1)

section

variable {G} {c : (∀ i : Fin 3, Fin (k i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ)} (hc : G.IsSurface c)

include hc

/-- Lines run outside the pits. -/
theorem IsSurface.notMem {j} {q : ℝ × ℝ} (hq : q.2 ∈ Icc (c.1 0 j).1 (c.1 0 j).2) : q ∉ G.pit :=
  fun h => (G.left_or_right j q h).elim (fun h => (hc.left j q h).not_ge hq.1)
    fun h => (hc.right j q h).not_ge hq.2

/-- The sheet outside the pits. -/
theorem IsSurface.sheet_eq : 0 < G.slope c.2 ∧
    G.position c.2 - (c.1 1 0).1 ≤ G.R * G.slope c.2 ∧
      (c.1 1 (Fin.last _)).2 - G.position c.2 ≤ G.R * G.slope c.2 ∧
      (∀ q ∉ G.pit, c.2 q = G.position c.2 - G.slope c.2 * q.1) ∧
        ∀ j, (∀ q ∈ G.low j, G.position c.2 - G.slope c.2 * q.1 < (c.1 1 j).1) ∧
          ∀ q ∈ G.high j, (c.1 1 j).2 < G.position c.2 - G.slope c.2 * q.1 := by
  obtain ⟨m, r, hs⟩ := hc.sheet
  have hR {x : ℝ} (hx : G.R < x) : (x, (0 : ℝ)) ∉ G.pit := fun h =>
    ((le_abs_self x).trans (G.bounded _ h)).not_gt hx
  have h1 : c.2 (G.R + 1, 0) = m - r * (G.R + 1) := hs.2.2.2.1 _ (hR (by linarith))
  have h2 : c.2 (G.R + 2, 0) = m - r * (G.R + 2) := hs.2.2.2.1 _ (hR (by linarith))
  have hr : G.slope c.2 = r := by
    rw [slope, h1, h2]
    ring
  have hm : G.position c.2 = m := by
    rw [position, hr, h1]
    ring
  rw [hr, hm]
  exact hs

theorem IsSurface.fderiv_sheet {q : ℝ × ℝ} (hq : q ∉ G.pit) : fderiv ℝ c.2 q (1, 0) ≠ 0 := by
  obtain ⟨m, r, hr, -, -, hs, -⟩ := hc.sheet
  have h1 : c.2 =ᶠ[𝓝 q] fun p => m - r * p.1 :=
    Filter.eventually_of_mem (G.isClosed.isOpen_compl.mem_nhds hq) hs
  rw [h1.fderiv_eq, ((hasFDerivAt_fst.const_mul r).const_sub m).fderiv]
  simpa using hr.ne'

end

/-- The surfaces with given pits form a convex set. -/
theorem convex : Convex ℝ {c | G.IsSurface c} := by
  intro c hc c' hc' a b ha hb hab
  obtain ⟨m, r, hr, hm, hn, hs, hl⟩ := hc.sheet
  obtain ⟨m', r', hr', hm', hn', hs', hl'⟩ := hc'.sheet
  have hpos : 0 < a ∨ 0 < b := by
    by_contra! H
    linarith
  have hlt {x x' y y' : ℝ} (h : x < y) (h' : x' < y') : a * x + b * x' < a * y + b * y' := by
    rcases hpos with h0 | h0
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h h0)
        (mul_le_mul_of_nonneg_left h'.le hb)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le ha)
        (mul_lt_mul_of_pos_left h' h0)
  have hle {x x' y y' : ℝ} (h : x ≤ y) (h' : x' ≤ y') : a * x + b * x' ≤ a * y + b * y' :=
    add_le_add (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left h' hb)
  have hmono {n : ℕ} {u v : Fin (n + 1) → ℝ × ℝ} (hu : Monotone u) (hv : Monotone v) :
      Monotone (a • u + b • v) := fun j j' hj =>
    ⟨hle (hu hj).1 (hv hj).1, hle (hu hj).2 (hv hj).2⟩
  have hself (x : ℝ) : a * x + b * x = x := by rw [← add_mul, hab, one_mul]
  refine
    { contDiff := (contDiff_const.smul hc.contDiff).add (contDiff_const.smul hc'.contDiff)
      lt := fun j => hlt (hc.lt j) (hc'.lt j)
      mono := hmono hc.mono hc'.mono
      two := ?_
      one := fun j => ?_
      mono_one := hmono hc.mono_one hc'.mono_one
      left := fun j q hq => (hself q.2).symm.trans_lt (hlt (hc.left j q hq) (hc'.left j q hq))
      right := fun j q hq => (hlt (hc.right j q hq) (hc'.right j q hq)).trans_eq (hself q.2)
      sheet := ⟨a * m + b * m', a * r + b * r', by simpa using hlt hr hr', ?_, ?_, fun q hq => ?_,
        fun j => ⟨fun q hq => ?_, fun q hq => ?_⟩⟩
      level := fun j => (G.level j).convex (hc.level j) (hc'.level j) ha hb hab }
  · change a • c.1 2 + b • c'.1 2 = _
    rw [hc.two, hc'.two, ← add_smul, hab, one_smul]
  · change a * (c.1 1 j).2 + b * (c'.1 1 j).2 = a * (c.1 1 j).1 + b * (c'.1 1 j).1 + 1
    rw [hc.one, hc'.one]
    linear_combination hab
  · have h1 := hle hm hm'
    change _ - (a * (c.1 1 0).1 + b * (c'.1 1 0).1) ≤ _
    linarith
  · have h1 := hle hn hn'
    change a * (c.1 1 (Fin.last _)).2 + b * (c'.1 1 (Fin.last _)).2 - _ ≤ _
    linarith
  · change a * c.2 q + b * c'.2 q = _
    rw [hs q hq, hs' q hq]
    ring
  · have h1 := hlt ((hl j).1 q hq) ((hl' j).1 q hq)
    change _ < a * (c.1 1 j).1 + b * (c'.1 1 j).1
    linarith
  · have h1 := hlt ((hl j).2 q hq) ((hl' j).2 q hq)
    change a * (c.1 1 j).2 + b * (c'.1 1 j).2 < _
    linarith

/-- **The convex space of sheets with given pits.** -/
def space : PlanarSpace k where
  carrier := {c | G.IsSurface c}
  convex := G.convex
  lt c hc i j := by
    fin_cases i
    · exact hc.lt j
    · exact (hc.one j).symm ▸ lt_add_one _
    · exact (congrFun hc.two j).symm ▸ one_pos
  mono c hc i := by
    fin_cases i
    · exact hc.mono
    · exact hc.mono_one
    · exact hc.two.symm ▸ monotone_const
  contDiff c hc := hc.contDiff
  bounded := ⟨G.R, fun c hc x t ht hx => by
    by_cases h : (x, t) ∈ G.pit
    · exact G.bounded _ h
    · obtain ⟨m, r, hr, hm, hn, hs, -⟩ := hc.sheet
      rw [hs _ h] at hx
      exact abs_le.2 ⟨le_of_mul_le_mul_right (by linarith [hx.2]) hr,
        le_of_mul_le_mul_right (by linarith [hx.1]) hr⟩⟩
  cut_zero c hc j x t _ _ hj := hc.fderiv_sheet (hc.notMem hj)
  cut_one c hc j x t _ _ hj := by
    by_cases h : (x, t) ∈ G.pit
    · exact (G.level j).regular _ (hc.level j) _ h (hc.one j ▸ hj)
    · exact ⟨_, hc.fderiv_sheet h⟩

variable {k' : Fin 3 → ℕ} (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))

/-- The pits with selected lines and levels. -/
def reindex : Pits k' where
  pit := G.pit
  left j := G.left (g 0 j)
  right j := G.right (g 0 j)
  low j := G.low (g 1 j)
  high j := G.high (g 1 j)
  level j := G.level (g 1 j)
  R := G.R
  isClosed := G.isClosed
  bounded := G.bounded
  left_or_right j := G.left_or_right (g 0 j)

variable {G} in
/-- A sheet with pits, with selected lines and levels. -/
theorem IsSurface.reindex {c : (∀ i : Fin 3, Fin (k i + 1) → ℝ × ℝ) × (ℝ × ℝ → ℝ)}
    (hc : G.IsSurface c) : (G.reindex g).IsSurface (fun i j => c.1 i (g i j), c.2) where
  contDiff := hc.contDiff
  lt j := hc.lt (g 0 j)
  mono := hc.mono.comp (g 0).monotone
  two := funext fun j => congrFun hc.two (g 2 j)
  one j := hc.one (g 1 j)
  mono_one := hc.mono_one.comp (g 1).monotone
  left j := hc.left (g 0 j)
  right j := hc.right (g 0 j)
  sheet := hc.sheet.imp fun _ => Exists.imp fun _ h =>
    ⟨h.1, (sub_le_sub_left (hc.mono_one (Fin.zero_le (g 1 0))).1 _).trans h.2.1,
      (sub_le_sub_right (hc.mono_one (Fin.le_last (g 1 (Fin.last _)))).2 _).trans h.2.2.1,
      h.2.2.2.1, fun j => h.2.2.2.2 (g 1 j)⟩
  level j := hc.level (g 1 j)

end Pits

end AdditionalLemmas.CircleCore

end
