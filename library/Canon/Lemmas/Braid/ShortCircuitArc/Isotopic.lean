/-
Two knots in short-circuit position for the same word of a pure braid are isotopic.
-/
import Canon.Lemmas.Braid.ShortCircuitArc.StraightCore
import Canon.Lemmas.Braid.ShortCircuitArc.StraightPoints
import Canon.Lemmas.Braid.ShortCircuitArc.ArchIsotopic
import Canon.Lemmas.Knot.OrientedImage

/-!
# The closing arcs of a short-circuit closure do not matter

Two knots in short-circuit position for the same word `w` of a pure braid on `2 k + 1` strands
are isotopic. Both are first made to run along the straightened strands of `w`
(`Braid.ShortCircuitArc.IsStraight`). Each strand is cut at the depths `1 / 8` and `7 / 8`, and
the closing arcs, extended by the end pieces of the strands up to the cuts, are replaced one after
the other by canonical bridges (`Braid.ShortCircuitArc.arch`), the arc `g` at the level `2 + 3 g`,
above everything that has been built before. After the last replacement the knot is a set that
depends on the word alone, run through in a direction that depends on the word alone.

## Main definitions

* `Braid.ShortCircuitArc.IsCut K a b lo hi k`: the cut parameters `lo j < hi j` on the strands of
  a straightened knot.
* `Braid.ShortCircuitArc.IsBridged K L lo hi k g`: the knot `L` is the knot `K` with its closing
  arcs `0, …, g - 1` replaced by the canonical bridges.
* `Braid.ShortCircuitArc.bridgedCarrier w`: the canonical knot of the word `w`, as a set.

## Main results

* `Braid.ShortCircuitArc.IsBridged.exists_succ`: one more closing arc is replaced by its bridge,
  by an isotopy.
* `Braid.ShortCircuitArc.IsBridged.range_eq`: when all arcs have been replaced the knot is the
  canonical set.
* `Braid.IsShortCircuitClosure.InPosition.isotopic`: two knots in short-circuit position for the
  same word of a pure braid are isotopic.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Braid

namespace ShortCircuitArc

open Traversal

variable {k : ℕ} {w : List (Fin (2 * k + 1 - 1) × Bool)}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
  {a b lo hi : ℕ → ℝ}

/-! ### The height along a strand -/

/-- Along a strand of even number the height decreases strictly. -/
theorem IsStraight.strictAntiOn_height (hS : IsStraight w K a b) {j : ℕ} (hj : j ≤ 2 * k)
    (he : Even j) : StrictAntiOn (fun u => K 0 u 2) (Icc (a j) (b j)) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (Knot.OneBridge.contDiff_coord K 2).continuous.continuousOn
    fun x hx => hS.deriv_neg j hj he x (interior_subset hx)

/-- Along a strand of odd number the height increases strictly. -/
theorem IsStraight.strictMonoOn_height (hS : IsStraight w K a b) {j : ℕ} (hj : j ≤ 2 * k)
    (he : ¬Even j) : StrictMonoOn (fun u => K 0 u 2) (Icc (a j) (b j)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (Knot.OneBridge.contDiff_coord K 2).continuous.continuousOn
    fun x hx => hS.deriv_pos j hj he x (interior_subset hx)

/-! ### The cut parameters -/

/-- Cut parameters of a knot along the straightened strands: on the strand `j` the knot is at the
depth `1 / 8` under the face of the box through which it enters at the parameter `lo j`, and at
the depth `1 / 8` from the face through which it leaves at the parameter `hi j`. -/
structure IsCut (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (a b lo hi : ℕ → ℝ) (k : ℕ) : Prop where
  a_lt_lo : ∀ j ≤ 2 * k, a j < lo j
  lo_lt_hi : ∀ j ≤ 2 * k, lo j < hi j
  hi_lt_b : ∀ j ≤ 2 * k, hi j < b j
  height_lo : ∀ j ≤ 2 * k, K 0 (lo j) 2 = if Even j then 7 / 8 else 1 / 8
  height_hi : ∀ j ≤ 2 * k, K 0 (hi j) 2 = if Even j then 1 / 8 else 7 / 8

/-- A knot along the straightened strands has cut parameters. -/
theorem IsStraight.exists_isCut (hS : IsStraight w K a b) :
    ∃ lo hi : ℕ → ℝ, IsCut K a b lo hi k := by
  have key : ∀ j, ∃ p : ℝ × ℝ, j ≤ 2 * k → a j < p.1 ∧ p.1 < p.2 ∧ p.2 < b j ∧
      K 0 p.1 2 = (if Even j then 7 / 8 else 1 / 8) ∧
      K 0 p.2 2 = (if Even j then 1 / 8 else 7 / 8) := by
    intro j
    by_cases hj : j ≤ 2 * k
    · have hlt := hS.lt j hj
      have hends : (K 0 (a j) 2 = 1 ∧ K 0 (b j) 2 = 0) ∨ (K 0 (a j) 2 = 0 ∧ K 0 (b j) 2 = 1) := by
        have h1 := hS.start j hj
        have h2 := hS.stop j hj
        by_cases he : Even j
        · rw [if_pos he] at h1 h2
          exact Or.inl ⟨h1, h2⟩
        · rw [if_neg he] at h1 h2
          exact Or.inr ⟨h1, h2⟩
      obtain ⟨t₁, ht₁, h₁⟩ := exists_height_eq hlt hends (h := 7 / 8) (by norm_num) (by norm_num)
      obtain ⟨t₂, ht₂, h₂⟩ := exists_height_eq hlt hends (h := 1 / 8) (by norm_num) (by norm_num)
      by_cases he : Even j
      · refine ⟨(t₁, t₂), fun _ => ⟨ht₁.1, ?_, ht₂.2, by rw [if_pos he]; exact h₁,
          by rw [if_pos he]; exact h₂⟩⟩
        by_contra hle
        have := (hS.strictAntiOn_height hj he).antitoneOn ⟨ht₂.1.le, ht₂.2.le⟩
          ⟨ht₁.1.le, ht₁.2.le⟩ (not_lt.1 hle)
        simp only [h₁, h₂] at this
        norm_num at this
      · refine ⟨(t₂, t₁), fun _ => ⟨ht₂.1, ?_, ht₁.2, by rw [if_neg he]; exact h₂,
          by rw [if_neg he]; exact h₁⟩⟩
        by_contra hle
        have := (hS.strictMonoOn_height hj he).monotoneOn ⟨ht₁.1.le, ht₁.2.le⟩
          ⟨ht₂.1.le, ht₂.2.le⟩ (not_lt.1 hle)
        simp only [h₁, h₂] at this
        norm_num at this
    · exact ⟨(0, 0), fun h => absurd h hj⟩
  choose p hp using key
  exact ⟨fun j => (p j).1, fun j => (p j).2, ⟨fun j hj => (hp j hj).1, fun j hj => (hp j hj).2.1,
    fun j hj => (hp j hj).2.2.1, fun j hj => (hp j hj).2.2.2.1, fun j hj => (hp j hj).2.2.2.2⟩⟩

/-- The second cut of a strand comes before the first cut of the next strand. -/
theorem IsCut.hi_lt_lo_succ (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {j : ℕ}
    (hj : j < 2 * k) : hi j < lo (j + 1) :=
  ((hC.hi_lt_b j hj.le).trans (hS.gap j hj)).trans (hC.a_lt_lo (j + 1) hj)

/-- The second cut of a strand comes before the first cut of every later strand. -/
theorem IsCut.hi_lt_lo (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {j g : ℕ}
    (hjg : j < g) (hg : g ≤ 2 * k) : hi j < lo g := by
  induction g with
  | zero => omega
  | succ g ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hjg with h | rfl
    · exact ((ih h (by omega)).trans (hC.lo_lt_hi g (by omega))).trans
        (hC.hi_lt_lo_succ hS (by omega))
    · exact hC.hi_lt_lo_succ hS (by omega)

/-- The first cuts come in the order of the strands. -/
theorem IsCut.lo_le_lo (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {j g : ℕ}
    (hjg : j ≤ g) (hg : g ≤ 2 * k) : lo j ≤ lo g := by
  rcases hjg.lt_or_eq with h | rfl
  · exact ((hC.lo_lt_hi j (by omega)).trans (hC.hi_lt_lo hS h hg)).le
  · exact le_rfl

/-- The second cuts come in the order of the strands. -/
theorem IsCut.hi_le_hi (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {j g : ℕ}
    (hjg : j ≤ g) (hg : g ≤ 2 * k) : hi j ≤ hi g := by
  rcases hjg.lt_or_eq with h | rfl
  · exact ((hC.hi_lt_lo hS h hg).trans (hC.lo_lt_hi g hg)).le
  · exact le_rfl

/-- All the cuts lie in one period of the parameter. -/
theorem IsCut.hi_lt_period (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {g : ℕ}
    (hg : g ≤ 2 * k) : hi g < a 0 + 2 * Real.pi :=
  lt_of_le_of_lt (hC.hi_le_hi hS hg le_rfl) ((hC.hi_lt_b (2 * k) le_rfl).trans hS.last)

/-! ### The closing arcs -/

/-- The side of the box at which the closing arc `g` begins: the top (`true`) for odd `g`. -/
def pTop (g : ℕ) : Bool := !decide (Even g)

/-- The place at which the closing arc `g` ends. -/
def qSlot (k g : ℕ) : ℕ := if g < 2 * k then g + 1 else 0

/-- The side of the box at which the closing arc `g` ends. -/
def qTop (k g : ℕ) : Bool := if g < 2 * k then pTop g else true

/-- The parameter at which the closing arc `g` comes back to the box. -/
def gapEnd (k : ℕ) (a : ℕ → ℝ) (g : ℕ) : ℝ := if g < 2 * k then a (g + 1) else a 0 + 2 * Real.pi

/-- The parameter at which the extended closing arc `g` ends: the first cut parameter of the
next strand. -/
def arcEnd (k : ℕ) (lo : ℕ → ℝ) (g : ℕ) : ℝ :=
  if g < 2 * k then lo (g + 1) else lo 0 + 2 * Real.pi

/-- A closing arc leaves the box before it comes back to it. -/
theorem IsStraight.b_lt_gapEnd (hS : IsStraight w K a b) {g : ℕ} (hg : g ≤ 2 * k) :
    b g < gapEnd k a g := by
  unfold gapEnd
  split_ifs with h
  · exact hS.gap g h
  · have : g = 2 * k := by omega
    subst this
    exact hS.last

/-- An extended closing arc ends after the closing arc. -/
theorem IsCut.gapEnd_lt_arcEnd (hC : IsCut K a b lo hi k) (g : ℕ) :
    gapEnd k a g < arcEnd k lo g := by
  unfold gapEnd arcEnd
  split_ifs with h
  · exact hC.a_lt_lo (g + 1) h
  · have := hC.a_lt_lo 0 (by omega)
    linarith

/-- An extended closing arc begins before it ends. -/
theorem IsCut.hi_lt_arcEnd (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {g : ℕ}
    (hg : g ≤ 2 * k) : hi g < arcEnd k lo g :=
  ((hC.hi_lt_b g hg).trans (hS.b_lt_gapEnd hg)).trans (hC.gapEnd_lt_arcEnd g)

/-- The extended closing arcs end within one period after the first cut. -/
theorem IsCut.arcEnd_le (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) (g : ℕ) :
    arcEnd k lo g ≤ lo 0 + 2 * Real.pi := by
  unfold arcEnd
  split_ifs with h
  · have h1 := hC.lo_lt_hi (g + 1) h
    have h2 := hC.hi_lt_period hS (g := g + 1) h
    have h3 := hC.a_lt_lo 0 (by omega)
    linarith
  · exact le_rfl

/-- An extended closing arc ends before the second cut of every later strand. -/
theorem IsCut.arcEnd_lt_hi (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {j g : ℕ}
    (hjg : j < g) (hg : g ≤ 2 * k) : arcEnd k lo j < hi g := by
  unfold arcEnd
  rw [if_pos (by omega)]
  exact lt_of_le_of_lt (hC.lo_le_lo hS (by omega) hg) (hC.lo_lt_hi g hg)

/-- An extended closing arc ends at the latest at the first cut of every later strand. -/
theorem IsCut.arcEnd_le_lo (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {j g : ℕ}
    (hjg : j < g) (hg : g ≤ 2 * k) : arcEnd k lo j ≤ lo g := by
  unfold arcEnd
  rw [if_pos (by omega)]
  exact hC.lo_le_lo hS (by omega) hg

/-! ### The pieces of the knot -/

/-- A point of the knot on a strand at a height up to `1 / 8` is a point of the straight end
piece above the bottom. -/
theorem IsStraight.eq_endPoint_bot (hS : IsStraight w K a b) {j : ℕ} (hj : j ≤ 2 * k) {τ : ℝ}
    (hτ : τ ∈ Icc (a j) (b j)) (h : K 0 τ 2 ≤ 1 / 8) :
    K 0 τ = endPoint j false (endDepth false (K 0 τ)) := by
  rw [hS.eq_of_le_quarter hj hτ (by linarith)]
  simp [endPoint, endDepth]

/-- A point of the knot on a strand at a height from `7 / 8` on is a point of the straight end
piece below the top. -/
theorem IsStraight.eq_endPoint_top (hS : IsStraight w K a b) {j : ℕ} (hj : j ≤ 2 * k) {τ : ℝ}
    (hτ : τ ∈ Icc (a j) (b j)) (h : 7 / 8 ≤ K 0 τ 2) :
    K 0 τ = endPoint j true (endDepth true (K 0 τ)) := by
  rw [hS.eq_of_three_quarters_le hj hτ (by linarith)]
  simp [endPoint, endDepth]

/-- After the second cut parameter the knot runs along the straight end piece of its strand. -/
theorem IsCut.far_piece (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {j : ℕ}
    (hj : j ≤ 2 * k) {τ : ℝ} (hτ : τ ∈ Icc (hi j) (b j)) :
    K 0 τ = endPoint j (pTop j) (endDepth (pTop j) (K 0 τ)) ∧
      endDepth (pTop j) (K 0 τ) ∈ Icc (0 : ℝ) (1 / 8) := by
  have hτ' : τ ∈ Icc (a j) (b j) :=
    ⟨((hC.a_lt_lo j hj).trans (hC.lo_lt_hi j hj)).le.trans hτ.1, hτ.2⟩
  have hhi : hi j ∈ Icc (a j) (b j) :=
    ⟨((hC.a_lt_lo j hj).trans (hC.lo_lt_hi j hj)).le, (hC.hi_lt_b j hj).le⟩
  have hb : b j ∈ Icc (a j) (b j) := ⟨(hS.lt j hj).le, le_rfl⟩
  have h1 := hC.height_hi j hj
  have h2 := hS.stop j hj
  by_cases he : Even j
  · rw [if_pos he] at h1 h2
    have hanti := (hS.strictAntiOn_height hj he).antitoneOn
    have e1 := hanti hhi hτ' hτ.1
    have e2 := hanti hτ' hb hτ.2
    simp only [h1, h2] at e1 e2
    have hp : pTop j = false := by simp [pTop, he]
    rw [hp]
    exact ⟨hS.eq_endPoint_bot hj hτ' e1, by
      simp only [endDepth, Bool.false_eq_true, if_false, mem_Icc]
      exact ⟨e2, e1⟩⟩
  · rw [if_neg he] at h1 h2
    have hmono := (hS.strictMonoOn_height hj he).monotoneOn
    have e1 := hmono hhi hτ' hτ.1
    have e2 := hmono hτ' hb hτ.2
    simp only [h1, h2] at e1 e2
    have hp : pTop j = true := by simp [pTop, he]
    rw [hp]
    refine ⟨hS.eq_endPoint_top hj hτ' e1, ?_⟩
    simp only [endDepth, if_true, mem_Icc]
    constructor <;> linarith

/-- Up to the first cut parameter the knot runs along the straight end piece of its strand. -/
theorem IsCut.near_piece (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {j : ℕ}
    (hj : j ≤ 2 * k) {τ : ℝ} (hτ : τ ∈ Icc (a j) (lo j)) :
    K 0 τ = endPoint j (decide (Even j)) (endDepth (decide (Even j)) (K 0 τ)) ∧
      endDepth (decide (Even j)) (K 0 τ) ∈ Icc (0 : ℝ) (1 / 8) := by
  have hτ' : τ ∈ Icc (a j) (b j) :=
    ⟨hτ.1, hτ.2.trans ((hC.lo_lt_hi j hj).trans (hC.hi_lt_b j hj)).le⟩
  have hlo : lo j ∈ Icc (a j) (b j) :=
    ⟨(hC.a_lt_lo j hj).le, ((hC.lo_lt_hi j hj).trans (hC.hi_lt_b j hj)).le⟩
  have ha : a j ∈ Icc (a j) (b j) := ⟨le_rfl, (hS.lt j hj).le⟩
  have h1 := hC.height_lo j hj
  have h2 := hS.start j hj
  by_cases he : Even j
  · rw [if_pos he] at h1 h2
    have hanti := (hS.strictAntiOn_height hj he).antitoneOn
    have e1 := hanti hτ' hlo hτ.2
    have e2 := hanti ha hτ' hτ.1
    simp only [h1, h2] at e1 e2
    have hp : decide (Even j) = true := by simp [he]
    rw [hp]
    refine ⟨hS.eq_endPoint_top hj hτ' e1, ?_⟩
    simp only [endDepth, if_true, mem_Icc]
    constructor <;> linarith
  · rw [if_neg he] at h1 h2
    have hmono := (hS.strictMonoOn_height hj he).monotoneOn
    have e1 := hmono hτ' hlo hτ.2
    have e2 := hmono ha hτ' hτ.1
    simp only [h1, h2] at e1 e2
    have hp : decide (Even j) = false := by simp [he]
    rw [hp]
    exact ⟨hS.eq_endPoint_bot hj hτ' e1, by
      simp only [endDepth, Bool.false_eq_true, if_false, mem_Icc]
      exact ⟨e2, e1⟩⟩


/-- The knot on the second end piece of the closing arc `g`. -/
theorem IsCut.arc_Q (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {g : ℕ}
    {τ : ℝ} (hτ : τ ∈ Icc (gapEnd k a g) (arcEnd k lo g)) :
    K 0 τ = endPoint (qSlot k g) (qTop k g) (endDepth (qTop k g) (K 0 τ)) ∧
      endDepth (qTop k g) (K 0 τ) ∈ Icc (0 : ℝ) (1 / 8) := by
  by_cases h : g < 2 * k
  · simp only [gapEnd, arcEnd, if_pos h] at hτ
    simp only [qSlot, qTop, if_pos h]
    have := hC.near_piece hS (j := g + 1) h hτ
    have e : decide (Even (g + 1)) = pTop g := by
      by_cases he : Even g <;> simp [pTop, Nat.even_add_one, he]
    rw [e] at this
    exact this
  · simp only [gapEnd, arcEnd, if_neg h] at hτ
    simp only [qSlot, qTop, if_neg h]
    have hτ' : τ - 2 * Real.pi ∈ Icc (a 0) (lo 0) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have := hC.near_piece hS (j := 0) (by omega) hτ'
    have hper : K 0 (τ - 2 * Real.pi) = K 0 τ := by
      have := K.periodic 0 (τ - 2 * Real.pi)
      rw [sub_add_cancel] at this
      exact this.symm
    rw [hper] at this
    simpa using this

/-- The knot between the two end pieces of the closing arc `g`. -/
theorem IsStraight.arc_out (hS : IsStraight w K a b) {g : ℕ} (hg : g ≤ 2 * k) {τ : ℝ}
    (hτ : τ ∈ Ioo (b g) (gapEnd k a g)) : K 0 τ 1 = 0 ∧ K 0 τ ∉ braidBox (2 * k + 1) := by
  by_cases h : g < 2 * k
  · simp only [gapEnd, if_pos h] at hτ
    exact hS.out g h τ hτ
  · simp only [gapEnd, if_neg h] at hτ
    have : g = 2 * k := by omega
    subst this
    exact hS.out_last τ hτ

/-- The points of the extended closing arc `g`: on the first end piece, outside the box in the
plane of the picture, or on the second end piece. -/
theorem IsCut.arc_cases (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {g : ℕ}
    (hg : g ≤ 2 * k) {τ : ℝ} (hτ : τ ∈ Icc (hi g) (arcEnd k lo g)) :
    (∃ d ∈ Icc (0 : ℝ) (1 / 8), K 0 τ = endPoint g (pTop g) d) ∨
      (K 0 τ 1 = 0 ∧ K 0 τ ∉ braidBox (2 * k + 1)) ∨
      ∃ d ∈ Icc (0 : ℝ) (1 / 8), K 0 τ = endPoint (qSlot k g) (qTop k g) d := by
  rcases le_or_gt τ (b g) with h1 | h1
  · obtain ⟨e1, e2⟩ := hC.far_piece hS hg ⟨hτ.1, h1⟩
    exact Or.inl ⟨_, e2, e1⟩
  · rcases lt_or_ge τ (gapEnd k a g) with h2 | h2
    · exact Or.inr (Or.inl (hS.arc_out hg ⟨h1, h2⟩))
    · obtain ⟨e1, e2⟩ := hC.arc_Q hS ⟨h2, hτ.2⟩
      exact Or.inr (Or.inr ⟨_, e2, e1⟩)

/-- The extended closing arcs lie in the plane of the picture. -/
theorem IsCut.arc_planar (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {g : ℕ}
    (hg : g ≤ 2 * k) {τ : ℝ} (hτ : τ ∈ Icc (hi g) (arcEnd k lo g)) : K 0 τ 1 = 0 := by
  rcases hC.arc_cases hS hg hτ with ⟨d, -, h⟩ | ⟨h, -⟩ | ⟨d, -, h⟩
  · rw [h, endPoint_apply_one]
  · exact h
  · rw [h, endPoint_apply_one]

/-- The extended closing arc `g` begins at the depth `1 / 8`. -/
theorem IsCut.endDepth_hi (hC : IsCut K a b lo hi k) {g : ℕ} (hg : g ≤ 2 * k) :
    endDepth (pTop g) (K 0 (hi g)) = 1 / 8 := by
  have h := hC.height_hi g hg
  by_cases he : Even g
  · rw [if_pos he] at h
    simp [endDepth, pTop, he, h]
  · rw [if_neg he] at h
    simp only [endDepth, pTop, he, decide_false, Bool.not_false, if_true, h]
    norm_num

/-- The closing arc `g` begins at the depth `0`. -/
theorem IsStraight.endDepth_b (hS : IsStraight w K a b) {g : ℕ} (hg : g ≤ 2 * k) :
    endDepth (pTop g) (K 0 (b g)) = 0 := by
  have h := hS.stop g hg
  by_cases he : Even g
  · rw [if_pos he] at h
    simp [endDepth, pTop, he, h]
  · rw [if_neg he] at h
    simp [endDepth, pTop, he, h]

/-- The closing arc `g` ends at the depth `0`. -/
theorem IsStraight.endDepth_gapEnd (hS : IsStraight w K a b) (g : ℕ) :
    endDepth (qTop k g) (K 0 (gapEnd k a g)) = 0 := by
  by_cases h : g < 2 * k
  · simp only [gapEnd, qTop, if_pos h]
    have h1 := hS.start (g + 1) h
    by_cases he : Even g
    · rw [if_neg (by simp [Nat.even_add_one, he])] at h1
      simp [endDepth, pTop, he, h1]
    · rw [if_pos (by simp [Nat.even_add_one, he])] at h1
      simp [endDepth, pTop, he, h1]
  · simp only [gapEnd, qTop, if_neg h]
    have h1 := hS.start 0 (by omega)
    rw [if_pos (by simp)] at h1
    rw [K.periodic 0 (a 0)]
    simp [endDepth, h1]

/-- The extended closing arc `g` ends at the depth `1 / 8`. -/
theorem IsCut.endDepth_arcEnd (hC : IsCut K a b lo hi k) (g : ℕ) :
    endDepth (qTop k g) (K 0 (arcEnd k lo g)) = 1 / 8 := by
  by_cases h : g < 2 * k
  · simp only [arcEnd, qTop, if_pos h]
    have h1 := hC.height_lo (g + 1) h
    by_cases he : Even g
    · rw [if_neg (by simp [Nat.even_add_one, he])] at h1
      simp [endDepth, pTop, he, h1]
    · rw [if_pos (by simp [Nat.even_add_one, he])] at h1
      simp only [endDepth, pTop, he, decide_false, Bool.not_false, if_true, h1]
      norm_num
  · simp only [arcEnd, qTop, if_neg h]
    have h1 := hC.height_lo 0 (by omega)
    rw [if_pos (by simp)] at h1
    rw [K.periodic 0 (lo 0)]
    simp only [endDepth, if_true, h1]
    norm_num

/-- The speed of the depth below the top or above the bottom. -/
theorem deriv_endDepth
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (top : Bool)
    (τ : ℝ) : deriv (fun u => endDepth top (K 0 u)) τ =
      if top then -deriv (fun u => K 0 u 2) τ else deriv (fun u => K 0 u 2) τ := by
  cases top
  · simp [endDepth]
  · simp only [endDepth, if_true]
    rw [deriv_const_sub]

/-- Along the first end piece of the closing arc `g` the knot comes up to the face of the box. -/
theorem IsCut.deriv_endDepth_P (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {g : ℕ}
    (hg : g ≤ 2 * k) {τ : ℝ} (hτ : τ ∈ Icc (hi g) (b g)) :
    deriv (fun u => endDepth (pTop g) (K 0 u)) τ < 0 := by
  have hτ' : τ ∈ Icc (a g) (b g) :=
    ⟨((hC.a_lt_lo g hg).trans (hC.lo_lt_hi g hg)).le.trans hτ.1, hτ.2⟩
  rw [deriv_endDepth]
  by_cases he : Even g
  · have := hS.deriv_neg g hg he τ hτ'
    simpa [pTop, he] using this
  · have := hS.deriv_pos g hg he τ hτ'
    simpa [pTop, he] using this

/-- Along the second end piece of the closing arc `g` the knot goes into the box. -/
theorem IsCut.deriv_endDepth_Q (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {g : ℕ}
    {τ : ℝ} (hτ : τ ∈ Icc (gapEnd k a g) (arcEnd k lo g)) :
    0 < deriv (fun u => endDepth (qTop k g) (K 0 u)) τ := by
  rw [deriv_endDepth]
  by_cases h : g < 2 * k
  · simp only [gapEnd, arcEnd, if_pos h] at hτ
    simp only [qTop, if_pos h]
    have hτ' : τ ∈ Icc (a (g + 1)) (b (g + 1)) :=
      ⟨hτ.1, hτ.2.trans ((hC.lo_lt_hi (g + 1) h).trans (hC.hi_lt_b (g + 1) h)).le⟩
    by_cases he : Even g
    · have := hS.deriv_pos (g + 1) h (by simp [Nat.even_add_one, he]) τ hτ'
      simpa [pTop, he] using this
    · have := hS.deriv_neg (g + 1) h (by simp [Nat.even_add_one, he]) τ hτ'
      simpa [pTop, he] using this
  · simp only [gapEnd, arcEnd, if_neg h] at hτ
    simp only [qTop, if_neg h, if_true]
    have hτ' : τ - 2 * Real.pi ∈ Icc (a 0) (b 0) :=
      ⟨by linarith [hτ.1], by
        have := ((hC.lo_lt_hi 0 (by omega)).trans (hC.hi_lt_b 0 (by omega))).le
        linarith [hτ.2]⟩
    have := hS.deriv_neg 0 (by omega) (by simp) _ hτ'
    have e := deriv_coord_add_zsmul K 2 (τ - 2 * Real.pi) 1
    rw [one_smul, sub_add_cancel] at e
    rw [e]
    linarith

/-! ### Replacing the closing arcs by bridges, one after the other -/

/-- The state of the construction after the closing arcs `0, …, g - 1` of the knot `K` have been
replaced by bridges: the knot `L` is the knot `K` off these arcs, and each of these arcs of `L`
is the canonical bridge between its two end pieces, the arc `j` at the level `2 + 3 j`. -/
structure IsBridged
    (K L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (lo hi : ℕ → ℝ) (k g : ℕ) : Prop where
  eq : ∀ τ ∈ Icc (lo 0) (hi 0 + 2 * Real.pi), (∀ j < g, τ ∉ Ioo (hi j) (arcEnd k lo j)) →
    L 0 τ = K 0 τ
  image : ∀ j < g, L 0 '' Icc (hi j) (arcEnd k lo j) =
    arch (1 / 8) (2 + 3 * (j : ℝ)) j (pTop j) (qSlot k j) (qTop k j)

/-- Before any replacement the knot is the original one. -/
theorem isBridged_zero (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (lo hi : ℕ → ℝ) (k : ℕ) : IsBridged K K lo hi k 0 :=
  ⟨fun _ _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

/-- Near the closing arc `g` the knot is still the original one. -/
theorem IsBridged.exists_pos_forall_eq (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b)
    {g : ℕ} (hg : g ≤ 2 * k)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : IsBridged K L lo hi k g) :
    ∃ ε > 0, ∀ τ ∈ Ioo (lo g) (arcEnd k lo g + ε), L 0 τ = K 0 τ := by
  have hπ := Real.pi_pos
  have h0 := hC.lo_lt_hi 0 (by omega)
  have key : ∃ ε > 0, arcEnd k lo g + ε ≤ hi 0 + 2 * Real.pi := by
    by_cases h : g < 2 * k
    · refine ⟨hi (g + 1) - lo (g + 1), sub_pos.2 (hC.lo_lt_hi (g + 1) h), ?_⟩
      simp only [arcEnd, if_pos h]
      have h1 := hC.hi_lt_period hS (g := g + 1) h
      have h2 := hC.a_lt_lo 0 (by omega)
      linarith
    · refine ⟨hi 0 - lo 0, sub_pos.2 h0, ?_⟩
      simp only [arcEnd, if_neg h]
      linarith
  obtain ⟨ε, hε, hle⟩ := key
  refine ⟨ε, hε, fun τ hτ => hL.eq τ ⟨?_, by linarith [hτ.2]⟩ fun j hj hmem => ?_⟩
  · exact (hC.lo_le_lo hS (Nat.zero_le g) hg).trans hτ.1.le
  · have := hC.arcEnd_le_lo hS hj hg
    linarith [hmem.2, hτ.1]

/-- The rest of the knot misses the projection of the closing arc `g` and lies below its
level. -/
theorem IsBridged.rest (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {g : ℕ}
    (hg : g ≤ 2 * k)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : IsBridged K L lo hi k g)
    (hLK : ∀ τ ∈ Icc (hi g) (arcEnd k lo g), L 0 τ = K 0 τ)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ L.carrier)
    (hnot : p ∉ L 0 '' Icc (hi g) (arcEnd k lo g)) :
    (∀ τ ∈ Icc (hi g) (arcEnd k lo g), ¬(p 0 = L 0 τ 0 ∧ p 2 = L 0 τ 2)) ∧
      p 1 < 2 + 3 * (g : ℝ) := by
  have hπ := Real.pi_pos
  obtain ⟨i, τ', rfl⟩ := Knot.Link.mem_carrier.1 hp
  rw [Subsingleton.elim i 0] at hnot ⊢
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos τ' (lo 0)
  have hper : L 0 (τ' + m • (2 * Real.pi)) = L 0 τ' := (L.periodic 0).zsmul m τ'
  rw [← hper] at hnot ⊢
  generalize τ' + m • (2 * Real.pi) = τ₁ at hm hnot ⊢
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  by_cases hproc : ∃ j < g, τ₁ ∈ Ioo (hi j) (arcEnd k lo j)
  · -- the point lies on an earlier bridge
    obtain ⟨j, hj, hτj⟩ := hproc
    have hj2k : j < 2 * k := by omega
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hpa : L 0 τ₁ ∈ arch (1 / 8) (2 + 3 * (j : ℝ)) j (pTop j) (qSlot k j) (qTop k j) := by
      rw [← hL.image j hj]
      exact ⟨τ₁, ⟨hτj.1.le, hτj.2.le⟩, rfl⟩
    obtain ⟨⟨-, hy1⟩, hproj⟩ := arch_subset (by norm_num) (by positivity) hpa
    have hqs : qSlot k j = j + 1 := if_pos hj2k
    have hqt : qTop k j = pTop j := if_pos hj2k
    rw [hqs, hqt] at hproj
    have hcoarse : ((j : ℝ) ≤ L 0 τ₁ 0 ∧ L 0 τ₁ 0 ≤ j + 1) ∧
        (if pTop j then 7 / 8 ≤ L 0 τ₁ 2 ∧ L 0 τ₁ 2 ≤ 1
          else 0 ≤ L 0 τ₁ 2 ∧ L 0 τ₁ 2 ≤ 1 / 8) := by
      rcases hproj with ⟨d, hd, hx, hz⟩ | ⟨d, hd, hx, hz⟩ | ⟨θ, hθ, hx, hz⟩
      · rw [hx, hz, endPoint_apply_two]
        refine ⟨⟨le_rfl, by linarith⟩, ?_⟩
        cases pTop j <;> simp <;> constructor <;> linarith [hd.1, hd.2]
      · rw [hx, hz, endPoint_apply_two]
        refine ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, ?_⟩
        cases pTop j <;> simp <;> constructor <;> linarith [hd.1, hd.2]
      · rw [hx, hz, endPoint_apply_two, endPoint_apply_two]
        refine ⟨⟨by push_cast; nlinarith [hθ.1, hθ.2], by push_cast; nlinarith [hθ.1, hθ.2]⟩, ?_⟩
        cases pTop j <;> simp <;> constructor <;> nlinarith [hθ.1, hθ.2]
    refine ⟨fun τ hτ hxz => ?_, ?_⟩
    · obtain ⟨hx, hz⟩ := hxz
      rw [hLK τ hτ] at hx hz
      obtain ⟨⟨hx0, hx1⟩, hside⟩ := hcoarse
      rw [hx] at hx0 hx1
      rw [hz] at hside
      rcases hC.arc_cases hS hg hτ with ⟨d, hd, hK⟩ | ⟨hy, hbox⟩ | ⟨d, hd, hK⟩
      · rw [hK, endPoint_apply_zero] at hx0 hx1
        rw [hK, endPoint_apply_two] at hside
        have hgj : g = j + 1 := by
          have : ((g : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast; exact hx1
          have : g ≤ j + 1 := by exact_mod_cast this
          omega
        have hpt : pTop g = !pTop j := by
          subst hgj
          by_cases he : Even j <;> simp [pTop, Nat.even_add_one, he]
        rw [hpt] at hside
        cases hj' : pTop j <;> simp [hj'] at hside <;> linarith [hd.1, hd.2, hside.1, hside.2]
      · apply hbox
        have hjk : (j : ℝ) + 1 ≤ 2 * k := by exact_mod_cast hj2k
        have hz01 : 0 ≤ K 0 τ 2 ∧ K 0 τ 2 ≤ 1 := by
          cases hj' : pTop j <;> simp [hj'] at hside <;> constructor <;> linarith [hside.1, hside.2]
        refine ⟨by linarith, ?_, by rw [hy]; norm_num, by rw [hy]; norm_num, hz01.1, hz01.2⟩
        push_cast
        linarith
      · rw [hK, endPoint_apply_zero] at hx0 hx1
        rw [hK, endPoint_apply_two] at hside
        by_cases h : g < 2 * k
        · rw [show qSlot k g = g + 1 from if_pos h] at hx1
          have : ((g + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by push_cast at hx1 ⊢; exact hx1
          have : g + 1 ≤ j + 1 := by exact_mod_cast this
          omega
        · rw [show qSlot k g = 0 from if_neg h] at hx0
          have hj00 : j = 0 := by
            have : j ≤ 0 := by exact_mod_cast hx0
            omega
          subst hj00
          rw [show qTop k g = true from if_neg h] at hside
          simp [pTop] at hside
          linarith [hd.1, hd.2, hside.1, hside.2]
    · have : (j : ℝ) + 1 ≤ g := by exact_mod_cast hj
      linarith
  · -- the point lies on the original knot
    push Not at hproc
    have hwin : τ₁ ∈ Icc (lo 0) (hi 0 + 2 * Real.pi) :=
      ⟨hm.1, by linarith [hm.2, hC.lo_lt_hi 0 (by omega)]⟩
    have hLK₁ : L 0 τ₁ = K 0 τ₁ := hL.eq τ₁ hwin fun j hj hmem => hproc j hj hmem
    rw [hLK₁] at hnot ⊢
    refine ⟨fun τ hτ hxz => ?_, ?_⟩
    · obtain ⟨hx, hz⟩ := hxz
      rw [hLK τ hτ] at hx hz
      have hplτ := hC.arc_planar hS hg hτ
      rcases hS.apply_one_eq_zero_or τ₁ with h0 | ⟨⟨hx0, hx1⟩, hz0, hz1⟩
      · apply hnot
        refine ⟨τ, hτ, ?_⟩
        rw [hLK τ hτ]
        ext i
        fin_cases i
        · exact hx.symm
        · show K 0 τ 1 = K 0 τ₁ 1
          rw [hplτ, h0]
        · exact hz.symm
      · rw [hx] at hx0 hx1
        rw [hz] at hz0 hz1
        rcases hC.arc_cases hS hg hτ with ⟨d, hd, hK⟩ | ⟨hy, hbox⟩ | ⟨d, hd, hK⟩
        · rw [hK, endPoint_apply_two] at hz0 hz1
          rcases Bool.eq_false_or_eq_true (pTop g) with h | h <;> rw [h] at hz0 hz1 <;>
            norm_num at hz0 hz1 <;> linarith [hd.1, hd.2]
        · apply hbox
          refine ⟨by linarith, ?_, by rw [hy]; norm_num, by rw [hy]; norm_num, by linarith,
            by linarith⟩
          push_cast
          linarith
        · rw [hK, endPoint_apply_two] at hz0 hz1
          rcases Bool.eq_false_or_eq_true (qTop k g) with h | h <;> rw [h] at hz0 hz1 <;>
            norm_num at hz0 hz1 <;> linarith [hd.1, hd.2]
    · have := (abs_le.1 (hS.abs_apply_one_le τ₁)).2
      linarith

/-- **One more bridge.** After the closing arcs `0, …, g - 1` have been replaced by bridges, the
closing arc `g` can be replaced by the canonical bridge at the level `2 + 3 g`, by an isotopy. -/
theorem IsBridged.exists_succ (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {g : ℕ}
    (hg : g ≤ 2 * k)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : IsBridged K L lo hi k g) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' ∧ IsBridged K L' lo hi k (g + 1) := by
  have hπ := Real.pi_pos
  obtain ⟨ε, hε, hN⟩ := hL.exists_pos_forall_eq hC hS hg
  have hlohi := hC.lo_lt_hi g hg
  have hAB := hC.hi_lt_arcEnd hS hg
  have hβ := hC.hi_lt_b g hg
  have hβα := hS.b_lt_gapEnd hg
  have hαB : gapEnd k a g < arcEnd k lo g := hC.gapEnd_lt_arcEnd g
  have hLK : ∀ τ ∈ Icc (hi g) (arcEnd k lo g), L 0 τ = K 0 τ := fun τ hτ =>
    hN τ ⟨hlohi.trans_le hτ.1, by linarith [hτ.2]⟩
  have hev : ∀ τ ∈ Icc (hi g) (arcEnd k lo g), ∀ top : Bool,
      (fun u => endDepth top (L 0 u)) =ᶠ[𝓝 τ] fun u => endDepth top (K 0 u) := by
    intro τ hτ top
    filter_upwards [Ioo_mem_nhds (hlohi.trans_le hτ.1)
      (show τ < arcEnd k lo g + ε by linarith [hτ.2])] with u hu
    rw [hN u hu]
  have hts : arcEnd k lo g < hi g + 2 * Real.pi := by
    have h1 := hC.arcEnd_le hS g
    have h2 := (hC.lo_lt_hi 0 (by omega)).trans_le (hC.hi_le_hi hS (Nat.zero_le g) hg)
    linarith
  have hc : (0 : ℝ) < 2 + 3 * (g : ℝ) := by positivity
  have hP : ∀ τ ∈ Icc (hi g) (b g), L 0 τ = endPoint g (pTop g) (endDepth (pTop g) (L 0 τ)) := by
    intro τ hτ
    rw [hLK τ ⟨hτ.1, hτ.2.trans (hβα.trans hαB).le⟩]
    exact (hC.far_piece hS hg hτ).1
  have hPs : endDepth (pTop g) (L 0 (hi g)) = 1 / 8 := by
    rw [hLK _ ⟨le_rfl, hAB.le⟩]
    exact hC.endDepth_hi hg
  have hPβ : endDepth (pTop g) (L 0 (b g)) = 0 := by
    rw [hLK _ ⟨hβ.le, (hβα.trans hαB).le⟩]
    exact hS.endDepth_b hg
  have hPd : ∀ τ ∈ Icc (hi g) (b g), deriv (fun τ => endDepth (pTop g) (L 0 τ)) τ < 0 := by
    intro τ hτ
    rw [(hev τ ⟨hτ.1, hτ.2.trans (hβα.trans hαB).le⟩ _).deriv_eq]
    exact hC.deriv_endDepth_P hS hg hτ
  have hQ : ∀ τ ∈ Icc (gapEnd k a g) (arcEnd k lo g),
      L 0 τ = endPoint (qSlot k g) (qTop k g) (endDepth (qTop k g) (L 0 τ)) := by
    intro τ hτ
    rw [hLK τ ⟨(hβ.trans hβα).le.trans hτ.1, hτ.2⟩]
    exact (hC.arc_Q hS hτ).1
  have hQα : endDepth (qTop k g) (L 0 (gapEnd k a g)) = 0 := by
    rw [hLK _ ⟨(hβ.trans hβα).le, hαB.le⟩]
    exact hS.endDepth_gapEnd g
  have hQt : endDepth (qTop k g) (L 0 (arcEnd k lo g)) = 1 / 8 := by
    rw [hLK _ ⟨hAB.le, le_rfl⟩]
    exact hC.endDepth_arcEnd g
  have hQd : ∀ τ ∈ Icc (gapEnd k a g) (arcEnd k lo g),
      0 < deriv (fun τ => endDepth (qTop k g) (L 0 τ)) τ := by
    intro τ hτ
    rw [(hev τ ⟨(hβ.trans hβα).le.trans hτ.1, hτ.2⟩ _).deriv_eq]
    exact hC.deriv_endDepth_Q hS hτ
  have hplane : ∀ τ ∈ Icc (hi g) (arcEnd k lo g), L 0 τ 1 = 0 := by
    intro τ hτ
    rw [hLK τ hτ]
    exact hC.arc_planar hS hg hτ
  obtain ⟨L', hiso, hoff, himg⟩ := exists_isotopic_arch L (δ := 1 / 8) (c := 2 + 3 * (g : ℝ))
    (kP := g) (kQ := qSlot k g) (topP := pTop g) (topQ := qTop k g) (by norm_num)
    hc hβ hβα hαB hts hP hPs hPβ hPd hQ hQα hQt hQd hplane
    (fun p hp hnot => hL.rest hC hS hg hLK hp hnot)
  refine ⟨L', hiso, ⟨fun τ hτ hnot => ?_, fun j hj => ?_⟩⟩
  · have hg' := hnot g (Nat.lt_succ_self g)
    have hold := hL.eq τ hτ fun j hj => hnot j (Nat.lt_succ_of_lt hj)
    rcases le_or_gt τ (hi g) with h | h
    · have h1 : τ + 2 * Real.pi ∈ Icc (arcEnd k lo g) (hi g + 2 * Real.pi) :=
        ⟨by linarith [hC.arcEnd_le hS g, hτ.1], by linarith⟩
      have e1 := hoff _ h1
      rw [L'.periodic 0 τ, L.periodic 0 τ] at e1
      rw [e1, hold]
    · have h2 : arcEnd k lo g ≤ τ := by
        by_contra hlt
        exact hg' ⟨h, not_le.1 hlt⟩
      have h1 : τ ∈ Icc (arcEnd k lo g) (hi g + 2 * Real.pi) :=
        ⟨h2, by linarith [hτ.2, hC.hi_le_hi hS (Nat.zero_le g) hg]⟩
      rw [hoff τ h1, hold]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · rw [← hL.image j h]
      refine Set.image_congr fun τ hτ => ?_
      have h3 := hC.arcEnd_lt_hi hS h hg
      have h4 := (hC.lo_lt_hi 0 (by omega)).trans_le (hC.hi_le_hi hS (Nat.zero_le j) (by omega))
      have h1 : τ + 2 * Real.pi ∈ Icc (arcEnd k lo g) (hi g + 2 * Real.pi) :=
        ⟨by linarith [hC.arcEnd_le hS g, hτ.1], by linarith [hτ.2]⟩
      have e1 := hoff _ h1
      rw [L'.periodic 0 τ, L.periodic 0 τ] at e1
      exact e1
    · exact himg

/-! ### All the bridges -/

/-- All the closing arcs can be replaced by bridges, by an isotopy. -/
theorem IsCut.exists_isBridged (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsotopicB L ∧ IsBridged K L lo hi k (2 * k + 1) := by
  have key : ∀ g, g ≤ 2 * k + 1 →
      ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K.IsotopicB L ∧ IsBridged K L lo hi k g := by
    intro g
    induction g with
    | zero => exact fun _ => ⟨K, Knot.Link.IsotopicB.refl K, isBridged_zero K lo hi k⟩
    | succ g ih =>
      intro hg
      obtain ⟨L, h1, h2⟩ := ih (by omega)
      obtain ⟨L', h3, h4⟩ := h2.exists_succ hC hS (by omega)
      exact ⟨L', h1.trans h3, h4⟩
  exact key _ le_rfl

/-- One period of the parameter is made of the cores of the strands and of the extended closing
arcs. -/
theorem IsCut.exists_mem (lo hi : ℕ → ℝ) (k : ℕ) {τ : ℝ}
    (hτ : τ ∈ Icc (lo 0) (lo 0 + 2 * Real.pi)) :
    ∃ j ≤ 2 * k, τ ∈ Icc (lo j) (hi j) ∨ τ ∈ Icc (hi j) (arcEnd k lo j) := by
  have key : ∀ g ≤ 2 * k, τ ≤ arcEnd k lo g →
      ∃ j ≤ g, τ ∈ Icc (lo j) (hi j) ∨ τ ∈ Icc (hi j) (arcEnd k lo j) := by
    intro g
    induction g with
    | zero =>
      intro _ h
      rcases le_or_gt τ (hi 0) with h' | h'
      · exact ⟨0, le_rfl, Or.inl ⟨hτ.1, h'⟩⟩
      · exact ⟨0, le_rfl, Or.inr ⟨h'.le, h⟩⟩
    | succ g ih =>
      intro hg h
      rcases le_or_gt τ (arcEnd k lo g) with h' | h'
      · obtain ⟨j, hj, hh⟩ := ih (by omega) h'
        exact ⟨j, by omega, hh⟩
      · have e : arcEnd k lo g = lo (g + 1) := if_pos (by omega)
        rw [e] at h'
        rcases le_or_gt τ (hi (g + 1)) with h'' | h''
        · exact ⟨g + 1, le_rfl, Or.inl ⟨h'.le, h''⟩⟩
        · exact ⟨g + 1, le_rfl, Or.inr ⟨h''.le, h⟩⟩
  have e : arcEnd k lo (2 * k) = lo 0 + 2 * Real.pi := if_neg (lt_irrefl _)
  exact key (2 * k) le_rfl (by rw [e]; exact hτ.2)

/-- On the cores of the strands a bridged knot is the original one. -/
theorem IsBridged.eq_of_mem_core (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {g : ℕ}
    (hg : g ≤ 2 * k + 1)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : IsBridged K L lo hi k g) {j : ℕ} (hj : j ≤ 2 * k) {τ : ℝ}
    (hτ : τ ∈ Icc (lo j) (hi j)) : L 0 τ = K 0 τ := by
  have hπ := Real.pi_pos
  refine hL.eq τ ⟨(hC.lo_le_lo hS (Nat.zero_le j) hj).trans hτ.1, ?_⟩ fun i hi hmem => ?_
  · have h1 := hC.hi_lt_period hS hj
    have h2 := hC.a_lt_lo 0 (by omega)
    have h3 := hC.lo_lt_hi 0 (by omega)
    linarith [hτ.2]
  · rcases lt_or_ge i j with h | h
    · have := hC.arcEnd_le_lo hS h hj
      linarith [hmem.2, hτ.1]
    · have := hC.hi_le_hi hS h (by omega)
      linarith [hmem.1, hτ.2]

/-- The core of a strand of a bridged knot: the straightened strand between the depths `1 / 8`
and `7 / 8`. -/
theorem IsBridged.image_core (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b) {g : ℕ}
    (hg : g ≤ 2 * k + 1)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : IsBridged K L lo hi k g) {j : ℕ} (hj : j < 2 * k + 1) :
    L 0 '' Icc (lo j) (hi j) = spoint w ⟨j, hj⟩ '' Icc (1 / 8) (7 / 8) := by
  have hj' : j ≤ 2 * k := by omega
  have e : L 0 '' Icc (lo j) (hi j) = K 0 '' Icc (lo j) (hi j) :=
    Set.image_congr fun τ hτ => hL.eq_of_mem_core hC hS hg hj' hτ
  rw [e, hS.image_Icc hj (hC.a_lt_lo j hj').le (hC.lo_lt_hi j hj').le (hC.hi_lt_b j hj').le,
    hC.height_lo j hj', hC.height_hi j hj']
  by_cases he : Even j
  · rw [if_pos he, if_pos he, show (1 : ℝ) - 7 / 8 = 1 / 8 by norm_num,
      show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num, uIcc_of_le (by norm_num)]
  · rw [if_neg he, if_neg he, show (1 : ℝ) - 7 / 8 = 1 / 8 by norm_num,
      show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num, uIcc_of_ge (by norm_num)]

/-- The carrier of the canonical knot of a word: the straightened strands between the depths
`1 / 8` and `7 / 8`, and the canonical bridges that close them up, the bridge after the strand
`g` at the level `2 + 3 g`. -/
def bridgedCarrier {k : ℕ} (w : List (Fin (2 * k + 1 - 1) × Bool)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  (⋃ j : Fin (2 * k + 1), spoint w j '' Icc (1 / 8) (7 / 8)) ∪
    ⋃ g : Fin (2 * k + 1),
      arch (1 / 8) (2 + 3 * ((g : ℕ) : ℝ)) (g : ℕ) (pTop g) (qSlot k g) (qTop k g)

/-- When all the closing arcs have been replaced by bridges the knot is the canonical one, as a
set. -/
theorem IsBridged.range_eq (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : IsBridged K L lo hi k (2 * k + 1)) : Set.range (L 0) = bridgedCarrier w := by
  have hπ := Real.pi_pos
  apply Set.Subset.antisymm
  · rintro _ ⟨τ', rfl⟩
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos τ' (lo 0)
    have hper : L 0 (τ' + m • (2 * Real.pi)) = L 0 τ' := (L.periodic 0).zsmul m τ'
    rw [← hper]
    generalize τ' + m • (2 * Real.pi) = τ at hm
    obtain ⟨j, hj, h | h⟩ := IsCut.exists_mem lo hi k (τ := τ) ⟨hm.1, hm.2.le⟩
    · refine Or.inl (mem_iUnion.2 ⟨⟨j, by omega⟩, ?_⟩)
      rw [← hL.image_core hC hS le_rfl (by omega)]
      exact ⟨τ, h, rfl⟩
    · refine Or.inr (mem_iUnion.2 ⟨⟨j, by omega⟩, ?_⟩)
      rw [← hL.image j (by omega)]
      exact ⟨τ, h, rfl⟩
  · rintro p (hp | hp)
    · obtain ⟨j, hp⟩ := mem_iUnion.1 hp
      rw [← hL.image_core hC hS le_rfl j.isLt] at hp
      exact Set.image_subset_range _ _ hp
    · obtain ⟨g, hp⟩ := mem_iUnion.1 hp
      rw [← hL.image g g.isLt] at hp
      exact Set.image_subset_range _ _ hp

/-- A bridged knot runs down the strand `0` through its middle point. -/
theorem IsBridged.exists_deriv_eq (hC : IsCut K a b lo hi k) (hS : IsStraight w K a b)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : IsBridged K L lo hi k (2 * k + 1)) :
    ∃ t c : ℝ, c < 0 ∧ L 0 t = spoint w ⟨0, Nat.succ_pos _⟩ (1 / 2) ∧
      deriv (L 0) t = c • deriv (fun ζ : ℝ => spoint w ⟨0, Nat.succ_pos _⟩ (1 - ζ)) (1 / 2) := by
  have h0 : (0 : ℕ) ≤ 2 * k := Nat.zero_le _
  have hcont : ContinuousOn (fun u => K 0 u 2) (Icc (lo 0) (hi 0)) :=
    (Knot.OneBridge.contDiff_coord K 2).continuous.continuousOn
  have hlo := hC.height_lo 0 h0
  have hhi := hC.height_hi 0 h0
  rw [if_pos (by simp)] at hlo hhi
  obtain ⟨t, ht, hzt⟩ : (1 / 2 : ℝ) ∈ (fun u => K 0 u 2) '' Ioo (lo 0) (hi 0) :=
    intermediate_value_Ioo' (hC.lo_lt_hi 0 h0).le hcont
      ⟨by rw [hhi]; norm_num, by rw [hlo]; norm_num⟩
  have hzt' : K 0 t 2 = 1 / 2 := hzt
  have hta : t ∈ Ioo (a 0) (b 0) := ⟨(hC.a_lt_lo 0 h0).trans ht.1, ht.2.trans (hC.hi_lt_b 0 h0)⟩
  have hev : L 0 =ᶠ[𝓝 t] K 0 := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact hL.eq_of_mem_core hC hS le_rfl h0 ⟨hu.1.le, hu.2.le⟩
  refine ⟨t, deriv (fun u => K 0 u 2) t,
    hS.deriv_neg 0 h0 (by simp) t ⟨hta.1.le, hta.2.le⟩, ?_, ?_⟩
  · rw [hev.self_of_nhds, hS.on 0 (Nat.succ_pos _) t ⟨hta.1.le, hta.2.le⟩, hzt']
    norm_num
  · rw [hev.deriv_eq, hS.deriv_eq_smul (Nat.succ_pos _) hta, hzt']

end ShortCircuitArc

open ShortCircuitArc in
/-- (W) **The closing arcs do not matter.** Two knots in short-circuit position for the same
word of a pure braid are isotopic. -/
theorem IsShortCircuitClosure.InPosition.isotopic {k : ℕ}
    {w : List (Fin (2 * k + 1 - 1) × Bool)}
    (hw : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1))
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsShortCircuitClosure.InPosition w K)
    (hK' : IsShortCircuitClosure.InPosition w K') : K.IsotopicB K' := by
  obtain ⟨K₁, a, b, hiso, hS⟩ := exists_isotopic_isStraight hw hK
  obtain ⟨lo, hi, hC⟩ := hS.exists_isCut
  obtain ⟨L, hisoL, hL⟩ := hC.exists_isBridged hS
  obtain ⟨K₁', a', b', hiso', hS'⟩ := exists_isotopic_isStraight hw hK'
  obtain ⟨lo', hi', hC'⟩ := hS'.exists_isCut
  obtain ⟨L', hisoL', hL'⟩ := hC'.exists_isBridged hS'
  have hLL' : L.IsotopicB L' := by
    refine Knot.Link.isotopic_of_range_subset L L' (fun i => ?_) fun i => ?_
    · rw [Subsingleton.elim i 0, hL.range_eq hC hS, hL'.range_eq hC' hS']
    · rw [Subsingleton.elim i 0]
      obtain ⟨t, c, hc, hp, hd⟩ := hL.exists_deriv_eq hC hS
      obtain ⟨t', c', hc', hp', hd'⟩ := hL'.exists_deriv_eq hC' hS'
      refine ⟨t', t, hp'.trans hp.symm, c' / c, div_pos_of_neg_of_neg hc' hc, ?_⟩
      rw [hd', hd, smul_smul, div_mul_cancel₀ _ hc.ne]
  exact ((hiso.trans hisoL).trans hLL').trans (hiso'.trans hisoL').symm

end Braid
