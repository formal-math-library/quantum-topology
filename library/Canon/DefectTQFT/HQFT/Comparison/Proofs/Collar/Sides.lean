/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Segment
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Segment

/-!
# The turned triangles on either side of a gap

The straight point of a turned triangle is a mixture of the bottom or the top with two points that
are both on one side of the broken line of each gap, or are the break itself.  The triangles of a
segment are so on the inner sides of its two lines and the others on an outer side of one of them.
Hence the region of a segment is the interior of the unit of its size, and its closed triangles
make that unit.

## Main definitions

* `FieldTheoryResults.PinchCollar.place`: the place of a triangle among the gaps.
* `FieldTheoryResults.PinchCollar.Beside`: a point on one side of a gap.
* `FieldTheoryResults.PinchCollar.Segment.coord`: the straight place on the page from the middle of a segment.

## Main results

* `FieldTheoryResults.PinchCollar.Segment.mem_segmentOpen_iff`: the region is where the size is below one.
* `FieldTheoryResults.PinchCollar.Segment.gauge_le_one_iff_exists`: its closed triangles are the unit.
-/

open Set Filter Topology
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex IsSize position rimForm rectSize hexSize mid
  halfWide peak slitDir push straighten flatten point spread)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages

noncomputable section

namespace FieldTheoryResults.PinchCollar

variable {n : ℕ}

/-- The place of a triangle among the gaps: it is before the gap `g` exactly if this is at most
`g`. -/
def place : Index n → ℕ
  | .inl (k, _) => k + 1
  | .inr (.inl (g, b)) => g + cond b 1 0
  | .inr (.inr b) => cond b (n + 1) 0

/-- The triangles of a segment are those placed between its gaps. -/
theorem number_mem_segmentTriangles_iff {p r : ℕ} (hpr : p + r ≤ n) (x : Index n) :
    number n x ∈ segmentTriangles n p r ↔ p < place x ∧ place x ≤ p + r := by
  rcases x with ⟨k, b⟩ | ⟨g, b⟩ | b
  · rw [slot_mem_segmentTriangles]
    simp only [place]
    omega
  · rw [gap_mem_segmentTriangles]
    constructor
    · rintro ⟨k, hk, rfl⟩
      cases b <;> simp [place] <;> omega
    · intro h
      cases b <;> simp only [place, cond_true, cond_false, add_zero] at h
      · exact ⟨⟨g - 1, by omega⟩, ⟨by simp; omega, by simp; omega⟩, by simp [Fin.ext_iff]; omega⟩
      · exact ⟨⟨g, by omega⟩, ⟨by simp; omega, by simp; omega⟩, by simp⟩
  · refine iff_of_false corner_notMem_segmentTriangles ?_
    cases b <;> simp [place]
    omega

/-- On the side `ε` of a gap, or its break. -/
def Beside (g : Fin (n + 1)) (ε : ℝ) (P : ℂ) : Prop :=
  P = gapPoint g ∨ |P.im| ≤ 1 ∧ 2 / 5 ≤ ε * (P.re - (gapPoint g).re)

/-- The ends before a gap are on its left, those after it on its right. -/
theorem beside_end (k : Fin n) (g : Fin (n + 1)) :
    ((k : ℕ) < g → Beside g (-1) (position (slots n) (.leftEnd k)) ∧
      Beside g (-1) (position (slots n) (.rightEnd k))) ∧
    ((g : ℕ) ≤ k → Beside g 1 (position (slots n) (.leftEnd k)) ∧
      Beside g 1 (position (slots n) (.rightEnd k))) := by
  obtain ⟨-, hlo, hhi⟩ := gapPoint_spec g
  obtain ⟨iL, iR⟩ := abs_im_end k
  constructor <;> intro h
  · have := (hhi (by omega)).1
    have : (k.val : ℝ) + 1 ≤ g.val := by exact_mod_cast h
    refine ⟨Or.inr ⟨iL, ?_⟩, Or.inr ⟨iR, ?_⟩⟩ <;>
      (try rw [re_leftEnd]) <;> (try rw [re_rightEnd]) <;> linarith
  · have := (hlo (by omega)).1
    have : (g.val : ℝ) ≤ k.val := by exact_mod_cast h
    refine ⟨Or.inr ⟨iL, ?_⟩, Or.inr ⟨iR, ?_⟩⟩ <;>
      (try rw [re_leftEnd]) <;> (try rw [re_rightEnd]) <;> linarith

/-- The breaks are between the sides of the hexagon. -/
theorem re_gapPoint_mem (g : Fin (n + 1)) :
    -(3 / 2 : ℝ) ≤ (gapPoint g).re ∧ (gapPoint g).re ≤ n + 1 / 2 := by
  obtain ⟨-, hlo, hhi⟩ := gapPoint_spec g
  have hg : (g.val : ℝ) ≤ n := by exact_mod_cast Fin.is_le g
  rcases Nat.eq_zero_or_pos g.val with h | h
  · rcases n.eq_zero_or_pos with rfl | hn
    · obtain rfl : g = 0 := Fin.ext h
      simp [gapPoint, gapLeft, gapRight, position, mid, halfWide]
      norm_num
    · obtain ⟨a, b⟩ := hlo (by omega)
      rw [h, Nat.cast_zero] at a b
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      constructor <;> linarith
  · obtain ⟨a, b⟩ := hhi h
    have : (1 : ℝ) ≤ g.val := by exact_mod_cast h
    constructor <;> linarith

/-- The corners at the two sides of the hexagon are beside every gap. -/
theorem beside_rim (g : Fin (n + 1)) :
    Beside g (-1) (position (slots n) .leftUp) ∧ Beside g (-1) (position (slots n) .leftDown) ∧
      Beside g 1 (position (slots n) .rightUp) ∧ Beside g 1 (position (slots n) .rightDown) := by
  have h₁ := re_gapPoint_mem g
  refine ⟨Or.inr ⟨?_, ?_⟩, Or.inr ⟨?_, ?_⟩, Or.inr ⟨?_, ?_⟩, Or.inr ⟨?_, ?_⟩⟩ <;>
    simp [position, mid, halfWide] <;> linarith [h₁.1, h₁.2]

/-- The left end across a gap is on the left of the gaps after it, the right end on the right of
those before it, and so is the break. -/
theorem beside_gap {g g' : Fin (n + 1)} :
    (g' ≤ g → Beside g (-1) (position (slots n) (gapLeft g')) ∧ Beside g (-1) (gapPoint g')) ∧
    (g ≤ g' → Beside g 1 (position (slots n) (gapRight g')) ∧ Beside g 1 (gapPoint g')) := by
  obtain ⟨him, hlo, hhi⟩ := gapPoint_spec g'
  obtain ⟨-, hlo', hhi'⟩ := gapPoint_spec g
  have hgn := Fin.is_le g
  constructor <;> intro h <;> refine ⟨?_, ?_⟩
  · rcases gapLeft_cases g' with ⟨-, e⟩ | ⟨k, rfl, e⟩
    · exact e ▸ (beside_rim g).1
    · exact e ▸ ((beside_end k g).1 (Fin.castSucc_lt_iff_succ_le.2 h)).2
  · rcases h.eq_or_lt with rfl | h'
    · exact Or.inl rfl
    · have := (hlo (lt_of_lt_of_le h' hgn)).1
      have := (hhi' (lt_of_le_of_lt (Nat.zero_le _) h')).1
      have : (g'.val : ℝ) + 1 ≤ g.val := by exact_mod_cast h'
      exact Or.inr ⟨him.trans (by norm_num), by linarith⟩
  · rcases gapRight_cases g' with ⟨-, e⟩ | ⟨k, rfl, e⟩
    · exact e ▸ (beside_rim g).2.2.2
    · exact e ▸ ((beside_end k g).2 h).1
  · rcases h.eq_or_lt with rfl | h'
    · exact Or.inl rfl
    · have := (hhi (lt_of_le_of_lt (Nat.zero_le _) h')).1
      have := (hlo' (lt_of_lt_of_le h' (Fin.is_le g'))).1
      have : (g.val : ℝ) + 1 ≤ g'.val := by exact_mod_cast h'
      exact Or.inr ⟨him.trans (by norm_num), by linarith⟩

/-- **The straight point of a turned triangle**: a mixture of the bottom or the top and two points
on one side of every gap, given by the place of the triangle. -/
theorem exists_straight (w : List (Fin (n - 1) × Bool)) (x : Index n)
    (q : stdSimplex ℝ (Fin 3)) :
    ∃ (o : Fin n → Bool) (a t u v : ℝ) (P P' : ℂ),
      (0 ≤ a ∧ 0 ≤ t ∧ 0 ≤ u ∧ 0 ≤ v) ∧ (a = 0 ∨ t = 0) ∧ a + t + u + v = 1 ∧
      ((turnedLayering w).tri 0 (number n x) q : ℂ) = straighten n (push (slots n) o
        (a • position (slots n) .bottom + t • position (slots n) .top + u • P + v • P')) ∧
      ∀ g : Fin (n + 1), (place x ≤ g → Beside g (-1) P ∧ Beside g (-1) P') ∧
        ((g : ℕ) < place x → Beside g 1 P ∧ Beside g 1 P') := by
  have hs : q 0 + q 1 + q 2 = 1 := Model.sum_simplex q
  have h0 : (0 : ℝ) ≤ q 0 := q.2.1 0
  have h1 : (0 : ℝ) ≤ q 1 := q.2.1 1
  have h2 : (0 : ℝ) ≤ q 2 := q.2.1 2
  by_cases hg : ∃ g b, (gapFlip g).pair b = number n x
  · obtain ⟨g, b, hgb⟩ := hg
    rw [← hgb]
    obtain ⟨c, q', e, hw⟩ := exists_turned_eq w g b q
    obtain ⟨o, ho⟩ := tri_zero_coe w ((gapFlip g).pair c) q'
    rw [point_gap g hw] at ho
    set y := stdSimplex.map (lowerFace turnOrder b).succAbove q with hy
    obtain ⟨f₀, f₁, f₂, f₃⟩ := foldCoords_apply y
    have hm : 0 ≤ min (y 0) (y 3) := le_min (y.2.1 0) (y.2.1 3)
    have hsum : y 0 + y 1 + y 2 + y 3 = 1 := (Fin.sum_univ_four _).symm.trans y.2.2
    have hat : y 0 - min (y 0) (y 3) = 0 ∨ y 3 - min (y 0) (y 3) = 0 := by
      rcases le_total (y 0) (y 3) with h | h
      · exact Or.inl (by rw [min_eq_left h, sub_self])
      · exact Or.inr (by rw [min_eq_right h, sub_self])
    cases b
    · have hz : y 2 = 0 := Model.map_succAbove_apply_self _ _
      obtain rfl : x = .inr (.inl (g, true)) := ((number n).injective hgb).symm
      refine ⟨o, y 0 - min (y 0) (y 3), y 3 - min (y 0) (y 3), y 1, 2 * min (y 0) (y 3),
        position (slots n) (gapRight g), gapPoint g, ⟨sub_nonneg.2 (min_le_left _ _),
          sub_nonneg.2 (min_le_right _ _), y.2.1 1, by linarith⟩, hat, by linarith,
        (congrArg Subtype.val e).trans (ho.trans ?_), fun g' => ⟨fun h => ?_, fun h => ?_⟩⟩
      · refine congrArg (fun z => straighten n (push (slots n) o z)) ?_
        rw [Fin.sum_univ_four, f₀, f₁, f₂, f₃, hz, zero_add]
        simp only
            [gapCorners, gapPoint, show slots n = fun k => (k.val : ℂ) from rfl, Matrix.cons_val]
        simp only [Complex.real_smul]
        push_cast
        ring
      · simp only [place, cond_true] at h
        exact ⟨by
          rcases gapRight_cases g with ⟨rfl, -⟩ | ⟨k, rfl, e'⟩
          · simp at h
            omega
          · exact e' ▸ ((beside_end k g').1 (by simpa using h)).1,
          (beside_gap.1 (Fin.le_def.2 (by omega))).2⟩
      · simp only [place, cond_true] at h
        exact beside_gap.2 (Fin.le_def.2 (by omega))
    · have hz : y 1 = 0 := Model.map_succAbove_apply_self _ _
      obtain rfl : x = .inr (.inl (g, false)) := ((number n).injective hgb).symm
      refine ⟨o, y 0 - min (y 0) (y 3), y 3 - min (y 0) (y 3), y 2, 2 * min (y 0) (y 3),
        position (slots n) (gapLeft g), gapPoint g, ⟨sub_nonneg.2 (min_le_left _ _),
          sub_nonneg.2 (min_le_right _ _), y.2.1 2, by linarith⟩, hat, by linarith,
        (congrArg Subtype.val e).trans (ho.trans ?_), fun g' => ⟨fun h => ?_, fun h => ?_⟩⟩
      · refine congrArg (fun z => straighten n (push (slots n) o z)) ?_
        rw [Fin.sum_univ_four, f₀, f₁, f₂, f₃, hz, zero_add]
        simp only
            [gapCorners, gapPoint, show slots n = fun k => (k.val : ℂ) from rfl, Matrix.cons_val]
        simp only [Complex.real_smul]
        push_cast
        ring
      · simp only [place, cond_false, add_zero] at h
        exact beside_gap.1 (Fin.le_def.2 h)
      · simp only [place, cond_false, add_zero] at h
        exact ⟨by
          rcases gapLeft_cases g with ⟨rfl, -⟩ | ⟨k, rfl, e'⟩
          · simp at h
          · exact e' ▸ ((beside_end k g').2 (by simp at h; omega)).2,
          (beside_gap.2 (Fin.le_def.2 h.le)).2⟩
  · push Not at hg
    obtain ⟨o, ho⟩ := tri_zero_coe w (number n x) q
    have e : ((turnedLayering w).tri 0 (number n x) q : ℂ) =
        straighten n
            (push (slots n) o (point (position (slots n)) (rowCorners n) (number n x) q)) := by
      rw [(turnedLayering_of_notGap w hg).1]
      exact ho
    rcases slot_or_corner_of_notGap hg with ⟨k, b, rfl⟩ | ⟨b, rfl⟩
    · have side : ∀ g : Fin (n + 1), (place (.inl (k, b) : Index n) ≤ g →
          Beside g (-1) (position (slots n) (.leftEnd k)) ∧
            Beside g (-1) (position (slots n) (.rightEnd k))) ∧
          ((g : ℕ) < place (.inl (k, b) : Index n) →
          Beside g 1 (position (slots n) (.leftEnd k)) ∧
            Beside g 1 (position (slots n) (.rightEnd k))) := fun g =>
        ⟨fun h => (beside_end k g).1 h, fun h => (beside_end k g).2 (Nat.lt_succ_iff.1 h)⟩
      cases b
      · refine ⟨o, q 0, 0, q 1, q 2, _, _, ⟨h0, le_rfl, h1, h2⟩, Or.inr rfl, by linarith,
          e.trans (congrArg (fun z => straighten n (push (slots n) o z)) ?_), side⟩
        rw [point, Fin.sum_univ_three, (rowCorners_slot k).1, zero_smul, add_zero]
        rfl
      · refine ⟨o, 0, q 2, q 0, q 1, _, _, ⟨le_rfl, h2, h0, h1⟩, Or.inl rfl, by linarith,
          e.trans (congrArg (fun z => straighten n (push (slots n) o z)) ?_), side⟩
        rw [point, Fin.sum_univ_three, (rowCorners_slot k).2, zero_smul, zero_add]
        show q 0 • position (slots n) (.leftEnd k) + q 1 • position (slots n) (.rightEnd k) +
          q 2 • position (slots n) .top = _
        abel
    · cases b
      · refine ⟨o, q 0, 0, q 1, q 2, position (slots n) .leftDown, position (slots n) .leftUp,
          ⟨h0, le_rfl, h1, h2⟩, Or.inr rfl, by linarith,
          e.trans (congrArg (fun z => straighten n (push (slots n) o z)) ?_),
          fun g => ⟨fun _ => ⟨(beside_rim g).2.1, (beside_rim g).1⟩, fun h => ?_⟩⟩
        · rw [point, Fin.sum_univ_three, (show rowCorners _ (number _ (.inr (.inr false))) = _ from
              (congrArg Prod.fst (rowTable_number _))), zero_smul, add_zero]
          rfl
        · simp [place] at h
      · refine ⟨o, 0, q 2, q 0, q 1, position (slots n) .rightDown, position (slots n) .rightUp,
          ⟨le_rfl, h2, h0, h1⟩, Or.inl rfl, by linarith,
          e.trans (congrArg (fun z => straighten n (push (slots n) o z)) ?_),
          fun g => ⟨fun h => ?_, fun _ => ⟨(beside_rim g).2.2.2, (beside_rim g).2.2.1⟩⟩⟩
        · rw [point, Fin.sum_univ_three, (show rowCorners _ (number _ (.inr (.inr true))) = _ from
              (congrArg Prod.fst (rowTable_number _))), zero_smul, zero_add]
          show q 0 • position (slots n) .rightDown + q 1 • position (slots n) .rightUp +
            q 2 • position (slots n) .top = _
          abel
        · simp only [place, cond_true] at h
          omega

namespace Segment

variable (s : Segment n)

/-- The bracket of a broken line is Lipschitz. -/
theorem abs_bracket_sub {α β δ : ℝ} (hδ : 0 < δ) (hα : δ ≤ α) (hβ : δ ≤ β) (e e' : ℝ) :
    |max e 0 / α + max (-e) 0 / β - (max e' 0 / α + max (-e') 0 / β)| ≤ |e - e'| / δ := by
  have hsplit : |max e 0 - max e' 0| + |max (-e) 0 - max (-e') 0| = |e - e'| := by
    rcases le_total e e' with l | l
    · rw [abs_of_nonpos (sub_nonpos.2 (max_le_max_right 0 l)),
        abs_of_nonneg (sub_nonneg.2 (max_le_max_right 0 (neg_le_neg l))),
        abs_of_nonpos (sub_nonpos.2 l)]
      linarith [max_zero_sub_max_neg_zero_eq_self e, max_zero_sub_max_neg_zero_eq_self e']
    · rw [abs_of_nonneg (sub_nonneg.2 (max_le_max_right 0 l)),
        abs_of_nonpos (sub_nonpos.2 (max_le_max_right 0 (neg_le_neg l))),
        abs_of_nonneg (sub_nonneg.2 l)]
      linarith [max_zero_sub_max_neg_zero_eq_self e, max_zero_sub_max_neg_zero_eq_self e']
  rw [← hsplit, add_div, add_sub_add_comm, ← sub_div, ← sub_div]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_div]
  · exact div_le_div_of_nonneg_left (abs_nonneg _) hδ (hα.trans (le_abs_self α))
  · exact div_le_div_of_nonneg_left (abs_nonneg _) hδ (hβ.trans (le_abs_self β))

/-- **A mixture of the bottom or the top with two points beside a gap of the segment is beside
it.** -/
theorem mul_lineForm_nonneg {g : Fin (n + 1)} (hg : g = s.leftGap ∨ g = s.rightGap) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) {a t u v : ℝ} (h : 0 ≤ a ∧ 0 ≤ t ∧ 0 ≤ u ∧ 0 ≤ v)
    (hat : a = 0 ∨ t = 0) (hsum : a + t + u + v = 1) {P P' z : ℂ} (hP : Beside g ε P)
    (hP' : Beside g ε P') (hz : z = a • position (slots n) .bottom +
      t • position (slots n) .top + u • P + v • P') :
    0 ≤ ε * ((s.lineForm g (z - s.centre) - 1) * (gapPoint g - s.centre).re) := by
  obtain ⟨ha, hsl, -, hd⟩ := s.lineBounds g hg
  obtain ⟨him, -, -⟩ := gapPoint_spec g
  have hr := s.one_le_size
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  set δ := 999 * ((n : ℝ) + 1) with hδ'
  have hδ : 0 < δ := by positivity
  set A := (gapPoint g - s.centre).re with hA
  set σ := (gapPoint g - s.centre).im / A with hσ
  set M := mid n - s.centre
  set α := peak n - σ * M with hα'
  set β := peak n + σ * M with hβ'
  have hσM : δ ≤ α ∧ δ ≤ β := ⟨by linarith [le_abs_self (σ * M)], by linarith [neg_abs_le (σ * M)]⟩
  have hA0 : A ≠ 0 := fun e => by rw [e, abs_zero] at ha; linarith
  have hσA : σ * A = (gapPoint g).im := by
    rw [hσ, div_mul_cancel₀ _ hA0]
    simp
  let E : ℂ → ℝ := fun y => y.im - σ * (y.re - s.centre)
  let N : ℝ → ℝ := fun e => max e 0 / α + max (-e) 0 / β
  let D : ℂ → ℝ := fun y => y.re - (gapPoint g).re
  have hN₀ : N (t * α - a * β) = a + t := by
    rcases hat with rfl | rfl
    · simp only [N, zero_mul, sub_zero]
      rw [max_eq_left (mul_nonneg h.2.1 (by linarith [hσM.1])),
        max_eq_right (neg_nonpos.2 (mul_nonneg h.2.1 (by linarith [hσM.1]))), zero_div, add_zero,
        mul_div_assoc, div_self (by linarith [hσM.1]), mul_one, zero_add]
    · simp only [N, zero_mul, zero_sub, neg_neg]
      rw [max_eq_left (mul_nonneg h.1 (by linarith [hσM.2])),
        max_eq_right (neg_nonpos.2 (mul_nonneg h.1 (by linarith [hσM.2]))), zero_div, zero_add,
        mul_div_assoc, div_self (by linarith [hσM.2]), mul_one, add_zero]
  have hM : |mid n - (gapPoint g).re| ≤ n + 1 := by
    obtain ⟨b₁, b₂⟩ := re_gapPoint_mem g
    rw [abs_le]
    simp only [mid]
    constructor <;> linarith
  have hpt : ∀ {Q}, Beside g ε Q → |(mid n - (gapPoint g).re) * E Q| / δ ≤ ε * D Q := by
    intro Q hQ
    rcases hQ with rfl | ⟨hi, hre⟩
    · have : E (gapPoint g) = 0 := by
        show (gapPoint g).im - σ * _ = 0
        rw [← hσA, hA, Complex.sub_re, Complex.ofReal_re, sub_self]
      simp [this, D]
    · have hεD : ε * D Q = |D Q| := by
        show ε * (Q.re - (gapPoint g).re) = |Q.re - (gapPoint g).re|
        rcases hε with rfl | rfl
        · rw [one_mul, abs_of_nonneg (by linarith)]
        · rw [neg_one_mul, abs_of_nonpos (by linarith)]
      rw [hεD, abs_mul, div_le_iff₀ hδ]
      have hσ1 : |σ| ≤ 1 := hsl.trans ((div_le_one (by linarith)).2 hr)
      have hE : |E Q| ≤ 3 / 2 + |D Q| := by
        have e : E Q = Q.im - (gapPoint g).im - σ * D Q := by
          rw [← hσA]
          simp only [E, D, hA, Complex.sub_re, Complex.ofReal_re]
          ring
        have hσD : |σ * D Q| ≤ |D Q| := by
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) hσ1
        rw [e, abs_le]
        have := abs_le.1 hi
        have := abs_le.1 him
        have := abs_le.1 hσD
        constructor <;> linarith
      have hD : 2 / 5 ≤ |D Q| := hεD ▸ hre
      refine (mul_le_mul hM hE (abs_nonneg _) (by positivity)).trans ?_
      rw [hδ']
      nlinarith
  have hEz : E z = t * α - a * β + (u * E P + v * E P') := by
    subst hz
    simp [E, hα', hβ', M, position]
    linear_combination (-(σ * s.centre)) * hsum
  have key : (s.lineForm g (z - s.centre) - 1) * A =
      D z - (mid n - (gapPoint g).re) * N (E z) := by
    have e : ∀ y : ℂ, (y - s.centre).re = y.re - s.centre ∧ (y - s.centre).im = y.im := fun y => by
      simp
    simp only [lineForm, sideForm, (e z).1, (e z).2]
    rw [← hA, ← hσ]
    show _ = _ - _ * (max (z.im - σ * (z.re - s.centre)) 0 / α +
      max (-(z.im - σ * (z.re - s.centre))) 0 / β)
    rw [show (mid n - (gapPoint g).re) = M - A by simp [M, hA], show D z = z.re - s.centre - A by
      simp [D, hA]]
    field_simp
    ring
  have hDz : D z = (a + t) * (mid n - (gapPoint g).re) + (u * D P + v * D P') := by
    subst hz
    simp [D, position]
    linear_combination (gapPoint g).re * hsum
  have hLip := abs_bracket_sub hδ hσM.1 hσM.2 (E z) (t * α - a * β)
  rw [hEz, add_sub_cancel_left, ← hEz, show max (t * α - a * β) 0 / α +
    max (-(t * α - a * β)) 0 / β = a + t from hN₀] at hLip
  have herr : |(mid n - (gapPoint g).re) * (N (E z) - (a + t))| ≤ ε * (u * D P + v * D P') := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left hLip (abs_nonneg _)).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left (hpt hP) h.2.2.1
    have h₂ := mul_le_mul_of_nonneg_left (hpt hP') h.2.2.2
    rw [abs_mul] at h₁ h₂
    have h₃ : |u * E P + v * E P'| ≤ u * |E P| + v * |E P'| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h.2.2.1, abs_of_nonneg h.2.2.2]
    calc |mid n - (gapPoint g).re| * (|u * E P + v * E P'| / δ)
        ≤ |mid n - (gapPoint g).re| * ((u * |E P| + v * |E P'|) / δ) := by gcongr
      _ = u * (|mid n - (gapPoint g).re| * |E P| / δ) +
          v * (|mid n - (gapPoint g).re| * |E P'| / δ) := by ring
      _ ≤ _ := by linarith
  rw [key, hDz]
  have := abs_le.1 herr
  rcases hε with rfl | rfl <;> linarith

/-- The unit of the size by its forms. -/
theorem gauge_le_one_iff (v : ℂ) : s.gauge v ≤ 1 ↔ s.lineForm s.leftGap v ≤ 1 ∧
    s.lineForm s.rightGap v ≤ 1 ∧ ∀ i, s.boxForm i v ≤ 1 := by
  simp [gauge, and_assoc]

/-- Near a slot is strictly inside the hexagon. -/
theorem boxForm_lt_one_of_near {k : Fin n} {z : ℂ} (hz : ‖z - slots n k‖ ≤ 1 / 10) (i : Fin 6) :
    s.boxForm i (z - s.centre) < 1 := by
  rw [(s.boxForm_lt_one_iff i _).2, add_sub_cancel]
  rcases eq_or_ne (z - mid n : ℂ) 0 with e | e
  · rw [e, show (0 : ℂ) = (0 : ℝ) • (0 : ℂ) from (zero_smul _ _).symm, Model.rimForm_smul,
      zero_mul]
    exact one_pos
  refine ((Model.rimForm_le_hexSize n i _).trans_lt (Model.size_lt_rectSize n e).1).trans_le ?_
  have a₁ := abs_le.1 ((Complex.abs_re_le_norm _).trans hz)
  have a₂ := abs_le.1 ((Complex.abs_im_le_norm _).trans hz)
  have hkn : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ k.val := k.val.cast_nonneg
  simp [slots] at a₁ a₂
  refine max_le ?_ ?_ <;> rw [div_le_one (by positivity), abs_le] <;>
    simp [mid] <;> constructor <;> linarith

/-- The gap before is left of the middle, the gap after right of it. -/
theorem re_gapPoint_lt : (gapPoint s.leftGap - s.centre).re < 0 ∧
    0 < (gapPoint s.rightGap - s.centre).re := by
  have hr := s.one_le_size
  refine ⟨?_, ?_⟩
  · have := ((gapPoint_spec s.leftGap).2.1 (by
      have := s.first_add_le; have := s.size_pos; simp [leftGap]; omega)).1
    simp [leftGap, centre] at this ⊢
    linarith
  · have := ((gapPoint_spec s.rightGap).2.2 (by have := s.size_pos; simp [rightGap]; omega)).1
    simp [rightGap, centre] at this ⊢
    linarith

variable (w : List (Fin (n - 1) × Bool))

/-- The straight place of a point of the page, seen from the middle of the segment. -/
def coord (x : page n) : ℂ :=
  flatten n (x : ℂ) - s.centre

/-- A point of the page is straight in the hexagon. -/
theorem hexSize_coord_le (x : page n) : hexSize n ((s.centre : ℂ) + s.coord x - mid n) ≤ 1 := by
  have h := (Model.norm_straighten_add_nine_le_iff n (flatten n (x : ℂ))).1.1
    (by rw [Model.straighten_flatten]; exact x.2.1)
  rw [coord, add_sub_cancel]
  exact h

/-- The forms of the hexagon are at most one on the page. -/
theorem boxForm_coord_le (i : Fin 6) (x : page n) : s.boxForm i (s.coord x) ≤ 1 :=
  (s.boxForm_lt_one_iff i _).1.2 ((Model.rimForm_le_hexSize n i _).trans (s.hexSize_coord_le x))

/-- **A closed triangle of the segment is in the unit, any other one outside the interior.** -/
theorem gauge_coord_tri (i : Fin (4 * (n + 1))) (q : stdSimplex ℝ (Fin 3)) :
    (i ∈ segmentTriangles n s.first s.size →
        s.gauge (s.coord ((turnedLayering w).tri 0 i q)) ≤ 1) ∧
      (i ∉ segmentTriangles n s.first s.size →
        1 ≤ s.gauge (s.coord ((turnedLayering w).tri 0 i q))) := by
  obtain ⟨x, rfl⟩ := (number n).surjective i
  obtain ⟨o, a, t, u, v, P, P', h, hat, hsum, e, hside⟩ := exists_straight w x q
  set z := a • position (slots n) .bottom + t • position (slots n) .top + u • P + v • P' with hz
  obtain ⟨hL, hR⟩ := s.re_gapPoint_lt
  have after : ∀ g, (g = s.leftGap ∨ g = s.rightGap) → (g : ℕ) < place x →
      0 ≤ (s.lineForm g (z - s.centre) - 1) * (gapPoint g - s.centre).re := fun g hg hgx => by
    have := s.mul_lineForm_nonneg hg (Or.inl rfl) h hat hsum ((hside g).2 hgx).1
      ((hside g).2 hgx).2 hz
    rwa [one_mul] at this
  have before : ∀ g, (g = s.leftGap ∨ g = s.rightGap) → place x ≤ (g : ℕ) →
      (s.lineForm g (z - s.centre) - 1) * (gapPoint g - s.centre).re ≤ 0 := fun g hg hgx => by
    have := s.mul_lineForm_nonneg hg (Or.inr rfl) h hat hsum ((hside g).1 hgx).1
      ((hside g).1 hgx).2 hz
    rw [neg_one_mul] at this
    linarith
  have hmem := number_mem_segmentTriangles_iff s.first_add_le x
  have ecoord : s.coord ((turnedLayering w).tri 0 (number n x) q) =
      push (slots n) o z - s.centre := by
    rw [coord, e, Model.flatten_straighten]
  have inner : number n x ∈ segmentTriangles n s.first s.size →
      s.lineForm s.leftGap (z - s.centre) ≤ 1 ∧ s.lineForm s.rightGap (z - s.centre) ≤ 1 :=
          fun hi =>
    ⟨by nlinarith [after _ (Or.inl rfl) (hmem.1 hi).1],
      by nlinarith [before _ (Or.inr rfl) (hmem.1 hi).2]⟩
  have outer : number n x ∉ segmentTriangles n s.first s.size →
      1 ≤ s.gauge (z - s.centre) := fun hi => by
    rcases not_and_or.1 (mt hmem.2 hi) with hlt | hlt
    · refine le_max_of_le_left (le_max_of_le_left ?_)
      nlinarith [before _ (Or.inl rfl) (not_lt.1 hlt)]
    · refine le_max_of_le_left (le_max_of_le_right ?_)
      nlinarith [after _ (Or.inr rfl) (not_le.1 hlt)]
  have hc := isCentres_slots (n := n)
  by_cases hk : ∃ k, ‖z - slots n k‖ < 1 / 10
  · obtain ⟨k, hk⟩ := hk
    have h' := (Model.norm_push_sub_lt hc o hk).le
    by_cases hks : s.first ≤ (k : ℕ) ∧ (k : ℕ) < s.first + s.size
    · have low : ∀ y : ℂ, ‖y - slots n k‖ ≤ 1 / 10 → s.gauge (y - s.centre) < 1 := fun y hy => by
        rcases eq_or_ne (y - s.centre : ℂ) 0 with h0 | h0
        · rw [h0, s.isSize_gauge.map_zero]
          exact one_pos
        · exact (s.gauge_lt_rect h0).trans_le
              ((s.rect_le_core hks.1 hks.2 hy).trans s.core_mem.2.le)
      exact ⟨fun _ => ecoord ▸ (low _ h').le, fun hi => absurd (low _ hk.le) (not_lt.2 (outer hi))⟩
    · have hks' : (k : ℕ) < s.first ∨ s.first + s.size ≤ (k : ℕ) := by omega
      refine ⟨fun hi => ?_, fun _ => ecoord ▸ (s.one_lt_gauge_of_slot k.isLt hks' h').le⟩
      refine absurd (s.one_lt_gauge_of_slot k.isLt hks' hk.le) (not_lt.2 ?_)
      exact (s.gauge_le_one_iff _).2 ⟨(inner hi).1, (inner hi).2,
        fun i => (s.boxForm_lt_one_of_near hk.le i).le⟩
  · push Not at hk
    rw [Model.push_of_far o hk] at ecoord
    rw [ecoord]
    refine ⟨fun hi => (s.gauge_le_one_iff _).2 ⟨(inner hi).1, (inner hi).2, fun i => ?_⟩, outer⟩
    rw [← ecoord]
    exact s.boxForm_coord_le i _

end Segment

end FieldTheoryResults.PinchCollar

end
