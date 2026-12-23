/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Sheets

/-!
# The standard rim is isotopic to that of any segment

The turned triangles of a segment, moved onto its rectangle, are the two cones of its shape opened
and moved, at a point of the cones that the segment does not enter.  So a segment of shapes from
the whole row to the segment gives an isotopy of the rectangle less the holes that takes the
standard triangles to those of the segment and fixes the circles.

## Main definitions

* `FieldTheoryResults.PinchCollar.Segment.shape`: the shape of a segment.
* `FieldTheoryResults.PinchCollar.Segment.localIndex`: its triangles among those of the page.

## Main results

* `FieldTheoryResults.PinchCollar.Shape.moved_pole`: a pole is moved near the middle of a long edge.
* `FieldTheoryResults.PinchCollar.Segment.exists_shapeIsotopy`: the isotopy.
-/

open Set Filter Topology
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (position slitDir frame push opened straighten flatten
  rimForm point)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open FieldTheoryResults.CutExterior (couponPage wholeSegment wholeSegment_centre stdFace)

noncomputable section

namespace FieldTheoryResults.PinchCollar

variable {n : ℕ}

/-- The point of the cones under a point of a turned triangle, with the corners in increasing
order: at a slit the side is fixed, in a half of a gap it is that of the nearer pole. -/
def sheetPoint (r : ℕ) : Index r → stdSimplex ℝ (Fin 3) → Sheet r
  | .inl (k, b), q =>
    (b, projIcc 0 1 zero_le_one (cond b (q 2) (q 0)),
      projIcc (-((r : ℝ) / 2)) (r / 2) (neg_le_self (by positivity))
        ((k : ℕ) + 1 / 2 + slitReach * (cond b (q 1 - q 0) (q 2 - q 1) /
          cond b (q 0 + q 1) (q 1 + q 2)) - r / 2))
  | .inr (.inl (g, e)), q =>
    (decide (q 0 ≤ q 2), projIcc 0 1 zero_le_one (q 0 + q 2 - 2 * min (q 0) (q 2)),
      projIcc (-((r : ℝ) / 2)) (r / 2) (neg_le_self (by positivity))
        ((g : ℕ) + cond e 1 (-1) * (q 1 / (q 1 + 2 * min (q 0) (q 2)) * gapRun) - r / 2))
  | .inr (.inr b), q =>
    (b, projIcc 0 1 zero_le_one (q 0),
      projIcc (-((r : ℝ) / 2)) (r / 2) (neg_le_self (by positivity)) 0)

/-- **A pole is moved onto its long edge**, near the middle, to the middle if it is over it. -/
theorem Shape.moved_pole {r : ℕ} (S : Shape r) (b : Bool) (x : Shape.span r) :
    |(S.moved (b, ⟨1, zero_le_one, le_rfl⟩, x)).re - Model.mid r| ≤ 1 / 8 ∧
      (S.moved (b, ⟨1, zero_le_one, le_rfl⟩, x)).im = cond b (1 / 8) (-(1 / 8)) ∧
      (S.mid = 0 → (S.moved (b, ⟨1, zero_le_one, le_rfl⟩, x)).re = Model.mid r) := by
  set p : Sheet r := (b, ⟨1, zero_le_one, le_rfl⟩, x) with hp
  set s := wholeSegment S.size_pos with hs
  have hH : 12 * |S.mid| + 12 ≤ S.height := by
    linarith [S.le_height, abs_nonneg S.left.re, abs_nonneg S.right.re]
  have hy : |cond b S.height (-S.height)| = S.height := by
    cases b <;> simp [abs_of_nonneg (show (0 : ℝ) ≤ S.height by linarith [abs_nonneg S.mid])]
  have hspot : S.spot p = S.pole b := by simp [Shape.spot, Shape.cone, hp]
  have hopen : S.openedSpot p = Model.mid r + S.pole b := by
    rw [Shape.openedSpot, hspot, Model.push_of_far _ fun k => ?_]
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [slots, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.natCast_im,
      zero_add, sub_zero, Shape.pole, hy]
    linarith [abs_nonneg S.mid]
  set t := (1 - (1 : ℝ)) + 1 * radialScale s.core s.rect S.gauge (S.pole b) with ht
  have ht0 : 0 < t := (radialFactor_mem s.isSize_rect S.isSize_gauge S.gauge_lt_rect
    s.core_mem.1 s.core_mem.2 (S.pole b) (s := 1) ⟨zero_le_one, le_rfl⟩).1
  have hm : S.moved p = Model.mid r + t • S.pole b := by
    rw [Shape.moved, hopen, add_sub_cancel_left]
    rfl
  have hone : s.rect (t • S.pole b) = 1 := by
    have := (S.moved_spec p).2.2 (Or.inl rfl)
    rwa [hm, add_sub_cancel_left] at this
  rw [s.isSize_rect.smul t ht0.le, Segment.rect, max_eq_right] at hone
  · simp only [Shape.pole, hy] at hone
    have ht1 : t * S.height = 1 / 8 := by linarith
    refine ⟨?_, ?_, fun h => ?_⟩
    · rw [hm]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.smul_re, smul_eq_mul, Shape.pole,
        add_sub_cancel_left, abs_mul, abs_of_pos ht0]
      linarith [mul_le_mul_of_nonneg_left (show |S.mid| ≤ S.height by linarith [abs_nonneg S.mid])
        ht0.le]
    · rw [hm]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.smul_im, smul_eq_mul, Shape.pole,
        zero_add]
      cases b <;> simp only [cond_true, cond_false] <;> linarith
    · rw [hm]
      simp [Shape.pole, h]
  · have hr : (3 / 8 : ℝ) ≤ (s.size : ℝ) / 2 - 1 / 8 := by
      linarith [show (1 : ℝ) ≤ s.size from Nat.one_le_cast.2 S.size_pos]
    refine (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hr).trans ?_
    simp only [Shape.pole, hy]
    linarith [abs_nonneg S.mid]

namespace Segment

variable (s : Segment n)

/-- A triangle of the segment among those of the page. -/
def localIndex : Index s.size → Index n
  | .inl (k, b) => .inl (⟨s.first + k, by have := s.first_add_le; omega⟩, b)
  | .inr (.inl (g, e)) => .inr (.inl (⟨s.first + g, by have := s.first_add_le; omega⟩, e))
  | .inr (.inr b) => .inr (.inr b)

/-- **The shape of a segment.** -/
def shape : Shape s.size where
  mid := Model.mid n - s.centre
  height := Model.peak n
  left := gapPoint s.leftGap - s.centre
  right := gapPoint s.rightGap - s.centre
  size_pos := s.size_pos
  left_re := by
    have := ((gapPoint_spec s.leftGap).2.1 (by
      have := s.first_add_le; have := s.size_pos; simp [leftGap]; omega)).1
    simp [leftGap, centre] at this ⊢
    linarith
  right_re := by
    have := ((gapPoint_spec s.rightGap).2.2 (by have := s.size_pos; simp [rightGap]; omega)).1
    simp [rightGap, centre] at this ⊢
    linarith
  left_im := by simpa using (gapPoint_spec s.leftGap).1
  right_im := by simpa using (gapPoint_spec s.rightGap).1
  le_height := by
    obtain ⟨a, a'⟩ := re_gapPoint_mem s.leftGap
    obtain ⟨b, b'⟩ := re_gapPoint_mem s.rightGap
    have := s.one_le_size
    have := s.add_le
    have : (0 : ℝ) ≤ s.first := Nat.cast_nonneg _
    have hc : 0 ≤ s.centre ∧ s.centre ≤ n := by
      simp only [centre]
      constructor <;> linarith
    have h₁ : |(gapPoint s.leftGap - s.centre).re| ≤ n + 2 := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      rw [abs_le]
      constructor <;> linarith [hc.1, hc.2]
    have h₂ : |(gapPoint s.rightGap - s.centre).re| ≤ n + 2 := by
      simp only [Complex.sub_re, Complex.ofReal_re]
      rw [abs_le]
      constructor <;> linarith [hc.1, hc.2]
    have h₃ : |Model.mid n - s.centre| ≤ n + 2 := by
      simp only [Model.mid]
      rw [abs_le]
      constructor <;> linarith [hc.1, hc.2]
    simp only [Model.peak]
    linarith

/-- The cones of the shape lie in the hexagon. -/
theorem boxForm_cone_le (i : Fin 6) (b : Bool) {t x : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Shape.span s.size) : s.boxForm i (s.shape.cone b t x) ≤ 1 := by
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hP := Model.one_lt_peak n
  have hw := Model.halfWide_pos n
  have hc : rimForm n i ((s.centre : ℂ) + s.shape.chain x - Model.mid n) ≤ 1 := by
    refine (Model.rimForm_le_hexSize n i _).trans ?_
    obtain ⟨a, a'⟩ := s.shape.re_chain_mem hx
    obtain ⟨c, c'⟩ := re_gapPoint_mem s.leftGap
    obtain ⟨d, d'⟩ := re_gapPoint_mem s.rightGap
    have hy := s.shape.abs_im_chain hx
    simp only [shape, Complex.sub_re, Complex.ofReal_re] at a a'
    set z := (s.centre : ℂ) + s.shape.chain x - Model.mid n with hz
    have hzr : |z.re| ≤ ((n : ℝ) + 2) / 2 := by
      rw [abs_le]
      simp only [hz, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Model.mid]
      simp only [shape] at a a' ⊢
      constructor <;> linarith
    have hzi : |z.im| ≤ 3 := by simpa [hz] using hy
    refine max_le ((div_le_one hw).2 (hzr.trans (by unfold Model.halfWide; linarith))) ?_
    have h1 : |z.im| / Model.peak n ≤ 3 / Model.peak n :=
      div_le_div_of_nonneg_right hzi (by linarith)
    have h2 : |z.re| * ((1 - 1 / Model.peak n) / Model.halfWide n) ≤
        ((n : ℝ) + 2) / 2 * (1 / Model.halfWide n) :=
      mul_le_mul hzr (div_le_div_of_nonneg_right
        (by linarith [show (0 : ℝ) ≤ 1 / Model.peak n by positivity]) hw.le)
        (div_nonneg (sub_nonneg.2 ((div_le_one (by linarith)).2 hP.le)) hw.le) (by positivity)
    have h3 : 3 / Model.peak n + ((n : ℝ) + 2) / 2 * (1 / Model.halfWide n) ≤ 1 := by
      simp only [Model.peak, Model.halfWide]
      field_simp
      nlinarith
    linarith
  have hp : rimForm n i ((s.centre : ℂ) + s.shape.pole b - Model.mid n) ≤ 1 := by
    refine (Model.rimForm_le_hexSize n i _).trans ?_
    have e : (s.centre : ℂ) + s.shape.pole b - Model.mid n =
        ⟨0, cond b (Model.peak n) (-Model.peak n)⟩ := by
      apply Complex.ext <;> simp [Shape.pole, shape]
    rw [e]
    have hp0 : |cond b (Model.peak n) (-Model.peak n)| = Model.peak n := by
      cases b <;> simp [abs_of_pos (zero_lt_one.trans hP)]
    refine max_le (by simp) ?_
    simp [hp0, div_self (zero_lt_one.trans hP).ne']
  rw [(s.boxForm_lt_one_iff i _).1, Shape.cone,
    show (s.centre : ℂ) + ((1 - t) • s.shape.chain x + t • s.shape.pole b) - Model.mid n =
      (1 - t) • ((s.centre : ℂ) + s.shape.chain x - Model.mid n) +
        t • ((s.centre : ℂ) + s.shape.pole b - Model.mid n) by
      simp only [Complex.real_smul]
      push_cast
      ring,
    rimForm_add, Model.rimForm_smul, Model.rimForm_smul]
  have := mul_le_mul_of_nonneg_left hc (sub_nonneg.2 ht.2)
  have := mul_le_mul_of_nonneg_left hp ht.1
  linarith

/-- **The size of a segment is that of its shape**: the hexagon adds nothing. -/
theorem gauge_eq_shape : s.gauge = s.shape.gauge := by
  funext v
  show max (s.shape.gauge v) _ = _
  refine max_eq_left (Finset.sup'_le _ _ fun i _ => ?_)
  rcases eq_or_ne v 0 with rfl | hv
  · rw [s.shape.isSize_gauge.map_zero, boxForm,
      show (0 : ℂ) = (0 : ℝ) • (0 : ℂ) from (zero_smul _ _).symm, Model.rimForm_smul, zero_mul,
      zero_div]
  have hg := s.shape.isSize_gauge.pos v hv
  obtain ⟨b, t, ht, x, hx, e⟩ := s.shape.exists_cone_eq (v := (s.shape.gauge v)⁻¹ • v)
    (by rw [s.shape.gauge_smul (inv_nonneg.2 hg.le), inv_mul_cancel₀ hg.ne'])
  have h := s.boxForm_cone_le i b ht hx
  rw [e, boxForm, Model.rimForm_smul, mul_div_assoc, inv_mul_le_iff₀ hg, mul_one] at h
  exact h

/-- The point of the page under a point of the cones, before the opening. -/
def sheetBase (p : Sheet s.size) : ℂ :=
  (s.centre : ℂ) + s.shape.spot p

/-- The middle of the segment is that of the row moved to the first slot. -/
theorem centre_eq : (s.centre : ℂ) = s.first + Model.mid s.size := by
  simp [centre, Model.mid]

/-- A slot at a point of the cones inside its slit is one of the segment. -/
theorem onSlit_base {p : Sheet s.size} {k : Fin n}
    (h₀ : (frame (slots n k) (s.sheetBase p)).im = 0)
    (h₁ : |(frame (slots n k) (s.sheetBase p)).re| < 1 / 20) :
    ∃ j : Fin s.size, (k : ℕ) = s.first + j ∧ (p.2.1 : ℝ) = 0 ∧
      |(p.2.2 : ℝ) - ((j : ℕ) + 1 / 2 - (s.size : ℝ) / 2)| < slitReach := by
  have hnear : ‖s.sheetBase p - slots n k‖ ≤ 1 / 10 := by
    rw [← Model.norm_frame]
    have := Complex.norm_le_abs_re_add_abs_im (frame (slots n k) (s.sheetBase p))
    rw [h₀, abs_zero, add_zero] at this
    linarith
  by_cases hks : s.first ≤ (k : ℕ) ∧ (k : ℕ) < s.first + s.size
  · refine ⟨⟨k - s.first, by omega⟩, by simp; omega, ?_⟩
    refine (s.shape.onSlit_iff p _).1 ?_
    have e : frame (slots s.size ⟨k - s.first, by omega⟩) (Model.mid s.size + s.shape.spot p) =
        frame (slots n k) (s.sheetBase p) := by
      simp only [frame, sheetBase, s.centre_eq, slots]
      push_cast [Nat.cast_sub hks.1]
      ring
    rw [e]
    exact ⟨h₀, h₁⟩
  · have h := s.one_lt_gauge_of_slot k.isLt (by omega) (z := s.sheetBase p) hnear
    rw [sheetBase, add_sub_cancel_left, s.gauge_eq_shape] at h
    exact absurd (s.shape.gauge_cone p.1 p.2.1.2 p.2.2.2).1 h.not_ge

/-- The opening at the slots of the page is that at the slots of the segment. -/
theorem push_base (p : Sheet s.size) :
    push (slots n) (fun _ => p.1) (s.sheetBase p) = s.first + s.shape.openedSpot p := by
  set f : Fin s.size → Fin n := fun j => ⟨s.first + j, by have := s.first_add_le; omega⟩ with hf
  have hfi : Function.Injective f := fun a b e => Fin.ext (by simpa [hf] using e)
  rw [push, Shape.openedSpot, push]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun k _ hk => ?_,
    Finset.sum_image fun a _ b _ => @hfi a b, ← add_assoc, ← add_assoc]
  · refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
    · rw [sheetBase, s.centre_eq]
    · have e : frame (slots n (f j)) (s.sheetBase p) =
          frame (slots s.size j) (Model.mid s.size + s.shape.spot p) := by
        simp only [frame, sheetBase, s.centre_eq, slots, hf]
        push_cast
        ring
      rw [e]
  · rw [Model.opened_of_far _ ?_, sub_self, zero_smul]
    rw [Model.norm_frame]
    by_contra hlt
    have hks : ¬(s.first ≤ (k : ℕ) ∧ (k : ℕ) < s.first + s.size) := fun h => hk
      (Finset.mem_image.2 ⟨⟨k - s.first, by omega⟩, Finset.mem_univ _, Fin.ext
        (by simp [hf]; omega)⟩)
    have h := s.one_lt_gauge_of_slot k.isLt (by omega) (z := s.sheetBase p) (not_le.1 hlt).le
    rw [sheetBase, add_sub_cancel_left, s.gauge_eq_shape] at h
    exact absurd (s.shape.gauge_cone p.1 p.2.1.2 p.2.2.2).1 h.not_ge

/-- Off the insides of the slits every choice of sides opens as the side of the cone. -/
theorem push_eq_of_not_slit {p : Sheet s.size}
    (h : ∀ j : Fin s.size, (p.2.1 : ℝ) = 0 →
      slitReach ≤ |(p.2.2 : ℝ) - ((j : ℕ) + 1 / 2 - (s.size : ℝ) / 2)|) (o : Fin n → Bool) :
    push (slots n) o (s.sheetBase p) = push (slots n) (fun _ => p.1) (s.sheetBase p) :=
  (Model.push_eq_push_iff isCentres_slots _ _ _ _).2 ⟨rfl, fun k h₀ h₁ => by
    obtain ⟨j, -, ht, hd⟩ := s.onSlit_base h₀ h₁
    exact absurd hd (h j ht).not_gt⟩

/-- The ends of a slit of the segment on its chain. -/
theorem chain_slit_ends (j : Fin s.size) :
    (s.centre : ℂ) + s.shape.chain ((j : ℕ) + 1 / 2 + -slitReach - (s.size : ℝ) / 2) =
        position (slots n) (.leftEnd ⟨s.first + j, by have := s.first_add_le; omega⟩) ∧
      (s.centre : ℂ) + s.shape.chain ((j : ℕ) + 1 / 2 + slitReach - (s.size : ℝ) / 2) =
        position (slots n) (.rightEnd ⟨s.first + j, by have := s.first_add_le; omega⟩) := by
  have h := slit_consts.1
  rw [s.shape.chain_slit j.isLt (by rw [abs_neg, abs_of_pos h]),
    s.shape.chain_slit j.isLt (by rw [abs_of_pos h])]
  constructor <;> apply Complex.ext <;>
    simp [position, slots, slitDir, slitRise, slitReach, centre] <;> ring

/-- The middle of a gap of the segment on its chain. -/
theorem chain_gap {g : ℕ} (hg : g ≤ s.size) :
    (s.centre : ℂ) + s.shape.chain ((g : ℝ) - (s.size : ℝ) / 2) =
      gapPoint (n := n) ⟨s.first + g, by have := s.first_add_le; omega⟩ := by
  obtain ⟨hL, hR⟩ := s.shape.chain_ends
  rcases Nat.eq_zero_or_pos g with rfl | h₀
  · rw [Nat.cast_zero, zero_sub, hL]
    simp [shape, leftGap]
  rcases hg.lt_or_eq with h₁ | rfl
  · have := s.first_add_le
    have hlt : s.first + g < n + 1 := by omega
    rw [gapPoint_of_inner (g := ⟨s.first + g, hlt⟩) (show 0 < s.first + g by omega)
      (show s.first + g < n by omega)]
    obtain ⟨hr, -, -, -, hgr, -⟩ := slit_consts
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast h₀
    have hg2 : (g : ℝ) + 1 ≤ s.size := by exact_mod_cast h₁
    have hl : leftRamp s.size ((g : ℝ) - (s.size : ℝ) / 2) = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith [slit_consts.2.2.2.2.2.2.2])
        (by linarith))
    have hr' : rightRamp s.size ((g : ℝ) - (s.size : ℝ) / 2) = 0 :=
      max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith [slit_consts.2.2.2.2.2.2.2])
        (by linarith))
    have hw : wave s.size ((g : ℝ) - (s.size : ℝ) / 2) = 0 := by
      rw [show (g : ℝ) - (s.size : ℝ) / 2 = g + 1 / 2 + -(1 / 2) - s.size / 2 by ring,
        wave_add s.size g (by norm_num), tooth_half.2]
    rw [Shape.chain, hl, hr', hw]
    apply Complex.ext <;> simp [centre]
    ring
  · rw [sub_half, hR]
    simp [shape, rightGap]

/-- The abscissa of a mixture of two numbers is between them. -/
theorem ratio_mem {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u / (u + v) ∈ Icc (0 : ℝ) 1 ∧ (u + v) * (u / (u + v)) = u := by
  rcases (add_nonneg hu hv).lt_or_eq with h | h
  · exact ⟨⟨by positivity, (div_le_one h).2 (by linarith)⟩, mul_div_cancel₀ _ h.ne'⟩
  · rw [← h, div_zero, mul_zero]
    exact ⟨⟨le_rfl, zero_le_one⟩, by linarith⟩

variable (w : List (Fin (n - 1) × Bool))

/-- **A turned triangle at a slit is an opened cone.** -/
theorem flatten_tri_slot (k : Fin s.size) (b : Bool) (q : stdSimplex ℝ (Fin 3)) :
    flatten n ((turnedLayering w).tri 0 (number n (s.localIndex (.inl (k, b)))) q : ℂ) =
      s.first + s.shape.openedSpot (sheetPoint s.size (.inl (k, b)) q) := by
  set K : Fin n := ⟨s.first + k, by have := s.first_add_le; omega⟩ with hK
  obtain ⟨hreach, hreach', -⟩ := slit_consts
  have hkr : ((k : ℕ) : ℝ) + 1 ≤ s.size := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
  -- the straight point
  let Z : stdSimplex ℝ (Fin 3) → ℂ := fun q =>
    point (position (slots n)) (rowCorners n) (number n (.inl (K, b))) q
  have hZ : ∀ q, s.sheetBase (sheetPoint s.size (.inl (k, b)) q) = Z q ∧
      ((sheetPoint s.size (.inl (k, b)) q).2.1 : ℝ) = cond b (q 2) (q 0) := by
    intro q
    have hs := Model.sum_simplex q
    have h0 : (0 : ℝ) ≤ q 0 := q.2.1 0
    have h1 : (0 : ℝ) ≤ q 1 := q.2.1 1
    have h2 : (0 : ℝ) ≤ q 2 := q.2.1 2
    obtain ⟨⟨a₀, a₁⟩, hmul⟩ : cond b (q 1) (q 2) / cond b (q 0 + q 1) (q 1 + q 2) ∈ Icc (0 : ℝ) 1 ∧
        cond b (q 0 + q 1) (q 1 + q 2) * (cond b (q 1) (q 2) / cond b (q 0 + q 1) (q 1 + q 2)) =
          cond b (q 1) (q 2) := by
      cases b
      · simpa [add_comm] using ratio_mem h2 h1
      · simpa [add_comm] using ratio_mem h1 h0
    set d := slitReach * (cond b (q 1 - q 0) (q 2 - q 1) / cond b (q 0 + q 1) (q 1 + q 2)) with hd
    have hd' : |d| ≤ slitReach := by
      rw [hd, abs_mul, abs_of_pos hreach]
      refine mul_le_of_le_one_right hreach.le ?_
      rw [abs_div]
      refine div_le_one_of_le₀ ?_ (abs_nonneg _)
      cases b <;> simp only [cond_true, cond_false] <;>
        rw [abs_of_nonneg (a := _ + _) (by linarith)] <;> rw [abs_le] <;> constructor <;> linarith
    obtain ⟨a, a'⟩ := abs_le.1 hd'
    have hx : ((sheetPoint s.size (.inl (k, b)) q).2.2 : ℝ) =
        (k : ℕ) + 1 / 2 + d - (s.size : ℝ) / 2 := by
      simp only [sheetPoint]
      rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
    have ht : ((sheetPoint s.size (.inl (k, b)) q).2.1 : ℝ) = cond b (q 2) (q 0) := by
      simp only [sheetPoint]
      rw [projIcc_of_mem _ (show cond b (q 2) (q 0) ∈ Icc (0 : ℝ) 1 by
        cases b <;> simp only [cond_true, cond_false] <;> constructor <;> linarith)]
    refine ⟨?_, ht⟩
    have hside : (sheetPoint s.size (.inl (k, b)) q).1 = b := rfl
    show (s.centre : ℂ) + s.shape.cone _ _ _ = _
    rw [hside, ht, hx, Shape.cone, s.shape.chain_slit k.isLt hd']
    clear_value d
    simp only [Z, point, Fin.sum_univ_three]
    cases b
    · have hdd : (q 1 + q 2) * d = slitReach * (q 2 - q 1) := by
        rcases (add_nonneg h1 h2).lt_or_eq with h | h
        · rw [hd]
          simp only [cond_false]
          field_simp
        · rw [← h, zero_mul, show q 2 - q 1 = 0 by linarith, mul_zero]
      rw [(rowCorners_slot K).1]
      simp only [cond_false]
      apply Complex.ext <;>
        simp [position, slots, slitDir, slitRise, slitReach, centre, shape, Shape.pole, hK] at hdd ⊢
      · linear_combination hdd - ((s.first : ℝ) + ((k : ℕ) : ℝ) + d) * hs
      · linear_combination (200 / 9999 : ℝ) * hdd - (200 / 9999 : ℝ) * d * hs
    · have hdd : (q 0 + q 1) * d = slitReach * (q 1 - q 0) := by
        rcases (add_nonneg h0 h1).lt_or_eq with h | h
        · rw [hd]
          simp only [cond_true]
          field_simp
        · rw [← h, zero_mul, show q 1 - q 0 = 0 by linarith, mul_zero]
      rw [(rowCorners_slot K).2]
      simp only [cond_true]
      apply Complex.ext <;>
        simp [position, slots, slitDir, slitRise, slitReach, centre, shape, Shape.pole, hK] at hdd ⊢
      · linear_combination hdd - ((s.first : ℝ) + ((k : ℕ) : ℝ) + d) * hs
      · linear_combination (200 / 9999 : ℝ) * hdd - (200 / 9999 : ℝ) * d * hs
  -- on interior points every choice of sides agrees
  have hnot : ∀ g c, (gapFlip g).pair c ≠ number n (.inl (K, b)) := fun g c e => by
    have := (number n).injective e
    cases c <;> simp at this
  have htri : ∀ q, ∃ o, flatten n ((turnedLayering w).tri 0 (number n (.inl (K, b))) q : ℂ) =
      push (slots n) o (Z q) := fun q => by
    obtain ⟨o, ho⟩ := tri_zero_coe w (number n (.inl (K, b))) q
    refine ⟨o, ?_⟩
    have e : ((turnedLayering w).tri 0 (number n (.inl (K, b))) q : ℂ) = straighten n
        (push (slots n) o (Z q)) := by
      rw [(turnedLayering_of_notGap w hnot).1]
      exact ho ▸ rfl
    rw [e, Model.flatten_straighten]
  have hbase : ∀ q, push (slots n) (fun _ => b) (Z q) =
      s.first + s.shape.openedSpot (sheetPoint s.size (.inl (k, b)) q) := fun q => by
    rw [← s.push_base, (hZ q).1]
    rfl
  rw [← hbase]
  refine congrFun (Continuous.ext_on Model.dense_simplex_pos
    (f := fun q => flatten n ((turnedLayering w).tri 0 (number n (.inl (K, b))) q : ℂ))
    (g := fun q => push (slots n) (fun _ => b) (Z q)) ?_ ?_ fun q hq => ?_) q
  · exact (continuousOn_flatten n).comp_continuous
      (continuous_subtype_val.comp ((turnedLayering w).tri 0 _).continuous)
      fun q => ((turnedLayering w).tri 0 (number n (.inl (K, b))) q).2.1
  · have hc : ∀ l, Continuous fun q : stdSimplex ℝ (Fin 3) => q l := fun l =>
      (continuous_apply l).comp continuous_subtype_val
    have hZc : Continuous Z :=
      continuous_finsetSum _ fun l _ => (hc l).smul continuous_const
    refine Model.continuous_push (c := fun _ => slots n) (z := Z) continuous_const hZc _
      fun j => ?_
    rcases eq_or_ne j K with rfl | hj
    · have key : ∀ q : stdSimplex ℝ (Fin 3), cond b (0 ≤ (frame (slots n K) (Z q)).im)
          ((frame (slots n K) (Z q)).im ≤ 0) := fun q => by
        obtain ⟨-, e₂⟩ := frame_formula (slots n K) (Z q)
        have hP : (2 : ℝ) * (n + 1) ≤ Model.peak n := by
          simp only [Model.peak]; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
        have hM : |Model.mid n - ((s.first : ℝ) + ((k : ℕ) : ℝ))| ≤ n + 1 := by
          have := s.add_le
          have : (0 : ℝ) ≤ s.first := Nat.cast_nonneg _
          simp only [Model.mid]
          rw [abs_le]
          constructor <;> linarith
        obtain ⟨m₁, m₂⟩ := abs_le.1 hM
        rw [e₂]
        have h0 : (0 : ℝ) ≤ q 0 := q.2.1 0
        have h2 : (0 : ℝ) ≤ q 2 := q.2.1 2
        have hs := Model.sum_simplex q
        cases b
        · simp only [cond_false, Z, point, Fin.sum_univ_three, (rowCorners_slot K).1]
          simp [position, slots, slitDir, slitRise, hK]
          nlinarith [mul_nonneg h0 (show 0 ≤ Model.peak n +
            200 / 9999 * (Model.mid n - ((s.first : ℝ) + ((k : ℕ) : ℝ))) by linarith)]
        · simp only [cond_true, Z, point, Fin.sum_univ_three, (rowCorners_slot K).2]
          simp [position, slots, slitDir, slitRise, hK]
          nlinarith [mul_nonneg h2 (show 0 ≤ Model.peak n -
            200 / 9999 * (Model.mid n - ((s.first : ℝ) + ((k : ℕ) : ℝ))) by linarith)]
      cases b
      · exact Or.inr (Or.inl ⟨rfl, key⟩)
      · exact Or.inl ⟨rfl, key⟩
    · refine Or.inr (Or.inr fun q h₀ => not_lt.1 fun h₁ => ?_)
      rw [show Z q = s.sheetBase (sheetPoint s.size (.inl (k, b)) q) from (hZ q).1.symm] at h₀ h₁
      obtain ⟨i, hi, -, hd⟩ := s.onSlit_base h₀ h₁
      refine hj (Fin.ext (hi.trans ?_))
      suffices i = k by subst this; rfl
      by_contra hne
      have hsep : (1 : ℝ) ≤ |((i : ℕ) : ℝ) - (k : ℕ)| := by
        exact_mod_cast Int.one_le_abs (show ((i : ℤ) - (k : ℤ)) ≠ 0 by omega)
      have hxk : |((sheetPoint s.size (.inl (k, b)) q).2.2 : ℝ) -
          ((k : ℕ) + 1 / 2 - (s.size : ℝ) / 2)| ≤ slitReach := by
        have hr : |slitReach * (cond b (q 1 - q 0) (q 2 - q 1) /
            cond b (q 0 + q 1) (q 1 + q 2))| ≤ slitReach := by
          rw [abs_mul, abs_of_pos hreach]
          refine mul_le_of_le_one_right hreach.le ?_
          rw [abs_div]
          refine div_le_one_of_le₀ ?_ (abs_nonneg _)
          have a0 : (0 : ℝ) ≤ q 0 := q.2.1 0
          have a1 : (0 : ℝ) ≤ q 1 := q.2.1 1
          have a2 : (0 : ℝ) ≤ q 2 := q.2.1 2
          cases b <;> simp only [cond_true, cond_false] <;>
            rw [abs_of_nonneg (a := _ + _) (by linarith)] <;> rw [abs_le] <;> constructor <;>
              linarith
        obtain ⟨c, c'⟩ := abs_le.1 hr
        simp only [sheetPoint]
        rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩, abs_le]
        constructor <;> linarith
      obtain ⟨c, c'⟩ := abs_le.1 hxk
      obtain ⟨e, e'⟩ := abs_lt.1 hd
      rcases le_abs.1 hsep with h | h <;> linarith
  · obtain ⟨o, ho⟩ := htri q
    refine ho.trans ?_
    show push (slots n) o (Z q) = push (slots n) (fun _ => b) (Z q)
    rw [← (hZ q).1]
    refine s.push_eq_of_not_slit (fun j ht => absurd ((hZ q).2.symm.trans ht) ?_) o
    cases b <;> simp only [cond_true, cond_false] <;> exact ((hq _).ne')

/-- **A half of a turned gap is an opened cone.** -/
theorem flatten_tri_gap {g : Fin (s.size + 1)} {e : Bool}
    (hg : cond e ((g : ℕ) < s.size) (0 < (g : ℕ))) (q : stdSimplex ℝ (Fin 3)) :
    flatten n ((turnedLayering w).tri 0 (number n (s.localIndex (.inr (.inl (g, e))))) q : ℂ) =
      s.first + s.shape.openedSpot (sheetPoint s.size (.inr (.inl (g, e))) q) := by
  set G : Fin (n + 1) := ⟨s.first + g, by have := s.first_add_le; omega⟩ with hG
  have hs := Model.sum_simplex q
  have h0 : (0 : ℝ) ≤ q 0 := q.2.1 0
  have h1 : (0 : ℝ) ≤ q 1 := q.2.1 1
  have h2 : (0 : ℝ) ≤ q 2 := q.2.1 2
  set m := min (q 0) (q 2) with hm
  have hm0 : 0 ≤ m := le_min h0 h2
  have hma : m ≤ q 0 := min_le_left _ _
  have hmb : m ≤ q 2 := min_le_right _ _
  obtain ⟨hθ, hθm⟩ := ratio_mem h1 (show 0 ≤ 2 * m by linarith)
  set θ := q 1 / (q 1 + 2 * m) with hθdef
  obtain ⟨hreach, hreach', -, -, hgr, -, -, hsum⟩ := slit_consts
  have hθ0 : 0 ≤ θ * gapRun := mul_nonneg hθ.1 (by linarith)
  have hθ1 : θ * gapRun ≤ gapRun := mul_le_of_le_one_left (by linarith) hθ.2
  have hgs : (g : ℕ) ≤ s.size := Fin.is_le g
  have hgs' : ((g : ℕ) : ℝ) ≤ s.size := by exact_mod_cast hgs
  have hg0 : (0 : ℝ) ≤ ((g : ℕ) : ℝ) := Nat.cast_nonneg _
  set p := sheetPoint s.size (.inr (.inl (g, e))) q with hp
  have hpx : (p.2.2 : ℝ) = (g : ℕ) + cond e 1 (-1) * (θ * gapRun) - (s.size : ℝ) / 2 := by
    rw [hp]
    simp only [sheetPoint]
    rw [projIcc_of_mem _ ?_]
    cases e
    · have : (1 : ℝ) ≤ ((g : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ (g : ℕ) from hg)
      simp only [cond_false]
      constructor <;> linarith
    · have : ((g : ℕ) : ℝ) + 1 ≤ s.size := by exact_mod_cast (show (g : ℕ) + 1 ≤ s.size from hg)
      simp only [cond_true]
      constructor <;> linarith
  have hpt : (p.2.1 : ℝ) = q 0 + q 2 - 2 * m := by
    rw [hp]
    simp only [sheetPoint]
    rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
  -- the point of the chain and of the pole
  have hchain : (1 - (p.2.1 : ℝ)) • ((s.centre : ℂ) + s.shape.chain p.2.2) =
      q 1 • position (slots n) (bif e then gapRight G else gapLeft G) + (2 * m) • gapPoint G := by
    have hθ' : (1 - (p.2.1 : ℝ)) * θ = q 1 := by
      rw [hpt, show 1 - (q 0 + q 2 - 2 * m) = q 1 + 2 * m by linarith]
      exact hθm
    have hgap := s.chain_gap hgs
    cases e
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (g : ℕ) = j + 1 := ⟨(g : ℕ) - 1, by
        have : 0 < (g : ℕ) := hg
        omega⟩
      have hj' : j < s.size := by omega
      have hend := (s.chain_slit_ends ⟨j, hj'⟩).2
      simp only at hend
      have hGj : gapLeft G = .rightEnd ⟨s.first + j, by have := s.first_add_le; omega⟩ := by
        rcases gapLeft_cases G with ⟨h, -⟩ | ⟨i, hi, hi'⟩
        · have hv : s.first + (g : ℕ) = 0 := congrArg Fin.val h
          omega
        · rw [hi']
          refine congrArg _ (Fin.ext ?_)
          have := congrArg Fin.val hi
          simp [hG] at this ⊢
          omega
      rw [show ((g : ℕ) : ℝ) = (j : ℝ) + 1 by rw [hj]; push_cast; rfl] at hpx hgap
      rw [hpx, cond_false, cond_false, show (j : ℝ) + 1 + -1 * (θ * gapRun) - s.size / 2 =
        j + 1 - θ * gapRun - s.size / 2 by ring, s.shape.chain_after hj' hθ, hGj, ← hend, ← hgap,
        show (j : ℝ) + 1 - gapRun - s.size / 2 = j + 1 / 2 + slitReach - s.size / 2 by linarith]
      simp only [Complex.real_smul]
      have hθ'' : ((1 : ℂ) - ((p.2.1 : ℝ) : ℂ)) * (θ : ℂ) = ((q 1 : ℝ) : ℂ) := by
        exact_mod_cast hθ'
      have hq : ((1 : ℂ) - ((p.2.1 : ℝ) : ℂ)) = ((q 1 : ℝ) : ℂ) + 2 * (m : ℂ) := by
        rw [hpt]
        exact_mod_cast (show 1 - (q 0 + q 2 - 2 * m) = q 1 + 2 * m by linarith)
      push_cast
      linear_combination (norm := ring_nf)
        ((s.shape.chain (↑j + 1 / 2 + slitReach - ↑s.size / 2)) -
          (s.shape.chain (↑j + 1 - ↑s.size / 2))) * hθ'' +
        ((s.centre : ℂ) + s.shape.chain (↑j + 1 - ↑s.size / 2)) * hq
    · have hj' : (g : ℕ) < s.size := hg
      have hend := (s.chain_slit_ends ⟨g, hj'⟩).1
      simp only at hend
      have hGj : gapRight G = .leftEnd ⟨s.first + g, by have := s.first_add_le; omega⟩ := by
        rcases gapRight_cases G with ⟨h, -⟩ | ⟨i, hi, hi'⟩
        · have hv : s.first + (g : ℕ) = n := congrArg Fin.val h
          have := s.first_add_le
          omega
        · rw [hi']
          refine congrArg _ (Fin.ext ?_)
          have := congrArg Fin.val hi
          simp [hG] at this ⊢
          omega
      rw [hpx, cond_true, cond_true, one_mul, s.shape.chain_before hj' hθ, hGj, ← hend, ← hgap,
        show ((g : ℕ) : ℝ) + gapRun - s.size / 2 =
          (g : ℕ) + 1 / 2 + -slitReach - s.size / 2 by linarith]
      simp only [Complex.real_smul]
      have hθ'' : ((1 : ℂ) - ((p.2.1 : ℝ) : ℂ)) * (θ : ℂ) = ((q 1 : ℝ) : ℂ) := by
        exact_mod_cast hθ'
      have hq : ((1 : ℂ) - ((p.2.1 : ℝ) : ℂ)) = ((q 1 : ℝ) : ℂ) + 2 * (m : ℂ) := by
        rw [hpt]
        exact_mod_cast (show 1 - (q 0 + q 2 - 2 * m) = q 1 + 2 * m by linarith)
      push_cast
      linear_combination (norm := ring_nf)
        ((s.shape.chain (↑↑g + 1 / 2 + -slitReach - ↑s.size / 2)) -
          (s.shape.chain (↑↑g - ↑s.size / 2))) * hθ'' +
        ((s.centre : ℂ) + s.shape.chain (↑↑g - ↑s.size / 2)) * hq
  have hpole : (p.2.1 : ℝ) • ((s.centre : ℂ) + s.shape.pole p.1) =
      (q 0 - m) • position (slots n) .bottom + (q 2 - m) • position (slots n) .top := by
    have hb : p.1 = decide (q 0 ≤ q 2) := rfl
    rw [hpt, hb]
    rcases le_or_gt (q 0) (q 2) with h | h
    · rw [show m = q 0 by rw [hm, min_eq_left h], decide_eq_true h]
      apply Complex.ext <;> simp [position, Shape.pole, shape] <;> first | ring1 | (left; ring)
    · rw [show m = q 2 by rw [hm, min_eq_right h.le], decide_eq_false h.not_ge]
      apply Complex.ext <;> simp [position, Shape.pole, shape] <;> first | ring1 | (left; ring)
  have hbase : s.sheetBase p = (q 0 - m) • position (slots n) .bottom +
      (q 2 - m) • position (slots n) .top +
        q 1 • position (slots n) (bif e then gapRight G else gapLeft G) + (2 * m) • gapPoint G := by
    rw [← hpole, add_assoc, ← hchain, sheetBase, Shape.spot, Shape.cone]
    simp only [Complex.real_smul]
    push_cast
    ring
  -- the triangle
  obtain ⟨c, q', heq, hw⟩ := exists_turned_eq w G (!e) q
  have hpair : (gapFlip G).pair (!e) = number n (.inr (.inl (G, e))) := by cases e <;> rfl
  rw [hpair] at heq
  obtain ⟨o, ho⟩ := tri_zero_coe w ((gapFlip G).pair c) q'
  rw [point_gap G hw] at ho
  show flatten n ((turnedLayering w).tri 0 (number n (.inr (.inl (G, e)))) q : ℂ) = _
  rw [heq, ho, Model.flatten_straighten]
  set y := stdSimplex.map (lowerFace turnOrder (!e)).succAbove q with hy
  have hval : ∀ l, y ((lowerFace turnOrder (!e)).succAbove l) = q l := fun l => by
    rw [hy]
    exact stdSimplex.map_succAbove_apply _ q l
  have hsum' : ∑ i, foldCoords y i • position (slots n) (gapCorners G i) = s.sheetBase p := by
    obtain ⟨f₀, f₁, f₂, f₃⟩ := foldCoords_apply y
    rw [hbase, Fin.sum_univ_four, f₀, f₁, f₂, f₃]
    cases e
    · have a : y 0 = q 0 ∧ y 2 = q 1 ∧ y 3 = q 2 := ⟨hval 0, hval 1, hval 2⟩
      have z : y 1 = 0 := Model.map_succAbove_apply_self _ _
      rw [a.1, a.2.1, a.2.2, z, ← hm]
      simp only [gapCorners, gapPoint, cond_false, show slots n = fun k => (k.val : ℂ) from rfl,
        Matrix.cons_val]
      simp only [Complex.real_smul]
      push_cast
      ring
    · have a : y 0 = q 0 ∧ y 1 = q 1 ∧ y 3 = q 2 := ⟨hval 0, hval 1, hval 2⟩
      have z : y 2 = 0 := Model.map_succAbove_apply_self _ _
      rw [a.1, a.2.1, a.2.2, z, ← hm]
      simp only [gapCorners, gapPoint, cond_true, show slots n = fun k => (k.val : ℂ) from rfl,
        Matrix.cons_val]
      simp only [Complex.real_smul]
      push_cast
      ring
  rw [hsum', s.push_eq_of_not_slit (fun j _ => ?_) o]
  · exact s.push_base p
  · rw [hpx]
    rcases lt_or_ge (j : ℕ) (g : ℕ) with h | h
    · have h' : ((j : ℕ) : ℝ) + 1 ≤ (g : ℕ) := by exact_mod_cast h
      refine le_trans ?_ (le_abs_self _)
      cases e <;> simp only [cond_true, cond_false] <;> linarith
    · have h' : ((g : ℕ) : ℝ) ≤ (j : ℕ) := by exact_mod_cast h
      refine le_trans ?_ (neg_le_abs _)
      cases e <;> simp only [cond_true, cond_false] <;> linarith

/-- **A turned triangle of the segment is an opened cone at a point without the segment.** -/
theorem coord_tri (x : Index s.size)
    (hx : number s.size x ∈ segmentTriangles s.size 0 s.size) (q : stdSimplex ℝ (Fin 3)) :
    s.coord ((turnedLayering w).tri 0 (number n (s.localIndex x)) q) =
      s.shape.openedSpot (sheetPoint s.size x q) - Model.mid s.size := by
  have h := (number_mem_segmentTriangles_iff (zero_add s.size).le x).1 hx
  rw [coord, s.centre_eq]
  rcases x with ⟨k, b⟩ | ⟨g, e⟩ | b
  · rw [s.flatten_tri_slot w k b q]
    ring
  · rw [s.flatten_tri_gap w (g := g) (e := e) ?_ q]
    · ring
    · cases e <;> simp [place] at h ⊢ <;> omega
  · cases b <;> simp [place] at h

/-- **A moved triangle of the segment is a moved cone.** -/
theorem coe_movedPoint_tri (x : Index s.size)
    (hx : number s.size x ∈ segmentTriangles s.size 0 s.size) (q : stdSimplex ℝ (Fin 3))
    (y : {z : page n // s.gauge (s.coord z) ≤ 1})
    (hy : (y : page n) = (turnedLayering w).tri 0 (number n (s.localIndex x)) q) :
    (s.movedPoint (y, ⟨1, zero_le_one, le_rfl⟩) : ℂ) =
      s.first + s.shape.moved (sheetPoint s.size x q) := by
  set p := sheetPoint s.size x q
  have hc : s.coord (y : page n) = s.shape.openedSpot p - Model.mid s.size := by
    rw [hy]
    exact s.coord_tri w x hx q
  show straighten n ((s.centre : ℂ) + radialPush s.core s.rect s.gauge 1 (s.coord (y : page n))) = _
  rw [hc, s.gauge_eq_shape]
  set v := radialPush s.core s.rect s.shape.gauge 1 (s.shape.openedSpot p - Model.mid s.size)
    with hv
  have hm : s.shape.moved p = Model.mid s.size + v := rfl
  rw [hm, ← add_assoc, ← s.centre_eq]
  obtain ⟨⟨a, a'⟩, b, -⟩ := (s.shape.moved_spec p).1
  simp only [hm, Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add,
    Model.mid] at a a' b
  have := s.one_le_size
  exact Model.straighten_of_rect n (s.rectSize_le
    (abs_le.2 ⟨by linarith, by linarith⟩) (b.trans (by norm_num)))

/-- **The parameters of a segment change by an isotopy**: a deformation of the rectangle less the
holes from the identity, by bijections, fixed on the circles, keeping the edge and the middles
of the long sides near the middles, that ends by taking the moved triangles of the standard segment
to those of the segment. -/
theorem exists_shapeIsotopy :
    ∃ H : C(Icc (0 : ℝ) 1 × couponPage s.size, couponPage s.size),
      (∀ l, Function.Bijective fun z => H (l, z)) ∧
      (∀ z, H (⟨0, le_rfl, zero_le_one⟩, z) = z) ∧
      (∀ l (z : couponPage s.size) (k : Fin s.size), ‖(z : ℂ) - (k : ℕ)‖ = 1 / 20 →
        H (l, z) = z) ∧
      (∀ l (z : couponPage s.size),
        s.rect ((H (l, z) : ℂ) - Model.mid s.size) = 1 ↔ s.rect ((z : ℂ) - Model.mid s.size) = 1) ∧
      (∀ l (z : couponPage s.size), (z : ℂ).re = Model.mid s.size → |(z : ℂ).im| = 1 / 8 →
        |(H (l, z) : ℂ).re - Model.mid s.size| ≤ 1 / 8 ∧ (H (l, z) : ℂ).im = (z : ℂ).im) ∧
      ∀ (i : segmentTriangles s.size 0 s.size) (q : stdSimplex ℝ (Fin 3))
        (y : {z : page n // s.gauge (s.coord z) ≤ 1}),
        (y : page n) = (turnedLayering w).tri 0
            (number n (s.localIndex ((number s.size).symm (i : Fin (4 * (s.size + 1)))))) q →
          (H (⟨1, zero_le_one, le_rfl⟩, stdFace s.size_pos i q) : ℂ) =
            (s.movedPoint (y, ⟨1, zero_le_one, le_rfl⟩) : ℂ) - s.first := by
  set S₀ : Shape s.size := (wholeSegment s.size_pos).shape with hS₀
  set T := fun l => S₀.between s.shape l with hT
  set F : C(Icc (0 : ℝ) 1 × Sheet s.size, couponPage s.size) :=
    ⟨fun x => ⟨(T x.1).moved x.2, ((T x.1).moved_spec x.2).1⟩,
      (S₀.continuous_moved s.shape).subtype_mk _⟩ with hF
  set P : C(Icc (0 : ℝ) 1 × Sheet s.size, Icc (0 : ℝ) 1 × couponPage s.size) :=
    ⟨fun x => (x.1, F (⟨0, le_rfl, zero_le_one⟩, x.2)), by fun_prop⟩ with hP
  have h0 : T ⟨0, le_rfl, zero_le_one⟩ = S₀ := S₀.between_zero s.shape
  have hcov : ∀ l z, ∃ p, F (l, p) = z := fun l z => by
    obtain ⟨p, hp⟩ := (T l).exists_moved_eq z.2
    exact ⟨p, Subtype.ext hp⟩
  have hq : IsQuotientMap P := P.continuous.isClosedMap.isQuotientMap P.continuous fun x => by
    obtain ⟨p, hp⟩ := hcov ⟨0, le_rfl, zero_le_one⟩ x.2
    exact ⟨(x.1, p), Prod.ext rfl hp⟩
  have hsame : ∀ l p p', F (l, p) = F (l, p') ↔ SameSheet p p' := fun l p p' =>
    Subtype.ext_iff.trans ((T l).moved_eq_moved_iff p p')
  have hfac : Function.FactorsThrough F P := fun x x' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨l, p⟩ := x
    obtain ⟨l', p'⟩ := x'
    obtain rfl : l = l' := e₁
    exact (hsame l p p').2 ((hsame _ p p').1 e₂)
  set H := hq.lift F hfac
  have hH : ∀ l p, H (l, F (⟨0, le_rfl, zero_le_one⟩, p)) = F (l, p) := fun l p =>
    DFunLike.congr_fun (hq.lift_comp F hfac) (l, p)
  refine ⟨H, fun l => ⟨fun z z' e => ?_, fun z => ?_⟩, fun z => ?_, fun l z k hk => ?_,
    fun l z => ?_, fun l z hre him => ?_, fun i q y hy => ?_⟩
  · obtain ⟨p, rfl⟩ := hcov ⟨0, le_rfl, zero_le_one⟩ z
    obtain ⟨p', rfl⟩ := hcov ⟨0, le_rfl, zero_le_one⟩ z'
    simp only [hH] at e
    exact (hsame _ p p').2 ((hsame l p p').1 e)
  · obtain ⟨p, rfl⟩ := hcov l z
    exact ⟨_, hH l p⟩
  · obtain ⟨p, rfl⟩ := hcov ⟨0, le_rfl, zero_le_one⟩ z
    exact hH _ p
  · obtain ⟨p, rfl⟩ := hcov ⟨0, le_rfl, zero_le_one⟩ z
    rw [hH]
    exact Subtype.ext ((T ⟨0, le_rfl, zero_le_one⟩).moved_eq_of_circle (T l) p hk)
  · obtain ⟨p, rfl⟩ := hcov ⟨0, le_rfl, zero_le_one⟩ z
    rw [hH]
    exact ((T l).moved_spec p).2.trans ((T ⟨0, le_rfl, zero_le_one⟩).moved_spec p).2.symm
  · set b : Bool := decide (0 < (z : ℂ).im) with hb
    set p : Sheet s.size := (b, ⟨1, zero_le_one, le_rfl⟩,
      ⟨0, neg_nonpos.2 (by positivity), by positivity⟩) with hp
    have hb' : (z : ℂ).im = cond b (1 / 8) (-(1 / 8)) := by
      rcases (abs_eq (by norm_num)).1 him with e | e <;> norm_num [hb, e]
    have hz : z = F (⟨0, le_rfl, zero_le_one⟩, p) := Subtype.ext (by
      show (z : ℂ) = (T _).moved p
      rw [h0]
      obtain ⟨-, h₂, h₃⟩ := S₀.moved_pole b ⟨0, neg_nonpos.2 (by positivity), by positivity⟩
      refine Complex.ext (hre.trans (h₃ ?_).symm) (hb'.trans h₂.symm)
      simp [hS₀, shape, wholeSegment_centre, Model.mid])
    rw [hz, hH]
    obtain ⟨h₁, h₂, -⟩ := (T l).moved_pole b ⟨0, neg_nonpos.2 (by positivity), by positivity⟩
    exact ⟨h₁, h₂.trans (by rw [← hz, hb'])⟩
  · set x := (number s.size).symm (i : Fin (4 * (s.size + 1))) with hx
    have hnx : number s.size x = i := Equiv.apply_symm_apply _ _
    have hmem : number s.size x ∈ segmentTriangles s.size 0 s.size := hnx ▸ i.2
    set p := sheetPoint s.size x q with hp
    have hlocal : (wholeSegment s.size_pos).localIndex x = x := by
      rcases x with ⟨k, b⟩ | ⟨g, e⟩ | b <;> simp [localIndex, wholeSegment]
    have hstd : stdFace s.size_pos i q = F (⟨0, le_rfl, zero_le_one⟩, p) := by
      refine Subtype.ext ?_
      show ((wholeSegment s.size_pos).movedPoint _ : ℂ) = (T _).moved p
      rw [h0]
      refine ((wholeSegment s.size_pos).coe_movedPoint_tri [] x hmem q _ ?_).trans ?_
      · show (turnedLayering ([] : List (Fin (s.size - 1) × Bool))).tri 0
            (i : Fin (4 * (s.size + 1))) q = _
        rw [hlocal, hnx]
      · simp [wholeSegment, hS₀, hp]
    rw [hstd, hH]
    have h1 : T ⟨1, zero_le_one, le_rfl⟩ = s.shape := S₀.between_one s.shape
    show (T _).moved p = _
    rw [h1, s.coe_movedPoint_tri w x hmem q y hy, add_sub_cancel_left]

end Segment

end FieldTheoryResults.PinchCollar

end
