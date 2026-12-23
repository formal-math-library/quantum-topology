/-
The crossings of the arcs and loops of a strip.
-/
import Canon.Lemmas.FloerAnalysis.BDC.CubeDiagram.StripModelSets
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The crossings in a strip

Near each common point the lower arcs and the boundary of the disc of the gap cross the boundaries
of the discs of the short upper arcs as two lines do, and leave a common end with an upper arc in
opposite directions.  The boundary of the disc of the gap meets the upper arcs on the axes alone.

## Main definitions

* `FloerAnalysis.BDC.StripModel.CrossesAt`, `FloerAnalysis.BDC.StripModel.LeavesAt`.

## Main results

* `FloerAnalysis.BDC.StripModel.crossesAt_lowerArc_upperRim`,
  `FloerAnalysis.BDC.StripModel.crossesAt_gapRim_upperRim`: crossings with the loops.
* `FloerAnalysis.BDC.StripModel.leavesAt_lowerArc_upperSet`: the common ends.
* `FloerAnalysis.BDC.StripModel.crossesAt_gapRim_upperSet`: the loop of the gap and the upper arcs.
* `FloerAnalysis.BDC.StripModel.upperSet_near_end`: the upper arcs near an end.
-/

open Set Metric Filter Topology

noncomputable section

namespace FloerAnalysis.BDC.StripModel

/-- Near `z` the set is the line through `z` with the normal `(a, b)`. -/
def IsLineAt (S : Set ℂ) (z : ℂ) (a b : ℝ) : Prop :=
  ∀ᶠ w in 𝓝 z, w ∈ S ↔ a * w.re + b * w.im = a * z.re + b * z.im

/-- Near `z` the sets are two different lines through `z`. -/
def CrossesAt (A B : Set ℂ) (z : ℂ) : Prop :=
  ∃ a b c d, IsLineAt A z a b ∧ IsLineAt B z c d ∧ a * d ≠ b * c

/-- Near `z` the set is the ray from `z` in the direction `d`. -/
def LeavesAt (S : Set ℂ) (z d : ℂ) : Prop :=
  ∀ᶠ w in 𝓝 z, w ∈ S ↔ ((w - z) / d).im = 0 ∧ 0 ≤ ((w - z) / d).re

theorem div_im_eq_zero_iff {u d : ℂ} (hd : d ≠ 0) :
    (u / d).im = 0 ↔ -d.im * u.re + d.re * u.im = 0 := by
  have h : (u / d).im = (-d.im * u.re + d.re * u.im) / Complex.normSq d := by
    rw [Complex.div_im]; ring
  rw [h, div_eq_zero_iff, or_iff_left (fun h => hd (Complex.normSq_eq_zero.1 h))]

/-- A segment near a point inside it. -/
theorem isLineAt_segment {p q z : ℂ} (hpq : p ≠ q) (hz : z ∈ segment ℝ p q) (hp : z ≠ p)
    (hq : z ≠ q) : IsLineAt (segment ℝ p q) z (-(q - p).im) (q - p).re := by
  have hd : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  have hseg : segment ℝ p q = (fun t : ℝ => p + t • (q - p)) '' Icc (0 : ℝ) 1 :=
    segment_eq_image' ℝ p q
  obtain ⟨t, ht, rfl⟩ := hseg.le hz
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => hp (by simp [← h])
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h => hq (by simp [h])
  have hre : ((p + t • (q - p) - p) / (q - p)).re = t := by
    rw [add_sub_cancel_left, Complex.real_smul, mul_div_assoc, div_self hd, mul_one,
      Complex.ofReal_re]
  have hev : ∀ᶠ w in 𝓝 (p + t • (q - p)), ((w - p) / (q - p)).re ∈ Ioo (0 : ℝ) 1 := by
    have hc : Continuous fun w : ℂ => ((w - p) / (q - p)).re := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by rw [hre]; exact ⟨ht0, ht1⟩))
  filter_upwards [hev] with w hw
  have hzero : -(q - p).im * (w - p).re + (q - p).re * (w - p).im = 0 ↔
      -(q - p).im * w.re + (q - p).re * w.im = -(q - p).im * (p + t • (q - p)).re +
        (q - p).re * (p + t • (q - p)).im := by
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    constructor <;> intro h <;> linarith
  rw [hseg, ← hzero, ← div_im_eq_zero_iff hd]
  constructor
  · rintro ⟨s, -, rfl⟩
    simp [mul_div_assoc, div_self hd]
  · intro h
    refine ⟨_, Ioo_subset_Icc_self hw, ?_⟩
    have e : (w - p) / (q - p) = (((w - p) / (q - p)).re : ℂ) :=
      Complex.ext (by simp) (by simp [h])
    show p + ((w - p) / (q - p)).re • (q - p) = w
    rw [Complex.real_smul, ← e, div_mul_cancel₀ _ hd, add_sub_cancel]

/-- A segment near one of its ends. -/
theorem leavesAt_segment {p q : ℂ} (hpq : p ≠ q) : LeavesAt (segment ℝ p q) p (q - p) := by
  have hd : q - p ≠ 0 := sub_ne_zero.2 hpq.symm
  have hev : ∀ᶠ w in 𝓝 p, ((w - p) / (q - p)).re < 1 := by
    have hc : Continuous fun w : ℂ => ((w - p) / (q - p)).re := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simp))
  filter_upwards [hev] with w hw
  rw [segment_eq_image']
  constructor
  · rintro ⟨s, hs, rfl⟩
    simp [mul_div_assoc, div_self hd, hs.1]
  · rintro ⟨h0, h1⟩
    refine ⟨_, ⟨h1, hw.le⟩, ?_⟩
    have e : (w - p) / (q - p) = (((w - p) / (q - p)).re : ℂ) :=
      Complex.ext (by simp) (by simp [h0])
    show p + ((w - p) / (q - p)).re • (q - p) = w
    rw [Complex.real_smul, ← e, div_mul_cancel₀ _ hd, add_sub_cancel]

theorem LeavesAt.smul {S : Set ℂ} {z d : ℂ} (h : LeavesAt S z d) {k : ℝ} (hk : 0 < k) :
    LeavesAt S z (k • d) := by
  filter_upwards [h] with w hw
  rw [hw, show (w - z) / k • d = ((k⁻¹ : ℝ) : ℂ) * ((w - z) / d) by
    rw [Complex.real_smul, Complex.ofReal_inv, div_mul_eq_div_div, inv_mul_eq_div, div_right_comm],
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, mul_zero], mul_nonneg (inv_pos.2 hk).le h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mul_eq_zero.1 h1).resolve_left (inv_pos.2 hk).ne',
      (mul_nonneg_iff_of_pos_left (inv_pos.2 hk)).1 h2⟩

theorem IsLineAt.congr {S T : Set ℂ} {z : ℂ} {a b : ℝ} (h : IsLineAt S z a b)
    (hST : ∀ᶠ w in 𝓝 z, w ∈ T ↔ w ∈ S) : IsLineAt T z a b := by
  filter_upwards [h, hST] with w hw hw'
  rw [hw', hw]

theorem LeavesAt.congr {S T : Set ℂ} {z d : ℂ} (h : LeavesAt S z d)
    (hST : ∀ᶠ w in 𝓝 z, w ∈ T ↔ w ∈ S) : LeavesAt T z d := by
  filter_upwards [h, hST] with w hw hw'
  rw [hw', hw]

/-- The boundary of a rectangle near a point inside a vertical side. -/
theorem eventually_rectangle_re {q : ℝ × ℝ × ℝ × ℝ} (hq : q.1 < q.2.1) {v : ℂ}
    (hv : v.re = q.1 ∨ v.re = q.2.1) (hi : v.im ∈ Ioo q.2.2.1 q.2.2.2) :
    ∀ᶠ w in 𝓝 v, w ∈ rectangle q \ openRectangle q ↔ w.re = v.re := by
  filter_upwards [(isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hi,
    (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds
      (show v.re ∈ Ioo (v.re - (q.2.1 - q.1)) (v.re + (q.2.1 - q.1)) from
        ⟨by linarith, by linarith⟩)] with w hwi hwr
  obtain ⟨i1, i2⟩ : q.2.2.1 < w.im ∧ w.im < q.2.2.2 := hwi
  obtain ⟨r1, r2⟩ : v.re - (q.2.1 - q.1) < w.re ∧ w.re < v.re + (q.2.1 - q.1) := hwr
  rw [mem_rectangle_diff]
  simp only [mem_Icc]
  constructor
  · rintro ⟨-, h | h | h | h⟩ <;> rcases hv with h' | h' <;> linarith
  · intro h
    refine ⟨⟨?_, i1.le, i2.le⟩, ?_⟩
    · rcases hv with h' | h' <;> constructor <;> linarith
    · rcases hv with h' | h' <;> simp [h, h']

/-- The boundary of a rectangle near a point inside a horizontal side. -/
theorem eventually_rectangle_im {q : ℝ × ℝ × ℝ × ℝ} (hq : q.2.2.1 < q.2.2.2) {v : ℂ}
    (hv : v.im = q.2.2.1 ∨ v.im = q.2.2.2) (hi : v.re ∈ Ioo q.1 q.2.1) :
    ∀ᶠ w in 𝓝 v, w ∈ rectangle q \ openRectangle q ↔ w.im = v.im := by
  filter_upwards [(isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hi,
    (isOpen_Ioo.preimage Complex.continuous_im).mem_nhds
      (show v.im ∈ Ioo (v.im - (q.2.2.2 - q.2.2.1)) (v.im + (q.2.2.2 - q.2.2.1)) from
        ⟨by linarith, by linarith⟩)] with w hwr hwi
  obtain ⟨r1, r2⟩ : q.1 < w.re ∧ w.re < q.2.1 := hwr
  obtain ⟨i1, i2⟩ : v.im - (q.2.2.2 - q.2.2.1) < w.im ∧ w.im < v.im + (q.2.2.2 - q.2.2.1) := hwi
  rw [mem_rectangle_diff]
  simp only [mem_Icc]
  constructor
  · rintro ⟨-, h | h | h | h⟩ <;> rcases hv with h' | h' <;> linarith
  · intro h
    refine ⟨⟨⟨r1.le, r2.le⟩, ?_⟩, ?_⟩
    · rcases hv with h' | h' <;> constructor <;> linarith
    · rcases hv with h' | h' <;> simp [h, h']

variable {e : ℤˣ} {n : ℕ} {z : ℂ}

theorem upperRim_eq (r : UpperRole n) :
    upperRim e r = discMap e r ⁻¹' (rectangle (discSides r) \ openRectangle (discSides r)) :=
  rfl

/-- The boundary of a disc near a point inside a side: the lines of equal coordinates. -/
theorem eventually_upperRim_re {r : UpperRole n} (hr : r ≠ .south)
    (hv : (discMap e r z).re = (discSides r).1 ∨ (discMap e r z).re = (discSides r).2.1)
    (hi : (discMap e r z).im ∈ Ioo (discSides r).2.2.1 (discSides r).2.2.2) :
    ∀ᶠ w in 𝓝 z, w ∈ upperRim e r ↔ (discMap e r w).re = (discMap e r z).re :=
  (discMap e r).continuous.continuousAt.eventually
    (eventually_rectangle_re (discSides_lt hr).1 hv hi)

theorem eventually_upperRim_im {r : UpperRole n} (hr : r ≠ .south)
    (hv : (discMap e r z).im = (discSides r).2.2.1 ∨ (discMap e r z).im = (discSides r).2.2.2)
    (hi : (discMap e r z).re ∈ Ioo (discSides r).1 (discSides r).2.1) :
    ∀ᶠ w in 𝓝 z, w ∈ upperRim e r ↔ (discMap e r w).im = (discMap e r z).im :=
  (discMap e r).continuous.continuousAt.eventually
    (eventually_rectangle_im (discSides_lt hr).2 hv hi)

theorem isLineAt_gapRim_re (hv : z.re = -(6 / 5) ∨ z.re = 83 / 10)
    (hi : z.im ∈ Ioo (-(6 / 5)) (7 / 10)) : IsLineAt gapRim z 1 0 := by
  filter_upwards [eventually_rectangle_re (q := gapSides) (by norm_num [gapSides]) hv hi] with w hw
  rw [gapRim, gapDisc, hw]
  simp

theorem isLineAt_gapRim_im (hv : z.im = -(6 / 5) ∨ z.im = 7 / 10)
    (hi : z.re ∈ Ioo (-(6 / 5)) (83 / 10)) : IsLineAt gapRim z 0 1 := by
  filter_upwards [eventually_rectangle_im (q := gapSides) (by norm_num [gapSides]) hv hi] with w hw
  rw [gapRim, gapDisc, hw]
  simp

theorem isLineAt_rect_re {r : UpperRole n} (hr : r = .west ∨ r = .east)
    (hv : z.re = (discSides r).1 ∨ z.re = (discSides r).2.1)
    (hi : z.im ∈ Ioo (discSides r).2.2.1 (discSides r).2.2.2) :
    IsLineAt (upperRim e r) z 1 0 := by
  rcases hr with rfl | rfl
  · filter_upwards [eventually_upperRim_re (e := e) (r := (.west : UpperRole n)) (by simp)
      hv hi] with w hw
    simpa [discMap] using hw
  · filter_upwards [eventually_upperRim_re (e := e) (r := (.east : UpperRole n)) (by simp)
      hv hi] with w hw
    simpa [discMap] using hw

theorem isLineAt_rect_im {r : UpperRole n} (hr : r = .west ∨ r = .east)
    (hv : z.im = (discSides r).2.2.1 ∨ z.im = (discSides r).2.2.2)
    (hi : z.re ∈ Ioo (discSides r).1 (discSides r).2.1) :
    IsLineAt (upperRim e r) z 0 1 := by
  rcases hr with rfl | rfl
  · filter_upwards [eventually_upperRim_im (e := e) (r := (.west : UpperRole n)) (by simp)
      hv hi] with w hw
    simpa [discMap] using hw
  · filter_upwards [eventually_upperRim_im (e := e) (r := (.east : UpperRole n)) (by simp)
      hv hi] with w hw
    simpa [discMap] using hw

theorem isLineAt_mid {j : Fin n} (hv : across e z = -boxWidth n j ∨ across e z = boxWidth n j)
    (hi : along e z ∈ Ioo (-(20 + (j : ℝ))) (level j + 2)) :
    IsLineAt (upperRim e (.mid j)) z 1 ((e : ℤ) : ℝ) := by
  filter_upwards [eventually_upperRim_re (e := e) (r := .mid j) (by simp) hv hi] with w hw
  rw [hw, one_mul, one_mul]
  rfl

theorem isLineAt_north_im (hv : z.im = -(9 / 20) ∨ z.im = 11 / 5)
    (hi : z.re ∈ Ioo (bendLeft z.im) (bendRight z.im)) :
    IsLineAt (upperRim e (.north : UpperRole n)) z 0 1 := by
  filter_upwards [eventually_upperRim_im (e := e) (r := (.north : UpperRole n)) (by simp)
    (show (bendMap z).im = -(9 / 20) ∨ (bendMap z).im = 11 / 5 from hv)
    (bendMap_re_mem_Ioo.2 hi)] with w hw
  rw [hw]
  simp [discMap, bendMap_im]

/-- A bent side near a point where it is straight. -/
theorem isLineAt_north_side {f : ℝ → ℝ} (hside : f = bendLeft ∨ f = bendRight)
    (hz : z.re = f z.im) (hi : z.im ∈ Ioo (-(9 / 20)) (11 / 5)) {α β : ℝ}
    (hf : ∀ᶠ y in 𝓝 z.im, f y = α + β * y) :
    IsLineAt (upperRim e (.north : UpperRole n)) z 1 (-β) := by
  have hlt := fun y => bendLeft_lt_bendRight y
  obtain ⟨c, hc, hval⟩ : ∃ c, (c = (-1 : ℝ) ∨ c = 1) ∧
      ∀ w : ℂ, (bendMap w).re = c ↔ w.re = f w.im := by
    rcases hside with rfl | rfl
    · refine ⟨-1, Or.inl rfl, fun w => ?_⟩
      show (2 * w.re - bendLeft w.im - bendRight w.im) / (bendRight w.im - bendLeft w.im) = -1 ↔ _
      rw [div_eq_iff (sub_pos.2 (hlt _)).ne']
      constructor <;> intro h <;> linarith
    · refine ⟨1, Or.inr rfl, fun w => ?_⟩
      show (2 * w.re - bendLeft w.im - bendRight w.im) / (bendRight w.im - bendLeft w.im) = 1 ↔ _
      rw [div_eq_iff (sub_pos.2 (hlt _)).ne']
      constructor <;> intro h <;> linarith
  have hcz : (bendMap z).re = c := (hval z).2 hz
  filter_upwards [eventually_upperRim_re (e := e) (r := (.north : UpperRole n)) (by simp)
    (show (bendMap z).re = -1 ∨ (bendMap z).re = 1 by rw [hcz]; exact hc) hi,
    Complex.continuous_im.continuousAt.eventually hf] with w hw hfw
  show w ∈ _ ↔ _
  rw [hw]
  show (bendMap w).re = (bendMap z).re ↔ _
  rw [hcz, hval, hfw]
  have hzf : z.re = α + β * z.im := hz.trans (Filter.Eventually.self_of_nhds (p := fun y => f y = α + β * y) hf)
  constructor <;> intro h <;> linarith

/-- The pieces of the upper arcs in a strip, as one family. -/
def upperPiece (e : ℤˣ) : UpperRole n ⊕ OuterRole n → Set ℂ :=
  Sum.elim (upperArc e) (stem e)

theorem upperSet_eq : upperSet e n = ⋃ r : UpperRole n ⊕ OuterRole n, upperPiece e r := by
  ext z
  simp [upperSet, upperPiece, Sum.exists]

/-- Each short upper arc lies in a disc which no stem meets. -/
theorem exists_upperDisc_of_upperArc (r : UpperRole n) :
    ∃ r' : UpperRole n, upperArc e r ⊆ upperDisc e r' := by
  by_cases hr : r = .south
  · subst hr
    refine ⟨.west, fun z hz => ?_⟩
    obtain ⟨h0, h1, h2⟩ := mem_upperArc_south.1 hz
    exact mem_upperDisc_west.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · exact ⟨r, (upperArc_subset_inside hr).trans (preimage_mono openRectangle_subset_rectangle)⟩

/-- The pieces of the upper arcs are disjoint. -/
theorem upperPiece_unique {r r' : UpperRole n ⊕ OuterRole n} (h : z ∈ upperPiece e r)
    (h' : z ∈ upperPiece e r') : r = r' := by
  have hac := across_along_cases e z
  have hmix : ∀ r r', z ∈ upperArc e (n := n) r → z ∈ stem e (n := n) r' → False := fun r r' a b => by
    obtain ⟨t, ht⟩ := exists_upperDisc_of_upperArc (e := e) r
    exact disjoint_left.1 (disjoint_stem_upperDisc r' t) b (ht a)
  have hsouth : ∀ r : UpperRole n, z ∈ upperArc e (n := n) .south → z ∈ upperArc e r → r = .south := fun r a b => by
    obtain ⟨a0, a1, a2⟩ := mem_upperArc_south.1 a
    cases r with
    | south => rfl
    | west => obtain ⟨b0, b1, b2⟩ := mem_upperArc_west.1 b; linarith
    | east => obtain ⟨b0, b1, b2⟩ := mem_upperArc_east.1 b; linarith
    | north => obtain ⟨b0, b1, b2⟩ := mem_upperArc_north.1 b; linarith
    | mid j =>
      obtain ⟨b0, -⟩ := mem_upperArc_mid.1 b
      have := le_level (j : ℕ)
      rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
  rcases r with r | r <;> rcases r' with r' | r' <;>
    simp only [upperPiece, Sum.elim_inl, Sum.elim_inr] at h h'
  · refine congrArg Sum.inl ?_
    by_cases hr : r = .south
    · subst hr; exact (hsouth r' h h').symm
    by_cases hr' : r' = .south
    · subst hr'; exact absurd (hsouth r h' h) hr
    by_contra hne
    have key : ∀ {a b : UpperRole n}, a ≠ .south → b ≠ .south → a ≠ b → z ∈ upperArc e a →
        z ∈ upperArc e b → rank a < rank b := fun {a b} ha hb hab za zb =>
      rank_lt_of_subset ha hb hab ((upperArc_upperDisc a b).resolve_left fun hd =>
        disjoint_left.1 hd za (preimage_mono openRectangle_subset_rectangle
          (upperArc_subset_inside hb zb)))
    exact lt_asymm (key hr hr' hne h h') (key hr' hr (Ne.symm hne) h' h)
  · exact (hmix _ _ h h').elim
  · exact (hmix _ _ h' h).elim
  · refine congrArg Sum.inr ?_
    cases r with
    | leg i =>
      have a := mem_stem_leg.1 h
      cases r' with
      | leg k =>
        have b := mem_stem_leg.1 h'
        fin_cases i <;> fin_cases k <;> first
          | rfl
          | (obtain ⟨a0, a1, a2⟩ := a; obtain ⟨b0, b1, b2⟩ := b; linarith)
      | hit k side =>
        obtain ⟨b0, -⟩ := mem_stem_hit.1 h'
        have := le_level (k : ℕ)
        fin_cases i <;> obtain ⟨a0, a1, a2⟩ := a <;>
          rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
    | hit j side =>
      obtain ⟨a0, a1, a2⟩ := mem_stem_hit.1 h
      cases r' with
      | leg k =>
        have b := mem_stem_leg.1 h'
        have := le_level (j : ℕ)
        fin_cases k <;> obtain ⟨b0, b1, b2⟩ := b <;>
          rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> linarith
      | hit k side' =>
        obtain ⟨b0, b1, b2⟩ := mem_stem_hit.1 h'
        obtain rfl : j = k := Fin.ext (by
          have : ((j : ℕ) : ℝ) = (k : ℕ) := by simp only [level] at a0 b0; linarith
          exact_mod_cast this)
        cases side <;> cases side' <;> first
          | rfl
          | (simp only [sideSign, cond_false, cond_true, neg_mul, one_mul] at a1 a2 b1 b2; linarith)

theorem eventually_upperSet_iff {r : UpperRole n ⊕ OuterRole n} (hz : z ∈ upperPiece e r) :
    ∀ᶠ w in 𝓝 z, w ∈ upperSet e n ↔ w ∈ upperPiece e r := by
  have hclosed : ∀ r : UpperRole n ⊕ OuterRole n, IsClosed (upperPiece e r) := by
    have hseg : ∀ a b : ℂ, IsClosed (segment ℝ a b) := fun a b => by
      rw [segment_eq_image' ℝ a b]
      exact (isCompact_Icc.image (by fun_prop)).isClosed
    rintro (r | r)
    exacts [hseg _ _, hseg _ _]
  have h : ∀ᶠ w in 𝓝 z, ∀ r', r' ≠ r → w ∉ upperPiece e r' := eventually_all.2 fun r' => by
    by_cases hr : r' = r
    · exact Eventually.of_forall fun _ h => absurd hr h
    · filter_upwards [(hclosed r').isOpen_compl.mem_nhds
        fun h' => hr (upperPiece_unique h' hz)] with w hw _
      exact hw
  filter_upwards [h] with w hw
  rw [upperSet_eq]
  refine ⟨fun hwU => ?_, fun h => mem_iUnion.2 ⟨r, h⟩⟩
  obtain ⟨r', hr'⟩ := mem_iUnion.1 hwU
  by_contra hne
  exact hw r' (fun e => hne (e ▸ hr')) hr'

theorem stemEnd_mem (r : OuterRole n) : stemEnd e r false ∈ stem e r :=
  left_mem_segment ℝ _ _

/-- Both ends of a lower arc lie on upper arcs. -/
theorem lowerEnd_mem_upperSet (r : LowerRole n) (b : Bool) : lowerEnd e r b ∈ upperSet e n := by
  cases r with
  | cross =>
    cases b
    · exact mem_upperSet.2 (Or.inl ⟨.south, mem_upperArc_south.2 (by norm_num [lowerEnd])⟩)
    · exact mem_upperSet.2 (Or.inl ⟨.north, mem_upperArc_north.2 (by norm_num [lowerEnd])⟩)
  | gap =>
    cases b
    · exact mem_upperSet.2 (Or.inl ⟨.west, mem_upperArc_west.2 (by norm_num [lowerEnd])⟩)
    · exact mem_upperSet.2 (Or.inl ⟨.east, mem_upperArc_east.2 (by norm_num [lowerEnd])⟩)
  | leg i =>
    cases b
    · refine mem_upperSet.2 (Or.inl ?_)
      match i with
      | 0 => exact ⟨.east, mem_upperArc_east.2 (by norm_num [lowerEnd])⟩
      | 1 => exact ⟨.north, mem_upperArc_north.2 (by norm_num [lowerEnd])⟩
      | 2 => exact ⟨.west, mem_upperArc_west.2 (by norm_num [lowerEnd])⟩
      | 3 => exact ⟨.south, mem_upperArc_south.2 (by norm_num [lowerEnd, pow_succ])⟩
    · exact mem_upperSet.2 (Or.inr ⟨.leg i, stemEnd_false e (.leg i) ▸ stemEnd_mem _⟩)
  | hit j side =>
    cases b
    · refine mem_upperSet.2 (Or.inl ⟨.mid j, mem_upperArc_mid.2 ?_⟩)
      cases side <;> norm_num [lowerEnd, sideSign]
    · exact mem_upperSet.2 (Or.inr ⟨.hit j side, stemEnd_false e (.hit j side) ▸ stemEnd_mem _⟩)

theorem isLineAt_lowerArc_upperRim (r : LowerRole n) {r' : UpperRole n}
    (hz : z ∈ lowerArc e r) (hz' : z ∈ upperRim e r') :
    IsLineAt (lowerArc e r) z (-(lowerEnd e r true - lowerEnd e r false).im)
      (lowerEnd e r true - lowerEnd e r false).re :=
  isLineAt_segment (lowerEnd_ne r) hz
    (fun h => notMem_upperSet_of_mem_upperRim hz' (h ▸ lowerEnd_mem_upperSet r false))
    fun h => notMem_upperSet_of_mem_upperRim hz' (h ▸ lowerEnd_mem_upperSet r true)

theorem mem_upperRim {r : UpperRole n} : z ∈ upperRim e r ↔
    ((discMap e r z).re ∈ Icc (discSides r).1 (discSides r).2.1 ∧
      (discMap e r z).im ∈ Icc (discSides r).2.2.1 (discSides r).2.2.2) ∧
    ((discMap e r z).re = (discSides r).1 ∨ (discMap e r z).re = (discSides r).2.1 ∨
      (discMap e r z).im = (discSides r).2.2.1 ∨ (discMap e r z).im = (discSides r).2.2.2) := by
  rw [upperRim_eq]
  exact mem_rectangle_diff

/-- **The lower arcs cross the boundaries of the discs of the short upper arcs.** -/
theorem crossesAt_lowerArc_upperRim {r : LowerRole n} (hr : r ≠ .gap) {r' : UpperRole n}
    (hz : z ∈ lowerArc e r) (hz' : z ∈ upperRim e r') :
    CrossesAt (lowerArc e r) (upperRim e r') z := by
  have hl := isLineAt_lowerArc_upperRim r hz hz'
  suffices ∃ c d, IsLineAt (upperRim e r') z c d ∧
      -(lowerEnd e r true - lowerEnd e r false).im * d ≠
        (lowerEnd e r true - lowerEnd e r false).re * c by
    obtain ⟨c, d, h, hne⟩ := this
    exact ⟨_, _, c, d, hl, h, hne⟩
  have hs : ((e : ℤ) : ℝ) = 1 ∨ ((e : ℤ) : ℝ) = -1 := by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  have hac := across_along_cases e z
  cases r' with
  | south => exact absurd hz'.1 (by simp [upperDisc_south])
  | west =>
    obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, hside⟩ := mem_upperRim.1 hz'
    simp only [discMap, discSides, Homeomorph.refl_apply, id_eq] at g1 g2 g3 g4 hside
    cases r with
    | gap => exact absurd rfl hr
    | cross =>
      obtain ⟨h0, h1, h2⟩ := mem_lowerArc_cross.1 hz
      rcases hside with h | h | h | h <;> linarith
    | leg i =>
      have h := mem_lowerArc_leg.1 hz
      match i with
      | 0 =>
        obtain ⟨h0, h1, h2⟩ := h
        refine ⟨1, 0, isLineAt_rect_re (Or.inl rfl) (Or.inr ?_) ?_, by norm_num [lowerEnd]⟩
        · rcases hside with h' | h' | h' | h' <;> first | exact h' | linarith
        · rw [h0]; norm_num [discSides]
      | 1 =>
        obtain ⟨h0, h1, h2⟩ := h
        refine ⟨0, 1, isLineAt_rect_im (Or.inl rfl) (Or.inr ?_) ?_, by norm_num [lowerEnd]⟩
        · rcases hside with h' | h' | h' | h' <;> first | exact h' | linarith
        · rw [h0]; norm_num [discSides]
      | 2 =>
        obtain ⟨h0, h1, h2⟩ := h
        refine ⟨1, 0, isLineAt_rect_re (Or.inl rfl) (Or.inl ?_) ?_, by norm_num [lowerEnd]⟩
        · rcases hside with h' | h' | h' | h' <;> first | exact h' | linarith
        · rw [h0]; norm_num [discSides]
      | 3 =>
        obtain ⟨h0, h1, h2⟩ := h
        refine ⟨0, 1, isLineAt_rect_im (Or.inl rfl) (Or.inl ?_) ?_,
          by norm_num [lowerEnd, pow_succ]⟩
        · rcases hside with h' | h' | h' | h' <;> first | exact h' | linarith
        · rw [h0]; norm_num [discSides]
    | hit j side =>
      obtain ⟨h0, -⟩ := mem_lowerArc_hit.1 hz
      have := le_level (j : ℕ)
      rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h0 <;> linarith
  | east =>
    obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, hside⟩ := mem_upperRim.1 hz'
    simp only [discMap, discSides, Homeomorph.refl_apply, id_eq] at g1 g2 g3 g4 hside
    cases r with
    | gap => exact absurd rfl hr
    | cross =>
      obtain ⟨h0, h1, h2⟩ := mem_lowerArc_cross.1 hz
      refine ⟨0, 1, isLineAt_rect_im (Or.inr rfl) ?_ ?_, by norm_num [lowerEnd]⟩
      · rcases hside with h | h | h | h <;> first | linarith | exact Or.inl h | exact Or.inr h
      · rw [h0]; norm_num [discSides]
    | leg i =>
      have h := mem_lowerArc_leg.1 hz
      match i with
      | 0 =>
        obtain ⟨h0, h1, h2⟩ := h
        refine ⟨1, 0, isLineAt_rect_re (Or.inr rfl) (Or.inr ?_) ?_, by norm_num [lowerEnd]⟩
        · rcases hside with h' | h' | h' | h' <;> first | exact h' | linarith
        · rw [h0]; norm_num [discSides]
      | 1 => obtain ⟨h0, h1, h2⟩ := h; linarith
      | 2 => obtain ⟨h0, h1, h2⟩ := h; linarith
      | 3 => obtain ⟨h0, h1, h2⟩ := h; linarith
    | hit j side =>
      obtain ⟨h0, -⟩ := mem_lowerArc_hit.1 hz
      have := le_level (j : ℕ)
      rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h0 <;> linarith
  | north =>
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperDisc_north.1 hz'.1
    have hb := bend_le (y := z.im)
    cases r with
    | gap => exact absurd rfl hr
    | cross =>
      obtain ⟨h0, h1, h2⟩ := mem_lowerArc_cross.1 hz
      rw [h0] at g1 g2
      by_cases hbot : z.im = -(9 / 20)
      · obtain ⟨e1, e2⟩ := bend_of_le (y := z.im) (by linarith)
        exact ⟨0, 1, isLineAt_north_im (Or.inl hbot)
          ⟨by rw [h0, e1]; norm_num, by rw [h0, e2]; norm_num⟩, by norm_num [lowerEnd]⟩
      have hlo : -(9 / 20) < z.im := lt_of_le_of_ne g3 (Ne.symm hbot)
      have hin : bendLeft z.im = 0 ∨ bendRight z.im = 0 := by
        by_contra hc
        simp only [not_or] at hc
        refine hz'.2 (mem_upperInside_north.2 ⟨⟨?_, ?_⟩, hlo, by linarith⟩)
        · rw [h0]; exact lt_of_le_of_ne g1 hc.1
        · rw [h0]; exact lt_of_le_of_ne g2 (Ne.symm hc.2)
      rcases le_or_gt z.im (2 / 5) with hy | hy
      · obtain ⟨e1, e2⟩ := bend_of_le hy
        rcases hin with h | h <;> linarith
      rcases le_or_gt z.im (21 / 50) with hy2 | hy2
      · obtain ⟨e1, e2⟩ := bend_of_mid hy.le hy2
        rcases hin with h | h
        · refine ⟨1, -40, isLineAt_north_side (Or.inl rfl) (h0.trans h.symm) ⟨hlo, by linarith⟩
            (α := -(3 / 4) - 16) ?_, by norm_num [lowerEnd]⟩
          filter_upwards [isOpen_Ioo.mem_nhds
            (show z.im ∈ Ioo (2 / 5 : ℝ) (21 / 50) from ⟨hy, by linarith⟩)] with y hy'
          obtain ⟨e, -⟩ := bend_of_mid hy'.1.le hy'.2.le
          rw [e]
          ring
        · linarith
      rcases le_or_gt z.im (11 / 25) with hy3 | hy3
      · obtain ⟨e1, e2⟩ := bend_of_mem_Icc hy2.le hy3
        rcases hin with h | h <;> linarith
      rcases le_or_gt z.im (12 / 25) with hy4 | hy4
      · obtain ⟨e1, e2⟩ := bend_of_down hy3.le hy4
        rcases hin with h | h
        · refine ⟨1, -(-5), isLineAt_north_side (Or.inl rfl) (h0.trans h.symm) ⟨hlo, by linarith⟩
            (α := 1 / 20 + 11 / 5) ?_, by norm_num [lowerEnd]⟩
          filter_upwards [isOpen_Ioo.mem_nhds
            (show z.im ∈ Ioo (11 / 25 : ℝ) (12 / 25) from ⟨hy3, by linarith⟩)] with y hy'
          obtain ⟨e, -⟩ := bend_of_down hy'.1.le hy'.2.le
          rw [e]
          ring
        · linarith
      obtain ⟨e1, e2⟩ := bend_of_ge hy4.le
      rcases hin with h | h <;> linarith
    | leg i =>
      have h := mem_lowerArc_leg.1 hz
      match i with
      | 0 =>
        obtain ⟨h0, h1, h2⟩ := h
        obtain ⟨e1, e2⟩ := bend_of_le (y := z.im) (by linarith)
        refine ⟨1, -0, isLineAt_north_side (Or.inr rfl) ?_ ⟨by linarith, by linarith⟩
          (α := 23 / 10) ?_, by norm_num [lowerEnd]⟩
        · by_contra hc
          exact hz'.2 (mem_upperInside_north.2 ⟨⟨by linarith, lt_of_le_of_ne g2 hc⟩,
            by linarith, by linarith⟩)
        · filter_upwards [isOpen_Iio.mem_nhds (show z.im < 2 / 5 by linarith)] with y hy
          rw [(bend_of_le (le_of_lt hy)).2]
          ring
      | 1 =>
        obtain ⟨h0, h1, h2⟩ := h
        obtain ⟨e1, e2⟩ := bend_of_ge (y := z.im) (by linarith)
        refine ⟨0, 1, isLineAt_north_im (Or.inr ?_) ⟨by linarith, by linarith⟩,
          by norm_num [lowerEnd]⟩
        by_contra hc
        exact hz'.2 (mem_upperInside_north.2 ⟨⟨by linarith, by linarith⟩, by linarith,
          lt_of_le_of_ne g4 hc⟩)
      | 2 => obtain ⟨h0, h1, h2⟩ := h; linarith [hb.1]
      | 3 => obtain ⟨h0, h1, h2⟩ := h; linarith
    | hit j side =>
      obtain ⟨h0, -⟩ := mem_lowerArc_hit.1 hz
      have := le_level (j : ℕ)
      rcases hac with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at h0 <;> linarith [hb.1, hb.2]
  | mid j =>
    obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, hside⟩ := mem_upperRim.1 hz'
    simp only [discMap, discSides, stripMap_re, stripMap_im] at g1 g2 g3 g4 hside
    obtain ⟨w1, w2⟩ := boxWidth_mem_Ico j.2
    have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have hlj := le_level (j : ℕ)
    have hal : along e z ∈ Ioo (-(20 + (j : ℝ))) (level j + 2) := by
      cases r with
      | gap => exact absurd rfl hr
      | cross =>
        obtain ⟨h0, h1, h2⟩ := mem_lowerArc_cross.1 hz
        rcases hac with ⟨-, a2⟩ | ⟨-, a2⟩ <;> rw [a2] <;> exact ⟨by linarith, by linarith⟩
      | leg i =>
        have h := mem_lowerArc_leg.1 hz
        match i with
        | 0 | 1 | 2 | 3 =>
          obtain ⟨h0, h1, h2⟩ := h
          rcases hac with ⟨-, a2⟩ | ⟨-, a2⟩ <;> rw [a2] <;> exact ⟨by linarith, by linarith⟩
      | hit k side =>
        obtain ⟨h0, -⟩ := mem_lowerArc_hit.1 hz
        have hlk := le_level (k : ℕ)
        refine ⟨by linarith, lt_of_le_of_ne g4 fun h => ?_⟩
        rcases lt_trichotomy (k : ℕ) j with h' | h' | h'
        · linarith [level_add_le h']
        · rw [h'] at h0; linarith
        · linarith [level_add_le h']
    refine ⟨1, ((e : ℤ) : ℝ), isLineAt_mid ?_ hal, ?_⟩
    · rcases hside with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · linarith [hal.1]
      · linarith [hal.2]
    cases r with
    | gap => exact absurd rfl hr
    | cross => norm_num [lowerEnd]
    | leg i =>
      match i with
      | 0 | 1 | 2 | 3 => rcases hs with h' | h' <;> norm_num [lowerEnd, pow_succ, h']
    | hit k side =>
      rcases hs with h' | h' <;> cases side <;> norm_num [lowerEnd, point, sideSign, h']
      all_goals intro h; linarith

/-- **The boundary of the disc of the gap crosses the boundaries of the discs of the short upper
arcs.** -/
theorem crossesAt_gapRim_upperRim {r : UpperRole n} (hz : z ∈ gapRim) (hz' : z ∈ upperRim e r) :
    CrossesAt gapRim (upperRim e r) z := by
  obtain ⟨⟨⟨k1, k2⟩, k3, k4⟩, hk⟩ := mem_gapRim.1 hz
  cases r with
  | south => exact absurd hz'.1 (by simp [upperDisc_south])
  | east =>
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperDisc_east.1 hz'.1
    rcases hk with h | h | h | h <;> linarith
  | west =>
    obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, hside⟩ := mem_upperRim.1 hz'
    simp only [discMap, discSides, Homeomorph.refl_apply, id_eq] at g1 g2 g3 g4 hside
    have hk' : z.im = -(6 / 5) ∨ z.im = 7 / 10 := by
      rcases hk with h | h | h | h <;> rcases hside with h' | h' | h' | h' <;>
        first | linarith | exact Or.inl h | exact Or.inr h
    have hre : z.re = 12 / 5 := by
      rcases hk' with h | h <;> rcases hside with h' | h' | h' | h' <;>
        linarith
    refine ⟨0, 1, 1, 0, isLineAt_gapRim_im hk' ⟨by linarith, by linarith⟩,
      isLineAt_rect_re (Or.inl rfl) (Or.inr hre) ?_, by norm_num⟩
    rcases hk' with h | h <;> rw [h] <;> norm_num [discSides]
  | north =>
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := mem_upperDisc_north.1 hz'.1
    have hb := bend_le (y := z.im)
    have hk' : z.im = 7 / 10 := by
      rcases hk with h | h | h | h <;> first | exact h | linarith [hb.1, hb.2]
    obtain ⟨e1, e2⟩ := bend_of_ge (y := z.im) (by linarith)
    have hside : z.re = bendLeft z.im ∨ z.re = bendRight z.im := by
      by_contra hc
      simp only [not_or] at hc
      exact hz'.2 (mem_upperInside_north.2 ⟨⟨lt_of_le_of_ne g1 (Ne.symm hc.1),
        lt_of_le_of_ne g2 hc.2⟩, by linarith, by linarith⟩)
    have hev : ∀ᶠ y in 𝓝 z.im, bendLeft y = -(3 / 20) + 0 * y ∧
        bendRight y = 3 / 20 + 0 * y := by
      filter_upwards [isOpen_Ioi.mem_nhds (show (12 / 25 : ℝ) < z.im by linarith)] with y hy
      obtain ⟨f1, f2⟩ := bend_of_ge (le_of_lt hy)
      rw [f1, f2]
      simp
    refine ⟨0, 1, 1, -0, isLineAt_gapRim_im (Or.inr hk') ⟨by linarith, by linarith⟩, ?_,
      by norm_num⟩
    rcases hside with h | h
    · exact isLineAt_north_side (Or.inl rfl) h ⟨by linarith, by linarith⟩
        (hev.mono fun _ => And.left)
    · exact isLineAt_north_side (Or.inr rfl) h ⟨by linarith, by linarith⟩
        (hev.mono fun _ => And.right)
  | mid j =>
    obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, hside⟩ := mem_upperRim.1 hz'
    simp only [discMap, discSides, stripMap_re, stripMap_im] at g1 g2 g3 g4 hside
    obtain ⟨w1, w2⟩ := boxWidth_mem_Ico j.2
    have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have hlj := le_level (j : ℕ)
    have hal : along e z ∈ Ioo (-(20 + (j : ℝ))) (level j + 2) := by
      rcases across_along_cases e z with ⟨-, a2⟩ | ⟨-, a2⟩ <;> rw [a2] <;>
        exact ⟨by linarith, by linarith⟩
    have hv : across e z = -boxWidth n j ∨ across e z = boxWidth n j := by
      rcases hside with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · linarith [hal.1]
      · linarith [hal.2]
    have hs : ((e : ℤ) : ℝ) ≠ 0 := by
      rcases Int.units_eq_one_or e with rfl | rfl <;> simp
    rcases hk with h | h | h | h
    · refine ⟨1, 0, 1, _, isLineAt_gapRim_re (Or.inl h) ?_, isLineAt_mid hv hal, by simp [hs]⟩
      rcases across_along_cases e z with ⟨a1, -⟩ | ⟨a1, -⟩ <;> rw [a1] at hv <;>
        rcases hv with h' | h' <;> exact ⟨by linarith, by linarith⟩
    · refine ⟨1, 0, 1, _, isLineAt_gapRim_re (Or.inr h) ?_, isLineAt_mid hv hal, by simp [hs]⟩
      rcases across_along_cases e z with ⟨a1, -⟩ | ⟨a1, -⟩ <;> rw [a1] at hv <;>
        rcases hv with h' | h' <;> exact ⟨by linarith, by linarith⟩
    · refine ⟨0, 1, 1, _, isLineAt_gapRim_im (Or.inl h) ?_, isLineAt_mid hv hal, by norm_num⟩
      rcases across_along_cases e z with ⟨a1, -⟩ | ⟨a1, -⟩ <;> rw [a1] at hv <;>
        rcases hv with h' | h' <;> exact ⟨by linarith, by linarith⟩
    · refine ⟨0, 1, 1, _, isLineAt_gapRim_im (Or.inr h) ?_, isLineAt_mid hv hal, by norm_num⟩
      rcases across_along_cases e z with ⟨a1, -⟩ | ⟨a1, -⟩ <;> rw [a1] at hv <;>
        rcases hv with h' | h' <;> exact ⟨by linarith, by linarith⟩

end FloerAnalysis.BDC.StripModel
