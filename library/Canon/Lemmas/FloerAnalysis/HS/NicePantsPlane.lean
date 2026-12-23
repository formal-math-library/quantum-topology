/-
The picture of the nice model in the plane of the pair of pants.
-/
import Canon.Lemmas.FloerAnalysis.HS.NiceModelTable
import Canon.Lemmas.FloerAnalysis.HS.PlaneModel
import Canon.Lemmas.FloerAnalysis.HS.RoundRegions

/-!
# The regions of the nice model in the plane

The kept circle `A`, the old circle `B` and the two circles `G`, `K` of the nice model are round,
so each region of the picture is given by the signs of the four forms.  For small caps these
regions are discs.  What is left of the pants, of a collar inside the kept circle and of one
inside the old circle is connected in each of the three, and at every crossing the signs of the
two forms through it tell the region of a quarter.

## Main results

* `FloerAnalysis.HS.PantsShape.eventually_isPictureSmall`: small depths.
* `FloerAnalysis.HS.PantsShape.IsPictureSmall.nonempty_homeomorph_planeRegion`: the regions are discs.
* `FloerAnalysis.HS.PantsShape.IsPictureSmall.mem_planeHost`, `isPreconnected_planeHost`: the remaining parts.
* `FloerAnalysis.HS.PantsShape.IsPictureSmall.exists_planeCrossings`: the crossings.
* `FloerAnalysis.HS.PantsShape.IsPictureSmall.mem_planeRegion_iff_of_quarter`: the quarters.
-/

open Set Complex Filter Topology FloerAnalysis.NiceModel

noncomputable section

namespace FloerAnalysis.HS.PantsShape

variable (p : PantsShape) (e : ℝ)

/-- The form of the kept circle. -/
def keptForm : ℂ → ℝ := roundForm p.keptLeft p.keptRight

/-- The form of the old circle. -/
def oldForm : ℂ → ℝ := roundForm p.oldLeft p.oldRight

/-- The form of the outer curve of the nice model. -/
def outerForm : ℂ → ℝ := roundForm (p.oldLeft + e) (p.keptRight - e)

/-- The form of the inner curve of the nice model. -/
def innerForm : ℂ → ℝ := roundForm (p.oldRight - e) (p.keptRight - 2 * e)

/-- The depth `e` is small for the shape and the margin `ε`. -/
structure IsPictureSmall (ε : ℝ) : Prop where
  /-- It is positive. -/
  pos : 0 < e
  /-- It is small against the old circle. -/
  old : 4 * e < p.oldRight - p.oldLeft
  /-- It is small against the kept circle. -/
  kept : 4 * e < p.keptRight - p.keptLeft
  /-- It is small against the gap between them. -/
  gap : 4 * e < p.keptLeft - p.oldRight
  /-- The caps stay in the margin. -/
  margin : 4 * e * (p.keptRight - p.oldLeft) < ε
  /-- After the inversion about the middle of the cap of the kept circle the old circle sticks
  out of the inner curve. -/
  bulge : 0 < 2 * (1 / (p.keptRight - p.oldRight)) - 1 / (p.keptRight - p.oldRight - e) -
      1 / (p.keptRight - p.oldLeft - e) -
    e * (2 * (1 / (p.keptRight - p.oldRight - e) * (1 / (p.keptRight - p.oldLeft - e))) +
      (1 / (p.keptRight - p.oldRight - e) + 1 / (p.keptRight - p.oldLeft - e)) *
        (1 / (p.keptRight - p.oldRight) - 1 / (p.keptRight - p.oldRight - e) -
          1 / (p.keptRight - p.oldLeft - e)))

/-- Small depths exist. -/
theorem eventually_isPictureSmall {ε : ℝ} (hε : 0 < ε) : ∀ᶠ e in 𝓝[>] (0 : ℝ), p.IsPictureSmall e ε := by
  have h1 := p.old_lt
  have h2 := p.oldRight_lt
  have h3 := p.kept_lt
  have lim : ∀ c t : ℝ, 0 < t → ∀ᶠ e in 𝓝[>] (0 : ℝ), 4 * e * c < t := fun c t ht =>
    nhdsWithin_le_nhds ((continuous_const.mul continuous_id |>.mul continuous_const).tendsto' 0 0
      (by simp) |>.eventually (eventually_lt_nhds ht))
  set Φ : ℝ → ℝ := fun e => 2 * (1 / (p.keptRight - p.oldRight)) -
      1 / (p.keptRight - p.oldRight - e) - 1 / (p.keptRight - p.oldLeft - e) -
    e * (2 * (1 / (p.keptRight - p.oldRight - e) * (1 / (p.keptRight - p.oldLeft - e))) +
      (1 / (p.keptRight - p.oldRight - e) + 1 / (p.keptRight - p.oldLeft - e)) *
        (1 / (p.keptRight - p.oldRight) - 1 / (p.keptRight - p.oldRight - e) -
          1 / (p.keptRight - p.oldLeft - e)))
  have hΦc : ContinuousAt Φ 0 := by
    have hd : ∀ a : ℝ, a ≠ 0 → ContinuousAt (fun e => 1 / (a - e)) (0 : ℝ) := fun a ha =>
      continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by simpa using ha)
    have hs := hd (p.keptRight - p.oldRight) (by linarith)
    have ht := hd (p.keptRight - p.oldLeft) (by linarith)
    exact ((continuousAt_const.sub hs).sub ht).sub (continuousAt_id.mul
      ((continuousAt_const.mul (hs.mul ht)).add
        ((hs.add ht).mul ((continuousAt_const.sub hs).sub ht))))
  have hΦ0 : 0 < Φ 0 := by
    have : 1 / (p.keptRight - p.oldLeft) < 1 / (p.keptRight - p.oldRight) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    simp only [Φ, sub_zero, zero_mul]
    linarith
  filter_upwards [self_mem_nhdsWithin, lim 1 _ (sub_pos.2 h1), lim 1 _ (sub_pos.2 h3),
    lim 1 _ (sub_pos.2 h2), lim (p.keptRight - p.oldLeft) _ hε,
    nhdsWithin_le_nhds (hΦc.eventually (eventually_gt_nhds hΦ0))] with e he ho hk hg hm hb
  exact ⟨he, by linarith, by linarith, by linarith, hm, hb⟩

/-- The region of the plane picture. -/
def planeRegion : Region → Set ℂ
  | .capA => {z | p.keptForm z < 0 ∧ 0 < p.outerForm e z}
  | .capB => {z | p.oldForm z < 0 ∧ 0 < p.outerForm e z}
  | .capK => {z | p.oldForm z < 0 ∧ p.innerForm e z < 0}
  | .stripA => {z | p.keptForm z < 0 ∧ p.outerForm e z < 0 ∧ 0 < p.innerForm e z}
  | .stripK => {z | 0 < p.keptForm z ∧ p.innerForm e z < 0 ∧ 0 < p.oldForm z}
  | .upper => {z | z.im < 0 ∧ p.outerForm e z < 0 ∧ 0 < p.innerForm e z ∧ 0 < p.keptForm z ∧
      0 < p.oldForm z}
  | .lower => {z | 0 < z.im ∧ p.outerForm e z < 0 ∧ 0 < p.innerForm e z ∧ 0 < p.keptForm z ∧
      0 < p.oldForm z}

/-- The open pieces around the upper circles: the pants and the collars inside the kept (`true`)
and the old (`false`) circle. -/
def planeZone (ε : ℝ) : Option Bool → Set ℂ
  | none => {z | roundForm p.outLeft p.outRight z < 0 ∧ 0 < p.keptForm z ∧ 0 < p.oldForm z}
  | some true => {z | -ε < p.keptForm z ∧ p.keptForm z < 0}
  | some false => {z | -ε < p.oldForm z ∧ p.oldForm z < 0}

/-- The parts of the pieces that lie in no region of the picture. -/
def planeHost (ε : ℝ) : Option Bool → Set ℂ
  | none => {z | roundForm p.outLeft p.outRight z < 0 ∧ 0 < p.keptForm z ∧ 0 < p.oldForm z ∧
      0 < p.outerForm e z}
  | some true => {z | -ε < p.keptForm z ∧ p.keptForm z < 0 ∧ p.innerForm e z < 0}
  | some false => {z | -ε < p.oldForm z ∧ p.oldForm z < 0 ∧ p.outerForm e z < 0 ∧
      0 < p.innerForm e z}

/-- The forms are continuous. -/
theorem continuous_forms : Continuous p.keptForm ∧ Continuous p.oldForm ∧
    Continuous (p.outerForm e) ∧ Continuous (p.innerForm e) := by
  have h : ∀ a b, Continuous (roundForm a b) := fun a b => by unfold roundForm; fun_prop
  exact ⟨h _ _, h _ _, h _ _, h _ _⟩

/-- The regions of the picture are open. -/
theorem isOpen_planeRegion (r : Region) : IsOpen (p.planeRegion e r) := by
  obtain ⟨hA, hB, hG, hK⟩ := p.continuous_forms e
  have h0 : Continuous fun _ : ℂ => (0 : ℝ) := continuous_const
  cases r <;>
    repeat' first
      | exact isOpen_lt ‹Continuous _› ‹Continuous _›
      | exact isOpen_lt Complex.continuous_im h0
      | exact isOpen_lt h0 Complex.continuous_im
      | refine IsOpen.and ?_ ?_

/-- The pieces are open. -/
theorem isOpen_planeZone (ε : ℝ) (i : Option Bool) : IsOpen (p.planeZone ε i) := by
  obtain ⟨hA, hB, -, -⟩ := p.continuous_forms 0
  have hC : Continuous (roundForm p.outLeft p.outRight) := by unfold roundForm; fun_prop
  rcases i with _ | _ | _
  · exact (isOpen_lt hC continuous_const).inter
      ((isOpen_lt continuous_const hA).inter (isOpen_lt continuous_const hB))
  · exact (isOpen_lt continuous_const hB).inter (isOpen_lt hB continuous_const)
  · exact (isOpen_lt continuous_const hA).inter (isOpen_lt hA continuous_const)

variable {p}

/-- The closed discs of the two holes are disjoint. -/
theorem keptForm_pos {z : ℂ} (hz : p.oldForm z ≤ 0) : 0 < p.keptForm z := by
  have := p.old_lt; have := p.oldRight_lt; have := p.kept_lt
  simp only [keptForm, oldForm, roundForm_eq] at hz ⊢
  have hx : z.re ≤ p.oldRight := by nlinarith [sq_nonneg z.im]
  nlinarith [sq_nonneg z.im]

/-- A point weakly inside one of the inner discs is inside the outer circle. -/
theorem roundForm_out_neg {a b : ℝ} (ha : p.outLeft < a) (hb : b < p.outRight) (hab : a ≤ b)
    {z : ℂ} (hz : roundForm a b z ≤ 0) : roundForm p.outLeft p.outRight z < 0 := by
  rw [roundForm_eq] at hz ⊢
  have hx : a ≤ z.re ∧ z.re ≤ b := by constructor <;> nlinarith [sq_nonneg z.im]
  nlinarith

variable {e} {ε : ℝ}

namespace IsPictureSmall

variable (h : p.IsPictureSmall e ε)
include h

/-- The inner curve and its disc lie inside the outer one. -/
theorem outerForm_neg {z : ℂ} (hz : p.innerForm e z ≤ 0) : p.outerForm e z < 0 := by
  have := h.pos; have := h.old; have := h.kept; have := h.gap
  simp only [innerForm, outerForm, roundForm_eq] at hz ⊢
  have hx : p.oldRight - e ≤ z.re ∧ z.re ≤ p.keptRight - 2 * e := by
    constructor <;> nlinarith [sq_nonneg z.im]
  nlinarith

/-- A point of the axis outside the two holes and inside the outer curve is inside the inner
one. -/
theorem innerForm_neg_of_axis {z : ℂ} (hz : z.im = 0) (hA : 0 ≤ p.keptForm z)
    (hB : 0 ≤ p.oldForm z) (hG : p.outerForm e z ≤ 0) : p.innerForm e z < 0 := by
  have := h.pos; have := h.old; have := h.kept; have := h.gap
  simp only [keptForm, oldForm, innerForm, outerForm, roundForm_eq, hz] at hA hB hG ⊢
  have hx : p.oldLeft + e ≤ z.re ∧ z.re ≤ p.keptRight - e := by constructor <;> nlinarith
  have hl : p.oldRight ≤ z.re := by nlinarith
  have hr : z.re ≤ p.keptLeft := by nlinarith
  nlinarith

/-- A point weakly inside the kept circle and weakly outside the outer or the inner curve is in
the margin. -/
theorem neg_lt_keptForm {z : ℂ} (hz : 0 ≤ p.outerForm e z ∨ 0 ≤ p.innerForm e z) :
    -ε < p.keptForm z := by
  have := h.pos; have := h.old; have := h.kept; have := h.gap; have := h.margin
  rcases lt_or_ge 0 (p.keptForm z) with hA | hA
  · nlinarith
  simp only [keptForm, innerForm, outerForm, roundForm_eq] at hA hz ⊢
  have hx : p.keptLeft ≤ z.re ∧ z.re ≤ p.keptRight := by
    constructor <;> nlinarith [sq_nonneg z.im]
  rcases hz with hz | hz
  · nlinarith [mul_nonneg (sub_nonneg.2 hx.2)
      (show 0 ≤ p.keptLeft - p.oldLeft by linarith [p.old_lt, p.oldRight_lt])]
  · nlinarith [mul_nonneg (sub_nonneg.2 hx.2)
      (show 0 ≤ p.keptLeft - p.oldRight + 3 * e by linarith)]

/-- A point weakly inside the old circle and weakly outside the outer curve or inside the inner
one is in the margin. -/
theorem neg_lt_oldForm {z : ℂ} (hz : 0 ≤ p.outerForm e z ∨ p.innerForm e z ≤ 0) :
    -ε < p.oldForm z := by
  have := h.pos; have := h.old; have := h.kept; have := h.gap; have := h.margin
  rcases lt_or_ge 0 (p.oldForm z) with hB | hB
  · nlinarith
  simp only [oldForm, innerForm, outerForm, roundForm_eq] at hB hz ⊢
  have hx : p.oldLeft ≤ z.re ∧ z.re ≤ p.oldRight := by
    constructor <;> nlinarith [sq_nonneg z.im]
  rcases hz with hz | hz
  · nlinarith [mul_nonneg (sub_nonneg.2 hx.1)
      (show 0 ≤ p.keptRight - p.oldRight by linarith)]
  · have : p.oldRight - e ≤ z.re := by nlinarith [sq_nonneg z.im]
    nlinarith [sq_nonneg z.im]

/-- The diameters of the two curves and the holes lie in that of the outer circle. -/
theorem out_neg {z : ℂ}
    (hz : p.outerForm e z ≤ 0 ∨ p.innerForm e z ≤ 0 ∨ p.keptForm z ≤ 0 ∨ p.oldForm z ≤ 0) :
    roundForm p.outLeft p.outRight z < 0 := by
  have := h.pos; have := h.old; have := h.kept; have := h.gap
  have := p.outLeft_lt; have := p.keptRight_lt
  rcases hz with hz | hz | hz | hz <;>
    exact roundForm_out_neg (by linarith) (by linarith) (by linarith) hz

/-- The closure of a region satisfies its conditions weakly; so it lies in the thickened pants
and, outside the region, on the four circles. -/
theorem closure_planeRegion (r : Region) {z : ℂ} (hz : z ∈ closure (p.planeRegion e r)) :
    z ∈ p.thickened ε ∧ (z ∈ p.planeRegion e r ∨
      p.keptForm z = 0 ∨ p.oldForm z = 0 ∨ p.outerForm e z = 0 ∨ p.innerForm e z = 0) := by
  have := h.pos; have := h.margin
  have hεnn : 0 < ε := by nlinarith [p.old_lt, p.oldRight_lt, p.kept_lt]
  obtain ⟨hA, hB, hG, hK⟩ := p.continuous_forms e
  have h0 : Continuous fun _ : ℂ => (0 : ℝ) := continuous_const
  have him := Complex.continuous_im
  have hcl : ∀ {f g : ℂ → ℝ}, Continuous f → Continuous g →
      (∀ w ∈ p.planeRegion e r, f w < g w) → f z ≤ g z := fun hf hg hlt =>
    closure_minimal (fun w hw => (hlt w hw).le) (isClosed_le hf hg) hz
  have key : ∀ {f : ℂ → ℝ}, (f z ≤ 0 → f z < 0 ∨ f z = 0) ∧ (0 ≤ f z → 0 < f z ∨ f z = 0) :=
    ⟨fun hf => hf.lt_or_eq, fun hf => hf.lt_or_eq.imp_right Eq.symm⟩
  cases r
  case capA =>
    have a := hcl hA h0 fun w hw => hw.1
    have g := hcl h0 hG fun w hw => hw.2
    refine ⟨⟨(h.out_neg (Or.inr (Or.inr (Or.inl a)))).le.trans hεnn.le, ?_,
      (h.neg_lt_keptForm (Or.inl g)).le⟩, ?_⟩
    · rcases lt_or_ge (p.oldForm z) 0 with hlt | hge
      · exact absurd a (not_le.2 (keptForm_pos hlt.le))
      · exact le_trans (by linarith) hge
    · rcases key.1 a with a | a <;> rcases key.2 g with g | g <;>
        first | exact Or.inl ⟨a, g⟩ | tauto
  case capB =>
    have b := hcl hB h0 fun w hw => hw.1
    have g := hcl h0 hG fun w hw => hw.2
    refine ⟨⟨(h.out_neg (Or.inr (Or.inr (Or.inr b)))).le.trans hεnn.le,
      (h.neg_lt_oldForm (Or.inl g)).le, le_trans (by linarith) (keptForm_pos b).le⟩, ?_⟩
    rcases key.1 b with b | b <;> rcases key.2 g with g | g <;>
      first | exact Or.inl ⟨b, g⟩ | tauto
  case capK =>
    have b := hcl hB h0 fun w hw => hw.1
    have k := hcl hK h0 fun w hw => hw.2
    refine ⟨⟨(h.out_neg (Or.inr (Or.inr (Or.inr b)))).le.trans hεnn.le,
      (h.neg_lt_oldForm (Or.inr k)).le, le_trans (by linarith) (keptForm_pos b).le⟩, ?_⟩
    rcases key.1 b with b | b <;> rcases key.1 k with k | k <;>
      first | exact Or.inl ⟨b, k⟩ | tauto
  case stripA =>
    have a := hcl hA h0 fun w hw => hw.1
    have g := hcl hG h0 fun w hw => hw.2.1
    have k := hcl h0 hK fun w hw => hw.2.2
    refine ⟨⟨(h.out_neg (Or.inl g)).le.trans hεnn.le, ?_,
      (h.neg_lt_keptForm (Or.inr k)).le⟩, ?_⟩
    · rcases lt_or_ge (p.oldForm z) 0 with hlt | hge
      · exact absurd a (not_le.2 (keptForm_pos hlt.le))
      · exact le_trans (by linarith) hge
    · rcases key.1 a with a | a <;> rcases key.1 g with g | g <;> rcases key.2 k with k | k <;>
        first | exact Or.inl ⟨a, g, k⟩ | tauto
  case stripK =>
    have a := hcl h0 hA fun w hw => hw.1
    have k := hcl hK h0 fun w hw => hw.2.1
    have b := hcl h0 hB fun w hw => hw.2.2
    refine ⟨⟨(h.out_neg (Or.inr (Or.inl k))).le.trans hεnn.le, le_trans (by linarith) b,
      le_trans (by linarith) a⟩, ?_⟩
    rcases key.2 a with a | a <;> rcases key.1 k with k | k <;> rcases key.2 b with b | b <;>
      first | exact Or.inl ⟨a, k, b⟩ | tauto
  case upper =>
    have y := hcl him h0 fun w hw => hw.1
    have g := hcl hG h0 fun w hw => hw.2.1
    have k := hcl h0 hK fun w hw => hw.2.2.1
    have a := hcl h0 hA fun w hw => hw.2.2.2.1
    have b := hcl h0 hB fun w hw => hw.2.2.2.2
    refine ⟨⟨(h.out_neg (Or.inl g)).le.trans hεnn.le, le_trans (by linarith) b,
      le_trans (by linarith) a⟩, ?_⟩
    rcases y.lt_or_eq with y | y
    · rcases key.1 g with g | g <;> rcases key.2 k with k | k <;> rcases key.2 a with a | a <;>
        rcases key.2 b with b | b <;> first | exact Or.inl ⟨y, g, k, a, b⟩ | tauto
    · exact absurd k (not_le.2 (h.innerForm_neg_of_axis y a b g))
  case lower =>
    have y := hcl h0 him fun w hw => hw.1
    have g := hcl hG h0 fun w hw => hw.2.1
    have k := hcl h0 hK fun w hw => hw.2.2.1
    have a := hcl h0 hA fun w hw => hw.2.2.2.1
    have b := hcl h0 hB fun w hw => hw.2.2.2.2
    refine ⟨⟨(h.out_neg (Or.inl g)).le.trans hεnn.le, le_trans (by linarith) b,
      le_trans (by linarith) a⟩, ?_⟩
    rcases y.lt_or_eq with y | y
    · rcases key.1 g with g | g <;> rcases key.2 k with k | k <;> rcases key.2 a with a | a <;>
        rcases key.2 b with b | b <;> first | exact Or.inl ⟨y, g, k, a, b⟩ | tauto
    · exact absurd k (not_le.2 (h.innerForm_neg_of_axis y.symm a b g))

/-- The regions are off the four circles. -/
theorem planeRegion_ne_zero (r : Region) {z : ℂ} (hz : z ∈ p.planeRegion e r) :
    p.keptForm z ≠ 0 ∧ p.oldForm z ≠ 0 ∧ p.outerForm e z ≠ 0 ∧ p.innerForm e z ≠ 0 := by
  have hAB : ∀ {w : ℂ}, p.keptForm w ≤ 0 → 0 < p.oldForm w := fun {w} hw =>
    not_le.1 fun hb => (keptForm_pos hb).not_ge hw
  have hGK : 0 ≤ p.outerForm e z → 0 < p.innerForm e z := fun hg =>
    not_le.1 fun hk => (h.outerForm_neg hk).not_ge hg
  cases r
  case capA => exact ⟨hz.1.ne, (hAB hz.1.le).ne', hz.2.ne', (hGK hz.2.le).ne'⟩
  case capB => exact ⟨(keptForm_pos hz.1.le).ne', hz.1.ne, hz.2.ne', (hGK hz.2.le).ne'⟩
  case capK =>
    exact ⟨(keptForm_pos hz.1.le).ne', hz.1.ne, (h.outerForm_neg hz.2.le).ne, hz.2.ne⟩
  case stripA => exact ⟨hz.1.ne, (hAB hz.1.le).ne', hz.2.1.ne, hz.2.2.ne'⟩
  case stripK => exact ⟨hz.1.ne', hz.2.2.ne', (h.outerForm_neg hz.2.1.le).ne, hz.2.1.ne⟩
  case upper => exact ⟨hz.2.2.2.1.ne', hz.2.2.2.2.ne', hz.2.1.ne, hz.2.2.1.ne'⟩
  case lower => exact ⟨hz.2.2.2.1.ne', hz.2.2.2.2.ne', hz.2.1.ne, hz.2.2.1.ne'⟩

/-- Different regions are disjoint. -/
theorem planeRegion_eq {r r' : Region} {z : ℂ} (hz : z ∈ p.planeRegion e r)
    (hz' : z ∈ p.planeRegion e r') : r = r' := by
  have hAB : p.oldForm z ≤ 0 → 0 < p.keptForm z := keptForm_pos
  have hGK : p.innerForm e z ≤ 0 → p.outerForm e z < 0 := h.outerForm_neg
  cases r <;> cases r' <;> first
    | rfl
    | (simp only [planeRegion, mem_ofPred_eq] at hz hz'
       exfalso
       rcases lt_or_ge 0 (p.oldForm z) with hb | hb <;>
         rcases lt_or_ge 0 (p.innerForm e z) with hk | hk <;>
         first
           | linarith
           | linarith [hAB hb]
           | linarith [hGK hk])

/-- A point of a piece off the circles and the regions lies in the remaining part of the piece. -/
theorem mem_planeHost {i : Option Bool} {z : ℂ} (hz : z ∈ p.planeZone ε i)
    (hoff : p.outerForm e z ≠ 0 ∧ p.innerForm e z ≠ 0)
    (hreg : ∀ r, z ∉ p.planeRegion e r) : z ∈ p.planeHost e ε i := by
  obtain ⟨hG, hK⟩ := hoff
  rcases i with _ | _ | _
  · obtain ⟨hC, hA, hB⟩ := hz
    refine ⟨hC, hA, hB, hG.symm.lt_of_le (not_lt.1 fun g => ?_)⟩
    rcases hK.lt_or_gt with k | k
    · exact hreg .stripK ⟨hA, k, hB⟩
    rcases lt_trichotomy z.im 0 with y | y | y
    · exact hreg .upper ⟨y, g, k, hA, hB⟩
    · exact (h.innerForm_neg_of_axis y hA.le hB.le g.le).not_gt k
    · exact hreg .lower ⟨y, g, k, hA, hB⟩
  · obtain ⟨hm, hB⟩ := hz
    refine ⟨hm, hB, hG.lt_of_le (not_lt.1 fun g => hreg .capB ⟨hB, g⟩), ?_⟩
    exact hK.symm.lt_of_le (not_lt.1 fun k => hreg .capK ⟨hB, k⟩)
  · obtain ⟨hm, hA⟩ := hz
    refine ⟨hm, hA, hK.lt_of_le (not_lt.1 fun k => ?_)⟩
    rcases hG.lt_or_gt with g | g
    · exact hreg .stripA ⟨hA, g, k⟩
    · exact hreg .capA ⟨hA, g⟩

/-- The remaining parts are off the four circles. -/
theorem planeHost_subset {i : Option Bool} {z : ℂ} (hz : z ∈ p.planeHost e ε i) :
    z ∈ p.planeZone ε i ∧
      p.keptForm z ≠ 0 ∧ p.oldForm z ≠ 0 ∧ p.outerForm e z ≠ 0 ∧ p.innerForm e z ≠ 0 := by
  rcases i with _ | _ | _
  · obtain ⟨hC, hA, hB, hG⟩ := hz
    exact ⟨⟨hC, hA, hB⟩, hA.ne', hB.ne', hG.ne',
      (not_le.1 fun hk => (h.outerForm_neg hk).not_gt hG).ne'⟩
  · obtain ⟨hm, hB, hG, hK⟩ := hz
    exact ⟨⟨hm, hB⟩, (keptForm_pos hB.le).ne', hB.ne, hG.ne, hK.ne'⟩
  · obtain ⟨hm, hA, hK⟩ := hz
    exact ⟨⟨hm, hA⟩, hA.ne, (not_le.1 fun hb => (keptForm_pos hb).not_ge hA.le).ne',
      (h.outerForm_neg hK.le).ne, hK.ne⟩

/-- The remaining parts are not empty and connected. -/
theorem isPreconnected_planeHost (i : Option Bool) :
    (p.planeHost e ε i).Nonempty ∧ IsPreconnected (p.planeHost e ε i) := by
  have := h.pos; have := h.old; have := h.kept; have := h.gap; have := h.margin
  have := p.outLeft_lt; have := p.keptRight_lt; have := p.kept_lt; have := p.old_lt
  have hconv : ∀ a b : ℝ, ∀ t : ℝ,
      Convex ℝ {q : ℝ × ℝ | t < q.2 - (a + b) * q.1 + a * b} := by
    intro a b t
    set L : ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ - (a + b) • LinearMap.fst ℝ ℝ ℝ
    have : {q : ℝ × ℝ | t < q.2 - (a + b) * q.1 + a * b} = L ⁻¹' Ioi (t - a * b) := by
      ext q; simp [L]; constructor <;> intro h <;> linarith
    exact this ▸ (convex_Ioi _).linear_preimage L
  have hval : ∀ x a b : ℝ, roundForm a b (x : ℂ) = (x - a) * (x - b) := fun x a b => by
    rw [roundForm_eq]; simp
  have hmk : ∀ (C : Set (ℝ × ℝ)) (S : Set ℂ) (x : ℝ), Convex ℝ C →
      (∀ z : ℂ, z ∈ S ↔ (z.re, normSq z) ∈ C) → (x : ℂ) ∈ S → S.Nonempty ∧ IsPreconnected S := by
    intro C S x hC hS hx
    have hS' : S = {z : ℂ | (z.re, normSq z) ∈ C} := Set.ext hS
    have hx' : (x, x * x) ∈ C := by simpa [normSq_ofReal] using (hS _).1 hx
    exact ⟨⟨_, hx⟩, hS' ▸ isPreconnected_of_convex hC hx'⟩
  rcases i with _ | _ | _
  · refine hmk _ _ ((p.outLeft + p.oldLeft) / 2)
      ((convex_roundConditions p.outLeft p.outRight).1.inter
        ((hconv p.keptLeft p.keptRight 0).inter ((hconv p.oldLeft p.oldRight 0).inter
          (hconv (p.oldLeft + e) (p.keptRight - e) 0)))) (fun z => Iff.rfl) ?_
    simp only [planeHost, mem_ofPred_eq, keptForm, oldForm, outerForm, hval]
    refine ⟨by nlinarith, ?_, ?_, ?_⟩ <;> exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  · refine hmk _ _ (p.oldLeft + 2 * e)
      ((hconv p.oldLeft p.oldRight (-ε)).inter
        ((convex_roundConditions p.oldLeft p.oldRight).1.inter
          ((convex_roundConditions (p.oldLeft + e) (p.keptRight - e)).1.inter
            (hconv (p.oldRight - e) (p.keptRight - 2 * e) 0)))) (fun z => Iff.rfl) ?_
    simp only [planeHost, mem_ofPred_eq, oldForm, outerForm, innerForm, hval]
    exact ⟨by nlinarith, by nlinarith, by nlinarith,
      mul_pos_of_neg_of_neg (by linarith) (by linarith)⟩
  · refine hmk _ _ (p.keptLeft + e)
      ((hconv p.keptLeft p.keptRight (-ε)).inter
        ((convex_roundConditions p.keptLeft p.keptRight).1.inter
          (convex_roundConditions (p.oldRight - e) (p.keptRight - 2 * e)).1)) (fun z => Iff.rfl) ?_
    simp only [planeHost, mem_ofPred_eq, keptForm, innerForm, hval]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The two curves lie in the thickened pants and, off the holes' boundaries, in a piece. -/
theorem mem_planeZone {z : ℂ} (hz : p.outerForm e z = 0 ∨ p.innerForm e z = 0) :
    z ∈ p.thickened ε ∧ (p.keptForm z = 0 ∨ p.oldForm z = 0 ∨ ∃ i, z ∈ p.planeZone ε i) := by
  have := h.pos; have := h.margin
  have hεnn : 0 < ε := by nlinarith [p.old_lt, p.oldRight_lt, p.kept_lt]
  have hC : roundForm p.outLeft p.outRight z < 0 :=
    h.out_neg (hz.imp (fun g => g.le) fun k => Or.inl k.le)
  have hA : -ε < p.keptForm z := h.neg_lt_keptForm (hz.imp (fun g => g.ge) fun k => k.ge)
  have hB : -ε < p.oldForm z := h.neg_lt_oldForm (hz.imp (fun g => g.ge) fun k => k.le)
  refine ⟨⟨hC.le.trans hεnn.le, hB.le, hA.le⟩, ?_⟩
  rcases lt_trichotomy (p.keptForm z) 0 with a | a | a
  · exact Or.inr (Or.inr ⟨some true, hA, a⟩)
  · exact Or.inl a
  rcases lt_trichotomy (p.oldForm z) 0 with b | b | b
  · exact Or.inr (Or.inr ⟨some false, hB, b⟩)
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr ⟨none, hC, a, b⟩)

/-- The region above the axis is a disc. -/
theorem nonempty_homeomorph_lowerRegion :
    Nonempty (p.planeRegion e .lower ≃ₜ Metric.ball (0 : ℂ) 1) := by
  have := h.pos; have := h.old; have := h.kept; have := h.gap
  have := p.old_lt; have := p.oldRight_lt; have := p.kept_lt
  obtain ⟨-, hA, -, hA'⟩ := convex_roundConditions p.keptLeft p.keptRight
  obtain ⟨-, hB, -, hB'⟩ := convex_roundConditions p.oldLeft p.oldRight
  obtain ⟨hG, -, hG', -⟩ := convex_roundConditions (p.oldLeft + e) (p.keptRight - e)
  obtain ⟨-, hK, -, hK'⟩ := convex_roundConditions (p.oldRight - e) (p.keptRight - 2 * e)
  have heq : p.planeRegion e .lower = {z : ℂ | 0 < z.im ∧ (z.re, normSq z) ∈
      {q : ℝ × ℝ | q.2 - (p.oldLeft + e + (p.keptRight - e)) * q.1 +
          (p.oldLeft + e) * (p.keptRight - e) < 0} ∩
        ({q : ℝ × ℝ | 0 < q.2 - (p.oldRight - e + (p.keptRight - 2 * e)) * q.1 +
            (p.oldRight - e) * (p.keptRight - 2 * e)} ∩
          ({q : ℝ × ℝ | 0 < q.2 - (p.keptLeft + p.keptRight) * q.1 +
              p.keptLeft * p.keptRight} ∩
            {q : ℝ × ℝ | 0 < q.2 - (p.oldLeft + p.oldRight) * q.1 +
              p.oldLeft * p.oldRight}))} :=
    rfl
  -- a point over the top of the inner curve
  set x := (p.oldRight - e + (p.keptRight - 2 * e)) / 2 with hx
  set r := (p.keptRight - 2 * e - (p.oldRight - e)) / 2 with hr
  set m := (r ^ 2 + -((x - (p.oldLeft + e)) * (x - (p.keptRight - e)))) / 2 with hm
  have hrm : r ^ 2 < m := by rw [hm, hr, hx]; nlinarith
  have hmem : (⟨x, Real.sqrt m⟩ : ℂ) ∈ p.planeRegion e .lower := by
    have hm0 : 0 < m := (sq_nonneg r).trans_lt hrm
    refine ⟨Real.sqrt_pos.2 hm0, ?_, ?_, ?_, ?_⟩ <;>
      simp only [outerForm, innerForm, keptForm, oldForm, roundForm_eq, Real.sq_sqrt hm0.le]
    · rw [hm] at hrm ⊢; linarith
    · rw [hr] at hrm; rw [hx] at hm ⊢; nlinarith
    · rw [hr] at hrm; rw [hx] at hm ⊢; nlinarith
    · have : 0 < (x - p.oldLeft) * (x - p.oldRight) :=
        mul_pos (by rw [hx]; linarith) (by rw [hx]; linarith)
      linarith
  rw [heq] at hmem ⊢
  refine nonempty_homeomorph_upper (hG.inter (hK.inter (hA.inter hB)))
    (hG'.inter (hK'.inter (hA'.inter hB'))) ⟨_, hmem⟩ ?_
  refine (Metric.isBounded_closedBall
    (x := (((p.oldLeft + e + (p.keptRight - e)) / 2 : ℝ) : ℂ))
    (r := (p.keptRight - p.oldLeft) / 2)).subset fun z hz => ?_
  have hg : roundForm (p.oldLeft + e) (p.keptRight - e) z < 0 := hz.2.1
  rw [roundForm_eq_norm] at hg
  rw [mem_closedBall_iff_norm]
  refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
  nlinarith

/-- **The regions are discs.** -/
theorem nonempty_homeomorph_planeRegion (r : Region) :
    Nonempty (p.planeRegion e r ≃ₜ Metric.ball (0 : ℂ) 1) := by
  have := h.pos; have := h.old; have := h.kept; have := h.gap; have hbulge := h.bulge
  have := p.old_lt; have := p.oldRight_lt; have := p.kept_lt
  have hval : ∀ x a b : ℝ, roundForm a b (x : ℂ) = (x - a) * (x - b) := fun x a b => by
    rw [roundForm_eq]; simp
  cases r
  case capA =>
    obtain ⟨φ⟩ := nonempty_homeomorph_lens (p₁ := p.keptLeft) (p₂ := p.keptRight)
      (q₁ := p.keptLeft) (q₂ := p.keptRight) (r₁ := p.oldLeft + e) (r₂ := p.keptRight - e)
      (x₀ := p.keptRight - e / 2) (fun z ha _ hg => by
        rw [roundForm_eq] at ha hg
        nlinarith [mul_pos (show 0 < p.keptLeft - p.oldLeft - 2 * e by linarith)
          (show 0 < p.keptRight - p.oldLeft by linarith)])
      (by simp only [hval]; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩)
    exact ⟨(Homeomorph.setCongr (by ext z; simp [planeRegion, keptForm, outerForm])).trans φ⟩
  case capB =>
    obtain ⟨φ⟩ := nonempty_homeomorph_lens_left (p₁ := p.oldLeft) (p₂ := p.oldRight)
      (q₁ := p.oldLeft) (q₂ := p.oldRight) (r₁ := p.oldLeft + e) (r₂ := p.keptRight - e)
      (x₀ := p.oldLeft + e / 2) (fun z hb _ hg => by
        rw [roundForm_eq] at hb hg
        nlinarith [mul_pos (show 0 < p.keptRight - p.oldRight - 2 * e by linarith)
          (show 0 < p.keptRight - p.oldLeft by linarith)])
      (by simp only [hval]; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩)
    exact ⟨(Homeomorph.setCongr (by ext z; simp [planeRegion, oldForm, outerForm])).trans φ⟩
  case capK =>
    have hfar : ∀ z : ℂ, roundForm p.oldLeft p.oldRight z < 0 →
        0 < roundForm (p.oldLeft - 2) (p.oldLeft - 1) z ∧
          (p.oldLeft - 2 + (p.oldLeft - 1)) / 2 < z.re := by
      intro z hb
      rw [roundForm_eq] at hb ⊢
      have : p.oldLeft ≤ z.re := by nlinarith [sq_nonneg z.im]
      exact ⟨by nlinarith, by linarith⟩
    obtain ⟨φ⟩ := nonempty_homeomorph_lens (p₁ := p.oldLeft) (p₂ := p.oldRight)
      (q₁ := p.oldRight - e) (q₂ := p.keptRight - 2 * e) (r₁ := p.oldLeft - 2)
      (r₂ := p.oldLeft - 1) (x₀ := p.oldRight - e / 2) (fun z hb _ _ => (hfar z hb).2)
      (by simp only [hval]; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩)
    refine ⟨(Homeomorph.setCongr ?_).trans φ⟩
    ext z
    simp only [planeRegion, oldForm, innerForm, mem_ofPred_eq]
    exact ⟨fun hz => ⟨hz.1, hz.2, (hfar z hz.1).1⟩, fun hz => ⟨hz.1, hz.2.1⟩⟩
  case stripA =>
    obtain ⟨φ⟩ := nonempty_homeomorph_lens (p₁ := p.keptLeft) (p₂ := p.keptRight)
      (q₁ := p.oldLeft + e) (q₂ := p.keptRight - e) (r₁ := p.oldRight - e)
      (r₂ := p.keptRight - 2 * e) (x₀ := p.keptRight - 3 * e / 2) (fun z ha _ hk => by
        rw [roundForm_eq] at ha hk
        nlinarith [mul_pos (show 0 < p.keptLeft - p.oldRight - e by linarith)
          (show 0 < p.keptRight - p.oldRight by linarith)])
      (by simp only [hval]; refine ⟨by nlinarith, by nlinarith, by nlinarith⟩)
    exact ⟨(Homeomorph.setCongr
      (by ext z; simp [planeRegion, keptForm, outerForm, innerForm])).trans φ⟩
  case stripK =>
    obtain ⟨φ⟩ := nonempty_homeomorph_outer (p₁ := p.keptLeft) (p₂ := p.keptRight)
      (q₁ := p.oldRight - e) (q₂ := p.keptRight - 2 * e) (r₁ := p.oldLeft) (r₂ := p.oldRight)
      (c := p.keptRight - e) (x₀ := (p.oldRight + p.keptLeft) / 2) (by linarith) (by linarith)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (fun z _ hk hb => by
        rw [show p.keptRight - 2 * e - (p.keptRight - e) = -e by ring,
          show p.oldRight - e - (p.keptRight - e) = -(p.keptRight - p.oldRight) by ring,
          roundForm_eq] at hk
        rw [show p.oldRight - (p.keptRight - e) = -(p.keptRight - p.oldRight - e) by ring,
          show p.oldLeft - (p.keptRight - e) = -(p.keptRight - p.oldLeft - e) by ring,
          roundForm_eq] at hb
        rw [show p.oldRight - (p.keptRight - e) = -(p.keptRight - p.oldRight - e) by ring,
          show p.oldLeft - (p.keptRight - e) = -(p.keptRight - p.oldLeft - e) by ring]
        simp only [one_div, inv_neg] at hk hb hbulge ⊢
        set a := e⁻¹
        set b := (p.keptRight - p.oldRight)⁻¹
        set s := (p.keptRight - p.oldRight - e)⁻¹
        set t := (p.keptRight - p.oldLeft - e)⁻¹
        have hae : a * e = 1 := inv_mul_cancel₀ h.pos.ne'
        have hb' : 0 < a * (2 * b - s - t) - (2 * (s * t) + (s + t) * (b - s - t)) := by
          have h2 := mul_pos (inv_pos.2 h.pos) hbulge
          linear_combination h2 - (2 * (s * t) + (s + t) * (b - s - t)) * hae
        have hbs : b < s := inv_strictAnti₀ (by linarith) (by linarith)
        have hst : t < s := inv_strictAnti₀ (by linarith) (by linarith)
        have hsa : s < a := inv_strictAnti₀ h.pos (by linarith)
        have ht0 : 0 < t := inv_pos.2 (by linarith)
        have hpos : 0 < a + b - s - t := by
          nlinarith [inv_pos.2 (show 0 < p.keptRight - p.oldRight by linarith)]
        nlinarith)
      (by
        simp only [hval]
        exact ⟨mul_pos_of_neg_of_neg (by linarith) (by linarith),
          mul_neg_of_pos_of_neg (by linarith) (by linarith), mul_pos (by linarith) (by linarith)⟩)
    exact ⟨(Homeomorph.setCongr
      (by ext z; simp [planeRegion, keptForm, oldForm, innerForm])).trans φ⟩
  case upper =>
    obtain ⟨φ⟩ := h.nonempty_homeomorph_lowerRegion
    refine ⟨(Complex.conjCLE.toHomeomorph.sets ?_).trans φ⟩
    ext z
    simp [planeRegion, keptForm, oldForm, outerForm, innerForm, roundForm_eq]
  case lower => exact h.nonempty_homeomorph_lowerRegion
end IsPictureSmall

/-- The ends of the diameter of the circle of the first family through a pair of crossings. -/
def lowerEnds (p : PantsShape) : Kind → ℝ × ℝ
  | .p | .e => (p.keptLeft, p.keptRight)
  | .q | .f => (p.oldLeft, p.oldRight)

/-- The ends of the diameter of the circle of the second family through a pair of crossings. -/
def upperEnds (p : PantsShape) (e : ℝ) : Kind → ℝ × ℝ
  | .p | .q => (p.oldLeft + e, p.keptRight - e)
  | .e | .f => (p.oldRight - e, p.keptRight - 2 * e)

/-- The coordinates at a crossing in which the two circles are the axes: multiples of the two
forms, with the signs that make them positive and fit the table of the model. -/
def crossingCoordinates (p : PantsShape) (e : ℝ) (c : Kind × Bool) (z : ℂ) : ℂ :=
  ⟨(if c.1 = .p ∨ c.1 = .e then -1 else 1) *
      roundForm (p.upperEnds e c.1).1 (p.upperEnds e c.1).2 z,
    (if c.2 then 1 else -1) * roundForm (p.lowerEnds c.1).1 (p.lowerEnds c.1).2 z⟩

namespace IsPictureSmall

variable (h : p.IsPictureSmall e ε)
include h

/-- **The crossings**: eight points, with the sign `true` below the axis. -/
theorem exists_planeCrossings : ∃ P : Kind × Bool → ℂ, Function.Injective P ∧
    (∀ c, (if c.2 then (P c).im < 0 else 0 < (P c).im) ∧
      roundForm (p.lowerEnds c.1).1 (p.lowerEnds c.1).2 (P c) = 0 ∧
      roundForm (p.upperEnds e c.1).1 (p.upperEnds e c.1).2 (P c) = 0) ∧
    ∀ z, (p.keptForm z = 0 ∨ p.oldForm z = 0) → (p.outerForm e z = 0 ∨ p.innerForm e z = 0) →
      ∃ c, P c = z := by
  have := h.pos; have := h.old; have := h.kept; have := h.gap
  have := p.old_lt; have := p.oldRight_lt; have := p.kept_lt
  have hmeet : ∀ k : Kind, ∃ u v : ℝ, 0 < v ∧ ∀ z : ℂ,
      roundForm (p.lowerEnds k).1 (p.lowerEnds k).2 z = 0 ∧
        roundForm (p.upperEnds e k).1 (p.upperEnds e k).2 z = 0 ↔ z = ⟨u, v⟩ ∨ z = ⟨u, -v⟩ := by
    intro k
    cases k <;> simp only [lowerEnds, upperEnds]
    · obtain ⟨u, v, hv, hz⟩ := exists_roundForm_meet (x := p.oldLeft + e) (x' := p.keptLeft)
        (y := p.keptRight - e) (y' := p.keptRight) (by linarith) (by linarith) (by linarith)
      exact ⟨u, v, hv, fun z => by rw [and_comm]; exact hz z⟩
    · exact exists_roundForm_meet (by linarith) (by linarith) (by linarith)
    · obtain ⟨u, v, hv, hz⟩ := exists_roundForm_meet (x := p.oldRight - e) (x' := p.keptLeft)
        (y := p.keptRight - 2 * e) (y' := p.keptRight) (by linarith) (by linarith) (by linarith)
      exact ⟨u, v, hv, fun z => by rw [and_comm]; exact hz z⟩
    · exact exists_roundForm_meet (by linarith) (by linarith) (by linarith)
  choose u v hv hz using hmeet
  set P : Kind × Bool → ℂ := fun c => ⟨u c.1, if c.2 then -v c.1 else v c.1⟩
  have hP : ∀ c, (if c.2 then (P c).im < 0 else 0 < (P c).im) ∧
      roundForm (p.lowerEnds c.1).1 (p.lowerEnds c.1).2 (P c) = 0 ∧
      roundForm (p.upperEnds e c.1).1 (p.upperEnds e c.1).2 (P c) = 0 := by
    rintro ⟨k, _ | _⟩
    · exact ⟨hv k, (hz k _).2 (Or.inl rfl)⟩
    · exact ⟨neg_lt_zero.2 (hv k), (hz k _).2 (Or.inr rfl)⟩
  refine ⟨P, fun c c' hcc => ?_, hP, fun z hl hu => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hP c
    obtain ⟨h1', h2', h3'⟩ := hP c'
    rw [← hcc] at h1' h2' h3'
    obtain ⟨k, s⟩ := c
    obtain ⟨k', s'⟩ := c'
    have hs : s = s' := by
      cases s <;> cases s' <;> simp only [↓reduceIte, Bool.false_eq_true] at h1 h1' <;>
        first | rfl | exact absurd h1 h1'.not_gt
    subst hs
    suffices hk : k = k' by rw [hk]
    have hAB : p.oldForm (P (k, s)) ≤ 0 → 0 < p.keptForm (P (k, s)) := keptForm_pos
    have hGK : p.innerForm e (P (k, s)) ≤ 0 → p.outerForm e (P (k, s)) < 0 := h.outerForm_neg
    cases k <;> cases k' <;> first
      | rfl
      | (simp only [lowerEnds, upperEnds, ← show p.keptForm = roundForm _ _ from rfl,
            ← show p.oldForm = roundForm _ _ from rfl,
            ← show p.outerForm e = roundForm _ _ from rfl,
            ← show p.innerForm e = roundForm _ _ from rfl] at h2 h2' h3 h3'
         first | linarith [hAB (by linarith)] | linarith [hGK (by linarith)])
  · have key : ∀ k : Kind, roundForm (p.lowerEnds k).1 (p.lowerEnds k).2 z = 0 →
        roundForm (p.upperEnds e k).1 (p.upperEnds e k).2 z = 0 → ∃ c, P c = z := fun k h1 h2 =>
      ((hz k z).1 ⟨h1, h2⟩).elim (fun he => ⟨(k, false), he.symm⟩) fun he => ⟨(k, true), he.symm⟩
    rcases hl with hl | hl <;> rcases hu with hu | hu
    exacts [key .p hl hu, key .e hl hu, key .q hl hu, key .f hl hu]

/-- **The quarters.**  Near a crossing, where the other two forms keep their signs and the point
stays on its side of the axis, the signs of the coordinates of the crossing tell whether a point
lies in a region, and in which, as in the table of the model. -/
theorem mem_planeRegion_iff_of_quarter {c : Kind × Bool} {P z : ℂ}
    (hP : roundForm (p.lowerEnds c.1).1 (p.lowerEnds c.1).2 P = 0 ∧
      roundForm (p.upperEnds e c.1).1 (p.upperEnds e c.1).2 P = 0)
    (him : if c.2 then z.im < 0 else 0 < z.im)
    (hA : (p.keptForm P < 0 → p.keptForm z < 0) ∧ (0 < p.keptForm P → 0 < p.keptForm z))
    (hB : (p.oldForm P < 0 → p.oldForm z < 0) ∧ (0 < p.oldForm P → 0 < p.oldForm z))
    (hG : (p.outerForm e P < 0 → p.outerForm e z < 0) ∧
      (0 < p.outerForm e P → 0 < p.outerForm e z))
    (hK : (p.innerForm e P < 0 → p.innerForm e z < 0) ∧
      (0 < p.innerForm e P → 0 < p.innerForm e z))
    (j : Fin 4)
    (hre : if j = 0 ∨ j = 3 then 0 < (p.crossingCoordinates e c z).re
      else (p.crossingCoordinates e c z).re < 0)
    (hj : if j = 0 ∨ j = 1 then 0 < (p.crossingCoordinates e c z).im
      else (p.crossingCoordinates e c z).im < 0) (r : Region) :
    z ∈ p.planeRegion e r ↔ coreQuarter c j = some r := by
  have hA0 : p.oldForm P ≤ 0 → 0 < p.keptForm P := keptForm_pos
  have hB0 : p.keptForm P ≤ 0 → 0 < p.oldForm P := fun ha =>
    not_le.1 fun hb => (keptForm_pos hb).not_ge ha
  have hG0 : p.innerForm e P ≤ 0 → p.outerForm e P < 0 := h.outerForm_neg
  have hK0 : 0 ≤ p.outerForm e P → 0 < p.innerForm e P := fun hg =>
    not_le.1 fun hk => (h.outerForm_neg hk).not_ge hg
  obtain ⟨k, s⟩ := c
  obtain ⟨hl, hu⟩ := hP
  cases k <;> cases s <;> fin_cases j <;>
    simp [crossingCoordinates, lowerEnds, upperEnds,
      ← show p.keptForm = roundForm _ _ from rfl, ← show p.oldForm = roundForm _ _ from rfl,
      ← show p.outerForm e = roundForm _ _ from rfl,
      ← show p.innerForm e = roundForm _ _ from rfl] at him hre hj hl hu <;>
    first
      | (have h1 := hA0 hl.le; have h2 := hA.2 h1
         first
           | (have h3 := hG0 hu.le; have h4 := hG.1 h3
              cases r <;> simp [planeRegion, coreQuarter] <;> intros <;>
                (repeat' apply And.intro) <;> linarith)
           | (have h3 := hK0 hu.ge; have h4 := hK.2 h3
              cases r <;> simp [planeRegion, coreQuarter] <;> intros <;>
                (repeat' apply And.intro) <;> linarith))
      | (have h1 := hB0 hl.le; have h2 := hB.2 h1
         first
           | (have h3 := hG0 hu.le; have h4 := hG.1 h3
              cases r <;> simp [planeRegion, coreQuarter] <;> intros <;>
                (repeat' apply And.intro) <;> linarith)
           | (have h3 := hK0 hu.ge; have h4 := hK.2 h3
              cases r <;> simp [planeRegion, coreQuarter] <;> intros <;>
                (repeat' apply And.intro) <;> linarith))

end IsPictureSmall

end FloerAnalysis.HS.PantsShape

end
