/-
Loops round rectangles in planes of constant `y` and the homomorphisms that kill them.
-/
import Canon.Lemmas.FundamentalGroup.TransportOfKills
import Canon.Lemmas.FundamentalGroup.FreeLoopPower
import Canon.Lemmas.BranchedCover.AxisComplement
import Canon.Lemmas.Topology.AnnulusCore

/-!
# Rectangle loops

The boundary of a rectangle in a plane of constant `y`, as a closed curve of space.  A homotopy
moves it through rectangles whose boundaries stay in a given set, and a vertical cut makes it the
product of the two halves, so a homomorphism killing two of the three loops kills the third.

## Main definitions and results

* `FarFloer.HaydenSundberg.rectBoundary`, `FarFloer.HaydenSundberg.rectLoopIn`.
* `FarFloer.HaydenSundberg.rectLoopIn_homotopic`,
  `FarFloer.HaydenSundberg.rectLoopIn_nullhomotopic`.
* `FarFloer.HaydenSundberg.killsLoop_rectLoopIn_iff_left`.
-/

open Set unitInterval
open scoped Real

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The boundary of the rectangle with the given sides in the plane of the given height `y`. -/
def rectBoundary (x₀ x₁ y z₀ z₁ : ℝ) : Set E3 :=
  {p | p 1 = y ∧ p 0 ∈ uIcc x₀ x₁ ∧ p 2 ∈ uIcc z₀ z₁ ∧
    (p 0 = x₀ ∨ p 0 = x₁ ∨ p 2 = z₀ ∨ p 2 = z₁)}

/-- The point of the boundary of a rectangle in the direction of a number: the corners lie in the
directions `1`, `i`, `-1` and `-i`. -/
def rectPoint (x₀ x₁ y z₀ z₁ : ℝ) (w : ℂ) : E3 :=
  !₂[(x₀ + x₁) / 2 + (x₁ - x₀) / 2 * ((w.im - w.re) / (|w.re| + |w.im|)), y,
    (z₀ + z₁) / 2 + (z₁ - z₀) / 2 * ((-w.re - w.im) / (|w.re| + |w.im|))]

variable {x₀ x₁ y z₀ z₁ : ℝ}

/-- A point of the segment between two numbers by its normalised coordinate. -/
theorem middle_add_mem_uIcc {a b s : ℝ} (hs : |s| ≤ 1) :
    (a + b) / 2 + (b - a) / 2 * s ∈ uIcc a b := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hs
  rw [← segment_eq_uIcc]
  exact ⟨(1 - s) / 2, (1 + s) / 2, by linarith, by linarith, by ring, by simp; ring⟩

/-- The sum of the sizes of the parts of a non-zero number is positive. -/
theorem abs_re_add_abs_im_pos {w : ℂ} (hw : w ≠ 0) : 0 < |w.re| + |w.im| := by
  by_contra h
  have h₁ := abs_nonneg w.re
  have h₂ := abs_nonneg w.im
  exact hw (Complex.ext (abs_eq_zero.1 (by linarith)) (abs_eq_zero.1 (by linarith)))

/-- The first coordinate of the point of the boundary. -/
theorem rectPoint_zero (w : ℂ) : rectPoint x₀ x₁ y z₀ z₁ w 0 =
    (x₀ + x₁) / 2 + (x₁ - x₀) / 2 * ((w.im - w.re) / (|w.re| + |w.im|)) :=
  rfl

/-- The point of the boundary has the height of the plane. -/
theorem rectPoint_one (w : ℂ) : rectPoint x₀ x₁ y z₀ z₁ w 1 = y :=
  rfl

/-- The last coordinate of the point of the boundary. -/
theorem rectPoint_two (w : ℂ) : rectPoint x₀ x₁ y z₀ z₁ w 2 =
    (z₀ + z₁) / 2 + (z₁ - z₀) / 2 * ((-w.re - w.im) / (|w.re| + |w.im|)) :=
  rfl

/-- In the first quadrant the point is on the lower side. -/
theorem rectPoint_two_eq_lower {w : ℂ} (hw : w ≠ 0) (hu : 0 ≤ w.re) (hv : 0 ≤ w.im) :
    rectPoint x₀ x₁ y z₀ z₁ w 2 = z₀ := by
  have : -w.re - w.im = -(|w.re| + |w.im|) := by rw [abs_of_nonneg hu, abs_of_nonneg hv]; ring
  rw [rectPoint_two, this, neg_div, div_self (abs_re_add_abs_im_pos hw).ne']
  ring

/-- In the second quadrant the point is on the right side. -/
theorem rectPoint_zero_eq_right {w : ℂ} (hw : w ≠ 0) (hu : w.re ≤ 0) (hv : 0 ≤ w.im) :
    rectPoint x₀ x₁ y z₀ z₁ w 0 = x₁ := by
  have : w.im - w.re = |w.re| + |w.im| := by rw [abs_of_nonpos hu, abs_of_nonneg hv]; ring
  rw [rectPoint_zero, this, div_self (abs_re_add_abs_im_pos hw).ne']
  ring

/-- In the third quadrant the point is on the upper side. -/
theorem rectPoint_two_eq_upper {w : ℂ} (hw : w ≠ 0) (hu : w.re ≤ 0) (hv : w.im ≤ 0) :
    rectPoint x₀ x₁ y z₀ z₁ w 2 = z₁ := by
  have : -w.re - w.im = |w.re| + |w.im| := by rw [abs_of_nonpos hu, abs_of_nonpos hv]; ring
  rw [rectPoint_two, this, div_self (abs_re_add_abs_im_pos hw).ne']
  ring

/-- In the fourth quadrant the point is on the left side. -/
theorem rectPoint_zero_eq_left {w : ℂ} (hw : w ≠ 0) (hu : 0 ≤ w.re) (hv : w.im ≤ 0) :
    rectPoint x₀ x₁ y z₀ z₁ w 0 = x₀ := by
  have : w.im - w.re = -(|w.re| + |w.im|) := by rw [abs_of_nonneg hu, abs_of_nonpos hv]; ring
  rw [rectPoint_zero, this, neg_div, div_self (abs_re_add_abs_im_pos hw).ne']
  ring

/-- The point of the boundary lies on it. -/
theorem rectPoint_mem {w : ℂ} (hw : w ≠ 0) :
    rectPoint x₀ x₁ y z₀ z₁ w ∈ rectBoundary x₀ x₁ y z₀ z₁ := by
  have hm := abs_re_add_abs_im_pos hw
  have ha : |(w.im - w.re) / (|w.re| + |w.im|)| ≤ 1 := by
    rw [abs_div, abs_of_pos hm, div_le_one hm]
    exact (abs_sub _ _).trans (add_comm _ _).le
  have hb : |(-w.re - w.im) / (|w.re| + |w.im|)| ≤ 1 := by
    rw [abs_div, abs_of_pos hm, div_le_one hm]
    exact (abs_sub _ _).trans (by rw [abs_neg])
  refine ⟨rectPoint_one w, rectPoint_zero w ▸ middle_add_mem_uIcc ha,
    rectPoint_two w ▸ middle_add_mem_uIcc hb, ?_⟩
  rcases le_total 0 w.re with hu | hu <;> rcases le_total 0 w.im with hv | hv
  exacts [Or.inr (Or.inr (Or.inl (rectPoint_two_eq_lower hw hu hv))),
    Or.inl (rectPoint_zero_eq_left hw hu hv), Or.inr (Or.inl (rectPoint_zero_eq_right hw hu hv)),
    Or.inr (Or.inr (Or.inr (rectPoint_two_eq_upper hw hu hv)))]

/-- The point depends only on the direction. -/
theorem rectPoint_smul {r : ℝ} (hr : 0 < r) (w : ℂ) :
    rectPoint x₀ x₁ y z₀ z₁ (r • w) = rectPoint x₀ x₁ y z₀ z₁ w := by
  have h₁ : (r • w).re = r * w.re := by simp
  have h₂ : (r • w).im = r * w.im := by simp
  simp only [rectPoint, h₁, h₂, abs_mul, abs_of_pos hr, ← mul_add, ← mul_sub, ← mul_neg,
    mul_div_mul_left _ _ hr.ne']

/-- The point is continuous in the rectangle and the direction. -/
theorem continuous_rectPoint {α : Type*} [TopologicalSpace α] {a b c d e : α → ℝ} {w : α → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (he : Continuous e) (hw : Continuous w) (hw₀ : ∀ t, w t ≠ 0) :
    Continuous fun t => rectPoint (a t) (b t) (c t) (d t) (e t) (w t) := by
  have hre : Continuous fun t => (w t).re := Complex.continuous_re.comp hw
  have him : Continuous fun t => (w t).im := Complex.continuous_im.comp hw
  have hm : ∀ t, |(w t).re| + |(w t).im| ≠ 0 := fun t => (abs_re_add_abs_im_pos (hw₀ t)).ne'
  unfold rectPoint
  fun_prop (disch := exact hm _)

variable {X : Set E3}

/-- The loop round a rectangle, counterclockwise in `x` and `z`, in a set that contains its
boundary. -/
def rectLoopIn (h : rectBoundary x₀ x₁ y z₀ z₁ ⊆ X) : C(Circle, X) where
  toFun z := ⟨rectPoint x₀ x₁ y z₀ z₁ z, h (rectPoint_mem (Circle.coe_ne_zero z))⟩
  continuous_toFun := (continuous_rectPoint continuous_const continuous_const continuous_const
    continuous_const continuous_const continuous_subtype_val Circle.coe_ne_zero).subtype_mk _

/-- The points of the loop. -/
theorem coe_rectLoopIn (h : rectBoundary x₀ x₁ y z₀ z₁ ⊆ X) (z : Circle) :
    (rectLoopIn h z : E3) = rectPoint x₀ x₁ y z₀ z₁ z :=
  rfl

/-- **A rectangle loop moves** through the rectangles between two, when their boundaries stay in
the set. -/
theorem rectLoopIn_homotopic {x₀' x₁' y' z₀' z₁' : ℝ}
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, rectBoundary ((1 - s) * x₀ + s * x₀') ((1 - s) * x₁ + s * x₁')
      ((1 - s) * y + s * y') ((1 - s) * z₀ + s * z₀') ((1 - s) * z₁ + s * z₁') ⊆ X)
    (h : rectBoundary x₀ x₁ y z₀ z₁ ⊆ X) (h' : rectBoundary x₀' x₁' y' z₀' z₁' ⊆ X) :
    (rectLoopIn h).Homotopic (rectLoopIn h') := by
  refine ⟨⟨⟨fun q => ⟨_, hs q.1 q.1.2 (rectPoint_mem (Circle.coe_ne_zero q.2))⟩,
    (continuous_rectPoint ?_ ?_ ?_ ?_ ?_ (continuous_subtype_val.comp continuous_snd)
      fun q => (Circle.coe_ne_zero q.2)).subtype_mk _⟩, fun z => ?_, fun z => ?_⟩⟩
  any_goals fun_prop
  all_goals exact Subtype.ext (by simp [coe_rectLoopIn])

/-- A rectangle loop is null-homotopic in a set that contains the filled rectangle. -/
theorem rectLoopIn_nullhomotopic (h : rectBoundary x₀ x₁ y z₀ z₁ ⊆ X)
    (hfill : ∀ p : E3, p 0 ∈ uIcc x₀ x₁ → p 1 = y → p 2 ∈ uIcc z₀ z₁ → p ∈ X) :
    (rectLoopIn h).Nullhomotopic := by
  set c : E3 := !₂[(x₀ + x₁) / 2, y, (z₀ + z₁) / 2] with hc
  have h' : rectBoundary (c 0) (c 0) y (c 2) (c 2) ⊆ X := by
    rintro p ⟨e₁, e₀, e₂, -⟩
    simp only [uIcc_self, mem_singleton_iff] at e₀ e₂
    refine hfill p ?_ e₁ ?_
    · simpa [e₀, hc] using middle_add_mem_uIcc (s := 0) (a := x₀) (b := x₁) (by simp)
    · simpa [e₂, hc] using middle_add_mem_uIcc (s := 0) (a := z₀) (b := z₁) (by simp)
  refine ⟨⟨c, hfill c ?_ rfl ?_⟩, ?_⟩
  · simpa [hc] using middle_add_mem_uIcc (s := 0) (a := x₀) (b := x₁) (by simp)
  · simpa [hc] using middle_add_mem_uIcc (s := 0) (a := z₀) (b := z₁) (by simp)
  refine (rectLoopIn_homotopic (fun s hs => ?_) h h').trans
    (Eq.subst ?_ (ContinuousMap.Homotopic.refl _))
  · rintro p ⟨e₁, e₀, e₂, -⟩
    have key : ∀ {a b : ℝ}, uIcc ((1 - s) * a + s * ((a + b) / 2))
        ((1 - s) * b + s * ((a + b) / 2)) ⊆ uIcc a b := fun {a b} =>
      have hm : (a + b) / 2 ∈ uIcc a b := by
        simpa using middle_add_mem_uIcc (s := 0) (a := a) (b := b) (by simp)
      have hs' := sub_nonneg.2 hs.2
      uIcc_subset_uIcc (convex_uIcc a b left_mem_uIcc hm hs' hs.1 (by ring))
        (convex_uIcc a b right_mem_uIcc hm hs' hs.1 (by ring))
    refine hfill p (key ?_) (e₁.trans (by ring)) (key ?_)
    · simpa [hc] using e₀
    · simpa [hc] using e₂
  · ext z k
    fin_cases k <;> simp [coe_rectLoopIn, rectPoint, hc]

/-! ### Killing -/

variable {G : Type*} [Group G] {b : X} {φ : FundamentalGroup X b →* G}

/-- A homomorphism that kills a loop kills it composed with any self-map of the circle. -/
theorem killsLoop_comp_circle {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    {φ : FundamentalGroup Y y₀ →* G} {γ : C(Circle, Y)} (h : FundamentalGroup.KillsLoop φ γ)
    (f : C(Circle, Circle)) : FundamentalGroup.KillsLoop φ (γ.comp f) := by
  have hf : f.Homotopic ⟨fun z : Circle => z ^ Circle.degree f, continuous_zpow _⟩ :=
    Circle.homotopic_of_degree_eq (Circle.degree_zpow _).symm
  refine FundamentalGroup.KillsLoop.of_homotopic ?_
    ((ContinuousMap.Homotopic.refl γ).comp hf.symm)
  intro g hg
  obtain ⟨q⟩ : Joined y₀ (γ 1) := by simpa using hg.joined
  have ha : FundamentalGroup.RepresentsLoop ((FundamentalGroup.fundamentalGroupMulEquivOfPath
      q).symm (FundamentalGroup.circleClass γ)) γ := ⟨q, MulEquiv.apply_symm_apply _ _⟩
  obtain ⟨c, hc⟩ := isConj_iff.1
    ((FundamentalGroup.representsLoop_zpow ha (Circle.degree f)).isConj hg)
  rw [← hc, map_mul, map_mul, map_zpow, h _ ha, one_zpow, mul_one, ← map_mul, mul_inv_cancel,
    map_one]

/-- A homomorphism whose transport is trivial along a closed curve kills it. -/
theorem killsLoop_of_transport {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    {φ : FundamentalGroup Y y₀ →* G} {τ : PathTransport Y G}
    (hτ : ∀ l : Path y₀ y₀, τ.toFun l = 1 →
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) = 1)
    {γ : C(Circle, Y)} (h : τ.toFun (FundamentalGroup.circleLoop γ) = 1) :
    FundamentalGroup.KillsLoop φ γ := by
  intro g hg
  obtain ⟨q, hq⟩ := hg
  have hs : τ.toFun q * τ.toFun q.symm = 1 := by
    rw [← τ.map_trans, τ.map_homotopic ⟨(Path.Homotopy.reflTransSymm q).symm⟩, τ.map_refl]
  have key := hτ (q.trans ((FundamentalGroup.circleLoop γ).trans q.symm))
    (by rw [τ.map_trans, τ.map_trans, h, one_mul, hs])
  refine (congrArg φ ?_).trans key
  apply (FundamentalGroup.fundamentalGroupMulEquivOfPath q).injective
  rw [hq]
  show Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop γ) =
    (Path.Homotopic.Quotient.mk q).symm.trans
      (((Path.Homotopic.Quotient.mk q).trans ((Path.Homotopic.Quotient.mk
        (FundamentalGroup.circleLoop γ)).trans (Path.Homotopic.Quotient.mk q).symm)).trans
          (Path.Homotopic.Quotient.mk q))
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

open Classical in
/-- The value of a transport on the straight path between two points, `1` if it leaves the set. -/
def segmentValue (τ : PathTransport X G) (p q : E3) : G :=
  if h : segment ℝ p q ⊆ X then
    τ.toFun (x := ⟨p, h (left_mem_segment ℝ p q)⟩) (y := ⟨q, h (right_mem_segment ℝ p q)⟩)
      { toFun := fun t => ⟨Path.segment p q t, h (Path.range_segment p q ▸ mem_range_self t)⟩
        continuous_toFun := (Path.segment p q).continuous.subtype_mk _
        source' := Subtype.ext (Path.segment p q).source
        target' := Subtype.ext (Path.segment p q).target }
  else 1

/-- Every path inside a straight segment of the set has the value of the segment. -/
theorem transport_eq_segmentValue (τ : PathTransport X G) {a c : X} (γ : Path a c) {p q : E3}
    (hp : (a : E3) = p) (hq : (c : E3) = q) (h : segment ℝ p q ⊆ X)
    (hγ : ∀ t, (γ t : E3) ∈ segment ℝ p q) : τ.toFun γ = segmentValue τ p q := by
  subst hp hq
  rw [segmentValue, dif_pos h]
  refine τ.map_homotopic (Path.homotopic_of_segment_subset _ _ fun t => ?_)
  exact ((convex_segment _ _).segment_subset (hγ t)
    (Path.range_segment (a : E3) c ▸ mem_range_self t)).trans h

/-- The value of the reversed segment is the inverse. -/
theorem segmentValue_swap (τ : PathTransport X G) {p q : E3} (h : segment ℝ p q ⊆ X) :
    segmentValue τ q p = (segmentValue τ p q)⁻¹ := by
  let γ : Path (⟨p, h (left_mem_segment ℝ p q)⟩ : X) ⟨q, h (right_mem_segment ℝ p q)⟩ :=
    { toFun := fun t => ⟨Path.segment p q t, h (Path.range_segment p q ▸ mem_range_self t)⟩
      continuous_toFun := (Path.segment p q).continuous.subtype_mk _
      source' := Subtype.ext (Path.segment p q).source
      target' := Subtype.ext (Path.segment p q).target }
  have hmem : ∀ t, (γ t : E3) ∈ segment ℝ p q := fun t =>
    Path.range_segment p q ▸ mem_range_self t
  rw [← transport_eq_segmentValue τ γ rfl rfl h hmem,
    ← transport_eq_segmentValue τ γ.symm rfl rfl (segment_symm ℝ p q ▸ h)
      (fun t => segment_symm ℝ p q ▸ hmem _),
    eq_inv_iff_mul_eq_one, ← τ.map_trans,
    τ.map_homotopic ⟨(Path.Homotopy.reflSymmTrans γ).symm⟩, τ.map_refl]

/-- A segment cut at one of its points. -/
theorem segmentValue_mul (τ : PathTransport X G) {p q r : E3} (hr : r ∈ segment ℝ p q)
    (h : segment ℝ p q ⊆ X) :
    segmentValue τ p r * segmentValue τ r q = segmentValue τ p q := by
  have h₁ : segment ℝ p r ⊆ segment ℝ p q :=
    (convex_segment p q).segment_subset (left_mem_segment ℝ p q) hr
  have h₂ : segment ℝ r q ⊆ segment ℝ p q :=
    (convex_segment p q).segment_subset hr (right_mem_segment ℝ p q)
  let α : Path (⟨p, h (left_mem_segment ℝ p q)⟩ : X) ⟨r, h hr⟩ :=
    { toFun := fun t => ⟨Path.segment p r t, h (h₁ (Path.range_segment p r ▸ mem_range_self t))⟩
      continuous_toFun := (Path.segment p r).continuous.subtype_mk _
      source' := Subtype.ext (Path.segment p r).source
      target' := Subtype.ext (Path.segment p r).target }
  let β : Path (⟨r, h hr⟩ : X) ⟨q, h (right_mem_segment ℝ p q)⟩ :=
    { toFun := fun t => ⟨Path.segment r q t, h (h₂ (Path.range_segment r q ▸ mem_range_self t))⟩
      continuous_toFun := (Path.segment r q).continuous.subtype_mk _
      source' := Subtype.ext (Path.segment r q).source
      target' := Subtype.ext (Path.segment r q).target }
  have hα : ∀ t, (α t : E3) ∈ segment ℝ p r := fun t =>
    Path.range_segment p r ▸ mem_range_self t
  have hβ : ∀ t, (β t : E3) ∈ segment ℝ r q := fun t =>
    Path.range_segment r q ▸ mem_range_self t
  rw [← transport_eq_segmentValue τ α rfl rfl (h₁.trans h) hα,
    ← transport_eq_segmentValue τ β rfl rfl (h₂.trans h) hβ, ← τ.map_trans]
  refine transport_eq_segmentValue τ _ rfl rfl h fun t => ?_
  rw [Path.trans_apply]
  split_ifs
  exacts [h₁ (hα _), h₂ (hβ _)]

/-- A point with the second and third coordinate of the ends of a level segment lies on it. -/
theorem mem_segment_x {a b c d : ℝ} {p : E3} (h₁ : p 1 = c) (h₂ : p 2 = d)
    (h₀ : p 0 ∈ uIcc a b) : p ∈ segment ℝ (!₂[a, c, d] : E3) !₂[b, c, d] := by
  rw [← segment_eq_uIcc] at h₀
  obtain ⟨u, v, hu, hv, huv, he⟩ := h₀
  refine ⟨u, v, hu, hv, huv, ?_⟩
  ext i
  fin_cases i
  · simpa using he
  · simpa [h₁, ← add_mul] using (congrArg (· * c) huv)
  · simpa [h₂, ← add_mul] using (congrArg (· * d) huv)

/-- A point with the first and second coordinate of the ends of an upright segment lies on it. -/
theorem mem_segment_z {a b c d : ℝ} {p : E3} (h₀ : p 0 = c) (h₁ : p 1 = d)
    (h₂ : p 2 ∈ uIcc a b) : p ∈ segment ℝ (!₂[c, d, a] : E3) !₂[c, d, b] := by
  rw [← segment_eq_uIcc] at h₂
  obtain ⟨u, v, hu, hv, huv, he⟩ := h₂
  refine ⟨u, v, hu, hv, huv, ?_⟩
  ext i
  fin_cases i
  · simpa [h₀, ← add_mul] using (congrArg (· * c) huv)
  · simpa [h₁, ← add_mul] using (congrArg (· * d) huv)
  · simpa using he

/-- The coordinates of a point of a level segment. -/
theorem coord_of_mem_segment_x {a b c d : ℝ} {p : E3}
    (hp : p ∈ segment ℝ (!₂[a, c, d] : E3) !₂[b, c, d]) :
    p 1 = c ∧ p 2 = d ∧ p 0 ∈ uIcc a b := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hp
  rw [← segment_eq_uIcc]
  exact ⟨by simp [← add_mul, huv], by simp [← add_mul, huv], u, v, hu, hv, huv, by simp⟩

/-- The coordinates of a point of an upright segment. -/
theorem coord_of_mem_segment_z {a b c d : ℝ} {p : E3}
    (hp : p ∈ segment ℝ (!₂[c, d, a] : E3) !₂[c, d, b]) :
    p 0 = c ∧ p 1 = d ∧ p 2 ∈ uIcc a b := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hp
  rw [← segment_eq_uIcc]
  exact ⟨by simp [← add_mul, huv], by simp [← add_mul, huv], u, v, hu, hv, huv, by simp⟩

/-- **The value of a transport on a rectangle loop** is that of its four sides. -/
theorem transport_rectLoopIn (τ : PathTransport X G) (h : rectBoundary x₀ x₁ y z₀ z₁ ⊆ X) :
    τ.toFun (FundamentalGroup.circleLoop (rectLoopIn h)) =
      segmentValue τ !₂[x₀, y, z₀] !₂[x₁, y, z₀] * segmentValue τ !₂[x₁, y, z₀] !₂[x₁, y, z₁] *
      (segmentValue τ !₂[x₁, y, z₁] !₂[x₀, y, z₁] *
        segmentValue τ !₂[x₀, y, z₁] !₂[x₀, y, z₀]) := by
  set γ := rectLoopIn h
  let E : ℝ → X := fun θ => γ (Circle.exp θ)
  let P : ∀ a : ℝ, Path (E a) (E (a + π / 2)) := fun a =>
    { toFun := fun t => E (a + π / 2 * (t : ℝ))
      continuous_toFun := γ.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
      source' := by simp
      target' := by simp }
  have hπ := Real.pi_pos
  -- the four quarters, one after another
  have hloop : ∀ (Q₁ : Path (E 0) (E (π / 2))) (Q₂ : Path (E (π / 2)) (E π))
      (Q₃ : Path (E π) (E (π + π / 2))) (Q₄ : Path (E (π + π / 2)) (E (2 * π))),
      (∀ t : I, Q₁ t = E (π / 2 * t)) → (∀ t : I, Q₂ t = E (π / 2 + π / 2 * t)) →
      (∀ t : I, Q₃ t = E (π + π / 2 * t)) → (∀ t : I, Q₄ t = E (π + π / 2 + π / 2 * t)) →
      τ.toFun (FundamentalGroup.circleLoop γ) =
        τ.toFun Q₁ * τ.toFun Q₂ * (τ.toFun Q₃ * τ.toFun Q₄) := by
    intro Q₁ Q₂ Q₃ Q₄ e₁ e₂ e₃ e₄
    rw [← τ.map_trans, ← τ.map_trans, ← τ.map_trans]
    refine τ.toFun_congr _ _ fun t => ?_
    show E (2 * π * t) = _
    simp only [Path.trans_apply]
    split_ifs
    · rw [e₁]; congr 1; push_cast; ring
    · rw [e₂]; congr 1; push_cast; ring
    · rw [e₃]; congr 1; push_cast; ring
    · rw [e₄]; congr 1; push_cast; ring
  rw [hloop (P 0 |>.cast rfl (by simp)) ((P (π / 2)).cast rfl (by rw [add_halves]))
    (P π) ((P (π + π / 2)).cast rfl (by congr 1; ring)) (fun t => by simp [P]) (fun t => rfl)
    (fun t => rfl) fun t => rfl]
  have hcoe : ∀ θ, (E θ : E3) = rectPoint x₀ x₁ y z₀ z₁ (Circle.exp θ) := fun θ => rfl
  have hre : ∀ θ, ((Circle.exp θ : Circle) : ℂ).re = Real.cos θ := fun θ => by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ∀ θ, ((Circle.exp θ : Circle) : ℂ).im = Real.sin θ := fun θ => by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hθ : ∀ t : I, 0 ≤ Real.cos (π / 2 * t) ∧ 0 ≤ Real.sin (π / 2 * t) := fun t => by
    have : π / 2 * (t : ℝ) ≤ π / 2 := mul_le_of_le_one_right (by positivity) t.2.2
    have : 0 ≤ π / 2 * (t : ℝ) := mul_nonneg (by positivity) t.2.1
    exact ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩,
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩
  have hpt : ∀ θ, (E θ : E3) ∈ rectBoundary x₀ x₁ y z₀ z₁ := fun θ =>
    rectPoint_mem (Circle.coe_ne_zero _)
  have hcorner : ((E 0 : X) : E3) = !₂[x₀, y, z₀] ∧ ((E (π / 2) : X) : E3) = !₂[x₁, y, z₀] ∧
      ((E π : X) : E3) = !₂[x₁, y, z₁] ∧ ((E (π + π / 2) : X) : E3) = !₂[x₀, y, z₁] ∧
      ((E (2 * π) : X) : E3) = !₂[x₀, y, z₀] := by
    have hc : Real.cos (π + π / 2) = 0 := by rw [Real.cos_add]; simp
    have hs : Real.sin (π + π / 2) = -1 := by rw [Real.sin_add]; simp
    simp only [hcoe, rectPoint, hre, him, hc, hs, Real.cos_zero, Real.sin_zero,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi, Real.cos_two_pi,
      Real.sin_two_pi]
    norm_num
    and_intros <;> ring
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := hcorner
  congr 1 <;> [congr 1; congr 1]
  · refine transport_eq_segmentValue τ _ c₀ c₁ (fun p hp => ?_) fun t => ?_
    · obtain ⟨e₁, e₂, e₀⟩ := coord_of_mem_segment_x hp
      exact h ⟨e₁, e₀, e₂ ▸ left_mem_uIcc, Or.inr (Or.inr (Or.inl e₂))⟩
    · obtain ⟨e₁, e₀, -, -⟩ := hpt (0 + π / 2 * t)
      refine mem_segment_x e₁ ?_ e₀
      exact rectPoint_two_eq_lower (Circle.coe_ne_zero _) (by rw [hre, zero_add]; exact (hθ t).1)
        (by rw [him, zero_add]; exact (hθ t).2)
  · refine transport_eq_segmentValue τ _ c₁ c₂ (fun p hp => ?_) fun t => ?_
    · obtain ⟨e₀, e₁, e₂⟩ := coord_of_mem_segment_z hp
      exact h ⟨e₁, e₀ ▸ right_mem_uIcc, e₂, Or.inr (Or.inl e₀)⟩
    · obtain ⟨e₁, -, e₂, -⟩ := hpt (π / 2 + π / 2 * t)
      refine mem_segment_z ?_ e₁ e₂
      refine rectPoint_zero_eq_right (Circle.coe_ne_zero _) ?_ ?_
      · rw [hre, add_comm, Real.cos_add_pi_div_two, neg_nonpos]
        exact (hθ t).2
      · rw [him, add_comm, Real.sin_add_pi_div_two]
        exact (hθ t).1
  · refine transport_eq_segmentValue τ _ c₂ c₃ (fun p hp => ?_) fun t => ?_
    · obtain ⟨e₁, e₂, e₀⟩ := coord_of_mem_segment_x hp
      exact h ⟨e₁, uIcc_comm x₁ x₀ ▸ e₀, e₂ ▸ right_mem_uIcc, Or.inr (Or.inr (Or.inr e₂))⟩
    · obtain ⟨e₁, e₀, -, -⟩ := hpt (π + π / 2 * t)
      refine mem_segment_x e₁ ?_ (uIcc_comm x₀ x₁ ▸ e₀)
      refine rectPoint_two_eq_upper (Circle.coe_ne_zero _) ?_ ?_
      · rw [hre, add_comm, Real.cos_add_pi, neg_nonpos]
        exact (hθ t).1
      · rw [him, add_comm, Real.sin_add_pi, neg_nonpos]
        exact (hθ t).2
  · refine transport_eq_segmentValue τ _ c₃ c₄ (fun p hp => ?_) fun t => ?_
    · obtain ⟨e₀, e₁, e₂⟩ := coord_of_mem_segment_z hp
      exact h ⟨e₁, e₀ ▸ left_mem_uIcc, uIcc_comm z₁ z₀ ▸ e₂, Or.inl e₀⟩
    · obtain ⟨e₁, -, e₂, -⟩ := hpt (π + π / 2 + π / 2 * t)
      refine mem_segment_z ?_ e₁ (uIcc_comm z₀ z₁ ▸ e₂)
      have he : π + π / 2 + π / 2 * (t : ℝ) = π / 2 * t + π / 2 + π := by ring
      refine rectPoint_zero_eq_left (Circle.coe_ne_zero _) ?_ ?_
      · rw [hre, he, Real.cos_add_pi, Real.cos_add_pi_div_two, neg_neg]
        exact (hθ t).2
      · rw [him, he, Real.sin_add_pi, Real.sin_add_pi_div_two, neg_nonpos]
        exact (hθ t).1

/-- **Cutting a rectangle by an upright line**: a transport takes on the whole loop the product
of its value on the right half, conjugated by that on the lower side up to the cut, and its
value on the left half. -/
theorem transport_rectLoopIn_cut (τ : PathTransport X G) {m : ℝ} (hm : m ∈ uIcc x₀ x₁)
    (h : rectBoundary x₀ x₁ y z₀ z₁ ⊆ X) (hl : rectBoundary x₀ m y z₀ z₁ ⊆ X)
    (hr : rectBoundary m x₁ y z₀ z₁ ⊆ X) :
    τ.toFun (FundamentalGroup.circleLoop (rectLoopIn h)) =
      segmentValue τ !₂[x₀, y, z₀] !₂[m, y, z₀] *
        τ.toFun (FundamentalGroup.circleLoop (rectLoopIn hr)) *
          (segmentValue τ !₂[x₀, y, z₀] !₂[m, y, z₀])⁻¹ *
        τ.toFun (FundamentalGroup.circleLoop (rectLoopIn hl)) := by
  have hbottom : segmentValue τ !₂[x₀, y, z₀] !₂[m, y, z₀] *
      segmentValue τ !₂[m, y, z₀] !₂[x₁, y, z₀] =
        segmentValue τ !₂[x₀, y, z₀] !₂[x₁, y, z₀] := by
    refine segmentValue_mul τ (mem_segment_x (by simp) (by simp) (by simpa using hm)) fun p hp => ?_
    obtain ⟨e₁, e₂, e₀⟩ := coord_of_mem_segment_x hp
    exact h ⟨e₁, e₀, e₂ ▸ left_mem_uIcc, Or.inr (Or.inr (Or.inl e₂))⟩
  have htop : segmentValue τ !₂[x₁, y, z₁] !₂[m, y, z₁] *
      segmentValue τ !₂[m, y, z₁] !₂[x₀, y, z₁] =
        segmentValue τ !₂[x₁, y, z₁] !₂[x₀, y, z₁] := by
    refine segmentValue_mul τ (mem_segment_x (by simp) (by simp)
      (by simpa [uIcc_comm x₁ x₀] using hm)) fun p hp => ?_
    obtain ⟨e₁, e₂, e₀⟩ := coord_of_mem_segment_x hp
    exact h ⟨e₁, uIcc_comm x₁ x₀ ▸ e₀, e₂ ▸ right_mem_uIcc, Or.inr (Or.inr (Or.inr e₂))⟩
  have hmid : segmentValue τ !₂[m, y, z₁] !₂[m, y, z₀] =
      (segmentValue τ !₂[m, y, z₀] !₂[m, y, z₁])⁻¹ := by
    refine segmentValue_swap τ fun p hp => ?_
    obtain ⟨e₀, e₁, e₂⟩ := coord_of_mem_segment_z hp
    exact hr ⟨e₁, e₀ ▸ left_mem_uIcc, e₂, Or.inl e₀⟩
  rw [transport_rectLoopIn τ h, transport_rectLoopIn τ hl, transport_rectLoopIn τ hr, ← hbottom,
    ← htop, hmid]
  group

/-- If the right half is killed, the whole loop is killed exactly when the left half is. -/
theorem killsLoop_rectLoopIn_iff_left {m : ℝ} (hm : m ∈ uIcc x₀ x₁)
    (h : rectBoundary x₀ x₁ y z₀ z₁ ⊆ X) (hl : rectBoundary x₀ m y z₀ z₁ ⊆ X)
    (hr : rectBoundary m x₁ y z₀ z₁ ⊆ X)
    (hk : FundamentalGroup.KillsLoop φ (rectLoopIn hr)) :
    FundamentalGroup.KillsLoop φ (rectLoopIn h) ↔
      FundamentalGroup.KillsLoop φ (rectLoopIn hl) := by
  obtain ⟨τ, hτ₁, hτ₂⟩ := FundamentalGroup.exists_pathTransport_killsLoop φ
  have hc := transport_rectLoopIn_cut τ hm h hl hr
  rw [hτ₁ _ hk, mul_one, mul_inv_cancel, one_mul] at hc
  exact ⟨fun h' => killsLoop_of_transport hτ₂ (hc ▸ hτ₁ _ h'),
    fun h' => killsLoop_of_transport hτ₂ (hc.trans (hτ₁ _ h'))⟩

end FarFloer.HaydenSundberg

end
