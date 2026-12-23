/-
A class of discs spliced with a class of rectangles at each of the four vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSplice

/-!
# Discs at the vertices of a rectangle

A class of discs that ends at one of the first three vertices of a rectangle, or begins at the
last, gives with it a class of rectangles.  At the first and last vertices the class is read in
any coordinate with the heights `l < m` of the left vertices; at the second and third in a
coordinate in which this vertex is `-1`; and with any neck that leaves the other vertices alone.

## Main results

* `FloerAnalysis.spliceRectangleFirst`, `FloerAnalysis.spliceRectangleSecond`,
  `FloerAnalysis.spliceRectangleThird`, `FloerAnalysis.spliceRectangleLast`, each with `…_eq`.
-/

noncomputable section

open Complex Metric Set HeegaardFloer
open scoped unitInterval

namespace FloerAnalysis

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X}
  {x x' y y' z z' v v' nd : X} {α α' b l m n : ℝ} {f g f' g' : ShiftProfile}
  {B₁ B₂ : closedBall (0 : ℂ) 1 → Set X} {f₁ f₂ : C(closedBall (0 : ℂ) 1, X)}

/-- The class of two maps spliced to a rectangle. -/
def Pinch.Fits.classOf {P : Pinch} (hP : P.Fits B₁ B₂ (rectangleBoundary l m Ta Tb Tc Td x y z v) nd)
    (h : -1 < l ∧ l < m ∧ m < 1) (h₁ : BoundaryIn B₁ f₁) (h₂ : BoundaryIn B₂ f₂) :
    RectangleClass Ta Tb Tc Td x y z v :=
  rectangleClassAt h _
    (Pinch.boundaryIn_splice (h := hP.eq_node h₁ h₂) h₁ h₂ hP.lower hP.upper)

/-- An incoming neck whose polygon length vanishes from `b` on lies below `b`. -/
theorem IsIncomingNeck.lt_of_eq_zero (h : IsIncomingNeck α f g)
    (hb : ∀ t ∈ Icc b 1, g.toFun t = 0) : α < b := by
  obtain ⟨hα1, hα0⟩ := h.mem_Ioo
  by_contra hc
  have := h.snd_eq α ⟨hα1.le, le_rfl⟩
  linarith [hb α ⟨not_lt.1 hc, by linarith⟩]

/-- An outgoing neck whose polygon length vanishes up to `b` lies above `b`. -/
theorem IsOutgoingNeck.lt_of_eq_zero (h : IsOutgoingNeck α f g)
    (hb : ∀ t ∈ Icc (-1) b, f.toFun t = 0) : b < α := by
  obtain ⟨hα0, hα1⟩ := h.mem_Ioo
  by_contra hc
  have := h.fst_eq α ⟨le_rfl, hα1.le⟩
  linarith [hb α ⟨by linarith, not_lt.1 hc⟩]

/-- Any two incoming necks that leave the heights from `b` on alone give one class. -/
theorem IsIncomingNeck.rectangleClassOf_eq (r r' : Circle) (hlm : -1 < l ∧ l < m ∧ m < 1)
    (hfit : ∀ {α : ℝ} {f g : ShiftProfile} (h : IsIncomingNeck α f g),
      (∀ t ∈ Icc b 1, g.toFun t = 0) →
        (h.pinch r r').Fits B₁ B₂ (rectangleBoundary l m Ta Tb Tc Td x y z v) nd)
    (h : IsIncomingNeck α f g) (hg0 : ∀ t ∈ Icc b 1, g.toFun t = 0)
    (h' : IsIncomingNeck α' f' g') (hg0' : ∀ t ∈ Icc b 1, g'.toFun t = 0)
    (h₁ : BoundaryIn B₁ f₁) (h₂ : BoundaryIn B₂ f₂) :
    (hfit h hg0).classOf hlm h₁ h₂ = (hfit h' hg0').classOf hlm h₁ h₂ := by
  have step : ∀ {α α' : ℝ} {f g f' g' : ShiftProfile} (h : IsIncomingNeck α f g)
      (hz : ∀ t ∈ Icc b 1, g.toFun t = 0) (h' : IsIncomingNeck α' f' g')
      (hz' : ∀ t ∈ Icc b 1, g'.toFun t = 0) (_ : IsIncomingNeck (min α α') f g)
      (_ : IsIncomingNeck (min α α') f' g') (_ : ∀ t ∈ Icc (-1) (max α α'), g.toFun t = 1)
      (_ : ∀ t ∈ Icc (-1) (max α α'), g'.toFun t = 1),
      (hfit h hz).classOf hlm h₁ h₂ = (hfit h' hz').classOf hlm h₁ h₂ := by
    intro α α' f g f' g' h hz h' hz' hl hl' hg hg'
    exact rectangleClassAt_shiftPinch r 1 r' hl.fst_eq hg hl'.fst_eq hg' h₁ h₂
      (.const I l) (.const I m) (fun _ => hlm)
      (fun s _ _ => hfit (hl.mix hl' hg hg' s) fun t ht => by
        simp only [ShiftProfile.mix, ContinuousMap.coe_mk, hz t ht, hz' t ht]
        ring)
      h.fst_eq h.snd_eq h'.fst_eq h'.snd_eq ((hfit h hz).eq_node h₁ h₂) _ _
  have hm : -1 < min α α' := lt_min h.mem_Ioo.1 h'.mem_Ioo.1
  have hM : max α α' < min b 0 :=
    lt_min (max_lt (h.lt_of_eq_zero hg0) (h'.lt_of_eq_zero hg0'))
      (max_lt h.mem_Ioo.2 h'.mem_Ioo.2)
  set f₂' := ShiftProfile.rampDown (-1) (min α α') hm le_rfl
  set g₂' := ShiftProfile.rampUp (max α α') (min b 0) hM ((min_le_right _ _).trans zero_le_one)
  have hn : ∀ β ∈ Icc (min α α') (max α α'), IsIncomingNeck β f₂' g₂' := fun β hβ =>
    ⟨fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.2 (hβ.1.trans ht.1),
      fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.1 (ht.2.trans hβ.2),
      fun t => (ShiftProfile.rampUp_apply _ _ _ _ t).1,
      fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 ((min_le_right _ _).trans ht.1)⟩
  have hz₂ : ∀ t ∈ Icc b 1, g₂'.toFun t = 0 := fun t ht =>
    (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 ((min_le_left _ _).trans ht.1)
  have hg₂ : ∀ t ∈ Icc (-1) (max α α'), g₂'.toFun t = 1 :=
    fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.1 ht.2
  have hα := hn α ⟨min_le_left _ _, le_max_left _ _⟩
  have hα' := hn α' ⟨min_le_right _ _, le_max_right _ _⟩
  refine ((step h hg0 hα hz₂ (by rwa [min_self]) (by rwa [min_self]) ?_ ?_).trans
    (step hα hz₂ hα' hz₂ (hn _ ⟨le_rfl, min_le_max⟩) (hn _ ⟨le_rfl, min_le_max⟩) hg₂ hg₂)).trans
    (step hα' hz₂ h' hg0' (by rwa [min_self]) (by rwa [min_self]) ?_ ?_)
  · rw [max_self]; exact h.snd_eq
  · rw [max_self]; exact hα.snd_eq
  · rw [max_self]; exact hα'.snd_eq
  · rw [max_self]; exact h'.snd_eq

/-- Any two outgoing necks that leave the heights up to `b` alone give one class. -/
theorem IsOutgoingNeck.rectangleClassOf_eq (hlm : -1 < l ∧ l < m ∧ m < 1)
    (hfit : ∀ {α : ℝ} {f g : ShiftProfile} (h : IsOutgoingNeck α f g),
      (∀ t ∈ Icc (-1) b, f.toFun t = 0) →
        h.pinch.Fits B₁ B₂ (rectangleBoundary l m Ta Tb Tc Td x y z v) nd)
    (h : IsOutgoingNeck α f g) (hf0 : ∀ t ∈ Icc (-1) b, f.toFun t = 0)
    (h' : IsOutgoingNeck α' f' g') (hf0' : ∀ t ∈ Icc (-1) b, f'.toFun t = 0)
    (h₁ : BoundaryIn B₁ f₁) (h₂ : BoundaryIn B₂ f₂) :
    (hfit h hf0).classOf hlm h₁ h₂ = (hfit h' hf0').classOf hlm h₁ h₂ := by
  have step : ∀ {α α' : ℝ} {f g f' g' : ShiftProfile} (h : IsOutgoingNeck α f g)
      (hz : ∀ t ∈ Icc (-1) b, f.toFun t = 0) (h' : IsOutgoingNeck α' f' g')
      (hz' : ∀ t ∈ Icc (-1) b, f'.toFun t = 0) (_ : IsOutgoingNeck (max α α') f g)
      (_ : IsOutgoingNeck (max α α') f' g') (_ : ∀ t ∈ Icc (min α α') 1, f.toFun t = -1)
      (_ : ∀ t ∈ Icc (min α α') 1, f'.toFun t = -1),
      (hfit h hz).classOf hlm h₁ h₂ = (hfit h' hz').classOf hlm h₁ h₂ := by
    intro α α' f g f' g' h hz h' hz' hl hl' hf hf'
    exact rectangleClassAt_shiftPinch 1 1 1 hf hl.snd_eq hf' hl'.snd_eq h₁ h₂
      (.const I l) (.const I m) (fun _ => hlm)
      (fun s _ _ => hfit (hl.mix hl' hf hf' s) fun t ht => by
        simp only [ShiftProfile.mix, ContinuousMap.coe_mk, hz t ht, hz' t ht]
        ring)
      h.fst_eq h.snd_eq h'.fst_eq h'.snd_eq ((hfit h hz).eq_node h₁ h₂) _ _
  have hm : max b 0 < min α α' :=
    lt_min (max_lt (h.lt_of_eq_zero hf0) h.mem_Ioo.1) (max_lt (h'.lt_of_eq_zero hf0') h'.mem_Ioo.1)
  have hM : max α α' < 1 := max_lt h.mem_Ioo.2 h'.mem_Ioo.2
  set f₂' := ShiftProfile.rampDown (max b 0) (min α α') hm
    (le_trans (by norm_num) (le_max_right b 0))
  set g₂' := ShiftProfile.rampUp (max α α') 1 hM le_rfl
  have hn : ∀ β ∈ Icc (min α α') (max α α'), IsOutgoingNeck β f₂' g₂' := fun β hβ =>
    ⟨fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.2 (hβ.1.trans ht.1),
      fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.1 (ht.2.trans hβ.2),
      fun t => (ShiftProfile.rampDown_apply _ _ _ _ t).1,
      fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.1 (ht.2.trans (le_max_right _ _))⟩
  have hz₂ : ∀ t ∈ Icc (-1) b, f₂'.toFun t = 0 := fun t ht =>
    (ShiftProfile.rampDown_apply _ _ _ _ t).2.1 (ht.2.trans (le_max_left _ _))
  have hf₂ : ∀ t ∈ Icc (min α α') 1, f₂'.toFun t = -1 :=
    fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.2 ht.1
  have hα := hn α ⟨min_le_left _ _, le_max_left _ _⟩
  have hα' := hn α' ⟨min_le_right _ _, le_max_right _ _⟩
  refine ((step h hf0 hα hz₂ (by rwa [max_self]) (by rwa [max_self]) ?_ ?_).trans
    (step hα hz₂ hα' hz₂ (hn _ ⟨min_le_max, le_rfl⟩) (hn _ ⟨min_le_max, le_rfl⟩) hf₂ hf₂)).trans
    (step hα' hz₂ h' hf0' (by rwa [max_self]) (by rwa [max_self]) ?_ ?_)
  · rw [min_self]; exact h.fst_eq
  · rw [min_self]; exact hα.fst_eq
  · rw [min_self]; exact hα'.fst_eq
  · rw [min_self]; exact h'.fst_eq

/-- An incoming neck that leaves alone the heights from `b` on. -/
theorem exists_isIncomingNeck_below (hb : -1 < b) :
    ∃ (α : ℝ) (f g : ShiftProfile), IsIncomingNeck α f g ∧ ∀ t ∈ Icc b 1, g.toFun t = 0 := by
  have hc : -1 < min b 0 := lt_min hb (by norm_num)
  have h1 : -1 < (-1 + min b 0) / 2 := by linarith
  have h2 : (-1 + min b 0) / 2 < min b 0 := by linarith
  exact ⟨_, _, _, isIncomingNeck_ramp le_rfl h1 h2 (min_le_right _ _), fun t ht =>
    (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 ((min_le_left _ _).trans ht.1)⟩

/-- An outgoing neck that leaves alone the heights up to `b`. -/
theorem exists_isOutgoingNeck_above (hb : b < 1) :
    ∃ (α : ℝ) (f g : ShiftProfile), IsOutgoingNeck α f g ∧ ∀ t ∈ Icc (-1) b, f.toFun t = 0 := by
  have hc : max b 0 < 1 := max_lt hb zero_lt_one
  have h1 : max b 0 < (max b 0 + 1) / 2 := by linarith
  have h2 : (max b 0 + 1) / 2 < 1 := by linarith
  exact ⟨_, _, _, isOutgoingNeck_ramp (le_max_right _ _) h1 h2 le_rfl, fun t ht =>
    (ShiftProfile.rampDown_apply _ _ _ _ t).2.1 (ht.2.trans (le_max_left _ _))⟩

/-- The classes of rectangles at the heights `l` and `m` given by the classes at the standard
ones. -/
def RectangleClass.readAt (h : -1 < l ∧ l < m ∧ m < 1) :
    RectangleClass Ta Tb Tc Td x y z v →
      Quot fun a b : {f : C(closedBall (0 : ℂ) 1, X) //
          BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v) f} =>
        ContinuousMap.HomotopicWith a.1 b.1
          (BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v)) :=
  Quot.map
    (fun a => ⟨a.1.comp (exists_isRectangleMap h standardHeights).choose,
      (exists_isRectangleMap h standardHeights).choose_spec.boundaryIn_comp a.2⟩)
    fun a b hab => by
      obtain ⟨H⟩ := hab
      exact ⟨{ toFun := fun c => H (c.1, (exists_isRectangleMap h standardHeights).choose c.2)
               map_zero_left := fun ζ => H.apply_zero _
               map_one_left := fun ζ => H.apply_one _
               prop' := fun s => (exists_isRectangleMap h standardHeights).choose_spec
                 |>.boundaryIn_comp (H.prop' s) }⟩

/-- A standard neck for the first vertex. -/
theorem isIncomingNeck_rectangle : IsIncomingNeck (-3 / 4)
    (.rampDown (-1) (-3 / 4) (by norm_num) le_rfl)
    (.rampUp (-3 / 4) (-1 / 2) (by norm_num) (by norm_num)) :=
  isIncomingNeck_ramp le_rfl (by norm_num) (by norm_num) (by norm_num)

/-- A standard neck for the last vertex. -/
theorem isOutgoingNeck_rectangle : IsOutgoingNeck (3 / 4)
    (.rampDown (1 / 2) (3 / 4) (by norm_num) (by norm_num))
    (.rampUp (3 / 4) 1 (by norm_num) le_rfl) :=
  isOutgoingNeck_ramp (by norm_num) (by norm_num) (by norm_num) le_rfl

/-- A standard neck for the second and third vertices. -/
theorem isIncomingNeck_side : IsIncomingNeck (-9 / 10)
    (.rampDown (-1) (-9 / 10) (by norm_num) le_rfl)
    (.rampUp (-9 / 10) (-4 / 5) (by norm_num) (by norm_num)) :=
  isIncomingNeck_ramp le_rfl (by norm_num) (by norm_num) (by norm_num)

/-- A class of discs from `x` to `x'` spliced with a class of rectangles at their first vertex. -/
def spliceRectangleFirst (φ : WhitneyClass Ta Tb x x')
    (R : RectangleClass Ta Tb Tc Td x' y z v) : RectangleClass Ta Tb Tc Td x y z v :=
  (isIncomingNeck_rectangle.fits_rectangle_first (l := -1 / 2) (m := 1 / 2) (by norm_num)
    fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 ht.1).rectangleClass standardHeights
    (fun _ => boundaryIn_discBoundary.symm) (fun _ => Iff.rfl) φ R

/-- A class of rectangles spliced at their last vertex with a class of discs from `v'` to `v`. -/
def spliceRectangleLast (R : RectangleClass Ta Tb Tc Td x y z v')
    (φ : WhitneyClass Ta Td v' v) : RectangleClass Ta Tb Tc Td x y z v :=
  (isOutgoingNeck_rectangle.fits_rectangle_last (l := -1 / 2) (m := 1 / 2) (by norm_num)
    fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.1 ht.2).rectangleClass standardHeights
    (fun _ => Iff.rfl) (fun _ => boundaryIn_discBoundary.symm) R φ

/-- A class of discs from `y` to `y'` spliced with a class of rectangles at their second vertex. -/
def spliceRectangleSecond (φ : WhitneyClass Tb Tc y y')
    (R : RectangleClass Ta Tb Tc Td x y' z v) : RectangleClass Ta Tb Tc Td x y z v :=
  (isIncomingNeck_side.fits_rectangle_second (n := 4 / 5) (m := 3 / 5) (by norm_num)
    (by norm_num) (by norm_num)
    fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 (by linarith [ht.1])).rectangleClass
    (l := 0) (m := 3 / 5) (by norm_num) (fun _ => boundaryIn_discBoundary.symm) (fun _ => Iff.rfl) φ
    (R.readAt (by norm_num))

/-- A class of discs from `z` to `z'` spliced with a class of rectangles at their third vertex. -/
def spliceRectangleThird (φ : WhitneyClass Tc Td z z')
    (R : RectangleClass Ta Tb Tc Td x y z' v) : RectangleClass Ta Tb Tc Td x y z v :=
  (isIncomingNeck_side.fits_rectangle_third (n := 4 / 5) (m := 3 / 5) (by norm_num)
    (by norm_num) (by norm_num)
    fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 (by linarith [ht.1])).rectangleClass
    (l := -(3 / 5)) (m := 0) (by norm_num) (fun _ => boundaryIn_discBoundary.symm) (fun _ => Iff.rfl)
    φ (R.readAt (by norm_num))

/-- The splice at the first vertex is read at any heights and with any neck below them. -/
theorem spliceRectangleFirst_eq (h : IsIncomingNeck α f g) (hlm : -1 < l ∧ l < m ∧ m < 1)
    (hl : ∀ t ∈ Icc l 1, g.toFun t = 0) (h₁ : IsWhitneyDisk Ta Tb x x' f₁)
    (h₂ : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x' y z v) f₂) :
    spliceRectangleFirst (Quot.mk _ ⟨f₁, h₁⟩) (rectangleClassAt hlm f₂ h₂) =
      (h.fits_rectangle_first hlm.2.1.le hl).classOf hlm (boundaryIn_discBoundary.2 h₁) h₂ := by
  have b₁ := boundaryIn_discBoundary.2 h₁
  obtain ⟨β, p, q, hn, hz⟩ :=
    exists_isIncomingNeck_below (b := min l (-1 / 2)) (lt_min hlm.1 (by norm_num))
  have hzl : ∀ t ∈ Icc l 1, q.toFun t = 0 := fun t ht =>
    hz t ⟨(min_le_left _ _).trans ht.1, ht.2⟩
  set pm := (exists_isRectangleMap standardHeights hlm).choose
  have hpm := (exists_isRectangleMap standardHeights hlm).choose_spec
  refine Eq.trans (Eq.trans
    (IsIncomingNeck.rectangleClassOf_eq (b := -1 / 2) (B₁ := discBoundary Ta Tb x x') 1 1
      standardHeights (fun hk hk0 => hk.fits_rectangle_first standardHeights.2.1.le hk0)
      isIncomingNeck_rectangle (fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 ht.1) hn
      (fun t ht => hz t ⟨(min_le_right _ _).trans ht.1, ht.2⟩) b₁ (hpm.boundaryIn_comp h₂))
    (rectangleClassAt_splice_comp_snd (hn.pinch 1 1) hlm standardHeights
      (fun s => hn.fits_rectangle_first (heightMix_spec standardHeights hlm s).2.1.le
        fun t ht => hz t ⟨le_trans ?_ ht.1, ht.2⟩) b₁ h₂ hpm _
      ((hn.fits_rectangle_first hlm.2.1.le hzl).eq_node b₁ h₂) _
      (Pinch.boundaryIn_splice b₁ h₂ (hn.fits_rectangle_first hlm.2.1.le hzl).lower
        (hn.fits_rectangle_first hlm.2.1.le hzl).upper)))
    (IsIncomingNeck.rectangleClassOf_eq 1 1 hlm
      (fun hk hk0 => hk.fits_rectangle_first hlm.2.1.le hk0) hn hzl h hl b₁ h₂)
  simp only [heightMix, ContinuousMap.coe_mk]
  nlinarith [min_le_left l (-1 / 2), min_le_right l (-1 / 2), s.2.1, s.2.2]

/-- The splice at the last vertex is read at any heights and with any neck above them. -/
theorem spliceRectangleLast_eq (h : IsOutgoingNeck α f g) (hlm : -1 < l ∧ l < m ∧ m < 1)
    (hm : ∀ t ∈ Icc (-1) m, f.toFun t = 0)
    (h₁ : BoundaryIn (rectangleBoundary l m Ta Tb Tc Td x y z v') f₁)
    (h₂ : IsWhitneyDisk Ta Td v' v f₂) :
    spliceRectangleLast (rectangleClassAt hlm f₁ h₁) (Quot.mk _ ⟨f₂, h₂⟩) =
      (h.fits_rectangle_last hlm.2.1.le hm).classOf hlm h₁ (boundaryIn_discBoundary.2 h₂) := by
  have b₂ := boundaryIn_discBoundary.2 h₂
  obtain ⟨β, p, q, hn, hz⟩ :=
    exists_isOutgoingNeck_above (b := max m (1 / 2)) (max_lt hlm.2.2 (by norm_num))
  have hzm : ∀ t ∈ Icc (-1) m, p.toFun t = 0 := fun t ht =>
    hz t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩
  set pm := (exists_isRectangleMap standardHeights hlm).choose
  have hpm := (exists_isRectangleMap standardHeights hlm).choose_spec
  refine Eq.trans (Eq.trans
    (IsOutgoingNeck.rectangleClassOf_eq (b := 1 / 2) (B₂ := discBoundary Ta Td v' v)
      standardHeights (fun hk hk0 => hk.fits_rectangle_last standardHeights.2.1.le hk0)
      isOutgoingNeck_rectangle (fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.1 ht.2) hn
      (fun t ht => hz t ⟨ht.1, ht.2.trans (le_max_right _ _)⟩) (hpm.boundaryIn_comp h₁) b₂)
    (rectangleClassAt_splice_comp_fst hn.pinch hlm standardHeights
      (fun s => hn.fits_rectangle_last (heightMix_spec standardHeights hlm s).2.1.le
        fun t ht => hz t ⟨ht.1, ht.2.trans ?_⟩) h₁ b₂ hpm _
      ((hn.fits_rectangle_last hlm.2.1.le hzm).eq_node h₁ b₂) _
      (Pinch.boundaryIn_splice h₁ b₂ (hn.fits_rectangle_last hlm.2.1.le hzm).lower
        (hn.fits_rectangle_last hlm.2.1.le hzm).upper)))
    (IsOutgoingNeck.rectangleClassOf_eq hlm
      (fun hk hk0 => hk.fits_rectangle_last hlm.2.1.le hk0) hn hzm h hm h₁ b₂)
  simp only [heightMix, ContinuousMap.coe_mk]
  nlinarith [le_max_left m (1 / 2), le_max_right m (1 / 2), s.2.1, s.2.2]

/-- Between two heights the complementary one stays below the larger. -/
theorem exists_mem_Ioo_sq (hm : m ∈ Ioo (0 : ℝ) 1) :
    ∃ n ∈ Ioo (0 : ℝ) 1, n ^ 2 + m ^ 2 = 1 ∧ ∀ N, 0 ≤ N → 1 ≤ N ^ 2 + m ^ 2 → n ≤ N := by
  have h : 0 < 1 - m ^ 2 := by nlinarith [hm.1, hm.2]
  refine ⟨Real.sqrt (1 - m ^ 2), ⟨Real.sqrt_pos.2 h, ?_⟩, by rw [Real.sq_sqrt h.le]; ring,
    fun N hN hN' => Real.sqrt_le_iff.2 ⟨hN, by linarith⟩⟩
  rw [Real.sqrt_lt' one_pos]
  nlinarith [hm.1]

/-- The interpolated height of a side coordinate has its complementary height below the larger. -/
theorem exists_sideHeight (hm : m ∈ Ioo (0 : ℝ) 1) (hn : n ∈ Ioo (0 : ℝ) 1)
    (hnm : n ^ 2 + m ^ 2 = 1) (s : I) :
    heightMix (3 / 5) m s ∈ Ioo (0 : ℝ) 1 ∧ ∃ k ∈ Ioo (0 : ℝ) 1,
      k ^ 2 + heightMix (3 / 5) m s ^ 2 = 1 ∧ k ≤ max n (4 / 5) := by
  have hM : min (3 / 5) m ≤ heightMix (3 / 5) m s ∧ heightMix (3 / 5) m s ≤ max (3 / 5) m := by
    simp only [heightMix, ContinuousMap.coe_mk]
    constructor <;> nlinarith [min_le_left (3 / 5) m, min_le_right (3 / 5) m,
      le_max_left (3 / 5) m, le_max_right (3 / 5) m, s.2.1, s.2.2]
  have hmem : heightMix (3 / 5) m s ∈ Ioo (0 : ℝ) 1 :=
    ⟨(lt_min (by norm_num) hm.1).trans_le hM.1, hM.2.trans_lt (max_lt (by norm_num) hm.2)⟩
  obtain ⟨k, hk, hsq, hle⟩ := exists_mem_Ioo_sq hmem
  refine ⟨hmem, k, hk, hsq, hle _ (le_max_of_le_left hn.1.le) ?_⟩
  rcases le_total (3 / 5 : ℝ) m with h | h
  · rw [min_eq_left h] at hM
    nlinarith [le_max_right n (4 / 5), hM.1]
  · rw [min_eq_right h] at hM
    nlinarith [le_max_left n (4 / 5), hM.1, hm.1, hn.1]

/-- The splice at the second vertex is read in any coordinate with this vertex at `-1` and with
any neck left of the third vertex. -/
theorem spliceRectangleSecond_eq (h : IsIncomingNeck α f g) (hn : n ∈ Ioo (0 : ℝ) 1)
    (hm : m ∈ Ioo (0 : ℝ) 1) (hnm : n ^ 2 + m ^ 2 = 1)
    (hq : ∀ t ∈ Icc (-n) 1, g.toFun t = 0) (h₁ : IsWhitneyDisk Tb Tc y y' f₁)
    (h₂ : BoundaryIn (rectangleBoundary 0 m Ta Tb Tc Td x y' z v) f₂) :
    spliceRectangleSecond (Quot.mk _ ⟨f₁, h₁⟩)
        (rectangleClassAt ⟨by norm_num, hm.1, hm.2⟩ f₂ h₂) =
      (h.fits_rectangle_second hn hm hnm hq).classOf ⟨by norm_num, hm.1, hm.2⟩
        (boundaryIn_discBoundary.2 h₁) h₂ := by
  have b₁ := boundaryIn_discBoundary.2 h₁
  have hlm : -1 < (0 : ℝ) ∧ 0 < m ∧ m < 1 := ⟨by norm_num, hm.1, hm.2⟩
  have h35 : -1 < (0 : ℝ) ∧ (0 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 1 := by norm_num
  obtain ⟨β, p, q, hk, hz⟩ := exists_isIncomingNeck_below (b := -max n (4 / 5))
    (neg_lt_neg (max_lt hn.2 (by norm_num)))
  have hzn : ∀ t ∈ Icc (-n) 1, q.toFun t = 0 := fun t ht =>
    hz t ⟨(neg_le_neg (le_max_left _ _)).trans ht.1, ht.2⟩
  have hpm := (exists_isRectangleMap standardHeights hlm).choose_spec.comp
    (exists_isRectangleMap h35 standardHeights).choose_spec
  refine Eq.trans (Eq.trans
    (IsIncomingNeck.rectangleClassOf_eq (b := -(4 / 5)) (B₁ := discBoundary Tb Tc y y') circleI
      circleNegI h35
      (fun hk' hk0 => hk'.fits_rectangle_second (n := 4 / 5) (by norm_num) (by norm_num)
        (by norm_num) hk0)
      isIncomingNeck_side
      (fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 (by linarith [ht.1])) hk
      (fun t ht => hz t ⟨(neg_le_neg (le_max_right _ _)).trans ht.1, ht.2⟩) b₁
      (hpm.boundaryIn_comp h₂))
    (rectangleClassAt_splice_comp_snd (nd := y') (hk.pinch circleI circleNegI) hlm h35
      (fun s => ?_) b₁ h₂ hpm _ ((hk.fits_rectangle_second hn hm hnm hzn).eq_node b₁ h₂) _
      (Pinch.boundaryIn_splice b₁ h₂ (hk.fits_rectangle_second hn hm hnm hzn).lower
        (hk.fits_rectangle_second hn hm hnm hzn).upper)))
    (IsIncomingNeck.rectangleClassOf_eq circleI circleNegI hlm
      (fun hk' hk0 => hk'.fits_rectangle_second hn hm hnm hk0) hk hzn h hq b₁ h₂)
  obtain ⟨hs, k, hk', hsq, hle⟩ := exists_sideHeight hm hn hnm s
  rw [show heightMix 0 0 s = 0 by simp [heightMix]]
  exact hk.fits_rectangle_second hk' hs hsq fun t ht =>
    hz t ⟨(neg_le_neg hle).trans ht.1, ht.2⟩

/-- The splice at the third vertex is read in any coordinate with this vertex at `-1` and with
any neck left of the second vertex. -/
theorem spliceRectangleThird_eq (h : IsIncomingNeck α f g) (hn : n ∈ Ioo (0 : ℝ) 1)
    (hm : m ∈ Ioo (0 : ℝ) 1) (hnm : n ^ 2 + m ^ 2 = 1)
    (hq : ∀ t ∈ Icc (-n) 1, g.toFun t = 0) (h₁ : IsWhitneyDisk Tc Td z z' f₁)
    (h₂ : BoundaryIn (rectangleBoundary (-m) 0 Ta Tb Tc Td x y z' v) f₂) :
    spliceRectangleThird (Quot.mk _ ⟨f₁, h₁⟩)
        (rectangleClassAt ⟨neg_lt_neg hm.2, neg_lt_zero.2 hm.1, zero_lt_one⟩ f₂ h₂) =
      (h.fits_rectangle_third hn hm hnm hq).classOf
        ⟨neg_lt_neg hm.2, neg_lt_zero.2 hm.1, zero_lt_one⟩ (boundaryIn_discBoundary.2 h₁) h₂ := by
  have b₁ := boundaryIn_discBoundary.2 h₁
  have hlm : -1 < -m ∧ -m < (0 : ℝ) ∧ (0 : ℝ) < 1 :=
    ⟨neg_lt_neg hm.2, neg_lt_zero.2 hm.1, zero_lt_one⟩
  have h35 : -1 < (-(3 / 5) : ℝ) ∧ (-(3 / 5) : ℝ) < 0 ∧ (0 : ℝ) < 1 := by norm_num
  obtain ⟨β, p, q, hk, hz⟩ := exists_isIncomingNeck_below (b := -max n (4 / 5))
    (neg_lt_neg (max_lt hn.2 (by norm_num)))
  have hzn : ∀ t ∈ Icc (-n) 1, q.toFun t = 0 := fun t ht =>
    hz t ⟨(neg_le_neg (le_max_left _ _)).trans ht.1, ht.2⟩
  have hpm := (exists_isRectangleMap standardHeights hlm).choose_spec.comp
    (exists_isRectangleMap h35 standardHeights).choose_spec
  refine Eq.trans (Eq.trans
    (IsIncomingNeck.rectangleClassOf_eq (b := -(4 / 5)) (B₁ := discBoundary Tc Td z z') circleI
      circleNegI h35
      (fun hk' hk0 => hk'.fits_rectangle_third (n := 4 / 5) (by norm_num) (by norm_num)
        (by norm_num) hk0)
      isIncomingNeck_side
      (fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 (by linarith [ht.1])) hk
      (fun t ht => hz t ⟨(neg_le_neg (le_max_right _ _)).trans ht.1, ht.2⟩) b₁
      (hpm.boundaryIn_comp h₂))
    (rectangleClassAt_splice_comp_snd (nd := z') (hk.pinch circleI circleNegI) hlm h35
      (fun s => ?_) b₁ h₂ hpm _ ((hk.fits_rectangle_third hn hm hnm hzn).eq_node b₁ h₂) _
      (Pinch.boundaryIn_splice b₁ h₂ (hk.fits_rectangle_third hn hm hnm hzn).lower
        (hk.fits_rectangle_third hn hm hnm hzn).upper)))
    (IsIncomingNeck.rectangleClassOf_eq circleI circleNegI hlm
      (fun hk' hk0 => hk'.fits_rectangle_third hn hm hnm hk0) hk hzn h hq b₁ h₂)
  obtain ⟨hs, k, hk', hsq, hle⟩ := exists_sideHeight hm hn hnm s
  rw [show heightMix 0 0 s = 0 by simp [heightMix],
    show heightMix (-(3 / 5)) (-m) s = -heightMix (3 / 5) m s by simp [heightMix]; ring]
  exact hk.fits_rectangle_third hk' hs hsq fun t ht =>
    hz t ⟨(neg_le_neg hle).trans ht.1, ht.2⟩

end FloerAnalysis
