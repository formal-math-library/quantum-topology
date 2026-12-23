/-
The two pairs of triangle classes that splice to a class of rectangles.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSplice

/-!
# Two triangles spliced to a rectangle

A class of triangles for `Ta, Tb, Tc` and one for `Ta, Tc, Td` with a common vertex give a class
of rectangles, and so do a class for `Tb, Tc, Td` and one for `Ta, Tb, Td`.  The class is read
with any neck between the two triangles, so with any length of the translations that plumb them.

## Main results

* `FloerAnalysis.spliceFirstPair`, `FloerAnalysis.spliceFirstPair_eq`.
* `FloerAnalysis.spliceSecondPair`, `FloerAnalysis.spliceSecondPair_eq`.
-/

noncomputable section

open Complex Metric Set HeegaardFloer
open scoped unitInterval

namespace FloerAnalysis

/-- A length moved to the constant `a`, by the part that is left of the interval. -/
def ShiftProfile.moved (a : ℝ) (ha : |a| < 1) (g : ShiftProfile) : ShiftProfile where
  toFun := ⟨fun t => a + (1 - |a|) * g.toFun t, by fun_prop⟩
  mem t := by
    obtain ⟨h1, h2⟩ := g.mem t
    have h0 := neg_abs_le a
    have h0' := le_abs_self a
    exact ⟨by simp only [ContinuousMap.coe_mk]; nlinarith,
      by simp only [ContinuousMap.coe_mk]; nlinarith⟩
  lt_one := by
    have h := g.lt_one
    have h0 := le_abs_self a
    simp only [ContinuousMap.coe_mk]
    nlinarith
  neg_one_lt := by
    have h := g.neg_one_lt
    have h0 := neg_abs_le a
    simp only [ContinuousMap.coe_mk]
    nlinarith

variable {α α' k k' c : ℝ} {f g f' g' : ShiftProfile}

/-- An admissible pair of heights from a length. -/
theorem translationHeights_admissible (hk : k ∈ Ioo (0 : ℝ) 1) :
    (-1 < (0 : ℝ) ∧ 0 < translationHeight k ∧ translationHeight k < 1) ∧
      (-1 < (0 : ℝ) ∧ 0 < translationCoheight k ∧ translationCoheight k < 1) := by
  obtain ⟨⟨a, b⟩, ⟨a', b'⟩, -⟩ := translationHeight_spec hk
  exact ⟨⟨by norm_num, a, b⟩, ⟨by norm_num, a', b'⟩⟩

/-- The interpolation of two lengths is a length. -/
theorem mix_mem_Ioo (hk : k ∈ Ioo (0 : ℝ) 1) (hk' : k' ∈ Ioo (0 : ℝ) 1) (s : I) :
    (1 - (s : ℝ)) * k + s * k' ∈ Ioo (0 : ℝ) 1 ∧ min k k' ≤ (1 - (s : ℝ)) * k + s * k' := by
  have hs := s.2
  have a := min_le_left k k'
  have b := min_le_right k k'
  have a' := le_max_left k k'
  have b' := le_max_right k k'
  have h1 : min k k' ≤ (1 - (s : ℝ)) * k + s * k' := by nlinarith [hs.1, hs.2]
  have h2 : (1 - (s : ℝ)) * k + s * k' ≤ max k k' := by nlinarith [hs.1, hs.2]
  exact ⟨⟨(lt_min hk.1 hk'.1).trans_le h1, h2.trans_lt (max_lt hk.2 hk'.2)⟩, h1⟩

/-- The standard first pair neck at a height below `c`. -/
theorem isFirstPairNeck_ramp (hk : k ∈ Ioo (0 : ℝ) 1) {a b : ℝ} (ha : 0 < a)
    (hbc : b < c) (hc : c ≤ translationHeight k) {β : ℝ} (hβ : β ∈ Icc a b) :
    IsFirstPairNeck k β (.rampDown 0 a ha (by norm_num))
      (.moved k (by rw [abs_of_pos hk.1]; exact hk.2)
        (.rampUp b c hbc (hc.trans (translationHeight_spec hk).1.2.le))) := by
  have hr := fun t => ShiftProfile.rampUp_apply b c hbc (hc.trans (translationHeight_spec hk).1.2.le) t
  refine ⟨hk, ⟨fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.2 (hβ.1.trans ht.1),
    fun t ht => ?_, fun t => (ShiftProfile.rampDown_apply _ _ _ _ t).1,
    fun t ht => (ShiftProfile.rampDown_apply _ _ _ _ t).2.1 ht.2⟩, fun t => ?_, fun t ht => ?_⟩ <;>
    simp only [ShiftProfile.moved, ContinuousMap.coe_mk, abs_of_pos hk.1]
  · rw [(hr t).2.1 (ht.2.trans hβ.2)]
    ring
  · nlinarith [(hr t).1, hk.2]
  · rw [(hr t).2.2 (hc.trans ht.1)]
    ring

/-- The standard second pair neck at a height above `-c`. -/
theorem isSecondPairNeck_ramp (hk : k ∈ Ioo (0 : ℝ) 1) {a b : ℝ} (hca : -c < a)
    (hb : b < 0) (hc : c ≤ translationHeight k) {β : ℝ} (hβ : β ∈ Icc a b) :
    IsSecondPairNeck k β
      (.moved (-k) (by rw [abs_neg, abs_of_pos hk.1]; exact hk.2)
        (.rampDown (-c) a hca (by linarith [(translationHeight_spec hk).1.2])))
      (.rampUp b 0 hb zero_le_one) := by
  have hr := fun t => ShiftProfile.rampDown_apply (-c) a hca
    (by linarith [(translationHeight_spec hk).1.2]) t
  refine ⟨hk, ⟨fun t ht => ?_,
    fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.1 (ht.2.trans hβ.2),
    fun t => (ShiftProfile.rampUp_apply _ _ _ _ t).1,
    fun t ht => (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 ht.1⟩, fun t => ?_, fun t ht => ?_⟩ <;>
    simp only [ShiftProfile.moved, ContinuousMap.coe_mk, abs_neg, abs_of_pos hk.1]
  · rw [(hr t).2.2 (hβ.1.trans ht.1)]
    ring
  · nlinarith [(hr t).1, hk.2]
  · rw [(hr t).2.1 (by linarith [ht.2])]
    ring

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc Td : Set X} {x y z u v w : X}
  {f₁ f₂ : C(closedBall (0 : ℂ) 1, X)}

/-- A first pair of triangles spliced with a neck is a rectangle. -/
theorem IsFirstPairNeck.boundaryIn (h : IsFirstPairNeck k α f g)
    (h₁ : IsWhitneyTriangle Ta Tb Tc x y w f₁) (h₂ : IsWhitneyTriangle Ta Tc Td w z v f₂)
    (e : f₁ h.neck.pinch.node₁ = f₂ h.neck.pinch.node₂) :
    BoundaryIn (rectangleBoundary 0 (translationHeight k) Ta Tb Tc Td x y z v)
      (h.neck.pinch.splice f₁ f₂ e) :=
  Pinch.boundaryIn_splice (boundaryIn_triangleBoundary.2 h₁) (boundaryIn_triangleBoundary.2 h₂)
    h.fits.lower h.fits.upper

/-- A second pair of triangles spliced with a neck is a rectangle. -/
theorem IsSecondPairNeck.boundaryIn (h : IsSecondPairNeck k α f g)
    (h₁ : IsWhitneyTriangle Tb Tc Td y z u f₁) (h₂ : IsWhitneyTriangle Ta Tb Td x u v f₂)
    (e : f₁ (h.neck.pinch circleI circleNegI).node₁ =
      f₂ (h.neck.pinch circleI circleNegI).node₂) :
    BoundaryIn (rectangleBoundary 0 (translationCoheight k) Ta Tb Tc Td x y z v)
      ((h.neck.pinch circleI circleNegI).splice f₁ f₂ e) :=
  Pinch.boundaryIn_splice (boundaryIn_triangleBoundary.2 h₁) (boundaryIn_triangleBoundary.2 h₂)
    h.fits.lower h.fits.upper

/-- The class of the splice of a first pair with a neck. -/
def IsFirstPairNeck.classOf (h : IsFirstPairNeck k α f g)
    (h₁ : IsWhitneyTriangle Ta Tb Tc x y w f₁) (h₂ : IsWhitneyTriangle Ta Tc Td w z v f₂) :
    RectangleClass Ta Tb Tc Td x y z v :=
  rectangleClassAt (translationHeights_admissible h.mem).1 _ (h.boundaryIn h₁ h₂
    (h.fits.eq_node (boundaryIn_triangleBoundary.2 h₁) (boundaryIn_triangleBoundary.2 h₂)))

/-- The class of the splice of a second pair with a neck. -/
def IsSecondPairNeck.classOf (h : IsSecondPairNeck k α f g)
    (h₁ : IsWhitneyTriangle Tb Tc Td y z u f₁) (h₂ : IsWhitneyTriangle Ta Tb Td x u v f₂) :
    RectangleClass Ta Tb Tc Td x y z v :=
  rectangleClassAt (translationHeights_admissible h.mem).2 _ (h.boundaryIn h₁ h₂
    (h.fits.eq_node (boundaryIn_triangleBoundary.2 h₁) (boundaryIn_triangleBoundary.2 h₂)))

/-- Two first pair necks whose lengths agree with both beyond a common height give one class. -/
theorem IsFirstPairNeck.classOf_eq_step (h : IsFirstPairNeck k α f g)
    (h' : IsFirstPairNeck k' α' f' g') (hl : IsOutgoingNeck (max α α') f g)
    (hl' : IsOutgoingNeck (max α α') f' g') (hf : ∀ t ∈ Icc (min α α') 1, f.toFun t = -1)
    (hf' : ∀ t ∈ Icc (min α α') 1, f'.toFun t = -1) (hck : c ≤ translationHeight k)
    (hck' : c ≤ translationHeight k') (hc : ∀ t ∈ Icc c 1, g.toFun t = k)
    (hc' : ∀ t ∈ Icc c 1, g'.toFun t = k')
    (h₁ : IsWhitneyTriangle Ta Tb Tc x y w f₁) (h₂ : IsWhitneyTriangle Ta Tc Td w z v f₂) :
    h.classOf h₁ h₂ = h'.classOf h₁ h₂ := by
  set M : C(I, ℝ) := ⟨fun s => translationHeight ((1 - (s : ℝ)) * k + s * k'), by
    unfold translationHeight
    exact Continuous.div (by fun_prop) (by fun_prop) fun s => by positivity⟩ with hM
  have hmix : ∀ s : I, IsFirstPairNeck ((1 - (s : ℝ)) * k + s * k')
      ((1 - (s : ℝ)) * α + s * α') (f.mix f' s) (g.mix g' s) := fun s => by
    obtain ⟨hs, hmin⟩ := mix_mem_Ioo h.mem h'.mem s
    refine ⟨hs, hl.mix hl' hf hf' s, fun t => ?_, fun t ht => ?_⟩ <;>
      simp only [ShiftProfile.mix, ContinuousMap.coe_mk]
    · exact add_le_add (mul_le_mul_of_nonneg_left (h.le t) (sub_nonneg.2 s.2.2))
        (mul_le_mul_of_nonneg_left (h'.le t) s.2.1)
    · have hct : c ≤ t := by
        refine le_trans ?_ ((translationHeight_mono (le_min h.mem.1.le h'.mem.1.le) hmin
          hs.2.le).trans ht.1)
        rcases min_choice k k' with e | e <;> rw [e] <;> assumption
      rw [hc t ⟨hct, ht.2⟩, hc' t ⟨hct, ht.2⟩]
  have hh : ∀ s, -1 < (ContinuousMap.const I (0 : ℝ)) s ∧
      (ContinuousMap.const I (0 : ℝ)) s < M s ∧ M s < 1 := fun s =>
    (translationHeights_admissible (hmix s).mem).1
  have b₁ := boundaryIn_triangleBoundary.2 h₁
  have b₂ := boundaryIn_triangleBoundary.2 h₂
  refine Eq.trans (rectangleClassAt_congr _ (hh 0) _ ?_ rfl (by simp [hM]) rfl)
    (Eq.trans (rectangleClassAt_shiftPinch 1 1 1 hf hl.snd_eq hf' hl'.snd_eq b₁ b₂ _ M hh
      (fun s _ _ => (hmix s).fits) h.neck.fst_eq h.neck.snd_eq h'.neck.fst_eq h'.neck.snd_eq
      (h.fits.eq_node b₁ b₂) ?_ ?_)
      (rectangleClassAt_congr (hh 1) _ ?_ _ rfl (by simp [hM]) rfl))
  all_goals first
    | simpa [hM, IsOutgoingNeck.pinch, IsIncomingNeck.pinch] using h.boundaryIn h₁ h₂ (h.fits.eq_node b₁ b₂)
    | simpa [hM, IsOutgoingNeck.pinch, IsIncomingNeck.pinch] using h'.boundaryIn h₁ h₂ (h'.fits.eq_node b₁ b₂)

/-- Any two first pair necks give one class. -/
theorem IsFirstPairNeck.classOf_eq (h : IsFirstPairNeck k α f g) (h' : IsFirstPairNeck k' α' f' g')
    (h₁ : IsWhitneyTriangle Ta Tb Tc x y w f₁) (h₂ : IsWhitneyTriangle Ta Tc Td w z v f₂) :
    h.classOf h₁ h₂ = h'.classOf h₁ h₂ := by
  have reach : ∀ {k α : ℝ} {f g : ShiftProfile} (h : IsFirstPairNeck k α f g) {β : ℝ}
      (hβ : β ∈ Ioo (0 : ℝ) (translationHeight k)),
      h.classOf h₁ h₂ = (isFirstPairNeck_ramp h.mem hβ.1 hβ.2 le_rfl
        (left_mem_Icc.2 le_rfl)).classOf h₁ h₂ := by
    intro k α f g h β hβ
    have hα := h.neck.mem_Ioo
    have ha : 0 < min α β := lt_min hα.1 hβ.1
    have hb : max α β < translationHeight k := max_lt h.lt hβ.2
    have n := fun (γ : ℝ) (hγ : γ ∈ Icc (min α β) (max α β)) =>
      isFirstPairNeck_ramp h.mem ha hb le_rfl hγ
    have hm := n _ ⟨min_le_max, le_rfl⟩
    have s₁ := classOf_eq_step h (n α ⟨min_le_left _ _, le_max_left _ _⟩)
      (by rw [max_self]; exact h.neck)
      (by rw [max_self]; exact (n α ⟨min_le_left _ _, le_max_left _ _⟩).neck)
      (by rw [min_self]; exact h.neck.fst_eq)
      (by rw [min_self]; exact (n α ⟨min_le_left _ _, le_max_left _ _⟩).neck.fst_eq)
      le_rfl le_rfl h.eq hm.eq h₁ h₂
    have s₂ := classOf_eq_step (n α ⟨min_le_left _ _, le_max_left _ _⟩)
      (n β ⟨min_le_right _ _, le_max_right _ _⟩) hm.neck hm.neck
      (n _ ⟨le_rfl, min_le_max⟩).neck.fst_eq (n _ ⟨le_rfl, min_le_max⟩).neck.fst_eq
      le_rfl le_rfl hm.eq hm.eq h₁ h₂
    have e := isFirstPairNeck_ramp h.mem hβ.1 hβ.2 le_rfl (left_mem_Icc.2 le_rfl)
    have s₃ := classOf_eq_step (n β ⟨min_le_right _ _, le_max_right _ _⟩) e
      (by rw [max_self]; exact (n β ⟨min_le_right _ _, le_max_right _ _⟩).neck)
      (by rw [max_self]; exact e.neck)
      (by rw [min_self]; exact (n β ⟨min_le_right _ _, le_max_right _ _⟩).neck.fst_eq)
      (by rw [min_self]; exact e.neck.fst_eq) le_rfl le_rfl hm.eq e.eq h₁ h₂
    exact s₁.trans (s₂.trans s₃)
  set c := min (translationHeight k) (translationHeight k')
  have hc0 : 0 < c := lt_min (translationHeight_spec h.mem).1.1 (translationHeight_spec h'.mem).1.1
  have hβ : c / 2 ∈ Ioo 0 c := ⟨by linarith, by linarith⟩
  have m₀ := isFirstPairNeck_ramp (c := c) h.mem hβ.1 hβ.2 (min_le_left _ _)
    (left_mem_Icc.2 le_rfl)
  have m₁ := isFirstPairNeck_ramp (c := c) h'.mem hβ.1 hβ.2 (min_le_right _ _)
    (left_mem_Icc.2 le_rfl)
  have hg : ∀ {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hcm : c ≤ translationHeight k), ∀ t ∈ Icc c 1,
      (ShiftProfile.moved k (by rw [abs_of_pos hk.1]; exact hk.2) (.rampUp (c / 2) c hβ.2
        (hcm.trans (translationHeight_spec hk).1.2.le))).toFun t = k := fun hk hcm t ht => by
    simp only [ShiftProfile.moved, ContinuousMap.coe_mk,
      (ShiftProfile.rampUp_apply _ _ _ _ t).2.2 ht.1]
    ring
  have hb : c / 2 < translationHeight k := hβ.2.trans_le (min_le_left _ _)
  have hb' : c / 2 < translationHeight k' := hβ.2.trans_le (min_le_right _ _)
  rw [reach h ⟨hβ.1, hb⟩, ← reach m₀ ⟨hβ.1, hb⟩, reach h' ⟨hβ.1, hb'⟩, ← reach m₁ ⟨hβ.1, hb'⟩]
  exact classOf_eq_step m₀ m₁ (by rw [max_self]; exact m₀.neck) (by rw [max_self]; exact m₁.neck)
    (by rw [min_self]; exact m₀.neck.fst_eq) (by rw [min_self]; exact m₁.neck.fst_eq)
    (min_le_left _ _) (min_le_right _ _) (hg h.mem (min_le_left _ _))
    (hg h'.mem (min_le_right _ _)) h₁ h₂

/-- Two second pair necks whose lengths agree with both before a common height give one class. -/
theorem IsSecondPairNeck.classOf_eq_step (h : IsSecondPairNeck k α f g)
    (h' : IsSecondPairNeck k' α' f' g') (hl : IsIncomingNeck (min α α') f g)
    (hl' : IsIncomingNeck (min α α') f' g') (hg : ∀ t ∈ Icc (-1) (max α α'), g.toFun t = 1)
    (hg' : ∀ t ∈ Icc (-1) (max α α'), g'.toFun t = 1) (hck : c ≤ translationHeight k)
    (hck' : c ≤ translationHeight k') (hc : ∀ t ∈ Icc (-1) (-c), f.toFun t = -k)
    (hc' : ∀ t ∈ Icc (-1) (-c), f'.toFun t = -k')
    (h₁ : IsWhitneyTriangle Tb Tc Td y z u f₁) (h₂ : IsWhitneyTriangle Ta Tb Td x u v f₂) :
    h.classOf h₁ h₂ = h'.classOf h₁ h₂ := by
  set M : C(I, ℝ) := ⟨fun s => translationCoheight ((1 - (s : ℝ)) * k + s * k'), by
    unfold translationCoheight
    exact Continuous.div (by fun_prop) (by fun_prop) fun s => by positivity⟩ with hM
  have hmix : ∀ s : I, IsSecondPairNeck ((1 - (s : ℝ)) * k + s * k')
      ((1 - (s : ℝ)) * α + s * α') (f.mix f' s) (g.mix g' s) := fun s => by
    obtain ⟨hs, hmin⟩ := mix_mem_Ioo h.mem h'.mem s
    refine ⟨hs, hl.mix hl' hg hg' s, fun t => ?_, fun t ht => ?_⟩ <;>
      simp only [ShiftProfile.mix, ContinuousMap.coe_mk]
    · rw [neg_add, ← mul_neg, ← mul_neg]
      exact add_le_add (mul_le_mul_of_nonneg_left (h.le t) (sub_nonneg.2 s.2.2))
        (mul_le_mul_of_nonneg_left (h'.le t) s.2.1)
    · have hct : t ≤ -c := by
        refine ht.2.trans (neg_le_neg (le_trans ?_
          (translationHeight_mono (le_min h.mem.1.le h'.mem.1.le) hmin hs.2.le)))
        rcases min_choice k k' with e | e <;> rw [e] <;> assumption
      rw [hc t ⟨ht.1, hct⟩, hc' t ⟨ht.1, hct⟩]
      ring
  have hh : ∀ s, -1 < (ContinuousMap.const I (0 : ℝ)) s ∧
      (ContinuousMap.const I (0 : ℝ)) s < M s ∧ M s < 1 := fun s =>
    (translationHeights_admissible (hmix s).mem).2
  have b₁ := boundaryIn_triangleBoundary.2 h₁
  have b₂ := boundaryIn_triangleBoundary.2 h₂
  refine Eq.trans (rectangleClassAt_congr _ (hh 0) _ ?_ rfl (by simp [hM]) rfl)
    (Eq.trans (rectangleClassAt_shiftPinch circleI 1 circleNegI hl.fst_eq hg hl'.fst_eq hg' b₁ b₂
      _ M hh (fun s _ _ => (hmix s).fits) h.neck.fst_eq h.neck.snd_eq h'.neck.fst_eq
      h'.neck.snd_eq (h.fits.eq_node b₁ b₂) ?_ ?_)
      (rectangleClassAt_congr (hh 1) _ ?_ _ rfl (by simp [hM]) rfl))
  all_goals first
    | simpa [hM, IsOutgoingNeck.pinch, IsIncomingNeck.pinch] using h.boundaryIn h₁ h₂ (h.fits.eq_node b₁ b₂)
    | simpa [hM, IsOutgoingNeck.pinch, IsIncomingNeck.pinch] using h'.boundaryIn h₁ h₂ (h'.fits.eq_node b₁ b₂)

/-- Any two second pair necks give one class. -/
theorem IsSecondPairNeck.classOf_eq (h : IsSecondPairNeck k α f g)
    (h' : IsSecondPairNeck k' α' f' g')
    (h₁ : IsWhitneyTriangle Tb Tc Td y z u f₁) (h₂ : IsWhitneyTriangle Ta Tb Td x u v f₂) :
    h.classOf h₁ h₂ = h'.classOf h₁ h₂ := by
  have reach : ∀ {k α : ℝ} {f g : ShiftProfile} (h : IsSecondPairNeck k α f g) {β : ℝ}
      (hβ : β ∈ Ioo (-translationHeight k) 0),
      h.classOf h₁ h₂ = (isSecondPairNeck_ramp h.mem hβ.1 hβ.2 le_rfl
        (left_mem_Icc.2 le_rfl)).classOf h₁ h₂ := by
    intro k α f g h β hβ
    have hα := h.neck.mem_Ioo
    have ha : -translationHeight k < min α β := lt_min h.lt hβ.1
    have hb : max α β < 0 := max_lt hα.2 hβ.2
    have n := fun (γ : ℝ) (hγ : γ ∈ Icc (min α β) (max α β)) =>
      isSecondPairNeck_ramp h.mem ha hb le_rfl hγ
    have hm := n _ ⟨le_rfl, min_le_max⟩
    have nα := n α ⟨min_le_left _ _, le_max_left _ _⟩
    have nβ := n β ⟨min_le_right _ _, le_max_right _ _⟩
    have s₁ := classOf_eq_step h nα (by rw [min_self]; exact h.neck)
      (by rw [min_self]; exact nα.neck) (by rw [max_self]; exact h.neck.snd_eq)
      (by rw [max_self]; exact nα.neck.snd_eq) le_rfl le_rfl h.eq hm.eq h₁ h₂
    have s₂ := classOf_eq_step nα nβ hm.neck hm.neck (n _ ⟨min_le_max, le_rfl⟩).neck.snd_eq
      (n _ ⟨min_le_max, le_rfl⟩).neck.snd_eq le_rfl le_rfl hm.eq hm.eq h₁ h₂
    have e := isSecondPairNeck_ramp h.mem hβ.1 hβ.2 le_rfl (left_mem_Icc.2 le_rfl)
    have s₃ := classOf_eq_step nβ e (by rw [min_self]; exact nβ.neck)
      (by rw [min_self]; exact e.neck) (by rw [max_self]; exact nβ.neck.snd_eq)
      (by rw [max_self]; exact e.neck.snd_eq) le_rfl le_rfl hm.eq e.eq h₁ h₂
    exact s₁.trans (s₂.trans s₃)
  set c := min (translationHeight k) (translationHeight k')
  have hc0 : 0 < c := lt_min (translationHeight_spec h.mem).1.1 (translationHeight_spec h'.mem).1.1
  have hβ : -(c / 2) ∈ Ioo (-c) 0 := ⟨by linarith, by linarith⟩
  have m₀ := isSecondPairNeck_ramp (c := c) h.mem hβ.1 hβ.2 (min_le_left _ _)
    (left_mem_Icc.2 le_rfl)
  have m₁ := isSecondPairNeck_ramp (c := c) h'.mem hβ.1 hβ.2 (min_le_right _ _)
    (left_mem_Icc.2 le_rfl)
  have hf : ∀ {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) (hcm : c ≤ translationHeight k),
      ∀ t ∈ Icc (-1) (-c), (ShiftProfile.moved (-k) (by rw [abs_neg, abs_of_pos hk.1]; exact hk.2)
        (.rampDown (-c) (-(c / 2)) hβ.1 (by linarith [(translationHeight_spec hk).1.2]))).toFun t =
          -k := fun hk hcm t ht => by
    simp only [ShiftProfile.moved, ContinuousMap.coe_mk,
      (ShiftProfile.rampDown_apply _ _ _ _ t).2.1 ht.2]
    ring
  have hb : -translationHeight k < -(c / 2) :=
    neg_lt_neg ((half_lt_self hc0).trans_le (min_le_left _ _))
  have hb' : -translationHeight k' < -(c / 2) :=
    neg_lt_neg ((half_lt_self hc0).trans_le (min_le_right _ _))
  rw [reach h ⟨hb, hβ.2⟩, ← reach m₀ ⟨hb, hβ.2⟩, reach h' ⟨hb', hβ.2⟩, ← reach m₁ ⟨hb', hβ.2⟩]
  exact classOf_eq_step m₀ m₁ (by rw [min_self]; exact m₀.neck) (by rw [min_self]; exact m₁.neck)
    (by rw [max_self]; exact m₀.neck.snd_eq) (by rw [max_self]; exact m₁.neck.snd_eq)
    (min_le_left _ _) (min_le_right _ _) (hf h.mem (min_le_left _ _))
    (hf h'.mem (min_le_right _ _)) h₁ h₂

/-- The standard neck of a first pair: length `1/2`, height `1/4`. -/
theorem isFirstPairNeck_standard : IsFirstPairNeck (1 / 2) (1 / 4)
    (.rampDown 0 (1 / 4) (by norm_num) (by norm_num))
    (.moved (1 / 2) (by norm_num) (.rampUp (1 / 4) (1 / 2) (by norm_num) (by norm_num))) :=
  isFirstPairNeck_ramp ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (by norm_num [translationHeight]) ⟨le_rfl, le_rfl⟩

/-- The standard neck of a second pair: length `1/2`, height `-1/4`. -/
theorem isSecondPairNeck_standard : IsSecondPairNeck (1 / 2) (-1 / 4)
    (.moved (-(1 / 2)) (by norm_num) (.rampDown (-(1 / 2)) (-1 / 4) (by norm_num) (by norm_num)))
    (.rampUp (-1 / 4) 0 (by norm_num) zero_le_one) :=
  isSecondPairNeck_ramp ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
    (by norm_num [translationHeight]) ⟨le_rfl, le_rfl⟩

/-- A class of triangles for `Ta, Tb, Tc` spliced at its last vertex with one for `Ta, Tc, Td` at
its first. -/
def spliceFirstPair (ψ : TriangleClass Ta Tb Tc x y w) (ψ' : TriangleClass Ta Tc Td w z v) :
    RectangleClass Ta Tb Tc Td x y z v :=
  isFirstPairNeck_standard.fits.rectangleClass
    (translationHeights_admissible isFirstPairNeck_standard.mem).1
    (fun _ => boundaryIn_triangleBoundary.symm) (fun _ => boundaryIn_triangleBoundary.symm) ψ ψ'

/-- A class of triangles for `Tb, Tc, Td` spliced at its last vertex with one for `Ta, Tb, Td` at
its middle one. -/
def spliceSecondPair (ψ : TriangleClass Tb Tc Td y z u) (ψ' : TriangleClass Ta Tb Td x u v) :
    RectangleClass Ta Tb Tc Td x y z v :=
  isSecondPairNeck_standard.fits.rectangleClass
    (translationHeights_admissible isSecondPairNeck_standard.mem).2
    (fun _ => boundaryIn_triangleBoundary.symm) (fun _ => boundaryIn_triangleBoundary.symm) ψ ψ'

/-- The first pair is read with any neck. -/
theorem spliceFirstPair_eq (h : IsFirstPairNeck k α f g)
    (h₁ : IsWhitneyTriangle Ta Tb Tc x y w f₁) (h₂ : IsWhitneyTriangle Ta Tc Td w z v f₂) :
    spliceFirstPair (Quot.mk _ ⟨f₁, h₁⟩) (Quot.mk _ ⟨f₂, h₂⟩) = h.classOf h₁ h₂ :=
  isFirstPairNeck_standard.classOf_eq h h₁ h₂

/-- The second pair is read with any neck. -/
theorem spliceSecondPair_eq (h : IsSecondPairNeck k α f g)
    (h₁ : IsWhitneyTriangle Tb Tc Td y z u f₁) (h₂ : IsWhitneyTriangle Ta Tb Td x u v f₂) :
    spliceSecondPair (Quot.mk _ ⟨f₁, h₁⟩) (Quot.mk _ ⟨f₂, h₂⟩) = h.classOf h₁ h₂ :=
  isSecondPairNeck_standard.classOf_eq h h₁ h₂

end FloerAnalysis
