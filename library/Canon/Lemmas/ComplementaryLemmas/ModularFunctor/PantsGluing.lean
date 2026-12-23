import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.StraightChart
import Canon.Lemmas.ComplementaryLemmas.ModularFunctor.PantsPlane

/-!
# Two pairs of pants glued to a sphere with four holes

Two copies of a pair of pants are mapped to a sphere with four holes, so that their circles `0` fall
together and all seams of the two go to the seams of the sphere.

## Main definitions

* `ComplementaryLemmas.pantsGlue`: the map from the two pairs of pants to the sphere.

## Main results

* `ComplementaryLemmas.pantsGlue_eq_iff_exists`: two points have the same image if and only if they are
  equal or corresponding points of the circles `0`.
* `ComplementaryLemmas.exists_pantsGlue_mem_seamSet_iff`: the seams of the two pairs of pants are those of
  the sphere.
-/

open Set Topology Complex ComplexConjugate
open ExtendedSurface ModularFunctor StandardSurfaceConstruction
open scoped Real

noncomputable section

namespace ComplementaryLemmas

variable (P : StdS 3) (ρ : Auto P)

/-- The place in the plane of a point of two pairs of pants: the first one, turned so that its
circle `0` becomes the second hole, is the larger one, and the second one fills this hole. -/
def pantsPoint : P.Q.carrier ⊕ P.Q.carrier → ℂ :=
  Sum.elim (fun x => straight P three_pos (ρ.toHomeomorph (ρ.toHomeomorph x)))
    fun y => inPants (straight P three_pos y)

/-- The place in the smaller pair of pants is continuous. -/
theorem continuous_inPants : Continuous inPants := by
  unfold inPants
  fun_prop

/-- Points of the smaller pair of pants have different places. -/
theorem inPants_injective : Function.Injective inPants := fun w w' h => by
  have h6 : ((1 / 6 : ℝ) : ℂ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ h6 (add_left_cancel h)

/-- The place in the plane is continuous. -/
theorem continuous_pantsPoint : Continuous (pantsPoint P ρ) :=
  (continuous_subtype_val.comp ((straight P three_pos).continuous.comp
    (ρ.toHomeomorph.continuous.comp ρ.toHomeomorph.continuous))).sumElim
    (continuous_inPants.comp (continuous_subtype_val.comp (straight P three_pos).continuous))

variable (W : StdS 4)

/-- The places of all points go to the model with four circles. -/
theorem pantsPlane_pantsPoint_mem (a : P.Q.carrier ⊕ P.Q.carrier) :
    pantsPlane (pantsPoint P ρ a) ∈ modelSurface 4 := by
  rcases a with x | y
  · exact pantsPlane_mem_of_mem (straight P _ _).2
  · exact pantsPlane_inPants_mem (straight P _ y).2

/-- The map from two pairs of pants to the sphere with four holes. -/
def pantsGlue : C(P.Q.carrier ⊕ P.Q.carrier, W.Q.carrier) where
  toFun a := (straight W four_pos).symm ⟨_, pantsPlane_pantsPoint_mem P ρ a⟩
  continuous_toFun := (straight W four_pos).symm.continuous.comp
    ((pantsPlane.continuous.comp (continuous_pantsPoint P ρ)).subtype_mk _)

/-- The image of a point in the model with four circles. -/
theorem straight_pantsGlue (a : P.Q.carrier ⊕ P.Q.carrier) :
    (straight W four_pos (pantsGlue P ρ W a) : ℂ) = pantsPlane (pantsPoint P ρ a) := by
  simp [pantsGlue]

/-- Two points have the same image if and only if they have the same place in the plane. -/
theorem pantsGlue_eq_iff (a b : P.Q.carrier ⊕ P.Q.carrier) :
    pantsGlue P ρ W a = pantsGlue P ρ W b ↔ pantsPoint P ρ a = pantsPoint P ρ b := by
  rw [← pantsPlane.injective.eq_iff, ← straight_pantsGlue P ρ W, ← straight_pantsGlue P ρ W,
    Subtype.coe_inj, (straight W four_pos).injective.eq_iff]

/-- The two pairs of pants fill the sphere with four holes. -/
theorem pantsGlue_surjective : Function.Surjective (pantsGlue P ρ W) := fun z => by
  have h : pantsPlane (pantsPlane.symm (straight W four_pos z)) ∈ modelSurface 4 := by
    rw [Homeomorph.apply_symm_apply]
    exact (straight W _ z).2
  have key : ∀ a, pantsPoint P ρ a = pantsPlane.symm (straight W four_pos z) →
      pantsGlue P ρ W a = z := fun a ha => (straight W four_pos).injective (Subtype.ext (by
    rw [straight_pantsGlue, ha, Homeomorph.apply_symm_apply]))
  rcases mem_or_exists_inPants h with h | ⟨w, hw, h⟩
  · refine ⟨.inl (ρ.toHomeomorph.symm (ρ.toHomeomorph.symm ((straight P three_pos).symm
      ⟨_, h⟩))), key _ ?_⟩
    simp [pantsPoint]
  · exact ⟨.inr ((straight P three_pos).symm ⟨w, hw⟩), key _ (by simp [pantsPoint, h])⟩

/-- The smaller pair of pants has its seams on the real axis. -/
theorem im_inPants_eq_zero_iff (w : ℂ) : (inPants w).im = 0 ↔ w.im = 0 := by
  have h : (inPants w).im = 1 / 6 * w.im := by
    rw [inPants, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, zero_add]
  rw [h, mul_eq_zero, or_iff_right (by norm_num)]

variable {ρ} (hρ : IsRot P ρ)

include hρ

/-- The rotation keeps the seams taken together. -/
theorem exists_mem_seamSet_rotate_iff (x : P.Q.carrier) :
    (∃ j, ρ.toHomeomorph x ∈ seamSet P j) ↔ ∃ j, x ∈ seamSet P j := by
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := (finRotate 3).surjective j
    rw [← hρ.seam i] at hj
    obtain ⟨y, hy, hxy⟩ := hj
    exact ⟨i, ρ.toHomeomorph.injective hxy ▸ hy⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, hρ.seam j ▸ mem_image_of_mem _ hj⟩

/-- The seams of the two pairs of pants are those of the sphere with four holes. -/
theorem exists_pantsGlue_mem_seamSet_iff (a : P.Q.carrier ⊕ P.Q.carrier) :
    (∃ j, pantsGlue P ρ W a ∈ seamSet W j) ↔ ∃ j, a.elim id id ∈ seamSet P j := by
  rw [exists_mem_seamSet_iff W four_pos, straight_pantsGlue, im_pantsPlane_eq_zero_iff]
  rcases a with x | y
  · refine (exists_mem_seamSet_iff P three_pos _).symm.trans ?_
    rw [exists_mem_seamSet_rotate_iff P hρ, exists_mem_seamSet_rotate_iff P hρ]
    rfl
  · exact (im_inPants_eq_zero_iff _).trans (exists_mem_seamSet_iff P three_pos _).symm

/-- The place of the circle `j` of the first pair of pants. -/
theorem pantsPoint_inl_param (j : Fin 3) (t : stdPLCircle) :
    pantsPoint P ρ (.inl (P.Q.param (P.Q.numbering j) t)) =
      straightParam 3 (finRotate 3 (finRotate 3 j)) (circ t) := by
  rw [pantsPoint, Sum.elim_inl, hρ.boundary, hρ.boundary, straight_param]

omit hρ in
/-- The place of the circle `j` of the second pair of pants. -/
theorem pantsPoint_inr_param (j : Fin 3) (t : stdPLCircle) :
    pantsPoint P ρ (.inr (P.Q.param (P.Q.numbering j) t)) =
      inPants (straightParam 3 j (circ t)) := by
  rw [pantsPoint, Sum.elim_inr, straight_param]

omit hρ in
/-- A quarter turn of the reflection keeps the unit circle. -/
theorem norm_I_mul_conj (w : Circle) : ‖I * conj (w : ℂ)‖ = 1 := by
  rw [norm_mul, Complex.norm_I, Complex.norm_conj, Circle.norm_coe, one_mul]

omit hρ in
/-- The circles of the plane model with three circles. -/
theorem straightParam_three (w : ℂ) : straightParam 3 0 w = I * w ∧
    straightParam 3 1 w = ((-1 / 3 : ℝ) : ℂ) + ((1 / 6 : ℝ) : ℂ) * (I * conj w) ∧
    straightParam 3 2 w = ((1 / 3 : ℝ) : ℂ) + ((1 / 6 : ℝ) : ℂ) * (I * conj w) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [straightParam, modelCentre, modelRadius]

omit hρ in
/-- The circles of the plane model with four circles. -/
theorem straightParam_four (w : ℂ) : straightParam 4 0 w = I * w ∧
    straightParam 4 1 w = ((-1 / 2 : ℝ) : ℂ) + ((1 / 8 : ℝ) : ℂ) * (I * conj w) ∧
    straightParam 4 2 w = ((0 : ℝ) : ℂ) + ((1 / 8 : ℝ) : ℂ) * (I * conj w) ∧
    straightParam 4 3 w = ((1 / 2 : ℝ) : ℂ) + ((1 / 8 : ℝ) : ℂ) * (I * conj w) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [straightParam, modelCentre, modelRadius]

omit hρ in
/-- The outer circles of the two pairs of pants become those of the model with four circles. -/
theorem pantsPlane_straightParam (w : Circle) :
    pantsPlane (straightParam 3 0 w) = straightParam 4 0 w ∧
    pantsPlane (straightParam 3 1 w) = straightParam 4 1 w ∧
    pantsPlane (inPants (straightParam 3 1 w)) = straightParam 4 2 w ∧
    pantsPlane (inPants (straightParam 3 2 w)) = straightParam 4 3 w := by
  obtain ⟨e0, e1, e2⟩ := straightParam_three (w : ℂ)
  obtain ⟨f0, f1, f2, f3⟩ := straightParam_four (w : ℂ)
  have hw := norm_I_mul_conj w
  have small : ∀ c : ℝ, |c| ≤ 1 / 18 →
      ‖(c : ℂ) + ((1 / 36 : ℝ) : ℂ) * (I * conj (w : ℂ))‖ ≤ 7 / 72 := fun c hc => by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hw, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (show (0 : ℝ) < 1 / 36 by norm_num)]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e0, f0, pantsPlane_outer]
    rw [norm_mul, Complex.norm_I, Circle.norm_coe]
    norm_num
  · rw [e1, f1, pantsPlane_left, add_sub_cancel_left]
    · push_cast
      ring
    · rw [add_sub_cancel_left, norm_mul, hw, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      norm_num
  · have h := small (-1 / 18) (by rw [abs_of_neg] <;> norm_num)
    have e : inPants (straightParam 3 1 w) - ((1 / 3 : ℝ) : ℂ) =
        ((-1 / 18 : ℝ) : ℂ) + ((1 / 36 : ℝ) : ℂ) * (I * conj (w : ℂ)) := by
      rw [inPants, e1]
      push_cast
      ring
    rw [pantsPlane_right (by rwa [e]), e, f2]
    push_cast
    ring
  · have h := small (1 / 18) (by rw [abs_of_pos (by norm_num)])
    have e : inPants (straightParam 3 2 w) - ((1 / 3 : ℝ) : ℂ) =
        ((1 / 18 : ℝ) : ℂ) + ((1 / 36 : ℝ) : ℂ) * (I * conj (w : ℂ)) := by
      rw [inPants, e2]
      push_cast
      ring
    rw [pantsPlane_right (by rwa [e]), e, f3]
    push_cast
    ring

omit hρ in
/-- The circle of the sphere with four holes that comes from an outer circle of the two pairs of
pants (the circles `0`, which are glued, have no such circle; they get the value `0`). -/
def pantsOuterCircle : Fin 3 ⊕ Fin 3 → Fin 4 := Sum.elim ![0, 0, 1] ![0, 2, 3]

/-- The outer circles of the two pairs of pants become those of the sphere with four holes. -/
theorem pantsGlue_param (k : Fin 3 ⊕ Fin 3) (h1 : k ≠ .inl 0) (h2 : k ≠ .inr 0) (t : stdPLCircle) :
    pantsGlue P ρ W (k.map (fun j => P.Q.param (P.Q.numbering j) t)
      (fun j => P.Q.param (P.Q.numbering j) t)) =
        W.Q.param (W.Q.numbering (pantsOuterCircle k)) t := by
  obtain ⟨e0, e1, e2, e3⟩ := pantsPlane_straightParam (circ t)
  refine (straight W four_pos).injective (Subtype.ext ?_)
  rw [straight_pantsGlue, straight_param]
  rcases k with j | j
  · rw [Sum.map_inl, pantsPoint_inl_param P hρ]
    fin_cases j
    · exact absurd rfl h1
    · exact e0
    · exact e1
  · rw [Sum.map_inr, pantsPoint_inr_param P]
    fin_cases j
    · exact absurd rfl h2
    · exact e2
    · exact e3

/-- The circles `0` of the two pairs of pants fall together, one of them reflected. -/
theorem pantsPoint_inl_param_zero (t : stdPLCircle) :
    pantsPoint P ρ (.inl (P.Q.param (P.Q.numbering 0) t)) =
      pantsPoint P ρ (.inr (P.Q.param (P.Q.numbering 0) (stdPLCircle.reflect t))) := by
  obtain ⟨-, -, e2⟩ := straightParam_three (circ t : ℂ)
  obtain ⟨e0, -, -⟩ := straightParam_three (circ (stdPLCircle.reflect t) : ℂ)
  rw [pantsPoint_inl_param P hρ, pantsPoint_inr_param, e0, inPants, CircLaws_h.2.2.2 t,
    Circle.coe_inv_eq_conj]
  exact e2

/-- A common point of the two pairs of pants lies on their circles `0`. -/
theorem exists_param_of_pantsPoint_eq {x y : P.Q.carrier}
    (h : pantsPoint P ρ (.inl x) = pantsPoint P ρ (.inr y)) : ∃ t,
      x = P.Q.param (P.Q.numbering 0) t ∧
        y = P.Q.param (P.Q.numbering 0) (stdPLCircle.reflect t) := by
  set v := (straight P three_pos y).1
  have hv1 : ‖v‖ ≤ 1 := (straight P three_pos y).2.1
  have hx := ((mem_modelSurface_three_iff _).1
    (straight P three_pos (ρ.toHomeomorph (ρ.toHomeomorph x))).2).2.2
  have h' : (straight P three_pos (ρ.toHomeomorph (ρ.toHomeomorph x)) : ℂ) = inPants v := h
  have e := norm_inPants_sub v 0
  rw [Complex.ofReal_zero, sub_zero, show (1 / 3 + 0 / 6 : ℝ) = 1 / 3 by norm_num] at e
  rw [h', e] at hx
  have hv : ‖-I * v‖ = 1 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    linarith
  set w : Circle := ⟨-I * v, mem_sphere_zero_iff_norm.2 hv⟩ with hw
  have hy : y = P.Q.param (P.Q.numbering 0) (P.Q.circle.symm w) := by
    refine (straight P three_pos).injective (Subtype.ext ?_)
    rw [straight_param, ← P.circle_eq, Equiv.apply_symm_apply, (straightParam_three _).1]
    change v = I * (-I * v)
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  refine ⟨stdPLCircle.reflect (P.Q.circle.symm w), ?_, by rwa [stdPLCircle.reflect_reflect]⟩
  have h1 : pantsPoint P ρ (.inl x) = pantsPoint P ρ (.inl (P.Q.param (P.Q.numbering 0)
      (stdPLCircle.reflect (P.Q.circle.symm w)))) := by
    rw [pantsPoint_inl_param_zero P hρ, stdPLCircle.reflect_reflect, ← hy, h]
  exact ρ.toHomeomorph.injective (ρ.toHomeomorph.injective
    ((straight P three_pos).injective (Subtype.ext h1)))

/-- The fibres of the map to the sphere with four holes. -/
theorem pantsGlue_eq_iff_exists (a b : P.Q.carrier ⊕ P.Q.carrier) :
    pantsGlue P ρ W a = pantsGlue P ρ W b ↔ a = b ∨
      (∃ t, a = .inl (P.Q.param (P.Q.numbering 0) t) ∧
        b = .inr (P.Q.param (P.Q.numbering 0) (stdPLCircle.reflect t))) ∨
      ∃ t, a = .inr (P.Q.param (P.Q.numbering 0) (stdPLCircle.reflect t)) ∧
        b = .inl (P.Q.param (P.Q.numbering 0) t) := by
  rw [pantsGlue_eq_iff]
  constructor
  · intro h
    rcases a with x | y <;> rcases b with x' | y'
    · exact .inl (congrArg _ (ρ.toHomeomorph.injective (ρ.toHomeomorph.injective
        ((straight P three_pos).injective (Subtype.ext h)))))
    · obtain ⟨t, rfl, rfl⟩ := exists_param_of_pantsPoint_eq P hρ h
      exact .inr (.inl ⟨t, rfl, rfl⟩)
    · obtain ⟨t, rfl, rfl⟩ := exists_param_of_pantsPoint_eq P hρ h.symm
      exact .inr (.inr ⟨t, rfl, rfl⟩)
    · exact .inl (congrArg _ ((straight P three_pos).injective (Subtype.ext (inPants_injective h))))
  · rintro (rfl | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩)
    · rfl
    · exact pantsPoint_inl_param_zero P hρ t
    · exact (pantsPoint_inl_param_zero P hρ t).symm

omit hρ in
/-- Collars of the pairs of pants become collars of the sphere with four holes. -/
theorem pantsPlane_pol (θ : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    pantsPlane (Pol 3 1 θ s) = Pol 4 1 θ s ∧ pantsPlane (inPants (Pol 3 1 θ s)) = Pol 4 2 θ s := by
  set w := Circle.exp (π / 2 * (θ - s)) with hw
  have e1 : Pol 3 1 θ s = ((-1 / 3 : ℝ) : ℂ) + ((1 / 6 + s / 12 : ℝ) : ℂ) * conj (w : ℂ) := by
    norm_num [Pol, modelCentre, modelRadius, dlt, ← hw]
    ring
  have f1 : Pol 4 1 θ s = ((-1 / 2 : ℝ) : ℂ) + ((1 / 8 + s / 16 : ℝ) : ℂ) * conj (w : ℂ) := by
    norm_num [Pol, modelCentre, modelRadius, dlt, ← hw]
    ring
  have f2 : Pol 4 2 θ s = ((0 : ℝ) : ℂ) + ((1 / 8 + s / 16 : ℝ) : ℂ) * conj (w : ℂ) := by
    norm_num [Pol, modelCentre, modelRadius, dlt, ← hw]
    ring
  have hn : ‖((1 / 6 + s / 12 : ℝ) : ℂ) * conj (w : ℂ)‖ = 1 / 6 + s / 12 := by
    rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hs.1])]
  constructor
  · rw [e1, f1, pantsPlane_left (by rw [add_sub_cancel_left, hn]; linarith [hs.2]),
      add_sub_cancel_left]
    push_cast
    ring
  · have e : inPants (Pol 3 1 θ s) - ((1 / 3 : ℝ) : ℂ) =
        ((-1 / 18 : ℝ) : ℂ) + ((1 / 6 : ℝ) : ℂ) * (((1 / 6 + s / 12 : ℝ) : ℂ) * conj (w : ℂ)) := by
      rw [inPants, e1]
      push_cast
      ring
    rw [pantsPlane_right, e, f2]
    · push_cast
      ring
    · rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, hn, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_neg (by norm_num), abs_of_pos (by norm_num)]
      linarith [hs.2]

/-- The collar of the circle `2` of the first pair of pants. -/
theorem chart_pantsGlue_inl {x : P.Q.carrier} {θ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (P.Q.chart x : ℂ) = Pol 3 2 θ s) :
    (W.Q.chart (pantsGlue P ρ W (.inl x)) : ℂ) = Pol 4 1 θ s := by
  have h1 := (hρ.collar 0 θ s _ hs).1 ((hρ.collar 2 θ s x hs).1 h)
  refine (unshear 4).injective ?_
  rw [← straight_apply W four_pos, straight_pantsGlue, pantsPoint, Sum.elim_inl, straight_apply, h1]
  change pantsPlane (unshear 3 (Pol 3 1 θ s)) = _
  rw [unshear_pol 1 θ s hs, unshear_pol 1 θ s hs]
  exact (pantsPlane_pol _ hs).1

omit hρ in
/-- The collar of the circle `1` of the second pair of pants. -/
theorem chart_pantsGlue_inr {y : P.Q.carrier} {θ s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : (P.Q.chart y : ℂ) = Pol 3 1 θ s) :
    (W.Q.chart (pantsGlue P ρ W (.inr y)) : ℂ) = Pol 4 2 θ s := by
  refine (unshear 4).injective ?_
  rw [← straight_apply W four_pos, straight_pantsGlue, pantsPoint, Sum.elim_inr, straight_apply, h,
    unshear_pol 1 θ s hs, unshear_pol 2 θ s hs]
  exact (pantsPlane_pol _ hs).2

omit hρ in
/-- An injective map of realised standard surfaces that takes the collar of one circle to that of
another, with the same coordinates, respects positive charts. -/
theorem chartClause_of_collar {m n : ℕ} (A : StdS m) (B : StdS n) (g : C(A.Q.carrier, B.Q.carrier))
    (hg : Function.Injective g) (i : Fin m) (j : Fin n)
    (h : ∀ x θ s, s ∈ Icc (0 : ℝ) 1 → (A.Q.chart x : ℂ) = Pol m i θ s →
      (B.Q.chart (g x) : ℂ) = Pol n j θ s) :
    ChartClause A.Q.toExtendedSurface B.Q.toExtendedSurface g := by
  obtain ⟨hA, hA', -⟩ := KnGood_h m i.pos
  have hB := (KnGood_h n j.pos).1
  obtain ⟨c, hc, hcx⟩ := CapClause.mkChart RealFacts_h (Kn m) A.Q.toExtendedSurface A.real hA
    ![vB i 0, vB i 1, vI i 1] (.inl (Gen.c1 i 0 (by decide)))
  obtain ⟨c', hc', hcx'⟩ := CapClause.mkChart RealFacts_h (Kn n) B.Q.toExtendedSurface B.real hB
    ![vB j 0, vB j 1, vI j 1] (.inl (Gen.c1 j 0 (by decide)))
  refine CapClause.finish IsoLaws_h Shrink_h (mapCrit IsoLaws_h Shrink_h) _ _ g hg
    ((TameEx_h _ _ (Kn m) _ A.real hA).1 hA') c c' hc hc' ?_
  have key : g.comp c = c' := by
    ext x
    refine B.Q.chart.injective (Subtype.ext ?_)
    have hx := CapClause.sum3 x
    have h1 := A.polar i 0 (x 0) (x 1) 0 (x 2) (c x) (CapClause.nn x 0) (CapClause.nn x 1) le_rfl
      (CapClause.nn x 2) (by linarith) (by rw [hcx x, Fin.sum_univ_three]; simp)
    have h2 := B.polar j 0 (x 0) (x 1) 0 (x 2) (c' x) (CapClause.nn x 0) (CapClause.nn x 1) le_rfl
      (CapClause.nn x 2) (by linarith) (by rw [hcx' x, Fin.sum_univ_three]; simp)
    rw [h2]
    exact h _ _ _ ⟨by linarith [CapClause.nn x 2], by
      linarith [CapClause.nn x 0, CapClause.nn x 1]⟩ h1
  rw [key]

/-- The map to the sphere with four holes respects positive charts of the first pair of pants. -/
theorem chartClause_pantsGlue_inl : ChartClause P.Q.toExtendedSurface W.Q.toExtendedSurface
    ((pantsGlue P ρ W).comp ⟨Sum.inl, continuous_inl⟩) :=
  chartClause_of_collar P W _ (fun x x' h => by
    rcases (pantsGlue_eq_iff_exists P W hρ _ _).1 h with h | ⟨t, -, h⟩ | ⟨t, h, -⟩
    · exact Sum.inl_injective h
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inl_ne_inr) 2 1 fun _ _ _ hs h => chart_pantsGlue_inl P W hρ hs h

/-- The map to the sphere with four holes respects positive charts of the second pair of pants. -/
theorem chartClause_pantsGlue_inr : ChartClause P.Q.toExtendedSurface W.Q.toExtendedSurface
    ((pantsGlue P ρ W).comp ⟨Sum.inr, continuous_inr⟩) :=
  chartClause_of_collar P W _ (fun x x' h => by
    rcases (pantsGlue_eq_iff_exists P W hρ _ _).1 h with h | ⟨t, h, -⟩ | ⟨t, -, h⟩
    · exact Sum.inr_injective h
    · exact absurd h Sum.inr_ne_inl
    · exact absurd h Sum.inr_ne_inl) 1 2 fun _ _ _ hs h => chart_pantsGlue_inr P W hs h

end ComplementaryLemmas
