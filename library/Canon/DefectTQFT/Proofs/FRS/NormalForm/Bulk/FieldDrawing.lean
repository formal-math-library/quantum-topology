/-
The drawing of a bulk field with its two columns in the cube.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.ModelColumn
import Canon.Lemmas.RibbonGraph.EvalLaws.DiagramFamily
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation

/-!
# The field with its two columns, drawn in the cube

The field is a rectangle in the plane of the centres; two straight ribbons enter and leave it in
the middle, and the two columns, read in the cube, come from the bottom to its outer slots.  All
such drawings on columns with one beginning have one value.

## Main definitions

* `DefectTQFT.FRS.ColumnCurves`: two columns, one from each side.
* `DefectTQFT.FRS.fieldDrawing`: the drawing.

## Main results

* `DefectTQFT.FRS.presentedVal_fieldDrawing_eq`: deformation to target columns keeps the value.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The ribbon of a side of the field. -/
def fieldColumn (above : Bool) : Fin 4 :=
  if above then 0 else 2

/-- The graph of a field: three ribbons into its bottom base, one out of its top base. -/
abbrev fieldGraph : RibbonGraphB where
  ribbons := 4
  coupons := 1
  dir _ := true
  annular _ := false
  legs _ top := if top then [(3, false)] else [(0, true), (1, true), (2, true)]
  legs_nodup _ top := by cases top <;> decide
  legs_disjoint c top c' top' h := by
    obtain rfl : c = c' := Subsingleton.elim (α := Fin 1) _ _
    cases top <;> cases top' <;> first
      | exact absurd rfl h
      | decide
      | simp [List.Disjoint]
  annular_not_leg r e c top h := by simp at h

theorem isFree_fieldGraph (b : Fin 4 × Bool) :
    fieldGraph.IsFree b ↔ (b.1 ≠ 3 ∧ b.2 = false) ∨ (b.1 = 3 ∧ b.2 = true) := by
  obtain ⟨r, e⟩ := b
  simp only [RibbonGraphB.IsFree, fieldGraph, true_and, Fin.forall_fin_one, Bool.forall_bool]
  fin_cases r <;> cases e <;> simp (config := {decide := true})

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {U A V : C}

/-- The colours of a field. -/
def fieldColouring (f : U ⊗ A ⊗ V ⟶ A) : fieldGraph.Colouring C where
  ribbon := ![U, A, V, A]
  coupon _ := eqToHom (by simp [RibbonGraphB.baseColour, fieldGraph, RibbonGraphB.legColour,
      RibbonGraphB.upward, RibbonGraphB.tensorList]) ≫ f ≫
    eqToHom (by simp [RibbonGraphB.baseColour, fieldGraph, RibbonGraphB.legColour,
      RibbonGraphB.upward, RibbonGraphB.tensorList])

/-- The three places at the bottom of the cube. -/
def fieldBottom (U A V : C) : Boundary C where
  pts := {((1 / 2, 3 / 10), (1, 0), U, true), ((1 / 2, 1 / 2), (1, 0), A, true),
    ((1 / 2, 7 / 10), (1, 0), V, true)}
  finite := by simp
  mem_openSquare := by
    rintro a (rfl | rfl | rfl) <;> norm_num [openSquare]
  framing_ne_zero := by
    rintro a (rfl | rfl | rfl) <;> simp
  position_injective := by
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) h <;> first | rfl | norm_num at h

/-- The place at the top of the cube. -/
def fieldTop (A : C) : Boundary C where
  pts := {((1 / 2, 1 / 2), (1, 0), A, true)}
  finite := by simp
  mem_openSquare := by
    rintro a rfl
    norm_num [openSquare]
  framing_ne_zero := by
    rintro a rfl
    simp
  position_injective := by
    rintro a rfl b rfl h
    rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem isCentred_fieldBottom (U A V : C) : (fieldBottom U A V).IsCentred := by
  rintro a (rfl | rfl | rfl) <;> exact ⟨rfl, rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem isCentred_fieldTop (A : C) : (fieldTop A).IsCentred := by
  rintro a rfl
  exact ⟨rfl, rfl⟩

/-- Two columns, one from each side: heights, profiles and framings. -/
structure ColumnCurves (κ s₁ : ℝ) where
  /-- The heights. -/
  height : Bool → ℝ → ℝ
  /-- The profiles. -/
  profile : Bool → ℝ → ℝ
  /-- The framings. -/
  lift : Bool → ℝ → ℝ × ℝ × ℝ
  isModelColumn : ∀ above, IsModelColumn κ above s₁ (height above) (profile above) (lift above)

namespace ColumnCurves

variable {κ s₁ : ℝ} (Q : ColumnCurves κ s₁)

/-- The column in the cube. -/
def curve (above : Bool) (s : ℝ) : ℝ × ℝ × ℝ :=
  cubeCoord κ (columnPath above (Q.height above) (Q.profile above) s)

/-- Its framing in the cube. -/
def curveFraming (above : Bool) (s : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (cubeCoord κ) (columnPath above (Q.height above) (Q.profile above) s)
    (Q.lift above s)

theorem contDiff_curve (above : Bool) : ContDiff ℝ ∞ (Q.curve above) :=
  (contDiff_cubeCoord κ).comp (contDiff_columnPath (Q.isModelColumn above).contDiff_height
    (Q.isModelColumn above).contDiff_profile)

theorem contDiff_curveFraming (above : Bool) : ContDiff ℝ ∞ (Q.curveFraming above) :=
  (((contDiff_cubeCoord κ).fderiv_right (m := ∞) (by simp)).comp (contDiff_columnPath
    (Q.isModelColumn above).contDiff_height (Q.isModelColumn above).contDiff_profile)).clm_apply
      (Q.isModelColumn above).contDiff_framing

theorem deriv_curve (above : Bool) (s : ℝ) :
    deriv (Q.curve above) s =
      fderiv ℝ (cubeCoord κ) (columnPath above (Q.height above) (Q.profile above) s)
        (deriv (columnPath above (Q.height above) (Q.profile above)) s) :=
  fderiv_comp_deriv (l := cubeCoord κ) s ((contDiff_cubeCoord κ).differentiable (by simp) _)
    ((contDiff_columnPath (Q.isModelColumn above).contDiff_height
      (Q.isModelColumn above).contDiff_profile).differentiable (by simp) s)

theorem cubeMap_curve (above : Bool) (s : ℝ) :
    cubeMap κ (Q.curve above s) = columnPath above (Q.height above) (Q.profile above) s :=
  cubeMap_cubeCoord κ _

/-- The derivative of the inverse coordinates inverts that of the cube. -/
theorem fderiv_cubeCoord_fderiv_cubeMap (κ : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (cubeCoord κ) (cubeMap κ p) (fderiv ℝ (cubeMap κ) p v) = v := by
  have := fderiv_comp p ((contDiff_cubeCoord κ).differentiable (by simp) (cubeMap κ p))
    ((contDiff_cubeMap κ).differentiable (by simp) p)
  rw [show cubeCoord κ ∘ cubeMap κ = id from funext (cubeCoord_cubeMap κ), fderiv_id] at this
  exact (DFunLike.congr_fun this v).symm

theorem injective_fderiv_cubeCoord (κ : ℝ) (u : ℝ × ℝ × ℝ) :
    Function.Injective (fderiv ℝ (cubeCoord κ) u) := by
  have := fderiv_comp u ((contDiff_cubeMap κ).differentiable (by simp) (cubeCoord κ u))
    ((contDiff_cubeCoord κ).differentiable (by simp) u)
  rw [show cubeMap κ ∘ cubeCoord κ = id from funext (cubeMap_cubeCoord κ), fderiv_id] at this
  exact Function.LeftInverse.injective
    (g := fderiv ℝ (cubeMap κ) (cubeCoord κ u)) fun v => (DFunLike.congr_fun this v).symm

theorem curve_one (above : Bool) :
    Q.curve above 1 = (1 / 2, (columnSlot above + 1 / 2) / 5, 1 / 2) := by
  simp only [curve, columnPath, (Q.isModelColumn above).height_one,
    (Q.isModelColumn above).profile_one]
  rw [cubeCoord_of_near κ (by norm_num) (by norm_num)]
  norm_num

/-- A column comes to the plane of the field only at its end. -/
theorem height_eq_zero_iff (above : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Q.height above s = 0 ↔ s = 1 := by
  refine ⟨fun h => ?_, fun h => h ▸ (Q.isModelColumn above).height_one⟩
  rcases hs.1.eq_or_lt with rfl | h0
  · rw [(Q.isModelColumn above).height_zero] at h
    cases above <;> norm_num [columnSide] at h
  rcases hs.2.eq_or_lt with rfl | h1
  · rfl
  · have := ((Q.isModelColumn above).inner s ⟨h0, h1⟩).1
    rw [h, mul_zero] at this
    exact absurd this (lt_irrefl _)

/-- The sides of the two columns. -/
theorem height_sign (above : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ columnSide above * Q.height above s ∧ |Q.height above s| ≤ 1 / 4 := by
  have hσ : |columnSide above| = 1 := by cases above <;> norm_num [columnSide]
  rcases hs.1.eq_or_lt with rfl | h0
  · rw [(Q.isModelColumn above).height_zero]
    refine ⟨?_, by rw [abs_div, hσ]; norm_num⟩
    rw [← mul_div_assoc, columnSide_mul_self]; norm_num
  rcases hs.2.eq_or_lt with rfl | h1
  · rw [(Q.isModelColumn above).height_one]
    norm_num
  · obtain ⟨h2, h3⟩ := (Q.isModelColumn above).inner s ⟨h0, h1⟩
    refine ⟨h2.le, ?_⟩
    rw [← abs_of_pos h2, abs_mul, hσ, one_mul] at h3
    exact h3.le

/-- Away from its start a column is inside the cube. -/
theorem curve_mem_openCube (above : Bool) (h₁ : 0 ≤ s₁) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    Q.curve above s ∈ openCube := by
  have hs' := Ioc_subset_Icc_self hs
  have hg0 := (Q.isModelColumn above).nonneg h₁ hs'
  have hg1 := (Q.isModelColumn above).le_one hs'
  simp only [curve, columnPath, openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
  by_cases hlo : |Q.height above s| ≤ 1 / 16
  · rw [cubeCoord_of_near κ hlo hg0]
    obtain ⟨a, b⟩ := abs_le.1 hlo
    cases above <;> simp only [columnSlot, Bool.false_eq_true, if_false, if_true] <;>
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · have hlow : s < s₁ := not_le.1 fun hle => hlo ((Q.isModelColumn above).low s ⟨hle, hs.2⟩)
    have h4 : |Q.height above s| < 1 / 4 := by
      have h1 : s < 1 := lt_of_le_of_ne hs.2 fun e => hlo (by
        rw [e, (Q.isModelColumn above).height_one]; norm_num)
      obtain ⟨h2, h3⟩ := (Q.isModelColumn above).inner s ⟨hs.1, h1⟩
      rw [← abs_of_pos h2, abs_mul] at h3
      cases above <;> simpa [columnSide] using h3
    rw [((Q.isModelColumn above).lead s ⟨hs.1.le, hlow.le⟩).1, mul_zero]
    simp only [cubeCoord, planeSpin, cubeShiftX, cubeShiftY, mul_zero, sub_zero, add_zero,
      zero_sub]
    set η := Q.height above s
    have hu := Real.smoothTransition.nonneg (16 * η - 1)
    have hu' := Real.smoothTransition.le_one (16 * η - 1)
    have hl := Real.smoothTransition.nonneg (-(16 * η) - 1)
    have hl' := Real.smoothTransition.le_one (-(16 * η) - 1)
    have hsum : upperWeight η + lowerWeight η ≤ 1 := by
      rcases le_or_gt η 0 with h | h
      · rw [upperWeight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_add]; exact hl'
      · rw [lowerWeight, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]; exact hu'
    have hμ : |η * (upperWeight η - lowerWeight η)| ≤ |η| := by
      rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨?_, ?_⟩) <;>
        simp only [upperWeight, lowerWeight] <;> linarith
    set x := -(-upperWeight η - 3 * lowerWeight η)
    set z := -(η * (upperWeight η - lowerWeight η))
    have hz : |z| ≤ |η| := by rwa [abs_neg]
    have hd := cubeDepth_mem z
    have hside := abs_le.1 (abs_cubeSide_le x)
    have hp : |cubeSide x * cubeDepth z| ≤ |η| := by
      rw [abs_mul, abs_of_nonneg hd.1]
      exact (mul_le_of_le_one_left hd.1 (abs_cubeSide_le x)).trans (hd.2.trans hz)
    obtain ⟨p1, p2⟩ := abs_lt.1 (hp.trans_lt h4)
    obtain ⟨q1, q2⟩ := abs_lt.1 (hz.trans_lt h4)
    obtain ⟨r1, r2⟩ := abs_lt.1 h4
    have hx : x ∈ Icc 0 (3 : ℝ) := by
      simp only [x, upperWeight, lowerWeight] at hsum ⊢
      constructor <;> linarith
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith [hx.1, hx.2]

end ColumnCurves

/-- A straight ribbon in the middle of the cube. -/
def middleLine (a b : ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2, a + (b - a) * s)

theorem contDiff_middleLine (a b : ℝ) : ContDiff ℝ ∞ (middleLine a b) := by
  unfold middleLine
  fun_prop

variable {κ s₁ : ℝ}

/-- The ribbons of the drawing. -/
def fieldStrand (Q : ColumnCurves κ s₁) : Fin 4 → ℝ → ℝ × ℝ × ℝ :=
  ![Q.curve true, middleLine 0 (1 / 2), Q.curve false, middleLine (9 / 10) 1]

/-- Their framings. -/
def fieldFraming (Q : ColumnCurves κ s₁) : Fin 4 → ℝ → ℝ × ℝ × ℝ :=
  ![Q.curveFraming true, fun _ => (1, 0, 0), Q.curveFraming false, fun _ => (1, 0, 0)]

/-- The square of the field. -/
def fieldPlaque (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, (4 * q.1 + 1 / 2) / 5, 1 / 2 + 2 / 5 * q.2)

theorem fieldStrand_height {Q : ColumnCurves κ s₁} (r : Fin 4) {s : ℝ} (_hs : s ∈ Icc (0 : ℝ) 1) :
    ((cubeMap κ (fieldStrand Q r s)).1 = 0 ∧ (fieldStrand Q r s).1 = 1 / 2 ∧
        (fieldStrand Q r s).2.1 = 1 / 2 ∧ (r = 1 ∨ r = 3)) ∨
      ∃ above, r = fieldColumn above ∧
        (cubeMap κ (fieldStrand Q r s)).1 = Q.height above s := by
  have hmid : ∀ a b : ℝ, (cubeMap κ (middleLine a b s)).1 = 0 := fun a b => by
    show cubeLift (middleLine a b s) = 0
    simp only [cubeLift, middleLine]
    norm_num [cubeSide_two]
  fin_cases r
  · exact Or.inr ⟨true, rfl, congrArg Prod.fst (Q.cubeMap_curve true s)⟩
  · exact Or.inl ⟨hmid _ _, rfl, rfl, Or.inl rfl⟩
  · exact Or.inr ⟨false, rfl, congrArg Prod.fst (Q.cubeMap_curve false s)⟩
  · exact Or.inl ⟨hmid _ _, rfl, rfl, Or.inr rfl⟩

theorem fieldStrand_column (Q : ColumnCurves κ s₁) (above : Bool) :
    fieldStrand Q (fieldColumn above) = Q.curve above := by
  cases above <;> rfl

theorem cubeMap_fieldPlaque (κ : ℝ) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    cubeMap κ (fieldPlaque q) = (0, 4 * q.1, 1 + q.2) := by
  have e : fieldPlaque q = cubeCoord κ (0, 4 * q.1, 1 + q.2) := by
    rw [cubeCoord_of_near κ (by norm_num) (show (0 : ℝ) ≤ 1 + q.2 by linarith [hq.2.1]),
      fieldPlaque]
    refine Prod.ext (by norm_num) (Prod.ext rfl ?_)
    show (1 / 2 + 2 / 5 * q.2 : ℝ) = _
    ring
  rw [e, cubeMap_cubeCoord]

theorem fderiv_fieldPlaque (q v : ℝ × ℝ) :
    fderiv ℝ fieldPlaque q v = (0, 4 / 5 * v.1, 2 / 5 * v.2) := by
  have h : HasFDerivAt fieldPlaque ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod
      (((4 / 5 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((2 / 5 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
    have h1 := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul (4 : ℝ)).add_const (1 / 2 : ℝ)
    have h2 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul (2 / 5 : ℝ)).const_add (1 / 2 : ℝ)
    exact ((hasFDerivAt_const _ _).prodMk ((h1.mul_const (5 : ℝ)⁻¹).prodMk h2)).congr_fderiv
      (by ext <;> (simp; try ring))
  rw [h.fderiv]
  rfl

/-- **The drawing of the field with its columns.** -/
def fieldDrawing (f : U ⊗ A ⊗ V ⟶ A) (Q : ColumnCurves κ s₁) (h₁ : 0 < s₁) :
    Diagram (fieldBottom U A V) (fieldTop A) where
  graph := fieldGraph
  colouring := fieldColouring f
  strand := fieldStrand Q
  framing := fieldFraming Q
  plaque _ := fieldPlaque
  boundary_covered top a ha := by
    have hv : ∀ above, Q.curve above 0 = (1 / 2, if above then 3 / 10 else 7 / 10, 0) := fun ab =>
      by
      show cubeCoord κ (_, columnSlot ab * _, _) = _
      rw [(Q.isModelColumn ab).height_zero, ((Q.isModelColumn ab).lead 0 ⟨le_rfl, h₁.le⟩).1,
        mul_zero, cubeCoord_vertical κ (by cases ab <;> norm_num [columnSide])]
      cases ab <;> norm_num [columnSide]
    cases top
    · rcases ha with rfl | rfl | rfl
      · exact ⟨(0, false), (isFree_fieldGraph _).2 (Or.inl ⟨by decide, rfl⟩), hv true⟩
      · exact ⟨(1, false), (isFree_fieldGraph _).2 (Or.inl ⟨by decide, rfl⟩),
          by simp [fieldStrand, middleLine, level]⟩
      · exact ⟨(2, false), (isFree_fieldGraph _).2 (Or.inl ⟨by decide, rfl⟩), hv false⟩
    · obtain rfl := ha
      exact ⟨(3, true), (isFree_fieldGraph _).2 (Or.inr ⟨rfl, rfl⟩),
        by simp [fieldStrand, middleLine, level]⟩
  plaque_upward _ q _ := by
    rw [fderiv_fieldPlaque]
    norm_num
  strand_contDiff r := by
    fin_cases r
    exacts [Q.contDiff_curve true, contDiff_middleLine _ _,
      Q.contDiff_curve false, contDiff_middleLine _ _]
  framing_contDiff r := by
    fin_cases r
    exacts [Q.contDiff_curveFraming true, contDiff_const, Q.contDiff_curveFraming false,
      contDiff_const]
  plaque_contDiff _ := by unfold fieldPlaque; fun_prop
  framing_independent r s hs := by
    have hcol : ∀ above, LinearIndependent ℝ ![deriv (Q.curve above) s, Q.curveFraming above s] :=
      fun above => by
        have := LinearIndependent.pair_iff.1 ((Q.isModelColumn above).independent s hs)
        rw [Q.deriv_curve, LinearIndependent.pair_iff]
        intro x y e
        rw [ColumnCurves.curveFraming, ← map_smul, ← map_smul, ← map_add] at e
        exact this x y (ColumnCurves.injective_fderiv_cubeCoord κ _ (e.trans (map_zero _).symm))
    have hmid : ∀ a b : ℝ, a ≠ b →
        LinearIndependent ℝ ![deriv (middleLine a b) s, ((1, 0, 0) : ℝ × ℝ × ℝ)] := fun a b hab =>
          by
      have : deriv (middleLine a b) s = (0, 0, b - a) :=
        (((hasDerivAt_const s (1 / 2 : ℝ)).prodMk ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk
          (((hasDerivAt_id s).const_mul (b - a)).const_add a))).congr_deriv (by simp)).deriv
      rw [this, LinearIndependent.pair_iff]
      intro x y e
      simp at e
      exact ⟨e.2.resolve_right (sub_ne_zero.2 hab.symm), e.1⟩
    fin_cases r
    exacts [hcol true, hmid 0 (1 / 2) (by norm_num), hcol false, hmid (9 / 10) 1 (by norm_num)]
  plaque_immersion _ q _ := fun v w e => by
    rw [fderiv_fieldPlaque, fderiv_fieldPlaque] at e
    simp at e
    exact Prod.ext (by linarith [e.1]) (by linarith [e.2])
  annular_periodic r hr := absurd hr (by simp)
  strand_injective r r' s s' hs hs' e := by
    have e' := congrArg (fun p => (cubeMap κ p).1) e
    rcases fieldStrand_height (Q := Q) r hs with ⟨h0, -, -, hr⟩ | ⟨ab, rfl, hab⟩ <;>
      rcases fieldStrand_height (Q := Q) r' hs' with ⟨h0', -, -, hr'⟩ | ⟨ab', rfl, hab'⟩
    · rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;>
        simp only [fieldStrand, middleLine, Prod.mk.injEq, Matrix.cons_val] at e <;>
        first
          | exact ⟨rfl, Or.inl (by linarith [e.2.2])⟩
          | (exfalso; linarith [e.2.2, hs.1, hs.2, hs'.1, hs'.2])
    · simp only [h0, hab'] at e'
      obtain rfl := (Q.height_eq_zero_iff ab' hs').1 e'.symm
      rw [fieldStrand_column, Q.curve_one] at e
      rcases hr with rfl | rfl <;>
        simp only [fieldStrand, middleLine, Matrix.cons_val, Prod.mk.injEq] at e <;>
        exact absurd (by linarith [e.2.1]) (columnSlot_ne_two ab')
    · simp only [h0', hab] at e'
      obtain rfl := (Q.height_eq_zero_iff ab hs).1 e'
      rw [fieldStrand_column, Q.curve_one] at e
      rcases hr' with rfl | rfl <;>
        simp only [fieldStrand, middleLine, Matrix.cons_val, Prod.mk.injEq] at e <;>
        exact absurd (by linarith [e.2.1]) (columnSlot_ne_two ab)
    · rw [fieldStrand_column, fieldStrand_column] at e
      have em := congrArg (cubeMap κ) e
      rw [Q.cubeMap_curve, Q.cubeMap_curve] at em
      have hab2 : ab = ab' := by
        have h0 : Q.height ab s = Q.height ab' s' := congrArg Prod.fst em
        by_contra hne
        have h1 := (Q.height_sign ab hs).1
        have h2 := (Q.height_sign ab' hs').1
        have hz : Q.height ab s = 0 := by
          cases ab <;> cases ab' <;> first
            | exact absurd rfl hne
            | (simp [columnSide] at h1 h2; linarith)
        obtain rfl := (Q.height_eq_zero_iff ab hs).1 hz
        obtain rfl := (Q.height_eq_zero_iff ab' hs').1 (h0 ▸ hz)
        rw [Q.curve_one, Q.curve_one] at e
        cases ab <;> cases ab' <;> first
          | exact hne rfl
          | norm_num [columnSlot] at e
      subst hab2
      exact ⟨rfl, Or.inl ((Q.isModelColumn ab).injOn hs hs' em)⟩
  plaque_injective c c' q q' _ _ e := by
    refine ⟨Subsingleton.elim (α := Fin 1) _ _, ?_⟩
    simp only [fieldPlaque, Prod.mk.injEq] at e
    exact Prod.ext (by linarith [e.2.1]) (by linarith [e.2.2])
  strand_plaque r c s q hs hq e := by
    have e' := congrArg (fun p => (cubeMap κ p).1) e
    simp only [cubeMap_fieldPlaque κ hq] at e'
    rcases fieldStrand_height (Q := Q) r hs with ⟨-, -, -, hr⟩ | ⟨ab, rfl, hab⟩
    · rcases hr with rfl | rfl <;>
        simp only [fieldStrand, middleLine, fieldPlaque, Matrix.cons_val, Prod.mk.injEq] at e
      · exact ⟨true, false, by simp [fieldGraph], by simp [level]; linarith [hq.2.1, hs.2, e.2.2],
          by simp [level]; linarith [hq.2.1, hs.2, e.2.2]⟩
      · exact ⟨false, true, by simp [fieldGraph], by simp [level]; linarith [hq.2.2, hs.1, e.2.2],
          by simp [level]; linarith [hq.2.2, hs.1, e.2.2]⟩
    · rw [hab] at e'
      obtain rfl := (Q.height_eq_zero_iff ab hs).1 e'
      rw [fieldStrand_column, Q.curve_one] at e
      simp only [fieldPlaque, Prod.mk.injEq] at e
      exact ⟨true, false, by cases ab <;> simp [fieldGraph, fieldColumn], by simp [level],
        by simp [level]; linarith [e.2.2]⟩
  legs_attached c top := by
    cases top
    · refine ⟨[1 / 4, 1 / 2, 3 / 4], by norm_num [List.sortedLT_iff_pairwise],
        by norm_num, ?_⟩
      have hcol : ∀ above, IsLegAt (Q.curve above) (Q.curveFraming above) fieldPlaque true false
          (columnSlot above / 4) := fun above => by
        have h := Q.isModelColumn above
        have hev : cubeCoord κ =ᶠ[𝓝 (columnPath above (Q.height above) (Q.profile above) 1)]
            fun u => (1 / 2 + u.1, (u.2.1 + 1 / 2) / 5, (u.2.2 + 1 / 4) * (2 / 5)) := by
          filter_upwards [(isOpen_Ioo.prod (isOpen_univ.prod (isOpen_Ioi (a := (0 : ℝ))))).mem_nhds
            (show columnPath above (Q.height above) (Q.profile above) 1 ∈
              Ioo (-(1 / 16) : ℝ) (1 / 16) ×ˢ univ ×ˢ Ioi 0 by
              simp [columnPath, h.height_one, h.profile_one])] with u hu
          exact cubeCoord_of_near κ (abs_le.2 ⟨hu.1.1.le, hu.1.2.le⟩) (le_of_lt hu.2.2)
        have hd : ∀ v, fderiv ℝ (cubeCoord κ)
            (columnPath above (Q.height above) (Q.profile above) 1) v =
              (v.1, v.2.1 / 5, v.2.2 * (2 / 5)) := fun v => by
          have hL : HasFDerivAt (fun u : ℝ × ℝ × ℝ =>
              (1 / 2 + u.1, (u.2.1 + 1 / 2) / 5, (u.2.2 + 1 / 4) * (2 / 5)))
              ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
                (((5 : ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
                  (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
                  ((2 / 5 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
                    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
              (columnPath above (Q.height above) (Q.profile above) 1) := by
            refine (((hasFDerivAt_fst.const_add (1 / 2 : ℝ))).prodMk
              (((hasFDerivAt_fst.comp _ hasFDerivAt_snd).add_const (1 / 2 : ℝ)).mul_const
                (5 : ℝ)⁻¹ |>.prodMk (((hasFDerivAt_snd.comp _ hasFDerivAt_snd).add_const
                  (1 / 4 : ℝ)).mul_const (2 / 5 : ℝ)))).congr_fderiv ?_
            ext <;> simp
          rw [hev.fderiv_eq, hL.fderiv]
          simp [div_eq_inv_mul, mul_comm]
        refine ⟨?_, ⟨-(columnSlot above * deriv (Q.profile above) 1) / 4, deriv (Q.profile above) 1,
          h.deriv_profile_one, ?_⟩, ?_⟩
        · simp only [level, if_true, Bool.false_eq_true, if_false, Q.curve_one, fieldPlaque]
          ring_nf
        · simp only [level, if_true, Q.deriv_curve, hd, fderiv_fieldPlaque,
            (hasDerivAt_columnPath h.contDiff_height h.contDiff_profile 1).deriv,
            h.deriv_height_one]
          simp [outward]
          ring
        · simp only [level, if_true, ColumnCurves.curveFraming, hd, fderiv_fieldPlaque,
            h.framing_one.1]
          simp [det3]
          have := h.framing_one.2
          nlinarith
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
      · simpa [columnSlot, fieldStrand, fieldFraming] using hcol true
      · refine ⟨?_, ⟨0, 5 / 4, by norm_num, ?_⟩, ?_⟩
        · simp [fieldStrand, middleLine, fieldPlaque, level]
          norm_num
        · have hm : deriv (middleLine 0 (1 / 2)) 1 = (0, 0, 1 / 2) :=
            (((hasDerivAt_const (1 : ℝ) (1 / 2 : ℝ)).prodMk
              ((hasDerivAt_const (1 : ℝ) (1 / 2 : ℝ)).prodMk
              (((hasDerivAt_id (1 : ℝ)).const_mul ((1 : ℝ) / 2 - 0)).const_add
                (0 : ℝ)))).congr_deriv
                (by simp)).deriv
          simp [fieldStrand, level, outward, fderiv_fieldPlaque]
          simp only [one_div] at hm
          rw [hm]
          norm_num
        · simp [fieldFraming, det3, fderiv_fieldPlaque]
      · simpa [columnSlot, fieldStrand, fieldFraming] using hcol false
    · refine ⟨[1 / 2], by simp [List.sortedLT_iff_pairwise], by norm_num, ?_⟩
      refine List.Forall₂.cons ⟨?_, ⟨0, 1 / 4, by norm_num, ?_⟩, ?_⟩ List.Forall₂.nil
      · simp [fieldStrand, middleLine, fieldPlaque, level]
        norm_num
      · have hm : deriv (middleLine (9 / 10) 1) 0 = (0, 0, 1 / 10) :=
          (((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).prodMk
            ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).prodMk
            (((hasDerivAt_id (0 : ℝ)).const_mul ((1 : ℝ) - 9 / 10)).const_add
              (9 / 10 : ℝ)))).congr_deriv
              (by norm_num)).deriv
        simp [fieldStrand, level, outward, hm, fderiv_fieldPlaque]
        norm_num
      · simp [fieldFraming, det3, fderiv_fieldPlaque]
  strand_mem_openCube r s hs hfree := by
    have hne0 : r ≠ 3 → s ≠ 0 := fun hr =>
      hfree false ((isFree_fieldGraph _).2 (Or.inl ⟨hr, rfl⟩))
    rcases fieldStrand_height (Q := Q) r hs with ⟨-, -, -, hr⟩ | ⟨ab, rfl, -⟩
    · rcases hr with rfl | rfl
      · have := lt_of_le_of_ne hs.1 (hne0 (by decide)).symm
        simp [fieldStrand, middleLine, openCube, openSquare]
        norm_num
        exact ⟨by linarith, by linarith [hs.2]⟩
      · have := lt_of_le_of_ne hs.2 (hfree true ((isFree_fieldGraph _).2 (Or.inr ⟨rfl, rfl⟩)))
        simp [fieldStrand, middleLine, openCube, openSquare]
        norm_num
        exact ⟨by linarith [hs.1], by linarith⟩
    · rw [fieldStrand_column]
      exact Q.curve_mem_openCube ab h₁.le
        ⟨lt_of_le_of_ne hs.1 (hne0 (by cases ab <;> decide)).symm, hs.2⟩
  plaque_mem_openCube _ q hq := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    simp only [fieldPlaque, openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  free_end := by
    rintro ⟨r, e⟩ hb
    have hcol : ∀ above, (fieldColouring f).ribbon (fieldColumn above) =
        (if above then U else V) :=
      fun above => by cases above <;> rfl
    rcases (isFree_fieldGraph _).1 hb with ⟨hr, rfl⟩ | ⟨rfl, rfl⟩
    · have hc : r = 1 ∨ ∃ above, r = fieldColumn above := by
        fin_cases r
        exacts [Or.inr ⟨true, rfl⟩, Or.inl rfl, Or.inr ⟨false, rfl⟩, absurd rfl hr]
      rcases hc with rfl | ⟨above, rfl⟩
      · refine ⟨false, ((1 / 2, 1 / 2), (1, 0), A, true), Or.inr (Or.inl rfl), rfl, rfl, ?_, ?_, ?_⟩
        · simp [fieldStrand, middleLine, level]
        · simp [fieldFraming]
        · exact Eventually.of_forall fun s => ⟨rfl, rfl, rfl⟩
      · have h := Q.isModelColumn above
        have hnhds : ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), Q.curve above s =
              (1 / 2, if above then 3 / 10 else 7 / 10, (1 / 4 - |Q.height above s|) * (2 / 5)) ∧
            Q.curveFraming above s = (1, 0, 0) := by
          have hlarge : ∀ᶠ s in 𝓝[Icc 0 1] (0 : ℝ), 1 / 8 < columnSide above * Q.height above s :=
            mem_nhdsWithin_of_mem_nhds (((h.contDiff_height.continuous.const_mul _).isOpen_preimage
              _ isOpen_Ioi).mem_nhds (show (1 / 8 : ℝ) < columnSide above * Q.height above 0 by
                rw [h.height_zero, ← mul_div_assoc, columnSide_mul_self]; norm_num))
          filter_upwards [hlarge, h.framing_start, self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h₁)] with s hs hn hsI hlt
          have hg : Q.profile above s = 0 := (h.lead s ⟨hsI.1, le_of_lt hlt⟩).1
          have hw : columnPath above (Q.height above) (Q.profile above) s =
              (Q.height above s, 0, 0) := by simp [columnPath, hg]
          have h8 : 1 / 8 ≤ |Q.height above s| := by
            refine (hs.le.trans (le_abs_self _)).trans_eq ?_
            cases above <;> simp [columnSide]
          refine ⟨?_, ?_⟩
          · rw [ColumnCurves.curve, hw, cubeCoord_vertical κ h8]
            cases above <;> simp [columnSide] at hs <;> simp <;> (try intro) <;> linarith
          · rw [ColumnCurves.curveFraming, hw, hn, viewerVec]
            conv_lhs => arg 1; arg 3; rw [← cubeMap_cubeCoord κ (Q.height above s, 0, 0)]
            exact ColumnCurves.fderiv_cubeCoord_fderiv_cubeMap κ _ _
        obtain ⟨hc0, hf0⟩ := hnhds.self_of_nhdsWithin (left_mem_Icc.2 zero_le_one)
        refine ⟨false, ((1 / 2, if above then 3 / 10 else 7 / 10), (1, 0),
          (if above then U else V), true), ?_, hcol above, ?_, ?_, ?_, ?_⟩
        · cases above <;> simp [fieldBottom]
        · cases above <;> rfl
        · simp only [fieldStrand_column, level, Bool.false_eq_true, if_false, hc0, h.height_zero]
          cases above <;> norm_num [columnSide]
        · cases above <;> simpa [fieldFraming, fieldColumn, level] using hf0
        · filter_upwards [hnhds] with s hs
          cases above <;>
            simp_all [fieldStrand, fieldFraming, fieldColumn, level]
    · refine ⟨true, ((1 / 2, 1 / 2), (1, 0), A, true), rfl, rfl, rfl, ?_, ?_, ?_⟩
      · simp [fieldStrand, middleLine, level]
      · simp [fieldFraming]
      · exact Eventually.of_forall fun s => ⟨rfl, rfl, rfl⟩

/-- The columns are deformed to target columns at the amounts `A` of the curves and `B` of the
framings. -/
def ColumnCurves.deform (Q Q' : ColumnCurves κ s₁)
    (hQ' : ∀ ab, IsTargetColumn κ ab s₁ (Q'.height ab) (Q'.profile ab) (Q'.lift ab))
    (h₁ : 0 < s₁) (h₁' : s₁ < 1) (he : ∀ ab, ∀ s ∈ Icc 0 s₁, Q.height ab s = Q'.height ab s)
    (t : ℝ) : ColumnCurves κ s₁ where
  height ab s := (1 - Real.smoothTransition (2 * t - 1)) * Q.height ab s +
    Real.smoothTransition (2 * t - 1) * Q'.height ab s
  profile ab s := (1 - Real.smoothTransition (2 * t - 1)) * Q.profile ab s +
    Real.smoothTransition (2 * t - 1) * Q'.profile ab s
  lift ab s := (1 - Real.smoothTransition (2 * t)) • Q.lift ab s +
    Real.smoothTransition (2 * t) • Q'.lift ab s
  isModelColumn ab := (Q.isModelColumn ab).deform (hQ' ab) h₁ h₁' (he ab)
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ fun hA =>
      Real.smoothTransition.one_of_one_le (by
        by_contra hlt
        rw [Real.smoothTransition.zero_of_nonpos (by linarith)] at hA
        exact lt_irrefl _ hA)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Deforming the columns to target columns keeps the value.** -/
theorem presentedVal_fieldDrawing_eq (hθ : TensorCat.IsRibbon θ) (f : U ⊗ A ⊗ V ⟶ A)
    (Q Q' : ColumnCurves κ s₁)
    (hQ' : ∀ ab, IsTargetColumn κ ab s₁ (Q'.height ab) (Q'.profile ab) (Q'.lift ab))
    (h₁ : 0 < s₁) (h₁' : s₁ < 1) (he : ∀ ab, ∀ s ∈ Icc 0 s₁, Q.height ab s = Q'.height ab s) :
    (fieldDrawing f Q h₁).presentedVal hθ (isCentred_fieldBottom U A V) (isCentred_fieldTop A) =
      (fieldDrawing f Q' h₁).presentedVal hθ (isCentred_fieldBottom U A V) (isCentred_fieldTop A) :=
        by
  let Qt : ℝ → ColumnCurves κ s₁ := fun t => Q.deform Q' hQ' h₁ h₁' he t
  have hc : ∀ (F G : ℝ → ℝ) (a : ℝ), ContDiff ℝ ∞ F → ContDiff ℝ ∞ G →
      ContDiff ℝ ∞ fun z : ℝ × ℝ => (1 - Real.smoothTransition (2 * z.1 - a)) * F z.2 +
        Real.smoothTransition (2 * z.1 - a) * G z.2 := fun F G a hF hG => by
    have : ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.smoothTransition (2 * z.1 - a) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact ((contDiff_const.sub this).mul (hF.comp contDiff_snd)).add
      (this.mul (hG.comp contDiff_snd))
  have hpath : ∀ ab, ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      columnPath ab ((Qt z.1).height ab) ((Qt z.1).profile ab) z.2 := fun ab => by
    have h1 := hc _ _ 1 (Q.isModelColumn ab).contDiff_height (Q'.isModelColumn ab).contDiff_height
    have h2 := hc _ _ 1 (Q.isModelColumn ab).contDiff_profile (Q'.isModelColumn ab).contDiff_profile
    exact h1.prodMk ((contDiff_const.mul h2).prodMk h2)
  have hstrand : ∀ r : Fin 4, ContDiff ℝ ∞ fun z : ℝ × ℝ => fieldStrand (Qt z.1) r z.2 := by
    intro r
    fin_cases r
    exacts [(contDiff_cubeCoord κ).comp (hpath true),
      (contDiff_middleLine _ _).comp contDiff_snd,
      (contDiff_cubeCoord κ).comp (hpath false), (contDiff_middleLine _ _).comp contDiff_snd]
  have hframe : ∀ r : Fin 4, ContDiff ℝ ∞ fun z : ℝ × ℝ => fieldFraming (Qt z.1) r z.2 := by
    have hn : ∀ ab, ContDiff ℝ ∞ fun z : ℝ × ℝ => (Qt z.1).lift ab z.2 := fun ab => by
      have hb : ContDiff ℝ ∞ fun z : ℝ × ℝ => Real.smoothTransition (2 * z.1) :=
        Real.smoothTransition.contDiff.comp (by fun_prop)
      exact ((contDiff_const.sub hb).smul
        ((Q.isModelColumn ab).contDiff_framing.comp contDiff_snd)).add
          (hb.smul ((Q'.isModelColumn ab).contDiff_framing.comp contDiff_snd))
    intro r
    fin_cases r
    exacts [(((contDiff_cubeCoord κ).fderiv_right (m := ∞) (by simp)).comp (hpath true)).clm_apply
        (hn true), contDiff_const,
      (((contDiff_cubeCoord κ).fderiv_right (m := ∞) (by simp)).comp (hpath false)).clm_apply
        (hn false), contDiff_const]
  let F : Diagram.Family (fieldBottom U A V) (fieldTop A) univ :=
    { graph := fieldGraph
      colouring := fieldColouring f
      strand := fun r z => fieldStrand (Qt z.1) r z.2
      framing := fun r z => fieldFraming (Qt z.1) r z.2
      plaque := fun _ z => fieldPlaque z.2
      strand_contDiffOn := fun r => (hstrand r).contDiffOn
      framing_contDiffOn := fun r => (hframe r).contDiffOn
      plaque_contDiffOn := fun _ => by unfold fieldPlaque; exact ContDiff.contDiffOn (by fun_prop)
      exists_diagram := fun t _ => ⟨fieldDrawing f (Qt t) h₁, rfl⟩ }
  have hQ0 : Qt 0 = Q := by
    cases Q
    simp [Qt, ColumnCurves.deform, Real.smoothTransition.zero_of_nonpos]
  have hQ1 : Qt 1 = Q' := by
    cases Q'
    simp [Qt, ColumnCurves.deform]
    norm_num [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)]
  have e : ∀ t, fieldDrawing f (Qt t) h₁ = F.diagram t (mem_univ t) := fun t =>
    F.eq_diagram _ rfl
  rw [← hQ0, ← hQ1, e, e]
  exact Diagram.Family.presentedVal_eq hθ (isCentred_fieldBottom U A V) (isCentred_fieldTop A) univ
    F isOpen_univ ordConnected_univ (fun _ => rfl) 0 1 (mem_univ _) (mem_univ _)

end DefectTQFT.FRS

end
