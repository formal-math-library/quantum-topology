import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Standard
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Sweep

/-!
# Quadratic models are homotopic to the standard one

Quadratic data with zero tilt are moved to the standard ones in two halves of the interval: in the
first the intervals, the centre, the form and the two values of the label at the centre move
linearly, in the second the first time is tilted.  For a convex set of values this is a homotopy,
in the families with an extremum form, from a natural family of models to the constant standard
one.

## Main definitions

* `CobordismLow.Sites.QuadraticData.IsAdmissible.toStandard`: the moving data.
* `CobordismLow.Sites.QuadraticFamily`: data natural in the simplices, `QuadraticFamily.map`.
* `CobordismLow.Sites.standardVertex`: the standard family over a point.

## Main results

* `CobordismLow.Sites.QuadraticFamily.isHomotopic_const`.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

set_option maxSynthPendingDepth 3

namespace CobordismLow.Sites

/-- The time that runs through the interval in its first half. -/
def firstHalf : C(I, I) := ⟨fun t ↦ projIcc 0 1 zero_le_one (2 * (t : ℝ)), by fun_prop⟩

/-- The label with given normal and second values. -/
def labelOfValues (H : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ) (n : ℝ × ℝ) : ℝ × ℝ :=
  ((n.1 + (H (Pi.single 0 1) (Pi.single 1 1) + H (Pi.single 1 1) (Pi.single 0 1)) * n.2) /
    (2 * H (Pi.single 1 1) (Pi.single 1 1)), n.2)

/-- The values of the label with given values. -/
theorem normalValues_labelOfValues {H : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hH : H (Pi.single 1 1) (Pi.single 1 1) ≠ 0) (n : ℝ × ℝ) :
    normalValues H (labelOfValues H n) = n := by
  refine Prod.ext ?_ rfl
  simp only [normalValues, labelOfValues]
  field_simp
  ring

/-- The label with the values of a label is that label. -/
theorem labelOfValues_normalValues {H : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ}
    (hH : H (Pi.single 1 1) (Pi.single 1 1) ≠ 0) (l : ℝ × ℝ) :
    labelOfValues H (normalValues H l) = l := by
  refine Prod.ext ?_ rfl
  simp only [normalValues, labelOfValues]
  field_simp
  ring

namespace QuadraticData

variable {P : Type} [TopologicalSpace P] {k : Fin 2 → ℕ} {X : QuadraticData P k} {ε : ℝ}
  {C : Set (ℝ × ℝ)} {θ : ∀ r, Fin (k r + 1) →o Fin 2}

/-- With zero tilt the first time stays in the gap of its intervals. -/
theorem gap_of_tilt_eq_zero {q : (Fin 2 → ℝ) × P} (h₀ : X.tilt q.2 = 0) (j : Fin (k 0 + 1))
    (hhi : θ 0 j = 0 → X.grid.hi 0 j q.2 < X.centre q.2 0)
    (hlo : θ 0 j = 1 → X.centre q.2 0 < X.grid.lo 0 j q.2) :
    (θ 0 j = 0 → X.grid.hi 0 j q.2 < X.times q 0) ∧
      (θ 0 j = 1 → X.times q 0 < X.grid.lo 0 j q.2) := by
  rw [show X.times q 0 = X.centre q.2 0 by simp [times, h₀]]
  exact ⟨hhi, hlo⟩

/-- Data with zero tilt are admissible without a condition on the first time. -/
theorem IsAdmissible.of_tilt_eq_zero (h₀ : ∀ p, X.tilt p = 0)
    (hdef : ∀ p w, w ≠ 0 → 0 < ε * X.form p w w)
    (hθ : ∀ r, θ r 0 = 0 ∧ θ r (Fin.last _) = 1)
    (hhi : ∀ p r j, θ r j = 0 → X.grid.hi r j p < X.centre p r)
    (hlo : ∀ p r j, θ r j = 1 → X.centre p r < X.grid.lo r j p)
    (hC : ∀ p, normalValues (X.form p) (X.label p) ∈ C) : X.IsAdmissible ε C θ :=
  ⟨hdef, hθ, hhi, hlo, fun q _ j ↦ gap_of_tilt_eq_zero (h₀ q.2) j (hhi _ _ j) (hlo _ _ j), hC⟩

variable (X ε) in
/-- The form moving to the standard one. -/
def blendForm : C(P × I, (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) →L[ℝ] ℝ) :=
  ⟨fun q ↦ (1 - (firstHalf q.2 : ℝ)) • X.form q.1 + (firstHalf q.2 : ℝ) • ε • dotForm,
    by fun_prop⟩

/-- The moving form has the sign. -/
theorem IsAdmissible.blendForm_pos (h : X.IsAdmissible ε C θ) (hε : ε = 1 ∨ ε = -1) (q : P × I)
    {w : Fin 2 → ℝ} (hw : w ≠ 0) : 0 < ε * X.blendForm ε q w w := by
  have he : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hval : ε * X.blendForm ε q w w = (1 - (firstHalf q.2 : ℝ)) * (ε * X.form q.1 w w) +
      (firstHalf q.2 : ℝ) * (ε * ε * dotForm w w) := by
    simp [blendForm]
    ring
  rw [hval, he, one_mul]
  rcases (firstHalf q.2).2.1.eq_or_lt with e | e
  · simpa [← e] using h.definite q.1 w hw
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 (firstHalf q.2).2.2) (h.definite q.1 w hw).le)
      (mul_pos e (dotForm_self_pos hw))

/-- The moving form is not zero on the second vector. -/
theorem IsAdmissible.blendForm_ne_zero (h : X.IsAdmissible ε C θ) (hε : ε = 1 ∨ ε = -1)
    (q : P × I) : X.blendForm ε q (Pi.single 1 1) (Pi.single 1 1) ≠ 0 := fun e ↦ by
  have h' := h.blendForm_pos hε q (w := Pi.single 1 1) (by simp)
  rw [e, mul_zero] at h'
  exact h'.false

/-- The data moving to the standard ones. -/
def IsAdmissible.toStandard (h : X.IsAdmissible ε C θ) (hε : ε = 1 ∨ ε = -1) (l : ℝ × ℝ) :
    QuadraticData (P × I) k where
  grid := (X.grid.mix (standardGrid P θ)).comap ((ContinuousMap.id P).prodMap firstHalf)
  centre := ⟨fun q ↦ (1 - (firstHalf q.2 : ℝ)) • X.centre q.1, by fun_prop⟩
  form := X.blendForm ε
  tilt := ⟨fun q ↦ max (2 * (q.2 : ℝ) - 1) 0, by fun_prop⟩
  label := ⟨fun q ↦ labelOfValues (X.blendForm ε q)
      ((1 - (firstHalf q.2 : ℝ)) • normalValues (X.form q.1) (X.label q.1) +
        (firstHalf q.2 : ℝ) • normalValues (ε • dotForm) l), by
    have hd := fun q ↦ mul_ne_zero two_ne_zero (h.blendForm_ne_zero hε q)
    unfold labelOfValues normalValues
    fun_prop (disch := exact hd _)⟩

variable {h : X.IsAdmissible ε C θ} {hε : ε = 1 ∨ ε = -1} {l : ℝ × ℝ}

/-- The moving intervals of slot zero are before the moving centre. -/
theorem IsAdmissible.hi_lt_toStandard {q : P × I} {r : Fin 2} {j : Fin (k r + 1)}
    (e : θ r j = 0) : (h.toStandard hε l).grid.hi r j q < (h.toStandard hε l).centre q r := by
  show (1 - (firstHalf q.2 : ℝ)) * X.grid.hi r j q.1 +
    (firstHalf q.2 : ℝ) * (standardGrid P θ).hi r j q.1 <
      ((1 - (firstHalf q.2 : ℝ)) • X.centre q.1) r
  rcases (firstHalf q.2).2.1.eq_or_lt with e' | e'
  · simp [← e', h.hi_lt q.1 r j e]
  · simp only [standardGrid, Exchange.boxGrid, ContinuousMap.const_apply, e, if_true,
      Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (h.hi_lt q.1 r j e).le
      (sub_nonneg.2 (firstHalf q.2).2.2)]

/-- The moving intervals of slot one are after the moving centre. -/
theorem IsAdmissible.lt_lo_toStandard {q : P × I} {r : Fin 2} {j : Fin (k r + 1)}
    (e : θ r j = 1) : (h.toStandard hε l).centre q r < (h.toStandard hε l).grid.lo r j q := by
  show ((1 - (firstHalf q.2 : ℝ)) • X.centre q.1) r < (1 - (firstHalf q.2 : ℝ)) *
    X.grid.lo r j q.1 + (firstHalf q.2 : ℝ) * (standardGrid P θ).lo r j q.1
  rcases (firstHalf q.2).2.1.eq_or_lt with e' | e'
  · simp [← e', h.lt_lo q.1 r j e]
  · simp only [standardGrid, Exchange.boxGrid, ContinuousMap.const_apply, e, one_ne_zero,
      if_false, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (h.lt_lo q.1 r j e).le
      (sub_nonneg.2 (firstHalf q.2).2.2)]

/-- The moving data are admissible. -/
theorem IsAdmissible.isAdmissible_toStandard (hC : Convex ℝ C)
    (hl : normalValues (ε • dotForm) l ∈ C) : (h.toStandard hε l).IsAdmissible ε C θ where
  definite q w hw := h.blendForm_pos hε q hw
  slot_ends := h.slot_ends
  hi_lt _ _ _ := hi_lt_toStandard
  lt_lo _ _ _ := lt_lo_toStandard
  gap q hq j := by
    obtain ⟨w, p, t⟩ := q
    rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
    · refine gap_of_tilt_eq_zero (X := h.toStandard hε l) ?_ j (fun e ↦ ?_) fun e ↦ ?_
      · exact max_eq_right (by linarith)
      · exact hi_lt_toStandard (q := (p, t)) e
      · exact lt_lo_toStandard (q := (p, t)) e
    · have ht1 : (firstHalf t : ℝ) = 1 := by
        simp [firstHalf, coe_projIcc, show (1 : ℝ) ≤ 2 * t by linarith]
      simp [QuadraticData.times, toStandard, blendForm, MovingGrid.mix, MovingGrid.comap, ht1,
        standardGrid, Exchange.boxGrid, h.slot_ends] at hq ⊢
      have hw := abs_lt.1 (abs_apply_zero_lt_two hε hq)
      have ha : max (2 * (t : ℝ) - 1) 0 ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩
      constructor <;> intro e <;> simp [e] <;> nlinarith [hw.1, hw.2, ha.1, ha.2]
  label_mem q := by
    show normalValues (X.blendForm ε q) (labelOfValues (X.blendForm ε q) _) ∈ C
    rw [normalValues_labelOfValues (h.blendForm_ne_zero hε q)]
    exact hC (h.label_mem q.1) hl (sub_nonneg.2 (firstHalf q.2).2.2) (firstHalf q.2).2.1
      (sub_add_cancel _ _)

/-- At the start the moving data are the given ones. -/
theorem IsAdmissible.sameAt_toStandard_zero {p : P} (h₀ : X.tilt p = 0) :
    (h.toStandard hε l).SameAt (p, 0) X p := by
  have ht : (firstHalf (0 : I) : ℝ) = 0 := by simp [firstHalf]
  have hf : X.blendForm ε (p, 0) = X.form p :=
    ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by simp [blendForm, ht]
  refine ⟨fun r j ↦ ?_, fun r j ↦ ?_, ?_, hf, ?_, ?_⟩
  · simp [toStandard, MovingGrid.mix, MovingGrid.comap, ht]
  · simp [toStandard, MovingGrid.mix, MovingGrid.comap, ht]
  · simp [toStandard, ht]
  · simp [toStandard, h₀]
  · have hH : X.form p (Pi.single 1 1) (Pi.single 1 1) ≠ 0 := hf ▸ h.blendForm_ne_zero hε (p, 0)
    simp [toStandard, ht, hf, labelOfValues_normalValues hH]

/-- At the end the moving data are the standard ones. -/
theorem IsAdmissible.sameAt_toStandard_one {Q : Type} [TopologicalSpace Q] (p : P) (q : Q) :
    (h.toStandard hε l).SameAt (p, 1) (standardData Q θ ε l) q := by
  have ht : (firstHalf (1 : I) : ℝ) = 1 := by norm_num [firstHalf, coe_projIcc]
  have hf : X.blendForm ε (p, 1) = ε • dotForm :=
    ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by simp [blendForm, ht]
  refine ⟨fun r j ↦ ?_, fun r j ↦ ?_, ?_, hf, ?_, ?_⟩
  · simp [toStandard, standardData, standardGrid, Exchange.boxGrid, MovingGrid.mix,
      MovingGrid.comap, ht]
  · simp [toStandard, standardData, standardGrid, Exchange.boxGrid, MovingGrid.mix,
      MovingGrid.comap, ht]
  · simp [toStandard, standardData, ht]
  · norm_num [toStandard, standardData]
  · have hH : (ε • dotForm) (Pi.single 1 1) (Pi.single 1 1) ≠ 0 := by
      simpa [hf] using h.blendForm_ne_zero hε (p, 1)
    simp [toStandard, standardData, ht, hf, labelOfValues_normalValues hH]

/-- Moving data at corresponding parameters agree. -/
theorem IsAdmissible.sameAt_toStandard {Q : Type} [TopologicalSpace Q] {Y : QuadraticData Q k}
    {h' : Y.IsAdmissible ε C θ} {p : P} {q : Q} (e : X.SameAt p Y q) (t : I) :
    (h.toStandard hε l).SameAt (p, t) (h'.toStandard hε l) (q, t) := by
  refine ⟨fun r j ↦ ?_, fun r j ↦ ?_, ?_, ?_, rfl, ?_⟩
  · simp [toStandard, MovingGrid.mix, MovingGrid.comap, standardGrid, Exchange.boxGrid, e.lo_eq]
  · simp [toStandard, MovingGrid.mix, MovingGrid.comap, standardGrid, Exchange.boxGrid, e.hi_eq]
  · simp [toStandard, e.centre_eq]
  · simp [toStandard, blendForm, e.form_eq]
  · simp [toStandard, blendForm, e.form_eq, e.label_eq]

end QuadraticData

variable {d : Local.Index 2} (ε : ℝ) (C : Set (ℝ × ℝ))
  (θ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin 2)

/-- Quadratic data with zero tilt over the simplices of a simplicial set, natural in them. -/
structure QuadraticFamily (K : SSet.{0}) where
  /-- The data over a simplex. -/
  data : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L →
    QuadraticData (Canon.TopologicalSimplex L.unop.len) fun i ↦ (d.2.unop i).len
  /-- They are admissible. -/
  admissible : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), (data x).IsAdmissible ε C θ
  /-- The tilt is zero. -/
  tilt_eq_zero : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L) s, (data x).tilt s = 0
  /-- They are natural. -/
  sameAt : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L) s,
    (data (K.map f x)).SameAt s (data x) (Canon.TopologicalSimplex.map f.unop s)

variable {ε C θ} (β : Fin (Bridge.toCanonGamma.obj d.1).card)

/-- The standard family over a point. -/
def standardVertex (hε : ε = 1 ∨ ε = -1) (hθ : ∀ r, θ r 0 = 0 ∧ θ r (Fin.last _) = 1) {l : ℝ × ℝ}
    (hl : normalValues (ε • dotForm) l ∈ C) : (extremumPart ε C d β θ : SSet.{0}) _⦋0⦌ :=
  ⟨(isAdmissible_standardData (P := Canon.TopologicalSimplex 0) hε hθ hl).labelled β (a := ⦋0⦌)
      (ContinuousMap.id _),
    ((isAdmissible_standardData (P := Canon.TopologicalSimplex 0) hε hθ hl).isExtremumAt β
      (a := ⦋0⦌) (ContinuousMap.id _)).1⟩

namespace QuadraticFamily

variable {K : SSet.{0}} (F : QuadraticFamily ε C θ K)

/-- The families of the models. -/
def map : K ⟶ (extremumPart ε C d β θ : SSet.{0}) where
  app L := ↾fun x ↦ ⟨(F.admissible x).labelled β (a := L.unop) (ContinuousMap.id _),
    ((F.admissible x).isExtremumAt β (a := L.unop) (ContinuousMap.id _)).1⟩
  naturality _ L' f := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext <|
    ((F.admissible (K.map f x)).labelled_congr (F.admissible x) β (a := L'.unop)
      (ContinuousMap.id _) ((ContinuousMap.id _).comp (Canon.TopologicalSimplex.map f.unop))
      (F.sameAt f x)).trans ((F.admissible x).labelled_comp_map β (ContinuousMap.id _) f.unop)

variable {β}

/-- **Natural models are homotopic to the standard one.** -/
theorem isHomotopic_const (hε : ε = 1 ∨ ε = -1) (hθ : ∀ r, θ r 0 = 0 ∧ θ r (Fin.last _) = 1)
    (hC : Convex ℝ C) {l : ℝ × ℝ} (hl : normalValues (ε • dotForm) l ∈ C) :
    Canon.IsHomotopic (F.map β) (SSet.const (standardVertex β hε hθ hl)) := by
  have hA : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L),
      ((F.admissible x).toStandard hε l).IsAdmissible ε C θ :=
    fun L x ↦ (F.admissible x).isAdmissible_toStandard hC hl
  refine ((Sweep.ofPatches (d := d) (A := fun L x ↦ ((F.admissible x).toStandard hε l).patches β)
      (D := fun L x ↦ ((F.admissible x).toStandard hε l).grid)
      (fun _ x _ q ↦ ((F.admissible x).toStandard hε l).label q.2)
      (fun L x ↦ (hA x).isPlaced β)
      (fun L x ↦ ((F.admissible x).toStandard hε l).continuousOn_tag β)
      (fun L L' f x b w ↦ (hA (K.map f x)).labelled_congr (hA x) β (a := ⦋b⦌) w _ fun s ↦
        QuadraticData.IsAdmissible.sameAt_toStandard (F.sameAt f x (w s).1) (w s).2)).lift
      (extremumPart ε C d β θ)
      fun L x b w ↦ ((hA x).isExtremumAt β (a := ⦋b⦌) w).1).isHomotopic
    (fun L x ↦ Subtype.ext ?_) fun L x ↦ Subtype.ext ?_
  · exact (hA x).labelled_congr (F.admissible x) β (a := L.unop) _ (ContinuousMap.id _)
      fun s ↦ QuadraticData.IsAdmissible.sameAt_toStandard_zero (F.tilt_eq_zero x s)
  · exact ((hA x).labelled_congr
      (isAdmissible_standardData (P := Canon.TopologicalSimplex 0) hε hθ hl) β (a := L.unop) _
      ((ContinuousMap.id _).comp (Canon.TopologicalSimplex.map (L.unop.const ⦋0⦌ 0)))
      fun s ↦ QuadraticData.IsAdmissible.sameAt_toStandard_one s _).trans
      ((isAdmissible_standardData (P := Canon.TopologicalSimplex 0) hε hθ hl).labelled_comp_map β
        (ContinuousMap.id _) (L.unop.const ⦋0⦌ 0))

end QuadraticFamily

end CobordismLow.Sites
