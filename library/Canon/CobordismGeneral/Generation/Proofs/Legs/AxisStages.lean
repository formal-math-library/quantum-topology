import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisRetractionEnd
import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisSweep
import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightStandard

/-!
# Stages of a straightening by models with data along the axis

A stage gives a model over each simplex of the star part times the interval.  The models agree on
faces up to changes linear across the axis, have the slope of a birth at births, and their folds
keep the sign of the slope of the given chart.  So a stage is a deformation which keeps the classes.
Retracting the end of a stage onto its birth time gives a stage, and so does moving the birth to
time zero.

## Main definitions

* `CobordismGeneral.Generation.IsAxisStage`: the stages; `IsAxisStage.sweep`: their deformations.
* `CobordismGeneral.Generation.IsAxisStage.retracting`, `centring`: the next stages.

## Main results

* `CobordismGeneral.Generation.IsAxisStage.keepsStarClasses_sweep`.
* `CobordismGeneral.Generation.IsAxisStage.isAxisStage_retracting`, `isAxisStage_centring`.
* `CobordismGeneral.Generation.IsAxisStage.retracting_start`, `centring_start`: the links.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep spanFold)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation

section Model

variable {j m : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']
  {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

/-- **A change linear across the axis moves with the models.** -/
theorem IsLinearChange.translate {Q : CriticalData (j + 2) → Prop}
    {A A' : AxisModel P k m} {Ψ : Coord (j + 2) × P → Coord (j + 2)}
    (hΨ : IsLinearChange p A A' Ψ) (h : IsAxisBirth p Q A) (h' : IsAxisBirth p Q A')
    (c : C(P, ℝ)) (a : Fin (j + 1) → C(P, ℝ)) :
    IsLinearChange p (A.translate p c a) (A'.translate p c a)
      fun q ↦ Ψ (q.1 + Pi.single p (c q.2), q.2) - Pi.single p (c q.2) where
  toIsAxisChange := hΨ.toIsAxisChange.translate h h' c a
  left_eq := congrArg (fun l : C(P, ℝ) ↦ l - c) hΨ.left_eq
  right_eq := congrArg (fun l : C(P, ℝ) ↦ l - c) hΨ.right_eq
  axis X s := by
    rw [← Pi.single_add, hΨ.axis, Pi.single_add, add_sub_cancel_right]
  linear q v hv := by
    have e : ∀ u : Coord (j + 2),
        fibreDeriv (fun q ↦ Ψ (q.1 + Pi.single p (c q.2), q.2) - Pi.single p (c q.2)) (u, q.2) =
          fibreDeriv Ψ (u + Pi.single p (c q.2), q.2) := fun u ↦ by
      change fderiv ℝ (fun y ↦ Ψ (y + Pi.single p (c q.2), q.2) - Pi.single p (c q.2)) u =
        fderiv ℝ (fun y ↦ Ψ (y, q.2)) (u + Pi.single p (c q.2))
      rw [fderiv_sub_const, fderiv_comp_add_right (f := fun y ↦ Ψ (y, q.2))]
    have hl := hΨ.linear (q.1 + Pi.single p (c q.2), q.2) v hv
    simp only [Pi.add_apply, Pi.single_eq_same] at hl
    rw [show q = (q.1, q.2) from rfl, e, e, ← Pi.single_add]
    exact hl

/-- Pullbacks of moved models. -/
theorem AxisModel.translation_comap (A : AxisModel P k m) (c : C(P, ℝ))
    (a : Fin (j + 1) → C(P, ℝ)) (φ : C(P', P)) :
    (A.translation p c a).comap (φ.prodMap (ContinuousMap.id I)) =
      (A.comap φ).translation p (c.comp φ) fun r ↦ (a r).comp φ := by
  have hg : ∀ D : MovingGrid (P × I) k,
      (offsetGrid D (timeOffset ⟨fun z ↦ (z.2 : ℝ) * c z.1, by fun_prop⟩
          fun r ↦ ⟨fun z ↦ (z.2 : ℝ) * a r z.1, by fun_prop⟩)).comap
          (φ.prodMap (ContinuousMap.id I)) =
        offsetGrid (D.comap (φ.prodMap (ContinuousMap.id I)))
          (timeOffset ⟨fun z ↦ (z.2 : ℝ) * c (φ z.1), by fun_prop⟩
            fun r ↦ ⟨fun z ↦ (z.2 : ℝ) * a r (φ z.1), by fun_prop⟩) := fun D ↦ by
    refine MovingGrid.ext_ends (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ ?_)
      (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ ?_) <;>
    · induction r using Fin.lastCases with
      | last => simp [MovingGrid.comap]
      | cast r =>
        by_cases hr : r = Fin.last j <;> simp [MovingGrid.comap, hr]
  simp only [translation, translate, comap, hg]
  rfl

/-- **Moved by nothing a model is unchanged.** -/
theorem AxisModel.translation_zero (A : AxisModel P k m) (c : C(P, ℝ))
    (a : Fin (j + 1) → C(P, ℝ)) : (A.translation p c a).comap (atTime 0) = A := by
  have hg : (offsetGrid (A.grid.comap (⟨Prod.fst, continuous_fst⟩ : C(P × I, P)))
      (timeOffset ⟨fun z ↦ (z.2 : ℝ) * c z.1, by fun_prop⟩
        fun r ↦ ⟨fun z ↦ (z.2 : ℝ) * a r z.1, by fun_prop⟩)).comap (atTime 0) = A.grid := by
    refine MovingGrid.ext_ends (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ ?_)
      (funext₂ fun r i ↦ ContinuousMap.ext fun z ↦ ?_) <;>
    · induction r using Fin.lastCases with
      | last => simp [MovingGrid.comap, atTime]
      | cast r =>
        by_cases hr : r = Fin.last j <;> simp [MovingGrid.comap, atTime, hr]
  obtain ⟨grid, centre, left, right, coords, shift, profile, form, size, place, frame, tilt,
    label, colour⟩ := A
  simp only [translation, translate, comap] at hg ⊢
  simp only [mk.injEq, hg, heq_eq_eq, true_and, and_true]
  simp [atTime]
  exact ⟨ContinuousMap.ext fun _ ↦ rfl, ContinuousMap.ext fun _ ↦ by simp,
    ContinuousMap.ext fun _ ↦ by simp,
    ContinuousMap.ext fun _ ↦ rfl⟩

variable [CompactSpace P] [T2Space P]

/-- Equal models have equal families. -/
theorem IsAxisModel.family_congr_model {A B : AxisModel P k m} (hA : IsAxisModel p A)
    (hB : IsAxisModel p B) (e : A = B) {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) : hA.family g = hB.family g := by
  subst e
  rfl

omit [CompactSpace P] [T2Space P] in
/-- The birth times of the models of a change agree on the values of the lower times there. -/
theorem IsLinearChange.birthShift_eq {Q R : CriticalData (j + 2) → Prop}
    {A A' : AxisModel P k m} {Ψ : Coord (j + 2) × P → Coord (j + 2)}
    (hΨ : IsLinearChange p A A' Ψ) (h : IsAxisBirth p Q A) (h' : IsAxisBirth p R A') :
    h'.birthShift = h.birthShift := funext fun r ↦ by
  unfold IsAxisBirth.birthShift
  split_ifs with hr
  · exact ContinuousMap.ext fun s ↦ by simp [hΨ.birthTime_eq h h', hΨ.shift_eq]
  · rfl

omit [CompactSpace P] [T2Space P] in
/-- The values of the lower times at the birth of a pullback. -/
theorem IsAxisBirth.birthShift_comap {Q : CriticalData (j + 2) → Prop} {A : AxisModel P k m}
    (h : IsAxisBirth p Q A) (φ : C(P', P)) (r : Fin (j + 2)) :
    (h.comap φ).birthShift r = (h.birthShift r).comp φ := by
  unfold IsAxisBirth.birthShift
  split_ifs with hr
  · exact ContinuousMap.ext fun s ↦
      congrArg (fun X ↦ A.shift (X, φ s) ⟨r, hr⟩) (h.birthTime_comap φ s)
  · rfl

end Model

variable {j : ℕ} {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop} {d : Local.Index (j + 2)}

/-- **A stage of a straightening**: models over the simplices of the star part times the interval,
agreeing on faces, with the slope at births and the signs of the slope of the given chart. -/
structure IsAxisStage
    (R : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p Q d : SSet.{0}).obj L → AxisModel
      (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card) : Prop where
  /-- The data along the axis lie in the condition. -/
  birth : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L), IsAxisBirth p Q (R x)
  /-- The models agree on faces up to changes linear across the axis. -/
  face : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : (starPart p Q d : SSet.{0}).obj L),
    ∃ Ψ, IsLinearChange p ((R x).comap ((Canon.TopologicalSimplex.map f.unop).prodMap
      (ContinuousMap.id I))) (R ((starPart p Q d : SSet.{0}).map f x)) Ψ
  /-- The slope at births. -/
  slope : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L) (q),
    ∀ X ∈ spanFold (lastTwoGrid (R x).grid) (R x).profile q,
      deriv (fun Y ↦ (R x).profile (Y, q)) X = 0 → (R x).profileSecond (X, q) = 0 →
        (ofJet ((R x).axisDataAt p (X, q) 0)).IsBirthSlope (p : ℕ)
  /-- Without critical points in the given chart there are none. -/
  rise : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L) (q),
    (∀ X ∈ (starChart x).foldSet q.1, deriv (fun Y ↦ (starChart x).profile (Y, q.1)) X ≠ 0) →
      ∀ X ∈ spanFold (lastTwoGrid (R x).grid) (R x).profile q,
        deriv (fun Y ↦ (R x).profile (Y, q)) X ≠ 0
  /-- Where the given chart descends the fold does. -/
  fall : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L) (q),
    (∃ X ∈ (starChart x).foldSet q.1, deriv (fun Y ↦ (starChart x).profile (Y, q.1)) X < 0) →
      ∃ X ∈ spanFold (lastTwoGrid (R x).grid) (R x).profile q,
        deriv (fun Y ↦ (R x).profile (Y, q)) X < 0

namespace IsAxisStage

variable {R : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p Q d : SSet.{0}).obj L → AxisModel
    (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
    (Bridge.toCanonGamma.obj d.1).card}
  (hR : IsAxisStage R)
include hR

/-- The deformation of a stage. -/
def sweep : Sweep (starPart p Q d : SSet.{0}) ((fieldBord (labelType (j + 2))).obj d) :=
  axisModelSweep (fun _ x ↦ (hR.birth x).toIsAxisModel) fun _ _ f x ↦
    (hR.face f x).imp fun _ h ↦ h.toIsAxisChange

/-- **The deformation of a stage keeps the classes.** -/
theorem keepsStarClasses_sweep (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1)) :
    KeepsStarClasses hR.sweep :=
  keepsStarClasses_axisModelSweep hQ hR.birth
    (fun _ _ f x ↦ (hR.face f x).imp fun _ h ↦ h.toIsAxisChange) hR.slope hR.rise hR.fall

/-- The model at the end. -/
theorem birth_end ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p Q d : SSet.{0}).obj L) :
    IsAxisBirth p Q ((R x).comap (atTime 1)) :=
  (hR.birth x).comap _

/-- The ends agree on faces. -/
theorem face_end ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L')
    (x : (starPart p Q d : SSet.{0}).obj L) :
    ∃ Ψ, IsLinearChange p (((R x).comap (atTime 1)).comap (Canon.TopologicalSimplex.map f.unop))
      ((R ((starPart p Q d : SSet.{0}).map f x)).comap (atTime 1)) Ψ := by
  obtain ⟨Ψ, hΨ⟩ := hR.face f x
  exact ⟨_, hΨ.comap (atTime 1)⟩

/-- **The family at the end** is that of the model at the end. -/
theorem sweep_one {L : SimplexCategoryᵒᵖ} (x : (starPart p Q d : SSet.{0}).obj L) :
    hR.sweep.value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) =
      (hR.birth_end x).family (a := L.unop) (ContinuousMap.id _) :=
  ((hR.birth x).family_comap (atTime 1) (a := L.unop) (ContinuousMap.id _)).symm

/-- The next stage: the end retracted onto the birth time. -/
def retracting : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p Q d : SSet.{0}).obj L → AxisModel
    (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
    (Bridge.toCanonGamma.obj d.1).card :=
  fun _ x ↦ (hR.birth_end x).retraction

/-- **The retraction of the end of a stage is a stage.** -/
theorem isAxisStage_retracting
    (hQ : ∀ J : CriticalData (j + 1 + 1),
      Q J ↔ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) :
    IsAxisStage hR.retracting where
  birth _ x := (hR.birth_end x).isAxisBirth_retraction hQ
  face _ _ f x := by
    obtain ⟨Ψ, hΨ⟩ := hR.face_end f x
    have e := hΨ.retraction ((hR.birth_end x).comap _) (hR.birth_end _)
    rw [(hR.birth_end x).retraction_comap] at e
    exact ⟨_, e⟩
  slope _ x q X hX hd h₂ := by
    have h := hR.birth_end x
    have hX' : X ∈ spanFold (lastTwoGrid ((R x).comap (atTime 1)).grid)
        ((R x).comap (atTime 1)).profile q.1 := (h.spanFold_retraction q).le hX
    refine h.isBirthSlope_retraction hX h₂ ?_
    rw [← h.eq_birthTime hX' h₂]
    exact hR.slope x (q.1, 1) X hX' hd h₂
  rise _ x q hno X hX :=
    hR.rise x (q.1, 1) hno X (((hR.birth_end x).spanFold_retraction q).le hX)
  fall _ x q hneg := by
    obtain ⟨X, hX, hd⟩ := hR.fall x (q.1, 1) hneg
    exact ⟨X, ((hR.birth_end x).spanFold_retraction q).ge hX, hd⟩

/-- **The retraction starts at the end of the stage.** -/
theorem retracting_start
    (hQ : ∀ J : CriticalData (j + 1 + 1),
      Q J ↔ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ))
    {L : SimplexCategoryᵒᵖ} (x : (starPart p Q d : SSet.{0}).obj L) :
    (hR.isAxisStage_retracting hQ).sweep.value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      hR.sweep.value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) :=
  ((hR.birth_end x).family_retraction_zero (a := L.unop) (ContinuousMap.id _)).trans
    (hR.sweep_one x).symm

/-- The next stage: the birth of the end moved to time zero. -/
def centring : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p Q d : SSet.{0}).obj L → AxisModel
    (Canon.TopologicalSimplex L.unop.len × I) (fun r ↦ (d.2.unop r).len)
    (Bridge.toCanonGamma.obj d.1).card :=
  fun _ x ↦ ((R x).comap (atTime 1)).translation p (hR.birth_end x).birthTime
    fun r ↦ (hR.birth_end x).birthShift r.castSucc

/-- **Moving the birth to time zero is a stage.** -/
theorem isAxisStage_centring : IsAxisStage hR.centring where
  birth _ x := (hR.birth_end x).translation _ _
  face L L' f x := by
    obtain ⟨Ψ, hΨ⟩ := hR.face_end f x
    set φ := Canon.TopologicalSimplex.map f.unop
    have h := hR.birth_end x
    have hc : (hR.birth_end ((starPart p Q d : SSet.{0}).map f x)).birthTime =
        h.birthTime.comp φ :=
      (hΨ.birthTime_eq (h.comap φ) (hR.birth_end _)).trans
        (ContinuousMap.ext (h.birthTime_comap φ))
    have ha : ∀ r : Fin (j + 1),
        (hR.birth_end ((starPart p Q d : SSet.{0}).map f x)).birthShift r.castSucc =
          (h.birthShift r.castSucc).comp φ := fun r ↦
      (congrFun (hΨ.birthShift_eq (h.comap φ) (hR.birth_end _)) _).trans
        (h.birthShift_comap φ r.castSucc)
    simp only [centring, hc, ha, AxisModel.translation_comap]
    exact ⟨_, (hΨ.comap (⟨Prod.fst, continuous_fst⟩ : C(Canon.TopologicalSimplex L'.unop.len × I,
      Canon.TopologicalSimplex L'.unop.len))).translate ((h.comap φ).comap _)
        ((hR.birth_end _).comap _) _ _⟩
  slope _ x q X hX hd h₂ := by
    simp only [centring, AxisModel.translation] at hX hd h₂ ⊢
    rw [((hR.birth_end x).comap _).axisDataAt_translate]
    rw [AxisModel.profileSecond_translate] at h₂
    rw [AxisModel.deriv_profile_translate] at hd
    exact hR.slope x (q.1, 1) _ ((AxisModel.mem_spanFold_translate ..).1 hX) hd h₂
  rise _ x q hno X hX := by
    simp only [centring, AxisModel.translation] at hX ⊢
    rw [AxisModel.deriv_profile_translate]
    exact hR.rise x (q.1, 1) hno _ ((AxisModel.mem_spanFold_translate ..).1 hX)
  fall _ x q hneg := by
    obtain ⟨X, hX, hd⟩ := hR.fall x (q.1, 1) hneg
    simp only [centring, AxisModel.translation]
    refine ⟨X - (q.2 : ℝ) * (hR.birth_end x).birthTime q.1, ?_, ?_⟩
    · rw [AxisModel.mem_spanFold_translate]
      simp only [ContinuousMap.coe_mk, sub_add_cancel]
      exact hX
    · rw [AxisModel.deriv_profile_translate]
      simp only [ContinuousMap.coe_mk, sub_add_cancel]
      exact hd

/-- **The move starts at the end of the stage.** -/
theorem centring_start {L : SimplexCategoryᵒᵖ} (x : (starPart p Q d : SSet.{0}).obj L) :
    hR.isAxisStage_centring.sweep.value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 0)) =
      hR.sweep.value x (b := L.unop.len)
        ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)) :=
  (((hR.isAxisStage_centring.birth x).family_comap (atTime 0) (a := L.unop)
    (ContinuousMap.id _)).symm.trans (IsAxisModel.family_congr_model _
      (hR.birth_end x).toIsAxisModel (AxisModel.translation_zero _ _ _) _)).trans
    (hR.sweep_one x).symm

end IsAxisStage

end CobordismGeneral.Generation
