import Canon.CobordismProgram.Wall.Proofs.Planar.Standardisation
import Canon.CobordismProgram.Wall.Proofs.Sides.Translation
import Canon.CobordismProgram.Wall.Proofs.Planar.Excision
import Canon.CobordismGeneral.Values.Proofs.Overlap.Cone

/-!
# Planar surfaces on one side of the wall

The pairs of times with positive determinant whose last times avoid the downward ray contract to
the standard pair: the last times go linearly to `(0, 1)` and the first times keep linearly moving
coefficients along them and their rotation.  So sheets with such times, anywhere or on one side of
the wall, are the point.  As one side of the wall is all surfaces, targets in which framed
theories are objects do not see the difference between the planar surfaces on one side and all
surfaces on that side.

## Main definitions

* `CobordismProgram.Walls.Planar.upperShape`: the shape of these sheets.
* `CobordismProgram.Walls.Planar.halfPlanar ε`: planar on one side of the wall.

## Main results

* `CobordismProgram.Walls.Planar.isWeakEquivalence_precomp_halfPlanar`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat HigherBord
open CobordismLow (Opens.fieldBord objectIndex)
open CobordismLow.Tower (PointProperty IsPointProperty pointSub singleSub)
open CobordismLow.Slices (elementMap)
open CobordismGeneral.Slices (lastTimes)
open CobordismProgram.Excision (Side sideSub)

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow

/-- Pairs of times with positive determinant and last times off the downward ray. -/
def upperTimes : Set (Fin 2 → Fin 2 → ℝ) :=
  {A | 0 < A 0 0 * A 1 1 - A 1 0 * A 0 1 ∧ (A 0 1 ≠ 0 ∨ 0 < A 1 1)}

/-- The last times on the way to `(0, 1)`. -/
def upperLast (t : unitInterval) (A : Fin 2 → Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(1 - (t : ℝ)) * A 0 1, (1 - (t : ℝ)) * A 1 1 + t]

/-- The coefficient of the first times along the rotated last times, on the way to one. -/
def upperTurn (t : unitInterval) (A : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (1 - (t : ℝ)) * ((A 0 0 * A 1 1 - A 1 0 * A 0 1) / (A 0 1 ^ 2 + A 1 1 ^ 2)) + t

/-- The coefficient of the first times along the last times, on the way to zero. -/
def upperAlong (t : unitInterval) (A : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (1 - (t : ℝ)) * ((A 0 0 * A 0 1 + A 1 0 * A 1 1) / (A 0 1 ^ 2 + A 1 1 ^ 2))

/-- The path from a pair of times to the standard one. -/
def upperPath (t : unitInterval) (A : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![upperTurn t A * upperLast t A 1 + upperAlong t A * upperLast t A 0, upperLast t A 0],
    ![-upperTurn t A * upperLast t A 0 + upperAlong t A * upperLast t A 1, upperLast t A 1]]

/-- The last times of such a pair are not zero. -/
theorem last_sq_pos {A : Fin 2 → Fin 2 → ℝ} (hA : A ∈ upperTimes) :
    0 < A 0 1 ^ 2 + A 1 1 ^ 2 := by
  rcases hA.2 with h | h <;> positivity

/-- The last times stay off the downward ray on the way. -/
theorem upperLast_ne {A : Fin 2 → Fin 2 → ℝ} (hA : A ∈ upperTimes) (t : unitInterval) :
    upperLast t A 0 ≠ 0 ∨ 0 < upperLast t A 1 := by
  rcases t.2.2.eq_or_lt with ht | ht
  · exact Or.inr (by simp [upperLast, ht])
  · have h1 : (0 : ℝ) < 1 - t := sub_pos.2 ht
    rcases eq_or_ne (A 0 1) 0 with h0 | h0
    · refine Or.inr ?_
      have := hA.2.resolve_left (not_not.2 h0)
      have := mul_pos h1 this
      simp only [upperLast, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith [t.2.1]
    · exact Or.inl (by simp [upperLast, h1.ne', h0])

/-- The path stays in the pairs of times. -/
theorem upperPath_mem (t : unitInterval) : MapsTo (upperPath t) upperTimes upperTimes := by
  intro A hA
  have hα : 0 < upperTurn t A := by
    have h := div_pos hA.1 (last_sq_pos hA)
    rcases t.2.1.eq_or_lt with ht | ht
    · simp [upperTurn, ← ht, h]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) h.le) ht
  have hb : 0 < upperLast t A 0 ^ 2 + upperLast t A 1 ^ 2 := by
    rcases upperLast_ne hA t with h | h <;> positivity
  refine ⟨?_, upperLast_ne hA t⟩
  simp only [upperPath, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [mul_pos hα hb]

/-- The path is continuous. -/
theorem continuousOn_upperPath :
    ContinuousOn (fun x : unitInterval × (Fin 2 → Fin 2 → ℝ) ↦ upperPath x.1 x.2)
      (univ ×ˢ upperTimes) := by
  have hc : ∀ i j, Continuous fun x : unitInterval × (Fin 2 → Fin 2 → ℝ) ↦ x.2 i j :=
    fun i j ↦ by fun_prop
  have ht : Continuous fun x : unitInterval × (Fin 2 → Fin 2 → ℝ) ↦ (x.1 : ℝ) := by fun_prop
  have hb : ∀ x ∈ (univ ×ˢ upperTimes : Set (unitInterval × (Fin 2 → Fin 2 → ℝ))),
      x.2 0 1 ^ 2 + x.2 1 1 ^ 2 ≠ 0 := fun x hx ↦ (last_sq_pos hx.2).ne'
  have hα : ContinuousOn (fun x : unitInterval × (Fin 2 → Fin 2 → ℝ) ↦ upperTurn x.1 x.2)
      (univ ×ˢ upperTimes) := by
    unfold upperTurn
    fun_prop (disch := assumption)
  have hβ : ContinuousOn (fun x : unitInterval × (Fin 2 → Fin 2 → ℝ) ↦ upperAlong x.1 x.2)
      (univ ×ˢ upperTimes) := by
    unfold upperAlong
    fun_prop (disch := assumption)
  have h0 : Continuous fun x : unitInterval × (Fin 2 → Fin 2 → ℝ) ↦ upperLast x.1 x.2 0 := by
    simp only [upperLast, Matrix.cons_val_zero]; fun_prop
  have h1 : Continuous fun x : unitInterval × (Fin 2 → Fin 2 → ℝ) ↦ upperLast x.1 x.2 1 := by
    simp only [upperLast, Matrix.cons_val_one, Matrix.cons_val_zero]; fun_prop
  refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp only [upperPath, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one]
  · exact (hα.mul h1.continuousOn).add (hβ.mul h0.continuousOn)
  · exact h0.continuousOn
  · exact (hα.neg.mul h0.continuousOn).add (hβ.mul h1.continuousOn)
  · exact h1.continuousOn

/-- The path starts at the pair. -/
theorem upperPath_zero {A : Fin 2 → Fin 2 → ℝ} (hA : A ∈ upperTimes) : upperPath 0 A = A := by
  have hs := (last_sq_pos hA).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upperPath, upperTurn, upperAlong, upperLast] <;> field_simp <;> ring

/-- Such pairs are independent. -/
theorem linearIndependent_upperTimes {A : Fin 2 → Fin 2 → ℝ} (hA : A ∈ upperTimes) :
    LinearIndependent ℝ A :=
  Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of A) <| by
    rw [Matrix.det_fin_two]
    exact (by simpa [mul_comm (A 1 0)] using hA.1 : 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0).ne'

/-- The shape of sheets with times off the downward ray, positions in a convex set. -/
def upperShape (X : Set (ℕ → ℝ)) (hX : Convex ℝ X) (x₀ : ℕ → ℝ) (hx₀ : x₀ ∈ X)
    (hN : ∃ N, ∀ j, N ≤ j → x₀ j = 0) : SheetShape 2 where
  positions := X
  times := upperTimes
  centre := x₀
  base i := Pi.single i 1
  path := upperPath
  convex := hX
  centre_mem := hx₀
  exists_bound := hN
  base_mem := by simp [upperTimes]
  linearIndependent _ hA := linearIndependent_upperTimes hA
  continuousOn_path := continuousOn_upperPath
  path_mem := upperPath_mem
  path_zero _ hA := upperPath_zero hA
  path_one _ _ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperPath, upperTurn, upperAlong, upperLast]

/-- The times are positive and avoid the downward ray. -/
def upperFrames : PointProperty (frameType 2 2) :=
  fun _ _ _ σ p ↦ timesPositive σ p ∧ timesUpper σ p

/-- This is a condition at the points. -/
theorem isPointProperty_upperFrames : IsPointProperty upperFrames where
  congr h := and_congr (isPointProperty_timesPositive.congr h)
    (isPointProperty_timesUpper.congr h)
  isOpen σ := (isPointProperty_timesPositive.isOpen σ).inter
    (isPointProperty_timesUpper.isOpen σ)

/-- The sheets with such times form a property of parts. -/
theorem isPartProperty_upperSheetParts : Tower.IsPartProperty (sheetParts upperFrames) :=
  isPartProperty_sheetParts isPointProperty_upperFrames fun σ p h ↦
    exists_mem_verticalTangent_of_timesPositive σ p h.1

/-- Planar at the points, on one side of the wall. -/
def halfPlanar (ε : ℝ) : PointProperty (frameType 2 2) :=
  fun _ _ _ σ p ↦ onSideOf _ ε σ p ∧ planarRegion σ p

/-- This is a condition at the points. -/
theorem isPointProperty_halfPlanar (ε : ℝ) : IsPointProperty (halfPlanar ε) where
  congr h := and_congr ((isPointProperty_onSideOf (D := frameType 2 2) ε).congr h)
    (isPointProperty_planarRegion.congr h)
  isOpen σ := ((isPointProperty_onSideOf (D := frameType 2 2) ε).isOpen σ).inter
    (isPointProperty_planarRegion.isOpen σ)

/-- The planar sheets on one side form a property of parts. -/
theorem isPartProperty_halfSheetParts (ε : ℝ) :
    Tower.IsPartProperty (sheetParts (halfPlanar ε)) :=
  isPartProperty_sheetParts (isPointProperty_halfPlanar ε) fun σ p h ↦
    exists_mem_verticalTangent_of_timesPositive σ p h.2.1

/-- The surfaces planar at all points on one side are planar and on that side. -/
theorem pointSub_halfPlanar_le (ε : ℝ) :
    pointSub (isPointProperty_halfPlanar ε) ≤
      sideOf (frameType 2 2) ε :=
  fun _ _ _ h p ↦ (h p).1

variable {ε : ℝ} (hε : ε ≠ 0)

/-- The shape of the planar sheets on one side. -/
def halfShape : SheetShape 2 :=
  upperShape {x | 0 < ε * x 0} (convex_halfSpace_gt (IsLinearMap.mk
      (fun x y ↦ mul_add ε (x 0) (y 0)) fun c x ↦ mul_left_comm ε c (x 0)) 0)
    (Pi.single 0 ε) (by simp [mul_self_pos.2 hε]) ⟨1, fun j hj ↦ by simp [show j ≠ 0 by omega]⟩

/-- The planar sheets on one side are the sheets of their shape. -/
theorem mem_halfSheets_iff {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    (x : ((Opens.fieldBord (frameType 2 2)).obj d).obj L) :
    (singleSub (isPartProperty_halfSheetParts ε)).Mem x ↔
      (halfShape hε).Mem (x : StructuredFamily (fieldStructure (frameType 2 2)) _ _ _) := by
  refine (mem_singleSub_sheetParts_iff (isPointProperty_halfPlanar ε) fun σ p h ↦
    exists_mem_verticalTangent_of_timesPositive σ p h.2.1).trans ⟨fun h ↦ ⟨⟨fun p ↦ ?_, h.2⟩,
    fun p ↦ (h.1 p).1, fun p ↦ ⟨(h.1 p).2.1, (h.1 p).2.2.1⟩⟩, fun h ↦ ⟨fun p ↦ ?_, h.1.2⟩⟩
  · exact linearIndependent_upperTimes ⟨(h.1 p).2.1, (h.1 p).2.2.1⟩
  · have hp : 0 < ε * p.1.1.1 0 := h.position_mem p
    exact ⟨hp, (h.times_mem p).1, (h.times_mem p).2, fun h0 ↦ by simp [h0] at hp⟩

/-- The shape of the sheets with such times anywhere. -/
def anyShape (x₀ : ℕ → ℝ) (hN : ∃ N, ∀ j, N ≤ j → x₀ j = 0) : SheetShape 2 :=
  upperShape univ convex_univ x₀ trivial hN

/-- The sheets with such times are the sheets of their shape. -/
theorem mem_upperSheets_iff (x₀ : ℕ → ℝ) (hN : ∃ N, ∀ j, N ≤ j → x₀ j = 0)
    {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}
    (x : ((Opens.fieldBord (frameType 2 2)).obj d).obj L) :
    (singleSub isPartProperty_upperSheetParts).Mem x ↔
      (anyShape x₀ hN).Mem (x : StructuredFamily (fieldStructure (frameType 2 2)) _ _ _) := by
  refine (mem_singleSub_sheetParts_iff isPointProperty_upperFrames fun σ p h ↦
    exists_mem_verticalTangent_of_timesPositive σ p h.1).trans ⟨fun h ↦ ⟨⟨fun p ↦ ?_, h.2⟩,
    fun _ ↦ trivial, fun p ↦ ⟨(h.1 p).1, (h.1 p).2⟩⟩, fun h ↦ ⟨fun p ↦ ?_, h.1.2⟩⟩
  · exact linearIndependent_upperTimes ⟨(h.1 p).1, (h.1 p).2⟩
  · exact ⟨(h.times_mem p).1, (h.times_mem p).2⟩

/-- The standard sheet of the origin is the framed point. -/
theorem standardPoint_origin :
    ((anyShape 0 ⟨0, fun _ _ ↦ rfl⟩).standardPoint _ (mem_upperSheets_iff 0 ⟨0, fun _ _ ↦ rfl⟩)).1
      = CobordismGeneral.Assembly.framesPoint 2 := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ ?_
  · exact ⟨fun h ↦ ⟨h.2.2, h.2.1⟩,
      fun h ↦ ⟨congrArg some (Subsingleton.elim (α := Fin 1) 0 β), h.2, h.1⟩⟩
  · funext i
    refine Prod.ext (funext fun j ↦ ?_) rfl
    change fderiv ℝ (fun _ ↦ (0 : ℝ)) _ _ = 0
    simp

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

include hε in
/-- **One side of the wall.** Targets in which framed theories are objects do not see the
difference between the planar surfaces on one side of the wall and all surfaces on that side. -/
theorem isWeakEquivalence_precomp_halfPlanar (hC : IsSymmetricMonoidalComplete C)
    (heval : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint 2 C)) :
    Canon.IsWeakEquivalence
      (mapSpace.precomp (Local.Sub.homOfLE (pointSub_halfPlanar_le ε)) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hN : ∃ N, ∀ j, N ≤ j → (Pi.single 0 ε : ℕ → ℝ) j = 0 :=
    ⟨1, fun j hj ↦ by simp [show j ≠ 0 by omega]⟩
  -- every surface with upper sheets is seen at the origin
  let T₀ := singleSub isPartProperty_upperSheetParts
  have hT₀ : Canon.IsWeakEquivalence (mapSpace.precomp T₀.ι (Local.model C)) := by
    refine CobordismGeneral.Values.isWeakEquivalence_precomp_of_vertex _
      ((anyShape 0 ⟨0, fun _ _ ↦ rfl⟩).standardPoint T₀ (mem_upperSheets_iff 0 _))
      ((Local.isLocal_of_levelwise (SheetShape.isWeakEquivalence_elementMap_app _ _ _)
        ).isWeakEquivalence hT) ?_
    exact (congrArg (fun z : ((Opens.fieldBord (frameType 2 2)).obj (objectIndex 2)) _⦋0⦌ ↦
      Canon.IsWeakEquivalence (mapSpace.precomp (elementMap z) (Local.model C)))
        standardPoint_origin).mpr
      (CobordismGeneral.Values.isWeakEquivalence_precomp_framesPoint C hC heval)
  -- the planar sheets on one side are the point, and are all planar surfaces on that side
  let T := singleSub (isPartProperty_halfSheetParts ε)
  have hTle : T ≤ pointSub (isPointProperty_halfPlanar ε) := fun _ _ _ h p ↦
    ((mem_singleSub_sheetParts_iff (isPointProperty_halfPlanar ε) fun σ p h ↦
      exists_mem_verticalTangent_of_timesPositive σ p h.2.1).1 h).1 p
  let x : ((pointSub (isPointProperty_halfPlanar ε)).toDiagram.obj (objectIndex 2)) _⦋0⦌ :=
    ⟨((halfShape hε).standardPoint T (mem_halfSheets_iff hε)).1,
      hTle _ ((halfShape hε).standardPoint T (mem_halfSheets_iff hε)).2⟩
  let S : Side (frameType 2 2) :=
    { everywhere := halfPlanar ε
      overCut := fun _ _ _ _ _ _ ↦ True
      isPointProperty_everywhere := isPointProperty_halfPlanar ε
      isPointProperty_overCut := fun _ ↦
        { congr := fun _ ↦ Iff.rfl
          isOpen := fun _ ↦ by simp } }
  have hloc := isLocal_sheets_le_sideSub (S := S) (isPointProperty_halfPlanar ε)
    (fun σ p h ↦ exists_mem_verticalTangent_of_timesPositive σ p h.2.1)
    (fun _ _ _ _ _ ↦ trivial) fun _ _ h ↦ h
  have hS : sideSub S = pointSub (isPointProperty_halfPlanar ε) :=
    Local.Sub.ext fun _ ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ _ _ _ ↦ trivial⟩⟩
  have hint : Local.Sub.inter T (sideSub S) = T :=
    Local.Sub.ext fun z ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, hS ▸ hTle z h⟩⟩
  have hTP : Local.IsLocal (Local.Sub.homOfLE hTle) := by
    revert hloc
    generalize Local.Sub.inter_le_right T (sideSub S) = e
    revert e
    rw [hint, hS]
    exact fun _ h ↦ h
  have hx : Canon.IsWeakEquivalence (mapSpace.precomp (elementMap x) (Local.model C)) := by
    rw [show x = ((Local.Sub.homOfLE hTle).app (objectIndex 2)).app (op ⦋0⦌)
        ((halfShape hε).standardPoint T (mem_halfSheets_iff hε)) from rfl,
      ← CobordismGeneral.Slices.elementMap_comp, mapSpace.precomp_comp]
    exact (hTP.isWeakEquivalence hT).comp
      ((Local.isLocal_of_levelwise (SheetShape.isWeakEquivalence_elementMap_app _ _ _)
        ).isWeakEquivalence hT)
  refine CobordismGeneral.Values.isWeakEquivalence_precomp_of_vertex _ x hx ?_
  -- one side is everything
  have hhalf : Canon.IsWeakEquivalence
      (mapSpace.precomp (sideOf (frameType 2 2) ε).ι (Local.model C)) :=
    (isLocal_sideOf_ι hε).isWeakEquivalence hT
  refine (Canon.IsWeakEquivalence.comp_iff_right hhalf).1 ?_
  rw [← mapSpace.precomp_comp, CobordismGeneral.Slices.elementMap_comp]
  change Canon.IsWeakEquivalence (mapSpace.precomp (elementMap (F := Opens.fieldBord _)
    ((halfShape hε).standardPoint T (mem_halfSheets_iff hε)).1) _)
  rw [show ((halfShape hε).standardPoint T (mem_halfSheets_iff hε)).1 =
      (T₀.ι.app (objectIndex 2)).app (op ⦋0⦌) ((anyShape _ hN).standardPoint T₀
        (mem_upperSheets_iff _ hN)) from rfl,
    ← CobordismGeneral.Slices.elementMap_comp, mapSpace.precomp_comp]
  exact hT₀.comp ((Local.isLocal_of_levelwise
    (SheetShape.isWeakEquivalence_elementMap_app _ _ _)).isWeakEquivalence hT)

end CobordismProgram.Walls.Planar
