import Canon.CobordismProgram.Strata.Proofs.Excision.Side
import Canon.CobordismProgram.Wall.Proofs.Slices.Product
import Canon.CobordismProgram.Wall.Proofs.Slices.Straightened

/-!
# Surfaces whose walls are crossed by the last time, and those where they rise as well

At a point of a surface let `a` and `b` be the first and last times of the frame and `d` its first
coordinates.  The crossing region asks that the frame is positive, that `b` lies in a given open
set and that on the wall the last time is regular in the sense of `IsRegularPair`, with no wall
over a cut of the first time.  The rising region also asks that on the wall the first coordinate
increases with the last time at a fixed first time: `a` and `d` are positive as well.
Straightening in the last time keeps the first region and scales that last quantity by its rate.

## Main definitions

* `CobordismProgram.Walls.planeDet`: the determinant of two vectors of the plane.
* `CobordismProgram.Walls.crossingSide U`, `risingSide U`: the two side conditions.

## Main results

* `CobordismProgram.Walls.planeDet_shrink`: straightening scales the rise by its rate.
* `CobordismProgram.Walls.isRegular_of_isAdmissible`: crossed surfaces are regular in the last time.
-/

open CategoryTheory Set Canon Canon.Bordism Matrix
open CobordismLow (Opens.value)
open CobordismLow.Slices (IsRegular)
open CobordismLow.Tower (PointProperty IsPointProperty IsAlikeAt)
open CobordismProgram.Excision
open CobordismGeneral.Slices (lastTimes straightTime rate)

noncomputable section

namespace CobordismProgram.Walls

/-- The determinant of two vectors of the plane. -/
def planeDet (x y : Fin 2 → ℝ) : ℝ := x 0 * y 1 - x 1 * y 0

/-- The determinant is continuous. -/
theorem continuous_planeDet : Continuous fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ planeDet z.1 z.2 := by
  unfold planeDet
  fun_prop

/-- Adding multiples of a vector to another keeps their determinant. -/
theorem planeDet_add_smul (x y : Fin 2 → ℝ) (c : ℝ) : planeDet (x + c • y) y = planeDet x y := by
  simp only [planeDet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Where two vectors both move along a third by multiples of their products with it, the
determinant scales. -/
theorem planeDet_shrink {x y z : Fin 2 → ℝ} (hz : z ≠ 0) (r : ℝ) :
    planeDet (x + ((r - 1) * (z ⬝ᵥ x) / (z ⬝ᵥ z)) • z)
      (y + ((r - 1) * (z ⬝ᵥ y) / (z ⬝ᵥ z)) • z) = r * planeDet x y := by
  have hB : z ⬝ᵥ z ≠ 0 := fun h ↦ hz (dotProduct_self_eq_zero.1 h)
  have hx := div_mul_cancel₀ ((r - 1) * (z ⬝ᵥ x)) hB
  have hy := div_mul_cancel₀ ((r - 1) * (z ⬝ᵥ y)) hB
  refine mul_right_cancel₀ hB ?_
  generalize (r - 1) * (z ⬝ᵥ x) / (z ⬝ᵥ z) = c at hx ⊢
  generalize (r - 1) * (z ⬝ᵥ y) / (z ⬝ᵥ z) = e at hy ⊢
  simp only [planeDet, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hx hy ⊢
  linear_combination (z 0 * y 1 - z 1 * y 0) * hx + (x 0 * z 1 - x 1 * z 0) * hy

/-- The condition at a point of a surface: the frame is positive, its last times lie in `U`, and
on the wall the last time is regular. -/
def crossingPoint (U : Set (Fin 2 → ℝ)) : PointProperty (frameType 2 2) := fun _ _ _ σ p ↦
  (0 < planeDet (timesRow 0 (Opens.value σ p)) (lastTimes (Opens.value σ p)) ∧
      lastTimes (Opens.value σ p) ∈ U) ∧
    (p.1.1.1 0 = 0 → IsRegularPair (lastTimes (Opens.value σ p)) (wallDiff (Opens.value σ p)))

/-- The condition at a point of a surface that on the wall the first coordinate increases with the
last time at a fixed first time. -/
def risingPoint : PointProperty (frameType 2 2) := fun _ _ _ σ p ↦
  p.1.1.1 0 = 0 → 0 < planeDet (timesRow 0 (Opens.value σ p)) (wallDiff (Opens.value σ p))

/-- The condition over a cut: none of the first time meets the wall. -/
def cutPoint (i : Fin 2) : PointProperty (frameType 2 2) := fun _ _ _ _ p ↦ i = 0 → p.1.1.1 0 ≠ 0

/-- A condition on values and positions is a condition at points. -/
theorem isPointProperty_of_value {O : Set (Ambient 2 × (Fin 2 → Ambient 2))} (hO : IsOpen O)
    {P : PointProperty (frameType 2 2)}
    (hP : ∀ {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a) (p : σ.family.total),
        P σ p ↔ (p.1.1, Opens.value σ p) ∈ O) :
    IsPointProperty P where
  congr {_ _ _ _ _ _ σ τ p q} h := by
    rw [hP, hP, h.fst_eq]
    have e := h.value_eq q.1.1 q.2 (by rw [h.fst_eq]; exact p.2)
    rw [show Opens.value τ q = _ from e]
    have hp : (⟨(q.1.1, p.1.2), by rw [h.fst_eq]; exact p.2⟩ : σ.family.total) = p :=
      Subtype.ext (Prod.ext h.fst_eq rfl)
    rw [hp]
  isOpen σ := by
    simp only [hP]
    exact hO.preimage ((continuous_fst.comp continuous_subtype_val).prodMk
      (σ.str : TangentField (frameType 2 2) σ.family.total).continuous_value)

/-- The first coordinate of a vector is continuous. -/
theorem continuous_wallCoord {n : ℕ} : Continuous (wallCoord (n := n)) :=
  (continuous_apply 0).comp continuous_fst

/-- The times of one direction of a tuple are continuous. -/
theorem continuous_timesRow {n r : ℕ} (i : Fin n) :
    Continuous (timesRow (r := r) i : (Fin r → Ambient n) → Fin r → ℝ) :=
  continuous_pi fun j ↦ (continuous_apply i).comp (continuous_snd.comp (continuous_apply j))

/-- The first coordinates of a tuple are continuous. -/
theorem continuous_wallDiff {n r : ℕ} :
    Continuous (wallDiff : (Fin r → Ambient n) → Fin r → ℝ) :=
  continuous_pi fun j ↦ continuous_wallCoord.comp (continuous_apply j)

/-- Regular pairs form an open set. -/
theorem isOpen_setOf_isRegularPair {n : ℕ} :
    IsOpen {z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) | IsRegularPair z.1 z.2} := by
  have h₂ : ∀ i : Fin (n + 1), Continuous fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦ z.2 i :=
    fun i ↦ by fun_prop
  exact (isOpen_lt continuous_const (h₂ _)).inter (isOpen_lt
    (f := fun z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ↦ (z.2 ⬝ᵥ z.1) * z.1 (Fin.last n))
    (g := fun z ↦ (z.1 ⬝ᵥ z.1) * z.2 (Fin.last n))
    (by simp only [dotProduct]; fun_prop) (by simp only [dotProduct]; fun_prop))

/-- Off a closed condition or inside an open one is an open set. -/
theorem isOpen_setOf_imp {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {P : X → Prop} (hP : IsOpen {x | P x}) : IsOpen {x | f x = 0 → P x} := by
  simp only [imp_iff_not_or, Set.ofPred_or]
  exact (isClosed_eq hf continuous_const).isOpen_compl.union hP

/-- The crossing condition is a condition at points. -/
theorem isPointProperty_crossingPoint {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) :
    IsPointProperty (crossingPoint U) := by
  refine isPointProperty_of_value (O := {z | (0 < planeDet (timesRow 0 z.2) (lastTimes z.2) ∧
    lastTimes z.2 ∈ U) ∧ (wallCoord z.1 = 0 → IsRegularPair (lastTimes z.2) (wallDiff z.2))})
    ?_ fun _ _ ↦ Iff.rfl
  have hb : Continuous fun z : Ambient 2 × (Fin 2 → Ambient 2) ↦ lastTimes z.2 :=
    (continuous_timesRow (Fin.last 1)).comp continuous_snd
  refine ((isOpen_lt continuous_const (continuous_planeDet.comp
    (((continuous_timesRow 0).comp continuous_snd).prodMk hb))).inter (hU.preimage hb)).inter ?_
  exact isOpen_setOf_imp (continuous_wallCoord.comp continuous_fst)
    (isOpen_setOf_isRegularPair.preimage (hb.prodMk (continuous_wallDiff.comp continuous_snd)))

/-- The rising condition is a condition at points. -/
theorem isPointProperty_risingPoint : IsPointProperty risingPoint :=
  isPointProperty_of_value (O := {z | wallCoord z.1 = 0 →
      0 < planeDet (timesRow 0 z.2) (wallDiff z.2)})
    (isOpen_setOf_imp (continuous_wallCoord.comp continuous_fst) (isOpen_lt continuous_const
      (continuous_planeDet.comp (((continuous_timesRow 0).comp continuous_snd).prodMk
        (continuous_wallDiff.comp continuous_snd)))))
    fun _ _ ↦ Iff.rfl

/-- The condition over cuts is a condition at points. -/
theorem isPointProperty_cutPoint (i : Fin 2) : IsPointProperty (cutPoint i) :=
  isPointProperty_of_value (O := {z | i = 0 → wallCoord z.1 ≠ 0})
    (by
      by_cases hi : i = 0
      · simp only [hi, true_imp_iff]
        exact isOpen_ne_fun (continuous_wallCoord.comp continuous_fst) continuous_const
      · simp [hi])
    fun _ _ ↦ Iff.rfl

variable {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)

/-- Surfaces whose walls are crossed by the last time. -/
def crossingSide : Side (frameType 2 2) where
  everywhere := crossingPoint U
  overCut := cutPoint
  isPointProperty_everywhere := isPointProperty_crossingPoint hU
  isPointProperty_overCut := isPointProperty_cutPoint

/-- Surfaces whose walls are crossed by the last time and rise. -/
def risingSide : Side (frameType 2 2) where
  everywhere _ _ _ σ p := crossingPoint U σ p ∧ risingPoint σ p
  overCut := cutPoint
  isPointProperty_everywhere :=
    { congr := fun h ↦ and_congr ((isPointProperty_crossingPoint hU).congr h)
        (isPointProperty_risingPoint.congr h)
      isOpen := fun σ ↦ ((isPointProperty_crossingPoint hU).isOpen σ).inter
        (isPointProperty_risingPoint.isOpen σ) }
  isPointProperty_overCut := isPointProperty_cutPoint

/-- Rising surfaces are crossed ones. -/
theorem sideSub_risingSide_le : sideSub (risingSide hU) ≤ sideSub (crossingSide hU) :=
  fun _ _ _ h ↦ ⟨fun p ↦ (h.1 p).1, h.2⟩

/-- Where the frame is positive the last times do not all vanish. -/
theorem lastTimes_ne_zero_of_planeDet_pos {w : Fin 2 → Ambient 2}
    (h : 0 < planeDet (timesRow 0 w) (lastTimes w)) : lastTimes w ≠ 0 := fun e ↦ by
  simp [planeDet, e] at h

variable {hU} {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (frameType 2 2)) m k a}

/-- Crossed surfaces have no critical point of the last time. -/
theorem isRegular_of_isAdmissible (h : IsAdmissible (crossingSide hU) σ) :
    IsRegular σ.family := by
  intro p hp w
  have hv := ((σ.str : TangentField (frameType 2 2) σ.family.total).isAdmissible ⟨p, hp⟩).2
  have hb := lastTimes_ne_zero_of_planeDet_pos (h.1 ⟨p, hp⟩).1.1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
  refine ⟨(w (Fin.last 1) / (Opens.value σ ⟨p, hp⟩ j).2 (Fin.last 1)) • Opens.value σ ⟨p, hp⟩ j,
    Submodule.smul_mem _ _ (hv j), fun i hi ↦ ?_⟩
  obtain rfl : i = Fin.last 1 := le_antisymm (Fin.le_last i) hi
  change _ * (Opens.value σ ⟨p, hp⟩ j).2 (Fin.last 1) = _
  exact div_mul_cancel₀ _ hj

section Straightened

variable {l : ℕ} (I : IntervalGrid k l) (u : C(Canon.TopologicalSimplex l, unitInterval))
  {v : Fin 2 → Ambient 2} (hv : lastTimes v ≠ 0)
  (hs : SurjectsOntoTimesFrom (Submodule.span ℝ (range v)) (Fin.last 1))
  (x : (Fin 2 → ℝ) × Canon.TopologicalSimplex l)
include hv hs

/-- The first times of a straightened frame. -/
theorem timesRow_zero_straightened :
    timesRow 0 (upperFrame (straightTime I u) (Fin.last 1) v x) = timesRow 0 v +
      ((rate I u x.2 - 1) * (lastTimes v ⬝ᵥ timesRow 0 v) / (lastTimes v ⬝ᵥ lastTimes v)) •
        lastTimes v :=
  timesRow_upperFrame_straightTime I u hv hs x 0

end Straightened

end CobordismProgram.Walls
