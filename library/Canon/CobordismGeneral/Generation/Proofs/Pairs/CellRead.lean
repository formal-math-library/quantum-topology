import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthCell
import Canon.CobordismGeneral.Generation.Proofs.Models.Pair

/-!
# The reading at the upper left boxes of the configurations of pairs

Over the cube times the upper left box the time before the last stays left of the inflection of
the standard cubic, and its critical value there is over the box.  So in each member of the cell of
a configuration there is a Morse point of the upper index with the framing of the models as rows.
These framings are homotopic to the parameters, so reading them is a weak equivalence.

## Main definitions

* `CobordismGeneral.Generation.pairReading`: the framings of the models read at the parameters.

## Main results

* `CobordismGeneral.Generation.hasCriticalPointsIn_isMorseStepData_upperLeft`.
* `CobordismGeneral.Generation.exists_morseChart_upperLeft`.
* `CobordismGeneral.Generation.isWeakEquivalence_readingMap_pairReading`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index vertexMap pairIndex upperLeftVertices)
open CobordismLow.Opens (value)
open CobordismLow.Sites (pairProfile pairGrid singReading)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P]

/-- In a direction of the cube the intervals at the ends of a box surround zero. -/
theorem zero_mem_prefixGrid_cubeBox {p : Fin 2 → SimplexCategory}
    (D : MovingGrid P fun r ↦ (p r).len) (v : ∀ r, Fin 2 ↪o Fin ((p r).len + 1))
    (j : ℕ) (i : Fin (j + 2)) (hi : (i : ℕ) < j) (s : P) :
    (0 : ℝ) ∈ Ioo ((prefixGrid D j).lo i (cubeBox j v i 0) s)
      ((prefixGrid D j).hi i (cubeBox j v i 1) s) := by
  induction j with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ j ih =>
    induction i using Fin.cases with
    | zero =>
      change (0 : ℝ) ∈ Ioo ((![-9, 8] : Fin 2 → ℝ) 0) ((![-8, 9] : Fin 2 → ℝ) 1)
      norm_num
    | succ i => exact ih i (by simp at hi; omega)

variable (j k : ℕ) (hk : k + 1 ≤ j + 2)

/-- The framings of the models read at the parameters. -/
def pairReading :
    DimensionOne.SimplexReading (framingSimplices (k + 1) (j + 2))
      (FramingSpace (k + 1) (j + 2)) where
  read _ u := (pairFraming j k).comp ((singReading _).read u)
  read_map _ _ f u := by
    rw [(singReading _).read_map]
    rfl

/-- **Reading the framings of the models is a weak equivalence**: they are homotopic to the
parameters. -/
theorem isWeakEquivalence_readingMap_pairReading :
    Canon.IsWeakEquivalence (Sites.readingMap (pairReading j k)) :=
  Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of (FramingSpace (k + 1) (j + 2)))
    (Y := TopCat.of (FramingSpace (k + 1) (j + 2)))
    { toFun := orthLast
      invFun := ContinuousMap.id _
      left_inv := by simpa using homotopic_orthLast.symm
      right_inv := by simpa using homotopic_orthLast.symm }

/-- The simplices of the configuration at the cell. -/
abbrev upperLeftFamily {l : SimplexCategoryᵒᵖ} (u : (framingSimplices (k + 1) (j + 2)).obj l) :
    StructuredFamily (fieldStructure (labelType (j + 2))) 1
      (fun i ↦ (cubeIndex (j + 2) i).len) l.unop :=
  cellFamily (Functor.whiskerRight (upperLeftRegion j) (tensorRight _) ≫ pairFamilies j k hk) u

variable {j k} {l : SimplexCategoryᵒᵖ} (u : (framingSimplices (k + 1) (j + 2)).obj l)

omit hk in
/-- The intervals of the cell in the last two directions. -/
theorem upperLeft_intervals (s : FramingSpace (k + 1) (j + 2)) :
    let D := faceGrid (pairCubeGrid (FramingSpace (k + 1) (j + 2)) j)
      (((upperLeftRegion j).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).1
    (D.lo (Fin.last j).castSucc 0 s = -4 ∧ D.hi (Fin.last j).castSucc (Fin.last _) s = -1 / 64) ∧
      D.lo (Fin.last (j + 1)) 0 s = 1 / 16 ∧ D.hi (Fin.last (j + 1)) (Fin.last _) s = 3 := by
  intro D
  exact ⟨⟨(DFunLike.congr_fun (prefixGrid_cubeBox_last (pairGrid _) upperLeftVertices j
      (Fin.last j).castSucc 0 rfl 0).1 s).trans rfl,
    (DFunLike.congr_fun (prefixGrid_cubeBox_last (pairGrid _) upperLeftVertices j
      (Fin.last j).castSucc 0 rfl 1).2 s).trans rfl⟩,
    (DFunLike.congr_fun (prefixGrid_cubeBox_last (pairGrid _) upperLeftVertices j
      (Fin.last (j + 1)) 1 rfl 0).1 s).trans rfl,
    (DFunLike.congr_fun (prefixGrid_cubeBox_last (pairGrid _) upperLeftVertices j
      (Fin.last (j + 1)) 1 rfl 1).2 s).trans rfl⟩

omit hk in
/-- The standard cubic is concave over the cell. -/
theorem deriv_deriv_pairProfile_neg_of_upperLeft (s : FramingSpace (k + 1) (j + 2)) (X : ℝ)
    (hX : X ∈ Ioo
      ((faceGrid (pairCubeGrid (FramingSpace (k + 1) (j + 2)) j)
        (((upperLeftRegion j).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).1).lo
          (Fin.last j).castSucc 0 s)
      ((faceGrid (pairCubeGrid (FramingSpace (k + 1) (j + 2)) j)
        (((upperLeftRegion j).app _).app l (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).1).hi
          (Fin.last j).castSucc (Fin.last _) s)) :
    deriv (deriv fun x ↦ pairProfile 0 x) X < 0 := by
  rw [(upperLeft_intervals (l := l) s).1.2] at hX
  have h := (Sites.iteratedDeriv_pairProfile 0 X).2.1
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h
  rw [show (fun x ↦ pairProfile 0 x) = pairProfile 0 from rfl, h]
  linarith [hX.2]

/-- **The cell is in the step of the upper index.** -/
theorem hasCriticalPointsIn_isMorseStepData_upperLeft :
    HasCriticalPointsIn (IsMorseStepData (k + 1)) (upperLeftFamily j k hk u) :=
  (isBirthModel_pairFamilies j k (((upperLeftRegion j).app _).app l (𝟙 _))
    ).hasCriticalPointsIn_isMorseStepData (pairFraming j k) k.succ_pos hk
      ((singReading _).read u) fun _ ↦ deriv_deriv_pairProfile_neg_of_upperLeft _

/-- **The Morse point of a member of the cell**: its rows are the framing read there. -/
theorem exists_morseChart_upperLeft (s : Canon.TopologicalSimplex l.unop.len) :
    ∃ (p : (upperLeftFamily j k hk u).family.total) (c : Coord (j + 2) → Ambient (j + 2)),
      p.1.2 = s ∧
        IsFrameChart (fibre (upperLeftFamily j k hk u).family.total p.1.2) p.1.1
          (value (upperLeftFamily j k hk u) p).1 c ∧
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last (j + 1))) 0 = 0 ∧
        (criticalData c (value (upperLeftFamily j k hk u) p).2).IsMorse (k + 1) ∧
        (criticalData c (value (upperLeftFamily j k hk u) p).2).framingRows (k + 1) =
          ((pairReading j k).read u s).1 := by
  obtain ⟨⟨h₀, h₀'⟩, h₁, h₁'⟩ := upperLeft_intervals (j := j) (k := k) (l := l)
    ((singReading _).read u s)
  refine (isBirthModel_pairFamilies j k (((upperLeftRegion j).app _).app l (𝟙 _))
    ).exists_morseChart_of_axis (pairFraming j k) k.succ_pos hk ((singReading _).read u)
      (fun _ ↦ deriv_deriv_pairProfile_neg_of_upperLeft _) (β := (0 : Fin 1)) ?_ s (X := -1)
      (fun r hr ↦ zero_mem_prefixGrid_cubeBox (pairGrid (FramingSpace (k + 1) (j + 2)))
        upperLeftVertices j r hr _) ?_ ?_ ?_
  · refine (colour_faceHom_comp (cubeBox j upperLeftVertices)
      (𝟙 (Index.mk 1 (cubeIndex (j + 2))))).trans ?_
    exact finSuccEquiv_succ (n := 1) (0 : Fin 1)
  · rw [h₀, h₀']
    norm_num
  · rw [h₁, h₁']
    norm_num [pairProfile]
  · rw [show (fun x ↦ pairProfile 0 x) = pairProfile 0 from rfl,
      (Sites.iteratedDeriv_pairProfile 0 (-1)).1]
    norm_num

end CobordismGeneral.Generation
