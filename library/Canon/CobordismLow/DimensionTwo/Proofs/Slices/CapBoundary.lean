import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapCollar
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CirclePairing
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CurveMap

/-!
# The boundary of the cap

The edge of the standard minimum over the last interval of the last time, cut about the middle of
the first time, is a bordism without critical points.  It lies in the component of the product
with the interval of the cut circle coloured by the direction of the differential of the last time:
a loop which turns once.

## Main definitions

* `CobordismLow.Slices.capColour`: the colours of the circle.
* `CobordismLow.Slices.circleRead`: the cut curves read under cut edges.
* `CobordismLow.Slices.capEdge`: the cut edge of the standard minimum, without critical points.

## Main results

* `CobordismLow.Slices.π₀_mk_capEdge`: the component of that edge.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismLow.Slices

/-- The colour of a point `(x, t)` of the circle: the vector `(t, x)`. -/
def capColour : C(UnitCircle, Directions) :=
  ⟨fun v ↦ ⟨![v.1.2, v.1.1], fun h ↦ by
      have h₀ : v.1.2 = 0 := congrFun h 0
      have h₁ : v.1.1 = 0 := congrFun h 1
      have := v.2
      simp [h₀, h₁] at this⟩,
    Continuous.subtype_mk (continuous_pi (Fin.forall_fin_two.2
      ⟨by simp; fun_prop, by simp; fun_prop⟩)) _⟩

/-- The curves with a cut, read as those under an edge with a cut. -/
def circleRead : DimensionOne.Index.mk 1 2 ⟶ forgetLast.obj (Local.Index.mk 1 cutEdgeIndex) :=
  (𝟙 _, Quiver.Hom.op fun _ ↦ SimplexCategory.Hom.mk
    ⟨fun j ↦ ⟨min j 2, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
      fun _ _ h ↦ Fin.mk_le_mk.2 (min_le_min_right _ h)⟩)

/-- The annuli are members without critical points. -/
def collarVertex {L : SimplexCategoryᵒᵖ}
    (g : C(Canon.TopologicalSimplex L.unop.len, unitInterval)) :
    (Generation.noCriticalSub.toDiagram.obj (Local.Index.mk 1 cutEdgeIndex)).obj L :=
  ⟨collarFamily (a := L.unop) g,
    (hasCriticalPointsIn_false_iff _).2 (isRegular_collarFamily g)⟩

/-- **The edge of the standard minimum over the last interval of the last time, cut about the
middle of the first time**: a bordism without critical points. -/
def capEdge : (Generation.noCriticalSub.toDiagram.obj (Local.Index.mk 1 cutEdgeIndex)) _⦋0⦌ :=
  collarVertex (L := op ⦋0⦌) (ContinuousMap.const _ 0)

/-- The parameter of the edge of annuli. -/
def collarParam : C(Canon.TopologicalSimplex 1, unitInterval) :=
  ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩

/-- The parameter at a vertex. -/
theorem collarParam_comp_const (j : Fin 2) :
    collarParam.comp (Canon.TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) =
      ContinuousMap.const _ (![0, 1] j) := by
  refine ContinuousMap.ext fun x ↦ Subtype.ext ?_
  have hx : x = stdSimplex.vertex (S := ℝ) (0 : Fin 1) := Subtype.ext (funext fun i ↦ by
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    simpa using x.2.2)
  have h : Canon.TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) x =
      stdSimplex.vertex (S := ℝ) j := by
    rw [hx]
    exact stdSimplex.map_vertex _ _
  show (Canon.TopologicalSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j) x).1 1 = _
  rw [h]
  fin_cases j <;> simp

/-- The ends of the edge of annuli. -/
theorem map_collarVertex (j : Fin 2) :
    (Generation.noCriticalSub.toDiagram.obj (Local.Index.mk 1 cutEdgeIndex)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op (collarVertex (L := op ⦋1⦌) collarParam) =
      collarVertex (L := op ⦋0⦌) (ContinuousMap.const _ (![0, 1] j)) := by
  refine Subtype.ext ?_
  refine Eq.trans ?_ (congrArg (collarFamily (a := ⦋0⦌)) (collarParam_comp_const j))
  exact (isPlaced_collar.labelled_comp_map continuousOn_collarTag collarParam _).symm

/-- The edge of the standard minimum is joined to the last annulus. -/
theorem π₀_mk_capEdge_eq_collarVertex :
    SSet.π₀.mk (capEdge) =
      SSet.π₀.mk (collarVertex (L := op ⦋0⦌) (ContinuousMap.const _ 1)) := by
  rw [capEdge]
  refine SSet.π₀.sound (SSet.Edge.mk (collarVertex (L := op ⦋1⦌) collarParam) ?_ ?_)
  · rw [show collarVertex (L := op ⦋0⦌) (ContinuousMap.const _ (0 : unitInterval)) = _ from
      (map_collarVertex 0).symm]
    exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ (Generation.noCriticalSub.toDiagram.obj
      (Local.Index.mk 1 cutEdgeIndex)).map f.op (collarVertex (L := op ⦋1⦌) collarParam))
        (show SimplexCategory.δ 1 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide)
  · rw [show collarVertex (L := op ⦋0⦌) (ContinuousMap.const _ (1 : unitInterval)) = _ from
      (map_collarVertex 1).symm]
    exact congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ (Generation.noCriticalSub.toDiagram.obj
      (Local.Index.mk 1 cutEdgeIndex)).map f.op (collarVertex (L := op ⦋1⦌) collarParam))
        (show SimplexCategory.δ 0 = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide)

/-- The middle of the last time of the last annulus. -/
theorem middle_collarFamily (s : Canon.TopologicalSimplex 0) :
    middle (collarFamily (a := ⦋0⦌) (ContinuousMap.const _ 1)).family.intervals s = 1 / 2 := by
  show ((collarGrid.lo 1 0 1 : ℝ) + collarGrid.hi 1 (Fin.last _) 1) / 2 = _
  norm_num [collarGrid]

/-- A point of the last annulus at the middle of the last time is a point of the circle. -/
theorem exists_of_levelPoint_mem_collar (p : Point 1 0)
    (hq : levelPoint
        (middle (collarFamily (a := ⦋0⦌) (ContinuousMap.const _ 1)).family.intervals) p ∈
      (collarFamily (a := ⦋0⦌) (ContinuousMap.const _ 1)).family.total) :
    ∃ w : Fin 2 → ℝ, collarPatches.point (0 : Fin 1) (w, 1) =
        (levelPoint
          (middle (collarFamily (a := ⦋0⦌) (ContinuousMap.const _ 1)).family.intervals) p).1 ∧
      (w, (1 : unitInterval)) ∈ collarPatches.dom (0 : Fin 1) ∧
      p.1.1 0 = w 1 ∧ p.1.2 0 = w 0 ∧ w 0 * w 0 + w 1 * w 1 = 1 ∧ ∀ j, 1 ≤ j → p.1.1 j = 0 := by
  obtain ⟨i, w, hw, he⟩ := (isPlaced_collar.mem_total_family_iff _ _).1 hq
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  change inclLinear 2 2 (collarPosition (w, 1), collarTimes (w, 1)) = _ at he
  have h1 := congrFun (congrArg Prod.snd he) 1
  have h0 := congrFun (congrArg Prod.snd he) 0
  have hx := fun j ↦ congrFun (congrArg Prod.fst he) j
  refine ⟨w, he, hw, ?_, ?_, ?_, fun j hj ↦ ?_⟩
  · simpa [inclLinear, levelPoint, collarPosition] using (hx 0).symm
  · simpa [inclLinear, levelPoint, collarTimes, Fin.snoc] using h0.symm
  · replace h1 :=
      h1.trans ((Fin.snoc_last (α := fun _ ↦ ℝ) _ p.1.2).trans (middle_collarFamily _))
    simp [inclLinear, collarTimes] at h1
    linarith
  · rcases j with _ | _ | j
    · omega
    · simpa [inclLinear, levelPoint, collarPosition] using (hx 1).symm
    · simpa [inclLinear, levelPoint] using (hx (j + 2)).symm

/-- The family of the slice of the last annulus is that of the circle. -/
theorem sliceFamily_collarVertex_one {h} :
    sliceFamily (StructuredFamily.family
        ((collarVertex (L := op ⦋0⦌) (ContinuousMap.const _ 1)).1)) h =
      (((fieldBord (colouredFrameType Directions)).map circleRead).app (op ⦋0⦌)
        (circleVertex capColour)).family := by
  rw [Opens.fieldBord_map_apply]
  set g : C(Canon.TopologicalSimplex 0, unitInterval) := ContinuousMap.const _ 1
  refine BordismFamily.ext ?_ ?_
  · refine funext fun i ↦ ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine IntervalFamily.ext (funext fun j ↦ funext fun s ↦ ?_)
      (funext fun j ↦ funext fun s ↦ ?_)
    · show collarGrid.lo 0 j 1 = 5 / 2 * ((min (j : ℕ) 2 : ℕ) : ℝ) - 3
      fin_cases j <;> norm_num [collarGrid]
    · show collarGrid.hi 0 j 1 = 5 / 2 * ((min (j : ℕ) 2 : ℕ) : ℝ) - 2
      fin_cases j <;> norm_num [collarGrid]
  · refine funext fun β ↦ Set.ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨w, -, hw, hx, ht, hsq, hz⟩ := exists_of_levelPoint_mem_collar p
        ((collarFamily (a := ⦋0⦌) g).family.mem_total_of_mem_part hp)
      obtain ⟨⟨h₀, h₁⟩, -⟩ := mem_span_collar.1 hw
      refine ⟨fun i ↦ ?_, (0 : Fin 1), ?_, ⟨hz, by rw [hx, ht]; linarith⟩⟩
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        change p.1.2 0 ∈ Ioo (5 / 2 * ((min 0 2 : ℕ) : ℝ) - 3)
          (5 / 2 * ((min 2 2 : ℕ) : ℝ) - 2)
        rw [ht]
        norm_num [g] at h₀ h₁ ⊢
        constructor <;> linarith
      · obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rfl
    · obtain ⟨-, γ, -, hz, hsq⟩ := hp
      change ∀ j, 1 ≤ j → p.1.1 j = 0 at hz
      change p.1.1 0 ^ 2 + p.1.2 0 ^ 2 = 1 at hsq
      obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      show levelPoint (middle (collarFamily (a := ⦋0⦌) g).family.intervals) p ∈
        collarPatches.piece g fun i ↦ collarPatches.label i = (0 : Fin 1)
      refine (collarPatches.mem_piece_iff g _ _).2
        ⟨(0 : Fin 1), ![p.1.2 0, p.1.1 0], rfl, mem_span_collar.2 ?_, ?_⟩
      · simp only [g, collarTimes, ContinuousMap.const_apply, Set.Icc.coe_one, mem_Ioo,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hb : p.1.2 0 * p.1.2 0 ≤ 1 := by nlinarith [sq_nonneg (p.1.1 0)]
        refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
      · refine Prod.ext (funext fun j ↦ ?_) (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
        · rcases j with _ | _ | j
          · simp [Patches.point, inclLinear, levelPoint, collarPosition, g]
          · simpa [Patches.point, inclLinear, levelPoint, collarPosition, g] using
              (hz 1 le_rfl).symm
          · simpa [Patches.point, inclLinear, levelPoint] using (hz (j + 2) (by omega)).symm
        · simp [Patches.point, inclLinear, levelPoint, collarTimes, Fin.snoc]
        · refine Eq.trans ?_
            ((Fin.snoc_last (α := fun _ ↦ ℝ) _ p.1.2).trans (middle_collarFamily _)).symm
          simp [Patches.point, inclLinear, collarTimes, g]
          nlinarith

/-- **The slice of the last annulus is the coloured circle, cut forgotten.** -/
theorem curveSlice_collarVertex_one :
    (curveSlice (Local.Index.mk 1 cutEdgeIndex)).app (op ⦋0⦌)
        (collarVertex (L := op ⦋0⦌) (ContinuousMap.const _ 1)) =
      ((fieldBord (colouredFrameType Directions)).map circleRead).app (op ⦋0⦌)
        (circleVertex capColour) := by
  rw [Opens.fieldBord_map_apply]
  set g : C(Canon.TopologicalSimplex 0, unitInterval) := ContinuousMap.const _ 1
  refine StructuredFamily.eq_of_value_eq ?_ fun p hp hp' ↦ ?_
  · rw [family_curveSlice, sliceFamily_collarVertex_one, Opens.fieldBord_map_apply]
  have hq : levelPoint (middle (collarFamily (a := ⦋0⦌) g).family.intervals) p ∈
      (collarFamily (a := ⦋0⦌) g).family.total := by
    have := hp
    rw [family_curveSlice] at this
    exact (mem_total_sliceFamily _).1 this
  obtain ⟨w, he, hw, hx, ht, -, -⟩ := exists_of_levelPoint_mem_collar p hq
  obtain ⟨h₁, h₂⟩ := value_curveSlice (collarVertex (L := op ⦋0⦌) g) ⟨p, hp⟩ ⟨_, hq⟩ rfl
  have hv : (value (D := labelType) (collarFamily (a := ⦋0⦌) g) ⟨_, hq⟩).1 = fun j ↦
      inclLinear 2 2 (collarPosition (Pi.single j 1, 1),
        ![(Pi.single j 1 : Fin 2 → ℝ) 0, (1 - 1 / 2) *
          (2 * w 0 * (Pi.single j 1 : Fin 2 → ℝ) 0 + 2 * w 1 * (Pi.single j 1 : Fin 2 → ℝ) 1)]) :=
    (congrArg Prod.fst
      (isPlaced_collar.value_labelled continuousOn_collarTag g ⟨_, hq⟩ hw he)).trans
      (funext fun j ↦ congrArg (inclLinear 2 2) ((deriv_collar _ _).trans (by simp [g])))
  replace h₁ := h₁.trans (congrArg sliceVector hv)
  replace h₂ := h₂.trans (congrArg (fun (v : Fin 2 → Ambient 2) i ↦ (v i).2 1) hv)
  refine Prod.ext (funext fun i ↦ ?_) (Subtype.ext ?_)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    refine h₁.trans ?_
    show _ = circleTangent (p.1, Canon.TopologicalSimplex.map (𝟙 ⦋0⦌) p.2)
    refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
    · rcases j with _ | _ | j <;>
        simp [sliceVector, inclLinear, collarPosition, circleTangent, ht]
      ring
    · simp [sliceVector, inclLinear, circleTangent, hx]
      ring
  · refine h₂.trans ?_
    show _ = ![p.1.2 0, p.1.1 0]
    funext i
    fin_cases i <;> simp [inclLinear, hx, ht] <;> ring

/-- **The boundary of the cap.** The edge of the standard minimum over the last interval of the
last time lies in the component of the product with the interval of the circle whose colour turns
once. -/
theorem π₀_mk_capEdge :
    SSet.π₀.mk (capEdge) = SSet.π₀.mk ((curveMap.app (Local.Index.mk 1 cutEdgeIndex)).app (op ⦋0⦌)
      (((fieldBord (colouredFrameType Directions)).map circleRead).app (op ⦋0⦌)
        (circleVertex capColour))) := by
  rw [π₀_mk_capEdge_eq_collarVertex, π₀_mk_eq_curveMap, curveSlice_collarVertex_one]

end CobordismLow.Slices
