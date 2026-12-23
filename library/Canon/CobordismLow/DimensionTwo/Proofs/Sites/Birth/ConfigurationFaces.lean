import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Configuration

/-!
# The boxes of a pair configuration without critical points

The standard cubic of a configuration is critical at `(1, -1)` and at `(-1, 1)` only.  So where the
intervals of a face miss both, the configuration has no critical points, as it has none over the
lower left and the upper right box, and over no face of these.

## Main results

* `CobordismLow.Sites.PairData.pairMap_mem_noCriticalSub`: faces missing both points.
* `CobordismLow.Sites.PairData.pairMap_mem_noCriticalSub_lowerLeft`,
  `CobordismLow.Sites.PairData.pairMap_mem_noCriticalSub_upperRight`: the two boxes and their
  faces.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open CobordismLow.DimensionTwo.Generation (noCriticalSub)
open CobordismLow.Local (pairIndex unitIndex boxVertices)

noncomputable section

namespace CobordismLow.Sites

variable {P : Type} [TopologicalSpace P] [T2Space P] {ε : ℝ} (A : PairData P ε) {S : SSet.{0}}
  (Rd : DimensionOne.SimplexReading S P)

/-- Over a face whose intervals miss both critical points the configuration has no critical
points. -/
theorem PairData.pairMap_mem_noCriticalSub {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (y : (((Local.part Local.pairRegion).toDiagram ⋙ tensorRight S).obj d).obj l)
    (h : ∀ p, ![1, -1] ∉ (faceGrid (k := pairIndex) (pairGrid P)
        (y.1.1 : Local.Index.mk 1 pairIndex ⟶ d)).span p ∧
      ![-1, 1] ∉ (faceGrid (k := pairIndex) (pairGrid P)
        (y.1.1 : Local.Index.mk 1 pairIndex ⟶ d)).span p) :
    noCriticalSub.Mem (((A.pairMap Rd).app d).app l y) := by
  show HasCriticalPointsIn (fun _ ↦ False)
    (((A.pairMap Rd).app d).app l y : StructuredFamily (fieldStructure labelType) _ _ _)
  refine IsFoldModel.hasCriticalPointsIn (A.isFoldModel_pair _ y.1.2)
    A.labelAt.continuous.continuousOn (Rd.read y.2)
    (fun _ _ _ _ _ _ h ↦ h)
    (fun q _ ↦ (A.aligned q.2 0).1) fun _ p X hX hd _ _ ↦ ?_
  rcases pairProfile_zero_critical hd with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
    simp only [e] at hX
  exacts [(h _).1 hX, (h _).2 hX]

omit [T2Space P] in
/-- The intervals of a face of a box lie among those of the box. -/
theorem span_faceGrid_subset {d : Local.Index 2} (g : Local.Index.mk 1 unitIndex ⟶ d)
    (v : ∀ i, Fin ((unitIndex i).len + 1) ↪o Fin ((pairIndex i).len + 1)) (p : P) :
    (faceGrid (k := pairIndex) (pairGrid P)
        (Local.faceHom v (Function.Embedding.refl (Fin 1)) ≫ g)).span p ⊆
      ((pairGrid P).reindex fun r ↦ (v r).toOrderHom).span p :=
  ((pairGrid P).reindex fun r ↦ (v r).toOrderHom).span_reindex_subset (Local.vertexMap g) p

/-- The lower left box and its faces have no critical points. -/
theorem PairData.pairMap_mem_noCriticalSub_lowerLeft {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (g : Local.Index.mk 1 unitIndex ⟶ d)
    (y : (((Local.part Local.pairRegion).toDiagram ⋙ tensorRight S).obj d).obj l)
    (hy : (y.1.1 : Local.Index.mk 1 pairIndex ⟶ d) = Local.faceHom
      (boxVertices 0 1 (by decide) 0 1 (by decide)) (Function.Embedding.refl (Fin 1)) ≫ g) :
    noCriticalSub.Mem (((A.pairMap Rd).app d).app l y) := by
  refine A.pairMap_mem_noCriticalSub Rd y fun p ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    rw [hy] at h <;> replace h := span_faceGrid_subset g _ p h
  · have h' : (1 : ℝ) < -3 / 8 := (h 0).2
    linarith
  · have h' : (1 : ℝ) < 1 / 8 := (h 1).2
    linarith

/-- The upper right box and its faces have no critical points. -/
theorem PairData.pairMap_mem_noCriticalSub_upperRight {d : Local.Index 2} {l : SimplexCategoryᵒᵖ}
    (g : Local.Index.mk 1 unitIndex ⟶ d)
    (y : (((Local.part Local.pairRegion).toDiagram ⋙ tensorRight S).obj d).obj l)
    (hy : (y.1.1 : Local.Index.mk 1 pairIndex ⟶ d) = Local.faceHom
      (boxVertices 2 3 (by decide) 1 2 (by decide)) (Function.Embedding.refl (Fin 1)) ≫ g) :
    noCriticalSub.Mem (((A.pairMap Rd).app d).app l y) := by
  refine A.pairMap_mem_noCriticalSub Rd y fun p ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    rw [hy] at h <;> replace h := span_faceGrid_subset g _ p h
  · have h' : (1 / 16 : ℝ) < -1 := (h 1).1
    norm_num at h'
  · have h' : (-1 / 32 : ℝ) < -1 := (h 0).1
    norm_num at h'

end CobordismLow.Sites
