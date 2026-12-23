import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.Bounded
import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.Graphs
import Canon.CobordismProgram.CobordismCategory.Proofs.Levels.Spaces

/-!
# Long manifolds with cuts in one euclidean space are the union of their stages

The smooth families with cuts of all stages map to the long manifolds with cuts in one euclidean
space by taking the graphs of their bundle maps.  These maps commute with adding a last
coordinate, are injective and cover everything, so these long manifolds with cuts are the union
of the stages.

## Main definitions

* `CobordismProgram.CutsResolution.graphCuts θ q`: the graphs, as a map of simplicial spaces.
* `CobordismProgram.CutsResolution.stageIncl θ q`: the same on the diagonals.

## Main results

* `CobordismProgram.CutsResolution.cutsStep_stageIncl`
* `CobordismProgram.CutsResolution.stageIncl_injective`
* `CobordismProgram.CutsResolution.exists_stageIncl_eq`
-/

open CategoryTheory Set Bundle HigherBord CobordismProgram.Submanifolds

noncomputable section

namespace CobordismProgram.CutsResolution

open Smoothing Bisimplicial Stages LongManifold

variable {d l p q : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The long manifolds with cuts of a smooth family with cuts. -/
def toLongCuts {v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member (kind θ (q + 1))}
    (hv : IsSmoothCuts (kind θ (q + 1)) d p v) :
    LongCuts (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d p l where
  cuts i s := (v s).1 i
  isSmooth_cuts := hv.2.1
  monotone_cuts s := (hv.1.2.2.1 s).1
  eq_or_ne := eq_or_ne_of_isSmoothCuts hv
  graph := valueGraph fun s ↦ (v s).2
  isFamily := isStructuredFamily_valueGraph (B := ∅)
    ⟨isMember_longClass_empty_iff.2 hv.1.2.2.2, hv.2.2⟩
  regular i s _ hz hzp := regular_valueGraph_of_isSmoothCuts hv i hz <| by
    rw [hzp]

/-- The graphs of a smooth family with cuts lie in one euclidean space. -/
theorem isBoundedFamily_toLongCuts {v : ExtSimplex l → (Fin (p + 1) → ℝ) × Member (kind θ (q + 1))}
    (hv : IsSmoothCuts (kind θ (q + 1)) d p v) :
    IsBoundedFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d (toLongCuts θ hv).graph :=
  isBoundedFamily_valueGraph (B := ∅) ⟨isMember_longClass_empty_iff.2 hv.1.2.2.2, hv.2.2⟩

/-- Taking graphs. -/
def graphCuts (q : ℕ) : smoothCuts (kind θ (q + 1)) d ⟶
    boundedCuts (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d where
  app _ :=
    { app := fun _ ↦ ↾fun v ↦ ⟨toLongCuts θ v.2, isBoundedFamily_toLongCuts θ v.2⟩
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun v ↦
        Subtype.ext <| LongCuts.ext (by exact rfl)
          (by exact valueGraph_comp (fun s ↦ (v.1 s).2) f.unop.toOrderHom) }
  naturality _ _ _ := rfl

/-- Taking graphs, on the diagonals. -/
def stageIncl (q : ℕ) : longCutsStage θ q ⟶
    diag.obj (boundedCuts (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d) :=
  diag.map (graphCuts θ q)

/-- Taking graphs commutes with adding a last coordinate. -/
theorem stabiliseCuts_graphCuts (q : ℕ) :
    stabiliseCuts θ q ≫ graphCuts θ (q + 1) = graphCuts θ q := by
  ext P L v
  exact Subtype.ext <| LongCuts.ext (by exact rfl)
    (by exact valueGraph_stabilise fun s ↦ (v.1 s).2)

/-- On the diagonals too taking graphs commutes with adding a last coordinate. -/
theorem cutsStep_stageIncl (q : ℕ) : cutsStep θ q ≫ stageIncl θ (q + 1) = stageIncl θ q :=
  congrArg diag.map (stabiliseCuts_graphCuts θ q)

/-- Taking graphs is injective. -/
theorem graphCuts_injective (q : ℕ) (P L : SimplexCategoryᵒᵖ) :
    Function.Injective (((graphCuts θ q).app P).app L) := fun v v' h ↦
  Subtype.ext (isSmoothCuts_ext v.2 v'.2
    (fun s ↦ funext fun i ↦
      congrFun (congrFun (congrArg LongCuts.cuts (congrArg Subtype.val h)) i) s)
    (congrArg LongCuts.graph (congrArg Subtype.val h) :))

/-- Every long manifold with cuts in one euclidean space is at some stage. -/
theorem exists_graphCuts_eq (P L : SimplexCategoryᵒᵖ)
    (x : ((boundedCuts (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d).obj P).obj L) :
    ∃ q y, ((graphCuts θ q).app P).app L y = x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨q₀, h⟩ := exists_isSmoothCuts_of_isBoundedFamily hx x.isSmooth_cuts
    x.monotone_cuts x.eq_or_ne fun i z hz hzi ↦ x.regular i z.1.1.2.2 z hz
      (Prod.ext (funext fun k ↦ by rw [Subsingleton.elim k 0, hzi]) rfl)
  obtain ⟨v, hv, hcuts, hgraph⟩ := h q₀ le_rfl
  exact ⟨q₀, ⟨v, hv⟩,
    Subtype.ext (LongCuts.ext (funext fun i ↦ funext fun s ↦ hcuts s i) hgraph)⟩

/-- On the diagonals too taking graphs is injective. -/
theorem stageIncl_injective (q : ℕ) (L : SimplexCategoryᵒᵖ) :
    Function.Injective ((stageIncl θ q).app L) :=
  graphCuts_injective θ q L L

/-- On the diagonals too everything is at some stage. -/
theorem exists_stageIncl_eq (L : SimplexCategoryᵒᵖ)
    (x : (diag.obj (boundedCuts (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d)).obj L) :
    ∃ q y, (stageIncl θ q).app L y = x :=
  exists_graphCuts_eq θ L L x

end CobordismProgram.CutsResolution
