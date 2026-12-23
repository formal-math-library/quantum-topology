import Canon.CobordismLow.Structured.Proofs.Local.Subdiagram
import Canon.CobordismSingularities.Structured.Datum
import Canon.CobordismSingularities.Structured.Proofs.Excision.EmptyTop

/-!
# The shorter datum among the bordisms with empty deepest stratum

The bordisms of a datum of length `k + 1` with empty deepest stratum form a subdiagram of all of
them, and the inclusion of the shorter datum is a weak equivalence onto it at every index.

## Main definitions

* `CobordismSingularities.Structured.Excision.topEmptySub X`: these bordisms.
* `CobordismSingularities.Structured.Excision.toTopEmptySub X`: the shorter datum into them.

## Main results

* `CobordismSingularities.Structured.Excision.isWeakEquivalence_toTopEmptySub`.
-/

open CategoryTheory Simplicial Opposite Set HigherBord HigherCat CobordismLow

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k : ℕ} (X : StructuredSingularityDatum n (k + 1))

/-- The bordisms with empty deepest stratum as a subdiagram. -/
def topEmptySub : Local.Sub (Functor.uncurry.obj X.bord : Local.Diagram n) :=
  Local.Sub.ofMem (fun {_ _} z ↦ TopEmpty z)
    (fun {d _ _} f _ hz ↦ (topEmptyPart X.toStructuredShape d.2 d.1).map f hz)
    fun {d d'} a {l} z hz γ ↦ by
      show (⋃ β : Fin d.1, ⋃ (_ : a.1.hom.toFun β.succ = γ.succ),
        z.1.2.1 (Fin.last (k + 1)) β) ∩ _ = ∅
      simp [show ∀ β, z.1.2.1 (Fin.last (k + 1)) β = ∅ from hz]

/-- An included bordism has empty deepest stratum. -/
theorem mem_topEmptySub_inclusion {d : Local.Index n} {L : SimplexCategoryᵒᵖ}
    (z : ((Functor.uncurry.obj X.below.bord).obj d).obj L) :
    (topEmptySub X).Mem (((Functor.uncurry.map X.inclusion).app d).app L z) :=
  fun β ↦ by
    show X.toStructuredShape.shiftGraphs z.1.2.1 (Fin.last (k + 1)) β = _
    simp only [StructuredShape.shiftGraphs, Fin.lastCases_last]

/-- The shorter datum as bordisms with empty deepest stratum. -/
def toTopEmptySub : Functor.uncurry.obj X.below.bord ⟶ (topEmptySub X).toDiagram :=
  Local.Sub.lift (Functor.uncurry.map X.inclusion) (topEmptySub X) (mem_topEmptySub_inclusion X)

/-- The shorter datum is the bordisms with empty deepest stratum, up to weak equivalences at every
index. -/
theorem isWeakEquivalence_toTopEmptySub (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((toTopEmptySub X).app d) :=
  isWeakEquivalence_toTopEmpty (X := X.toStructuredShape) ((toTopEmptySub X).app d)
    (fun _ _ ↦ rfl)
    (fun _ q j β ↦ by
      show X.toStructuredShape.shiftGraphs q.1.2.1 _ β = _
      simp only [StructuredShape.shiftGraphs]
      exact congrFun (Fin.lastCases_castSucc
        (motive := fun j ↦ Fin _ → Set (X.toStructuredShape.Graph j _)) j) β)
    fun _ q i j β ↦ by
      show StructuredShape.shiftWalls q.1.2.2 i.castSucc j β = _
      simp only [StructuredShape.shiftWalls, Fin.lastCases_castSucc]

end CobordismSingularities.Structured.Excision
