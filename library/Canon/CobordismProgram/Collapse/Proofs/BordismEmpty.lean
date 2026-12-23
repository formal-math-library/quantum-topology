import Canon.CobordismProgram.Collapse.Proofs.BordismLoops
import Canon.CobordismProgram.Excision.Proofs.OverEmpty
import Canon.CobordismProgram.Excision.Proofs.GroupLocal

/-!
# The collapse over the empty set

Over the empty set all members are empty, so the loops there are points and the map from the
realised bordisms is local.

## Main results

* `CobordismProgram.Collapse.isWeakEquivalence_toUnit_overSub_empty`
* `CobordismProgram.Collapse.isGroupLocal_bordismToLoops_empty`
-/

open CategoryTheory Simplicial Opposite Set Bundle Canon.Bordism CobordismProgram.Submanifolds
open CobordismLow (valuesOver)
open CobordismProgram.Excision (realisedSub IsGroupLocal)
open CartesianMonoidalCategory (toUnit toUnit_unique)

noncomputable section

namespace CobordismProgram.Collapse

variable {d : ℕ} {X : Type} [TopologicalSpace X] (θ : C(X, TopCat.infiniteGrassmannian d))

/-- Values over the empty set leave only the empty member. -/
theorem ValuesIn.eq_emptyMember {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ' : C(X, TopCat.infiniteGrassmannian d)} {μ : Member (thetaKind θ' E)}
    (h : ValuesIn (∅ : Set X) μ) : μ = emptyMember _ := by
  funext e
  cases hy : μ e with
  | none => rfl
  | some y => exact (h e y hy).elim

/-- The empty loop. -/
def emptyLoop (m : ℕ) (l : SimplexCategoryᵒᵖ) : (closedStage (colours θ m) 0).obj l :=
  ⟨fun _ _ ↦ emptyMember _, ⟨IsFamily.empty, fun _ _ _ ↦ rfl⟩⟩

/-- Over the empty set the levels of the loops are weakly contractible. -/
theorem isWeakEquivalence_toUnit_overSub_empty (e : CobordismLow.Local.Index 0) :
    HigherCat.IsWeakEquivalence (toUnit ((overSub θ ∅).toDiagram.obj e)) := by
  have hsub : ∀ l, Subsingleton (((overSub θ ∅).toDiagram.obj e).obj l) := fun l ↦
    ⟨fun ⟨z, q, v, hv, hz⟩ ⟨z', q', v', hv', hz'⟩ ↦ Subtype.ext (by
      let m : ℕ := e.1
      have h₁ := hv.map_le (le_max_left q q')
      have h₂ := hv'.map_le (le_max_right q q')
      have he : ((closedLadder (colours θ m)).map (homOfLE (le_max_left q q'))).app l v =
          ((closedLadder (colours θ m)).map (homOfLE (le_max_right q q'))).app l v' :=
        Subtype.ext (funext fun s ↦ funext fun y ↦
          ((h₁ s y).eq_emptyMember (θ' := colours θ m)).trans
            ((h₂ s y).eq_emptyMember (θ' := colours θ m)).symm)
      have w : ∀ {r r' : ℕ} (h : r ≤ r') (x : (closedStage (colours θ m) r).obj l),
          (stageIncl θ m r').app l (((closedLadder (colours θ m)).map (homOfLE h)).app l x) =
            (stageIncl θ m r).app l x := fun h x ↦
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (Limits.colimit.w (closedLadder (colours θ m)) (homOfLE h)) l) x
      exact hz.symm.trans ((w (le_max_left q q') v).symm.trans
        ((congrArg _ he).trans ((w (le_max_right q q') v').trans hz'))))⟩
  let m : ℕ := e.1
  let x : ((overSub θ ∅).toDiagram.obj e).obj (op ⦋0⦌) :=
    ⟨(stageIncl θ m 0).app _ (emptyLoop θ m _), 0, emptyLoop θ m _,
      fun _ _ _ _ h ↦ by simp [emptyLoop, emptyMember] at h, rfl⟩
  have : IsIso (toUnit ((overSub θ ∅).toDiagram.obj e)) :=
    ⟨SSet.const x, SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun _ => (hsub l).elim _ _,
      toUnit_unique _ _⟩
  exact HigherCat.isWeakEquivalence_of_isIso _

/-- Over the empty set the map from the realised bordisms is group-local. -/
theorem isGroupLocal_bordismToLoops_empty :
    IsGroupLocal (CobordismLow.Local.Sub.restrictMap (bordismToLoops θ) _ _
      (mapsInto_bordismToLoops θ ∅)) :=
  Excision.isGroupLocal_of_isLocal (Excision.isLocal_of_contractible_valuesOver_empty
    (fun _ _ ↦ rfl) (isWeakEquivalence_toUnit_overSub_empty θ) _)

end CobordismProgram.Collapse
