import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddleCentred

/-!
# The step of saddles attaches a cell with parameters

The new families of one slot at the step of saddles are the families of saddles of that part and
slot.  So families at the cell with saddles, mapped by weak equivalences onto the families of
saddles of every slot, attach their cell.

## Main results

* `CobordismLow.Sites.mem_saddlePart_iff`: the new families of one slot.
* `CobordismLow.Sites.exists_attached_saddleStepSub`: the attachment, with the cell exposed.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo (criticalPoints)
open CobordismLow.DimensionTwo.Framed

noncomputable section

namespace CobordismLow.Sites

open Local (Index unitIndex Sub boundary part corep vertexMap)
open Opens (fieldBord value)
open CobordismLow.DimensionTwo.Generation (minimumSub)

variable {d : Index 2} {L : SimplexCategoryᵒᵖ}

/-- A critical point has a critical frame chart. -/
theorem exists_frameChart_critical {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure labelType) m k a} (p : σ.family.total)
    (h : p.1 ∈ criticalPoints σ.family 1) :
    ∃ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 := by
  by_contra hno
  push Not at hno
  exact h.2 ((Slices.forall_frameChart_iff_surjects σ p).1 hno)

/-- **The new families of one slot at the step of saddles.** -/
theorem mem_saddlePart_iff
    (t : Sub.OffPart (part (boundary 1 unitIndex)) d)
    (z : ((fieldBord labelType).obj d).obj L) :
    z ∈ (saddlePart d (offLabel t) fun i ↦ vertexMap t.1 i).obj L ↔
      saddleStepSub.Mem z ∧ ∃ p : (family z).total,
        IsNewPoint (IsCriticalIn CriticalData.IsMinimum) L z p.1 ∧ slotAt z p = t.1 := by
  refine ⟨fun hz ↦ ?_, fun ⟨hW, p, hp, hpt⟩ ↦ ?_⟩
  · replace hz : IsSaddleAt _ _ (z : StructuredFamily (fieldStructure labelType) _ _ L.unop) := hz
    have hW : saddleStepSub.Mem z :=
      (mem_singleSub_stepPart_iff _ fun σ W hW hσ ↦ saddleFormPart_univ σ W hW hσ).2
        ⟨fun p _ c hc hcrit ↦ ⟨Or.inr (hz.data p c hc hcrit).1, fun _ ↦ (hz.data p c hc hcrit).2⟩,
          Or.inr hz.form⟩
    obtain ⟨e, he, hns⟩ := hz.hasCritical (stdSimplex.vertex 0)
    have hcrit : ((e, stdSimplex.vertex 0) : Point 2 L.unop.len) ∈
        criticalPoints (family z) 1 := ⟨he, hns⟩
    refine ⟨hW, ⟨_, he⟩, ⟨he, fun hmin ↦ ?_⟩,
      (slotAt_eq_iff t z ⟨_, he⟩).2 ⟨hz.mem_part _ hcrit, hz.slot_eq _ hcrit⟩⟩
    obtain ⟨c, hc, hzero⟩ := exists_frameChart_critical ⟨_, he⟩ hcrit
    exact IsMinimum.not_saddle_or_birth (hmin c hc hzero) (Or.inl (hz.data _ c hc hzero).1)
  obtain ⟨hQ, hor⟩ :=
    (mem_singleSub_stepPart_iff _ fun σ W hW hσ ↦ saddleFormPart_univ σ W hW hσ).1 hW
  have hform := hor.resolve_left fun hold ↦ hp.2 (hold p trivial)
  have hpcrit : p.1 ∈ criticalPoints (family z) 1 :=
    ⟨p.2, not_surjects_of_not_isCriticalIn (p := p) fun h ↦ hp.2 h⟩
  have hev := hasCriticalEverywhere_of_exists hform ⟨_, hpcrit⟩
  -- each critical point is a new point
  have hnew : ∀ q : (family z).total, q.1 ∈ criticalPoints (family z) 1 →
      IsNewPoint (IsCriticalIn CriticalData.IsMinimum) L z q.1 := fun q hq ↦ by
    obtain ⟨ch, hch, hzero⟩ := exists_frameChart_critical q hq
    exact ⟨q.2, fun hmin ↦
      not_isMinimum_of_saddleFormPart hform q ch hch hzero (hmin ch hch hzero)⟩
  have hslot : ∀ q : (family z).total, q.1 ∈ criticalPoints (family z) 1 → slotAt z q = t.1 :=
    fun q hq ↦ ((isCentredStep_saddleStepSub.isSiteMarking d).slotAt_eq
        ⟨hW, fun hold ↦ hp.2 (hold ⟨p.1, p.2⟩)⟩
      (hnew q hq) hp).trans hpt
  refine
    { form := hform
      hasCritical := hev
      data := fun q ch hch hzero ↦ ?_
      mem_part := fun q hq ↦ ((slotAt_eq_iff t z ⟨q, hq.1⟩).1 (hslot ⟨q, hq.1⟩ hq)).1
      slot_eq := fun q hq ↦ ((slotAt_eq_iff t z ⟨q, hq.1⟩).1 (hslot ⟨q, hq.1⟩ hq)).2 }
  obtain ⟨hkind, hslope⟩ := hQ q trivial ch hch hzero
  have hsad := hkind.resolve_left (not_isMinimum_of_saddleFormPart hform q ch hch hzero)
  exact ⟨hsad, hslope hsad⟩

/-- **The step of saddles attaches a cell with parameters** when families at the cell with saddles
go by weak equivalences onto the families of saddles of each slot. -/
theorem exists_attached_saddleStepSub
    {S : SSet.{0}} (x : S ⟶ (fieldBord labelType).obj (Index.mk 1 unitIndex))
    (hx : ∀ (l : SimplexCategoryᵒᵖ) (s : S.obj l), saddleStepSub.Mem (x.app l s))
    (hxnew : ∀ (l : SimplexCategoryᵒᵖ) (s : S.obj l), ¬ minimumSub.Mem (x.app l s))
    (hleg : ∀ (d : Index 2) (t : Sub.OffPart (part (boundary 1 unitIndex)) d)
      (j : S ⟶ (saddlePart d (offLabel t) fun i ↦ vertexMap t.1 i : SSet.{0})),
      j ≫ (saddlePart d (offLabel t) fun i ↦ vertexMap t.1 i).ι =
          x ≫ (fieldBord labelType).map t.1 → Canon.IsWeakEquivalence j) :
    ∃ (hφ : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
        (z : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj l),
          saddleStepSub.Mem (((Local.cellMap x).app d).app l z))
      (hB : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
        (z : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj l),
          (part (boundary 1 unitIndex)).Mem z.1 →
            minimumSub.Mem (((Local.cellMap x).app d).app l z))
      (P : Local.Diagram 2) (a : minimumSub.toDiagram ⟶ P)
      (c : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ P) (e : P ⟶ saddleStepSub.toDiagram),
      IsPushout
          (Sub.lift (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight S) ≫
              Local.cellMap x) minimumSub fun z ↦ hB _ z.1.2)
          (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight S)) a c ∧
        Local.IsLocal e ∧ a ≫ e = Sub.homOfLE minimumSub_le_saddleStepSub ∧
          c ≫ e = Sub.lift (Local.cellMap x) saddleStepSub hφ :=
  isCentredStep_saddleStepSub.exists_attached_cellMap x hx hxnew
    (fun d t ↦ saddlePart d (offLabel t) fun i ↦ vertexMap t.1 i)
    (fun t z ↦ mem_saddlePart_iff t z) hleg

end CobordismLow.Sites
