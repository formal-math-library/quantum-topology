import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseLocal
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseStep

/-!
# The new families of the step of Morse points

A family is new at the step of index `k` when its data are allowed, it has the Morse form and some
member has a centre; its slot is that of any centre.  So families with the form at the cell, whose
rows give the parameters up to a weak equivalence, attach the cell to reach the middle of the
step, as soon as the new families of each slot are read by weak equivalences.

## Main results

* `CobordismGeneral.Generation.mem_newPart_morseStep_iff`: the new families.
* `CobordismGeneral.Generation.mem_slotPart_morseStep_iff`: those of one slot.
* `CobordismGeneral.Generation.exists_attached_morse`: the attachment.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

open CobordismLow
open Opens (fieldBord value)
open Local (Index Sub boundary part corep IsLocal)

variable {n k : ℕ} {d : Index (n + 1)} {L : SimplexCategoryᵒᵖ}

/-- A family is one allowed part of the Morse step exactly when its data are allowed and they are
all old or it has the form. -/
theorem mem_morseStepSub_iff (z : ((fieldBord (labelType (n + 1))).obj d).obj L) :
    (morseStepSub (isPartProperty_morseStep (n := n) (k := k))).Mem z ↔
      (criticalSub (IsMorseStepData k : CriticalData (n + 1) → Prop)).Mem z ∧
        ((filtration n k).Mem z ∨ morseFormPart n k
          (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) univ) := by
  refine (mem_singleSub_siteParts_iff _ fun σ W hW hσ ↦ morseFormPart_univ σ W hW hσ).trans ?_
  exact ⟨fun h ↦ ⟨fun p ↦ h.1 p trivial, h.2.imp_left fun h' p ↦ h' p trivial⟩,
    fun h ↦ ⟨fun p _ ↦ h.1 p, h.2.imp_left fun h' p _ ↦ h' p⟩⟩

variable (hk : k ≤ n + 1)
include hk

/-- At a centre of a family with the form the data are not old. -/
theorem isNewPoint_of_morseFormPart {z : ((fieldBord (labelType (n + 1))).obj d).obj L}
    (hF : morseFormPart n k (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) univ)
    {p : (family z).total}
    (hp : IsCentre (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p.1.1 p.1.2) :
    IsNewPoint (IsCriticalIn (CriticalData.IsInFiltration k)) L z p.1 := by
  obtain ⟨c, hc, hcrit⟩ := (isCentre_iff_exists_frameChart _ p).1 hp
  exact ⟨p.2, fun h₀ ↦ not_isInFiltration_morseFormPart hk hF p c hc hcrit (h₀ c hc hcrit)⟩

/-- **The new families of the Morse step.** -/
theorem mem_newPart_morseStep_iff (z : ((fieldBord (labelType (n + 1))).obj d).obj L) :
    z ∈ (Sub.newPart (W := morseStepSub (isPartProperty_morseStep (n := n) (k := k)))
        (isCentredStep_morseStep hk).mem_of_simplicial d).obj L ↔
      (criticalSub (IsMorseStepData k : CriticalData (n + 1) → Prop)).Mem z ∧
        morseFormPart n k (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) univ ∧
          ∃ p : (family z).total,
            IsCentre (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _)
              p.1.1 p.1.2 := by
  refine ⟨fun ⟨hW, hold⟩ ↦ ?_, fun ⟨hQ, hF, p, hp⟩ ↦
    ⟨(mem_morseStepSub_iff z).2 ⟨hQ, Or.inr hF⟩,
      fun hold ↦ (isNewPoint_of_morseFormPart hk hF hp).2 (hold ⟨p.1, p.2⟩)⟩⟩
  obtain ⟨hQ, hor⟩ := (mem_morseStepSub_iff z).1 hW
  obtain ⟨p, hp⟩ := ((isCentredStep_morseStep hk).isSiteMarking d).exists_point
    (z := z) ⟨hW, hold⟩
  exact ⟨hQ, hor.resolve_left hold, ⟨p, hp.1⟩, isCentre_of_not_isCriticalIn (p := ⟨p, hp.1⟩) hp.2⟩

/-- **The new families of one slot** are those with a centre there; then all centres are there. -/
theorem mem_slotPart_morseStep_iff
    (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d)
    (z : (Sub.newPart (W := morseStepSub (isPartProperty_morseStep (n := n) (k := k)))
        (isCentredStep_morseStep hk).mem_of_simplicial d : SSet.{0}).obj L) :
    z ∈ (Sub.slotPart (isCentredStep_morseStep hk).mem_of_simplicial
        (slotMap ((isCentredStep_morseStep hk).isSiteMarking d)) t).obj L ↔
      ∀ p : (family z.1).total,
        IsCentre (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p.1.1 p.1.2 →
          slotAt z.1 p = t.1 := by
  obtain ⟨-, hF, p₀, hp₀⟩ := (mem_newPart_morseStep_iff hk z.1).1 z.2
  rw [(isCentredStep_morseStep hk).mem_slotPart_iff t z]
  refine ⟨fun ⟨q, hq, hqt⟩ p hp ↦ ?_, fun h ↦ ⟨p₀, isNewPoint_of_morseFormPart hk hF hp₀, h p₀ hp₀⟩⟩
  exact (((isCentredStep_morseStep hk).isSiteMarking d).slotAt_eq z.2
    (isNewPoint_of_morseFormPart hk hF hp) hq).trans hqt

variable {S : SSet.{0}} (R : DimensionOne.SimplexReading S (FramingSpace k (n + 1)))
  (Φ : corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S ⟶
    (criticalSub fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths k).toDiagram)

/-- **Morse points of index `k` attach a cell with parameters.** A map of the cell into the middle
of the step, of families with the form and allowed data whose Morse points have rows giving the
parameters up to a weak equivalence, attaches the middle of the step as soon as the new families
of each slot are read by weak equivalences. -/
theorem exists_attached_morse
    (hform : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l), morseFormPart n k
      (cellFamily (Φ ≫ (criticalSub fun J ↦ J.IsBeforeBirths k).ι) u) univ)
    (hdata : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l), HasCriticalPointsIn
      (IsMorseStepData k) (cellFamily (Φ ≫ (criticalSub fun J ↦ J.IsBeforeBirths k).ι) u))
    (hread : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l) (s : Canon.TopologicalSimplex l.unop.len),
      let σ := cellFamily (Φ ≫ (criticalSub fun J ↦ J.IsBeforeBirths k).ι) u
      ∃ (p : σ.family.total) (c : Coord (n + 1) → Bordism.Ambient (n + 1)), p.1.2 = s ∧
        IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c ∧
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 ∧
        (criticalData c (value σ p).2).IsMorse k ∧
        (criticalData c (value σ p).2).framingRows k = (R.read u s).1)
    (hR : Canon.IsWeakEquivalence (Sites.readingMap R))
    (hslot : ∀ (d : Index (n + 1))
      (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d),
      Canon.IsWeakEquivalence
        ((Sub.slotPart (isCentredStep_morseStep hk).mem_of_simplicial
          (slotMap ((isCentredStep_morseStep hk).isSiteMarking d)) t).ι ≫
            morseReading (morseStepSub_le_beforeBirths _) (isCentredStep_morseStep hk) d)) :
    ∃ (P : Local.Diagram (n + 1))
      (w₀ : (part (boundary 1 (cubeIndex (n + 1)))).toDiagram ⋙ tensorRight S ⟶
        (filtration n k).toDiagram)
      (a : (filtration n k).toDiagram ⟶ P)
      (c : corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S ⟶ P)
      (e : P ⟶ (criticalSub fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths k).toDiagram),
      IsPushout w₀ (Functor.whiskerRight (part (boundary 1 (cubeIndex (n + 1)))).ι (tensorRight S))
          a c ∧
        IsLocal e ∧ a ≫ e = Sub.homOfLE (filtration_le_beforeBirths n k) ∧ c ≫ e = Φ :=
  exists_attached_beforeBirths _ (isCentredStep_morseStep hk) R Φ
    (fun l u ↦ (mem_morseStepSub_iff _).2 ⟨hdata l u, Or.inr (hform l u)⟩) hread hR hslot
    (isLocal_morseStepSub _)

end CobordismGeneral.Generation
