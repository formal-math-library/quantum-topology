import Canon.CobordismGeneral.Generation.Proofs.Classes.Disjoint
import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseData
import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseWindow
import Canon.CobordismGeneral.Generation.Proofs.Models.Framing
import Canon.CobordismGeneral.Generation.Proofs.Pairs.Cell
import Canon.CobordismGeneral.Generation.Proofs.Pairs.Filtration
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Steps
import Canon.CobordismGeneral.Generation.Proofs.Steps.Local
import Canon.CobordismGeneral.Generation.Proofs.Steps.Reading

/-!
# The step of Morse points of one index

At the step of index `k` a point which is not old is a Morse point of index `k`, and the rows of
its framing are independent and move continuously.  So the step reads its new families in the
space of framings.  When the new families of each slot are read by weak equivalences, families in
the step at the cell whose Morse points have the parameters as rows, up to a weak equivalence,
attach the cell to reach the middle of the step up to a local map.

## Main definitions

* `CobordismGeneral.Generation.IsMorseStepData k`: the data allowed at the step.
* `CobordismGeneral.Generation.morseStepSub hG`: the bordisms which are one allowed part.
* `CobordismGeneral.Generation.morseReading`: the rows at the new points.

## Main results

* `CobordismGeneral.Generation.isReadable_framingRows`.
* `CobordismGeneral.Generation.isCriticalIn_isMorse_of_isNewPoint`: the data of the new points.
* `CobordismGeneral.Generation.exists_attached_morseStep`: the attachment to the step.
* `CobordismGeneral.Generation.exists_attached_beforeBirths`: to the middle of the step.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat
open Matrix

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral

open CobordismLow

namespace Generation

open Opens (fieldBord value)
open Local (Index Sub boundary part corep IsLocal)

variable {n k : ℕ}

/-- The framing rows at a Morse point are independent. -/
theorem linearIndependent_framingRows {J : CriticalData n} (hJ : J.IsRegular) (h : J.IsMorse k) :
    LinearIndependent ℝ (J.framingRows k) := by
  obtain ⟨hk, M, hM, hneg, -, hlin⟩ := (CriticalData.isMorse_iff hJ).1 h
  rw [show J.framingRows k = fun i : Fin k ↦ M *ᵥ J.label (i.castLE hk) from funext fun i ↦ by
    rw [CriticalData.framingRows_eq hk, CriticalData.framingProjection_eq hM (Or.inl hneg)]]
  exact hlin

/-- **The framing rows are read at Morse points.** -/
theorem isReadable_framingRows (k : ℕ) :
    IsReadable (fun J : CriticalData (n + 1) ↦ J.IsMorse k) fun J ↦ J.framingRows k where
  isKernelDetermined := (isOpenCondition_isMorse k).isKernelDetermined
  isKernelDetermined_value y z z' h₁ h₂ h₃ h₄ hy := by
    obtain ⟨hh, hl, -⟩ := ofJet_agree h₂ h₃ h₄
    rw [← hy]
    funext i
    simp only [CriticalData.framingRows, CriticalData.framingProjection,
      CriticalData.hessianMatrix, hh, hl]
  continuousOn := continuousOn_pi.2 fun i ↦
    (isContinuousFamily_ofJet.continuousOn_framingRows i).mono fun _ h ↦ Or.inl h

/-- The rows read at Morse points are framings. -/
theorem linearIndependent_framingRows_ofJet (z : SymmetricJet (n + 1))
    (h : (ofJet z.1).IsMorse k) : LinearIndependent ℝ ((ofJet z.1).framingRows k) :=
  linearIndependent_framingRows (isRegular_ofJet z) h

/-! ### The data of the step -/

/-- The data allowed at the step of Morse points of index `k`: those of the middle of the step
with its slope. -/
abbrev IsMorseStepData (k : ℕ) (J : CriticalData (n + 1)) : Prop :=
  J.IsBeforeBirths k ∧ J.IsMorseSlope k

/-- Regular old data are allowed: the slope of the step asks nothing of them. -/
theorem isMorseStepData_of_isInFiltration {J : CriticalData (n + 1)} (hJ : J.IsRegular)
    (h : CriticalData.IsInFiltration k J) : IsMorseStepData k J := by
  have hb : J.IsBeforeBirths k := by
    obtain ⟨i, rfl, hi⟩ := h
    exact hi.isBeforeBirths
  exact ⟨hb, fun _ _ hP ↦
    absurd h ((isMorse_of_isBeforeBirths hJ hb hP).not_isInFiltration hJ le_rfl)⟩

/-! ### The reading and the attachment -/

variable {W : Sub (fieldBord (labelType (n + 1)))}
  (hW : W ≤ criticalSub fun J ↦ J.IsBeforeBirths k)

include hW in
/-- **The data at the new points of the step.** -/
theorem isCriticalIn_isMorse_of_isNewPoint {d : Index (n + 1)} {L : SimplexCategoryᵒᵖ}
    {z : ((fieldBord (labelType (n + 1))).obj d).obj L} (p : (family z).total) (hz : W.Mem z)
    (hp : IsNewPoint (IsCriticalIn (CriticalData.IsInFiltration k)) L z p.1) :
    IsCriticalIn (fun J ↦ J.IsMorse k)
      (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p := fun c hc hcrit ↦
  have h := (isCriticalIn_and_not_of_not (isOpenCondition_isInFiltration k).isKernelDetermined
    (Q := fun J ↦ J.IsBeforeBirths k) (σ := z) (p := p) (fun c hc hcrit ↦ hW _ hz p c hc hcrit)
      hp.2).2 c hc hcrit
  CriticalData.IsBeforeBirths.isMorse_of_not h.1 h.2

variable (hstep : IsCentredStep
  (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration (n := n) k)) W)

/-- The rows at the new points of the step, as singular simplices of the framings. -/
abbrev morseReading (d : Index (n + 1)) :
    (Sub.newPart (W := W) hstep.mem_of_simplicial d : SSet.{0}) ⟶ framingSimplices k (n + 1) :=
  hstep.reading (isReadable_framingRows k) (isCriticalIn_isMorse_of_isNewPoint hW)
    linearIndependent_framingRows_ofJet d

/-- The families at the cell of a map out of the cell with parameters. -/
def cellFamily {d : Index (n + 1)} {S : SSet.{0}}
    (φ : corep d ⋙ tensorRight S ⟶ fieldBord (labelType (n + 1))) {l : SimplexCategoryᵒᵖ}
    (u : S.obj l) : StructuredFamily (fieldStructure (labelType (n + 1))) (Semiadditive.rank d.1)
      (fun i ↦ (d.2.unop i).len) l.unop :=
  (φ.app d).app l (𝟙 d, u)

variable {S : SSet.{0}}
  (φ : corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S ⟶ fieldBord (labelType (n + 1)))
  (R : DimensionOne.SimplexReading S (FramingSpace k (n + 1)))
  (hread : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l) (s : Canon.TopologicalSimplex l.unop.len),
    ∃ (p : (cellFamily φ u).family.total) (c : Coord (n + 1) → Bordism.Ambient (n + 1)),
      p.1.2 = s ∧
        IsFrameChart (fibre (cellFamily φ u).family.total p.1.2) p.1.1
          (value (cellFamily φ u) p).1 c ∧
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 ∧
        (criticalData c (value (cellFamily φ u) p).2).IsMorse k ∧
        (criticalData c (value (cellFamily φ u) p).2).framingRows k = (R.read u s).1)

include hread in
/-- A family at the cell with a Morse point of the index is not old. -/
theorem not_mem_filtration_cell (l : SimplexCategoryᵒᵖ) (u : S.obj l) :
    ¬ (Tower.pointSub (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration k))).Mem
      ((φ.app _).app l (𝟙 (Index.mk 1 (cubeIndex (n + 1))), u)) := by
  obtain ⟨p, c, -, hc, hcrit, hm, -⟩ := hread l u (stdSimplex.vertex 0)
  exact not_hasCriticalPointsIn_isInFiltration p hc hcrit hm le_rfl

variable (hφ : ∀ {d : Index (n + 1)} {l : SimplexCategoryᵒᵖ}
  (z : ((corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S).obj d).obj l),
    W.Mem ((φ.app d).app l z))

include hW hread in
/-- The rows at the cell are those of the parameters. -/
theorem cellNew_comp_morseReading :
    hstep.cellNew φ hφ (not_mem_filtration_cell φ R hread) ≫ morseReading hW hstep _ =
      Sites.readingMap R := by
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun u ↦
    congrArg ((TopCat.of (FramingSpace k (n + 1))).toSSetObjEquiv l).symm
      (ContinuousMap.ext fun s ↦ Subtype.ext ?_)
  obtain ⟨p, c, rfl, hc, hcrit, hm, hrows⟩ := hread l u s
  have hnew : IsNewPoint (IsCriticalIn (CriticalData.IsInFiltration k)) l
      ((φ.app _).app l (𝟙 (Index.mk 1 (cubeIndex (n + 1))), u)) p.1 :=
    ⟨p.2, fun hold ↦ hm.not_isInFiltration (isRegular_criticalData hc.contDiffAt_snd _) le_rfl
      (hold c hc hcrit)⟩
  refine (hstep.read_newValues _ _ _
    ((hstep.cellNew φ hφ (not_mem_filtration_cell φ R hread)).app l u) p hnew).trans ?_
  exact (readAt_eq (isReadable_framingRows k) hc hcrit).trans hrows

include hread in
/-- **The step of Morse points attaches its cell.** -/
theorem exists_attached_morseStep (hR : Canon.IsWeakEquivalence (Sites.readingMap R))
    (hslot : ∀ (d : Index (n + 1))
      (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d),
      Canon.IsWeakEquivalence
        ((Sub.slotPart hstep.mem_of_simplicial (slotMap (hstep.isSiteMarking d)) t).ι ≫
          morseReading hW hstep d)) :
    ∃ (P : Local.Diagram (n + 1))
      (v : (part (boundary 1 (cubeIndex (n + 1)))).toDiagram ⋙ tensorRight S ⟶
        (filtration n k).toDiagram)
      (a : (filtration n k).toDiagram ⟶ P)
      (c : corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S ⟶ P) (e : P ⟶ W.toDiagram),
      IsPushout v (Functor.whiskerRight (part (boundary 1 (cubeIndex (n + 1)))).ι (tensorRight S))
          a c ∧
        IsLocal e ∧ a ≫ e = Sub.homOfLE hstep.le ∧ c ≫ e = Sub.lift φ W hφ := by
  obtain ⟨P, a, c, e, hP, he, hae, hce⟩ := hstep.exists_attached_of_reading
    (isReadable_framingRows k) (isCriticalIn_isMorse_of_isNewPoint hW)
    linearIndependent_framingRows_ofJet φ hφ (not_mem_filtration_cell φ R hread)
    ((cellNew_comp_morseReading hW hstep φ R hread hφ).symm ▸ hR) hslot
  exact ⟨P, _, a, c, e, hP, he, hae, hce⟩

omit φ hread hφ in
/-- **The middle of the step is attached by the cell.** For a map of the cell into the middle
whose families lie in a step which includes locally there. -/
theorem exists_attached_beforeBirths
    (Φ : corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S ⟶
      (criticalSub fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths k).toDiagram)
    (hΦ : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l),
      W.Mem (((Φ ≫ (criticalSub fun J ↦ J.IsBeforeBirths k).ι).app _).app l
        (𝟙 (Index.mk 1 (cubeIndex (n + 1))), u)))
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
        ((Sub.slotPart hstep.mem_of_simplicial (slotMap (hstep.isSiteMarking d)) t).ι ≫
          morseReading hW hstep d))
    (hWloc : IsLocal (Sub.homOfLE hW)) :
    ∃ (P : Local.Diagram (n + 1))
      (w₀ : (part (boundary 1 (cubeIndex (n + 1)))).toDiagram ⋙ tensorRight S ⟶
        (filtration n k).toDiagram)
      (a : (filtration n k).toDiagram ⟶ P)
      (c : corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S ⟶ P)
      (e : P ⟶ (criticalSub fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths k).toDiagram),
      IsPushout w₀ (Functor.whiskerRight (part (boundary 1 (cubeIndex (n + 1)))).ι (tensorRight S))
          a c ∧
        IsLocal e ∧ a ≫ e = Sub.homOfLE (filtration_le_beforeBirths n k) ∧ c ≫ e = Φ := by
  have hφ : ∀ {d : Index (n + 1)} {l : SimplexCategoryᵒᵖ}
      (z : ((corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S).obj d).obj l),
        W.Mem (((Φ ≫ (criticalSub fun J ↦ J.IsBeforeBirths k).ι).app d).app l z) :=
    fun {_ l} z ↦ by
      rw [app_eq_map _ z]
      exact W.mem_app z.1 (hΦ l z.2)
  obtain ⟨P, v, a, c, e, h⟩ := exists_attached_morseStep hW hstep _ R hread hφ hR hslot
  exact exists_attached_trans_of_isLocal hWloc (Sub.lift_ι _ W hφ) rfl ⟨P, a, c, e, h⟩

/-! ### The step given by the Morse form -/

omit hW hstep φ hread hφ

variable (hG : Tower.IsPartProperty
  (stepPart (IsMorseStepData k : CriticalData (n + 1) → Prop) (CriticalData.IsInFiltration k)
    (morseFormPart n k)))

/-- The bordisms which are one allowed part at the step. -/
abbrev morseStepSub : Sub (fieldBord (labelType (n + 1))) := Tower.singleSub hG

/-- The old bordisms are among them. -/
theorem filtration_le_morseStepSub : filtration n k ≤ morseStepSub hG :=
  fun _ _ _ h ↦ ⟨IsLocallyConstant.const _, fun _ ↦ univ, fun _ ↦ isOpen_univ, fun _ ↦
    ⟨mem_univ _, fun p _ c hc hcrit ↦
      isMorseStepData_of_isInFiltration (isRegular_criticalData hc.contDiffAt_snd _)
        (h p c hc hcrit),
      Or.inl fun p _ ↦ h p⟩⟩

/-- They lie in the middle of the step. -/
theorem morseStepSub_le_beforeBirths :
    morseStepSub hG ≤ criticalSub fun J ↦ J.IsBeforeBirths k :=
  (singleSub_le_criticalSub hG).trans (criticalSub_mono fun _ h ↦ h.1)

omit hG in
/-- The allowed parts of the step form a property of parts. -/
theorem isPartProperty_morseStep : Tower.IsPartProperty
    (stepPart (IsMorseStepData k : CriticalData (n + 1) → Prop) (CriticalData.IsInFiltration k)
      (morseFormPart n k)) :=
  isPartProperty_stepPart (isOpenCondition_morseStep k) (isOpenCondition_isInFiltration k)
    isPartProperty_morseFormPart morseFormPart_mono

/-- **The step has one new point in each member** when a family with the form has one centre in
each member, continuously, and data there which are not old. -/
theorem isCentredStep_morseStepSub
    (hcentre : ∀ {m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a),
        morseFormPart n k σ univ → ∀ e s, IsCentre σ e s →
          ∃ c : Canon.TopologicalSimplex a.len → Bordism.Ambient (n + 1), Continuous c ∧
            ∀ q : Point (n + 1) a.len, IsCentre σ q.1 q.2 ↔ q.1 = c q.2)
    (hnew : ∀ {m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a),
        morseFormPart n k σ univ → ∀ p : σ.family.total, IsCentre σ p.1.1 p.1.2 →
          ¬ IsCriticalIn (CriticalData.IsInFiltration k) σ p) :
    IsCentredStep (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration (n := n) k))
      (morseStepSub hG) :=
  isCentredStep_singleSub hG _ (filtration_le_morseStepSub hG)
    (fun _ _ h ↦ isCentre_of_not_isCriticalIn h) (fun σ W hW hσ ↦ morseFormPart_univ σ W hW hσ)
    hcentre fun σ hF p hp _ ↦ hnew σ hF p hp

end Generation

end CobordismGeneral
