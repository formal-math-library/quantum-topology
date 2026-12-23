import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Slope
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Standard
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.Centred

/-!
# The steps of extrema attach cells at classes of labels

The new families of one slot at a step of extrema fall apart over disjoint open classes of the
values of the label at the centre, as these values move continuously.  When the families of each
slot and class form a contractible space, members of the cell with one parameter in each class
correspond by a weak equivalence to the new families of the slot.  So the step attaches the cell
with one parameter for each class: one for minima, four for maxima.

## Main definitions

* `CobordismLow.Sites.labelQuadrant`: the four classes of maxima.
* `CobordismLow.Sites.memberCell`: the cell of a family with one parameter.

## Main results

* `CobordismLow.Sites.IsExtremum.existsUnique_class`: each family has one class.
* `CobordismLow.Sites.mem_slotPart_iff_isExtremumAt`: the new families of one slot.
* `CobordismLow.Sites.isWeakEquivalence_leg_extremum`: the parameters of one slot.
* `CobordismLow.Sites.isWeakEquivalence_leg_maximum`: maxima.
* `CobordismLow.Sites.exists_attached_minimumStepSub`: minima.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open scoped Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace CobordismLow.Sites

open Local (Index unitIndex Sub boundary part corep vertexMap)
open Opens (fieldBord value)
open Semiadditive (rank valuesEquiv)

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k a} {ε : ℝ} {ι : Type}
  {C : ι → Set (ℝ × ℝ)}

/-- A centre has a frame chart with a critical point. -/
theorem IsCentre.exists_chart {e : Bordism.Ambient 2} {s : Canon.TopologicalSimplex a.len}
    (he : IsCentre σ e s) :
    ∃ c, IsFrameChart (fibre σ.family.total s) e (value σ ⟨(e, s), he.1⟩).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 := by
  by_contra hno
  push Not at hno
  exact he.2 ((Slices.forall_frameChart_iff_surjects σ ⟨(e, s), he.1⟩).1 hno)

/-- An open condition on the values of the label is an open condition on critical data. -/
theorem isOpenCondition_labelValues {U : Set (ℝ × ℝ)} (hU : IsOpen U) :
    IsOpenCondition fun J ↦ (J.normalLabel, J.label.2) ∈ U where
  isOpen := by
    refine hU.preimage ?_
    simp only [CriticalData.normalLabel, CriticalData.hessVV, CriticalData.hessXV, ofJet]
    fun_prop
  isKernelDetermined := fun z z' _ h₁ h₂ _ h ↦ by
    simpa [ofJet, CriticalData.normalLabel, CriticalData.hessVV, CriticalData.hessXV, h₁,
      congrArg Prod.snd h₂] using h

/-- **One class.** When the values of the label at the centres lie in disjoint open classes they
lie in one of them over the whole family. -/
theorem IsExtremum.existsUnique_class (hσ : IsExtremum σ ε) (hC : ∀ i, IsOpen (C i))
    (hdisj : ∀ i j v, v ∈ C i → v ∈ C j → i = j)
    (h : HasCriticalPointsIn (fun J ↦ ∃ i, (J.normalLabel, J.label.2) ∈ C i) σ) :
    ∃! i, HasCriticalPointsIn (fun J ↦ (J.normalLabel, J.label.2) ∈ C i) σ := by
  let A : ι → Set (Canon.TopologicalSimplex a.len) := fun i ↦ {s | ∀ p : σ.family.total,
    p.1.2 = s → IsCriticalIn (fun J ↦ (J.normalLabel, J.label.2) ∈ C i) σ p}
  have hA : ∀ i, IsOpen (A i) := fun i ↦ isOpen_setOf_forall_isCriticalIn
    ((isOpenCondition_labelValues (hC i)).isOpen.preimage continuous_snd)
    fun _ ↦ (isOpenCondition_labelValues (hC i)).isKernelDetermined
  have huniq : ∀ i j s, s ∈ A i → s ∈ A j → i = j := fun i j s hi hj ↦ by
    obtain ⟨c, hc, hcrit⟩ := (hσ.isCentre_centre s).exists_chart
    exact hdisj i j _ (hi ⟨_, (hσ.isCentre_centre s).1⟩ rfl c hc hcrit)
      (hj ⟨_, (hσ.isCentre_centre s).1⟩ rfl c hc hcrit)
  have hcov : ∀ s, ∃ i, s ∈ A i := fun s ↦ by
    obtain ⟨c₀, hc₀, hcrit₀⟩ := (hσ.isCentre_centre s).exists_chart
    obtain ⟨i, hi⟩ := h ⟨_, (hσ.isCentre_centre s).1⟩ c₀ hc₀ hcrit₀
    refine ⟨i, fun p hp c hc hcrit ↦ ?_⟩
    have hp' : IsCentre σ p.1.1 p.1.2 := ⟨p.2, fun hs ↦
      (Slices.forall_frameChart_iff_surjects σ p).2 hs c hc hcrit⟩
    obtain rfl : p = ⟨(centre σ s, s), (hσ.isCentre_centre s).1⟩ :=
      Subtype.ext (Prod.ext ((hσ.eq_centre hp').trans (congrArg (centre σ) hp)) hp)
    exact (criticalData_congr (isOpenCondition_labelValues (hC i)).isKernelDetermined _ hc hc₀
      hcrit).2 hi
  obtain ⟨i, hi⟩ := hcov (stdSimplex.vertex 0)
  have : PreconnectedSpace (Canon.TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (a.len + 1))).isPreconnected
  have hclosed : IsClosed (A i) := by
    refine isOpen_compl_iff.1 ?_
    rw [show (A i)ᶜ = ⋃ j : {j // j ≠ i}, A j from Set.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩]
    · exact isOpen_iUnion fun j ↦ hA j
    · obtain ⟨j, hj⟩ := hcov s
      exact mem_iUnion.2 ⟨⟨j, fun e ↦ hs (e ▸ hj)⟩, hj⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hs
      exact fun hs' ↦ j.2 (huniq _ _ s hj hs')
  have huniv : A i = univ := IsClopen.eq_univ ⟨hclosed, hA i⟩ ⟨_, hi⟩
  refine ⟨i, fun p ↦ (huniv ▸ mem_univ p.1.2 : p.1.2 ∈ A i) p rfl, fun j hj ↦ ?_⟩
  exact huniq j i (stdSimplex.vertex 0) (fun p _ ↦ hj p) hi

variable {Q Q₀ : CriticalData → Prop} (hQ₀ : IsOpenCondition Q₀)
  {hG : Tower.IsPartProperty (stepPart Q Q₀ (extremumFormPart ε))}
  (h : IsCentredStep (isPointProperty_isCriticalIn hQ₀) (Tower.singleSub hG))
  (hdata : ∀ J : CriticalData, 0 < ε * J.hessVV → 0 < J.det →
    (Q J ↔ ∃ i, (J.normalLabel, J.label.2) ∈ C i) ∧ (Q J → ¬ Q₀ J))

include hdata in
/-- The data at the critical points of an extremum form are new exactly when in a class. -/
theorem data_iff_of_extremumFormPart (hΦ : extremumFormPart ε σ univ) (p : σ.family.total)
    {c : ℝ × ℝ → Bordism.Ambient 2}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0) :
    (Q (criticalData c (value σ p).2) ↔ ∃ i, ((criticalData c (value σ p).2).normalLabel,
      (criticalData c (value σ p).2).label.2) ∈ C i) ∧
      (Q (criticalData c (value σ p).2) → ¬ Q₀ (criticalData c (value σ p).2)) := by
  obtain ⟨N, dom, φ, F, hφ, hF, hsign, ht⟩ := hΦ
  exact hdata _ (hφ.extremum_criticalData hF hsign ht hc hcrit).1
    (hφ.extremum_criticalData hF hsign ht hc hcrit).2

variable {d : Index 2} (t : Sub.OffPart (part (boundary 1 unitIndex)) d)

/-- The label of the part of a slot of the cell. -/
def slotLabel : Fin (Bridge.toCanonGamma.obj d.1).card :=
  (valuesEquiv _ _ t.1.1 (0 : Fin 1)).pred (((notMem_boundary_iff t.1).1 t.2).1 _)

include hdata in
/-- An extremum of a class is a new family. -/
theorem mem_newPart_of_isExtremumAt {L : SimplexCategoryᵒᵖ}
    {z : ((fieldBord labelType).obj d).obj L}
    {i : ι} {β : Fin (Bridge.toCanonGamma.obj d.1).card}
    {θ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin 2}
    (hz : IsExtremumAt ε (C i) β θ (z : StructuredFamily (fieldStructure labelType) _ _ _)) :
    z ∈ (Sub.newPart (W := Tower.singleSub hG) h.mem_of_simplicial d).obj L ∧
      ∀ s, IsNewPoint (IsCriticalIn Q₀) L z
        (centre (z : StructuredFamily (fieldStructure labelType) _ _ _) s, s) := by
  have hW : (Tower.singleSub hG).Mem z :=
    (mem_singleSub_stepPart_iff hG fun σ W ↦ extremumFormPart_univ σ W).2
      ⟨fun p _ c hc hcrit ↦ (data_iff_of_extremumFormPart hdata hz.isExtremum.form p hc
        hcrit).1.2 ⟨i, hz.label_mem p c hc hcrit⟩, Or.inr hz.isExtremum.form⟩
  have hnew : ∀ s, IsNewPoint (IsCriticalIn Q₀) L z
      (centre (z : StructuredFamily (fieldStructure labelType) _ _ _) s, s) := fun s ↦ by
    obtain ⟨c, hc, hcrit⟩ := (hz.isExtremum.isCentre_centre s).exists_chart
    refine ⟨(hz.isExtremum.isCentre_centre s).1, fun hold ↦ ?_⟩
    have hd := data_iff_of_extremumFormPart hdata hz.isExtremum.form
      ⟨_, (hz.isExtremum.isCentre_centre s).1⟩ hc hcrit
    exact hd.2 (hd.1.2 ⟨i, hz.label_mem _ c hc hcrit⟩) (hold c hc hcrit)
  exact ⟨⟨hW, fun hold ↦ (mem_pointSub_iff (isPointProperty_isCriticalIn hQ₀) z).1 hold _
    (hnew (stdSimplex.vertex 0))⟩, hnew⟩

include hdata in
/-- **The new families of one slot** are the extrema of that slot in one of the classes. -/
theorem mem_slotPart_iff_isExtremumAt (hC : ∀ i, IsOpen (C i))
    (hdisj : ∀ i j v, v ∈ C i → v ∈ C j → i = j) {L : SimplexCategoryᵒᵖ}
    (z : (Sub.newPart (W := Tower.singleSub hG) h.mem_of_simplicial d : SSet.{0}).obj L) :
    z ∈ (Sub.slotPart h.mem_of_simplicial (slotMap (h.isSiteMarking d)) t).obj L ↔
      ∃ i, IsExtremumAt ε (C i) (slotLabel t) (vertexMap t.1)
        (z.1 : StructuredFamily (fieldStructure labelType) _ _ _) := by
  rw [h.mem_slotPart_iff t z]
  constructor
  · rintro ⟨p, hp, hslot⟩
    obtain ⟨hm, hne⟩ := id hp
    obtain ⟨hQ, hor⟩ :=
      (mem_singleSub_stepPart_iff hG fun σ W ↦ extremumFormPart_univ σ W).1 z.2.1
    have hΦ := hor.resolve_left fun h' ↦ hne (h' ⟨p.1, hm⟩ trivial)
    have hσ : IsExtremum (z.1 : StructuredFamily (fieldStructure labelType) _ _ _) ε :=
      IsExtremum.of_exists hΦ (e₀ := p.1.1) (s₀ := p.1.2)
        ⟨hm, not_surjects_of_not_isCriticalIn (p := ⟨p.1, hm⟩) hne⟩
    obtain ⟨i, hi, -⟩ := hσ.existsUnique_class hC hdisj fun q c hc hcrit ↦
      (data_iff_of_extremumFormPart hdata hΦ q hc hcrit).1.1 (hQ q trivial c hc hcrit)
    have key : ∀ s, slotAt z.1 ⟨(centre _ s, s), (hσ.isCentre_centre s).1⟩ = t.1 := fun s ↦ by
      obtain ⟨c, hc, hcrit⟩ := (hσ.isCentre_centre s).exists_chart
      have hnew : IsNewPoint (IsCriticalIn Q₀) L z.1 (centre _ s, s) :=
        ⟨(hσ.isCentre_centre s).1, fun hold ↦ (data_iff_of_extremumFormPart hdata hΦ
          ⟨_, (hσ.isCentre_centre s).1⟩ hc hcrit).2 (hQ ⟨_, (hσ.isCentre_centre s).1⟩ trivial c hc
            hcrit) (hold c hc hcrit)⟩
      exact ((h.isSiteMarking d).slotAt_eq
        (p := ⟨(centre _ s, s), (hσ.isCentre_centre s).1⟩) z.2 hnew hp).trans hslot
    refine ⟨i, hσ, hi, fun s ↦ ?_, fun s r ↦ ?_⟩
    · have hl := valuesEquiv_slotAt z.1 ⟨(centre _ s, s), (hσ.isCentre_centre s).1⟩ (0 : Fin 1)
      rw [key s] at hl
      have e : slotLabel t =
          Tower.labelAt (family z.1) ⟨(centre _ s, s), (hσ.isCentre_centre s).1⟩ :=
        Fin.succ_injective _ ((Fin.succ_pred _ _).trans hl)
      rw [e]
      exact Tower.mem_part_labelAt (family z.1) ⟨(centre _ s, s), (hσ.isCentre_centre s).1⟩
    · exact ((vertexMap_slotAt z.1 ⟨(centre _ s, s), (hσ.isCentre_centre s).1⟩ r).symm.trans
        (congrArg (vertexMap · r) (key s)))
  · rintro ⟨i, hi⟩
    have hnew := (mem_newPart_of_isExtremumAt hQ₀ h hdata hi).2 (stdSimplex.vertex 0)
    refine ⟨⟨_, hnew.1⟩, hnew, (eq_slotAt _ _ (fun β ↦ ?_) fun r ↦ ?_).symm⟩
    · rw [Subsingleton.elim (α := Fin 1) β 0, Tower.labelAt_eq (σ := family z.1)
        (p := ⟨_, hnew.1⟩) (hi.mem_part _)]
      exact (Fin.succ_pred _ _).symm
    · exact (hi.slot_eq _ r).symm

variable {S : SSet.{0}} (cls : S ⟶ Canon.discreteSSet ι)
  (φ : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ fieldBord labelType)
  (hφ : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
    (z : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj l),
      (Tower.singleSub hG).Mem ((φ.app d).app l z))
  (hcell : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l),
    ¬ (Tower.pointSub (isPointProperty_isCriticalIn hQ₀)).Mem
      ((φ.app _).app l (𝟙 (Index.mk 1 unitIndex), u)))
  (hclass : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l),
    HasCriticalPointsIn (fun J ↦ (J.normalLabel, J.label.2) ∈ C (cls.app l u))
      ((φ.app _).app l (𝟙 (Index.mk 1 unitIndex), u) :
        StructuredFamily (fieldStructure labelType) _ _ _))

include hdata hclass in
/-- **The parameters of one slot.** When the extrema of each class in a slot form a contractible
space, members whose classes are a weak equivalence of the parameters onto the classes correspond
to the new families of the slot. -/
theorem isWeakEquivalence_leg_extremum (hcls : Canon.IsWeakEquivalence cls)
    (hC : ∀ i, IsOpen (C i))
    (hdisj : ∀ i j v, v ∈ C i → v ∈ C j → i = j)
    (hcontr : ∀ (β : Fin (Bridge.toCanonGamma.obj d.1).card)
      (θ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin 2), (∀ r, θ r 0 = 0 ∧ θ r (Fin.last _) = 1) →
      ∀ i, Canon.IsContractibleSSet (extremumPart ε (C i) d β θ : SSet.{0})) :
    Canon.IsWeakEquivalence (h.leg φ hφ hcell t) := by
  let X : SSet.{0} := Sub.slotPart h.mem_of_simplicial (slotMap (h.isSiteMarking d)) t
  have hmem : ∀ {L} (x : X.obj L), ∃! i, HasCriticalPointsIn
      (fun J ↦ (J.normalLabel, J.label.2) ∈ C i)
      (x.1.1 : StructuredFamily (fieldStructure labelType) _ _ _) := fun {L} x ↦ by
    obtain ⟨i, hi⟩ := (mem_slotPart_iff_isExtremumAt hQ₀ h hdata t hC hdisj x.1).1 x.2
    exact hi.isExtremum.existsUnique_class hC hdisj fun p c hc hcrit ↦
      ⟨i, hi.label_mem p c hc hcrit⟩
  let r : X ⟶ Canon.discreteSSet ι :=
    { app := fun L ↦ ↾fun x ↦ (hmem x).choose
      naturality := fun L L' f ↦ by
        ext x
        exact ((hmem (X.map f x)).choose_spec.2 _
          ((hmem x).choose_spec.1.piece (Stage.isPiece_simplicial 0 f x.1.1))).symm }
  have hr_eq : ∀ {L} (x : X.obj L) i, HasCriticalPointsIn
      (fun J ↦ (J.normalLabel, J.label.2) ∈ C i)
      (x.1.1 : StructuredFamily (fieldStructure labelType) _ _ _) → (r.app L x : ι) = i :=
    fun x i hi ↦ ((hmem x).choose_spec.2 i hi).symm
  let piece : ∀ i, (extremumPart ε (C i) d (slotLabel t) (vertexMap t.1) : SSet.{0}) ⟶ X := fun i ↦
    { app := fun L ↦ ↾fun z ↦ ⟨⟨z.1, (mem_newPart_of_isExtremumAt hQ₀ h hdata z.2).1⟩,
        (mem_slotPart_iff_isExtremumAt hQ₀ h hdata t hC hdisj
          ⟨z.1, (mem_newPart_of_isExtremumAt hQ₀ h hdata z.2).1⟩).2 ⟨i, z.2⟩⟩
      naturality := fun L L' f ↦ rfl }
  have hr : Canon.IsWeakEquivalence r := by
    refine Canon.IsWeakEquivalence.of_overPoints (𝟙 _) piece
      (fun i ↦ ({ app := fun L ↦ ↾fun _ ↦ i } : Δ[0] ⟶ Canon.discreteSSet ι))
      (fun i ↦ SSet.stdSimplex.isTerminalObj₀.from _) (fun i ↦ ?_) (fun i L ↦ ⟨?_, ?_⟩)
      (fun i L ↦
        ⟨fun x y _ ↦ SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _), ?_⟩)
      fun i ↦ hcontr _ _ ((notMem_boundary_iff t.1).1 t.2).2 i
    · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      exact hr_eq _ i z.2.label_mem
    · exact fun x y e ↦ Subtype.ext (congrArg (fun x ↦ x.1.1) e :)
    · refine Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨z, rfl⟩
        exact hr_eq _ i z.2.label_mem
      · obtain ⟨j, hj⟩ := (mem_slotPart_iff_isExtremumAt hQ₀ h hdata t hC hdisj x.1).1 x.2
        obtain rfl : j = i := (hr_eq x j hj.label_mem).symm.trans hx
        exact ⟨⟨x.1.1, hj⟩, rfl⟩
    · refine Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩
      · rintro ⟨_, rfl⟩
        rfl
      · exact ⟨SSet.stdSimplex.const 0 0 _, (hx : (x : ι) = i).symm⟩
  have he : h.leg φ hφ hcell t ≫ r = cls := by
    refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun (u : S.obj L) ↦ hr_eq _ _ ?_
    have hp := (hclass L u).piece
      (Stage.isPiece_map 0 t.1 ((φ.app _).app L (𝟙 (Index.mk 1 unitIndex), u)))
    exact (congrArg (fun z : ((fieldBord labelType).obj d).obj L ↦ HasCriticalPointsIn
      (fun J ↦ (J.normalLabel, J.label.2) ∈ C (cls.app L u))
      (z : StructuredFamily (fieldStructure labelType) _ _ _))
      (app_eq_map φ ((t.1, u) : ((corep (Index.mk 1 unitIndex) ⋙
        tensorRight S).obj d).obj L))).mpr hp
  exact (Canon.IsWeakEquivalence.comp_iff_left hr).1 (he ▸ hcls)

/-! ### The four classes of maxima -/

/-- The open quadrants of values of the label. -/
def labelQuadrant (b : Bool × Bool) : Set (ℝ × ℝ) :=
  {v | (if b.1 then 0 < v.1 else v.1 < 0) ∧ if b.2 then 0 < v.2 else v.2 < 0}

/-- The quadrants are open. -/
theorem isOpen_labelQuadrant (b : Bool × Bool) : IsOpen (labelQuadrant b) := by
  obtain ⟨x, y⟩ := b
  cases x <;> cases y <;> simp only [labelQuadrant, Bool.false_eq_true, if_false, if_true] <;>
    refine IsOpen.inter ?_ ?_ <;>
    first
      | exact isOpen_lt continuous_const continuous_fst
      | exact isOpen_lt continuous_fst continuous_const
      | exact isOpen_lt continuous_const continuous_snd
      | exact isOpen_lt continuous_snd continuous_const

/-- The quadrants are convex. -/
theorem convex_labelQuadrant (b : Bool × Bool) : Convex ℝ (labelQuadrant b) := by
  obtain ⟨x, y⟩ := b
  cases x <;> cases y <;> simp only [labelQuadrant, Bool.false_eq_true, if_false, if_true] <;>
    refine Convex.inter ?_ ?_ <;>
    first
      | exact convex_halfSpace_gt ((LinearMap.fst ℝ ℝ ℝ).isLinear) 0
      | exact convex_halfSpace_lt ((LinearMap.fst ℝ ℝ ℝ).isLinear) 0
      | exact convex_halfSpace_gt ((LinearMap.snd ℝ ℝ ℝ).isLinear) 0
      | exact convex_halfSpace_lt ((LinearMap.snd ℝ ℝ ℝ).isLinear) 0

/-- Each quadrant has its point of signs. -/
theorem cond_mem_labelQuadrant (b : Bool × Bool) :
    (cond b.1 1 (-1), cond b.2 1 (-1)) ∈ labelQuadrant b := by
  obtain ⟨x, y⟩ := b
  cases x <;> cases y <;> simp [labelQuadrant]

/-- The quadrants are disjoint. -/
theorem eq_of_mem_labelQuadrant (b b' : Bool × Bool) (v : ℝ × ℝ) (h : v ∈ labelQuadrant b)
    (h' : v ∈ labelQuadrant b') : b = b' := by
  obtain ⟨x, y⟩ := b
  obtain ⟨x', y'⟩ := b'
  cases x <;> cases y <;> cases x' <;> cases y' <;> simp [labelQuadrant] at h h' ⊢ <;> linarith

/-- The data allowed at the step of maxima at a maximum are those with label in a quadrant, and
they are not old. -/
theorem maximum_data (J : CriticalData) (hvv : 0 < (-1 : ℝ) * J.hessVV) (hdet : 0 < J.det) :
    (((J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne ∨ J.IsMaximum)) ↔
      ∃ b, (J.normalLabel, J.label.2) ∈ labelQuadrant b) ∧
      ((J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne ∨ J.IsMaximum) →
        ¬(J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne)) := by
  have hneg : J.hessVV < 0 := by linarith
  have hold : ¬(J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne) := by
    rintro (h | h | h)
    · exact h.1.not_gt hneg
    · exact h.1.not_gt hdet
    · exact hdet.ne' h.1
  refine ⟨⟨fun hJ ↦ ?_, fun ⟨b, hb⟩ ↦ Or.inr (Or.inr (Or.inr ?_))⟩, fun _ ↦ hold⟩
  · obtain ⟨-, -, hl, hn⟩ := (((or_assoc.trans (or_congr_right or_assoc)).2 hJ).resolve_left hold)
    have key : ∀ u : ℝ, u ≠ 0 → if decide (0 < u) then 0 < u else u < 0 := fun u hu ↦ by
      by_cases h : 0 < u
      · simp [h]
      · simp [h, lt_of_le_of_ne (not_lt.1 h) hu]
    exact ⟨(decide (0 < J.normalLabel), decide (0 < J.label.2)), key _ hn, key _ hl⟩
  · have key : ∀ (x : Bool) (u : ℝ), (if x then 0 < u else u < 0) → u ≠ 0 := by
      intro x u
      cases x
      · simpa using fun h ↦ ne_of_lt h
      · simpa using fun h ↦ ne_of_gt h
    exact ⟨hneg, hdet, key _ _ hb.2, key _ _ hb.1⟩

/-- **The parameters of one slot at the step of maxima.** -/
theorem isWeakEquivalence_leg_maximum {S : SSet.{0}} (cls : S ⟶ Canon.discreteSSet (Bool × Bool))
    (hcls : Canon.IsWeakEquivalence cls)
    (φ : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ fieldBord labelType)
    (hφ : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
      (z : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj l),
        maximumStepSub.Mem ((φ.app d).app l z))
    (hcell : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l),
      ¬ (Tower.pointSub (isPointProperty_isCriticalIn isOpenCondition_birthZeroOne)).Mem
        ((φ.app _).app l (𝟙 (Index.mk 1 unitIndex), u)))
    (hclass : ∀ (l : SimplexCategoryᵒᵖ) (u : S.obj l),
      HasCriticalPointsIn (fun J ↦ (J.normalLabel, J.label.2) ∈ labelQuadrant (cls.app l u))
        ((φ.app _).app l (𝟙 (Index.mk 1 unitIndex), u) :
          StructuredFamily (fieldStructure labelType) _ _ _))
    (hcontr : ∀ {C : Set (ℝ × ℝ)} {c : ℝ × ℝ}, Convex ℝ C → c ∈ C → ∀ (d : Index 2)
      (β : Fin (Bridge.toCanonGamma.obj d.1).card)
      (θ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin 2), (∀ r, θ r 0 = 0 ∧ θ r (Fin.last _) = 1) →
        Canon.IsContractibleSSet (extremumPart (-1) C d β θ : SSet.{0}))
    {d : Index 2} (t : Sub.OffPart (part (boundary 1 unitIndex)) d) :
    Canon.IsWeakEquivalence (isCentredStep_maximumStepSub.leg φ hφ hcell t) :=
  isWeakEquivalence_leg_extremum isOpenCondition_birthZeroOne isCentredStep_maximumStepSub
    maximum_data t cls φ hφ hcell hclass hcls
    isOpen_labelQuadrant eq_of_mem_labelQuadrant fun β θ hθ b ↦
      hcontr (convex_labelQuadrant b) (cond_mem_labelQuadrant b) d β θ hθ

/-! ### The standard minimum -/

/-- The data allowed at the step of minima at a minimum are all, and they are not old. -/
theorem minimum_data (J : CriticalData) (hvv : 0 < (1 : ℝ) * J.hessVV) (hdet : 0 < J.det) :
    (J.IsMinimum ↔ ∃ _ : PUnit, (J.normalLabel, J.label.2) ∈ (univ : Set (ℝ × ℝ))) ∧
      (J.IsMinimum → ¬ False) :=
  ⟨iff_of_true ⟨one_mul J.hessVV ▸ hvv, hdet⟩ ⟨PUnit.unit, trivial⟩, fun _ ↦ not_false⟩

/-- The cell of a family with one parameter. -/
def memberCell (x : ((fieldBord labelType).obj (Index.mk 1 unitIndex)).obj (op ⦋0⦌)) :
    Canon.discreteSSet PUnit ⟶ (fieldBord labelType).obj (Index.mk 1 unitIndex) :=
  Canon.ofVertices fun _ ↦ x

/-- **The step of minima attaches one cell.** When the minima of each slot form a contractible
space, the bordisms with minima are up to a local map those without critical points attached to
the cell along its boundary, and the cell goes to any given minimum at its index. -/
theorem exists_attached_minimumStepSub
    {x : ((fieldBord labelType).obj (Index.mk 1 unitIndex)).obj (op ⦋0⦌)}
    (hx : IsExtremumAt 1 univ (0 : Fin 1) (fun _ ↦ OrderHom.id)
      (x : StructuredFamily (fieldStructure labelType) _ _ _))
    (hcontr : ∀ {C : Set (ℝ × ℝ)} {c : ℝ × ℝ}, Convex ℝ C → c ∈ C → ∀ (d : Index 2)
      (β : Fin (Bridge.toCanonGamma.obj d.1).card)
      (θ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin 2), (∀ r, θ r 0 = 0 ∧ θ r (Fin.last _) = 1) →
        Canon.IsContractibleSSet (extremumPart 1 C d β θ : SSet.{0})) :
    ∃ (hB : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
        (z : ((part (boundary 1 unitIndex)).toDiagram ⋙
          tensorRight (Canon.discreteSSet PUnit)).obj d |>.obj l),
        (Tower.pointSub (isPointProperty_isCriticalIn isOpenCondition_false)).Mem
          (((Functor.whiskerRight (part (boundary 1 unitIndex)).ι
            (tensorRight (Canon.discreteSSet PUnit)) ≫
              Local.cellMap (memberCell x)).app d).app l z))
      (hφ : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
        (z : ((corep (Index.mk 1 unitIndex) ⋙
          tensorRight (Canon.discreteSSet PUnit)).obj d).obj l),
          DimensionTwo.Generation.minimumSub.Mem
            (((Local.cellMap (memberCell x)).app d).app l z))
      (P : Local.Diagram 2)
      (a : (Tower.pointSub (isPointProperty_isCriticalIn isOpenCondition_false)).toDiagram ⟶ P)
      (c : corep (Index.mk 1 unitIndex) ⋙ tensorRight (Canon.discreteSSet PUnit) ⟶ P)
      (e : P ⟶ DimensionTwo.Generation.minimumSub.toDiagram),
      IsPushout
          (Sub.lift (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight _) ≫
            Local.cellMap (memberCell x)) _ hB)
          (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight _)) a c ∧
        Local.IsLocal e ∧
        a ≫ e = Sub.homOfLE (isCentredStep_minimumStepSub.le.trans
          (singleSub_le_criticalSub isPartProperty_minimumStep :
            minimumStepSub ≤ DimensionTwo.Generation.minimumSub)) ∧
        c ≫ e = Sub.lift (Local.cellMap (memberCell x)) _ hφ := by
  have hext : ∀ L u, IsExtremumAt 1 univ (0 : Fin 1) (fun _ ↦ OrderHom.id)
      ((memberCell x).app L u : StructuredFamily (fieldStructure labelType) _ _ _) := fun L u ↦
    (extremumPart 1 univ (Index.mk 1 unitIndex) (0 : Fin 1)
      (fun _ ↦ OrderHom.id)).map (SimplexCategory.const L.unop ⦋0⦌ 0).op (a := x) hx
  have hpart := fun L u ↦ mem_newPart_of_isExtremumAt (d := Index.mk 1 unitIndex)
    (z := (memberCell x).app L u) (C := fun _ : PUnit ↦ univ) (i := u) isOpenCondition_false
    isCentredStep_minimumStepSub minimum_data (hext L u)
  have hφ : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
      (z : ((corep (Index.mk 1 unitIndex) ⋙
        tensorRight (Canon.discreteSSet PUnit)).obj d).obj l),
        minimumStepSub.Mem (((Local.cellMap (memberCell x)).app d).app l z) :=
    fun {_ _} z ↦ minimumStepSub.mem_app z.1 (hpart _ z.2).1.1
  have hcell : ∀ (l : SimplexCategoryᵒᵖ) (u : PUnit),
      ¬ (Tower.pointSub (isPointProperty_isCriticalIn isOpenCondition_false)).Mem
        (((Local.cellMap (memberCell x)).app _).app l (𝟙 (Index.mk 1 unitIndex), u)) :=
    fun l u ↦ by
      rw [Local.cellMap_app_id]
      exact (hpart l u).1.2
  obtain ⟨P, a, c, e, hP, he, hae, hce⟩ := isCentredStep_minimumStepSub.exists_attached
    (Local.cellMap (memberCell x)) hφ hcell fun d t ↦
      isWeakEquivalence_leg_extremum isOpenCondition_false isCentredStep_minimumStepSub
        minimum_data t (𝟙 _) (Local.cellMap (memberCell x)) hφ hcell
        (C := fun _ : PUnit ↦ univ) (fun l u ↦ by
          rw [Local.cellMap_app_id]
          exact (hext l u).label_mem)
        (Canon.IsWeakEquivalence.id _)
        (fun _ ↦ isOpen_univ) (fun _ _ _ _ _ ↦ Subsingleton.elim _ _) fun β θ hθ _ ↦
          hcontr (c := 0) convex_univ trivial d β θ hθ
  refine ⟨_, fun z ↦ (singleSub_le_criticalSub isPartProperty_minimumStep :
    minimumStepSub ≤ DimensionTwo.Generation.minimumSub) _ (hφ z), P, a, c,
    e ≫ Sub.homOfLE (singleSub_le_criticalSub isPartProperty_minimumStep), hP,
    he.comp isLocal_minimumStepSub, ?_, ?_⟩
  · rw [← Category.assoc, hae, Sub.homOfLE_comp]
  · rw [← Category.assoc, hce]
    rfl

end CobordismLow.Sites
