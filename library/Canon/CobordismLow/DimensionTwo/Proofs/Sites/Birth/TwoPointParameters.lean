import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Descent
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Contract
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddleLeg

/-!
# Star families with two critical points and their parameters

The star families with a chart oriented by the frames in which every member has two critical
points have one slot, that of the points where the critical values do not rise.  The frame and the
label at the centres of such a chart do not depend on the chart.  So these families have a slot and
values at the centres, and the start of the moving long boxes gives back the map out of the cell
and the parameters.

## Main definitions

* `CobordismLow.Sites.pairPart`: the families with two critical points in each member.
* `CobordismLow.Sites.PositiveValues`, `pairValues`: the values at the centres.
* `CobordismLow.Sites.valueDirection`, `valueSigns`: their directions and their pairs of signs.
* `CobordismLow.Sites.pairReading`: the slot and the parameters.

## Main results

* `CobordismLow.Sites.slotMap_pairPart_apply`: the slot at points where the fold does not rise.
* `CobordismLow.Sites.read_pairValues`: the values in any positive chart.
* `CobordismLow.Sites.PairData.pairReading_start`: the slot and parameters of the long boxes.
* `CobordismLow.Sites.PairData.isWeakEquivalence_fromPreimage_pairPart`: the long boxes start at
  these families up to weak equivalence when the reading is one.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Filter
  Function Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo (criticalPoints)
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Local (unitIndex vertexMap boundary part corep)
open CobordismLow.Local.DiagonalCylinder (start)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Slices (Directions)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

/-! ### The families with two critical points in each member -/

/-- The families with a chart of sign `ε` oriented by the frames and two critical points in each
member. -/
def pairPart (ε : ℝ) (d : Local.Index 2) : ((fieldBord labelType).obj d).Subcomplex where
  obj L := {z | ∃ C : BirthChart ε (z : StructuredFamily (fieldStructure labelType) _ _ L.unop),
    C.IsPositive ∧ C.HasDescent}
  map f _ := fun ⟨C, hC, h⟩ ↦ ⟨C.reindex f.unop, hC.reindex f.unop, h.reindex f.unop⟩

variable {ε : ℝ} {d : Local.Index 2} {L : SimplexCategoryᵒᵖ}

/-- The chosen chart of a family with two critical points in each member. -/
def pairChart (z : (pairPart ε d : SSet.{0}).obj L) :
    BirthChart ε (z.1 : StructuredFamily (fieldStructure labelType) _ _ L.unop) :=
  z.2.choose

/-- The chosen chart is oriented by the frames and has descent. -/
theorem pairChart_spec (z : (pairPart ε d : SSet.{0}).obj L) :
    (pairChart z).IsPositive ∧ (pairChart z).HasDescent :=
  z.2.choose_spec

/-- The critical points mark the families with two critical points in each member. -/
theorem isSiteMarking_pairPart :
    IsSiteMarking (pairPart ε d) fun _ z p ↦ p ∈ criticalPoints (family z) 1 where
  isBetweenAll {L z p} hz hp := by
    obtain ⟨C, -, -⟩ := hz
    obtain ⟨x, hx, hd, e⟩ := (C.mem_criticalPoints_iff).1 hp
    rw [← e]
    exact C.isBetweenAll_fold hx hd.le
  exists_point {L z} hz := by
    obtain ⟨C, -, h⟩ := hz
    let s : Canon.TopologicalSimplex L.unop.len := stdSimplex.vertex 0
    obtain ⟨x, hx, hd⟩ := C.exists_slope_eq_zero h s
    refine ⟨C.foldPoint (x, s), C.mem_criticalPoints_iff.2 ⟨x, ?_, ?_, ?_⟩⟩
    all_goals rw [C.point_snd]
    exacts [hx, hd]
  of_simplicial {L L'} f {z p} _ hp :=
    ⟨mem_total_of_simplicial f hp.1,
      (Stage.isPiece_simplicial 0 f z).verticalTangent_eq hp.1 ▸ hp.2⟩
  slotAt_eq {L z p p'} hz hp hp' := by
    obtain ⟨C, -, h⟩ := hz
    obtain ⟨x, hx, hd, e⟩ := (C.mem_criticalPoints_iff).1 hp
    obtain ⟨y, hy, hd', e'⟩ := (C.mem_criticalPoints_iff).1 hp'
    exact (congrArg (slotAt z) (Subtype.ext e.symm)).trans
      ((C.slotAt_descent_eq h hx hd.le hy hd'.le).trans
        (congrArg (slotAt z) (Subtype.ext (a1 := ⟨C.foldPoint (y, _), C.point_mem hy⟩) e')))

/-- **The slot is read at every point where the fold does not rise, in every chart.** -/
theorem slotMap_pairPart_apply (z : (pairPart ε d : SSet.{0}).obj L)
    (C : BirthChart ε (z.1 : StructuredFamily (fieldStructure labelType) _ _ L.unop))
    {x : ℝ} {s : Canon.TopologicalSimplex L.unop.len} (hx : x ∈ C.foldSet s)
    (hd : C.slope (x, s) ≤ 0) :
    ((slotMap isSiteMarking_pairPart).app L z :
        Local.Sub.OffPart (part (boundary 1 unitIndex)) d).1 =
      slotAt z.1 ⟨C.foldPoint (x, s), C.point_mem hx⟩ := by
  have h := (pairChart_spec z).2.congr C
  obtain ⟨y, hy, hd'⟩ := C.exists_slope_eq_zero h s
  refine (slotMap_apply isSiteMarking_pairPart z (p := C.foldPoint (y, s))
    (C.mem_criticalPoints_iff.2 ⟨y, ?_, ?_, ?_⟩)).trans (C.slotAt_descent_eq h hy hd'.le hx hd)
  all_goals rw [C.point_snd]
  exacts [hy, hd']

/-! ### The values at the centres -/

/-- Aligned frames and labels with the second coordinate oriented by the frame. -/
abbrev PositiveValues (ε : ℝ) : Type :=
  {v : (Fin 2 → Fin 2 → ℝ) × (ℝ × ℝ) // 0 < orientation ε v.1 ∧ ∃ c, IsAligned ε c v.1 v.2}

namespace BirthChart

variable {m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k a}

/-- The frame and the label at the centres. -/
def centreValues (C : BirthChart ε σ) (hC : C.IsPositive) :
    C(Canon.TopologicalSimplex a.len, PositiveValues ε) :=
  ⟨fun s ↦ ⟨(C.frame (![C.centre s, 0], s), C.tag (![C.centre s, 0], s)), hC s,
      _, C.isAligned (C.centre_mem s)⟩,
    Continuous.subtype_mk (by
      have h := C.continuous_centre
      exact (C.continuousOn_frame.comp_continuous (by fun_prop) C.centre_mem).prodMk
        (C.continuousOn_tag.comp_continuous (by fun_prop) C.centre_mem)) _⟩

/-- Two charts oriented by the frames have the same values at the centres. -/
theorem centreValues_eq (C C' : BirthChart ε σ) (hC : C.IsPositive) (hC' : C'.IsPositive) :
    C'.centreValues hC' = C.centreValues hC := by
  refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
  have h := C.frame_eq C' hC hC' (C.centre_mem s) (by simpa [foldSet] using C.centre_mem s)
  simp only [centreValues, ContinuousMap.coe_mk, C.centre_eq C' s, h.1, h.2]

/-- The values at the centres are natural in the parameters. -/
theorem centreValues_reindex (C : BirthChart ε σ) (hC : C.IsPositive) (f : b ⟶ a)
    {τ : StructuredFamily (fieldStructure labelType) m k b}
    (h : τ = σ.reindex some (fun _ ↦ OrderHom.id) f) (C' : BirthChart ε τ) (hC' : C'.IsPositive) :
    C'.centreValues hC' = (C.centreValues hC).comp (Canon.TopologicalSimplex.map f) := by
  refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
  obtain ⟨-, -, hF, ht⟩ := C.point_eq_reindex f h C' hC hC' (C'.centre_mem s)
    (by simpa [foldSet] using C'.centre_mem s)
  simp only [centreValues, ContinuousMap.coe_mk, ContinuousMap.comp_apply, hF, ht]
  rw [C.centre_eq_reindex f h C' s]

end BirthChart

/-- The values at the centres of the families with two critical points in each member. -/
def pairValues :
    (pairPart ε d : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of (PositiveValues ε)) where
  app L := ↾fun z ↦ ((TopCat.of (PositiveValues ε)).toSSetObjEquiv L).symm
    ((pairChart z).centreValues (pairChart_spec z).1)
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    apply ((TopCat.of (PositiveValues ε)).toSSetObjEquiv L').injective
    refine (Equiv.apply_symm_apply _ _).trans (Eq.trans ?_
      ((singReading (PositiveValues ε)).read_map f _).symm)
    exact ((pairChart z).centreValues_reindex (pairChart_spec z).1 f.unop
      (NatTrans.naturality_apply (pairPart ε d).ι f z) _ _).trans
        (congrArg (fun g ↦ ContinuousMap.comp g (Canon.TopologicalSimplex.map f.unop))
          (Equiv.apply_symm_apply _ _).symm)

/-- **The values are read in any chart oriented by the frames.** -/
theorem read_pairValues (z : (pairPart ε d : SSet.{0}).obj L)
    (C : BirthChart ε (z.1 : StructuredFamily (fieldStructure labelType) _ _ L.unop))
    (hC : C.IsPositive) :
    (singReading (PositiveValues ε)).read (pairValues.app L z) = C.centreValues hC :=
  (Equiv.apply_symm_apply _ _).trans (C.centreValues_eq _ hC _)

/-- The first column of the frame. -/
def valueDirection : C(PositiveValues 1, Directions) :=
  ⟨fun v ↦ ⟨![v.1.1 0 0, v.1.1 1 0], fun h ↦ by
    have h₀ : v.1.1 0 0 = 0 := congrFun h 0
    have h₁ : v.1.1 1 0 = 0 := congrFun h 1
    have hpos := v.2.1
    simp [orientation, frameDet, h₀, h₁] at hpos⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

/-- The signs of the determinant of the frame and of the label on its second vector. -/
def valueSigns : C(PositiveValues (-1), Bool × Bool) :=
  ⟨fun v ↦ (decide (0 < frameDet v.1.1), decide (0 < v.1.2.2)), by
    have key : ∀ f : PositiveValues (-1) → ℝ, Continuous f → (∀ v, f v ≠ 0) →
        Continuous fun v ↦ decide (0 < f v) := fun f hf h0 ↦ by
      refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun v ↦ ?_)
      rcases (h0 v).lt_or_gt with hn | hp
      · filter_upwards [hf.continuousAt.eventually_lt continuousAt_const hn] with w hw
        simp [hw.not_gt, hn.not_gt]
      · filter_upwards [continuousAt_const.eventually_lt hf.continuousAt hp] with w hw
        simp [hw, hp]
    refine (key _ (by unfold frameDet; fun_prop) fun v ↦ ?_).prodMk
      (key _ (by fun_prop) fun v ↦ ?_)
    · exact v.2.2.choose_spec.1
    · obtain ⟨c, -, ⟨h, -⟩ | ⟨-, -, -, h, -⟩⟩ := v.2.2
      · norm_num at h
      · exact h⟩

/-- The slot and the parameters of the families with two critical points in each member. -/
def pairReading {R : Type} [TopologicalSpace R] (ρ : C(PositiveValues ε, R)) :
    (pairPart ε d : SSet.{0}) ⟶
      Canon.discreteSSet (Local.Sub.OffPart (part (boundary 1 unitIndex)) d) ⊗
        TopCat.toSSet.obj (TopCat.of R) :=
  CartesianMonoidalCategory.lift (slotMap isSiteMarking_pairPart)
    (pairValues ≫ TopCat.toSSet.map (TopCat.ofHom ρ))

/-! ### The start of the long boxes -/

namespace BirthData

variable {P : Type} [TopologicalSpace P] [T2Space P] {k : Fin 2 → ℕ} {m : ℕ}
  (X : BirthData P k m ε) {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- The chart of the data reads their frames and labels. -/
theorem chart_frame {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ (X.chart g).dom) :
    (X.chart g).frame q = X.frame (q.1, g q.2) ∧ (X.chart g).tag q = X.tag (q.1, g q.2) := by
  have hv := X.model.value_eq X.continuousOn_tag g hq.1 hq.2 ((X.chart g).point_mem hq)
  refine ⟨funext fun j ↦ (X.chart g).isPatch.injective_fibreDeriv _ hq
    ((LeftInverse.injective projLinear_inclLinear) ?_), ?_⟩
  · exact ((X.chart g).isPatch.fibreDeriv_frame hq j).trans (congrFun (congrArg Prod.fst hv) j)
  · simp only [BirthChart.tag, (X.chart g).isPatch.coordinateValue_eq hq]
    exact congrArg Prod.snd hv

/-- The first times of the chart of the data. -/
theorem chart_foldSet (s : Canon.TopologicalSimplex a.len) {x : ℝ} :
    x ∈ (X.chart g).foldSet s ↔ x ∈ spanFold X.grid X.profile (g s) := by
  refine (and_iff_right (rfl : (some X.colour).isSome = true)).trans ?_
  simp [foldTimes, spanFold]

end BirthData

/-- The long boxes of a full map of the cell are straight at their starts. -/
theorem isStraightFold_long {P : Type} [TopologicalSpace P]
    (z : Local.Index.mk 1 unitIndex ⟶ d)
    (hv : ∀ i, vertexMap z i 0 = (0 : Fin 2) ∧ vertexMap z i (Fin.last _) = (1 : Fin 2)) :
    IsStraightFold (faceGrid (longGrid P) z) (fun q ↦ pairProfile 0 q.1)
      (ContinuousMap.const P (-3)) (ContinuousMap.const P 3) :=
  (isStraightFold_bend (P := P) z hv).comap
    ((ContinuousMap.id P).prodMk (ContinuousMap.const P (0 : unitInterval)))

namespace PairData

variable {P : Type} [TopologicalSpace P] (A : PairData P ε)

/-- The frame and the label of the parameters. -/
def values (hA : ∀ p, 0 < orientation ε (A.frame p)) : C(P, PositiveValues ε) :=
  ⟨fun p ↦ ⟨(A.frame p, A.label p), hA p, 0, A.aligned p 0⟩,
    Continuous.subtype_mk (by fun_prop) _⟩

variable [T2Space P] (hε : ε = 1 ∨ ε = -1) (hA : ∀ p, 0 < orientation ε (A.frame p))
  {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)
  (y : ((corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj L)
  (hy : ¬ (part (boundary 1 unitIndex)).Mem (d := d) (l := L) y.1)

include hε in
/-- A long box with a colour is the family of the standard cubic with the frames and labels of the
parameters. -/
theorem start_bendCylinder_family {o : Fin (Bridge.toCanonGamma.obj d.1).card}
    (ho : colour y.1 = some o)
    (hv : ∀ i, vertexMap y.1 i 0 = (0 : Fin 2) ∧ vertexMap y.1 i (Fin.last _) = (1 : Fin 2)) :
    ((((start _ ≫ A.bendCylinder Rd).app d).app L y) :
        StructuredFamily (fieldStructure labelType) _ _ L.unop) =
      (BirthData.ofPair A hε (isStraightFold_long (P := Canon.TopologicalSimplex L.unop.len) y.1 hv)
        o (Rd.read y.2)).family (ContinuousMap.id _) := by
  refine (bendCylinder_app A Rd (((start (corep (Local.Index.mk 1 unitIndex) ⋙
    tensorRight S)).app d).app L y)).trans ?_
  refine IsFoldModel.labelled_congr _ _ _ _ _ _ ho ?_ (fun x s ↦ ?_) fun _ _ _ ↦ ⟨rfl, rfl⟩
  · exact funext fun r ↦ IntervalFamily.ext rfl rfl
  · exact congrArg (fun u ↦ pairProfile u x) (edgeParam_ι₀ y s).symm

include hε hA hy in
/-- The long boxes off the boundary have a chart with the values of the parameters. -/
theorem exists_chart_start :
    ∃ (C : BirthChart ε ((((start _ ≫ A.bendCylinder Rd).app d).app L y) :
        StructuredFamily (fieldStructure labelType) _ _ L.unop)) (hC : C.IsPositive),
      C.HasDescent ∧ C.centreValues hC = (A.values hA).comp (Rd.read y.2) := by
  obtain ⟨hs, hv⟩ := isSome_colour_of_notMem (l := L) y.1 hy
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hs
  rw [A.start_bendCylinder_family hε Rd y ho hv]
  let X := BirthData.ofPair A hε
    (isStraightFold_long (P := Canon.TopologicalSimplex L.unop.len) y.1 hv) o (Rd.read y.2)
  have hfr := fun s ↦ X.chart_frame (a := L.unop) (ContinuousMap.id _)
    ((X.chart (a := L.unop) (ContinuousMap.id _)).centre_mem s)
  have hpos : (X.chart (a := L.unop) (ContinuousMap.id _)).IsPositive := fun s ↦ by
    rw [(hfr s).1]
    exact hA _
  refine ⟨X.chart _, hpos, fun s ↦ ⟨0, (X.chart_foldSet _ s).2 fun r ↦ ?_, ?_⟩,
    ContinuousMap.ext fun s ↦ Subtype.ext ?_⟩
  · show _ ∈ Ioo ((pairGrid (Canon.TopologicalSimplex L.unop.len)).lo r _ _)
      ((pairGrid (Canon.TopologicalSimplex L.unop.len)).hi r _ _)
    rw [(hv r).1, (hv r).2]
    match r with
    | 0 => show (0 : ℝ) ∈ Ioo (-4) 4; norm_num
    | 1 =>
      show pairProfile 0 0 ∈ Ioo (-3) 3
      simp [pairProfile]
  · show deriv (pairProfile 0) 0 < 0
    rw [(iteratedDeriv_pairProfile 0 0).1]
    norm_num
  · simp only [BirthChart.centreValues, values, ContinuousMap.coe_mk, ContinuousMap.comp_apply,
      (hfr s).1, (hfr s).2]
    rfl

include hε hA hy in
/-- The long boxes off the boundary have two critical points in each member. -/
theorem start_mem_pairPart :
    ((start _ ≫ A.bendCylinder Rd).app d).app L y ∈ (pairPart ε d).obj L :=
  let ⟨C, hC, h, _⟩ := A.exists_chart_start hε hA Rd y hy
  ⟨C, hC, h⟩

include hε hA hy in
/-- **The start of the long boxes gives back the map and the parameters.** -/
theorem pairReading_start {R : Type} [TopologicalSpace R] (ρ : C(PositiveValues ε, R))
    (R' : DimensionOne.SimplexReading S R)
    (hR : ∀ {l : SimplexCategoryᵒᵖ} (u : S.obj l), R'.read u = ρ.comp ((A.values hA).comp
      (Rd.read u)))
    (h : ((start _ ≫ A.bendCylinder Rd).app d).app L y ∈ (pairPart ε d).obj L) :
    ((pairReading ρ).app L ⟨_, h⟩).1.1 = y.1 ∧
      ((pairReading ρ).app L ⟨_, h⟩).2 = (readingMap R').app L y.2 := by
  constructor
  · have e := app_eq_map (start _ ≫ A.bendCylinder Rd) y
    refine Eq.trans ?_ (slotMap_map isSiteMarking_pairPart (g := y.1) (e ▸ h))
    exact congrArg (fun w ↦ ((slotMap isSiteMarking_pairPart).app L w :
      Local.Sub.OffPart (part (boundary 1 unitIndex)) d).1) (Subtype.ext e)
  · obtain ⟨C, hC, -, hval⟩ := A.exists_chart_start hε hA Rd y hy
    apply ((TopCat.of R).toSSetObjEquiv L).injective
    refine Eq.trans ?_ ((Equiv.apply_symm_apply _ _).trans (hR y.2)).symm
    show ρ.comp ((singReading (PositiveValues ε)).read (pairValues.app L ⟨_, h⟩)) = _
    rw [read_pairValues ⟨_, h⟩ C hC, hval]

include hε hA in
/-- **The starts of the long boxes are the families with two critical points in each member**, up
to weak equivalence, as soon as slot and parameters of these families are one and so is the
reading of the parameters. -/
theorem isWeakEquivalence_fromPreimage_pairPart {R : Type} [TopologicalSpace R]
    (ρ : C(PositiveValues ε, R)) (R' : DimensionOne.SimplexReading S R)
    (hR : ∀ {l : SimplexCategoryᵒᵖ} (u : S.obj l), R'.read u = ρ.comp ((A.values hA).comp
      (Rd.read u)))
    (hread : Canon.IsWeakEquivalence (readingMap R'))
    (hr : Canon.IsWeakEquivalence (pairReading ρ (d := d))) :
    Canon.IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage (pairPart ε d)
      ((start _ ≫ A.bendCylinder Rd).app d)) := by
  set f := (start _ ≫ A.bendCylinder Rd).app d
  have hoff : ∀ {l : SimplexCategoryᵒᵖ}
      (w : ((corep (Local.Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj l),
      f.app l w ∈ (pairPart ε d).obj l →
        ¬ (part (boundary 1 unitIndex)).Mem (d := d) (l := op ⦋0⦌) w.1 := fun w hw ↦ by
    have e := app_eq_map (start _ ≫ A.bendCylinder Rd) w
    exact slotMap_map isSiteMarking_pairPart (g := w.1) (e ▸ hw) ▸
      ((slotMap isSiteMarking_pairPart).app _ ⟨_, e ▸ hw⟩ :
        Local.Sub.OffPart (part (boundary 1 unitIndex)) d).2
  let e : ((pairPart ε d).preimage f : SSet.{0}) ⟶
      Canon.discreteSSet (Local.Sub.OffPart (part (boundary 1 unitIndex)) d) ⊗ S :=
    CartesianMonoidalCategory.lift
      { app := fun l ↦ ↾fun w ↦ ⟨w.1.1, hoff w.1 w.2⟩
        naturality := fun _ _ _ ↦ rfl }
      (((pairPart ε d).preimage f).ι ≫ CartesianMonoidalCategory.snd _ _)
  have : IsIso e := (NatTrans.isIso_iff_isIso_app _).2 fun l ↦ (isIso_iff_bijective _).2
    ⟨fun v w h ↦ Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.1) h :)
        (congrArg (fun z ↦ z.2) h :)),
      fun v ↦ ⟨⟨(v.1.1, v.2), A.start_mem_pairPart hε hA Rd (v.1.1, v.2)
        fun hb ↦ v.1.2 ((Local.Sub.mem_degree_iff v.1.1 _ _).1 hb)⟩, rfl⟩⟩
  have h : CategoryTheory.Subfunctor.fromPreimage (pairPart ε d) f ≫ pairReading ρ =
      e ≫ Canon.discreteSSet _ ◁ readingMap R' :=
    SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun w ↦ by
      obtain ⟨h₁, h₂⟩ := A.pairReading_start hε hA Rd w.1
        (fun hb ↦ hoff w.1 w.2 ((Local.Sub.mem_degree_iff w.1.1 _ _).1 hb)) ρ R' hR w.2
      exact Prod.ext (Subtype.ext h₁) h₂
  exact (Canon.IsWeakEquivalence.comp_iff_left hr).1
    (h ▸ (Canon.IsWeakEquivalence.of_isIso e).comp (hread.whiskerLeft _))

end PairData

/-- The directions of the rotated frames are the parameters. -/
theorem valueDirection_rotatedFrames :
    ∃ h, valueDirection.comp (rotatedFrames.values h) = ContinuousMap.id Directions := by
  refine ⟨fun b ↦ ?_, ContinuousMap.ext fun b ↦ Subtype.ext ?_⟩
  · have hne : b.1 0 ≠ 0 ∨ b.1 1 ≠ 0 := by
      by_contra! h
      exact b.2 (funext (Fin.forall_fin_two.2 h))
    simp only [orientation, rotatedFrames, frameDet, ContinuousMap.coe_mk]
    simp
    rcases hne with h | h
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg (b.1 1)]
    · nlinarith [mul_self_pos.2 h, mul_self_nonneg (b.1 0)]
  · exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

/-- The signs of the frames of signs are the parameters. -/
theorem valueSigns_signFrames :
    ∃ h, valueSigns.comp (signFrames.values h) = ContinuousMap.id (Bool × Bool) := by
  refine ⟨fun p ↦ ?_, ContinuousMap.ext fun p ↦ ?_⟩
  · simp [orientation, signFrames]
  · obtain ⟨σ, τ⟩ := p
    cases σ <;> cases τ <;>
      simp [valueSigns, PairData.values, signFrames, frameDet, signValue]

end CobordismLow.Sites
