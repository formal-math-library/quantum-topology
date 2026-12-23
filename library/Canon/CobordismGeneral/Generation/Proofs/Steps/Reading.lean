import Canon.CobordismGeneral.Generation.Proofs.Steps.StepParts
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.SaddleLeg

/-!
# Readings at the new points of a step, in every dimension

A quantity of critical data which sees the cubic term only on the kernel has one value at a
critical point, whatever the chart.  Where it is continuous on the data of the new points of a
step with one new point in each member, its value at these points is a map of the new families
into the singular simplices of the space of values, natural in faces and images.  So such a step
attaches a cell with parameters as soon as the parameters and, at each slot, the new families map
to the values by weak equivalences.

## Main definitions

* `CobordismGeneral.Generation.IsReadable R f`: what can be read at points with data in `R`.
* `CobordismGeneral.Generation.readAt f σ p`: the value at a point.
* `CobordismGeneral.Generation.HasOneNewPoint G₀ E`: one new point in each member.
* `CobordismGeneral.Generation.pointReading`: the values at the new points of such families.
* `CobordismGeneral.Generation.IsCentredStep.reading`: the values at the new points.

## Main results

* `CobordismGeneral.Generation.readAt_piece`, `continuous_readAt`.
* `CobordismGeneral.Generation.IsCentredStep.exists_attached_of_reading`: the attachment.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Filter Canon Canon.Bordism
  HigherCat
open scoped Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

open CobordismLow
open Opens (fieldBord value)
open Local (Index Sub boundary part corep)

variable {n m m' : ℕ} {k k' : Fin (n + 1) → ℕ} {a b : SimplexCategory}
  {Y : Type} [TopologicalSpace Y]

/-- A quantity of critical data which can be read at points with data in `R`: it sees the cubic
term only on the kernel and is continuous on the jets in `R`. -/
structure IsReadable (R : CriticalData (n + 1) → Prop) (f : CriticalData (n + 1) → Y) : Prop where
  /-- The condition sees the cubic term only on the kernel. -/
  isKernelDetermined : IsKernelDetermined R
  /-- So does each value. -/
  isKernelDetermined_value : ∀ y, IsKernelDetermined fun J ↦ f J = y
  /-- The values move continuously. -/
  continuousOn : ContinuousOn (fun z : SymmetricJet (n + 1) ↦ f (ofJet z.1)) {z | R (ofJet z.1)}

open Classical in
/-- The value of a quantity of critical data at a point, in some critical frame chart there. -/
def readAt (f : CriticalData (n + 1) → Y)
    (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a) (p : σ.family.total) : Y :=
  if h : ∃ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0
    then f (criticalData h.choose (value σ p).2)
    else f (criticalData (fun _ ↦ 0) (value σ p).2)

variable {R : CriticalData (n + 1) → Prop} {f : CriticalData (n + 1) → Y}

section

variable {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a}
  (hf : IsReadable R f)
include hf

/-- The value is that in any critical frame chart. -/
theorem readAt_eq {p : σ.family.total} {c : Coord (n + 1) → Ambient (n + 1)}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) :
    readAt f σ p = f (criticalData c (value σ p).2) := by
  obtain ⟨X, c₀, -, hpX, -, -, -, hind⟩ := exists_frameCharts σ p
  have key : ∀ c', IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c' →
      fderiv ℝ (fun ξ ↦ (c' ξ).2 (Fin.last n)) 0 = 0 →
      f (criticalData c' (value σ p).2) = f (criticalData (c₀ ⟨p, hpX⟩) (value σ p).2) :=
    fun c' hc' hcrit' ↦ (hind ⟨p, hpX⟩ c' hc' hcrit' (hf.isKernelDetermined_value _)).2 rfl
  have h : ∃ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 := ⟨c, hc, hcrit⟩
  rw [readAt, dif_pos h]
  exact (key _ h.choose_spec.1 h.choose_spec.2).trans (key c hc hcrit).symm

/-- The value at a centre of a piece is that of the family. -/
theorem readAt_piece {i : ℕ}
    {τ : StructuredFamily (fieldStructure (labelType (n + 1))) m' k' b}
    {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    (hτ : Stage.IsPiece i σ τ u) (q : τ.family.total) (h : IsCentre τ q.1.1 q.1.2) :
    readAt f τ q = readAt f σ ⟨(q.1.1, u q.1.2), hτ.mem_total q.1 q.2⟩ := by
  obtain ⟨c, hc, hcrit⟩ := (isCentre_iff_exists_frameChart τ q).1 h
  have he : value τ q = value σ ⟨(q.1.1, u q.1.2), hτ.mem_total q.1 q.2⟩ := hτ.value_eq q.1 q.2
  rw [readAt_eq hf hc hcrit, he]
  rw [he] at hc
  exact (readAt_eq hf (p := ⟨(q.1.1, u q.1.2), hτ.mem_total q.1 q.2⟩)
    { hc with eventually_mem := hc.eventually_mem.mono fun _ hξ ↦ hτ.mem_total _ hξ } hcrit).symm

/-- The values move continuously with centres whose data are in the condition. -/
theorem continuous_readAt {X : Type*} [TopologicalSpace X] {c : X → σ.family.total}
    (hc : Continuous c) (hcentre : ∀ x, IsCentre σ (c x).1.1 (c x).1.2)
    (hR : ∀ x, IsCriticalIn R σ (c x)) : Continuous fun x ↦ readAt f σ (c x) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨U, c₀, hU, hxU, hchart, hjet, -, hind⟩ := exists_frameCharts σ (c x)
  let J : c ⁻¹' U → SymmetricJet (n + 1) := fun x' ↦
    ⟨chartJet (c₀ ⟨c x', x'.2⟩) (value σ (c x')).2,
      chartJet_symm (hchart _).contDiffAt_snd _⟩
  have hJ : Continuous J :=
    (hjet.comp ((hc.comp continuous_subtype_val).subtype_mk fun x' ↦ x'.2)).subtype_mk _
  have key : ∀ x' : c ⁻¹' U, R (ofJet (J x').1) ∧ readAt f σ (c x') = f (ofJet (J x').1) := by
    intro x'
    obtain ⟨c', hc', hcrit'⟩ := (isCentre_iff_exists_frameChart σ (c x')).1 (hcentre x')
    have h₀ := hind ⟨c x', x'.2⟩ c' hc' hcrit' hf.isKernelDetermined.not
    have hR₀ : R (criticalData (c₀ ⟨c x', x'.2⟩) (value σ (c x')).2) :=
      by_contra fun hn ↦ h₀.2 hn (hR x' c' hc' hcrit')
    have he := criticalData_eq_ofJet (hchart ⟨c x', x'.2⟩).contDiffAt_snd (value σ (c x')).2
    exact ⟨he ▸ hR₀, (readAt_eq hf (hchart ⟨c x', x'.2⟩) h₀.1).trans (congrArg f he)⟩
  have hcont : ContinuousOn (fun x' ↦ readAt f σ (c x')) (c ⁻¹' U) :=
    continuousOn_iff_continuous_domRestrict.2
      ((hf.continuousOn.comp_continuous hJ fun x' ↦ (key x').1).congr fun x' ↦ (key x').2.symm)
  exact hcont.continuousAt ((hU.preimage hc).mem_nhds hxU)

end

section OneNewPoint

/-- Each family has one new point in each member, continuously in the parameter. -/
def HasOneNewPoint {n : ℕ} {D : FieldType n} (G₀ : Tower.PointProperty D) {d : Index n}
    (E : ((fieldBord D).obj d).Subcomplex) : Prop :=
  ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : ((fieldBord D).obj d).obj L), z ∈ E.obj L →
    ∃ c : Canon.TopologicalSimplex L.unop.len → Bordism.Ambient n, Continuous c ∧
      ∀ q, IsNewPoint G₀ L z q ↔ q.1 = c q.2

variable {Q₀ : CriticalData (n + 1) → Prop} {d : Index (n + 1)} {L : SimplexCategoryᵒᵖ}
  {E : ((fieldBord (labelType (n + 1))).obj d).Subcomplex}
  (hE : HasOneNewPoint (IsCriticalIn Q₀) E)

include hE in
/-- A member has one new point. -/
theorem HasOneNewPoint.eq {z : ((fieldBord (labelType (n + 1))).obj d).obj L} (hz : z ∈ E.obj L)
    {p q : (family z).total} (hp : IsNewPoint (IsCriticalIn Q₀) L z p.1)
    (hq : IsNewPoint (IsCriticalIn Q₀) L z q.1) (hs : p.1.2 = q.1.2) : p = q := by
  obtain ⟨c, -, hiff⟩ := hE z hz
  exact Subtype.ext (Prod.ext
    (((hiff _).1 hp).trans ((congrArg c hs).trans ((hiff _).1 hq).symm)) hs)

include hE in
/-- The new points of a family form a section over its parameters. -/
theorem HasOneNewPoint.exists_section (z : (E : SSet.{0}).obj L) :
    ∃ c : C(Canon.TopologicalSimplex L.unop.len, (family z.1).total),
      ∀ s, IsNewPoint (IsCriticalIn Q₀) L z.1 (c s).1 ∧ (c s).1.2 = s := by
  obtain ⟨c, hc, hiff⟩ := hE z.1 z.2
  have hmem : ∀ s, IsNewPoint (IsCriticalIn Q₀) L z.1 (c s, s) := fun s ↦ (hiff _).2 rfl
  exact ⟨⟨fun s ↦ ⟨(c s, s), (hmem s).1⟩, (hc.prodMk continuous_id).subtype_mk _⟩,
    fun s ↦ ⟨hmem s, rfl⟩⟩

/-- The chosen section of new points. -/
def HasOneNewPoint.newSection (z : (E : SSet.{0}).obj L) :
    C(Canon.TopologicalSimplex L.unop.len, (family z.1).total) :=
  (hE.exists_section z).choose

/-- It consists of new points over their parameters. -/
theorem HasOneNewPoint.newSection_spec (z : (E : SSet.{0}).obj L)
    (s : Canon.TopologicalSimplex L.unop.len) :
    IsNewPoint (IsCriticalIn Q₀) L z.1 (hE.newSection z s).1 ∧ (hE.newSection z s).1.2 = s :=
  (hE.exists_section z).choose_spec s

variable (hG₀ : Tower.IsPointProperty (IsCriticalIn Q₀)) (hf : IsReadable R f) {P : Y → Prop}
  (hP : ∀ z : SymmetricJet (n + 1), R (ofJet z.1) → P (f (ofJet z.1)))
  (hR : ∀ {L : SimplexCategoryᵒᵖ} {z : ((fieldBord (labelType (n + 1))).obj d).obj L}
    (p : (family z).total), z ∈ E.obj L → IsNewPoint (IsCriticalIn Q₀) L z p.1 →
      IsCriticalIn R (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p)

include hf hP hR in
/-- The values at the new points lie in the space of values. -/
theorem readAt_mem_of_isNewPoint {z : ((fieldBord (labelType (n + 1))).obj d).obj L}
    (hz : z ∈ E.obj L) {p : (family z).total} (hp : IsNewPoint (IsCriticalIn Q₀) L z p.1) :
    P (readAt f (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p) := by
  obtain ⟨c, hc, hcrit⟩ :=
    (isCentre_iff_exists_frameChart _ p).1 (isCentre_of_not_isCriticalIn hp.2)
  have hdata := hR p hz hp c hc hcrit
  refine (congrArg P (readAt_eq hf hc hcrit)).mpr ?_
  rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hdata ⊢
  exact hP ⟨chartJet c _, chartJet_symm hc.contDiffAt_snd _⟩ hdata

/-- The values at the new points, as maps of the parameters. -/
def pointValues : DimensionOne.SimplexReading (E : SSet.{0}) {y // P y} where
  read L z :=
    { toFun := fun s ↦
        ⟨readAt f (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _)
          (hE.newSection z s),
          readAt_mem_of_isNewPoint hf hP hR z.2 (hE.newSection_spec z s).1⟩
      continuous_toFun := (continuous_readAt hf (hE.newSection z).continuous
        (fun s ↦ isCentre_of_not_isCriticalIn (hE.newSection_spec z s).1.2)
        fun s ↦ hR _ z.2 (hE.newSection_spec z s).1).subtype_mk _ }
  read_map L L' g z := by
    refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
    set z' := (E : SSet.{0}).map g z with hz'
    obtain ⟨hnew, hs⟩ := hE.newSection_spec z' s
    have hpiece := Stage.isPiece_simplicial 0 g z.1
    refine (readAt_piece hf hpiece (hE.newSection z' s)
      (isCentre_of_not_isCriticalIn hnew.2)).trans
      (congrArg (readAt f (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _)) ?_)
    refine hE.eq z.2 ((isNewPoint_simplicial_iff hG₀ g z.1 _).1 hnew)
      (hE.newSection_spec z _).1 ?_
    exact (congrArg (Canon.TopologicalSimplex.map g.unop) hs).trans
      (hE.newSection_spec z _).2.symm

/-- The values at the new points as singular simplices. -/
abbrev pointReading : (E : SSet.{0}) ⟶ TopCat.toSSet.obj (TopCat.of {y // P y}) :=
  Sites.readingMap (pointValues hE hG₀ hf hP hR)

end OneNewPoint

namespace IsCentredStep

variable {Q₀ : CriticalData (n + 1) → Prop} {hG₀ : Tower.IsPointProperty (IsCriticalIn Q₀)}
  {W : Sub (fieldBord (labelType (n + 1)))}
  (h : IsCentredStep hG₀ W)
  (hf : IsReadable R f)
  (hR : ∀ {d : Index (n + 1)} {L : SimplexCategoryᵒᵖ}
    {z : ((fieldBord (labelType (n + 1))).obj d).obj L} (p : (family z).total),
      W.Mem z → IsNewPoint (IsCriticalIn Q₀) L z p.1 →
        IsCriticalIn R (z : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p)
  {P : Y → Prop} (hP : ∀ z : SymmetricJet (n + 1), R (ofJet z.1) → P (f (ofJet z.1)))
  {d : Index (n + 1)} {L : SimplexCategoryᵒᵖ}

include h in
/-- The new families have one new point in each member. -/
theorem hasOneNewPoint (d : Index (n + 1)) :
    HasOneNewPoint (IsCriticalIn Q₀) (Sub.newPart (W := W) h.mem_of_simplicial d) := fun _ _ hz ↦
  let ⟨_, hp⟩ := (h.isSiteMarking d).exists_point hz
  h.exists_centre hz.1 hp

/-- The values at the new points, as maps of the parameters. -/
abbrev newValues (d : Index (n + 1)) :
    DimensionOne.SimplexReading (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0})
      {y // P y} :=
  pointValues (h.hasOneNewPoint d) hG₀ hf hP fun p hz ↦ hR p hz.1

/-- The values at a new point. -/
theorem read_newValues {L : SimplexCategoryᵒᵖ}
    (z : (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0}).obj L) (p : (family z.1).total)
    (hp : IsNewPoint (IsCriticalIn Q₀) L z.1 p.1) :
    ((h.newValues hf hR hP d).read z p.1.2).1 =
      readAt f (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) p :=
  congrArg (readAt f (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _))
    ((h.hasOneNewPoint d).eq z.2 ((h.hasOneNewPoint d).newSection_spec z _).1 hp
      ((h.hasOneNewPoint d).newSection_spec z _).2)

/-- The values at the new points as singular simplices. -/
abbrev reading (d : Index (n + 1)) :
    (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0}) ⟶
      TopCat.toSSet.obj (TopCat.of {y // P y}) :=
  Sites.readingMap (h.newValues hf hR hP d)

/-- An image of a new family which is new has the same values. -/
theorem reading_map {d' : Index (n + 1)} (g : d ⟶ d')
    (z : (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0}).obj L)
    (hz : ((fieldBord (labelType (n + 1))).map g).app L z.1 ∈
      (Sub.newPart (W := W) h.mem_of_simplicial d').obj L) :
    (h.reading hf hR hP d').app L ⟨_, hz⟩ = (h.reading hf hR hP d).app L z := by
  refine congrArg ((TopCat.of {y // P y}).toSSetObjEquiv L).symm
    (ContinuousMap.ext fun s ↦ Subtype.ext ?_)
  obtain ⟨hnew, hs⟩ := (h.hasOneNewPoint d').newSection_spec ⟨_, hz⟩ s
  obtain ⟨hmem, hold⟩ := (isNewPoint_map_iff hG₀ g z.1 _).1 hnew
  refine (readAt_piece hf (Stage.isPiece_map 0 g z.1) _
    (isCentre_of_not_isCriticalIn hnew.2)).trans ?_
  exact congrArg (readAt f (z.1 : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _))
    ((h.hasOneNewPoint d).eq z.2 hold ((h.hasOneNewPoint d).newSection_spec z s).1
      (hs.trans ((h.hasOneNewPoint d).newSection_spec z s).2.symm))

variable {S : SSet.{0}}
  (φ : corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S ⟶ fieldBord (labelType (n + 1)))
  (hφ : ∀ {d : Index (n + 1)} {l : SimplexCategoryᵒᵖ}
    (z : ((corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S).obj d).obj l),
      W.Mem ((φ.app d).app l z))
  (hcell : ∀ (l : SimplexCategoryᵒᵖ) (s : S.obj l),
    ¬ (Tower.pointSub hG₀).Mem
      ((φ.app _).app l (𝟙 (Index.mk 1 (cubeIndex (n + 1))), s)))

/-- The parameters as new families at the index of the cube. -/
def cellNew :
    S ⟶ (Sub.newPart (W := W) h.mem_of_simplicial (Index.mk 1 (cubeIndex (n + 1))) : SSet.{0}) where
  app l := ↾fun u ↦ ⟨(φ.app _).app l (𝟙 (Index.mk 1 (cubeIndex (n + 1))), u),
    hφ _, hcell l u⟩
  naturality l l' g := ConcreteCategory.hom_ext _ _ fun u ↦ by
    refine Subtype.ext ?_
    change (φ.app _).app l' (𝟙 (Index.mk 1 (cubeIndex (n + 1))), S.map g u) = _
    exact ConcreteCategory.congr_hom ((φ.app (Index.mk 1 (cubeIndex (n + 1)))).naturality g)
      ((𝟙 (Index.mk 1 (cubeIndex (n + 1))), u) :
        ((corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S).obj _).obj l)

/-- **A step read by weak equivalences attaches its cell.** -/
theorem exists_attached_of_reading
    (hcellRead : Canon.IsWeakEquivalence (h.cellNew φ hφ hcell ≫ h.reading hf hR hP _))
    (hslot : ∀ (d : Index (n + 1)) (t : Sub.OffPart (part (boundary 1 (cubeIndex (n + 1)))) d),
      Canon.IsWeakEquivalence
        ((Sub.slotPart h.mem_of_simplicial (slotMap (h.isSiteMarking d)) t).ι ≫
          h.reading hf hR hP d)) :
    ∃ (Z : Local.Diagram (n + 1))
      (a : (Tower.pointSub hG₀).toDiagram ⟶ Z)
      (c : corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S ⟶ Z) (e : Z ⟶ W.toDiagram),
      IsPushout
          (Sub.lift (Functor.whiskerRight (part (boundary 1 (cubeIndex (n + 1)))).ι
              (tensorRight S) ≫ φ)
            (Tower.pointSub hG₀)
            fun z ↦ (h.mem_pointSub_app_iff φ hφ hcell _).2 z.1.2)
          (Functor.whiskerRight (part (boundary 1 (cubeIndex (n + 1)))).ι (tensorRight S)) a c ∧
        Local.IsLocal e ∧ a ≫ e = Sub.homOfLE h.le ∧ c ≫ e = Sub.lift φ W hφ := by
  refine h.exists_attached φ hφ hcell fun d t ↦
    (Canon.IsWeakEquivalence.comp_iff_left (hslot d t)).1 ?_
  convert hcellRead using 1
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_
  set z := (h.cellNew φ hφ hcell).app l u
  have hz : ((fieldBord (labelType (n + 1))).map t.1).app l z.1 ∈
      (Sub.newPart (W := W) h.mem_of_simplicial d).obj l := by
    have := ((h.leg φ hφ hcell t).app l u).1.2
    rwa [show ((h.leg φ hφ hcell t).app l u).1.1 =
        ((fieldBord (labelType (n + 1))).map t.1).app l z.1
      from app_eq_map φ ((t.1, u) :
        ((corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S).obj d).obj l)] at this
  refine Eq.trans ?_ (h.reading_map hf hR hP t.1 z hz)
  exact congrArg ((h.reading hf hR hP d).app l) (Subtype.ext (app_eq_map φ ((t.1, u) :
    ((corep (Index.mk 1 (cubeIndex (n + 1))) ⋙ tensorRight S).obj d).obj l)))

end IsCentredStep

end CobordismGeneral.Generation
