import Canon.CobordismGeneral.Generation.Proofs.Slots.CentredStep
import Canon.CobordismLow.Structured.Proofs.Assembly.Glue

/-!
# Steps with one new point in each member inside a class

A step may take place inside a class `C` of bordisms which is not cut out by an open condition,
such as the bordisms that are products near a wall.  The old families are then those of `C` with
the old condition at all points.  The new families are the same as those of the step in which all
old families are added, so the criterion for attaching a cube with parameters carries over, and it
is met as soon as a natural reading of the new families is a weak equivalence at each slot and on
the parameters.

## Main definitions

* `CobordismProgram.Relative.oldIn hG₀ C`: the old families in the class.
* `CobordismProgram.Relative.IsCentredStepIn hG₀ C W`: one new point in each member, inside `C`.
* `CobordismProgram.Relative.IsCentredStepIn.cellNew`: the parameters as new families.

## Main results

* `CobordismProgram.Relative.IsCentredStepIn.exists_attached`: the step attaches the cube with
  parameters.
* `CobordismProgram.Relative.IsCentredStepIn.exists_attached_of_reading`: so it does when a
  natural reading is a weak equivalence at each slot and on the parameters.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index Sub boundary part corep)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Generation (IsNewPoint IsCentredStep cubeIndex slotMap app_eq_map)

noncomputable section

namespace CobordismProgram.Relative

variable {n : ℕ} {D : FieldType n} {G₀ : Tower.PointProperty D} (hG₀ : Tower.IsPointProperty G₀)

/-- The old families of a class. -/
abbrev oldIn (C : Sub (fieldBord D)) : Sub (fieldBord D) :=
  Sub.inter (Tower.pointSub hG₀) C

/-- A step inside a class with one new point in each member of a new family. -/
structure IsCentredStepIn (C W : Sub (fieldBord D)) : Prop where
  /-- The larger class lies in the class. -/
  le_class : W ≤ C
  /-- The old families of the class are in the larger class. -/
  old_le : oldIn hG₀ C ≤ W
  /-- Adding all old families gives a step with one new point in each member. -/
  step : IsCentredStep hG₀ (Sub.union W (Tower.pointSub hG₀))

variable {hG₀} {C W : Sub (fieldBord D)} {d : Index n}

/-- The criterion of a step inside a class on the new points themselves. -/
theorem IsCentredStepIn.of_newPoints (hWC : W ≤ C) (hle : oldIn hG₀ C ≤ W)
    (hbetween : ∀ {d : Index n} {L : SimplexCategoryᵒᵖ} {z : ((fieldBord D).obj d).obj L}
      {p : Point n L.unop.len}, W.Mem z → IsNewPoint G₀ L z p →
        CobordismGeneral.Generation.IsBetweenAll z p)
    (hcentre : ∀ {d : Index n} {L : SimplexCategoryᵒᵖ} {z : ((fieldBord D).obj d).obj L}
      {p : Point n L.unop.len}, W.Mem z → IsNewPoint G₀ L z p →
        ∃ c : Canon.TopologicalSimplex L.unop.len → Bordism.Ambient n, Continuous c ∧
          ∀ q, IsNewPoint G₀ L z q ↔ q.1 = c q.2) :
    IsCentredStepIn hG₀ C W where
  le_class := hWC
  old_le := hle
  step :=
    { le := fun _ _ _ h ↦ Or.inr h
      isBetweenAll := fun {_ _ z p} h hp ↦ h.elim (fun h ↦ hbetween h hp)
        fun h ↦ absurd hp ((CobordismGeneral.Generation.mem_pointSub_iff hG₀ z).1 h p)
      exists_centre := fun {_ _ z p} h hp ↦ h.elim (fun h ↦ hcentre h hp)
        fun h ↦ absurd hp ((CobordismGeneral.Generation.mem_pointSub_iff hG₀ z).1 h p) }

namespace IsCentredStepIn

variable (h : IsCentredStepIn hG₀ C W)

include h in
/-- A family of the step is old as soon as one of its faces is. -/
theorem mem_of_simplicial {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (z : ((fieldBord D).obj d).obj L) (hz : W.Mem z)
    (hf : (oldIn hG₀ C).Mem (((fieldBord D).obj d).map f z)) : (oldIn hG₀ C).Mem z :=
  ⟨h.step.mem_of_simplicial f z (Or.inl hz) hf.1, h.le_class _ hz⟩

/-- The new families are those of the step with all old families added. -/
theorem newPart_eq (d : Index n) :
    Sub.newPart (W := W) (V := oldIn hG₀ C) h.mem_of_simplicial d =
      Sub.newPart (W := Sub.union W (Tower.pointSub hG₀)) h.step.mem_of_simplicial d :=
  Subfunctor.ext (funext fun _ ↦ Set.ext fun z ↦
    ⟨fun hz ↦ ⟨Or.inl hz.1, fun hold ↦ hz.2 ⟨hold, h.le_class z hz.1⟩⟩,
      fun hz ↦ ⟨hz.1.resolve_right hz.2, fun hold ↦ hz.2 hold.1⟩⟩)

variable {S : SSet.{0}} (φ : corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S ⟶ fieldBord D)
  (hφ : ∀ {d : Index n} {l : SimplexCategoryᵒᵖ}
    (z : ((corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S).obj d).obj l),
      W.Mem ((φ.app d).app l z))
  (hcell : ∀ (l : SimplexCategoryᵒᵖ) (s : S.obj l),
    ¬ (Tower.pointSub hG₀).Mem ((φ.app _).app l (𝟙 (Index.mk 1 (cubeIndex n)), s)))

include h hφ hcell in
/-- An image of the cell is old exactly along the boundary. -/
theorem mem_oldIn_app_iff {L : SimplexCategoryᵒᵖ}
    (z : ((corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S).obj d).obj L) :
    (oldIn hG₀ C).Mem ((φ.app d).app L z) ↔ (part (boundary 1 (cubeIndex n))).Mem z.1 := by
  have e := h.step.mem_pointSub_app_iff φ (fun z ↦ Or.inl (hφ z)) hcell z
  exact ⟨fun hz ↦ e.1 hz.1, fun hz ↦ ⟨e.2 hz, h.le_class _ (hφ z)⟩⟩

/-- The parameters as new families of one slot. -/
abbrev leg (t : Sub.OffPart (part (boundary 1 (cubeIndex n))) d) :
    S ⟶ (Sub.slotPart h.step.mem_of_simplicial (slotMap (h.step.isSiteMarking d)) t : SSet.{0}) :=
  h.step.leg φ (fun z ↦ Or.inl (hφ z)) hcell t

include hφ hcell in
/-- **A step inside a class with one new point in each member.** If at each slot the parameters
correspond by a weak equivalence to the new families of that slot, the larger class is up to a
local map the cobase change of the boundary of the cell with parameters to the old families of
the class, and the cell goes to the given families. -/
theorem exists_attached
    (hleg : ∀ (d : Index n) (t : Sub.OffPart (part (boundary 1 (cubeIndex n))) d),
      Canon.IsWeakEquivalence (h.leg φ hφ hcell t)) :
    ∃ (P : Local.Diagram n) (a : (oldIn hG₀ C).toDiagram ⟶ P)
      (c : corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S ⟶ P) (e : P ⟶ W.toDiagram),
      IsPushout
          (Sub.lift (Functor.whiskerRight (part (boundary 1 (cubeIndex n))).ι (tensorRight S) ≫ φ)
            (oldIn hG₀ C) fun z ↦ (h.mem_oldIn_app_iff φ hφ hcell _).2 z.1.2)
          (Functor.whiskerRight (part (boundary 1 (cubeIndex n))).ι (tensorRight S)) a c ∧
        Local.IsLocal e ∧ a ≫ e = Sub.homOfLE h.old_le ∧ c ≫ e = Sub.lift φ W hφ := by
  refine Sub.exists_attached_cell h.old_le h.mem_of_simplicial φ hφ
    (fun z ↦ h.mem_oldIn_app_iff φ hφ hcell z) fun d ↦ ?_
  have key := Sub.isWeakEquivalence_newPartMap_of_slots h.step.mem_of_simplicial
    (slotMap (h.step.isSiteMarking d)) φ (fun z ↦ Or.inl (hφ z))
    (fun z ↦ h.step.mem_pointSub_app_iff φ (fun z ↦ Or.inl (hφ z)) hcell z)
    (fun _ z hz ↦ h.step.slotMap_app φ z hz) (hleg d)
  have move : ∀ A : ((fieldBord D).obj d).Subcomplex,
      A = Sub.newPart (W := Sub.union W (Tower.pointSub hG₀)) h.step.mem_of_simplicial d →
        Canon.IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage A (φ.app d)) := by
    rintro _ rfl
    exact key
  exact move _ (h.newPart_eq d)

/-- The parameters as new families at the index of the cube. -/
def cellNew :
    S ⟶ (Sub.newPart (W := Sub.union W (Tower.pointSub hG₀)) h.step.mem_of_simplicial
      (Index.mk 1 (cubeIndex n)) : SSet.{0}) where
  app l := ↾fun u ↦
    ⟨(φ.app _).app l (𝟙 (Index.mk 1 (cubeIndex n)), u), Or.inl (hφ _), hcell l u⟩
  naturality l l' g := ConcreteCategory.hom_ext _ _ fun u ↦ by
    refine Subtype.ext ?_
    change (φ.app _).app l' (𝟙 (Index.mk 1 (cubeIndex n)), S.map g u) = _
    exact ConcreteCategory.congr_hom ((φ.app (Index.mk 1 (cubeIndex n))).naturality g)
      ((𝟙 (Index.mk 1 (cubeIndex n)), u) :
        ((corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S).obj _).obj l)

variable {Y : SSet.{0}}
  (r : ∀ d, (Sub.newPart (W := Sub.union W (Tower.pointSub hG₀)) h.step.mem_of_simplicial d :
    SSet.{0}) ⟶ Y)

include hφ hcell in
/-- **A step inside a class read by weak equivalences attaches its cell.** A reading of the new
families which new images keep, which is a weak equivalence on the parameters and on the new
families of each slot, makes the step attach the cube with parameters. -/
theorem exists_attached_of_reading
    (hmap : ∀ {d d' : Index n} (g : d ⟶ d') {L : SimplexCategoryᵒᵖ}
      (z : (Sub.newPart (W := Sub.union W (Tower.pointSub hG₀)) h.step.mem_of_simplicial d :
        SSet.{0}).obj L)
      (hz : ((fieldBord D).map g).app L z.1 ∈
        (Sub.newPart (W := Sub.union W (Tower.pointSub hG₀)) h.step.mem_of_simplicial d').obj L),
      (r d').app L ⟨_, hz⟩ = (r d).app L z)
    (hcellRead : Canon.IsWeakEquivalence (h.cellNew φ hφ hcell ≫ r _))
    (hslot : ∀ (d : Index n) (t : Sub.OffPart (part (boundary 1 (cubeIndex n))) d),
      Canon.IsWeakEquivalence
        ((Sub.slotPart h.step.mem_of_simplicial (slotMap (h.step.isSiteMarking d)) t).ι ≫ r d)) :
    ∃ (P : Local.Diagram n) (a : (oldIn hG₀ C).toDiagram ⟶ P)
      (c : corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S ⟶ P) (e : P ⟶ W.toDiagram),
      IsPushout
          (Sub.lift (Functor.whiskerRight (part (boundary 1 (cubeIndex n))).ι (tensorRight S) ≫ φ)
            (oldIn hG₀ C) fun z ↦ (h.mem_oldIn_app_iff φ hφ hcell _).2 z.1.2)
          (Functor.whiskerRight (part (boundary 1 (cubeIndex n))).ι (tensorRight S)) a c ∧
        Local.IsLocal e ∧ a ≫ e = Sub.homOfLE h.old_le ∧ c ≫ e = Sub.lift φ W hφ := by
  refine h.exists_attached φ hφ hcell fun d t ↦
    (Canon.IsWeakEquivalence.comp_iff_left (hslot d t)).1 ?_
  convert hcellRead using 1
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_
  set z := (h.cellNew φ hφ hcell).app l u
  have hz : ((fieldBord D).map t.1).app l z.1 ∈
      (Sub.newPart (W := Sub.union W (Tower.pointSub hG₀)) h.step.mem_of_simplicial d).obj l := by
    have := ((h.leg φ hφ hcell t).app l u).1.2
    rwa [show ((h.leg φ hφ hcell t).app l u).1.1 = ((fieldBord D).map t.1).app l z.1
      from app_eq_map φ ((t.1, u) :
        ((corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S).obj d).obj l)] at this
  refine Eq.trans ?_ (hmap t.1 z hz)
  exact congrArg ((r d).app l) (Subtype.ext (app_eq_map φ ((t.1, u) :
    ((corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S).obj d).obj l)))

end IsCentredStepIn

end CobordismProgram.Relative
