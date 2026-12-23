import Canon.CobordismGeneral.Generation.Proofs.Slots.CellSlots
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachCell
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.CellMap
import Canon.CobordismLow.DimensionTwo.Proofs.Small.PointConditions

/-!
# Steps with one new point in each member, in every dimension

Let the old families be cut out by an open condition on points, and let a new family have in
each member one point where the condition fails, continuous in the parameter and with all times
between the intervals.  The slot of this point splits the new families at an index over the maps
out of the cube off its boundary.  So the larger class is obtained by attaching a cube with
parameters as soon as the parameters give all new families of each slot up to weak equivalence.

## Main definitions

* `CobordismGeneral.Generation.IsNewPoint G₀`: the points where the old condition fails.
* `CobordismGeneral.Generation.IsCentredStep hG₀ W`: one new point in each member.

## Main results

* `CobordismGeneral.Generation.IsCentredStep.exists_attached`: the step attaches the cube with
  parameters.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismGeneral.Generation

open CobordismLow

open Local (Index Sub boundary part corep)
open Opens (fieldBord)

variable {n : ℕ} {D : FieldType n} (G₀ : Tower.PointProperty D)

/-- A point of a family where a condition fails. -/
def IsNewPoint {d : Index n} (L : SimplexCategoryᵒᵖ) (z : ((fieldBord D).obj d).obj L)
    (p : Point n L.unop.len) : Prop :=
  ∃ h : p ∈ (family z).total,
    ¬ G₀ (z : StructuredFamily (fieldStructure D) _ _ _) ⟨p, h⟩

variable {G₀} (hG₀ : Tower.IsPointProperty G₀)

/-- A step with one new point in each member of a new family. -/
structure IsCentredStep (W : Sub (fieldBord D)) : Prop where
  /-- The old families are in the larger class. -/
  le : Tower.pointSub hG₀ ≤ W
  /-- The new points lie between the intervals. -/
  isBetweenAll : ∀ {d : Index n} {L : SimplexCategoryᵒᵖ} {z : ((fieldBord D).obj d).obj L}
    {p : Point n L.unop.len}, W.Mem z → IsNewPoint G₀ L z p → IsBetweenAll z p
  /-- In a new family each member has one, continuously in the parameter. -/
  exists_centre : ∀ {d : Index n} {L : SimplexCategoryᵒᵖ} {z : ((fieldBord D).obj d).obj L}
    {p : Point n L.unop.len}, W.Mem z → IsNewPoint G₀ L z p →
      ∃ c : Canon.TopologicalSimplex L.unop.len → Bordism.Ambient n, Continuous c ∧
        ∀ q, IsNewPoint G₀ L z q ↔ q.1 = c q.2

variable {W : Sub (fieldBord D)} {d d' : Index n} {L L' : SimplexCategoryᵒᵖ}

include hG₀

/-- The new points of a face are those of the family over it. -/
theorem isNewPoint_simplicial_iff (f : L ⟶ L') (z : ((fieldBord D).obj d).obj L)
    (p : Point n L'.unop.len) :
    IsNewPoint G₀ L' (((fieldBord D).obj d).map f z) p ↔
      IsNewPoint G₀ L z (p.1, Canon.TopologicalSimplex.map f.unop p.2) := by
  have halike : ∀ (h : p ∈ (family (((fieldBord D).obj d).map f z)).total),
      G₀ (((fieldBord D).obj d).map f z : StructuredFamily (fieldStructure D) _ _ _) ⟨p, h⟩ ↔
        G₀ (z : StructuredFamily (fieldStructure D) _ _ _)
          ⟨(p.1, Canon.TopologicalSimplex.map f.unop p.2), mem_total_of_simplicial f h⟩ := fun h ↦
    hG₀.congr (Tower.isAlikeAt_of_isPiece (Stage.isPiece_simplicial 0 f z) ⟨p, h⟩)
  refine ⟨fun ⟨h, hp⟩ ↦ ⟨mem_total_of_simplicial f h, mt (halike h).2 hp⟩, fun ⟨h, hp⟩ ↦ ?_⟩
  obtain ⟨β, hβ⟩ := mem_iUnion.1 h
  have h' : p ∈ (family (((fieldBord D).obj d).map f z)).total :=
    mem_iUnion.2 ⟨β, ((family z).mem_reindex_part (fun _ ↦ OrderHom.id) f.unop).2
      ⟨((family z).isBordismFamily β).mem_box _ hβ, hβ⟩⟩
  exact ⟨h', mt (halike h').1 hp⟩

/-- The new points of an image are the new points of the family in it. -/
theorem isNewPoint_map_iff (g : d ⟶ d') (z : ((fieldBord D).obj d).obj L)
    (p : Point n L.unop.len) :
    IsNewPoint G₀ L (((fieldBord D).map g).app L z) p ↔
      p ∈ (family (((fieldBord D).map g).app L z)).total ∧ IsNewPoint G₀ L z p := by
  have halike : ∀ (h : p ∈ (family (((fieldBord D).map g).app L z)).total),
      G₀ (((fieldBord D).map g).app L z : StructuredFamily (fieldStructure D) _ _ _) ⟨p, h⟩ ↔
        G₀ (z : StructuredFamily (fieldStructure D) _ _ _)
          ⟨p, (Stage.isPiece_map 0 g z).mem_total p h⟩ := fun h ↦
    hG₀.congr (Tower.isAlikeAt_of_isPiece (Stage.isPiece_map 0 g z) ⟨p, h⟩)
  exact ⟨fun ⟨h, hp⟩ ↦ ⟨h, _, mt (halike h).2 hp⟩, fun ⟨h, _, hp⟩ ↦ ⟨h, mt (halike h).1 hp⟩⟩

omit hG₀ in
/-- A family is old exactly when it has no new point. -/
theorem mem_pointSub_iff (hG₀ : Tower.IsPointProperty G₀) (z : ((fieldBord D).obj d).obj L) :
    (Tower.pointSub hG₀).Mem z ↔ ∀ p, ¬ IsNewPoint G₀ L z p :=
  ⟨fun h _ ⟨hp, hne⟩ ↦ hne (h ⟨_, hp⟩), fun h p ↦ not_not.1 fun hne ↦ h p.1 ⟨p.2, hne⟩⟩

namespace IsCentredStep

variable {hG₀} (h : IsCentredStep hG₀ W)

include h

/-- A family is old as soon as one of its faces is. -/
theorem mem_of_simplicial (f : L ⟶ L') (z : ((fieldBord D).obj d).obj L) (hz : W.Mem z)
    (hf : (Tower.pointSub hG₀).Mem (((fieldBord D).obj d).map f z)) :
    (Tower.pointSub hG₀).Mem z := by
  rw [mem_pointSub_iff hG₀] at hf ⊢
  intro p hp
  obtain ⟨c, -, hc⟩ := h.exists_centre hz hp
  exact hf (c (Canon.TopologicalSimplex.map f.unop (stdSimplex.vertex 0)), stdSimplex.vertex 0)
    ((isNewPoint_simplicial_iff hG₀ f z _).2 ((hc _).2 rfl))

/-- The new points mark the new families at each index. -/
theorem isSiteMarking (d : Index n) :
    IsSiteMarking (Sub.newPart (W := W) h.mem_of_simplicial d) (fun L ↦ IsNewPoint G₀ L) where
  isBetweenAll hz hp := h.isBetweenAll hz.1 hp
  exists_point {L z} hz := by
    by_contra hne
    exact hz.2 ((mem_pointSub_iff hG₀ z).2 (not_exists.1 hne))
  of_simplicial {L L'} f {z p} _ hp := (isNewPoint_simplicial_iff hG₀ f z p).1 hp
  slotAt_eq {L z p p'} hz hp hp' := by
    obtain ⟨c, hc, hiff⟩ := h.exists_centre hz.1 hp
    have hmem : ∀ s, IsNewPoint G₀ L z (c s, s) := fun s ↦ (hiff _).2 rfl
    have key : ∀ q : (family z).total, IsNewPoint G₀ L z q.1 →
        q = ⟨(c q.1.2, q.1.2), (hmem _).1⟩ := fun q hq ↦
      Subtype.ext (Prod.ext ((hiff _).1 hq) rfl)
    rw [key p hp, key p' hp']
    exact slotAt_eq_of_section (c := fun s ↦ ⟨(c s, s), (hmem s).1⟩)
      ((hc.prodMk continuous_id).subtype_mk _) (fun s ↦ h.isBetweenAll hz.1 (hmem s)) _ _

variable {S : SSet.{0}} (φ : corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S ⟶ fieldBord D)
  (hφ : ∀ {d : Index n} {l : SimplexCategoryᵒᵖ}
    (z : ((corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S).obj d).obj l),
      W.Mem ((φ.app d).app l z))
  (hcell : ∀ (l : SimplexCategoryᵒᵖ) (s : S.obj l),
    ¬ (Tower.pointSub hG₀).Mem ((φ.app _).app l (𝟙 (Index.mk 1 (cubeIndex n)), s)))

include hφ hcell in
/-- An image of the cell is old exactly along the boundary. -/
theorem mem_pointSub_app_iff
    (z : ((corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S).obj d).obj L) :
    (Tower.pointSub hG₀).Mem ((φ.app d).app L z) ↔ (part (boundary 1 (cubeIndex n))).Mem z.1 := by
  rw [app_eq_map φ z, mem_pointSub_iff hG₀]
  refine ⟨fun hold ↦ by_contra fun hg ↦ hcell L z.2 ((mem_pointSub_iff hG₀ _).2 fun p hp ↦ ?_),
    fun hg p hp ↦ ?_⟩
  · exact hold p ((isNewPoint_map_iff hG₀ z.1 _ p).2
      ⟨(mem_total_map_iff (h.isBetweenAll (hφ _) hp)).2 hg, hp⟩)
  · obtain ⟨hmem, hnew⟩ := (isNewPoint_map_iff hG₀ z.1 _ p).1 hp
    exact (mem_total_map_iff (h.isBetweenAll (hφ _) hnew)).1 hmem hg

/-- The slot of the image of the cell along a map is the map. -/
theorem slotMap_app (z : ((corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S).obj d).obj L)
    (hz : (φ.app d).app L z ∈ (Sub.newPart (W := W) h.mem_of_simplicial d).obj L) :
    ((slotMap (h.isSiteMarking d)).app L ⟨_, hz⟩ :
      Sub.OffPart (part (boundary 1 (cubeIndex n))) d).1 = z.1 := by
  revert hz
  rw [app_eq_map φ z]
  exact fun hz ↦ slotMap_map (h.isSiteMarking d) hz

/-- The parameters as the new families of one slot. -/
abbrev leg (t : Sub.OffPart (part (boundary 1 (cubeIndex n))) d) :
    S ⟶ (Sub.slotPart h.mem_of_simplicial (slotMap (h.isSiteMarking d)) t : SSet.{0}) :=
  Sub.slotLeg h.mem_of_simplicial (slotMap (h.isSiteMarking d)) φ hφ
    (fun z ↦ h.mem_pointSub_app_iff φ hφ hcell z) (fun _ z hz ↦ h.slotMap_app φ z hz) t

omit φ hφ hcell in
/-- The new families of a slot are those with a new point of that slot. -/
theorem mem_slotPart_iff (t : Sub.OffPart (part (boundary 1 (cubeIndex n))) d)
    (z : (Sub.newPart (W := W) h.mem_of_simplicial d : SSet.{0}).obj L) :
    z ∈ (Sub.slotPart h.mem_of_simplicial (slotMap (h.isSiteMarking d)) t).obj L ↔
      ∃ p : (family z.1).total, IsNewPoint G₀ L z.1 p.1 ∧ slotAt z.1 p = t.1 := by
  refine ⟨fun hz ↦ ?_, fun ⟨p, hp, hslot⟩ ↦
    Subtype.ext ((slotMap_apply (h.isSiteMarking d) z hp).trans hslot)⟩
  obtain ⟨p, hp⟩ := (h.isSiteMarking d).exists_point z.2
  exact ⟨⟨p, hp.1⟩, hp,
    (slotMap_apply (h.isSiteMarking d) z hp).symm.trans (congrArg Subtype.val hz)⟩

include hφ hcell in
/-- **A step with one new point in each member.** If at each slot the parameters correspond by a
weak equivalence to the new families of that slot, the larger class is up to a local map the
cobase change of the boundary of the cell with parameters, and the cell goes to the given
families. -/
theorem exists_attached
    (hleg : ∀ (d : Index n) (t : Sub.OffPart (part (boundary 1 (cubeIndex n))) d),
      Canon.IsWeakEquivalence (h.leg φ hφ hcell t)) :
    ∃ (P : Local.Diagram n) (a : (Tower.pointSub hG₀).toDiagram ⟶ P)
      (c : corep (Index.mk 1 (cubeIndex n)) ⋙ tensorRight S ⟶ P) (e : P ⟶ W.toDiagram),
      IsPushout
          (Sub.lift (Functor.whiskerRight (part (boundary 1 (cubeIndex n))).ι (tensorRight S) ≫ φ)
            (Tower.pointSub hG₀) fun z ↦ (h.mem_pointSub_app_iff φ hφ hcell _).2 z.1.2)
          (Functor.whiskerRight (part (boundary 1 (cubeIndex n))).ι (tensorRight S)) a c ∧
        Local.IsLocal e ∧ a ≫ e = Sub.homOfLE h.le ∧ c ≫ e = Sub.lift φ W hφ :=
  Sub.exists_attached_cell h.le h.mem_of_simplicial φ hφ
    (fun z ↦ h.mem_pointSub_app_iff φ hφ hcell z) fun d ↦
      Sub.isWeakEquivalence_newPartMap_of_slots h.mem_of_simplicial
        (slotMap (h.isSiteMarking d)) φ hφ (fun z ↦ h.mem_pointSub_app_iff φ hφ hcell z)
        (fun _ z hz ↦ h.slotMap_app φ z hz) (hleg d)

end IsCentredStep

end CobordismGeneral.Generation
