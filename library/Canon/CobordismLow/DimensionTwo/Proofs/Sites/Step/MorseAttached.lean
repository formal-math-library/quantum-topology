import Canon.CobordismLow.DimensionTwo.Proofs.Generation.AttachCell
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.CellMap
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.CellSlots
import Canon.CobordismLow.DimensionTwo.Proofs.Small.PointConditions

/-!
# Steps with one new point in each member

At a Morse step the old families are those all of whose points satisfy a condition, and a new
family has exactly one point in each member where the condition fails, moving continuously with
the parameter and lying between the intervals.  So the new families fall apart over the slots of
that point, and attaching the unit cell with parameters reaches the larger class as soon as, at
each slot, the parameters correspond by a weak equivalence to the new families of that slot.

## Main definitions

* `CobordismLow.Sites.IsNewPoint G₀`: the points where the old condition fails.
* `CobordismLow.Sites.IsCentredStep hG₀ W`: one new point in each member, between the intervals.
* `CobordismLow.Sites.IsCentredStep.leg`: the parameters as new families of one slot.

## Main results

* `CobordismLow.Sites.IsCentredStep.mem_slotPart_iff`: the new families of a slot.
* `CobordismLow.Sites.IsCentredStep.exists_attached`: the step attaches the cell, which goes to
  the given families.
* `CobordismLow.Sites.IsCentredStep.exists_attached_cellMap`: the same for families at the cell
  and any description of the new families of each slot.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismLow.Sites

open Local (Index unitIndex Sub boundary part corep)
open Opens (fieldBord)

variable {D : FieldType 2} (G₀ : Tower.PointProperty D)

/-- A point of a family where a condition fails. -/
def IsNewPoint {d : Index 2} (L : SimplexCategoryᵒᵖ) (z : ((fieldBord D).obj d).obj L)
    (p : Point 2 L.unop.len) : Prop :=
  ∃ h : p ∈ (family z).total,
    ¬ G₀ (z : StructuredFamily (fieldStructure D) _ _ _) ⟨p, h⟩

variable {G₀} (hG₀ : Tower.IsPointProperty G₀)

/-- A step with one new point in each member of a new family. -/
structure IsCentredStep (W : Sub (fieldBord D)) : Prop where
  /-- The old families are in the larger class. -/
  le : Tower.pointSub hG₀ ≤ W
  /-- The new points lie between the intervals. -/
  isBetweenAll : ∀ {d : Index 2} {L : SimplexCategoryᵒᵖ} {z : ((fieldBord D).obj d).obj L}
    {p : Point 2 L.unop.len}, W.Mem z → IsNewPoint G₀ L z p → IsBetweenAll z p
  /-- In a new family each member has one, continuously in the parameter. -/
  exists_centre : ∀ {d : Index 2} {L : SimplexCategoryᵒᵖ} {z : ((fieldBord D).obj d).obj L}
    {p : Point 2 L.unop.len}, W.Mem z → IsNewPoint G₀ L z p →
      ∃ c : Canon.TopologicalSimplex L.unop.len → Bordism.Ambient 2, Continuous c ∧
        ∀ q, IsNewPoint G₀ L z q ↔ q.1 = c q.2

variable {W : Sub (fieldBord D)} {d d' : Index 2} {L L' : SimplexCategoryᵒᵖ}

include hG₀

/-- The new points of a face are those of the family over it. -/
theorem isNewPoint_simplicial_iff (f : L ⟶ L') (z : ((fieldBord D).obj d).obj L)
    (p : Point 2 L'.unop.len) :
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
    (p : Point 2 L.unop.len) :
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
theorem isSiteMarking (d : Index 2) :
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

variable {S : SSet.{0}} (φ : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ fieldBord D)
  (hφ : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
    (z : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj l), W.Mem ((φ.app d).app l z))
  (hcell : ∀ (l : SimplexCategoryᵒᵖ) (s : S.obj l),
    ¬ (Tower.pointSub hG₀).Mem ((φ.app _).app l (𝟙 (Index.mk 1 unitIndex), s)))

include hφ hcell in
/-- An image of the cell is old exactly along the boundary. -/
theorem mem_pointSub_app_iff
    (z : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj L) :
    (Tower.pointSub hG₀).Mem ((φ.app d).app L z) ↔ (part (boundary 1 unitIndex)).Mem z.1 := by
  rw [app_eq_map φ z, mem_pointSub_iff hG₀]
  refine ⟨fun hold ↦ by_contra fun hg ↦ hcell L z.2 ((mem_pointSub_iff hG₀ _).2 fun p hp ↦ ?_),
    fun hg p hp ↦ ?_⟩
  · exact hold p ((isNewPoint_map_iff hG₀ z.1 _ p).2
      ⟨(mem_total_map_iff (h.isBetweenAll (hφ _) hp)).2 hg, hp⟩)
  · obtain ⟨hmem, hnew⟩ := (isNewPoint_map_iff hG₀ z.1 _ p).1 hp
    exact (mem_total_map_iff (h.isBetweenAll (hφ _) hnew)).1 hmem hg

/-- The slot of the image of the cell along a map is the map. -/
theorem slotMap_app (z : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj L)
    (hz : (φ.app d).app L z ∈ (Sub.newPart (W := W) h.mem_of_simplicial d).obj L) :
    ((slotMap (h.isSiteMarking d)).app L ⟨_, hz⟩ :
      Sub.OffPart (part (boundary 1 unitIndex)) d).1 = z.1 := by
  revert hz
  rw [app_eq_map φ z]
  exact fun hz ↦ slotMap_map (h.isSiteMarking d) hz

/-- The parameters as the new families of one slot. -/
abbrev leg (t : Sub.OffPart (part (boundary 1 unitIndex)) d) :
    S ⟶ (Sub.slotPart h.mem_of_simplicial (slotMap (h.isSiteMarking d)) t : SSet.{0}) :=
  Sub.slotLeg h.mem_of_simplicial (slotMap (h.isSiteMarking d)) φ hφ
    (fun z ↦ h.mem_pointSub_app_iff φ hφ hcell z) (fun _ z hz ↦ h.slotMap_app φ z hz) t

omit φ hφ hcell in
/-- The new families of a slot are those with a new point of that slot. -/
theorem mem_slotPart_iff (t : Sub.OffPart (part (boundary 1 unitIndex)) d)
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
    (hleg : ∀ (d : Index 2) (t : Sub.OffPart (part (boundary 1 unitIndex)) d),
      Canon.IsWeakEquivalence (h.leg φ hφ hcell t)) :
    ∃ (P : Local.Diagram 2) (a : (Tower.pointSub hG₀).toDiagram ⟶ P)
      (c : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ P) (e : P ⟶ W.toDiagram),
      IsPushout (Sub.lift (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight S) ≫ φ)
            (Tower.pointSub hG₀) fun z ↦ (h.mem_pointSub_app_iff φ hφ hcell _).2 z.1.2)
          (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight S)) a c ∧
        Local.IsLocal e ∧ a ≫ e = Sub.homOfLE h.le ∧ c ≫ e = Sub.lift φ W hφ :=
  Sub.exists_attached_cell h.le h.mem_of_simplicial φ hφ
    (fun z ↦ h.mem_pointSub_app_iff φ hφ hcell z) fun d ↦
      Sub.isWeakEquivalence_newPartMap_of_slots h.mem_of_simplicial
        (slotMap (h.isSiteMarking d)) φ hφ (fun z ↦ h.mem_pointSub_app_iff φ hφ hcell z)
        (fun _ z hz ↦ h.slotMap_app φ z hz) (hleg d)

omit φ hφ hcell in
/-- **A step from families at the cell.** Let families at the cell be in the larger class and none
of them old, and let `X` describe at each index the new families of each slot.  If at each slot
their images correspond by a weak equivalence to that subcomplex, the step attaches their cell. -/
theorem exists_attached_cellMap (x : S ⟶ (fieldBord D).obj (Index.mk 1 unitIndex))
    (hx : ∀ (l : SimplexCategoryᵒᵖ) (s : S.obj l), W.Mem (x.app l s))
    (hxnew : ∀ (l : SimplexCategoryᵒᵖ) (s : S.obj l), ¬ (Tower.pointSub hG₀).Mem (x.app l s))
    (X : ∀ d, Sub.OffPart (part (boundary 1 unitIndex)) d → ((fieldBord D).obj d).Subcomplex)
    (hX : ∀ {d : Index 2} {L : SimplexCategoryᵒᵖ}
      (t : Sub.OffPart (part (boundary 1 unitIndex)) d) (z : ((fieldBord D).obj d).obj L),
      z ∈ (X d t).obj L ↔
        W.Mem z ∧ ∃ p : (family z).total, IsNewPoint G₀ L z p.1 ∧ slotAt z p = t.1)
    (hleg : ∀ (d : Index 2) (t : Sub.OffPart (part (boundary 1 unitIndex)) d)
      (j : S ⟶ (X d t : SSet.{0})), j ≫ (X d t).ι = x ≫ (fieldBord D).map t.1 →
        Canon.IsWeakEquivalence j) :
    ∃ (hφ : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
        (z : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj l),
          W.Mem (((Local.cellMap x).app d).app l z))
      (hB : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
        (z : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj l),
          (part (boundary 1 unitIndex)).Mem z.1 →
            (Tower.pointSub hG₀).Mem (((Local.cellMap x).app d).app l z))
      (P : Local.Diagram 2) (a : (Tower.pointSub hG₀).toDiagram ⟶ P)
      (c : corep (Index.mk 1 unitIndex) ⋙ tensorRight S ⟶ P) (e : P ⟶ W.toDiagram),
      IsPushout
          (Sub.lift (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight S) ≫
              Local.cellMap x) (Tower.pointSub hG₀) fun z ↦ hB _ z.1.2)
          (Functor.whiskerRight (part (boundary 1 unitIndex)).ι (tensorRight S)) a c ∧
        Local.IsLocal e ∧ a ≫ e = Sub.homOfLE h.le ∧ c ≫ e = Sub.lift (Local.cellMap x) W hφ := by
  have hφ : ∀ {d : Index 2} {l : SimplexCategoryᵒᵖ}
      (z : ((corep (Index.mk 1 unitIndex) ⋙ tensorRight S).obj d).obj l),
        W.Mem (((Local.cellMap x).app d).app l z) := fun {_ _} z ↦ W.mem_app z.1 (hx _ z.2)
  have hcell : ∀ (l : SimplexCategoryᵒᵖ) (s : S.obj l), ¬ (Tower.pointSub hG₀).Mem
      (((Local.cellMap x).app _).app l (𝟙 (Index.mk 1 unitIndex), s)) := fun l s ↦ by
    rw [Local.cellMap_app_id]
    exact hxnew l s
  refine ⟨hφ, fun z hz ↦ (h.mem_pointSub_app_iff _ hφ hcell z).2 hz,
    h.exists_attached (Local.cellMap x) hφ hcell fun d t ↦ ?_⟩
  let Y := Sub.slotPart h.mem_of_simplicial (slotMap (h.isSiteMarking d)) t
  let e : (Y : SSet.{0}) ⟶ (X d t : SSet.{0}) :=
    SSet.Subcomplex.lift (Y.ι ≫ (Sub.newPart (W := W) h.mem_of_simplicial d).ι) (by
      rintro l _ ⟨z, rfl⟩
      exact (hX t _).2 ⟨z.1.2.1, (h.mem_slotPart_iff t z.1).1 z.2⟩)
  have : IsIso e := by
    have : ∀ l, IsIso (e.app l) := fun l ↦ (isIso_iff_bijective _).2
      ⟨fun a b hab ↦ Subtype.ext (Subtype.ext (congrArg (fun z ↦ z.1) hab :)), fun z ↦ by
        obtain ⟨hW, p, hp, hpt⟩ := (hX t z.1).1 z.2
        have hz : z.1 ∈ (Sub.newPart (W := W) h.mem_of_simplicial d).obj l :=
          ⟨hW, fun hold ↦ (mem_pointSub_iff hG₀ z.1).1 hold _ hp⟩
        exact ⟨⟨⟨z.1, hz⟩, (h.mem_slotPart_iff t ⟨z.1, hz⟩).2 ⟨p, hp, hpt⟩⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have hkey : Canon.IsWeakEquivalence (h.leg (Local.cellMap x) hφ hcell t ≫ e) :=
    hleg d t _ (by ext l s; rfl)
  have := hkey.comp (Canon.IsWeakEquivalence.of_isIso (inv e))
  rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at this

end IsCentredStep

end CobordismLow.Sites
