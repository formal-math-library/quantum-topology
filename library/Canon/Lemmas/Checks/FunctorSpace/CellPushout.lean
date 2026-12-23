import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.Checks.FunctorSpace.DirectionSpace
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NFold

/-!
# Walking cells are glued from cells of fewer directions

A cell of the walking cell of a multi-index `k` is a morphism `f` to the first entry of `k` with a
cell of the walking cell of the other entries, where the latter is forgotten when `f` is constant.
So walking cells are pushouts, naturally in `k`, and so are their products with a diagram `F`.

## Main results

* `Checks.FunctorSpace.isPushout_cells`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

universe u

namespace Checks.FunctorSpace

open HigherCat HigherCat.NUpleSimplicialSpace

variable {n : ℕ}

/-- Morphisms of multi-indices with the same class are equal or related. -/
theorem eq_or_cellRel {l k : Fin n → SimplexCategory} {f g : l ⟶ k}
    (h : Quot.mk CellRel f = Quot.mk CellRel g) : f = g ∨ CellRel f g := by
  have e : Equivalence fun f g : l ⟶ k => f = g ∨ CellRel f g := by
    refine ⟨fun f => Or.inl rfl, ?_, ?_⟩
    · rintro f g (rfl | ⟨i, hi, c, hc⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨i, fun j hj => (hi j hj).symm, c, (hi i le_rfl).symm.trans hc⟩
    · rintro f g h (rfl | ⟨i, hi, c, hc⟩) (rfl | ⟨j, hj, d, hd⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨j, hj, d, hd⟩
      · exact Or.inr ⟨i, hi, c, hc⟩
      · rcases le_total i j with hij | hij
        · exact Or.inr ⟨i, fun m hm => (hi m hm).trans (hj m (hm.trans hij)), c, hc⟩
        · exact Or.inr ⟨j, fun m hm => (hi m (hm.trans hij)).trans (hj m hm), d,
            (hi j hij).trans hd⟩
  exact e.eqvGen_iff.1 (Relation.EqvGen.mono (fun _ _ => Or.inr) _ _ (Quot.eqvGen_exact h))

variable {l k : Fin (n + 1) → SimplexCategory}

/-- A morphism of multi-indices from its first component and the others. -/
def consHom (f : l 0 ⟶ k 0) (g : Fin.tail l ⟶ Fin.tail k) : l ⟶ k := Fin.cases f g

/-- A morphism to the first entry with a cell of the other entries. -/
def consCell (f : l 0 ⟶ k 0) (c : Quot (CellRel (l := Fin.tail l) (k := Fin.tail k))) :
    Quot (CellRel (l := l) (k := k)) :=
  Quot.map (consHom f) (by
    rintro g g' ⟨i, hi, h⟩
    exact ⟨i.succ, Fin.cases (fun _ => rfl) fun j hj => hi j (Fin.succ_le_succ_iff.1 hj), h⟩) c

/-- Every cell comes from a morphism to the first entry and a cell of the other entries. -/
theorem exists_consCell (x : Quot (CellRel (l := l) (k := k))) : ∃ f c, consCell f c = x := by
  obtain ⟨f, rfl⟩ := Quot.exists_rep x
  exact ⟨f 0, Quot.mk _ fun j => f j.succ,
    congrArg (Quot.mk _) (funext (Fin.cases rfl fun _ => rfl))⟩

/-- Over a vertex of the first entry there is one cell. -/
theorem consCell_const (a : Fin ((k 0).len + 1))
    (c d : Quot (CellRel (l := Fin.tail l) (k := Fin.tail k))) :
    consCell ((l 0).const (k 0) a) c = consCell ((l 0).const (k 0) a) d := by
  obtain ⟨f, rfl⟩ := Quot.exists_rep c
  obtain ⟨g, rfl⟩ := Quot.exists_rep d
  exact Quot.sound ⟨0, fun j hj => by obtain rfl := Fin.le_zero_iff.1 hj; rfl, a, rfl⟩

/-- Cells are equal only when the pairs are or when they lie over the same vertex. -/
theorem eq_of_consCell_eq {f g : l 0 ⟶ k 0}
    {c d : Quot (CellRel (l := Fin.tail l) (k := Fin.tail k))} (h : consCell f c = consCell g d) :
    f = g ∧ (c = d ∨ ∃ a, f = (l 0).const (k 0) a) := by
  obtain ⟨c, rfl⟩ := Quot.exists_rep c
  obtain ⟨d, rfl⟩ := Quot.exists_rep d
  obtain h | ⟨i, hi, a, ha⟩ := eq_or_cellRel h
  · exact ⟨congrFun h 0, Or.inl (congrArg (Quot.mk _) (funext fun j => congrFun h j.succ))⟩
  · refine ⟨hi 0 (Fin.zero_le i), ?_⟩
    induction i using Fin.cases with
    | zero => exact Or.inr ⟨a, ha⟩
    | succ i =>
      exact Or.inl (Quot.sound ⟨i, fun j hj => hi j.succ (Fin.succ_le_succ_iff.2 hj), a, ha⟩)

section Diagrams

open FurtherTheory.FusionLoops.HigherCat (dropFirstIndex)

variable {D : Type} [SmallCategory D]

/-- The morphisms from the values of `p` to a simplex. -/
def simplexMaps (p : D ⥤ SimplexCategoryᵒᵖ) : SimplexCategory ⥤ D ⥤ SSet.{u} where
  obj a := p ⋙ corepresented.{u} (op a) ⋙ discrete
  map f := Functor.whiskerLeft p (Functor.whiskerRight (corepresented.map f.op) discrete)
  map_id a := by
    rw [op_id, corepresented.map_id, Functor.whiskerRight_id', Functor.whiskerLeft_id']
  map_comp f g := by
    rw [op_comp, corepresented.map_comp, Functor.whiskerRight_comp, Functor.whiskerLeft_comp]

/-- The walking cells read along `P`. -/
def walkingCells {n : ℕ} (P : D ⥤ (Fin n → SimplexCategory)ᵒᵖ) :
    (Fin n → SimplexCategory) ⥤ D ⥤ SSet.{u} :=
  cell n ⋙ (Functor.whiskeringLeft _ _ _).obj P

variable (P : D ⥤ (Fin (n + 1) → SimplexCategory)ᵒᵖ) (F : D ⥤ SSet.{u})

/-- The first entry. -/
abbrev firstEntry (n : ℕ) : (Fin (n + 1) → SimplexCategory) ⥤ SimplexCategory :=
  Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) 0

/-- The products of `F` with the vertices of the first entry. -/
abbrev vertexSources : (Fin (n + 1) → SimplexCategory) ⥤ D ⥤ SSet.{u} :=
  firstEntry n ⋙ simplexMaps ((Functor.const D).obj (op ⦋0⦌)) ⋙ tensorLeft F

/-- The products of `F` with the morphisms from the values of `p` to the first entry and with the
walking cells of the other entries. -/
abbrev pairSources (p : D ⥤ SimplexCategoryᵒᵖ) : (Fin (n + 1) → SimplexCategory) ⥤ D ⥤ SSet.{u} :=
  (firstEntry n ⋙ simplexMaps p ⋙ tensorLeft F) ⊗
    (dropFirstIndex ⋙ walkingCells (P ⋙ dropFirstIndex.op))

/-- The morphism to a point has a section. -/
instance isSplitEpi_const (a : SimplexCategory) : IsSplitEpi (a.const ⦋0⦌ 0) :=
  ⟨⟨⟨⦋0⦌.const a 0, Subsingleton.elim _ _⟩⟩⟩

/-- The morphisms to a point. -/
def toPoint : (Functor.const D).obj (op ⦋0⦌) ⟶ P ⋙ (firstEntry n).op where
  app d := (SimplexCategory.const _ _ 0).op

/-- The vertices of the first entry as constant morphisms. -/
def constantPairs : pairSources P F ((Functor.const D).obj (op ⦋0⦌)) ⟶
    pairSources P F (P ⋙ (firstEntry n).op) where
  app k := (F ◁ Functor.whiskerRight (toPoint P) (corepresented (op (k 0)) ⋙ discrete)) ▷ _

/-- Different vertices are different constant morphisms. -/
theorem mono_constantPairs (k : Fin (n + 1) → SimplexCategory) (d : D) :
    Mono (((constantPairs P F).app k).app d) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun q => (mono_iff_injective _).2 ?_
  rintro ⟨⟨x, ⟨v⟩⟩, c⟩ ⟨⟨y, ⟨w⟩⟩, e⟩ h
  obtain ⟨h, h'⟩ := Prod.ext_iff.1 h
  obtain ⟨h, hv⟩ := Prod.ext_iff.1 h
  exact Prod.ext (Prod.ext h (ULift.ext _ _
    ((cancel_mono (SimplexCategory.const _ ⦋0⦌ 0).op).1 (ULift.up.inj hv)))) h'

/-- The cell of a morphism to the first entry and a cell of the others. -/
def pairCells : pairSources P F (P ⋙ (firstEntry n).op) ⟶ walkingCells P ⋙ tensorLeft F where
  app k :=
    { app := fun d =>
        { app := fun _ => ↾fun x =>
            (x.1.1, ULift.up (consCell (l := (P.obj d).unop) x.1.2.down.unop x.2.down))
          naturality := fun _ _ _ => rfl }
      naturality := fun d d' g => by
        refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ ?_
        rintro ⟨⟨x, ⟨f⟩⟩, ⟨⟨c⟩⟩⟩
        exact Prod.ext rfl (ULift.ext _ _ (congrArg (Quot.mk _)
          (funext (Fin.cases rfl fun _ => rfl)))) }
  naturality k k' g := by
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨⟨x, ⟨f⟩⟩, ⟨⟨c⟩⟩⟩
    exact Prod.ext rfl (ULift.ext _ _ (congrArg (Quot.mk _) (funext (Fin.cases rfl fun _ => rfl))))

/-- The cell over a vertex of the first entry. -/
def vertexCells : vertexSources F ⟶ walkingCells P ⋙ tensorLeft F where
  app k :=
    { app := fun d =>
        { app := fun _ => ↾fun x => (x.1, ULift.up (consCell (l := (P.obj d).unop)
            (SimplexCategory.const _ ⦋0⦌ 0 ≫ x.2.down.unop)
            (Quot.mk _ fun _ => SimplexCategory.const _ _ 0)))
          naturality := fun _ _ _ => rfl }
      naturality := fun d d' g => by
        refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ ?_
        rintro ⟨x, ⟨v⟩⟩
        exact Prod.ext rfl (ULift.ext _ _ (congrArg (Quot.mk _)
          (funext (Fin.cases rfl fun _ => rfl)))) }
  naturality k k' g := by
    refine NatTrans.ext (funext fun d => SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ ?_)
    rintro ⟨x, ⟨v⟩⟩
    refine Prod.ext rfl (ULift.ext _ _ ?_)
    exact (consCell_const (l := (P.obj d).unop) (k := k') ((g 0).toOrderHom (v.unop.toOrderHom 0))
      (Quot.mk _ fun _ => SimplexCategory.const _ _ 0)
        (Quot.mk _ fun j => SimplexCategory.const _ _ 0 ≫ g j.succ)).trans
          (congrArg (Quot.mk _) (funext (Fin.cases rfl fun _ => rfl)))

/-- **Gluing of walking cells.** A walking cell is the pushout of the vertices of the first entry
and the pairs of a morphism to the first entry and a cell of the others. -/
theorem isPushout_cells (k : Fin (n + 1) → SimplexCategory) :
    IsPushout ((constantPairs P F).app k) (fst ((vertexSources F).obj k) _) ((pairCells P F).app k)
      ((vertexCells P F).app k) := by
  refine .of_forall_isPushout_app fun d => .of_forall_isPushout_app fun q => ?_
  have : Mono (((vertexCells P F).app k).app d |>.app q) := by
    rw [mono_iff_injective]
    rintro ⟨x, ⟨v⟩⟩ ⟨y, ⟨w⟩⟩ h
    obtain ⟨h, h'⟩ := Prod.ext_iff.1 h
    exact Prod.ext h (ULift.ext _ _ (Quiver.Hom.unop_inj
      ((cancel_epi _).1 (eq_of_consCell_eq (ULift.up.inj h')).1)))
  refine (Limits.Types.isPushout_of_isPullback_of_mono'
    (Limits.Types.isPullback_iff _ _ _ _ |>.2 ⟨?_, ?_, ?_⟩) ?_ ?_).flip
  · refine ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨⟨x, ⟨v⟩⟩, ⟨c⟩⟩
    exact Prod.ext rfl (ULift.ext _ _ (consCell_const (l := (P.obj d).unop) (v.unop.toOrderHom 0)
      (Quot.mk _ fun _ => SimplexCategory.const _ _ 0) c))
  · rintro ⟨⟨x, ⟨v⟩⟩, ⟨c⟩⟩ ⟨⟨y, ⟨w⟩⟩, ⟨d⟩⟩ ⟨h, h'⟩
    exact Prod.ext h (Prod.ext_iff.1 h').2
  · rintro ⟨x, ⟨v⟩⟩ ⟨⟨y, ⟨f⟩⟩, ⟨c⟩⟩ h
    obtain ⟨h, h'⟩ := Prod.ext_iff.1 h
    obtain rfl : x = y := h
    obtain rfl : v ≫ (SimplexCategory.const _ _ 0).op = f :=
      congrArg Quiver.Hom.op (eq_of_consCell_eq (ULift.up.inj h')).1
    exact ⟨⟨⟨x, ⟨v⟩⟩, ⟨c⟩⟩, rfl, rfl⟩
  · refine Set.eq_univ_of_forall ?_
    rintro ⟨x, ⟨c⟩⟩
    obtain ⟨f, c, rfl⟩ := exists_consCell c
    exact Or.inr ⟨⟨⟨x, ⟨f.op⟩⟩, ⟨c⟩⟩, rfl⟩
  · rintro ⟨⟨x, ⟨f⟩⟩, ⟨c⟩⟩ ⟨⟨y, ⟨g⟩⟩, ⟨d⟩⟩ hf - h
    obtain ⟨h, h'⟩ := Prod.ext_iff.1 h
    obtain rfl : x = y := h
    obtain ⟨h, rfl | ⟨a, ha⟩⟩ := eq_of_consCell_eq (ULift.up.inj h')
    · obtain rfl : f = g := congrArg Quiver.Hom.op h
      rfl
    · obtain rfl : f = (SimplexCategory.const _ _ a).op := congrArg Quiver.Hom.op ha
      exact (hf ⟨⟨⟨x, ⟨(SimplexCategory.const _ _ a).op⟩⟩, ⟨c⟩⟩, rfl⟩).elim

end Diagrams

end Checks.FunctorSpace
