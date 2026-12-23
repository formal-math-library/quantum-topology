/-
Limit cones on the algebra colours and the module colour under a split family.
-/
import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.Lemmas.InfinityCat.CommutativeModules.PureExtension
import Canon.Lemmas.InfinityCat.FinalOverZero
import Canon.Lemmas.InfinityCat.SectionKan.LowCones
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Actions.BaseUnder

/-!
# Relative products at split families

The indices of the cells of a split family, the algebra colours and each module point, form an
inert partition.  So over a symmetric monoidal infinity-category a cone on the algebra colours and
the module colour under the family whose legs at the cells are coCartesian is a limit cone, and
every diagram on them has one.

See more: Lurie, *Higher algebra*, Remark 2.1.2.19 and 3.1.3.

## Main results

* `FieldTheoryResults.DefectTriple.NonAbsorbing.existsUnique_cellIndex`: the partition.
* `NonAbsorbing.isColimitOver_base`, `NonAbsorbing.exists_baseCone`: the cones.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat InfinityCat.KanExtension
open InfinityCat.Reflective

noncomputable section

namespace FieldTheoryResults.DefectTriple.NonAbsorbing

open SplitFamily

variable (X : NonAbsorbing.{u})

/-- The map of indices of the `c`th cell. -/
abbrev cellIndex (c : CellAt X) :
    FinPtd.of.{u} X.obj.obj.card ⟶ index.obj (cell X c).left.obj.unop :=
  index.map (cell X c).hom.unop

/-- The index maps of the cells are inert. -/
theorem isInert_cellIndex (c : CellAt X) : FinPtd.IsInert (cellIndex X c) := by
  rcases c with ⟨_ | i, _⟩
  · intro (t : Fin (Fintype.card (AlgebraPoint X.obj)))
    refine ⟨member X.obj ((Fintype.equivFin (AlgebraPoint X.obj)).symm t).1, ?_, fun a ha => ?_⟩
    · change dropMap X.obj ((member X.obj).symm (member X.obj _)) = some t
      rw [Equiv.symm_apply_apply]
      exact (dropMap_eq_some X.obj _ t).2 rfl
    · have h : dropMap X.obj ((member X.obj).symm a) = some t := ha
      rw [(dropMap_eq_some X.obj _ t).1 h, Equiv.apply_symm_apply]
  · intro (t : Fin 1)
    refine ⟨member X.obj i.1, (if_pos rfl).trans
      (congrArg some (Subsingleton.elim (α := Fin 1) _ _)), fun a ha => ?_⟩
    by_contra h
    exact Option.some_ne_none t (ha.symm.trans (if_neg h))

/-- **The cells form an inert partition**: every member is kept by exactly one of them. -/
theorem existsUnique_cellIndex (j : Fin X.obj.obj.card) :
    ∃! c : CellAt X, cellIndex X c j ≠ none := by
  obtain ⟨i, rfl⟩ := (member X.obj).surjective j
  have hd : ∀ h : none = none → Nonempty (AlgebraPoint X.obj),
      cellIndex X ⟨none, h⟩ (member X.obj i) ≠ none ↔ i ∉ X.obj.obj.points.2 := fun h => by
    change dropMap X.obj ((member X.obj).symm (member X.obj i)) ≠ none ↔ _
    rw [Equiv.symm_apply_apply, dropMap]
    split <;> simp_all
  have hm : ∀ (k : ModuleAt X) h,
      cellIndex X ⟨some k, h⟩ (member X.obj i) ≠ none ↔ i = k.1 := fun k h => by
    change (if member X.obj i = member X.obj k.1 then some (0 : Fin 1) else none) ≠ none ↔ _
    simp only [(member X.obj).apply_eq_iff_eq]
    split <;> simp_all
  by_cases hi : i ∈ X.obj.obj.points.2
  · refine ⟨⟨some ⟨i, hi⟩, nofun⟩, (hm _ _).2 rfl, ?_⟩
    rintro ⟨_ | k, hk⟩ h
    · exact absurd hi ((hd hk).1 h)
    · exact Subtype.ext (congrArg some (Subtype.ext ((hm k hk).1 h).symm))
  · refine ⟨⟨none, fun _ => ⟨⟨i, hi⟩⟩⟩, (hd _).2 hi, ?_⟩
    rintro ⟨_ | k, hk⟩ h
    · rfl
    · exact absurd (((hm k hk).1 h).symm ▸ k.2) hi

/-- The base of the cones at `X`. -/
abbrev coneBase : nerve (Join (Below IsBaseOp (op X)) (Fin 1)) ⟶ NFin.{u}.op :=
  nerveMap (outsideCone IsBaseOp (op X)) ≫ dual (𝟭 _) (nerveMap index)

/-- The cells among the pieces. -/
abbrev CellPiece : Type u :=
  ObjectProperty.FullSubcategory fun e : (IsPiece X).FullSubcategory => IsCell X e.obj

/-- The cone on the cells in the cone of all the objects. -/
abbrev cellCone : Join (CellPiece X) (Fin 1) ⥤ Join (Below IsBaseOp (op X)) (Fin 1) :=
  JoinChains.part 0 (fun e : (IsPiece X).FullSubcategory => IsCell X e.obj) ⋙
    inclFull (IsPiece X) 0

variable {X}

/-- The cell of a piece. -/
def pieceCell (c : CellPiece X) : CellAt X := c.property.choose

/-- A piece is its cell. -/
theorem cell_pieceCell (c : CellPiece X) : c.obj.obj = cell X (pieceCell c) :=
  c.property.choose_spec

/-- The pieces that are cells form a discrete category. -/
theorem isDiscrete_cellPiece : IsDiscrete (CellPiece X) where
  subsingleton c c' := ⟨fun k k' => ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (by
    have h : ∀ e e', e = cell X (pieceCell c) → e' = cell X (pieceCell c') →
        ∀ l l' : e ⟶ e', l = l' := fun e e' he he' => by
      subst he he'
      exact fun l l' => (cell_hom l').2 l
    exact h _ _ (cell_pieceCell c) (cell_pieceCell c') k.hom.hom k'.hom.hom))⟩
  eq_of_hom {c c'} k := by
    have h : ∀ e e', e = cell X (pieceCell c) → e' = cell X (pieceCell c') →
        (e ⟶ e') → e = e' := fun e e' he he' l => by
      subst he he'
      exact congrArg (cell X) (cell_hom l).1
    exact ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext
      (h _ _ (cell_pieceCell c) (cell_pieceCell c') k.hom.hom))

/-- The pieces that are cells are the cells. -/
theorem bijective_pieceCell : Function.Bijective (pieceCell (X := X)) := by
  refine ⟨fun c c' h => ?_, fun c => ⟨⟨⟨cell X c, Or.inr ⟨c, rfl⟩⟩, c, rfl⟩, ?_⟩⟩
  · exact ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext
      ((cell_pieceCell c).trans ((congrArg (cell X) h).trans (cell_pieceCell c').symm)))
  · exact cell_injective (cell_pieceCell ⟨⟨cell X c, Or.inr ⟨c, rfl⟩⟩, c, rfl⟩).symm

/-- The number of points of the target of a piece. -/
abbrev pieceCard (c : CellPiece X) : ℕ := c.obj.obj.left.obj.unop.obj.obj.card

/-- The map of indices of a piece. -/
abbrev pieceIndex (c : CellPiece X) : FinPtd.of.{u} X.obj.obj.card ⟶ FinPtd.of (pieceCard c) :=
  index.map c.obj.obj.hom.unop

/-- The pieces that are cells have inert indices. -/
theorem isInert_pieceIndex (c : CellPiece X) : FinPtd.IsInert (pieceIndex c) := by
  have h : ∀ e, e = cell X (pieceCell c) →
      FinPtd.IsInert (index.map e.hom.unop) := fun e he => he ▸ isInert_cellIndex X _
  exact h _ (cell_pieceCell c)

/-- They form a partition. -/
theorem existsUnique_pieceIndex (j : Fin X.obj.obj.card) :
    ∃! c : CellPiece X, pieceIndex c j ≠ none := by
  obtain ⟨i, hi, hu⟩ := existsUnique_cellIndex X j
  have h : ∀ e c, e = cell X c →
      (index.map e.hom.unop j ≠ none ↔ cellIndex X c j ≠ none) := fun e c he => by subst he; rfl
  obtain ⟨c, hc⟩ := bijective_pieceCell.2 i
  exact ⟨c, (h _ _ (cell_pieceCell c)).2 (hc ▸ hi), fun c' hc' =>
    bijective_pieceCell.1 ((hu _ ((h _ _ (cell_pieceCell c')).1 hc')).trans hc.symm)⟩

/-- The base at a leg. -/
theorem coneBase_edge (e : Below IsBaseOp (op X)) :
    opObjEquiv ((coneBase X).app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge e (0 : Fin 1)))) =
      ComposableArrows.mk₁ (index.map e.hom.unop) := by
  refine (InfinityCat.LabelledSemiInert.dual_edge_comp _ _ e).trans ?_
  refine (nerveMap_app_mk₁ index _).trans (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg index.map (congrArg Quiver.Hom.unop (Category.comp_id e.hom))

/-- The base at the apex. -/
theorem coneBase_apex :
    opObjEquiv ((coneBase X).app (op ⦋0⦌) (nerveEquiv.symm (Join.right (0 : Fin 1)))) =
      NFin.pt X.obj.obj.card :=
  ComposableArrows.ext₀ rfl

/-- The base at an object under `X`. -/
theorem coneBase_left (e : Below IsBaseOp (op X)) :
    opObjEquiv ((coneBase X).app (op ⦋0⦌) (nerveEquiv.symm (Join.left e))) =
      nerveEquiv.symm (index.obj e.left.obj.unop) :=
  ComposableArrows.ext₀ rfl

/-- The apex in the cone on the cells. -/
theorem cellCone_apex : (nerveMap (cellCone X)).app (op ⦋0⦌)
    (nerveEquiv.symm (Join.right (0 : Fin 1))) = nerveEquiv.symm (Join.right (0 : Fin 1)) :=
  ComposableArrows.ext₀ rfl

/-- A leg in the cone on the cells. -/
theorem cellCone_edge (c : CellPiece X) :
    (nerveMap (cellCone X)).app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))) =
      ComposableArrows.mk₁ (Join.edge c.obj.obj (0 : Fin 1)) :=
  ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _)

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The cones at the arrow to the empty family are limit cones. -/
theorem isColimitOver_zeroUnder (hq : IsSymmetricMonoidal q)
    (D : nerve (Below IsBaseOp (op X)) ⟶ V.op)
    (hD : D ≫ opFunctor.map q = nerveMap (Join.inclLeft _ (Fin 1)) ≫ coneBase X)
    (e : (IsPiece X).FullSubcategory) (he : ¬ IsCell X e.obj) :
    NerveCone.IsColimitOver (opFunctor.map q)
      (nerveMap (cone (fun e : (IsPiece X).FullSubcategory => IsCell X e.obj)
        (ComposableArrows.mk₀ e)) ≫ nerveMap (ObjectProperty.ι (IsPiece X)) ≫ D) := by
  have he' : e.obj = zeroUnder X := e.property.resolve_right he
  have : IsEmpty (Below (fun e : (IsPiece X).FullSubcategory => IsCell X e.obj)
      ((ComposableArrows.mk₀ e).obj 0)) := ⟨fun a => by
    obtain ⟨c, hc⟩ := a.left.property
    exact (isEmpty_cell_to_zero c).false (eqToHom hc.symm ≫ a.hom.hom ≫ eqToHom he')⟩
  refine NerveCone.isColimitOver_opFunctor_map_of_isEmpty _ (hq.isFinalOver_of_app_eq_zero ?_)
  refine (congrArg opObjEquiv (congrArg (fun φ => φ.app (op ⦋0⦌)
    ((nerveMap (ObjectProperty.ι (IsPiece X))).app _ (nerveEquiv.symm e))) hD)).trans ?_
  refine (coneBase_left e.obj).trans ?_
  rw [he']
  rfl

/-- The legs at the cells are coCartesian. -/
def HasCoCartesianLegs (q : V ⟶ NFin.{u})
    (F : nerve (Join (Below IsBaseOp (op X)) (Fin 1)) ⟶ V.op) : Prop :=
  ∀ c, IsCoCartesianEdge q
    (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge (cell X c) (0 : Fin 1)))))

/-- **A cone with coCartesian legs at the cells is a limit cone.** -/
theorem isColimitOver_base (hq : IsSymmetricMonoidal q)
    (F : nerve (Join (Below IsBaseOp (op X)) (Fin 1)) ⟶ V.op)
    (hF : F ≫ opFunctor.map q = coneBase X) (hleg : HasCoCartesianLegs q F) :
    NerveCone.IsColimitOver (opFunctor.map q) F := by
  have := hq.isCoCartesianFibration.1
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  have := isDiscrete_cellPiece (X := X)
  refine isColimitOver_of_restrict (hasReflections_isPiece X) ?_
  refine isColimitOver_of_restriction
    (P := fun e : (IsPiece X).FullSubcategory => IsCell X e.obj) _ (fun e he => ?_) ?_
  · exact isColimitOver_zeroUnder hq (nerveMap (Join.inclLeft _ (Fin 1)) ≫ F)
      (by rw [Category.assoc, hF]) e he
  · refine NerveCone.isColimitOver_opFunctor_map_of_partition (hp := hq)
      (k := pieceCard) (α := pieceIndex) isInert_pieceIndex existsUnique_pieceIndex _ ?_
      (fun c => ?_) fun c => ?_
    · refine (congrArg (fun y => q.app _ (opObjEquiv (F.app (op ⦋0⦌) y)))
        (cellCone_apex (X := X))).trans ?_
      exact (congrArg (fun φ => opObjEquiv (φ.app (op ⦋0⦌)
        (nerveEquiv.symm (Join.right (0 : Fin 1))))) hF).trans coneBase_apex
    · refine (congrArg (fun y => q.app _ (opObjEquiv (F.app (op ⦋1⦌) y)))
        (cellCone_edge c)).trans ?_
      exact (congrArg (fun φ => opObjEquiv (φ.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Join.edge c.obj.obj (0 : Fin 1))))) hF).trans
        (coneBase_edge c.obj.obj)
    · refine (congrArg (fun y => IsCoCartesianEdge q (opObjEquiv (F.app (op ⦋1⦌) y)))
        (cellCone_edge c)).mpr ?_
      rw [cell_pieceCell c]
      exact hleg _

/-- **Every diagram on the algebra colours and the module colour under `X` has a limit cone with
coCartesian legs at the cells.** -/
theorem exists_baseCone (hq : IsSymmetricMonoidal q)
    (D : nerve (Below IsBaseOp (op X)) ⟶ V.op)
    (hD : D ≫ opFunctor.map q = nerveMap (Join.inclLeft _ (Fin 1)) ≫ coneBase X) :
    ∃ F, nerveMap (Join.inclLeft _ (Fin 1)) ≫ F = D ∧ F ≫ opFunctor.map q = coneBase X ∧
      NerveCone.IsColimitOver (opFunctor.map q) F ∧ HasCoCartesianLegs q F := by
  have := hq.isCoCartesianFibration.1
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  have := isDiscrete_cellPiece (X := X)
  let y : CellPiece X → V _⦋0⦌ := fun c =>
    opObjEquiv (D.app (op ⦋0⦌) (nerveEquiv.symm c.obj.obj))
  have hy : ∀ c, q.app _ (y c) = NFin.pt (pieceCard c) := fun c =>
    (congrArg (fun φ => opObjEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm c.obj.obj))) hD).trans
      ((coneBase_left c.obj.obj).trans (ComposableArrows.ext₀ rfl))
  obtain ⟨x, hx, he⟩ := exists_coCartesian_edges_of_partition (hp := hq)
    (k := pieceCard) (α := pieceIndex) isInert_pieceIndex existsUnique_pieceIndex y hy
  choose e hec heq using he
  obtain ⟨F₀, hF₀x, hF₀e⟩ := NerveCone.exists_of_edges fun c => opEdge (e c)
  have hF₀p : F₀ ≫ opFunctor.map q = nerveMap (cellCone X) ≫ coneBase X := by
    refine NerveCone.hom_ext_of_edges (opObjEquiv.injective ?_) fun c => opObjEquiv.injective ?_
    · refine ((congrArg (fun a => q.app (op ⦋0⦌) (opObjEquiv a)) hF₀x).trans hx).trans ?_
      refine Eq.trans ?_ (congrArg (fun a => opObjEquiv ((coneBase X).app (op ⦋0⦌) a))
        (cellCone_apex (X := X))).symm
      exact coneBase_apex.symm
    · refine ((congrArg (fun a => q.app (op ⦋1⦌) (opObjEquiv a)) (hF₀e c)).trans (heq c)).trans ?_
      refine Eq.trans ?_ (congrArg (fun a => opObjEquiv ((coneBase X).app (op ⦋1⦌) a))
        (cellCone_edge c)).symm
      exact (coneBase_edge c.obj.obj).symm
  have hF₀D : nerveMap (Join.inclLeft (CellPiece X) (Fin 1)) ≫ F₀ =
      nerveMap (ObjectProperty.ι _) ≫ nerveMap (ObjectProperty.ι _) ≫ D := by
    refine NerveCone.hom_ext_of_isDiscrete fun c => ?_
    refine Eq.trans ?_ ((opEdge (e c)).src_eq.trans (opObjEquiv.symm_apply_apply _))
    refine Eq.trans ?_ (congrArg (V.op.δ 1) (hF₀e c))
    refine Eq.trans (congrArg (F₀.app (op ⦋0⦌)) ?_) (δ_naturality_apply F₀ 1 _)
    exact ComposableArrows.ext₀ rfl
  have hF₀c : ∀ c, IsCoCartesianEdge q
      (opObjEquiv (F₀.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))))) := fun c =>
    (congrArg (fun a => IsCoCartesianEdge q (opObjEquiv a)) (hF₀e c)).mpr (hec c)
  have hF₀ : NerveCone.IsColimitOver (opFunctor.map q) F₀ :=
    NerveCone.isColimitOver_opFunctor_map_of_partition (hp := hq)
      (k := pieceCard) (α := pieceIndex) isInert_pieceIndex existsUnique_pieceIndex _
      ((congrArg (fun a => q.app (op ⦋0⦌) (opObjEquiv a)) hF₀x).trans hx)
      (fun c => (congrArg (fun a => q.app (op ⦋1⦌) (opObjEquiv a)) (hF₀e c)).trans (heq c)) hF₀c
  obtain ⟨F₁, hF₁D, hF₁i, hF₁p, hF₁⟩ := KanExtension.exists_cone_extension
    (P := fun e : (IsPiece X).FullSubcategory => IsCell X e.obj) (q := opFunctor.map q)
    (nerveMap (ObjectProperty.ι (IsPiece X)) ≫ D) F₀
    (nerveMap (inclFull (IsPiece X) 0) ≫ coneBase X) hF₀D
    (by rw [Category.assoc, hD]; rfl) hF₀p fun e he => isColimitOver_zeroUnder hq D hD e he
  obtain ⟨F, hFi, hFD, hFp, hF⟩ := exists_isColimitOver_extension (p := opFunctor.map q)
    (hasReflections_isPiece X) F₁ D (coneBase X) hF₁p hD hF₁D.symm (hF₁ hF₀)
  refine ⟨F, hFD, hFp, hF, fun i => ?_⟩
  obtain ⟨c, rfl⟩ := bijective_pieceCell.2 i
  rw [← cell_pieceCell c]
  have hc : nerveMap (cellCone X) ≫ F = F₀ := by
    rw [← hF₁i, ← hFi]
    rfl
  refine (congrArg (fun a => IsCoCartesianEdge q (opObjEquiv (F.app (op ⦋1⦌) a)))
    (cellCone_edge c)).mp ?_
  exact (congrArg (fun φ => IsCoCartesianEdge q (opObjEquiv
    (φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1)))))) hc).mpr (hF₀c c)

end FieldTheoryResults.DefectTriple.NonAbsorbing

end
