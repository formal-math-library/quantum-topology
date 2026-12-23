/-
The shifted cells of all elements of the undercategory, with exact rows.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Base
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.UniversalLift
import Canon.FusionFieldTheory.Proofs.Extension.RowCells
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# Universal boundaries

The replacement of the undercategory of a target has rows: those of its projection to the base,
which on the first rows are exactly the cells over them. Hence its shifted cells move, keeping the
first column, to cells with outer faces exactly these rows, so that one choice of boundaries
serves all diagrams of curves over the undercategory. The paths of this move are chosen constant
on the cells with constant paths over rows, so there the boundaries are these cells themselves,
moved with rows at the outer faces throughout.

## Main definitions

* `FusionFieldTheory.CircleValue.IsJoinedOverRows`: families joined with rows at the outer faces.
* `FusionFieldTheory.CircleValue.IsJoinedStill`: families joined over rows constant in time.
* `FusionFieldTheory.CircleValue.constantPathCells`: cells of the décalage with constant paths.

## Main results

* `FusionFieldTheory.CircleValue.exists_homotopy_extend`, `exists_homotopy_rel`: homotopies
  extending along, relative to, a trivial cofibration.
* `FusionFieldTheory.CircleValue.exists_baseRows`: the rows of the replacement of the base.
* `FusionFieldTheory.CircleValue.exists_exactCells`: shifted cells with exact collapsed rows.
* `FusionFieldTheory.CircleValue.exists_universalBoundary`: **the universal boundaries.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  CobordismLow
open scoped SSet.modelCategoryQuillen
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels rowLevels colLevels cellsAt cellsMap
  decalage decalageLeg unitLeg unitColumn decalageProj proj rowCells constantColumns baseUnit
  rowCollapse shiftTail joinIndex joinRight joinRestrict)

noncomputable section

namespace FusionFieldTheory.CircleValue

/-- **Homotopies extending along a trivial cofibration.** A homotopy on the source of a trivial
cofibration between the restrictions of two maps into an injectively fibrant diagram extends to a
homotopy between them. -/
theorem exists_homotopy_extend {J : Type} [SmallCategory J] {X X' M : J ⥤ SSet.{0}} (i : X ⟶ X')
    [Mono i] (hi : Canon.IsLevelwiseWeakEquivalence i) (hM : Canon.IsInjectivelyFibrant M)
    {a b : X' ⟶ M} (H₀ : X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ M)
    (h₀ : ∀ j, SSet.ι₀ ≫ H₀.app j = (i ≫ a).app j)
    (h₁ : ∀ j, SSet.ι₁ ≫ H₀.app j = (i ≫ b).app j) :
    ∃ K : X' ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ M, (∀ j, SSet.ι₀ ≫ K.app j = a.app j) ∧
      (∀ j, SSet.ι₁ ≫ K.app j = b.app j) ∧
      Functor.whiskerRight i (tensorRight (Δ[1] : SSet.{0})) ≫ K = H₀ := by
  have := Canon.mapSpace.kanComplex (X := X) hM
  have := Canon.mapSpace.fibration_precomp i hM
  have hconst : ∀ (K : SSet.{0}) (Y : J ⥤ SSet.{0}) (t : Y ⟶ M),
      Canon.mapSpace.homEquiv (SSet.const (Canon.mapSpace.ofHom t) : K ⟶ _) =
        Canon.mapSpace.proj Y K ≫ t := fun K Y t ↦ by
    refine NatTrans.ext (funext fun j ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _
      fun y ↦ ?_)
    rfl
  let top := boundaryOneDesc (Canon.mapSpace.ofHom a) (Canon.mapSpace.ofHom b)
  have sq : CommSq top (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι (Canon.mapSpace.precomp i M)
      (Canon.mapSpace.homEquiv.symm H₀) := by
    have hδ : ∀ (t : X ⟶ M) (k : Fin 2), (∀ j, (X.obj j ◁ SSet.stdSimplex.δ k) ≫ H₀.app j =
        fst (X.obj j) (Δ[0] : SSet.{0}) ≫ t.app j) →
          SSet.stdSimplex.δ k ≫ Canon.mapSpace.homEquiv.symm H₀ =
            SSet.const (Canon.mapSpace.ofHom t) := fun t k hk ↦
      Canon.mapSpace.homEquiv.injective ((Canon.mapSpace.homEquiv_comp _ _).trans
        ((congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ H₀)).trans
          ((NatTrans.ext (funext hk)).trans (hconst _ _ t).symm)))
    have e₀ := hδ (i ≫ a) 1 fun j ↦ ((congrArg (· ≫ H₀.app j) (Canon.fst_comp_ι _).1).symm.trans
      (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) (h₀ j))
    have e₁ := hδ (i ≫ b) 0 fun j ↦ ((congrArg (· ≫ H₀.app j) (Canon.fst_comp_ι _).2).symm.trans
      (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) (h₁ j))
    refine ⟨SSet.boundary.hom_ext fun j ↦ ?_⟩
    fin_cases j
    · change SSet.boundary.ι (0 : Fin 2) ≫ top ≫ _ = _
      rw [reassoc_of% boundary_ι_zero_comp_boundaryOneDesc, SSet.boundary.ι_ι_assoc,
        SSet.const_comp, Canon.mapSpace.precomp_ofHom]
      exact e₁.symm
    · change SSet.boundary.ι (1 : Fin 2) ≫ top ≫ _ = _
      rw [reassoc_of% boundary_ι_one_comp_boundaryOneDesc, SSet.boundary.ι_ι_assoc,
        SSet.const_comp, Canon.mapSpace.precomp_ofHom]
      exact e₀.symm
  have := ((Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hi hM).rlp_of_fibration)
    (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  let σ := sq.lift
  have hend : ∀ (t : X' ⟶ M) (k : Fin 2),
      SSet.stdSimplex.δ k ≫ σ = SSet.const (Canon.mapSpace.ofHom t) → ∀ j,
        X'.obj j ◁ SSet.stdSimplex.δ k ≫ (Canon.mapSpace.homEquiv σ).app j =
          fst (X'.obj j) (Δ[0] : SSet.{0}) ≫ t.app j := fun t k hk j ↦
    (congrArg (fun u ↦ NatTrans.app u j) (Canon.mapSpace.homEquiv_comp _ σ)).symm.trans
      (congrArg (fun u ↦ NatTrans.app u j) ((congrArg _ hk).trans (hconst _ _ t)))
  have hσ : ∀ k, SSet.stdSimplex.δ k ≫ σ = SSet.boundary.ι k ≫ top := fun k ↦ by
    rw [← SSet.boundary.ι_ι, Category.assoc, sq.fac_left]
  have hsplit : ∀ j, IsSplitEpi (fst (X'.obj j) (Δ[0] : SSet.{0})) := fun j ↦
    ⟨⟨⟨lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _), lift_fst _ _⟩⟩⟩
  refine ⟨Canon.mapSpace.homEquiv σ, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · have := hsplit j
    refine (cancel_epi (fst (X'.obj j) (Δ[0] : SSet.{0}))).1 ?_
    rw [← Category.assoc, (Canon.fst_comp_ι _).1]
    exact hend a 1 ((hσ 1).trans (boundary_ι_one_comp_boundaryOneDesc _ _)) j
  · have := hsplit j
    refine (cancel_epi (fst (X'.obj j) (Δ[0] : SSet.{0}))).1 ?_
    rw [← Category.assoc, (Canon.fst_comp_ι _).2]
    exact hend b 0 ((hσ 0).trans (boundary_ι_zero_comp_boundaryOneDesc _ _)) j
  · exact (Canon.mapSpace.homEquiv_precomp i σ).symm.trans
      ((congrArg Canon.mapSpace.homEquiv sq.fac_right).trans (Equiv.apply_symm_apply _ _))

/-- **Homotopies relative to a trivial cofibration.** Maps into an injectively fibrant diagram
which agree on the source of a trivial cofibration are joined by a homotopy constant there. -/
theorem exists_homotopy_rel {J : Type} [SmallCategory J] {X X' M : J ⥤ SSet.{0}} (i : X ⟶ X')
    [Mono i] (hi : Canon.IsLevelwiseWeakEquivalence i) (hM : Canon.IsInjectivelyFibrant M)
    {a b : X' ⟶ M} (h : i ≫ a = i ≫ b) :
    ∃ K : X' ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ M, (∀ j, SSet.ι₀ ≫ K.app j = a.app j) ∧
      (∀ j, SSet.ι₁ ≫ K.app j = b.app j) ∧
      Functor.whiskerRight i (tensorRight (Δ[1] : SSet.{0})) ≫ K =
        Canon.mapSpace.proj X Δ[1] ≫ i ≫ a :=
  exists_homotopy_extend i hi hM _
    (fun j ↦ (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (i ≫ a).app j) (SSet.ι₀_fst _)).trans (Category.id_comp _)))
    (fun j ↦ (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (i ≫ a).app j) (SSet.ι₁_fst _)).trans
        ((Category.id_comp _).trans (congrArg (fun t ↦ NatTrans.app t j) h))))

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Two families of shifted cells are joined by a homotopy which keeps the first column and has
rows at the outer faces throughout. -/
def IsJoinedOverRows (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)
    {X : Local.Diagram 1} (A B : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C) : Prop :=
  ∃ (Φ : forgetLast ⋙ X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C)
    (H : joinIndex ⋙ X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ model C),
    (∀ d, SSet.ι₀ ≫ H.app d = A.app d) ∧ (∀ d, SSet.ι₁ ≫ H.app d = B.app d) ∧
      H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
      H ≫ tailRestrict (model C) =
        Functor.whiskerRight joinRight (X ⋙ tensorRight (Δ[1] : SSet.{0})) ≫ Φ

/-- Two families of shifted cells are joined by a homotopy which keeps the first column and has
at the outer faces the rows `φ` throughout. -/
def IsJoinedStill (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌)
    {X : Local.Diagram 1} (φ : forgetLast ⋙ X ⟶ model C)
    (A B : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C) : Prop :=
  ∃ H : joinIndex ⋙ X ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ model C,
    (∀ d, SSet.ι₀ ≫ H.app d = A.app d) ∧ (∀ d, SSet.ι₁ ≫ H.app d = B.app d) ∧
      H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
      H ≫ tailRestrict (model C) =
        Functor.whiskerRight joinRight (X ⋙ tensorRight (Δ[1] : SSet.{0})) ≫
          Canon.mapSpace.proj (forgetLast ⋙ X) Δ[1] ≫ φ

/-- Cells joined over rows which stand still are joined over rows. -/
theorem IsJoinedStill.isJoinedOverRows
    {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌} {X : Local.Diagram 1}
    {φ : forgetLast ⋙ X ⟶ model C} {A B : joinIndex ⋙ X ⟶ onLevels shiftLevels ⋙ model C}
    (h : IsJoinedStill p φ A B) : IsJoinedOverRows p A B :=
  let ⟨H, hH⟩ := h
  ⟨_, H, hH⟩

/-- Cells over rows and the point `p` are, with constant paths, cells of the décalage. -/
def constantPathCells {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
    {X : Local.Diagram 2} {v : X ⟶ cellsAt C shiftLevels} {r : X ⟶ cellsAt C rowLevels}
    (w : v ≫ decalageLeg C =
      lift r (pointFrom X ≫ (Functor.const (Index 2)).map (SSet.const p)) ≫ unitLeg C) :
    X ⟶ Functor.uncurry.obj (decalage C) :=
  hoPullbackFunctor.lift w ≫ (Functor.currying.counitIso.app (hoPullbackFunctor _ _)).inv

variable (C) in
/-- The replacement of the undercategory, as a diagram of curves. -/
abbrev underDiagram : Local.Diagram 1 :=
  Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj (decalage C)))

variable (C) in
/-- The replacement of the base, as a diagram of curves. -/
abbrev baseDiagram : Local.Diagram 1 :=
  Canon.InjectiveReplacement.obj
    (Functor.uncurry.obj (Codiagonal.obj (constantColumns (rowCells C))))

/-- An index of two directions is over the index of its first row. -/
def rowOver : forgetLast ⋙ rowLevel ⟶ 𝟭 (Index 2) where
  app d := (𝟙 d.1, Quiver.Hom.op fun i ↦ match i with
    | 0 => 𝟙 (d.2.unop 0)
    | 1 => SimplexCategory.const (d.2.unop 1) ⦋0⦌ 0)
  naturality d e u := by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
    fin_cases i
    · exact (Category.id_comp (u.2.unop 0)).trans (Category.comp_id (u.2.unop 0)).symm
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))

variable (C) in
/-- The cells over their first rows. -/
abbrev firstRowCells : forgetLast ⋙ Functor.uncurry.obj (rowCells C) ⟶ model C :=
  Functor.whiskerRight rowOver (Functor.uncurry.obj C) ≫ Canon.InjectiveReplacement.unit _

variable (C) in
/-- The rows, in the replacement of the base. -/
abbrev baseRows : Functor.uncurry.obj (rowCells C) ⟶ baseDiagram C :=
  Functor.uncurry.map (baseUnit (rowCells C)) ≫ Canon.InjectiveReplacement.unit _

variable (C) in
/-- The projection to the replacement of the base. -/
abbrev underProj : underDiagram C ⟶ baseDiagram C :=
  Canon.InjectiveReplacement.map (Functor.uncurry.map (proj C))

variable (C) in
/-- The rows embed. -/
theorem mono_baseRows : Mono (baseRows C) := by
  have : ∀ d, Mono ((Functor.uncurry.map (baseUnit (rowCells C))).app d) := fun d ↦ by
    obtain ⟨r, ⟨k⟩⟩ := d
    have e : k = Codiagonal.lineFunctor.obj (k 0) := funext fun i ↦ by fin_cases i; rfl
    rw [e]
    exact CosliceTwo.mono_baseUnit_app (rowCells C) r _
  have := NatTrans.mono_of_mono_app (Functor.uncurry.map (baseUnit (rowCells C)))
  have := Canon.InjectiveReplacement.mono_unit
    (Functor.uncurry.obj (Codiagonal.obj (constantColumns (rowCells C))))
  exact mono_comp _ _

/-- The filled rows, restricted to the rectangles, are the cells over the rows. -/
theorem rowFill_joinRestrict (d : Index 2) :
    (rowFill C).app (joinIndex.obj d) ≫ (joinRestrict C).app d =
      (model C).map (rowLevel.map (joinRight.app d) ≫ rowOver.app d) := by
  change ((model C).map (rowSquare.app _) ≫ (Local.evalModel C _).inv ≫
    Canon.mapSpace.precomp _ (model C)) ≫ (joinRestrict C).app d = _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (Codiagonal.square_joinRestrict d))).trans (((model C).map_comp _ _).symm.trans ?_))
  refine congrArg (model C).map (Prod.ext ?_ (Quiver.Hom.unop_inj ?_))
  · rfl
  · funext i
    fin_cases i
    · exact (Category.comp_id (Codiagonal.inRight _ _)).trans
        (Category.id_comp (Codiagonal.inRight _ _)).symm
    · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦
        Subsingleton.elim (α := Fin 1) _ _))

variable (hC : IsTarget C) (hB : IsSymmetricMonoidal (rowCells C))

include hC hB in
/-- **The rows of the replacement of the base**: on rows they are the cells over them, and its
collapsed cells restricted to the rectangles are joined to these rows, read at the right sides
of the joins, by a homotopy constant on rows. -/
theorem exists_baseRows
    {e' : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj C)) ⟶ model C}
    (he' : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e' =
      Functor.whiskerLeft joinIndex (fromTotal C) ≫ joinRestrict C) :
    ∃ (φ : forgetLast ⋙ baseDiagram C ⟶ model C)
      (K : (joinIndex ⋙ baseDiagram C) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C),
      Functor.whiskerLeft forgetLast (baseRows C) ≫ φ = firstRowCells C ∧
        (∀ d, SSet.ι₀ ≫ K.app d = (Functor.whiskerLeft joinIndex
          (Canon.InjectiveReplacement.map (Functor.uncurry.map
            (Codiagonal.map (collapseCells C)))) ≫ e').app d) ∧
        (∀ d, SSet.ι₁ ≫ K.app d =
          (Functor.whiskerRight joinRight (baseDiagram C) ≫ φ).app d) ∧
        Functor.whiskerRight (Functor.whiskerLeft joinIndex (baseRows C))
            (tensorRight (Δ[1] : SSet.{0})) ≫ K =
          Canon.mapSpace.proj _ Δ[1] ≫
            Functor.whiskerRight joinRight (Functor.uncurry.obj (rowCells C)) ≫
              firstRowCells C := by
  have hM : Canon.IsInjectivelyFibrant (model C) :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hC.kan x
  let R : Local.Diagram 1 := Functor.uncurry.obj (rowCells C)
  let i : R ⟶ baseDiagram C := baseRows C
  have := mono_baseRows C
  have hi : Canon.IsLevelwiseWeakEquivalence i := fun x ↦
    (Bridge.isWeakEquivalence_iff _).2 ((Codiagonal.isWeakEquivalence_baseUnit hB x.1 x.2).comp
      ((Bridge.isWeakEquivalence_iff _).1
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ x)))
  obtain ⟨φ, hφ⟩ := hM (Functor.whiskerLeft forgetLast i) (Canon.mono_whiskerLeft _ inferInstance)
    (fun x ↦ hi (forgetLast.obj x)) (firstRowCells C)
  have : Mono (Functor.whiskerLeft joinIndex i) := Canon.mono_whiskerLeft _ (mono_baseRows C)
  have hl : Functor.whiskerLeft joinIndex i ≫ Functor.whiskerLeft joinIndex
      (Canon.InjectiveReplacement.map (Functor.uncurry.map
        (Codiagonal.map (collapseCells C)))) ≫ e' =
      Functor.whiskerRight joinRight R ≫ firstRowCells C := by
    let ρ : R ⟶ Functor.uncurry.obj (Codiagonal.obj C) :=
      Functor.uncurry.map (baseUnit (rowCells C) ≫ Codiagonal.map (collapseCells C))
    have h : i ≫ Canon.InjectiveReplacement.map (Functor.uncurry.map
        (Codiagonal.map (collapseCells C))) = ρ ≫ Canon.InjectiveReplacement.unit _ := by
      simp only [i, baseRows, ρ, Category.assoc, Canon.InjectiveReplacement.unit_map,
        Functor.map_comp]
    rw [← Category.assoc, ← Functor.whiskerLeft_comp, h, Functor.whiskerLeft_comp, Category.assoc,
      he']
    refine NatTrans.ext (funext fun d ↦ ?_)
    change ρ.app _ ≫ (fromTotal C).app _ ≫ (joinRestrict C).app d =
      R.map (joinRight.app d) ≫ (firstRowCells C).app d
    have hρ : ρ.app (joinIndex.obj d) ≫ (fromTotal C).app (joinIndex.obj d) =
        (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).app
          (rowLevel.obj (joinIndex.obj d)) ≫ (rowFill C).app (joinIndex.obj d) :=
      (congrArg (· ≫ _) (baseUnit_map_collapseCells _)).trans (Category.comp_id _)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hρ).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (rowFill_joinRestrict d)).trans ?_)))
    refine ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).naturality _).symm.trans ?_
    exact (congrArg (· ≫ _) ((Functor.uncurry.obj C).map_comp _ _)).trans (Category.assoc _ _ _)
  obtain ⟨K, hK₀, hK₁, hK⟩ := exists_homotopy_rel (Functor.whiskerLeft joinIndex i)
    (fun x ↦ hi (joinIndex.obj x)) hM
    (b := Functor.whiskerRight joinRight (baseDiagram C) ≫ φ) (hl.trans (by
      rw [← Category.assoc (Functor.whiskerLeft joinIndex i),
        Functor.whiskerLeft_comp_whiskerRight, Category.assoc, hφ]))
  exact ⟨φ, K, hφ, hK₀, hK₁, hK.trans (congrArg (_ ≫ ·) hl)⟩

/-! ### The paths of the homotopy fibre products -/

section Paths

variable {J : Type} [SmallCategory J] {X Y F G H : J ⥤ SSet.{0}} (f : F ⟶ H) (g : G ⟶ H)

/-- The homotopy carried by a levelwise homotopy fibre product. -/
def pathHomotopy : hoPullbackFunctor f g ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ H where
  app j := (β_ _ _).hom ≫ MonoidalClosed.uncurry (hoPullback.path (f.app j) (g.app j))
  naturality j j' φ := by
    refine (BraidedCategory.braiding_naturality_left_assoc _ _ _).trans
      (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (_ ≫ ·) ((MonoidalClosed.uncurry_natural_left _ _).symm.trans
      (Eq.trans ?_ (MonoidalClosed.uncurry_natural_right _ _)))
    refine congrArg MonoidalClosed.uncurry ?_
    exact hoPullback.map_path _ _ _ (f.naturality φ).symm (g.naturality φ).symm

/-- It starts at the first leg. -/
theorem ι₀_pathHomotopy (j : J) :
    SSet.ι₀ ≫ (pathHomotopy f g).app j = (hoPullbackFunctor.fst f g ≫ f).app j := by
  refine Eq.trans ?_ ((pathSpace.comp_ev _ 0).symm.trans (hoPullback.condition₀ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  ext <;> rfl

/-- It ends at the second leg. -/
theorem ι₁_pathHomotopy (j : J) :
    SSet.ι₁ ≫ (pathHomotopy f g).app j = (hoPullbackFunctor.snd f g ≫ g).app j := by
  refine Eq.trans ?_ ((pathSpace.comp_ev _ 1).symm.trans (hoPullback.condition₁ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  ext <;> rfl

/-- It is constant on constant paths. -/
theorem lift_pathHomotopy {a : X ⟶ F} {b : X ⟶ G} (w : a ≫ f = b ≫ g) :
    Functor.whiskerRight (hoPullbackFunctor.lift w) (tensorRight (Δ[1] : SSet.{0})) ≫
        pathHomotopy f g = Canon.mapSpace.proj X Δ[1] ≫ a ≫ f := by
  refine NatTrans.ext (funext fun j ↦ ?_)
  refine (BraidedCategory.braiding_naturality_left_assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((MonoidalClosed.uncurry_natural_left _ _).symm.trans ((congrArg MonoidalClosed.uncurry
      ((hoPullback.lift_path (NatTrans.congr_app w j)).trans (Category.assoc _ _ _).symm)).trans
        ((MonoidalClosed.uncurry_natural_left _ _).trans ((congrArg (_ ≫ ·)
          (MonoidalClosed.uncurry_curry _)).trans (whiskerLeft_snd _ _)))))).trans ?_)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (braiding_hom_snd _ _))

/-- The projection off the interval is natural. -/
theorem whiskerRight_proj (u : X ⟶ Y) :
    Functor.whiskerRight u (tensorRight (Δ[1] : SSet.{0})) ≫ Canon.mapSpace.proj Y Δ[1] =
      Canon.mapSpace.proj X Δ[1] ≫ u :=
  NatTrans.ext (funext fun _ ↦ whiskerRight_fst _ _)

/-- Ends of a homotopy pulled back. -/
theorem ι_whiskerRight_comp (u : X ⟶ Y) (K : Y ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ H) (j : J) :
    SSet.ι₀ ≫ (Functor.whiskerRight u (tensorRight (Δ[1] : SSet.{0})) ≫ K).app j =
        u.app j ≫ SSet.ι₀ ≫ K.app j ∧
      SSet.ι₁ ≫ (Functor.whiskerRight u (tensorRight (Δ[1] : SSet.{0})) ≫ K).app j =
        u.app j ≫ SSet.ι₁ ≫ K.app j :=
  ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (by ext; rfl)).trans
      (Category.assoc _ _ _)),
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (by ext; rfl)).trans
      (Category.assoc _ _ _))⟩

end Paths

/-- A homotopy which, pulled back, has constant rows at the outer faces joins the pulled back
ends over rows which stand still. -/
theorem isJoinedStill_pullback {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌}
    {X : Local.Diagram 1} {Y : Local.Diagram 2} {U V : Y ⟶ onLevels shiftLevels ⋙ model C}
    (u : joinIndex ⋙ X ⟶ Y)
    (H : Y ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ onLevels shiftLevels ⋙ model C)
    (h₀ : ∀ d, SSet.ι₀ ≫ H.app d = U.app d) (h₁ : ∀ d, SSet.ι₁ ≫ H.app d = V.app d)
    (hh : H ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p)
    (T : forgetLast ⋙ X ⟶ model C)
    (ht : Functor.whiskerRight u (tensorRight (Δ[1] : SSet.{0})) ≫ H ≫ tailRestrict (model C) =
      Canon.mapSpace.proj _ Δ[1] ≫ Functor.whiskerRight joinRight X ≫ T) :
    IsJoinedStill p T (u ≫ U) (u ≫ V) := by
  refine ⟨Functor.whiskerRight u (tensorRight (Δ[1] : SSet.{0})) ≫ H,
    fun d ↦ (ι_whiskerRight_comp u H d).1.trans (congrArg (_ ≫ ·) (h₀ d)),
    fun d ↦ (ι_whiskerRight_comp u H d).2.trans (congrArg (_ ≫ ·) (h₁ d)), ?_, ?_⟩
  · rw [Category.assoc, hh, ← Category.assoc]
    exact congrArg (· ≫ _) (pointFrom_unique _)
  · refine (Category.assoc _ _ _).trans (ht.trans ?_)
    refine NatTrans.ext (funext fun d ↦ ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.app d)
      (whiskerRight_fst (X.map (joinRight.app d)) (Δ[1] : SSet.{0})).symm).trans
        (Category.assoc _ _ _))

/-! ### Exact shifted cells -/

variable (C) in
/-- The outer faces along the paths of the décalage, in the replacement. -/
def outerHomotopy : Functor.uncurry.obj (decalage C) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ model C :=
  Functor.whiskerRight (Functor.currying.counitIso.app
      (hoPullbackFunctor (decalageLeg C) (unitLeg C))).hom (tensorRight (Δ[1] : SSet.{0})) ≫
    pathHomotopy (decalageLeg C) (unitLeg C) ≫ fst _ _ ≫ Canon.InjectiveReplacement.unit _

/-- Shifted cells have their outer faces moved by the operators. -/
theorem shiftUnit_tailRestrict :
    Functor.whiskerLeft (onLevels shiftLevels) (Canon.InjectiveReplacement.unit
        (Functor.uncurry.obj C)) ≫ tailRestrict (model C) =
      decalageLeg C ≫ fst _ _ ≫ Canon.InjectiveReplacement.unit _ :=
  NatTrans.ext (funext fun _ ↦ ((Canon.InjectiveReplacement.unit _).naturality _).symm.trans
    ((congrArg (· ≫ _) (lift_fst _ _)).symm.trans (Category.assoc _ _ _)))

variable (C) in
/-- The paths start at the outer faces of the shifted cells. -/
theorem ι₀_outerHomotopy (d : Index 2) :
    SSet.ι₀ ≫ (outerHomotopy C).app d = ((decalageShift C ≫ Functor.whiskerLeft
      (onLevels shiftLevels) (Canon.InjectiveReplacement.unit _)) ≫
        tailRestrict (model C)).app d := by
  refine (ι_whiskerRight_comp _ _ d).1.trans ?_
  rw [Category.assoc, shiftUnit_tailRestrict]
  refine (Category.id_comp _).trans ((Category.assoc _ _ _).symm.trans ?_)
  exact (congrArg (· ≫ _) (ι₀_pathHomotopy _ _ d)).trans (Category.assoc _ _ _)

variable (C) in
/-- The paths end at the collapsed first rows. -/
theorem ι₁_outerHomotopy (d : Index 2) :
    SSet.ι₁ ≫ (outerHomotopy C).app d =
      (Canon.InjectiveReplacement.unit _ ≫
        Codiagonal.modelMap (decalageProj C ≫ collapseCells C)).app d := by
  refine Eq.trans ?_ (NatTrans.congr_app (Canon.InjectiveReplacement.unit_map _).symm d)
  refine (ι_whiskerRight_comp _ _ d).2.trans ((Category.id_comp _).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ι₁_pathHomotopy _ _ d)).trans ?_)))
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (hoPullback.snd _ _ ≫ ·)
    (tensorHom_fst _ _)).trans ?_)
  refine Eq.trans ?_ (congrArg (· ≫ _) (Category.comp_id _)).symm
  refine (Category.assoc _ _ _).symm.trans (congrArg ((hoPullback.snd _ _ ≫ fst _ _) ≫ ·) ?_)
  change (C.map (𝟙 d.1)).app _ ≫ _ = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

/-- The paths are constant on cells with constant paths. -/
theorem constantPathCells_outerHomotopy
    {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌} {X : Local.Diagram 2}
    {v : X ⟶ cellsAt C shiftLevels} {r : X ⟶ cellsAt C rowLevels}
    (w : v ≫ decalageLeg C =
      lift r (pointFrom X ≫ (Functor.const (Index 2)).map (SSet.const p)) ≫ unitLeg C) :
    Functor.whiskerRight (constantPathCells w) (tensorRight (Δ[1] : SSet.{0})) ≫ outerHomotopy C =
      Canon.mapSpace.proj X Δ[1] ≫ (v ≫ Functor.whiskerLeft (onLevels shiftLevels)
        (Canon.InjectiveReplacement.unit _)) ≫ tailRestrict (model C) := by
  have h : Functor.whiskerRight (constantPathCells w) (tensorRight (Δ[1] : SSet.{0})) ≫
      Functor.whiskerRight (Functor.currying.counitIso.app
        (hoPullbackFunctor (decalageLeg C) (unitLeg C))).hom (tensorRight (Δ[1] : SSet.{0})) =
      Functor.whiskerRight (hoPullbackFunctor.lift w) (tensorRight (Δ[1] : SSet.{0})) :=
    (Functor.whiskerRight_comp _ _ _).symm.trans (congrArg (Functor.whiskerRight · _)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
        (Category.comp_id _))))
  rw [Category.assoc v, shiftUnit_tailRestrict]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (lift_pathHomotopy _ _ w)).trans ?_)))
  simp only [Category.assoc]

/-- Cells with constant paths lie among the cells with first column exactly at the unit, with
their own shifted cells. -/
theorem constantPathCells_strictLift
    {p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌} {X : Local.Diagram 2}
    {v : X ⟶ cellsAt C shiftLevels} {r : X ⟶ cellsAt C rowLevels}
    (w : v ≫ decalageLeg C =
      lift r (pointFrom X ≫ (Functor.const (Index 2)).map (SSet.const p)) ≫ unitLeg C)
    (t : headFibres C ⟶ onLevels shiftLevels ⋙ model C)
    (ht : headIncl C p ≫ t = Limits.pullback.fst _ _) :
    constantPathCells w ≫ toHeadFibres C ≫ t =
      v ≫ Functor.whiskerLeft (onLevels shiftLevels) (Canon.InjectiveReplacement.unit _) := by
  let α : cellsAt C shiftLevels ⟶ onLevels shiftLevels ⋙ model C :=
    Functor.whiskerLeft (onLevels shiftLevels) (Canon.InjectiveReplacement.unit _)
  have hv : (v ≫ α) ≫ headRestrict (model C) = pointFrom X ≫ unitVertices C p := by
    refine NatTrans.ext (funext fun d ↦ ?_)
    have h := congrArg (· ≫ snd _ _) (NatTrans.congr_app w d)
    refine (Category.assoc _ _ _).trans ((congrArg (v.app d ≫ ·)
      ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)).naturality _).symm).trans
        ((Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))))
    refine Eq.trans (congrArg (· ≫ (Canon.InjectiveReplacement.unit _).app _) ?_)
      (Category.assoc _ _ _)
    refine Eq.trans ?_ (h.trans ?_)
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))).symm
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tensorHom_snd _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_snd _ _))))
  let s : X ⟶ strictHeadFibres C p := Limits.pullback.lift (v ≫ α) (pointFrom _) hv
  have hs : s ≫ Limits.pullback.fst _ _ = v ≫ α := Limits.pullback.lift_fst _ _ _
  have e : constantPathCells w ≫ toHeadFibres C = s ≫ headIncl C p := by
    refine NatTrans.ext (funext fun d ↦ ?_)
    change ((hoPullbackFunctor.lift w).app d ≫ 𝟙 _) ≫ (toHeadFibres C).app d =
      s.app d ≫ (headIncl C p).app d
    refine (congrArg₂ (· ≫ ·) (Category.comp_id _) (toHeadFibres_app d)).trans
      ((hoPullback.lift_map (NatTrans.congr_app w d) _ _ _ _ _).trans (Eq.trans ?_
        (hoPullback.comp_lift (NatTrans.congr_app (Limits.pullback.condition.trans
          (Category.assoc _ _ _).symm) d) _).symm))
    refine hoPullback.lift_congr _ (NatTrans.congr_app hs d).symm ?_
    exact (lift_snd _ _).trans ((congrArg (· ≫ SSet.const p) (toUnit_unique (toUnit (X.obj d))
      (s.app d ≫ (Limits.pullback.snd (headRestrict (model C)) (unitVertices C p)).app d))).trans
        (Category.assoc _ _ _))
  rw [← Category.assoc, e, Category.assoc, ht, hs]

include hC in
/-- **The exact shifted cells.** The replacement of the décalage maps to shifted cells with first
column at the unit and outer faces the collapsed first rows, up to a path the shifted cells of
the décalage. Cells with constant paths have their own shifted cells moved along constant rows. -/
theorem exists_exactCells (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) :
    ∃ g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C,
      g ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        g ≫ tailRestrict (model C) = Codiagonal.modelMap (decalageProj C ≫ collapseCells C) ∧
        IsShiftedUpToPath g ∧
        ∀ {X : Local.Diagram 1} {v : joinIndex ⋙ X ⟶ cellsAt C shiftLevels}
          {r : joinIndex ⋙ X ⟶ cellsAt C rowLevels}
          (w : v ≫ decalageLeg C = lift r (pointFrom _ ≫
            (Functor.const (Index 2)).map (SSet.const p)) ≫ unitLeg C)
          (T : forgetLast ⋙ X ⟶ model C),
          constantPathCells w ≫ Canon.InjectiveReplacement.unit _ ≫
              Codiagonal.modelMap (decalageProj C ≫ collapseCells C) =
            Functor.whiskerRight joinRight X ≫ T →
          IsJoinedStill p T
            (v ≫ Functor.whiskerLeft (onLevels shiftLevels) (Canon.InjectiveReplacement.unit _))
            (constantPathCells w ≫ Canon.InjectiveReplacement.unit _ ≫ g) := by
  let M := model C
  have hM : Canon.IsInjectivelyFibrant M :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hC.kan x
  let η := Canon.InjectiveReplacement.unit (Functor.uncurry.obj C)
  let α := Functor.whiskerLeft (onLevels shiftLevels) η
  let η' := Canon.InjectiveReplacement.unit (Functor.uncurry.obj (decalage C))
  let z := unitVertices C p
  let fr := hoPullbackFunctor.fst (headRestrict M)
    (unitColumn C ≫ Functor.whiskerLeft (onLevels colLevels) η)
  have := mono_headIncl (C := C) p
  have hincw : Canon.IsLevelwiseWeakEquivalence (headIncl C p) :=
    isLevelwiseWeakEquivalence_headIncl hC p
  obtain ⟨r₀, hr, hrh, hrt⟩ := Codiagonal.exists_headed_tail_extension hM z (headIncl C p) hincw
    (Limits.pullback.fst _ _) (fun d ↦ (NatTrans.congr_app (Limits.pullback.condition.trans
      (congrArg (· ≫ z) (pointFrom_unique (Limits.pullback.snd (headRestrict M) z)))) d))
    (fr ≫ tailRestrict M) ((congrArg (· ≫ tailRestrict M) (headIncl_fst p).symm).trans
      (Category.assoc _ _ _))
  have hrh' : r₀ ≫ headRestrict M = pointFrom _ ≫ z := NatTrans.ext (funext hrh)
  have hfst : toHeadFibres C ≫ fr = decalageShift C ≫ α :=
    NatTrans.ext (funext fun d ↦ (congrArg (· ≫ _) (toHeadFibres_app d)).trans
      (hoPullback.map_fst _ _ _ _ _))
  let g₀ : Functor.uncurry.obj (decalage C) ⟶ onLevels shiftLevels ⋙ M := toHeadFibres C ≫ r₀
  have hg₀ : g₀ ≫ headRestrict M = pointFrom _ ≫ z := by
    rw [Category.assoc, hrh', ← Category.assoc]
    exact congrArg (· ≫ z) (pointFrom_unique _)
  have hg₀t : g₀ ≫ tailRestrict M = (decalageShift C ≫ α) ≫ tailRestrict M :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hrt).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hfst)))
  obtain ⟨g₁, H, hg₁, hg₁t, hH₀, hH₁, hH, hHt⟩ := exists_movedTail hC p g₀ hg₀ (outerHomotopy C)
    fun d ↦ (ι₀_outerHomotopy C d).trans (NatTrans.congr_app hg₀t.symm d)
  have hη' : Canon.IsLevelwiseWeakEquivalence η' :=
    Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _
  have := Canon.InjectiveReplacement.mono_unit (Functor.uncurry.obj (decalage C))
  obtain ⟨g, hg, hgh, hgt⟩ := Codiagonal.exists_headed_tail_extension hM z η' hη' g₁
    (fun d ↦ NatTrans.congr_app hg₁ d) (Codiagonal.modelMap (decalageProj C ≫ collapseCells C))
    (NatTrans.ext (funext fun d ↦ (hg₁t d).trans (ι₁_outerHomotopy C d)))
  refine ⟨g, NatTrans.ext (funext hgh), hgt, ?_, fun {X v r} w T hT ↦ ?_⟩
  · let ηR := Canon.InjectiveReplacement.unit (onLevels shiftLevels ⋙ M)
    have hR := Canon.InjectiveReplacement.isInjectivelyFibrant
      (Y := onLevels shiftLevels ⋙ M) fun d ↦ hM.kanComplex_obj _
    have e₁ : SSet.π₀.mk (Canon.mapSpace.ofHom (g₀ ≫ ηR)) =
        SSet.π₀.mk (Canon.mapSpace.ofHom (g₁ ≫ ηR)) :=
      Canon.mapSpace.π₀_mk_ofHom_comp_right (Canon.mapSpace.π₀_mk_ofHom_of_homotopy H hH₀ hH₁) ηR
    rw [IsShiftedUpToPath, hg, ← e₁, ← hfst, Category.assoc, Category.assoc]
    refine Canon.mapSpace.π₀_mk_ofHom_comp_left _ (π₀_mk_ofHom_eq_of_comp _ hincw hR ?_)
    rw [← Category.assoc, hr, ← Category.assoc, headIncl_fst]
  · have hu : constantPathCells w ≫ g₀ = v ≫ α := constantPathCells_strictLift w r₀ hr
    rw [← hu, hg]
    refine isJoinedStill_pullback (constantPathCells w) H hH₀ hH₁ hH T ?_
    have ht : (v ≫ α) ≫ tailRestrict M = Functor.whiskerRight joinRight X ≫ T := by
      refine Eq.trans ?_ hT
      refine NatTrans.ext (funext fun d ↦ ?_)
      refine Eq.trans ?_ (congrArg ((constantPathCells w).app d ≫ ·) (ι₁_outerHomotopy C d))
      refine Eq.trans ?_ (ι_whiskerRight_comp (constantPathCells w) (outerHomotopy C) d).2
      rw [constantPathCells_outerHomotopy]
      exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) (SSet.ι₁_fst _).symm).trans
        (Category.assoc _ _ _))
    rw [hHt, constantPathCells_outerHomotopy, ht]

include hC hB in
/-- **The universal boundaries.** The replacement of the undercategory has rows and shifted cells
with first column at the unit and outer faces exactly these rows, at every element in the
component of shifted cells of its restrictions to the rectangles; the elements given by cells
with constant paths over rows have these cells themselves, up to homotopies over rows. -/
theorem exists_universalBoundary (p : ((C.obj (0 : ℕ)).obj (op Codiagonal.pointIndex)) _⦋0⦌) :
    ∃ (e : joinIndex ⋙ underDiagram C ⟶ model (decalage C))
      (g : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C)
      (φb : forgetLast ⋙ baseDiagram C ⟶ model C)
      (W : joinIndex ⋙ underDiagram C ⟶ onLevels shiftLevels ⋙ model C),
      Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ e =
          Functor.whiskerLeft joinIndex (fromTotal (decalage C)) ≫ joinRestrict (decalage C) ∧
        g ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧ IsShiftedUpToPath g ∧
        W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p ∧
        W ≫ tailRestrict (model C) = Functor.whiskerRight joinRight (underDiagram C) ≫
          Functor.whiskerLeft forgetLast (underProj C) ≫ φb ∧
        Functor.whiskerLeft forgetLast (baseRows C) ≫ φb = firstRowCells C ∧
        (∀ m a b z, SSet.π₀.mk ((shiftedValue W m a b).app (op ⦋0⦌) z) =
          SSet.π₀.mk ((shiftedValue (e ≫ g) m a b).app (op ⦋0⦌) z)) ∧
        ∀ {X : Local.Diagram 1} (ψ : X ⟶ Functor.uncurry.obj (Codiagonal.obj (decalage C)))
          (R : X ⟶ Functor.uncurry.obj (rowCells C)) {v : joinIndex ⋙ X ⟶ cellsAt C shiftLevels}
          {r : joinIndex ⋙ X ⟶ cellsAt C rowLevels}
          (w : v ≫ decalageLeg C = lift r (pointFrom _ ≫
            (Functor.const (Index 2)).map (SSet.const p)) ≫ unitLeg C),
          ψ ≫ Functor.uncurry.map (proj C) = R ≫ Functor.uncurry.map (baseUnit (rowCells C)) →
          Functor.whiskerLeft joinIndex ψ ≫ Functor.whiskerLeft joinIndex
              (fromTotal (decalage C)) ≫ joinRestrict (decalage C) =
            constantPathCells w ≫ Canon.InjectiveReplacement.unit _ →
          Relation.EqvGen (IsJoinedStill p (Functor.whiskerLeft forgetLast
              (ψ ≫ Canon.InjectiveReplacement.unit _) ≫ Functor.whiskerLeft forgetLast (underProj C) ≫
                φb))
            (Functor.whiskerLeft joinIndex (ψ ≫ Canon.InjectiveReplacement.unit _) ≫ W)
            (v ≫ Functor.whiskerLeft (onLevels shiftLevels)
              (Canon.InjectiveReplacement.unit _)) := by
  let M := model C
  have hM : Canon.IsInjectivelyFibrant M :=
    Canon.InjectiveReplacement.isInjectivelyFibrant fun x ↦ hC.kan x
  obtain ⟨e, he⟩ := exists_extendRestrict (Codiagonal.isTarget_decalage hC)
  obtain ⟨e', he'⟩ := exists_extendRestrict hC
  obtain ⟨g, hgh, hgt, hg, hgex⟩ := exists_exactCells hC p
  obtain ⟨φb, K, hφb, hK₀, hK₁, hK⟩ := exists_baseRows hC hB he'
  let α := decalageProj C ≫ collapseCells C
  let ηU := Functor.whiskerLeft joinIndex
    (Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj (decalage C))))
  let P := Functor.whiskerLeft joinIndex (underProj C)
  let c := Functor.whiskerLeft joinIndex
    (Canon.InjectiveReplacement.map (Functor.uncurry.map (Codiagonal.map (collapseCells C)))) ≫ e'
  have hα : Functor.whiskerLeft joinIndex
      (Canon.InjectiveReplacement.map (Functor.uncurry.map (Codiagonal.map α))) ≫ e' = P ≫ c := by
    rw [codiagonalMap_comp, Functor.map_comp, Canon.InjectiveReplacement.map_comp,
      Functor.whiskerLeft_comp, Category.assoc]
    rfl
  have : Mono ηU := Canon.mono_whiskerLeft _ (Canon.InjectiveReplacement.mono_unit _)
  obtain ⟨K₁, hK₁₀, hK₁₁, hK₁r⟩ := exists_homotopy_rel ηU
    (fun _ ↦ Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ _) hM
    (a := e ≫ Codiagonal.modelMap α) (b := P ≫ c)
    ((unit_map_extend α he he').symm.trans (congrArg (ηU ≫ ·) hα))
  obtain ⟨W₁, H₁, hW₁h, hW₁t, hH₁₀, hH₁₁, hH₁h, hH₁t⟩ := exists_movedTail hC p (e ≫ g)
    (by rw [Category.assoc, hgh, ← Category.assoc, pointFrom_unique (e ≫ pointFrom _)]) K₁
    fun d ↦ (hK₁₀ d).trans (NatTrans.congr_app
      ((congrArg (e ≫ ·) hgt.symm).trans (Category.assoc _ _ _).symm) d)
  obtain ⟨W, H, hWh, hWt, hH₀, hH₁, hHh, hHt⟩ := exists_movedTail hC p W₁ hW₁h
    (Functor.whiskerRight P (tensorRight (Δ[1] : SSet.{0})) ≫ K) fun d ↦
      (ι_whiskerRight_comp P K d).1.trans ((congrArg (P.app d ≫ ·) (hK₀ d)).trans
        ((hW₁t d).trans (hK₁₁ d)).symm)
  refine ⟨e, g, φb, W, he, hgh, hg, hWh,
    NatTrans.ext (funext fun d ↦ (hWt d).trans ((ι_whiskerRight_comp P K d).2.trans ?_)), hφb,
    fun m a b z ↦ ?_, fun {X} ψ R {v r} w hψ hc ↦ ?_⟩
  · refine (congrArg (P.app d ≫ ·) (hK₁ d)).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) ((underProj C).naturality _).symm).trans (Category.assoc _ _ _)
  · let ev := fun (V : joinIndex ⋙ underDiagram C ⟶ onLevels shiftLevels ⋙ M) ↦
      SSet.π₀.mk ((shiftedValue V m a b).app (op ⦋0⦌) z)
    have step : ∀ {U V} (G : (joinIndex ⋙ underDiagram C) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ _),
        (∀ d, SSet.ι₀ ≫ G.app d = U.app d) → (∀ d, SSet.ι₁ ≫ G.app d = V.app d) → ev U = ev V :=
      fun {U V} G g₀ g₁ ↦ by
        have h := π₀_mk_app_ι₀_eq_ι₁ (G.app _) z
        rw [g₀, g₁] at h
        have h' := congrArg (SSet.mapπ₀ (M.map (shiftedCell m a b))) h
        rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
        exact h'
    exact ((step H₁ hH₁₀ hH₁₁).trans (step H hH₀ hH₁)).symm
  · let u := Functor.whiskerLeft joinIndex (ψ ≫ Canon.InjectiveReplacement.unit _)
    let T := Functor.whiskerLeft forgetLast R ≫ firstRowCells C
    have hT : Functor.whiskerLeft forgetLast (ψ ≫ Canon.InjectiveReplacement.unit _) ≫
        Functor.whiskerLeft forgetLast (underProj C) ≫ φb = T := by
      have e' : (ψ ≫ Canon.InjectiveReplacement.unit _) ≫ underProj C = R ≫ baseRows C := by
        rw [Category.assoc, Canon.InjectiveReplacement.unit_map, ← Category.assoc, hψ,
          Category.assoc]
      rw [← Category.assoc, ← Functor.whiskerLeft_comp, e', Functor.whiskerLeft_comp,
        Category.assoc, hφb]
    let cp := constantPathCells w ≫
      Canon.InjectiveReplacement.unit (Functor.uncurry.obj (decalage C))
    have hu : u ≫ e = cp := by
      change Functor.whiskerLeft joinIndex (ψ ≫ Canon.InjectiveReplacement.unit _) ≫ e = cp
      rw [Functor.whiskerLeft_comp, Category.assoc, he, hc]
    have hcol : Functor.whiskerLeft joinIndex (baseRows C) ≫ c =
        Functor.whiskerRight joinRight (Functor.uncurry.obj (rowCells C)) ≫ firstRowCells C := by
      refine NatTrans.ext (funext fun d ↦ ?_)
      refine Eq.trans ?_ ((congrArg (fun t ↦ SSet.ι₀ ≫ NatTrans.app t d) hK).trans ?_)
      · exact ((ι_whiskerRight_comp _ K d).1.trans (congrArg (_ ≫ ·) (hK₀ d))).symm
      · exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (SSet.ι₀_fst _)).trans (Category.id_comp _))
    have hP : u ≫ P = Functor.whiskerLeft joinIndex R ≫
        Functor.whiskerLeft joinIndex (baseRows C) := by
      refine (Functor.whiskerLeft_comp _ _ _).symm.trans (Eq.trans ?_
        (Functor.whiskerLeft_comp _ _ _))
      refine congrArg (Functor.whiskerLeft joinIndex) ?_
      rw [Category.assoc, Canon.InjectiveReplacement.unit_map, ← Category.assoc, hψ,
        Category.assoc]
    have hjoin : Functor.whiskerLeft joinIndex R ≫
        Functor.whiskerRight joinRight (Functor.uncurry.obj (rowCells C)) ≫ firstRowCells C =
          Functor.whiskerRight joinRight X ≫ T := by
      rw [← Category.assoc, Functor.whiskerLeft_comp_whiskerRight, Category.assoc]
    have hrel : u ≫ e ≫ Codiagonal.modelMap α = Functor.whiskerRight joinRight X ≫ T := by
      have h : ηU ≫ e ≫ Codiagonal.modelMap α = ηU ≫ P ≫ c :=
        (unit_map_extend α he he').symm.trans (congrArg (ηU ≫ ·) hα)
      have hu' : u = Functor.whiskerLeft joinIndex ψ ≫ ηU := Functor.whiskerLeft_comp _ _ _
      rw [hu', Category.assoc, h, ← Category.assoc, ← hu', ← Category.assoc, hP, Category.assoc,
        hcol, hjoin]
    have j₁ := hgex w T (by
      rw [← Category.assoc]
      exact ((congrArg (· ≫ _) hu.symm).trans (Category.assoc _ _ _)).trans hrel)
    have j₂ : IsJoinedStill p T (u ≫ e ≫ g) (u ≫ W₁) := by
      refine isJoinedStill_pullback u H₁ hH₁₀ hH₁₁ hH₁h T ?_
      rw [hH₁t, ← hrel]
      have hu' : u = Functor.whiskerLeft joinIndex ψ ≫ ηU := Functor.whiskerLeft_comp _ _ _
      rw [hu', Functor.whiskerRight_comp, Category.assoc, hK₁r, ← Category.assoc,
        whiskerRight_proj, Category.assoc, Category.assoc]
    have j₃ : IsJoinedStill p T (u ≫ W₁) (u ≫ W) := by
      refine isJoinedStill_pullback u H hH₀ hH₁ hHh T ?_
      rw [hHt, ← Category.assoc, ← Functor.whiskerRight_comp, hP, Functor.whiskerRight_comp,
        Category.assoc, hK, ← Category.assoc, whiskerRight_proj, Category.assoc, hjoin]
    rw [← Category.assoc (constantPathCells w)] at j₁
    rw [← Category.assoc u, hu] at j₂
    rw [hT]
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ (.rel _ _ j₁)
      (Relation.EqvGen.trans _ _ _ (.rel _ _ j₂) (.rel _ _ j₃)))

end FusionFieldTheory.CircleValue
