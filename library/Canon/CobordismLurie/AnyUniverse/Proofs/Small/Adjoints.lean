import Canon.HigherCat.Adjoints
import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Arrows

/-!
# Adjoints descend to small subdiagrams

Let `Φ` be a construction of n-uple simplicial spaces from diagrams of spaces with countable
support at every level.  An adjunction in `Φ X` consists of finitely many simplices and arrows of
homotopy categories, tied by equations, composites and horizontal composites.  So having both
adjoints is a supported predicate of a cell, and adjoints for the cells of a dimension of `Φ X`
descend to subdiagrams of `X` onto which countable diagrams retract.

## Main definitions

* `CobordismLurie.AnyUniverse.cellsRow Φ j a`: the rows of the bisimplicial spaces of cells,
  naturally.

## Main results

* `CobordismLurie.AnyUniverse.isSupportedPred_isAdjointPair`
* `CobordismLurie.AnyUniverse.RetractsCountable.admitsAdjoints`: **adjoints descend.**
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.AdmitsAdjoints

noncomputable section

namespace CobordismLurie.AnyUniverse

variable {D : Type} [SmallCategory D] {N : ℕ}

/-- The bisimplicial spaces of cells, as a functor. -/
def cellsFunctor (j : ℕ) :
    NUpleSimplicialSpace.{u} N ⥤ SimplicialObject (SimplicialObject SSet.{u}) where
  obj X := X.cells j
  map f := Functor.curry.map (Functor.whiskerLeft _ (Functor.whiskerLeft _ f))

/-- A construction of n-uple simplicial spaces has countable support at every level. -/
abbrev HasSupportedLevels (Φ : (D ⥤ SSet.{u}) ⥤ NUpleSimplicialSpace.{u} N) : Prop :=
  ∀ K, IsCountablySupportedSpace.{u} (Φ ⋙ (evaluation _ _).obj K)

variable (Φ : (D ⥤ SSet.{u}) ⥤ NUpleSimplicialSpace.{u} N)

/-- A row of the bisimplicial spaces of cells of a construction, as a functor. -/
abbrev cellsRow (j a : ℕ) : (D ⥤ SSet.{u}) ⥤ SimplicialObject SSet.{u} :=
  Φ ⋙ cellsFunctor j ⋙ (evaluation _ _).obj (op ⦋a⦌)

/-- The points at the start of a row of cells, as a functor. -/
abbrev cellsPoints (j a : ℕ) : (D ⥤ SSet.{u}) ⥤ Type u :=
  cellsRow Φ j a ⋙ (evaluation _ _).obj (op ⦋0⦌) ⋙ (evaluation _ _).obj (op ⦋0⦌)

variable {Φ}

/-- The levels of rows of cells are countably supported. -/
theorem isCountablySupportedSpace_cellsRow (hΦ : HasSupportedLevels Φ) (j a : ℕ) (b) :
    IsCountablySupportedSpace.{u} (cellsRow Φ j a ⋙ (evaluation _ _).obj b) :=
  hΦ (op ((cellIndexFunctor j N).obj (⦋a⦌, b.unop)))

/-- Points of rows of cells are countably supported. -/
theorem isCountablySupported_cellsPoints (hΦ : HasSupportedLevels Φ) (j a : ℕ) :
    IsCountablySupported.{u} (cellsPoints Φ j a) :=
  isCountablySupportedSpace_cellsRow hΦ j a _ _

/-- Arrows of the homotopy categories of rows of cells are countably supported. -/
theorem isCountablySupported_hoArrows_cellsRow (hΦ : HasSupportedLevels Φ) (j a : ℕ) :
    IsCountablySupported.{u} (hoArrows (cellsRow Φ j a)) :=
  isCountablySupported_hoArrows (isCountablySupportedSpace_cellsRow hΦ j a)

variable {F : (D ⥤ SSet.{u}) ⥤ Type u} {j : ℕ}

/-- A family with values in a functor is natural. -/
abbrev IsNaturalFamily (G : (D ⥤ SSet.{u}) ⥤ Type u)
    (u : ∀ X, F.obj X → G.obj X) : Prop :=
  ∀ (X X' : D ⥤ SSet.{u}) (f : X ⟶ X') (a : F.obj X),
    u X' (F.map f a) = G.map f (u X a)

/-- Identity arrows of natural families are natural. -/
theorem isNaturalFamily_id {a : ℕ} {u : ∀ X, F.obj X → (cellsPoints Φ j a).obj X}
    (hu : IsNaturalFamily (cellsPoints Φ j a) u) :
    IsNaturalFamily (hoArrows (cellsRow Φ j a)) fun X p ↦ HoArrow.id (u X p) := fun _ _ f p ↦
  (congrArg HoArrow.id (hu _ _ f p)).trans (HoArrow.map_id_arrow ((cellsRow Φ j a).map f) _).symm

/-- Images of natural families of arrows under operators are natural. -/
theorem isNaturalFamily_map {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌)
    {u : ∀ X, F.obj X → (hoArrows (cellsRow Φ j a)).obj X}
    (hu : IsNaturalFamily (hoArrows (cellsRow Φ j a)) u) :
    IsNaturalFamily (hoArrows (cellsRow Φ j b)) fun X p ↦
      HoArrow.map (((cellsFunctor j).obj (Φ.obj X)).map θ.op) (u X p) := fun _ _ f p ↦
  (congrArg (HoArrow.map _) (hu _ _ f p)).trans
    (HoArrow.map_map_op ((cellsFunctor j).map (Φ.map f)) θ _)

/-- Faces of natural families of arrows are natural. -/
theorem isNaturalFamily_δ {a : ℕ} (i : Fin (a + 2))
    {u : ∀ X, F.obj X → (hoArrows (cellsRow Φ j (a + 1))).obj X}
    (hu : IsNaturalFamily (hoArrows (cellsRow Φ j (a + 1))) u) :
    IsNaturalFamily (hoArrows (cellsRow Φ j a)) fun X p ↦
      HoArrow.map (((cellsFunctor j).obj (Φ.obj X)).δ i) (u X p) :=
  isNaturalFamily_map _ hu

/-- Sources of natural families of arrows are natural. -/
theorem isNaturalFamily_src {a : ℕ} {u : ∀ X, F.obj X → (hoArrows (cellsRow Φ j a)).obj X}
    (hu : IsNaturalFamily (hoArrows (cellsRow Φ j a)) u) :
    IsNaturalFamily (cellsPoints Φ j a) fun X p ↦ (u X p).src := fun _ _ f p ↦
  congrArg HoArrow.src (hu _ _ f p)

/-- Targets of natural families of arrows are natural. -/
theorem isNaturalFamily_tgt {a : ℕ} {u : ∀ X, F.obj X → (hoArrows (cellsRow Φ j a)).obj X}
    (hu : IsNaturalFamily (hoArrows (cellsRow Φ j a)) u) :
    IsNaturalFamily (cellsPoints Φ j a) fun X p ↦ (u X p).tgt := fun _ _ f p ↦
  congrArg HoArrow.tgt (hu _ _ f p)

/-- Edges of natural families of simplices are natural. -/
theorem isNaturalFamily_edgeOf {a : ℕ} {u : ∀ X, F.obj X → (cellsPoints Φ j a).obj X}
    (hu : IsNaturalFamily (cellsPoints Φ j a) u) (p q : Fin (a + 1)) :
    IsNaturalFamily (cellsPoints Φ j 1) fun X w ↦
      edgeOf ((cellsFunctor j).obj (Φ.obj X)) (u X w) p q :=
  fun _ _ f w ↦ (congrArg (fun z ↦ edgeOf _ z p q) (hu _ _ f w)).trans
    (edgeOf_map ((cellsFunctor j).map (Φ.map f)) _ p q)

/-- Triangles of natural families of simplices are natural. -/
theorem isNaturalFamily_triangleOf {a : ℕ} {u : ∀ X, F.obj X → (cellsPoints Φ j a).obj X}
    (hu : IsNaturalFamily (cellsPoints Φ j a) u) (p q r : Fin (a + 1)) :
    IsNaturalFamily (cellsPoints Φ j 2) fun X w ↦
      triangleOf ((cellsFunctor j).obj (Φ.obj X)) (u X w) p q r :=
  fun _ _ f w ↦ (congrArg (fun z ↦ triangleOf _ z p q r) (hu _ _ f w)).trans
    (triangleOf_map ((cellsFunctor j).map (Φ.map f)) _ p q r)

variable (hΦ : HasSupportedLevels Φ)
include hΦ

/-- Equations between natural families of points of cells are supported. -/
theorem isSupportedPred_eq_points {a : ℕ} (u v : ∀ X, F.obj X → (cellsPoints Φ j a).obj X)
    (hu : IsNaturalFamily (cellsPoints Φ j a) u) (hv : IsNaturalFamily (cellsPoints Φ j a) v) :
    IsSupportedPred fun X p ↦ u X p = v X p :=
  .eq (isCountablySupported_cellsPoints hΦ j a) u v (hu _ _) (hv _ _)

/-- Equations between natural families of arrows between cells are supported. -/
theorem isSupportedPred_eq_arrows {a : ℕ} (u v : ∀ X, F.obj X → (hoArrows (cellsRow Φ j a)).obj X)
    (hu : IsNaturalFamily (hoArrows (cellsRow Φ j a)) u)
    (hv : IsNaturalFamily (hoArrows (cellsRow Φ j a)) v) :
    IsSupportedPred fun X p ↦ u X p = v X p :=
  .eq (isCountablySupported_hoArrows_cellsRow hΦ j a) u v (hu _ _) (hv _ _)

/-- Composites of natural families of arrows between cells are supported. -/
theorem isSupportedPred_isComposite_cells {a : ℕ}
    (u v w : ∀ X, F.obj X → (hoArrows (cellsRow Φ j a)).obj X)
    (hu : IsNaturalFamily (hoArrows (cellsRow Φ j a)) u)
    (hv : IsNaturalFamily (hoArrows (cellsRow Φ j a)) v)
    (hw : IsNaturalFamily (hoArrows (cellsRow Φ j a)) w) :
    IsSupportedPred fun X p ↦ HoArrow.IsComposite (u X p) (v X p) (w X p) :=
  (isSupportedPred_isComposite (isCountablySupportedSpace_cellsRow hΦ j a)).comap
    (fun X p ↦ (u X p, v X p, w X p))
    fun f p ↦ Prod.ext (hu _ _ f p) (Prod.ext (hv _ _ f p) (hw _ _ f p))

/-- Horizontal composites of natural families are supported. -/
theorem isSupportedPred_isHorizontalComposite (s t : ∀ X, F.obj X → (cellsPoints Φ j 2).obj X)
    (α β γ : ∀ X, F.obj X → (hoArrows (cellsRow Φ j 1)).obj X)
    (hs : IsNaturalFamily (cellsPoints Φ j 2) s) (ht : IsNaturalFamily (cellsPoints Φ j 2) t)
    (hα : IsNaturalFamily (hoArrows (cellsRow Φ j 1)) α)
    (hβ : IsNaturalFamily (hoArrows (cellsRow Φ j 1)) β)
    (hγ : IsNaturalFamily (hoArrows (cellsRow Φ j 1)) γ) :
    IsSupportedPred fun X p ↦
      IsHorizontalComposite ((cellsFunctor j).obj (Φ.obj X)) (s X p) (t X p) (α X p) (β X p)
        (γ X p) := by
  refine .exists_ (isCountablySupported_hoArrows_cellsRow hΦ j 2) _ ?_
  refine .and (isSupportedPred_eq_points hΦ _ _ (isNaturalFamily_src fun _ _ _ _ ↦ rfl)
      fun _ _ f p ↦ hs _ _ f p.1)
    (.and (isSupportedPred_eq_points hΦ _ _ (isNaturalFamily_tgt fun _ _ _ _ ↦ rfl)
        fun _ _ f p ↦ ht _ _ f p.1)
    (.and ?_ (.and ?_ ?_)))
  · exact isSupportedPred_eq_arrows hΦ _ _ (isNaturalFamily_map _ fun _ _ _ _ ↦ rfl)
      fun _ _ f p ↦ hα _ _ f p.1
  · exact isSupportedPred_eq_arrows hΦ _ _ (isNaturalFamily_map _ fun _ _ _ _ ↦ rfl)
      fun _ _ f p ↦ hβ _ _ f p.1
  · exact isSupportedPred_eq_arrows hΦ _ _ (isNaturalFamily_map _ fun _ _ _ _ ↦ rfl)
      fun _ _ f p ↦ hγ _ _ f p.1

/-- **Being a simplex which presents an adjunction is supported.** -/
theorem isSupportedPred_isAdjunctionCell :
    IsSupportedPred (F := cellsPoints Φ j 4) fun X ω ↦
      IsAdjunctionCell ((cellsFunctor.{u} j).obj (Φ.obj X)) ω := by
  refine .exists_ (isCountablySupported_hoArrows_cellsRow hΦ j 2) _ (.exists_
    (isCountablySupported_hoArrows_cellsRow hΦ j 2) _ ?_)
  iterate 8 refine .exists_ (isCountablySupported_hoArrows_cellsRow hΦ j 1) _ ?_
  repeat' apply IsSupportedPred.and
  all_goals first
    | refine isSupportedPred_eq_points hΦ _ _ ?_ ?_
    | refine isSupportedPred_isComposite_cells hΦ _ _ _ ?_ ?_ ?_
    | refine isSupportedPred_isHorizontalComposite hΦ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
    | refine .exists_ (isCountablySupported_hoArrows_cellsRow hΦ j 1) _ (.and
        (isSupportedPred_isComposite_cells hΦ _ _ _ ?_ ?_ ?_)
        (isSupportedPred_isComposite_cells hΦ _ _ _ ?_ ?_ ?_))
  all_goals repeat' first
    | with_reducible refine isNaturalFamily_id ?_
    | with_reducible refine isNaturalFamily_δ _ ?_
    | with_reducible refine isNaturalFamily_src ?_
    | with_reducible refine isNaturalFamily_tgt ?_
    | with_reducible refine isNaturalFamily_edgeOf ?_ _ _
    | with_reducible refine isNaturalFamily_triangleOf ?_ _ _ _
    | exact fun _ _ _ _ ↦ rfl
  · exact isNaturalFamily_map _ (isNaturalFamily_map _ (isNaturalFamily_map _ fun _ _ _ _ ↦ rfl))

/-- **Forming an adjoint pair is supported.** -/
theorem isSupportedPred_isAdjointPair (l r : ∀ X, F.obj X → (cellsPoints Φ j 1).obj X)
    (hl : IsNaturalFamily (cellsPoints Φ j 1) l) (hr : IsNaturalFamily (cellsPoints Φ j 1) r) :
    IsSupportedPred fun X p ↦ IsAdjointPair ((cellsFunctor j).obj (Φ.obj X)) (l X p) (r X p) := by
  have hG := isCountablySupportedSpace_cellsRow hΦ j 1
  refine .exists_ (isCountablySupported_cellsPoints hΦ j 4) _ (.and
    ((isSupportedPred_isAdjunctionCell hΦ).comap _ fun _ _ ↦ rfl) (.and ?_ ?_))
  all_goals refine .exists_ (isCountablySupported_hoArrows_cellsRow hΦ j 1) _ (.and
    ((isSupportedPred_isIso hG).comap _ fun _ _ ↦ rfl) (.and
      (isSupportedPred_eq_points hΦ _ _ (isNaturalFamily_src fun _ _ _ _ ↦ rfl) ?_)
      (isSupportedPred_eq_points hΦ _ _ (isNaturalFamily_tgt fun _ _ _ _ ↦ rfl)
        (isNaturalFamily_edgeOf (fun _ _ _ _ ↦ rfl) _ _))))
  · exact fun _ _ f p ↦ hl _ _ f p.1.1
  · exact fun _ _ f p ↦ hr _ _ f p.1.1

/-- **Adjoints descend to subdiagrams onto which countable diagrams retract.** -/
theorem RetractsCountable.admitsAdjoints {X : D ⥤ SSet.{u}} {Y : SubDiagram X}
    (hY : RetractsCountable Y) (hX : HigherCat.AdmitsAdjoints j (Φ.obj X)) :
    HigherCat.AdmitsAdjoints j (Φ.obj Y.diagram) := fun f ↦ by
  have hC := isCountablySupported_cellsPoints hΦ j 1
  refine IsSupportedPred.of_incl (F := cellsPoints Φ j 1)
    (P := fun Z g ↦ (∃ l : (cellsPoints Φ j 1).obj Z, IsAdjointPair ((Φ.obj Z).cells j) l g) ∧
      ∃ r : (cellsPoints Φ j 1).obj Z, IsAdjointPair ((Φ.obj Z).cells j) g r) ?_ hC hY f (hX _)
  refine .and (.exists_ hC _ ?_) (.exists_ hC _ ?_)
  · exact isSupportedPred_isAdjointPair hΦ _ _ (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl
  · exact isSupportedPred_isAdjointPair hΦ _ _ (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl

end CobordismLurie.AnyUniverse

end
