import Canon.CobordismGeneral.Algebras.Proofs.Reflect.DiscreteBase
import Canon.CobordismGeneral.Algebras.Proofs.Reflect.PinnedEdges
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.CellsPlace

/-!
# Pinned edges along a map that is an equivalence on spaces of arrows

The pinned edges over two marks are the homotopy fibre of the edges over the pair of their ends,
which is the space of arrows between the two objects.  So a map of uple simplicial spaces that is
a levelwise equivalence on spaces of arrows makes the pinned edges of the source the homotopy
pullback of those of the target along the marks.

## Main results

* `CobordismGeneral.Algebras.isHomotopyPullback_pinnedMap_of_points`
* `CobordismGeneral.Algebras.isHomotopyPullback_pinnedMap_cellsMap`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge NUpleSimplicialSpace

namespace CobordismGeneral.Algebras

section Points

variable {Y' Y : SimplicialObject (SimplicialObject SSet.{u})}

/-- The marks of the vertices of a level, as a discrete simplicial set over the vertices of the
points of that level. -/
noncomputable abbrev markFamily (Y : SimplicialObject (SimplicialObject SSet.{u}))
    (a b : SimplexCategoryᵒᵖ) :
    discrete.obj (Fin (a.unop.len + 1) → levelPoint Y 0) ⟶
      ((vertexRows (Y _⦋0⦌)).obj a).obj b :=
  ((markLeg Y).app a).app b

/-- The change of marks along a map. -/
noncomputable abbrev markChange (ψ : Y' ⟶ Y) (a : SimplexCategoryᵒᵖ) :
    discrete.obj (Fin (a.unop.len + 1) → levelPoint Y' 0) ⟶
      discrete.obj (Fin (a.unop.len + 1) → levelPoint Y 0) :=
  discrete.map (↾fun m v => mapPoint ψ (m v))

/-- The map of marks commutes with the legs. -/
theorem markFamily_comp (ψ : Y' ⟶ Y) (a b : SimplexCategoryᵒᵖ) :
    markFamily Y' a b ≫ ((vertexRowsMap (ψ.app (op ⦋0⦌))).app a).app b =
      markChange ψ a ≫ markFamily Y a b :=
  congrArg (fun t => (t.app a).app b) (markLeg_naturality ψ)

variable (hr' : ∀ a, IsSegalSpace (Y'.obj a)) (hr : ∀ a, IsSegalSpace (Y.obj a)) (ψ : Y' ⟶ Y)

include hr' hr in
/-- The pinned source is the homotopy pullback of the pinned target along the marks as soon as
the map is a weak equivalence on the homotopy fibres over the families of marks. -/
theorem isHomotopyPullback_pinnedMap_of_points (a b : SimplexCategoryᵒᵖ)
    (h : ∀ i, IsWeakEquivalence (hoPullback.map (f := ((vertexLeg Y').app a).app b)
      (g := SSet.const (X := Δ[0]) i ≫ markFamily Y' a b) (f' := ((vertexLeg Y).app a).app b)
      (g' := SSet.const (X := Δ[0]) i ≫ markChange ψ a ≫ markFamily Y a b) ((ψ.app a).app b) (𝟙 _)
      (((vertexRowsMap (ψ.app (op ⦋0⦌))).app a).app b)
      (congrArg (fun t => (t.app a).app b) (vertexLeg_naturality ψ))
      (by rw [Category.assoc, markFamily_comp, Category.id_comp]))) :
    IsHomotopyPullback (((pinnedMap ψ).app a).app b) (((marksLeg Y').app a).app b)
      (((marksLeg Y).app a).app b)
      (((vertexRowsMap (pointsSpaceMap (ψ.app (op ⦋0⦌)))).app a).app b) := by
  have := (hr a).kanComplex_obj b
  have := (hr' a).kanComplex_obj b
  have := (hr (op ⦋0⦌)).kanComplex_obj b
  have := (hr' (op ⦋0⦌)).kanComplex_obj b
  have := discrete_kanComplex.{u} (levelPoint Y 0)
  have := discrete_kanComplex.{u} (levelPoint Y' 0)
  have : SSet.KanComplex (((vertexRows (Y' _⦋0⦌)).obj a).obj b) :=
    kanComplex_vertexPower a ((Y' _⦋0⦌).obj b)
  have : SSet.KanComplex (((vertexRows (Y _⦋0⦌)).obj a).obj b) :=
    kanComplex_vertexPower a ((Y _⦋0⦌).obj b)
  have : SSet.KanComplex ((marksRow Y a).obj b) :=
    kanComplex_vertexPower a (discrete.obj (levelPoint Y 0))
  have : SSet.KanComplex ((marksRow Y' a).obj b) :=
    kanComplex_vertexPower a (discrete.obj (levelPoint Y' 0))
  let f : (Y.obj a).obj b ⟶ ((vertexRows (Y _⦋0⦌)).obj a).obj b := ((vertexLeg Y).app a).app b
  let g : (marksRow Y a).obj b ⟶ ((vertexRows (Y _⦋0⦌)).obj a).obj b := ((markLeg Y).app a).app b
  let d : (marksRow Y' a).obj b ⟶ (marksRow Y a).obj b :=
    ((vertexRowsMap (pointsSpaceMap (ψ.app (op ⦋0⦌)))).app a).app b
  have h₁ := congrArg (fun t => (t.app a).app b) (vertexLeg_naturality ψ)
  have h₂ : ((markLeg Y').app a).app b ≫ ((vertexRowsMap (ψ.app (op ⦋0⦌))).app a).app b =
      𝟙 _ ≫ d ≫ g :=
    (congrArg (fun t => (t.app a).app b) (markLeg_naturality ψ)).trans (Category.id_comp _).symm
  have hω : IsWeakEquivalence (hoPullback.map (f' := f) (g' := d ≫ g) ((ψ.app a).app b) (𝟙 _)
      (((vertexRowsMap (ψ.app (op ⦋0⦌))).app a).app b) h₁ h₂) :=
    isWeakEquivalence_hoPullback_map_of_points (g := ((vertexLeg Y').app a).app b)
      (d := markFamily Y' a b) (d' := markChange ψ a ≫ markFamily Y a b) _ _ h₁ h₂ h
  have hsq := isHomotopyPullback_hoPullback_map_snd f g d
  refine (isHomotopyPullback_iff_of_isWeakEquivalence hω (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) ?_ ?_ ?_ ?_ ?_ hsq.w).2 hsq
  · refine (Category.comp_id _).trans (Eq.trans ?_
      (hoPullback.map_comp _ _ _ h₁ h₂ (f'' := f) (g'' := g) _ _ _
        ((Category.comp_id _).trans (Category.id_comp _).symm) (Category.comp_id _)).symm)
    exact hoPullback.map_congr h₁ (congrArg (fun t => (t.app a).app b) (markLeg_naturality ψ))
      (Category.comp_id _).symm (Category.id_comp _).symm (Category.comp_id _).symm
  · exact (Category.comp_id _).trans
      ((hoPullback.map_snd _ _ _ h₁ h₂).trans (Category.comp_id _)).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact hoPullback.map_snd _ _ _ h₁
      (congrArg (fun t => (t.app a).app b) (markLeg_naturality ψ))

end Points

section Cells

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 2))

/-- A multi-index has one map to the index of the marks. -/
theorem markIndex_hom_ext {k : Fin (n + 2) → SimplexCategory}
    (f g : k ⟶ (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌)) : f = g := by
  rw [← cancel_mono (cellPlaceIso (n := n) ⦋0⦌ ⦋0⦌).inv]
  funext i
  induction i using Fin.cases with
  | zero => exact SimplexCategory.isTerminalZero.hom_ext _ _
  | succ j => induction j using Fin.cases <;> exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The map between the zero index and the index of the marks. -/
def markIndexHom (n : ℕ) :
    zeroIndex (n + 2) ⟶ (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌) :=
  fun _ => SimplexCategory.const _ _ 0

/-- The object of a mark. -/
abbrev markObj (j : levelPoint (X.cells 1) 0) : X.Obj :=
  (X.map (markIndexHom n).op).app (op ⦋0⦌) j

/-- The index of a level of the cells, after the first. -/
abbrev placeIndex (n : ℕ) (b : SimplexCategoryᵒᵖ) : (Fin (n + 1) → SimplexCategory)ᵒᵖ :=
  op ((onePlace n).obj b.unop)

/-- A level of the cells is a level of the space split in the first direction. -/
noncomputable abbrev placeMap (a b : SimplexCategoryᵒᵖ) :
    ((X.cells 1).obj a).obj b ⟶ (X.curry.obj a).obj (placeIndex n b) :=
  (X.mapIso (cellPlaceIso (n := n) a.unop b.unop).op).hom

/-- A degenerate mark is the degenerate object of the mark. -/
theorem const_comp_placeMap (j : levelPoint (X.cells 1) 0) (b : SimplexCategoryᵒᵖ) :
    SSet.const ((((pointsMap ((X.cells 1) _⦋0⦌)).app b).app (op ⦋0⦌)) j) ≫
        placeMap X (op ⦋0⦌) b =
      (X.objPoint (markObj X j)).app (placeIndex n b) := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  have e : ((pointsMap ((X.cells 1) _⦋0⦌)).app b).app (op ⦋0⦌) j =
      (X.map ((cellIndexFunctor 1 (n + 2)).map (X := (⦋0⦌, b.unop)) (Y := (⦋0⦌, ⦋0⦌))
        (𝟙 _, SimplexCategory.const b.unop ⦋0⦌ 0)).op).app (op ⦋0⦌) j :=
    congrArg _ (discreteVertexMap_app_zero _ _)
  rw [e]
  change (X.map (cellPlaceHom ⦋0⦌ b.unop).op).app (op ⦋0⦌) _ =
    (X.map (toZero _).op).app (op ⦋0⦌) ((X.map (markIndexHom n).op).app (op ⦋0⦌) j)
  have key : ∀ {p q r : Fin (n + 2) → SimplexCategory} (u : p ⟶ q) (v : q ⟶ r)
      (z : (X.obj (op r)) _⦋0⦌), (X.map u.op).app (op ⦋0⦌) ((X.map v.op).app (op ⦋0⦌) z) =
        (X.map (u ≫ v).op).app (op ⦋0⦌) z := fun u v z => by
    rw [op_comp, X.map_comp]
    rfl
  refine (key _ _ j).trans (Eq.trans ?_ (key _ _ j).symm)
  exact congrArg (fun t : (consFunctor (n + 1)).obj (⦋0⦌, (onePlace n).obj b.unop) ⟶
    (cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌) => (X.map t.op).app (op ⦋0⦌) j)
    (markIndex_hom_ext _ _)

/-- The two ends of an edge of the cells, as levels of objects. -/
noncomputable abbrev endsMap (b : SimplexCategoryᵒᵖ) :
    ((vertexRows ((X.cells 1) _⦋0⦌)).obj (op ⦋1⦌)).obj b ⟶
      (X.curry.obj (op ⦋0⦌)).obj (placeIndex n b) ⊗ (X.curry.obj (op ⦋0⦌)).obj (placeIndex n b) :=
  lift (vertexPower.π (op ⦋1⦌) _ (0 : Fin 2) ≫ placeMap X (op ⦋0⦌) b)
    (vertexPower.π (op ⦋1⦌) _ (1 : Fin 2) ≫ placeMap X (op ⦋0⦌) b)

/-- A pair of ends is a pair of levels of objects. -/
theorem isIso_endsMap (b : SimplexCategoryᵒᵖ) : IsIso (endsMap X b) := by
  let P : (X.curry.obj (op ⦋0⦌)).obj (placeIndex n b) ⟶ ((X.cells 1).obj (op ⦋0⦌)).obj b :=
    (X.mapIso (cellPlaceIso (n := n) ⦋0⦌ b.unop).op).inv
  have h₁ : placeMap X (op ⦋0⦌) b ≫ P = 𝟙 _ :=
    (X.mapIso (cellPlaceIso (n := n) ⦋0⦌ b.unop).op).hom_inv_id
  have h₂ : P ≫ placeMap X (op ⦋0⦌) b = 𝟙 _ :=
    (X.mapIso (cellPlaceIso (n := n) ⦋0⦌ b.unop).op).inv_hom_id
  refine ⟨vertexPower.lift (op ⦋1⦌) fun v : Fin 2 => ![fst _ _ ≫ P, snd _ _ ≫ P] v,
    vertexPower.hom_ext fun (v : Fin 2) => ?_, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · fin_cases v
    · exact ((Category.assoc (vertexPower.π (op ⦋1⦌) _ (0 : Fin 2)) _ P).trans
        (congrArg (vertexPower.π (op ⦋1⦌) _ (0 : Fin 2) ≫ ·) h₁)).trans (Category.comp_id _)
    · exact ((Category.assoc (vertexPower.π (op ⦋1⦌) _ (1 : Fin 2)) _ P).trans
        (congrArg (vertexPower.π (op ⦋1⦌) _ (1 : Fin 2) ≫ ·) h₁)).trans (Category.comp_id _)
  · exact ((Category.assoc (fst _ _) P _).trans (congrArg (fst _ _ ≫ ·) h₂)).trans
      (Category.comp_id _)
  · exact ((Category.assoc (snd _ _) P _).trans (congrArg (snd _ _ ≫ ·) h₂)).trans
      (Category.comp_id _)

/-- The identification of the levels commutes with operators of the first direction. -/
theorem map_comp_placeMap {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') (b : SimplexCategoryᵒᵖ) :
    ((X.cells 1).map θ).app b ≫ placeMap X a' b =
      placeMap X a b ≫ (X.curry.map θ).app (placeIndex n b) :=
  congrArg (fun t => t.app b) ((cellsPlace X).hom.naturality θ)

variable {X} {Y : NUpleSimplicialSpace.{u} (n + 2)}

/-- The identification of the levels is natural. -/
theorem cellsMap_comp_placeMap (f : X ⟶ Y) (a b : SimplexCategoryᵒᵖ) :
    ((cellsMap 1 f).app a).app b ≫ placeMap Y a b =
      placeMap X a b ≫ ((curryMap f).app a).app (placeIndex n b) :=
  congrArg (fun t => (t.app a).app b) (cellsMap_comp_cellsPlace f)

/-- The ends are natural. -/
theorem vertexRowsMap_comp_endsMap (f : X ⟶ Y) (b : SimplexCategoryᵒᵖ) :
    ((vertexRowsMap ((cellsMap 1 f).app (op ⦋0⦌))).app (op ⦋1⦌)).app b ≫ endsMap Y b =
      endsMap X b ≫
        ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app (placeIndex n b) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine Eq.trans (b := vertexPower.π (op ⦋1⦌) _ (0 : Fin 2) ≫
      ((cellsMap 1 f).app (op ⦋0⦌)).app b ≫ placeMap Y (op ⦋0⦌) b) rfl ?_
    rw [cellsMap_comp_placeMap]
    rfl
  · refine Eq.trans (b := vertexPower.π (op ⦋1⦌) _ (1 : Fin 2) ≫
      ((cellsMap 1 f).app (op ⦋0⦌)).app b ≫ placeMap Y (op ⦋0⦌) b) rfl ?_
    rw [cellsMap_comp_placeMap]
    rfl

variable (X)

/-- The vertices of an edge go to its source and target. -/
theorem vertexLeg_comp_endsMap (b : SimplexCategoryᵒᵖ) :
    ((vertexLeg (X.cells 1)).app (op ⦋1⦌)).app b ≫ endsMap X b =
      placeMap X (op ⦋1⦌) b ≫ (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (placeIndex n b) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact map_comp_placeMap X (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op b
  · exact map_comp_placeMap X (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op b

/-- A pair of marks goes to the degenerate pair of their objects. -/
theorem markFamily_comp_endsMap (i : Fin 2 → levelPoint (X.cells 1) 0) (b : SimplexCategoryᵒᵖ) :
    (SSet.const (X := Δ[0]) i ≫ markFamily (X.cells 1) (op ⦋1⦌) b) ≫ endsMap X b =
      (lift (X.objPoint (markObj X (i 0))) (X.objPoint (markObj X (i 1)))).app
        (placeIndex n b) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · refine Eq.trans ?_ (const_comp_placeMap X (i 0) b)
    change (SSet.const (X := Δ[0]) i ≫ (markFamily (X.cells 1) (op ⦋1⦌) b ≫
      vertexPower.π (op ⦋1⦌) _ (0 : Fin 2))) ≫ placeMap X (op ⦋0⦌) b = _
    rw [SSet.const_comp]
    rfl
  · refine Eq.trans ?_ (const_comp_placeMap X (i 1) b)
    change (SSet.const (X := Δ[0]) i ≫ (markFamily (X.cells 1) (op ⦋1⦌) b ≫
      vertexPower.π (op ⦋1⦌) _ (1 : Fin 2))) ≫ placeMap X (op ⦋0⦌) b = _
    rw [SSet.const_comp]
    rfl

variable {X}

/-- The pinned edges of the source are the homotopy pullback of those of the target along the
marks when the map is a levelwise weak equivalence on spaces of arrows. -/
theorem isHomotopyPullback_pinnedMap_cellsMap (f : X ⟶ Y)
    (hr' : ∀ a, IsSegalSpace ((X.cells 1).obj a)) (hr : ∀ a, IsSegalSpace ((Y.cells 1).obj a))
    (hf : ∀ x y k, IsWeakEquivalence ((homSpaceMap f x y).app k)) (b : SimplexCategoryᵒᵖ) :
    IsHomotopyPullback (((pinnedMap (cellsMap 1 f)).app (op ⦋1⦌)).app b)
      (((marksLeg (X.cells 1)).app (op ⦋1⦌)).app b) (((marksLeg (Y.cells 1)).app (op ⦋1⦌)).app b)
      (((vertexRowsMap (pointsSpaceMap ((cellsMap 1 f).app (op ⦋0⦌)))).app (op ⦋1⦌)).app b) := by
  refine isHomotopyPullback_pinnedMap_of_points hr' hr (cellsMap 1 f) (op ⦋1⦌) b fun i => ?_
  have hΔ := congrArg (fun t => t.app (placeIndex n b)) (objPoint_comp_curryMap f (markObj X (i 0)))
  have hΔ' := congrArg (fun t => t.app (placeIndex n b))
    (objPoint_comp_curryMap f (markObj X (i 1)))
  have hY : (SSet.const (X := Δ[0]) i ≫ markChange (cellsMap 1 f) (op ⦋1⦌) ≫
      markFamily (Y.cells 1) (op ⦋1⦌) b) ≫ endsMap Y b =
      𝟙 _ ≫ (lift (Y.objPoint (objMap f (markObj X (i 0))))
        (Y.objPoint (objMap f (markObj X (i 1))))).app (placeIndex n b) := by
    let c : (Δ[0] : SSet.{u}) ⟶ discrete.obj (Fin 2 → levelPoint (X.cells 1) 0) :=
      SSet.const (X := Δ[0]) i
    let T := ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app (placeIndex n b)
    refine Eq.trans (b := (c ≫ markFamily (X.cells 1) (op ⦋1⦌) b) ≫
      ((vertexRowsMap ((cellsMap 1 f).app (op ⦋0⦌))).app (op ⦋1⦌)).app b ≫ endsMap Y b) ?_ ?_
    · exact ((congrArg (fun t => (c ≫ t) ≫ endsMap Y b)
        (markFamily_comp (cellsMap 1 f) (op ⦋1⦌) b).symm).trans
        (congrArg (· ≫ endsMap Y b) (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _)
    refine ((congrArg ((c ≫ markFamily (X.cells 1) (op ⦋1⦌) b) ≫ ·)
      (vertexRowsMap_comp_endsMap f b)).trans ((Category.assoc _ _ T).symm.trans
        (congrArg (· ≫ T) (markFamily_comp_endsMap X i b)))).trans ?_
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact hΔ
    · exact hΔ'
  let κX := hoPullback.map (placeMap X (op ⦋1⦌) b) (𝟙 _) (endsMap X b)
    (vertexLeg_comp_endsMap X b)
    ((markFamily_comp_endsMap X i b).trans (Category.id_comp _).symm)
  let κY := hoPullback.map (placeMap Y (op ⦋1⦌) b) (𝟙 _) (endsMap Y b)
    (vertexLeg_comp_endsMap Y b) hY
  have := isIso_endsMap X b
  have := isIso_endsMap Y b
  have : IsIso (placeMap X (op ⦋1⦌) b) :=
    (X.mapIso (cellPlaceIso (n := n) ⦋1⦌ b.unop).op).isIso_hom
  have : IsIso (placeMap Y (op ⦋1⦌) b) :=
    (Y.mapIso (cellPlaceIso (n := n) ⦋1⦌ b.unop).op).isIso_hom
  have hκX : IsWeakEquivalence κX :=
    @isWeakEquivalence_of_isIso _ _ _ (hoPullback.isIso_map _ _ _ _ _)
  have hκY : IsWeakEquivalence κY :=
    @isWeakEquivalence_of_isIso _ _ _ (hoPullback.isIso_map _ _ _ _ _)
  refine IsWeakEquivalence.of_comp_right hκY ?_
  refine Eq.subst (motive := fun t => IsWeakEquivalence t) ?_
    (hκX.comp (hf (markObj X (i 0)) (markObj X (i 1)) (placeIndex n b)))
  dsimp only [κX, κY, homSpaceMap, hoPullbackFunctor.map]
  erw [hoPullback.map_comp, hoPullback.map_comp]
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact (cellsMap_comp_placeMap f (op ⦋1⦌) b).symm
  · simp
  · exact (vertexRowsMap_comp_endsMap f b).symm

end Cells

end CobordismGeneral.Algebras
