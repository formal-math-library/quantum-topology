import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.LastIndex
import Canon.CobordismLurie.HomotopyBicategory.Proofs.FibreToPinned

/-!
# The levels of an n-uple simplicial space as rows of its cells

The row of the 1-cells at degree `a` is the simplicial space of the levels `X_{a, b, 0, …, 0}`,
so the homotopy fibres of a level over objects of `X` are the fibres over their marks in the
pinned space of the cells, compatibly with the simplicial operators.

## Main definitions and results

* `CobordismLurie.cellsRowsIso`, `CobordismLurie.cellMark`
* `CobordismLurie.rowToMarkFibre`, `isIso_rowToMarkFibre`, `rowToMarkFibre_naturality`
* `CobordismLurie.exists_rowToMarkFibre_eq`, `bijective_mapπ₀_rowToMarkFibre`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace HigherCat.Bridge

namespace CobordismLurie

/-- The marks of the vertices, read in the powers of the row of objects, under an operator. -/
theorem marksPoint_markLeg_map (Y : SimplicialObject (SimplicialObject SSet.{u})) {N M : ℕ}
    (θ : ⦋M⦌ ⟶ ⦋N⦌) (v : Fin (N + 1) → levelPoint Y 0) :
    (marksPoint Y v ≫ (markLeg Y).app (op ⦋N⦌)) ≫ (vertexRows (Y _⦋0⦌)).map θ.op =
      𝟙 _ ≫ marksPoint Y (v ∘ θ.toOrderHom) ≫ (markLeg Y).app (op ⦋M⦌) := by
  rw [Category.assoc, ← (markLeg Y).naturality θ.op, ← Category.assoc, marksPoint_map,
    Category.id_comp]

variable {n : ℕ}

/-- The levels with zero after the first entry, as a functor. -/
def firstRowFunctor (n : ℕ) : NUpleSimplicialSpace.{u} (n + 1) ⥤ SimplicialObject SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj
      ((prodOpEquiv SimplexCategory).inverse ⋙ (consFunctor n).op) ⋙
    Functor.curry ⋙ (Functor.whiskeringRight _ _ _).obj ((evaluation _ _).obj (op (zeroIndex n)))

variable (X : NUpleSimplicialSpace.{u} (n + 2))

/-- The first two directions of `X`. -/
def firstRows : SimplicialObject (SimplicialObject SSet.{u}) :=
  X.curry ⋙ firstRowFunctor n

/-- A row of the first two directions is the zero slice of the curried level. -/
theorem firstRows_obj (a : SimplexCategoryᵒᵖ) :
    (firstRows X).obj a = (X.curry.obj a).zeroSlice :=
  rfl

/-- The two descriptions of the indices of the 1-cells and 2-cells agree. -/
def cellsIndexIso (a b : SimplexCategory) :
    (cellIndexFunctor 1 (n + 2)).obj (a, b) ≅
      (consFunctor (n + 1)).obj (a, (consFunctor n).obj (b, zeroIndex n)) :=
  Pi.isoMk fun i => Fin.cases (Iso.refl a) (fun j => Fin.cases (Iso.refl b)
    (fun _ => Iso.refl _) j) i

/-- The 1-cells and 2-cells are the first two directions. -/
noncomputable def cellsRowsIso : X.cells 1 ≅ firstRows X :=
  NatIso.ofComponents (fun a => NatIso.ofComponents
    (fun b => X.mapIso (cellsIndexIso a.unop b.unop).symm.op)
    (fun {b b'} f => by
      refine (X.map_comp _ _).symm.trans ((congrArg X.map ?_).trans (X.map_comp _ _))
      refine Quiver.Hom.unop_inj (funext fun i => ?_)
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
      all_goals rfl))
    (fun {a a'} f => by
      refine NatTrans.ext (funext fun b => ?_)
      refine (X.map_comp _ _).symm.trans ((congrArg X.map ?_).trans (X.map_comp _ _))
      refine Quiver.Hom.unop_inj (funext fun i => ?_)
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
      all_goals rfl)

/-- An object as a point of level `(0, 0)` of the cells. -/
noncomputable def cellMark (x : X.Obj) : levelPoint (X.cells 1) 0 :=
  (X.map (toZero ((cellIndexFunctor 1 (n + 2)).obj (⦋0⦌, ⦋0⦌))).op).app (op ⦋0⦌) x

section Map

variable {N M : ℕ} {P : NUpleSimplicialSpace.{u} (n + 1)} (l : X.curry.obj (op ⦋N⦌) ⟶ P)
  (pt : (Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶ P)
  (proj : Fin (N + 1) → (P ⟶ X.curry.obj (op ⦋0⦌))) {x : Fin (N + 1) → X.Obj}

/-- The tuple of projections, into the powers by the vertices. -/
noncomputable def markTuple :
    (firstRowFunctor n).obj P ⟶ (vertexRows ((X.cells 1) _⦋0⦌)).obj (op ⦋N⦌) where
  app b := vertexPower.lift (op ⦋N⦌) fun i =>
    ((firstRowFunctor n).map (proj i)).app b ≫ ((cellsRowsIso X).inv.app (op ⦋0⦌)).app b
  naturality _ _ φ := vertexPower.hom_ext fun i =>
    ((firstRowFunctor n).map (proj i) ≫ (cellsRowsIso X).inv.app (op ⦋0⦌)).naturality φ

variable {l pt proj}

/-- The vertices of a row are the tuple of the projections. -/
theorem leg_comp_markTuple
    (hl : ∀ i, l ≫ proj i = X.curry.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ i).op) :
    (firstRowFunctor n).map l ≫ markTuple X proj =
      (cellsRowsIso X).inv.app (op ⦋N⦌) ≫ (vertexLeg (X.cells 1)).app (op ⦋N⦌) := by
  refine NatTrans.ext (funext fun b => vertexPower.hom_ext fun i => ?_)
  have h := congrArg (fun t => t.app b)
    ((cellsRowsIso X).inv.naturality (SimplexCategory.const ⦋0⦌ ⦋N⦌ i).op)
  refine Eq.trans ?_ h
  exact congrArg (fun t => ((firstRowFunctor n).map t).app b ≫
    ((cellsRowsIso X).inv.app (op ⦋0⦌)).app b) (hl i)

/-- The degenerate images of the objects are the marks. -/
theorem point_comp_markTuple (hp : ∀ i, pt ≫ proj i = X.objPoint (x i)) :
    (firstRowFunctor n).map pt ≫ markTuple X proj =
      marksPoint (X.cells 1) (cellMark X ∘ x) ≫ (markLeg (X.cells 1)).app (op ⦋N⦌) := by
  refine NatTrans.ext (funext fun b => vertexPower.hom_ext fun i => ?_)
  refine (congrArg (fun t => ((firstRowFunctor n).map t).app b ≫
    ((cellsRowsIso X).inv.app (op ⦋0⦌)).app b) (hp i)).trans ?_
  refine (SSet.const_comp _ _).trans ?_
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine Eq.trans ?_ (NatTrans.naturality_apply
    (((X.cells 1) _⦋0⦌).map (SimplexCategory.const b.unop ⦋0⦌ 0).op)
    (SimplexCategory.const d.unop ⦋0⦌ 0).op (cellMark X (x i))).symm
  refine congrArg ((((X.cells 1) _⦋0⦌).obj b).map _) ?_
  have e : ∀ {J K : Fin (n + 2) → SimplexCategory} (f : K ⟶ J) (g : J ⟶ zeroIndex _),
      (X.map f.op).app (op ⦋0⦌) ((X.map g.op).app (op ⦋0⦌) (x i)) =
        (X.map (toZero K).op).app (op ⦋0⦌) (x i) := fun f g => by
    rw [← NatTrans.comp_app_apply, ← X.map_comp, ← op_comp,
      hom_zeroIndex_ext (f ≫ g) (toZero _)]
  exact (e _ _).trans (e _ _).symm

variable (hl : ∀ i, l ≫ proj i = X.curry.map (SimplexCategory.const ⦋0⦌ ⦋N⦌ i).op)
  (hp : ∀ i, pt ≫ proj i = X.objPoint (x i))

/-- The map from the fibre over objects to the fibre over their marks. -/
noncomputable def rowToMarkFibre :
    NUpleSimplicialSpace.zeroSlice (hoPullbackFunctor l pt) ⟶
      markFibre (X.cells 1) (cellMark X ∘ x) :=
  hoPullbackFunctor.map (f := (firstRowFunctor n).map l) (g := (firstRowFunctor n).map pt)
    ((cellsRowsIso X).inv.app (op ⦋N⦌)) (𝟙 _) (markTuple X proj)
    (leg_comp_markTuple X hl) ((point_comp_markTuple X hp).trans (Category.id_comp _).symm)

/-- If the projections are jointly bijective, the fibre over objects is the fibre over marks. -/
theorem isIso_rowToMarkFibre
    (hb : ∀ k d, Function.Bijective fun (z : (P.obj k).obj d) i => ((proj i).app k).app d z) :
    IsIso (rowToMarkFibre X hl hp) := by
  have hc : ∀ b, IsIso ((markTuple X proj).app b) := fun b => by
    have : ∀ d, IsIso (((markTuple X proj).app b).app d) := fun d =>
      (isIso_iff_bijective _).2 (((Equiv.piCongrRight fun _ : Fin (N + 1) =>
        (((cellsRowsIso X).app (op ⦋0⦌)).app b |>.app d).toEquiv.symm).bijective).comp (hb _ d))
    exact NatIso.isIso_of_isIso_app _
  have h : ∀ b, IsIso ((rowToMarkFibre X hl hp).app b) := fun b => by
    have := hc b
    have : IsIso (((cellsRowsIso X).inv.app (op ⦋N⦌)).app b) :=
      (((cellsRowsIso X).app (op ⦋N⦌)).app b).symm.isIso_hom
    have : IsIso ((𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u})) :
      (Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u}) ⟶ _).app b) :=
      inferInstanceAs (IsIso (𝟙 _))
    exact hoPullback.isIso_map (((cellsRowsIso X).inv.app (op ⦋N⦌)).app b)
      ((𝟙 ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u})) :
        (Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u}) ⟶ _).app b)
      ((markTuple X proj).app b) (congrArg (fun t => t.app b) (leg_comp_markTuple X hl))
      (congrArg (fun t => t.app b) ((point_comp_markTuple X hp).trans (Category.id_comp _).symm))
  exact NatIso.isIso_of_isIso_app _

/-- Every point of the pinned space with the marks of given objects comes from their fibre. -/
theorem exists_rowToMarkFibre_eq
    (hb : ∀ k d, Function.Bijective fun (z : (P.obj k).obj d) i => ((proj i).app k).app d z)
    {b : ℕ} (z : (((pinned (X.cells 1)) _⦋N⦌) _⦋b⦌) _⦋0⦌)
    (hz : pinnedMarks (X.cells 1) z = cellMark X ∘ x) :
    ∃ w, ((rowToMarkFibre X hl hp ≫ markFibreι (X.cells 1) (cellMark X ∘ x)).app
      (op ⦋b⦌)).app (op ⦋0⦌) w = z := by
  have := isIso_rowToMarkFibre X hl hp hb
  obtain ⟨w, hw⟩ := mem_range_markFibreι z hz
  refine ⟨((inv (rowToMarkFibre X hl hp)).app (op ⦋b⦌)).app (op ⦋0⦌) w, ?_⟩
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app, IsIso.inv_hom_id_assoc]
  exact hw

/-- The fibre over objects is bijective on classes of arrows with that of the pinned space. -/
theorem bijective_mapπ₀_rowToMarkFibre (hX : IsNFoldSegal X)
    (hb : ∀ k d, Function.Bijective fun (z : (P.obj k).obj d) i => ((proj i).app k).app d z)
    (s t : ((NUpleSimplicialSpace.zeroSlice (hoPullbackFunctor l pt)) _⦋0⦌) _⦋0⦌) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map
      (rowToMarkFibre X hl hp ≫ markFibreι (X.cells 1) (cellMark X ∘ x)) s t)) := by
  have := isIso_rowToMarkFibre X hl hp hb
  have hrows : ∀ a, IsSegalSpace ((X.cells 1).obj a) := fun a =>
    IsSegalSpace.of_iso ((cellsRowsIso X).app a).symm (by
      rw [firstRows_obj, ← slice_first_eq_zeroSlice]
      exact (hX.curry_obj a.unop).1 0 _)
  have i : IsIso (mapSpace.map (rowToMarkFibre X hl hp) s t) := by
    exact @hoPullback.isIso_map _ _ _ _ _ _ _ _ _ _ _ _ _
      (show IsIso ((rowToMarkFibre X hl hp).app (op ⦋1⦌)) by infer_instance)
      (show IsIso (𝟙 (Δ[0] : SSet.{u})) by infer_instance)
      (show IsIso (MonoidalCategoryStruct.tensorHom ((rowToMarkFibre X hl hp).app (op ⦋0⦌))
        ((rowToMarkFibre X hl hp).app (op ⦋0⦌))) by infer_instance) _ _
  rw [← mapSpace.map_comp]
  have e : SSet.mapπ₀ (mapSpace.map (rowToMarkFibre X hl hp) s t ≫
      mapSpace.map (markFibreι (X.cells 1) (cellMark X ∘ x)) _ _) =
      fun c => SSet.mapπ₀ (mapSpace.map (markFibreι (X.cells 1) (cellMark X ∘ x)) _ _)
        (SSet.mapπ₀ (mapSpace.map (rowToMarkFibre X hl hp) s t) c) := by
    refine funext fun c => ?_
    obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective c
    simp only [SSet.mapπ₀_mk, NatTrans.comp_app_apply]
  refine (congrArg Function.Bijective e).mpr ?_
  exact (bijective_mapπ₀_markFibreι hrows _ _ _).comp
    (isWeakEquivalence_of_isIso _).bijective_mapπ₀

section Naturality

variable (θ : ⦋M⦌ ⟶ ⦋N⦌) {P' : NUpleSimplicialSpace.{u} (n + 1)}
  {l' : X.curry.obj (op ⦋M⦌) ⟶ P'}
  {pt' : (Functor.const (Fin (n + 1) → SimplexCategory)ᵒᵖ).obj Δ[0] ⟶ P'}
  {proj' : Fin (M + 1) → (P' ⟶ X.curry.obj (op ⦋0⦌))}
  (hl' : ∀ i, l' ≫ proj' i = X.curry.map (SimplexCategory.const ⦋0⦌ ⦋M⦌ i).op)
  (hp' : ∀ i, pt' ≫ proj' i = X.objPoint (x (θ.toOrderHom i)))

/-- The maps of fibres over objects and over marks given by a simplicial operator agree. -/
theorem rowToMarkFibre_naturality (c : P ⟶ P') (h₁ : l ≫ c = X.curry.map θ.op ≫ l')
    (h₂ : pt ≫ c = 𝟙 _ ≫ pt') (hc : ∀ i, c ≫ proj' i = proj (θ.toOrderHom i)) :
    (firstRowFunctor n).map (hoPullbackFunctor.map (X.curry.map θ.op) (𝟙 _) c h₁ h₂) ≫
        rowToMarkFibre X (x := x ∘ θ.toOrderHom) hl' hp' =
      rowToMarkFibre X hl hp ≫ markFibreMap (X.cells 1) θ (cellMark X ∘ x) := by
  refine NatTrans.ext (funext fun b => ?_)
  refine hoPullback_map_square
    (hx := congrArg (fun t => ((firstRowFunctor n).map t).app b) h₁)
    (hy := congrArg (fun t => ((firstRowFunctor n).map t).app b) h₂)
    (hx' := congrArg (fun t => t.app b) ((vertexLeg (X.cells 1)).naturality θ.op).symm)
    (hy' := congrArg (fun t => t.app b) (marksPoint_markLeg_map (X.cells 1) θ (cellMark X ∘ x)))
    rfl rfl
    (congrArg (fun t => t.app b) (leg_comp_markTuple X hl'))
    (congrArg (fun t => t.app b)
      ((point_comp_markTuple X (x := x ∘ θ.toOrderHom) hp').trans (Category.id_comp _).symm))
    (congrArg (fun t => t.app b) (leg_comp_markTuple X hl))
    (congrArg (fun t => t.app b) ((point_comp_markTuple X hp).trans (Category.id_comp _).symm))
    ?_ ?_ ?_
  · exact congrArg (fun t => t.app b) ((cellsRowsIso X).inv.naturality θ.op)
  · rfl
  · exact vertexPower.hom_ext fun i => congrArg (fun t => ((firstRowFunctor n).map t).app b ≫
      ((cellsRowsIso X).inv.app (op ⦋0⦌)).app b) (hc i)

end Naturality

end Map

end CobordismLurie
