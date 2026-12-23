import Canon.HigherCat.ArrowSpace
import Canon.HigherCat.Truncation
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellFillers
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellIndex
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.FillersAt

/-!
# Cells of a truncation as points of spaces of arrows

For a space with three indices, the level of its truncation at a pair of numbers is a level of
the space curried twice. So a cell with given vertices in the first direction is a point of a
space of arrows, and the space of arrows maps to the fillers over these vertices; so do the
spaces of composites between three objects.

## Main definitions

* `HigherFusion.nestedMap a b`: the level curried twice, as a level of the truncation.
* `HigherFusion.IsOver μ o w`: the cell has the given objects as vertices.
* `HigherFusion.ObjectsSpan X o`: a span whose fibres are the cells over given objects.
* `HigherFusion.ObjectsSpan.cellsAt`: its fibre, in the fillers at a cell.
* `HigherFusion.arrowsSpan`, `HigherFusion.compsSpan`: the spans of the arrows between two
  objects and of the composites between three.

## Main results

* `HigherFusion.ObjectsSpan.cellsAt_map`, `cellsAt_comap`: naturality in the two numbers.
* `HigherFusion.ObjectsSpan.isComponentInclusion_cellsAt`, `exists_cellsAt_eq`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

/-- The index of the arrows with some steps. -/
abbrev arrowIndex (b : ℕ) : MultiSimplex 2 :=
  (consFunctor 1).obj (⦋b⦌, zeroIndex 1)

/-- An index of the truncation, as one of the space curried twice. -/
def nestHom (a b : ℕ) : (appendZeroFunctor 2 1).obj (biIndex a b) ⟶
    (consFunctor 2).obj (⦋a⦌, (consFunctor 1).obj (⦋b⦌, zeroIndex 1)) :=
  fun i => eqToHom (by fin_cases i <;> rfl)

/-- An index of the space curried twice, as one of the truncation. -/
def nestInv (a b : ℕ) : (consFunctor 2).obj (⦋a⦌, (consFunctor 1).obj (⦋b⦌, zeroIndex 1)) ⟶
    (appendZeroFunctor 2 1).obj (biIndex a b) :=
  fun i => eqToHom (by fin_cases i <;> rfl)

/-- The vertices in the first direction of an index. -/
def rowFst (a b : ℕ) : (rowIndex 0).obj (biIndex a b) ⟶ biIndex 0 b :=
  fun i => eqToHom (by fin_cases i <;> rfl)

/-- The vertices in the second direction of an index. -/
def rowSnd (a b : ℕ) : (rowIndex 1).obj (biIndex a b) ⟶ biIndex a 0 :=
  fun i => eqToHom (by fin_cases i <;> rfl)

theorem rowFst_comp (a b : ℕ) (v : Fin (a + 1)) :
    rowFst a b ≫ biHom (K := biIndex a b) (SimplexCategory.const ⦋0⦌ ⦋a⦌ v) (𝟙 ⦋b⦌) =
      rowVertex (0 : Fin 2) (biIndex a b) v :=
  funext fun i => by fin_cases i <;> rfl

theorem rowSnd_comp (a b : ℕ) (v : Fin (b + 1)) :
    rowSnd a b ≫ biHom (K := biIndex a b) (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ v) =
      rowVertex (1 : Fin 2) (biIndex a b) v :=
  funext fun i => by fin_cases i <;> rfl

theorem rowIndex_map_comp_rowFst {a b a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (φ : ⦋b'⦌ ⟶ ⦋b⦌) :
    (rowIndex 0).map (biHom (K := biIndex a b) θ φ) ≫ rowFst a b =
      rowFst a' b' ≫ biHom (K := biIndex 0 b) (𝟙 ⦋0⦌) φ :=
  funext fun i => by fin_cases i <;> rfl

theorem rowIndex_map_comp_rowSnd {a b a' b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (φ : ⦋b'⦌ ⟶ ⦋b⦌) :
    (rowIndex 1).map (biHom (K := biIndex a b) θ φ) ≫ rowSnd a b =
      rowSnd a' b' ≫ biHom (K := biIndex a 0) θ (𝟙 ⦋0⦌) :=
  funext fun i => by fin_cases i <;> rfl

variable (X : NUpleSimplicialSpace.{0} 3)

/-- A level of a space with three indices curried twice, as a level of its truncation. -/
def nestedMap (a b : ℕ) :
    (X.curry.obj (op ⦋a⦌)).obj (op ((consFunctor 1).obj (⦋b⦌, zeroIndex 1))) ⟶
      ((truncation 2 1).obj X).obj (op (biIndex a b)) :=
  X.map (nestHom a b).op

/-- A level of the truncation, as a level curried twice. -/
def unnestedMap (a b : ℕ) : ((truncation 2 1).obj X).obj (op (biIndex a b)) ⟶
    (X.curry.obj (op ⦋a⦌)).obj (op ((consFunctor 1).obj (⦋b⦌, zeroIndex 1))) :=
  X.map (nestInv a b).op

theorem nestedMap_unnestedMap (a b : ℕ) : nestedMap X a b ≫ unnestedMap X a b = 𝟙 _ :=
  (X.map_comp _ _).symm.trans ((congrArg (fun t => X.map (Quiver.Hom.op t))
    (funext fun i => by fin_cases i <;> rfl : nestInv a b ≫ nestHom a b = 𝟙 _)).trans (X.map_id _))

theorem unnestedMap_nestedMap (a b : ℕ) : unnestedMap X a b ≫ nestedMap X a b = 𝟙 _ :=
  (X.map_comp _ _).symm.trans ((congrArg (fun t => X.map (Quiver.Hom.op t))
    (funext fun i => by fin_cases i <;> rfl : nestHom a b ≫ nestInv a b = 𝟙 _)).trans (X.map_id _))

instance (a b : ℕ) : IsIso (nestedMap X a b) :=
  ⟨_, nestedMap_unnestedMap X a b, unnestedMap_nestedMap X a b⟩

/-- The identification is natural in the first number. -/
theorem nestedMap_fst {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (b : ℕ) :
    (X.curry.map θ.op).app (op ((consFunctor 1).obj (⦋b⦌, zeroIndex 1))) ≫ nestedMap X a' b =
      nestedMap X a b ≫
        ((truncation 2 1).obj X).map (biHom (K := biIndex a b) θ (𝟙 ⦋b⦌)).op :=
  (X.map_comp _ _).symm.trans ((congrArg X.map (Quiver.Hom.unop_inj
    (funext fun i => by fin_cases i <;> rfl))).trans (X.map_comp _ _))

/-- The identification is natural in the second number. -/
theorem nestedMap_snd (a : ℕ) {b b' : ℕ} (φ : ⦋b'⦌ ⟶ ⦋b⦌) :
    (X.curry.obj (op ⦋a⦌)).map ((consFunctor 1).map ((φ, 𝟙 _) :
        ((⦋b'⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
          (⦋b⦌, zeroIndex 1))).op ≫ nestedMap X a b' =
      nestedMap X a b ≫
        ((truncation 2 1).obj X).map (biHom (K := biIndex a b) (𝟙 ⦋a⦌) φ).op :=
  (X.map_comp _ _).symm.trans ((congrArg X.map (Quiver.Hom.unop_inj
    (funext fun i => by fin_cases i <;> rfl))).trans (X.map_comp _ _))

variable {X} {S : (MultiSimplex 2)ᵒᵖ ⥤ Type} (μ : S ⋙ discrete ⟶ (truncation 2 1).obj X)

/-- A cell has given objects as its vertices in the first direction: over each, its value is
degenerate on the object. -/
def IsOver {a b : ℕ} (o : Fin (a + 1) → X.Obj) (w : S.obj (op (biIndex a b))) : Prop :=
  ∀ v, (nestedMap X 0 b).app (op ⦋0⦌)
      ((X.map (toZero ((consFunctor 2).obj
        (⦋0⦌, (consFunctor 1).obj (⦋b⦌, zeroIndex 1)))).op).app (op ⦋0⦌) (o v)) =
    (μ.app (op (biIndex 0 b))).app (op ⦋0⦌)
      (S.map (biHom (K := biIndex a b) (SimplexCategory.const ⦋0⦌ ⦋a⦌ v) (𝟙 ⦋b⦌)).op w)

/-- The objects of a cell are those of its restrictions. -/
theorem IsOver.map {a b b' : ℕ} {o : Fin (a + 1) → X.Obj} {w : S.obj (op (biIndex a b))}
    (hw : IsOver μ o w) (φ : ⦋b'⦌ ⟶ ⦋b⦌) :
    IsOver μ o (S.map (biHom (K := biIndex a b) (𝟙 ⦋a⦌) φ).op w) := by
  intro v
  have e : biHom (K := biIndex a b') (SimplexCategory.const ⦋0⦌ ⦋a⦌ v) (𝟙 ⦋b'⦌) ≫
      biHom (K := biIndex a b) (𝟙 ⦋a⦌) φ = biHom (K := biIndex 0 b) (𝟙 ⦋0⦌) φ ≫
        biHom (K := biIndex a b) (SimplexCategory.const ⦋0⦌ ⦋a⦌ v) (𝟙 ⦋b⦌) :=
    funext fun i => by fin_cases i <;> rfl
  rw [← Functor.map_comp_apply, ← op_comp, e, op_comp, Functor.map_comp_apply]
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (μ.naturality (biHom (K := biIndex 0 b) (𝟙 ⦋0⦌) φ).op) (op ⦋0⦌)) _).symm
  refine Eq.trans ?_ (congrArg ((((truncation 2 1).obj X).map _).app (op ⦋0⦌)) (hw v))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (NatTrans.congr_app (nestedMap_snd X 0 φ) (op ⦋0⦌)) _)
  refine congrArg ((nestedMap X 0 b').app (op ⦋0⦌)) ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _)
    (op ⦋0⦌)) (o v))
  exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) (o v)) (hom_zeroIndex_ext _ _)

variable {a b : ℕ} {o : Fin (a + 1) → X.Obj} {w : S.obj (op (biIndex a b))}

/-- The vertices of a level, through the identifications. -/
theorem curry_const_corner (v : Fin (a + 1)) :
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op).app
        (op ((consFunctor 1).obj (⦋b⦌, zeroIndex 1))) ≫ nestedMap X 0 b ≫
        ((truncation 2 1).obj X).map (rowFst a b).op =
      nestedMap X a b ≫
        ((truncation 2 1).obj X).map (rowVertex (0 : Fin 2) (biIndex a b) v).op := by
  rw [← Category.assoc, nestedMap_fst, Category.assoc, ← Functor.map_comp, ← op_comp, rowFst_comp]

/-- The degenerate object, through the identifications, is the vertex of the value. -/
theorem const_corner (hw : IsOver μ o w) (v : Fin (a + 1)) :
    (X.objPoint (o v)).app (op ((consFunctor 1).obj (⦋b⦌, zeroIndex 1))) ≫ nestedMap X 0 b ≫
        ((truncation 2 1).obj X).map (rowFst a b).op =
      SSet.const ((((truncation 2 1).obj X).map (rowVertex (0 : Fin 2) (biIndex a b) v).op).app
        (op ⦋0⦌) ((μ.app (op (biIndex a b))).app (op ⦋0⦌) w)) := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  refine (congrArg ((((truncation 2 1).obj X).map (rowFst a b).op).app (op ⦋0⦌)) (hw v)).trans ?_
  rw [← rowFst_comp a b v, op_comp, Functor.map_comp, NatTrans.comp_app_apply]
  exact congrArg ((((truncation 2 1).obj X).map (rowFst a b).op).app (op ⦋0⦌))
    (ConcreteCategory.congr_hom (NatTrans.congr_app (μ.naturality _) (op ⦋0⦌)) w)

/-- The objects of a restriction in the first direction. -/
theorem IsOver.comap {a a' b : ℕ} {o : Fin (a + 1) → X.Obj} {w : S.obj (op (biIndex a b))}
    (hw : IsOver μ o w) (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    IsOver μ (fun v => o (θ.toOrderHom v))
      (S.map (biHom (K := biIndex a b) θ (𝟙 ⦋b⦌)).op w) := by
  intro v
  have e : biHom (K := biIndex a' b) (SimplexCategory.const ⦋0⦌ ⦋a'⦌ v) (𝟙 ⦋b⦌) ≫
      biHom (K := biIndex a b) θ (𝟙 ⦋b⦌) =
        biHom (K := biIndex a b) (SimplexCategory.const ⦋0⦌ ⦋a⦌ (θ.toOrderHom v)) (𝟙 ⦋b⦌) :=
    funext fun i => by fin_cases i <;> rfl
  rw [← Functor.map_comp_apply, ← op_comp, e]
  exact hw (θ.toOrderHom v)

/-- A cell of another map with the same vertices has the same objects. -/
theorem IsOver.of_app_eq {μ μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X} {a b : ℕ}
    {o : Fin (a + 1) → X.Obj} {w : S.obj (op (biIndex a b))}
    (h : μ.app (op (biIndex 0 b)) = μ'.app (op (biIndex 0 b))) (hw : IsOver μ o w) :
    IsOver μ' o w :=
  fun v => h ▸ hw v

/-- A factor of a tensor power of the objects, as a vertex of a cell. -/
abbrev corner (a b : ℕ) {C : SSet.{0}}
    (pr : C ⟶ (X.curry.obj (op ⦋0⦌)).obj (op ((consFunctor 1).obj (⦋b⦌, zeroIndex 1)))) :
    C ⟶ ((truncation 2 1).obj X).obj (op ((rowIndex 0).obj (biIndex a b))) :=
  pr ≫ nestedMap X 0 b ≫ ((truncation 2 1).obj X).map (rowFst a b).op

/-- Restricting a vertex of a cell in the second direction. -/
theorem corner_map {a a' b b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (φ : ⦋b'⦌ ⟶ ⦋b⦌) {C : SSet.{0}}
    (pr : C ⟶ (X.curry.obj (op ⦋0⦌)).obj (op ((consFunctor 1).obj (⦋b⦌, zeroIndex 1)))) :
    corner a b pr ≫
        ((truncation 2 1).obj X).map ((rowIndex 0).map (biHom (K := biIndex a b) θ φ)).op =
      corner a' b' (pr ≫ (X.curry.obj (op ⦋0⦌)).map ((consFunctor 1).map ((φ, 𝟙 _) :
        ((⦋b'⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
          (⦋b⦌, zeroIndex 1))).op) := by
  simp only [corner, Category.assoc]
  rw [← Functor.map_comp, ← op_comp, rowIndex_map_comp_rowFst, op_comp, Functor.map_comp,
    ← Category.assoc, ← Category.assoc ((X.curry.obj _).map _), nestedMap_snd]
  simp only [Category.assoc]

/-- A cospan whose homotopy fibre consists of the cells over given objects: their vertices are
read by the projections. -/
structure ObjectsSpan (X : NUpleSimplicialSpace.{0} 3) {a : ℕ} (o : Fin (a + 1) → X.Obj) where
  /-- The space of vertices. -/
  base : NUpleSimplicialSpace.{0} 2
  /-- The vertices of a cell. -/
  vertices : X.curry.obj (op ⦋a⦌) ⟶ base
  /-- The objects. -/
  objects : (Functor.const _).obj Δ[0] ⟶ base
  /-- One vertex. -/
  proj : Fin (a + 1) → (base ⟶ X.curry.obj (op ⦋0⦌))
  vertices_proj : ∀ v, vertices ≫ proj v = X.curry.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ v).op
  objects_proj : ∀ v, objects ≫ proj v = X.objPoint (o v)
  /-- At every level the space of vertices is the families of vertices. -/
  proj_incl : ∀ b, IsComponentInclusion
    (vertexPower.lift (op ⦋a⦌) fun v => (proj v).app (op (arrowIndex b)))

namespace ObjectsSpan

variable {a b : ℕ} {o : Fin (a + 1) → X.Obj} (N : ObjectsSpan X o)
  (w : S.obj (op (biIndex a b))) (hw : IsOver μ o w)

/-- The space of cells over the objects. -/
abbrev space : NUpleSimplicialSpace.{0} 2 :=
  hoPullbackFunctor N.vertices N.objects

/-- A vertex of a point, as a vertex of a cell. -/
abbrev projCorner (b : ℕ) (v : Fin (a + 1)) :
    N.base.obj (op (arrowIndex b)) ⟶
      ((truncation 2 1).obj X).obj (op ((rowIndex 0).obj (biIndex a b))) :=
  corner a b ((N.proj v).app (op (arrowIndex b)))

/-- The vertices of a point over a cell. -/
theorem projCorner_fst (v : Fin (a + 1)) :
    N.vertices.app _ ≫ N.projCorner b v =
      nestedMap X a b ≫
        ((truncation 2 1).obj X).map (rowVertex (0 : Fin 2) (biIndex a b) v).op :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (NatTrans.congr_app (N.vertices_proj v) (op (arrowIndex b)))).trans (curry_const_corner v))

include hw in
/-- The objects of a point over a cell. -/
theorem projCorner_snd (v : Fin (a + 1)) :
    N.objects.app _ ≫ N.projCorner b v =
      SSet.const ((((truncation 2 1).obj X).map (rowVertex (0 : Fin 2) (biIndex a b) v).op).app
        (op ⦋0⦌) ((μ.app (op (biIndex a b))).app (op ⦋0⦌) w)) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (NatTrans.congr_app (N.objects_proj v) (op (arrowIndex b)))).trans (const_corner μ hw v))

/-- **The cells over the objects, in the fillers at a cell.** -/
def cellsAt : N.space.obj (op (arrowIndex b)) ⟶ (arrowFillers μ).obj (op (biIndex a b)) :=
  fillersAt 0 μ w (ι := nestedMap X a b) (π := fun v : Fin (a + 1) => N.projCorner b v)
    N.projCorner_fst (projCorner_snd μ N w hw)

/-- A vertex power of isomorphisms, for the vertices of a cell. -/
theorem isComponentInclusion_projCorners :
    IsComponentInclusion (vertexPower.lift (op ⦋a⦌) fun v => N.projCorner b v) := by
  have hr : IsIso (rowFst a b) := (CategoryTheory.isIso_pi_iff _).2 fun i => by
    unfold rowFst; infer_instance
  have : IsIso (((truncation 2 1).obj X).map (rowFst a b).op) := Functor.map_isIso _ _
  exact isComponentInclusion_familyLift (N.proj_incl b) fun _ => .of_isIso _

/-- The cells over the objects are a union of components of the fillers. -/
theorem isComponentInclusion_cellsAt : IsComponentInclusion (cellsAt μ N w hw) :=
  isComponentInclusion_fillersAt _ _ _ _ _ (.of_isIso _) N.isComponentInclusion_projCorners

/-- **The values of maps with the same vertices are cells over the objects.** -/
theorem exists_cellsAt_eq (ν : S ⋙ discrete ⟶ (truncation 2 1).obj X)
    (hν : μ ≫ rowsMap 0 _ = ν ≫ rowsMap 0 _) :
    ∃ v, (cellsAt μ N w hw).app (op ⦋0⦌) v =
      ((fillerLift (rowsMap 0 _) μ ν hν).app (op (biIndex a b))).app (op ⦋0⦌) w :=
  exists_fillersAt_eq 0 μ w (π := fun v : Fin (a + 1) => N.projCorner b v)
    N.projCorner_fst (projCorner_snd μ N w hw) N.isComponentInclusion_projCorners ν hν
    ⟨_, ConcreteCategory.congr_hom (NatTrans.congr_app (unnestedMap_nestedMap X a b) (op ⦋0⦌)) _⟩

/-- **The maps are natural in the second number.** -/
theorem cellsAt_map {b' : ℕ} (φ : ⦋b'⦌ ⟶ ⦋b⦌) :
    N.space.map ((consFunctor 1).map ((φ, 𝟙 _) :
        ((⦋b'⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
          (⦋b⦌, zeroIndex 1))).op ≫
        cellsAt μ N (S.map (biHom (K := biIndex a b) (𝟙 ⦋a⦌) φ).op w) (hw.map μ φ) =
      cellsAt μ N w hw ≫
        (arrowFillers μ).map (biHom (K := biIndex a b) (𝟙 ⦋a⦌) φ).op := by
  refine fillersAt_naturality 0 μ w _ _ _ _ rfl N.projCorner_fst
    (projCorner_snd μ N _ (hw.map μ φ)) _ _ (nestedMap_snd X a φ) ?_
    (NatTrans.naturality _ _).symm (NatTrans.naturality _ _).symm
  show ∀ v : Fin (a + 1), _
  intro v
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((N.proj v).naturality _))).trans
    (corner_map (a := a) (a' := a) (𝟙 ⦋a⦌) φ ((N.proj v).app _)).symm

/-- A map of spans over a map of the first number. -/
structure Map {a' : ℕ} {o' : Fin (a' + 1) → X.Obj} (N : ObjectsSpan X o) (N' : ObjectsSpan X o')
    (θ : ⦋a'⦌ ⟶ ⦋a⦌) where
  /-- The map on the vertices. -/
  base : N.base ⟶ N'.base
  base_proj : ∀ v, base ≫ N'.proj v = N.proj (θ.toOrderHom v)
  vertices_base : N.vertices ≫ base = X.curry.map θ.op ≫ N'.vertices
  objects_base : N.objects ≫ base = 𝟙 _ ≫ N'.objects

/-- The map of the spaces of cells. -/
abbrev Map.spaceMap {a' : ℕ} {o' : Fin (a' + 1) → X.Obj} {N' : ObjectsSpan X o'}
    {θ : ⦋a'⦌ ⟶ ⦋a⦌} (F : Map N N' θ) : N.space ⟶ N'.space :=
  hoPullbackFunctor.map (X.curry.map θ.op) (𝟙 _) F.base F.vertices_base F.objects_base

/-- **The maps are natural in the first number.** -/
theorem cellsAt_comap {a' : ℕ} {o' : Fin (a' + 1) → X.Obj} {N' : ObjectsSpan X o'}
    {θ : ⦋a'⦌ ⟶ ⦋a⦌} (F : Map N N' θ)
    (hw' : IsOver μ o' (S.map (biHom (K := biIndex a b) θ (𝟙 ⦋b⦌)).op w)) :
    (F.spaceMap).app (op (arrowIndex b)) ≫
        cellsAt μ N' (S.map (biHom (K := biIndex a b) θ (𝟙 ⦋b⦌)).op w) hw' =
      cellsAt μ N w hw ≫
        (arrowFillers μ).map (biHom (K := biIndex a b) θ (𝟙 ⦋b⦌)).op := by
  refine fillersAt_naturality 0 μ w _ _ _ _ rfl N'.projCorner_fst
    (projCorner_snd μ N' _ hw') _ _ (nestedMap_fst X θ b) ?_
    (NatTrans.congr_app F.vertices_base (op (arrowIndex b)))
    (NatTrans.congr_app F.objects_base (op (arrowIndex b)))
  show ∀ v : Fin (a' + 1), _
  intro v
  have e : (X.curry.obj (op ⦋0⦌)).map ((consFunctor 1).map ((𝟙 ⦋b⦌, 𝟙 _) :
      ((⦋b⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
        (⦋b⦌, zeroIndex 1))).op = 𝟙 _ :=
    (congrArg (fun t => (X.curry.obj (op ⦋0⦌)).map (Quiver.Hom.op t))
      ((consFunctor 1).map_id _)).trans ((X.curry.obj (op ⦋0⦌)).map_id _)
  refine Eq.trans ?_
    (corner_map (a := a) (a' := a') θ (𝟙 ⦋b⦌) ((N.proj (θ.toOrderHom v)).app _)).symm
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (NatTrans.congr_app (F.base_proj v) _).trans
    ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) e.symm))

end ObjectsSpan

section Spans

variable (x y z : X.Obj)

/-- **The arrows between two objects are the cells over them.** -/
abbrev arrowsSpan : ObjectsSpan X (a := 1) ![x, y] where
  base := X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌)
  vertices := lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
  objects := lift (X.objPoint x) (X.objPoint y)
  proj := ![fst _ _, snd _ _]
  vertices_proj := fun v : Fin 2 => by fin_cases v <;> simp
  objects_proj := fun v : Fin 2 => by fin_cases v <;> simp
  proj_incl b := by
    refine (congrArg IsComponentInclusion ?_).mpr
      (isComponentInclusion_pairs ((X.curry.obj (op ⦋0⦌)).obj (op (arrowIndex b))))
    exact congrArg (vertexPower.lift (op ⦋1⦌)) (funext fun v : Fin 2 => by fin_cases v <;> rfl)

/-- **The composites between three objects are the cells over them.** -/
abbrev compsSpan : ObjectsSpan X (a := 2) ![x, y, z] where
  base := X.curry.obj (op ⦋0⦌) ⊗ (X.curry.obj (op ⦋0⦌) ⊗ X.curry.obj (op ⦋0⦌))
  vertices := lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))
  objects := lift (X.objPoint x) (lift (X.objPoint y) (X.objPoint z))
  proj := ![fst _ _, snd _ _ ≫ fst _ _, snd _ _ ≫ snd _ _]
  vertices_proj := fun v : Fin 3 => by fin_cases v <;> simp
  objects_proj := fun v : Fin 3 => by fin_cases v <;> simp
  proj_incl b := by
    refine (congrArg IsComponentInclusion ?_).mpr
      (isComponentInclusion_triples ((X.curry.obj (op ⦋0⦌)).obj (op (arrowIndex b))))
    exact congrArg (vertexPower.lift (op ⦋2⦌)) (funext fun v : Fin 3 => by fin_cases v <;> rfl)

end Spans

end HigherFusion
