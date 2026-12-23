import Canon.HigherFusion.GappedBoundary.Proofs.BarResolution.ModuleMap
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerEdges

/-!
# Cells with one more index on a product with a constant module

Over a module that is one arrow, a 3-cell from the identity of the arrow to itself whose sides
are degenerate gives cells with one more index, constant away from the steps into the module.
Together with degenerate cells over a second module they give such cells over the product of the
two modules, and so over its image under a map.

## Main definitions

* `HigherFusion.moduleCut₂`: the map of segments that sends the vertices at `2` to the target.
* `HigherFusion.CornerCells.constant`, `HigherFusion.CornerCells.ofCell`,
  `HigherFusion.CornerCells.prod`, `HigherFusion.CornerCells.map`

## Main results

* `HigherFusion.CornerCells.isFixed_ofCell`: the cells are fixed where the cut is constant.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

variable {X : NUpleSimplicialSpace.{0} 3}

/-- Restricting twice along maps of indices in three directions. -/
theorem map_cubeHom_map {a a' a'' b b' b'' : ℕ} {J J' J'' : MultiSimplex 1}
    (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋a''⦌ ⟶ ⦋a'⦌) (φ : ⦋b'⦌ ⟶ ⦋b⦌) (φ' : ⦋b''⦌ ⟶ ⦋b'⦌) (ψ : J' ⟶ J)
    (ψ' : J'' ⟶ J') (x : (X.obj (op (cubeIndex a b J))) _⦋0⦌) :
    (X.map (cubeHom θ' φ' ψ').op).app (op ⦋0⦌) ((X.map (cubeHom θ φ ψ).op).app (op ⦋0⦌) x) =
      (X.map (cubeHom (θ' ≫ θ) (φ' ≫ φ) (ψ' ≫ ψ)).op).app (op ⦋0⦌) x := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp (cubeHom θ φ ψ).op
    (cubeHom θ' φ' ψ').op) (op ⦋0⦌)) x).symm.trans ?_
  exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) x)
    (funext fun i => by induction i using Fin.cases with
      | zero => rfl
      | succ j => induction j using Fin.cases <;> rfl)

/-- Restricting along identities. -/
theorem map_cubeHom_id {a b : ℕ} {J : MultiSimplex 1}
    (x : (X.obj (op (cubeIndex a b J))) _⦋0⦌) :
    (X.map (cubeHom (𝟙 ⦋a⦌) (𝟙 ⦋b⦌) (𝟙 J)).op).app (op ⦋0⦌) x = x := by
  rw [show cubeHom (𝟙 ⦋a⦌) (𝟙 ⦋b⦌) (𝟙 J) = 𝟙 (cubeIndex a b J) from funext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ j => induction j using Fin.cases <;> rfl]
  simp

/-- The values at cells are natural, in three directions. -/
theorem map_cubeValue {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}
    (μ : S ⋙ discrete ⟶ (truncation 2 1).obj X) {a a' b b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌)
    (φ : ⦋b'⦌ ⟶ ⦋b⦌) (ψ : zeroIndex 1 ⟶ zeroIndex 1) (w : S.obj (op (biIndex a b))) :
    (X.map (cubeHom θ φ ψ).op).app (op ⦋0⦌) (cubeValue μ w) =
      cubeValue μ (S.map (biHom (K := biIndex a b) θ φ).op w) := by
  obtain rfl : ψ = 𝟙 _ := hom_zeroIndex_ext _ _
  have h₁ := const_unnestedMap_curry (μ := μ) θ w
  have e₁ : (X.map (cubeHom θ (𝟙 ⦋b⦌) (𝟙 (zeroIndex 1))).op).app (op ⦋0⦌) (cubeValue μ w) =
      cubeValue μ (S.map (biHom (K := biIndex a b) θ (𝟙 ⦋b⦌)).op w) := by
    have h₂ := congrArg SSet.yonedaEquiv ((SSet.const_comp _ _).symm.trans h₁)
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h₂
    refine Eq.trans ?_ h₂
    exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) (cubeValue μ w))
      (funext fun i => by induction i using Fin.cases with
        | zero => rfl
        | succ j => induction j using Fin.cases <;> rfl)
  have e₂ : ∀ u : S.obj (op (biIndex a' b)),
      (X.map (cubeHom (𝟙 ⦋a'⦌) φ (𝟙 (zeroIndex 1))).op).app (op ⦋0⦌) (cubeValue μ u) =
        cubeValue μ (S.map (biHom (K := biIndex a' b) (𝟙 ⦋a'⦌) φ).op u) := fun u => by
    have h : unnestedMap X a' b ≫ (X.curry.obj (op ⦋a'⦌)).map ((consFunctor 1).map ((φ, 𝟙 _) :
        ((⦋b'⦌, zeroIndex 1) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
          (⦋b⦌, zeroIndex 1))).op =
        ((truncation 2 1).obj X).map (biHom (K := biIndex a' b) (𝟙 ⦋a'⦌) φ).op ≫
          unnestedMap X a' b' := by
      rw [← cancel_mono (nestedMap X a' b'), Category.assoc, nestedMap_snd, ← Category.assoc,
        unnestedMap_nestedMap, Category.id_comp, Category.assoc, unnestedMap_nestedMap,
        Category.comp_id]
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _).trans
      (congrArg ((unnestedMap X a' b').app (op ⦋0⦌))
        (ConcreteCategory.congr_hom (NatTrans.congr_app (μ.naturality _) (op ⦋0⦌)) u).symm))
    exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) (cubeValue μ u))
      (funext fun i => by induction i using Fin.cases with
        | zero => rfl
        | succ j => induction j using Fin.cases <;> rfl)
  have e := map_cubeHom_map θ (𝟙 ⦋a'⦌) (𝟙 ⦋b⦌) φ (𝟙 (zeroIndex 1)) (𝟙 _) (cubeValue μ w)
  rw [e₁, e₂, ← Functor.map_comp_apply, ← op_comp, Category.id_comp, Category.comp_id,
    Category.id_comp] at e
  refine e.symm.trans (congrArg (fun t => cubeValue μ (S.map (Quiver.Hom.op t) w)) ?_)
  exact funext fun i => match i with
    | 0 => Category.id_comp θ
    | 1 => Category.comp_id φ

/-- The map of segments of a cell that sends the vertices at `2` to the target. -/
abbrev moduleCut₂ {a b : ℕ} (w : rightModuleCells₂.obj (op (biIndex a b))) : ⦋a⦌ ⟶ ⦋1⦌ :=
  BarResolution.moduleCut (K := cubeIndex a b (zeroIndex 1)) ⟨w.1, w.2⟩

/-- The cut is natural. -/
theorem comp_moduleCut₂ {a a' b b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (φ : ⦋b'⦌ ⟶ ⦋b⦌)
    (w : rightModuleCells₂.obj (op (biIndex a b))) :
    θ ≫ moduleCut₂ w = moduleCut₂ (rightModuleCells₂.map (biHom (K := biIndex a b) θ φ).op w) :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

/-- The cut is constant where the first and the last object agree. -/
theorem moduleCut₂_eq_comp {a b : ℕ} (w : rightModuleCells₂.obj (op (biIndex a b)))
    (h : (gridOf w).obj 0 = (gridOf w).obj (Fin.last a)) :
    moduleCut₂ w = SimplexCategory.const ⦋a⦌ ⦋0⦌ 0 ≫
      SimplexCategory.const ⦋0⦌ ⦋1⦌ ((moduleCut₂ w).toOrderHom 0) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  have e : (gridOf w).obj i = (gridOf w).obj 0 := le_antisymm
    (((gridOf w).obj_monotone (Fin.le_last i)).trans h.symm.le)
    ((gridOf w).obj_monotone (Fin.zero_le _))
  exact (congrArg (fun t : Fin 3 => if t = 2 then (1 : Fin 2) else 0) e :)

namespace CornerCells

variable {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}

/-- **The degenerate cells.** -/
def constant (μ : S ⋙ discrete ⟶ (truncation 2 1).obj X) : CornerCells μ where
  cell {a b J} w _ _ :=
    (X.map (cubeHom (𝟙 ⦋a⦌) (𝟙 ⦋b⦌) (toZero J)).op).app (op ⦋0⦌) (cubeValue μ w)
  cell_map θ φ ψ w f g := by
    rw [map_cubeHom_map, Category.comp_id, Category.comp_id, ← map_cubeValue μ θ φ (𝟙 _) w,
      map_cubeHom_map, Category.id_comp, Category.id_comp, Category.comp_id]
    exact congrArg (fun t => (X.map (cubeHom θ φ t).op).app (op ⦋0⦌) (cubeValue μ w))
      (hom_zeroIndex_ext _ _)
  cell_zero w f g := by
    rw [hom_zeroIndex_ext (toZero (zeroIndex 1)) (𝟙 _), map_cubeHom_id]
  cell_vertex _ _ _ _ := rfl

/-- Degenerate cells are fixed. -/
theorem isFixed_constant (μ : S ⋙ discrete ⟶ (truncation 2 1).obj X) {a b : ℕ}
    (w : S.obj (op (biIndex a b))) (f : ⦋b⦌ ⟶ ⦋1⦌) : (constant μ).IsFixed w f :=
  rfl

/-- **The cells of a 3-cell with degenerate sides over one arrow.** -/
def ofCell (κ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X)
    (v : (X.obj (op (cubeIndex 1 0 (zeroIndex 1)))) _⦋0⦌)
    (hκ : ∀ {a b : ℕ} (w : rightModuleCells₂.obj (op (biIndex a b))), cubeValue κ w =
      (X.map (cubeHom (moduleCut₂ w) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) (𝟙 _)).op).app (op ⦋0⦌) v)
    (ε : (X.obj (op (cubeIndex 1 1 edgeLevel))) _⦋0⦌)
    (hc : ∀ g : zeroIndex 1 ⟶ edgeLevel, (X.map (cubeHom (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) g).op).app (op ⦋0⦌) ε =
      (X.map (cubeHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 _)).op).app (op ⦋0⦌) v)
    (hb : ∀ r, (X.map (cubeHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)
        (𝟙 edgeLevel)).op).app (op ⦋0⦌) ε =
      (X.map (cubeHom (𝟙 ⦋1⦌) (𝟙 ⦋0⦌) (toZero edgeLevel)).op).app (op ⦋0⦌) v)
    (ha : ∀ i, (X.map (cubeHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋1⦌)
        (𝟙 edgeLevel)).op).app (op ⦋0⦌) ε =
      (X.map (cubeHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
        (toZero edgeLevel)).op).app (op ⦋0⦌) v) :
    CornerCells κ where
  cell w f g := (X.map (cubeHom (moduleCut₂ w) f g).op).app (op ⦋0⦌) ε
  cell_map θ φ ψ w f g := by
    rw [map_cubeHom_map, comp_moduleCut₂ θ φ w]
  cell_zero {a b} w f g := by
    rw [hκ w, ← Category.comp_id (moduleCut₂ w), ← Category.comp_id f,
      ← Category.id_comp g, ← map_cubeHom_map, hc, map_cubeHom_map]
    exact congrArg (fun t => (X.map (cubeHom (moduleCut₂ w ≫ 𝟙 _) t (𝟙 _ ≫ 𝟙 _)).op).app (op ⦋0⦌) v)
      (Subsingleton.elim _ _)
  cell_vertex {a b J} w f g hf := by
    rw [hκ w, map_cubeHom_map, Category.id_comp, Category.id_comp, Category.comp_id]
    rcases hf with rfl | ⟨r, rfl⟩
    · rw [SimplexCategory.eq_const_of_zero (moduleCut₂ w),
        ← Category.id_comp (SimplexCategory.const ⦋0⦌ ⦋1⦌ _), ← Category.comp_id f,
        ← Category.comp_id g, ← map_cubeHom_map, ha, map_cubeHom_map]
      exact congrArg₂ (fun s t => (X.map (cubeHom _ s t).op).app (op ⦋0⦌) v)
        (Subsingleton.elim _ _) (hom_zeroIndex_ext _ _)
    · rw [show SimplexCategory.const ⦋b⦌ ⦋1⦌ r = SimplexCategory.const ⦋b⦌ ⦋0⦌ 0 ≫
          SimplexCategory.const ⦋0⦌ ⦋1⦌ r from SimplexCategory.Hom.ext _ _ rfl,
        ← Category.comp_id (moduleCut₂ w), ← Category.comp_id g, ← map_cubeHom_map, hb,
        map_cubeHom_map]
      exact congrArg₂ (fun s t => (X.map (cubeHom _ s t).op).app (op ⦋0⦌) v)
        (Subsingleton.elim _ _) (hom_zeroIndex_ext _ _)

/-- The cells of a 3-cell are fixed where the cut is constant. -/
theorem isFixed_ofCell {κ : rightModuleCells₂ ⋙ discrete ⟶ (truncation 2 1).obj X}
    {v : (X.obj (op (cubeIndex 1 0 (zeroIndex 1)))) _⦋0⦌} {hκ} {ε} {hc} {hb} {ha} {a b : ℕ}
    (w : rightModuleCells₂.obj (op (biIndex a b))) (f : ⦋b⦌ ⟶ ⦋1⦌)
    (h : (gridOf w).obj 0 = (gridOf w).obj (Fin.last a)) :
    (ofCell κ v hκ ε hc hb ha).IsFixed w f := by
  refine Eq.trans ?_ (congrArg ((X.map _).app (op ⦋0⦌)) (hκ w).symm)
  change (X.map (cubeHom (moduleCut₂ w) f (𝟙 edgeLevel)).op).app (op ⦋0⦌) ε = _
  rw [map_cubeHom_map, Category.id_comp, Category.id_comp, Category.comp_id,
    moduleCut₂_eq_comp w h, ← Category.comp_id f, ← Category.comp_id (𝟙 edgeLevel),
    ← map_cubeHom_map, ha, map_cubeHom_map]
  exact congrArg₂ (fun s t => (X.map (cubeHom _ s t).op).app (op ⦋0⦌) v)
    (Subsingleton.elim _ _) (hom_zeroIndex_ext _ _)

variable {Y : NUpleSimplicialSpace.{0} 3} {μ : S ⋙ discrete ⟶ (truncation 2 1).obj X}

/-- A map carries the value at a cell to that of the composite. -/
theorem cubeValue_comp_map (G : X ⟶ Y) {a b : ℕ} (w : S.obj (op (biIndex a b))) :
    cubeValue (μ ≫ (truncation 2 1).map G) w =
      (G.app (op (cubeIndex a b (zeroIndex 1)))).app (op ⦋0⦌) (cubeValue μ w) := by
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality _) (op ⦋0⦌)) _).symm

/-- **The image of cells under a map.** -/
def map (E : CornerCells μ) (G : X ⟶ Y) : CornerCells (μ ≫ (truncation 2 1).map G) where
  cell w f g := (G.app _).app (op ⦋0⦌) (E.cell w f g)
  cell_map θ φ ψ w f g := by
    rw [← E.cell_map θ φ ψ w f g]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality _) (op ⦋0⦌)) _).symm
  cell_zero w f g := by
    rw [E.cell_zero, cubeValue_comp_map]
  cell_vertex w f g hf := by
    rw [E.cell_vertex w f g hf, cubeValue_comp_map]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality _) (op ⦋0⦌)) _

/-- Images of fixed cells are fixed. -/
theorem IsFixed.map {E : CornerCells μ} (G : X ⟶ Y) {a b : ℕ} {w : S.obj (op (biIndex a b))}
    {f : ⦋b⦌ ⟶ ⦋1⦌} (h : E.IsFixed w f) : (E.map G).IsFixed w f := by
  refine (congrArg ((G.app _).app (op ⦋0⦌)) h).trans ?_
  rw [cubeValue_comp_map]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (G.naturality _) (op ⦋0⦌)) _

/-- The product of two maps of cells. -/
abbrev pairCells (μ : S ⋙ discrete ⟶ (truncation 2 1).obj X)
    (ν : S ⋙ discrete ⟶ (truncation 2 1).obj Y) :
    S ⋙ discrete ⟶ (truncation 2 1).obj (X ⊗ Y) where
  app k := lift (μ.app k) (ν.app k)
  naturality k k' φ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))).trans
        ((μ.naturality φ).trans (((congrArg (· ≫ _) (lift_fst _ _)).symm.trans
          (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) ((fst X Y).naturality _).symm).trans
            (Category.assoc _ _ _).symm)))
    · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))).trans
        ((ν.naturality φ).trans (((congrArg (· ≫ _) (lift_snd _ _)).symm.trans
          (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) ((snd X Y).naturality _).symm).trans
            (Category.assoc _ _ _).symm)))

/-- **The product of two families of cells.** -/
def prod (E : CornerCells μ) {ν : S ⋙ discrete ⟶ (truncation 2 1).obj Y} (E' : CornerCells ν) :
    CornerCells (pairCells μ ν) where
  cell w f g := (E.cell w f g, E'.cell w f g)
  cell_map θ φ ψ w f g := Prod.ext (E.cell_map θ φ ψ w f g) (E'.cell_map θ φ ψ w f g)
  cell_zero w f g := Prod.ext (E.cell_zero w f g) (E'.cell_zero w f g)
  cell_vertex w f g hf := Prod.ext (E.cell_vertex w f g hf) (E'.cell_vertex w f g hf)

/-- A product of fixed cells is fixed. -/
theorem IsFixed.prod {E : CornerCells μ} {ν : S ⋙ discrete ⟶ (truncation 2 1).obj Y}
    {E' : CornerCells ν} {a b : ℕ} {w : S.obj (op (biIndex a b))} {f : ⦋b⦌ ⟶ ⦋1⦌}
    (h : E.IsFixed w f) (h' : E'.IsFixed w f) : (E.prod E').IsFixed w f :=
  Prod.ext h h'

end CornerCells

end HigherFusion
