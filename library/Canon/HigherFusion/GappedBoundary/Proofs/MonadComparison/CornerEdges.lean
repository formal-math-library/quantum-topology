import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerCongruence
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellComposites
import Canon.Lemmas.HigherCat.EdgeImage

/-!
# Endomorphisms from cells with one more index

Let a map of the cells into the first two indices be extended by cells in three indices, one for
each cell, each map of its second index to `⦋1⦌` and each index of 3-morphisms over the interval,
naturally and restricting to the map where the last index has no steps. At a cell with one step
such a cell is an endomorphism of its value, and the maps of charts carry these to one another.

## Main definitions

* `HigherFusion.cornerFibrePoint`: a point of a homotopy fibre with constant paths.
* `HigherFusion.CornerCells`: the cells.
* `HigherFusion.CornerCells.endo`: the endomorphism.

## Main results

* `HigherFusion.CornerCells.endo_of_isFixed`: fixed cells give identities.
* `HigherFusion.CornerCells.carries_comap`, `HigherFusion.CornerCells.exists_carries_vcomp`: the
  endomorphisms over composites.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace CobordismLow.DualLink
open Canon (MultiSimplex)

noncomputable section

namespace HigherFusion

section FibrePoint

variable {J : Type} [SmallCategory J] {L C L' C' : J ⥤ SSet.{0}} {f : L ⟶ C}
  {g : (Functor.const J).obj Δ[0] ⟶ C} {f' : L' ⟶ C'} {g' : (Functor.const J).obj Δ[0] ⟶ C'}

/-- **A point of a homotopy fibre with constant paths.** -/
def cornerFibrePoint {j : J} (x : (L.obj j) _⦋0⦌)
    (hx : SSet.const x ≫ f.app j = 𝟙 _ ≫ g.app j) : ((hoPullbackFunctor f g).obj j) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift hx)

/-- Equal points give one point of the fibre. -/
theorem fibrePoint_congr {j : J} {x x' : (L.obj j) _⦋0⦌} (e : x = x')
    (hx : SSet.const x ≫ f.app j = 𝟙 _ ≫ g.app j)
    (hx' : SSet.const x' ≫ f.app j = 𝟙 _ ≫ g.app j) :
    cornerFibrePoint x hx = cornerFibrePoint x' hx' := by
  subst e
  rfl

/-- A restricted point lies over the restricted base. -/
theorem const_map_comp {j j' : J} (φ : j ⟶ j') (x : (L.obj j) _⦋0⦌)
    (hx : SSet.const x ≫ f.app j = 𝟙 _ ≫ g.app j) :
    SSet.const ((L.map φ).app _ x) ≫ f.app j' = 𝟙 _ ≫ g.app j' := by
  rw [← SSet.const_comp, Category.assoc, f.naturality, reassoc_of% hx, ← g.naturality]
  rfl

/-- The restriction of a point of the fibre. -/
theorem map_fibrePoint {j j' : J} (φ : j ⟶ j') (x : (L.obj j) _⦋0⦌)
    (hx : SSet.const x ≫ f.app j = 𝟙 _ ≫ g.app j) :
    ((hoPullbackFunctor f g).map φ).app _ (cornerFibrePoint x hx) =
      cornerFibrePoint ((L.map φ).app _ x) (const_map_comp φ x hx) :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    ((hoPullback.lift_map hx _ _ _ (f.naturality φ).symm (g.naturality φ).symm).trans
      (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _))))

/-- The image of a point of the fibre under a map of cospans. -/
theorem hoPullbackFunctor.map_fibrePoint (p : L ⟶ L') (c : C ⟶ C') (h₁ : f ≫ c = p ≫ f')
    (h₂ : g ≫ c = 𝟙 _ ≫ g') {j : J} (x : (L.obj j) _⦋0⦌)
    (hx : SSet.const x ≫ f.app j = 𝟙 _ ≫ g.app j)
    (hx' : SSet.const ((p.app j).app _ x) ≫ f'.app j = 𝟙 _ ≫ g'.app j) :
    ((hoPullbackFunctor.map p (𝟙 _) c h₁ h₂).app j).app _ (cornerFibrePoint x hx) =
      cornerFibrePoint ((p.app j).app _ x) hx' :=
  (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    ((hoPullback.lift_map hx _ _ _ (NatTrans.congr_app h₁ j) (NatTrans.congr_app h₂ j)).trans
      (hoPullback.lift_congr _ (SSet.const_comp _ _) (Category.comp_id _))))

end FibrePoint

/-- The functor of a map sends an endomorphism given by an edge to that given by its image. -/
theorem eqToHom_comp_map_homOfEdge {V V' : NUpleSimplicialSpace.{0} (0 + 1)} (f : V ⟶ V')
    {x : V.Obj} {x' : V'.Obj} (hx : objMap f x = x') {e : (V.zeroSlice _⦋1⦌) _⦋0⦌}
    (hs : edgeSource _ e = V.objZero x) (ht : edgeTarget _ e = V.objZero x)
    {e' : (V'.zeroSlice _⦋1⦌) _⦋0⦌}
    (he : (f.app (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))).app (op ⦋0⦌) e = e')
    (hs' : edgeSource _ e' = V'.objZero x') (ht' : edgeTarget _ e' = V'.objZero x') :
    eqToHom (congrArg hoCat.mk hx).symm ≫ (hoCat.map f).map (hoCat.homOfEdge e hs ht) =
      hoCat.homOfEdge e' hs' ht' ≫ eqToHom (congrArg hoCat.mk hx).symm := by
  subst hx he
  obtain ⟨hs'', ht'', k⟩ := hoCat.exists_map_homOfEdge_eq f e hs ht
  exact (Category.id_comp _).trans (k.trans (Category.comp_id _).symm)

/-- The one level of the last index with an edge. -/
abbrev edgeLevel : MultiSimplex 1 :=
  (consFunctor 0).obj (⦋1⦌, zeroIndex 0)

variable {X : NUpleSimplicialSpace.{0} 3} {S : (MultiSimplex 2)ᵒᵖ ⥤ Type}

/-- An index in three directions. -/
abbrev cubeIndex (a b : ℕ) (J : MultiSimplex 1) : MultiSimplex 3 :=
  (consFunctor 2).obj (⦋a⦌, (consFunctor 1).obj (⦋b⦌, J))

/-- A map of indices in three directions. -/
abbrev cubeHom {a a' b b' : ℕ} {J J' : MultiSimplex 1} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (φ : ⦋b'⦌ ⟶ ⦋b⦌)
    (ψ : J' ⟶ J) : cubeIndex a' b' J' ⟶ cubeIndex a b J :=
  (consFunctor 2).map ((θ, (consFunctor 1).map ((φ, ψ) :
      ((⦋b'⦌, J') : SimplexCategory × MultiSimplex 1) ⟶ (⦋b⦌, J))) :
    ((⦋a'⦌, (consFunctor 1).obj (⦋b'⦌, J')) : SimplexCategory × MultiSimplex 2) ⟶
      (⦋a⦌, (consFunctor 1).obj (⦋b⦌, J)))

/-- The value at a cell, with no steps in the last index. -/
abbrev cubeValue (μ : S ⋙ discrete ⟶ (truncation 2 1).obj X) {a b : ℕ}
    (w : S.obj (op (biIndex a b))) : (X.obj (op (cubeIndex a b (zeroIndex 1)))) _⦋0⦌ :=
  (unnestedMap X a b).app (op ⦋0⦌) ((μ.app (op (biIndex a b))).app (op ⦋0⦌) w)

/-- The ends of a cell with one step. -/
abbrev stepEnds {a : ℕ} {o : Fin (a + 1) → X.Obj} (N : ObjectsSpan X o) :
    N.space.curry.obj (op ⦋1⦌) ⟶ N.space.curry.obj (op ⦋0⦌) ⊗ N.space.curry.obj (op ⦋0⦌) :=
  lift (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- Two rows, as a point of the ends. -/
abbrev stepRows {a : ℕ} {o : Fin (a + 1) → X.Obj} (N : ObjectsSpan X o) (A T : N.space.Obj) :
    (Functor.const _).obj Δ[0] ⟶ N.space.curry.obj (op ⦋0⦌) ⊗ N.space.curry.obj (op ⦋0⦌) :=
  lift (N.space.objPoint A) (N.space.objPoint T)

/-- Cells in three indices over a map, one for each cell, each map of its second index to `⦋1⦌`
and each index over the interval. -/
structure CornerCells (μ : S ⋙ discrete ⟶ (truncation 2 1).obj X) where
  /-- The cell. -/
  cell : ∀ {a b : ℕ} {J : MultiSimplex 1}, S.obj (op (biIndex a b)) → (⦋b⦌ ⟶ ⦋1⦌) →
    (J ⟶ edgeLevel) → (X.obj (op (cubeIndex a b J))) _⦋0⦌
  cell_map : ∀ {a a' b b' : ℕ} {J J' : MultiSimplex 1} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (φ : ⦋b'⦌ ⟶ ⦋b⦌)
    (ψ : J' ⟶ J) (w : S.obj (op (biIndex a b))) (f : ⦋b⦌ ⟶ ⦋1⦌) (g : J ⟶ edgeLevel),
    (X.map (cubeHom θ φ ψ).op).app (op ⦋0⦌) (cell w f g) =
      cell (S.map (biHom (K := biIndex a b) θ φ).op w) (φ ≫ f) (ψ ≫ g)
  cell_zero : ∀ {a b : ℕ} (w : S.obj (op (biIndex a b))) (f : ⦋b⦌ ⟶ ⦋1⦌)
    (g : zeroIndex 1 ⟶ edgeLevel), cell w f g = cubeValue μ w
  cell_vertex : ∀ {a b : ℕ} {J : MultiSimplex 1} (w : S.obj (op (biIndex a b)))
    (f : ⦋b⦌ ⟶ ⦋1⦌) (g : J ⟶ edgeLevel), a = 0 ∨ (∃ r, f = SimplexCategory.const ⦋b⦌ ⦋1⦌ r) →
    cell w f g = (X.map (cubeHom (𝟙 ⦋a⦌) (𝟙 ⦋b⦌) (toZero J)).op).app (op ⦋0⦌) (cubeValue μ w)

namespace CornerCells

variable {μ : S ⋙ discrete ⟶ (truncation 2 1).obj X} (E : CornerCells μ) {a b : ℕ}
  {J : MultiSimplex 1} {o : Fin (a + 1) → X.Obj}

/-- The cells at a cell and a map of the second index are degenerate on the value. -/
def IsFixed (w : S.obj (op (biIndex a b))) (f : ⦋b⦌ ⟶ ⦋1⦌) : Prop :=
  E.cell w f (𝟙 edgeLevel) =
    (X.map (cubeHom (𝟙 ⦋a⦌) (𝟙 ⦋b⦌) (toZero edgeLevel)).op).app (op ⦋0⦌) (cubeValue μ w)

/-- Restricting the first index of a cell to a vertex gives the object. -/
theorem cell_fst_vertex (w : S.obj (op (biIndex a b))) (hw : IsOver μ o w) (f : ⦋b⦌ ⟶ ⦋1⦌)
    (g : J ⟶ edgeLevel) (v : Fin (a + 1)) :
    (X.map (cubeHom (SimplexCategory.const ⦋0⦌ ⦋a⦌ v) (𝟙 ⦋b⦌) (𝟙 J)).op).app (op ⦋0⦌)
        (E.cell w f g) =
      (X.map (toZero (cubeIndex 0 b J)).op).app (op ⦋0⦌) (o v) := by
  refine (E.cell_map _ _ _ w f g).trans ((E.cell_vertex _ _ _ (.inl rfl)).trans ?_)
  refine (congrArg (fun t => (X.map _).app (op ⦋0⦌) ((unnestedMap X 0 b).app (op ⦋0⦌) t))
    (hw v).symm).trans ?_
  refine (congrArg ((X.map _).app (op ⦋0⦌)) (ConcreteCategory.congr_hom
    (NatTrans.congr_app (nestedMap_unnestedMap X 0 b) (op ⦋0⦌)) _)).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _) (op ⦋0⦌)) _).symm.trans ?_
  exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) (o v)) (hom_zeroIndex_ext _ _)

/-- Cells over the objects of a cell whose vertices separate lie in the space of cells. -/
def HasCells (N : ObjectsSpan X o) : Prop :=
  ∀ (b : ℕ) (J : MultiSimplex 1) (x : (X.obj (op (cubeIndex a b J))) _⦋0⦌),
    (∀ v, (X.map (cubeHom (SimplexCategory.const ⦋0⦌ ⦋a⦌ v) (𝟙 ⦋b⦌) (𝟙 J)).op).app (op ⦋0⦌) x =
      (X.map (toZero (cubeIndex 0 b J)).op).app (op ⦋0⦌) (o v)) →
    (SSet.const x : (Δ[0] : SSet.{0}) ⟶ _) ≫
        N.vertices.app (op ((consFunctor 1).obj (⦋b⦌, J))) =
      𝟙 _ ≫ N.objects.app (op ((consFunctor 1).obj (⦋b⦌, J)))

variable {N : ObjectsSpan X o} (hN : HasCells N)

include hN in
/-- A cell lies over the objects. -/
theorem const_cell_vertices (w : S.obj (op (biIndex a b))) (hw : IsOver μ o w) (f : ⦋b⦌ ⟶ ⦋1⦌)
    (g : J ⟶ edgeLevel) :
    (SSet.const (E.cell w f g) : (Δ[0] : SSet.{0}) ⟶ _) ≫
        N.vertices.app (op ((consFunctor 1).obj (⦋b⦌, J))) =
      𝟙 _ ≫ N.objects.app (op ((consFunctor 1).obj (⦋b⦌, J))) :=
  hN b J _ fun v => E.cell_fst_vertex w hw f g v

/-- **The cell, over its objects.** -/
def cellAt (w : S.obj (op (biIndex a b))) (hw : IsOver μ o w) (f : ⦋b⦌ ⟶ ⦋1⦌)
    (g : J ⟶ edgeLevel) : (N.space.obj (op ((consFunctor 1).obj (⦋b⦌, J)))) _⦋0⦌ :=
  cornerFibrePoint (E.cell w f g) (E.const_cell_vertices hN w hw f g)

/-- The cell restricted in the last two indices. -/
theorem map_cellAt {b' : ℕ} {J' : MultiSimplex 1} (w : S.obj (op (biIndex a b)))
    (hw : IsOver μ o w) (f : ⦋b⦌ ⟶ ⦋1⦌) (g : J ⟶ edgeLevel) (φ : ⦋b'⦌ ⟶ ⦋b⦌) (ψ : J' ⟶ J) :
    (N.space.map ((consFunctor 1).map ((φ, ψ) :
        ((⦋b'⦌, J') : SimplexCategory × MultiSimplex 1) ⟶ (⦋b⦌, J))).op).app (op ⦋0⦌)
        (E.cellAt hN w hw f g) =
      E.cellAt hN (S.map (biHom (K := biIndex a b) (𝟙 ⦋a⦌) φ).op w) (hw.map μ φ) (φ ≫ f)
        (ψ ≫ g) :=
  (map_fibrePoint (f := N.vertices) (g := N.objects) _ (E.cell w f g)
    (E.const_cell_vertices hN w hw f g)).trans
      (fibrePoint_congr (f := N.vertices) (g := N.objects) (E.cell_map (𝟙 ⦋a⦌) φ ψ w f g) _ _)

/-- The cell with no steps in the last index is the value. -/
theorem cellAt_zero (w : S.obj (op (biIndex a b))) (hw : IsOver μ o w) (f : ⦋b⦌ ⟶ ⦋1⦌)
    (g : zeroIndex 1 ⟶ edgeLevel) : E.cellAt hN w hw f g = N.valueAt μ w hw :=
  fibrePoint_congr (f := N.vertices) (g := N.objects) (E.cell_zero w f g) _
    (N.const_unnestedMap_vertices μ w hw)

/-- A fixed cell is degenerate on the value. -/
theorem cellAt_vertex (w : S.obj (op (biIndex a b))) (hw : IsOver μ o w) (f : ⦋b⦌ ⟶ ⦋1⦌)
    (g : J ⟶ edgeLevel) (hf : a = 0 ∨ ∃ r, f = SimplexCategory.const ⦋b⦌ ⦋1⦌ r) :
    E.cellAt hN w hw f g = (N.space.map ((consFunctor 1).map ((𝟙 ⦋b⦌, toZero J) :
        ((⦋b⦌, J) : SimplexCategory × MultiSimplex 1) ⟶ (⦋b⦌, zeroIndex 1))).op).app (op ⦋0⦌)
      (N.valueAt μ w hw) :=
  (fibrePoint_congr (f := N.vertices) (g := N.objects) (E.cell_vertex w f g hf) _
    (const_map_comp (f := N.vertices) (g := N.objects) _ (cubeValue μ w)
      (N.const_unnestedMap_vertices μ w hw))).trans
    (map_fibrePoint (f := N.vertices) (g := N.objects) _ (cubeValue μ w)
      (N.const_unnestedMap_vertices μ w hw)).symm

section Steps

variable (w : S.obj (op (biIndex a 1))) (hw : IsOver μ o w) {A T : N.space.Obj}
  (hA : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w) A)
  (hT : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w) T)

/-- A row in every level of the last index. -/
theorem cellAt_row {u : S.obj (op (biIndex a 0))} {P : N.space.Obj} (hP : IsRow μ N u P)
    (f : ⦋0⦌ ⟶ ⦋1⦌) (g : J ⟶ edgeLevel) :
    E.cellAt hN u hP.1 f g =
      (N.space.map (toZero ((consFunctor 1).obj (⦋0⦌, J))).op).app (op ⦋0⦌) P := by
  refine (E.cellAt_vertex hN u hP.1 f g (.inr ⟨f.toOrderHom 0,
    SimplexCategory.eq_const_of_zero f⟩)).trans ?_
  refine (congrArg ((N.space.map _).app (op ⦋0⦌)) (hP.objZero_eq hP.1).symm).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (N.space.map_comp _ _) (op ⦋0⦌))
    P).symm.trans ?_
  exact congrArg (fun t => (N.space.map (Quiver.Hom.op t)).app (op ⦋0⦌) P) (hom_zeroIndex_ext _ _)

include hA hT in
/-- The cell at a step has the rows as its ends. -/
theorem const_cellAt_ends (f : ⦋1⦌ ⟶ ⦋1⦌) (g : J ⟶ edgeLevel) :
    (SSet.const (E.cellAt hN w hw f g) : (Δ[0] : SSet.{0}) ⟶ _) ≫
      (lift (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op J) =
    𝟙 _ ≫ (lift (N.space.objPoint A) (N.space.objPoint T)).app (op J) := by
  have key : ∀ (r : Fin 2) (P : N.space.Obj),
      IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)).op w) P →
      (SSet.const (E.cellAt hN w hw f g) : (Δ[0] : SSet.{0}) ⟶ _) ≫
        (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app (op J) =
      (N.space.objPoint P).app (op J) := fun r P hP => by
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    exact (E.map_cellAt hN w hw f g (SimplexCategory.const ⦋0⦌ ⦋1⦌ r) (𝟙 J)).trans
      (E.cellAt_row hN hP _ _)
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact (Category.assoc _ _ _).trans (key 0 A hA)
  · exact (Category.assoc _ _ _).trans (key 1 T hT)

/-- The cell at a step, between its rows. -/
def arrowAt (f : ⦋1⦌ ⟶ ⦋1⦌) (g : J ⟶ edgeLevel) :
    ((N.space.homSpace A T).obj (op J)) _⦋0⦌ :=
  cornerFibrePoint (E.cellAt hN w hw f g) (E.const_cellAt_ends hN w hw hA hT f g)

/-- The cell at a step restricted in the last index. -/
theorem map_arrowAt {J' : MultiSimplex 1} (f : ⦋1⦌ ⟶ ⦋1⦌) (g : J ⟶ edgeLevel) (ψ : J' ⟶ J) :
    ((N.space.homSpace A T).map ψ.op).app (op ⦋0⦌) (E.arrowAt hN w hw hA hT f g) =
      E.arrowAt hN w hw hA hT f (ψ ≫ g) := by
  refine (map_fibrePoint (f := stepEnds N) (g := stepRows N A T) _ (E.cellAt hN w hw f g)
    (E.const_cellAt_ends hN w hw hA hT f g)).trans
      (fibrePoint_congr (f := stepEnds N) (g := stepRows N A T) ?_ _ _)
  refine (E.map_cellAt hN w hw f g (𝟙 ⦋1⦌) ψ).trans
    (fibrePoint_congr (f := N.vertices) (g := N.objects) ?_ _ _)
  rw [show (biHom (K := biIndex a 1) (𝟙 ⦋a⦌) (𝟙 ⦋1⦌)).op = 𝟙 (op (biIndex a 1)) from
    congrArg Quiver.Hom.op (funext fun i => by fin_cases i <;> rfl),
    Functor.map_id_apply, Category.id_comp]

/-- With no steps in the last index it is the value of the first map. -/
theorem arrowAt_zero {μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X}
    (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k) (f : ⦋1⦌ ⟶ ⦋1⦌)
    (g : zeroIndex 1 ⟶ edgeLevel) :
    E.arrowAt hN w hw hA hT f g = (pairsChart μ μ' h N w hw A T hA hT).self := by
  have e : E.cellAt hN w hw f g = N.valueAt μ w hw := E.cellAt_zero hN w hw f g
  refine Eq.trans ?_ (pairsChart_self μ N h w hw hA hT).symm
  show SSet.yonedaEquiv (hoPullback.lift _) = _
  exact congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ (congrArg SSet.const e) rfl)

variable {μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X}
  (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)

/-- A vertex of the edge at a step. -/
theorem map_arrowAt_vertex (f : ⦋1⦌ ⟶ ⦋1⦌)
    (ψ : (consFunctor 0).obj (⦋0⦌, zeroIndex 0) ⟶ edgeLevel) :
    ((N.space.homSpace A T).map ψ.op).app (op ⦋0⦌) (E.arrowAt hN w hw hA hT f (𝟙 edgeLevel)) =
      (N.space.homSpace A T).objZero (pairsChart μ μ' h N w hw A T hA hT).self := by
  refine (E.map_arrowAt hN w hw hA hT f _ ψ).trans ?_
  have e : toZero _ ≫ fromZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) ≫ ψ = ψ ≫ 𝟙 edgeLevel := by
    rw [← Category.assoc, toZero_fromZero _ fun i => by fin_cases i; rfl, Category.id_comp,
      Category.comp_id]
  rw [← e, ← E.map_arrowAt hN w hw hA hT f _ (toZero _), E.arrowAt_zero hN w hw hA hT h]
  rfl

/-- **The endomorphism of the value at a step.** -/
def endo (f : ⦋1⦌ ⟶ ⦋1⦌) :
    hoCat.mk (pairsChart μ μ' h N w hw A T hA hT).self ⟶
      hoCat.mk (pairsChart μ μ' h N w hw A T hA hT).self :=
  hoCat.homOfEdge (X := N.space.homSpace A T) (E.arrowAt hN w hw hA hT f (𝟙 edgeLevel))
    (E.map_arrowAt_vertex hN w hw hA hT h f _) (E.map_arrowAt_vertex hN w hw hA hT h f _)

/-- **Fixed cells give identities.** -/
theorem endo_of_isFixed (f : ⦋1⦌ ⟶ ⦋1⦌) (hf : E.IsFixed w f) :
    E.endo hN w hw hA hT h f = 𝟙 _ := by
  let V := N.space.homSpace A T
  have e : E.arrowAt hN w hw hA hT f (𝟙 edgeLevel) =
      (V.map (toZero edgeLevel).op).app (op ⦋0⦌) (pairsChart μ μ' h N w hw A T hA hT).self := by
    rw [← E.arrowAt_zero hN w hw hA hT h f (fromZero edgeLevel)]
    refine Eq.trans ?_ (E.map_arrowAt hN w hw hA hT f _ (toZero edgeLevel)).symm
    have ec : E.cell w f (𝟙 edgeLevel) =
        E.cell w f (toZero edgeLevel ≫ fromZero edgeLevel) := by
      rw [hf, ← E.cell_zero w f (fromZero edgeLevel), E.cell_map,
        show (biHom (K := biIndex a 1) (𝟙 ⦋a⦌) (𝟙 ⦋1⦌)).op = 𝟙 (op (biIndex a 1)) from
          congrArg Quiver.Hom.op (funext fun i => by fin_cases i <;> rfl),
        Functor.map_id_apply, Category.id_comp]
    exact fibrePoint_congr (f := stepEnds N) (g := stepRows N A T)
      (fibrePoint_congr (f := N.vertices) (g := N.objects) ec _ _) _ _
  have k : (V.zeroSlice.σ 0).app (op ⦋0⦌)
      (V.objZero (pairsChart μ μ' h N w hw A T hA hT).self) =
      E.arrowAt hN w hw hA hT f (𝟙 edgeLevel) := by
    rw [e]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (V.map_comp _ _) (op ⦋0⦌))
      _).symm.trans ?_
    exact congrArg (fun t => (V.map (Quiver.Hom.op t)).app (op ⦋0⦌) _) (hom_zeroIndex_ext _ _)
  refine (hoCat.homOfEdge_congr V k.symm _ _ ?_ ?_).trans (hoCat.homOfEdge_σ V _ _ _ _)
  · exact mapSpace.edgeSource_σ _ _
  · exact mapSpace.edgeTarget_σ _ _

section Comap

variable {a' : ℕ} {o' : Fin (a' + 1) → X.Obj} {N' : ObjectsSpan X o'} {θ : ⦋a'⦌ ⟶ ⦋a⦌}
  (F : ObjectsSpan.Map N N' θ) (hN' : HasCells N') {w' : S.obj (op (biIndex a' 1))}
  (hw₁ : IsOver μ o' w') {A' T' : N'.space.Obj}
  (hA' : IsRow μ N' (S.map (biHom (K := biIndex a' 1) (𝟙 ⦋a'⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w') A')
  (hT' : IsRow μ N' (S.map (biHom (K := biIndex a' 1) (𝟙 ⦋a'⦌)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w') T')
  (eA : objMap F.spaceMap A = A') (eT : objMap F.spaceMap T = T')

/-- A map of spans carries the cell at a step to that at the restriction. -/
theorem homSpaceMapOfEq_arrowAt (hw' : S.map (biHom (K := biIndex a 1) θ (𝟙 ⦋1⦌)).op w = w')
    (f : ⦋1⦌ ⟶ ⦋1⦌) (g : J ⟶ edgeLevel) :
    ((homSpaceMapOfEq F.spaceMap eA eT).app (op J)).app (op ⦋0⦌)
        (E.arrowAt hN w hw hA hT f g) = E.arrowAt hN' w' hw₁ hA' hT' f g := by
  subst hw'
  have ec : (((curryMap F.spaceMap).app (op ⦋1⦌)).app (op J)).app (op ⦋0⦌)
      (E.cellAt hN w hw f g) = E.cellAt hN' _ hw₁ f g := by
    have e : ((X.curry.map θ.op).app (op ((consFunctor 1).obj (⦋1⦌, J)))).app (op ⦋0⦌)
        (E.cell w f g) = E.cell (S.map (biHom (K := biIndex a 1) θ (𝟙 ⦋1⦌)).op w) f g := by
      refine Eq.trans ?_ ((E.cell_map θ (𝟙 ⦋1⦌) (𝟙 J) w f g).trans
        (by rw [Category.id_comp, Category.id_comp]))
      exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) (E.cell w f g))
        (congrArg (fun t => (consFunctor 2).map
          ((θ, t) : ((⦋a'⦌, (consFunctor 1).obj (⦋1⦌, J)) : SimplexCategory × MultiSimplex 2) ⟶
            (⦋a⦌, (consFunctor 1).obj (⦋1⦌, J))))
          ((consFunctor 1).map_id (⦋1⦌, J)).symm)
    refine (hoPullbackFunctor.map_fibrePoint (f := N.vertices) (g := N.objects)
      (f' := N'.vertices) (g' := N'.objects) (X.curry.map θ.op) F.base F.vertices_base
      F.objects_base (E.cell w f g) (E.const_cell_vertices hN w hw f g) ?_).trans
        (fibrePoint_congr (f := N'.vertices) (g := N'.objects) e _ _)
    exact (congrArg (fun t => (SSet.const t : (Δ[0] : SSet.{0}) ⟶ _) ≫ _) e).trans
      (E.const_cell_vertices hN' _ hw₁ f g)
  refine (hoPullbackFunctor.map_fibrePoint (f := stepEnds N) (g := stepRows N A T)
    (f' := stepEnds N') (g' := stepRows N' A' T') ((curryMap F.spaceMap).app (op ⦋1⦌)) _ _ _
    (E.cellAt hN w hw f g) (E.const_cellAt_ends hN w hw hA hT f g) ?_).trans
      (fibrePoint_congr (f := stepEnds N') (g := stepRows N' A' T') ec _ _)
  exact (congrArg (fun t => (SSet.const t : (Δ[0] : SSet.{0}) ⟶ _) ≫ _) ec).trans
    (E.const_cellAt_ends hN' _ hw₁ hA' hT' f g)

/-- **The endomorphisms restrict in the first index.** -/
theorem carries_comap (hw' : S.map (biHom (K := biIndex a 1) θ (𝟙 ⦋1⦌)).op w = w')
    (f : ⦋1⦌ ⟶ ⦋1⦌) :
    ClassChart.Carries (C := pairsChart μ μ' h N w hw A T hA hT)
      (C' := pairsChart μ μ' h N' w' hw₁ A' T' hA' hT') (homSpaceMapOfEq F.spaceMap eA eT)
      (E.endo hN w hw hA hT h f) (E.endo hN' w' hw₁ hA' hT' h f) :=
  let hs := ClassChart.objMap_self (C := pairsChart μ μ' h N w hw A T hA hT)
    (C' := pairsChart μ μ' h N' w' hw₁ A' T' hA' hT') hw' (homSpaceMapOfEq F.spaceMap eA eT)
    (pairsChart_comap μ μ' h N w hw A T hA hT F hw' hw₁ hA' hT' eA eT)
  ⟨hs, eqToHom_comp_map_homOfEdge _ hs _ _
    (E.homSpaceMapOfEq_arrowAt hN w hw hA hT F hN' hw₁ hA' hT' eA eT hw' f _) _ _⟩

end Comap

end Steps

section Vertical

variable {μ' : S ⋙ discrete ⟶ (truncation 2 1).obj X}
  (h : ∀ k, k.unop 0 = ⦋0⦌ ∨ k.unop 1 = ⦋0⦌ → μ.app k = μ'.app k)

variable (v : S.obj (op (biIndex a 2))) (hv : IsOver μ o v) {A T U : N.space.Obj}
  (hA : IsRow μ N (S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)).op v) A)
  (hT : IsRow μ N (S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)).op v) T)
  (hU : IsRow μ N (S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌)
    (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)).op v) U)

variable (N) in
/-- The vertices of a cell with two steps. -/
abbrev tripleEnds : N.space.curry.obj (op ⦋2⦌) ⟶
    N.space.curry.obj (op ⦋0⦌) ⊗ (N.space.curry.obj (op ⦋0⦌) ⊗ N.space.curry.obj (op ⦋0⦌)) :=
  lift (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
    (lift (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
      (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))

variable (A T U) in
/-- Three rows, as a point of the vertices. -/
abbrev tripleRows : (Functor.const _).obj Δ[0] ⟶
    N.space.curry.obj (op ⦋0⦌) ⊗ (N.space.curry.obj (op ⦋0⦌) ⊗ N.space.curry.obj (op ⦋0⦌)) :=
  lift (N.space.objPoint A) (lift (N.space.objPoint T) (N.space.objPoint U))

include hA hT hU in
/-- The cell at two steps has the rows as its vertices. -/
theorem const_cellAt_triple (f : ⦋2⦌ ⟶ ⦋1⦌) (g : J ⟶ edgeLevel) :
    (SSet.const (E.cellAt hN v hv f g) : (Δ[0] : SSet.{0}) ⟶ _) ≫ (tripleEnds N).app (op J) =
      𝟙 _ ≫ (tripleRows A T U).app (op J) := by
  have key : ∀ (r : Fin 3) (P : N.space.Obj),
      IsRow μ N (S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌)
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ r)).op v) P →
      (SSet.const (E.cellAt hN v hv f g) : (Δ[0] : SSet.{0}) ⟶ _) ≫
        (N.space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ r).op).app (op J) =
      (N.space.objPoint P).app (op J) := fun r P hP => by
    refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
    exact (E.map_cellAt hN v hv f g (SimplexCategory.const ⦋0⦌ ⦋2⦌ r) (𝟙 J)).trans
      (E.cellAt_row hN hP _ _)
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · exact (Category.assoc _ _ _).trans (key 0 A hA)
  · exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans (key 1 T hT)
  · exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans (key 2 U hU)

/-- The cell at two steps, between its rows. -/
def tripleAt (f : ⦋2⦌ ⟶ ⦋1⦌) (g : J ⟶ edgeLevel) :
    ((N.space.compSpace A T U).obj (op J)) _⦋0⦌ :=
  cornerFibrePoint (E.cellAt hN v hv f g) (E.const_cellAt_triple hN v hv hA hT hU f g)

/-- The cell at two steps restricted in the last index. -/
theorem map_tripleAt {J' : MultiSimplex 1} (f : ⦋2⦌ ⟶ ⦋1⦌) (g : J ⟶ edgeLevel) (ψ : J' ⟶ J) :
    ((N.space.compSpace A T U).map ψ.op).app (op ⦋0⦌) (E.tripleAt hN v hv hA hT hU f g) =
      E.tripleAt hN v hv hA hT hU f (ψ ≫ g) := by
  refine (map_fibrePoint (f := tripleEnds N) (g := tripleRows A T U) _ (E.cellAt hN v hv f g)
    (E.const_cellAt_triple hN v hv hA hT hU f g)).trans
      (fibrePoint_congr (f := tripleEnds N) (g := tripleRows A T U) ?_ _ _)
  refine (E.map_cellAt hN v hv f g (𝟙 ⦋2⦌) ψ).trans
    (fibrePoint_congr (f := N.vertices) (g := N.objects) ?_ _ _)
  rw [show (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) (𝟙 ⦋2⦌)).op = 𝟙 (op (biIndex a 2)) from
    congrArg Quiver.Hom.op (funext fun i => by fin_cases i <;> rfl),
    Functor.map_id_apply, Category.id_comp]

/-- With no steps in the last index it is the value of the first map. -/
theorem tripleAt_zero (f : ⦋2⦌ ⟶ ⦋1⦌) (g : zeroIndex 1 ⟶ edgeLevel) :
    E.tripleAt hN v hv hA hT hU f g = (triplesChart μ μ' h N v hv A T U hA hT hU).self := by
  have e : E.cellAt hN v hv f g = N.valueAt μ v hv := E.cellAt_zero hN v hv f g
  refine (triplesChart μ μ' h N v hv A T U hA hT hU).incl.injective _
    (Eq.trans ?_ (triplesChart μ μ' h N v hv A T U hA hT hU).self_eq.symm)
  refine fillersAt_point 1 (arrowSelf μ) v
    (π := fun r : Fin 3 => rowsCorner μ (fun r => tripleRow μ N v hv r) r)
    (rowsCorner_fst μ _ _ _ (tripleRow_fst μ N v hv))
    (rowsCorner_snd μ v _ _ (tripleRow_snd μ N v hv A T U hA hT hU)) (arrowSelf μ) rfl _
    ((congrArg _ e).trans (N.cellsAt_valueAt μ rfl v hv hv)) _

/-- A vertex of the edge at two steps. -/
theorem map_tripleAt_vertex (f : ⦋2⦌ ⟶ ⦋1⦌)
    (ψ : (consFunctor 0).obj (⦋0⦌, zeroIndex 0) ⟶ edgeLevel) :
    ((N.space.compSpace A T U).map ψ.op).app (op ⦋0⦌)
        (E.tripleAt hN v hv hA hT hU f (𝟙 edgeLevel)) =
      (N.space.compSpace A T U).objZero (triplesChart μ μ' h N v hv A T U hA hT hU).self := by
  refine (E.map_tripleAt hN v hv hA hT hU f _ ψ).trans ?_
  have e : toZero _ ≫ fromZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)) ≫ ψ = ψ ≫ 𝟙 edgeLevel := by
    rw [← Category.assoc, toZero_fromZero _ fun i => by fin_cases i; rfl, Category.id_comp,
      Category.comp_id]
  rw [← e, ← E.map_tripleAt hN v hv hA hT hU f _ (toZero _), E.tripleAt_zero hN h v hv hA hT hU]
  rfl

/-- A face of the cell at two steps. -/
theorem map_hoPullback_tripleAt (φ : ⦋1⦌ ⟶ ⦋2⦌) {w' : S.obj (op (biIndex a 1))}
    (hw' : S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) φ).op v = w') (hw₁ : IsOver μ o w')
    {A' T' : N.space.Obj}
    (hA' : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w') A')
    (hT' : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w') T')
    (γ : N.space.curry.obj (op ⦋0⦌) ⊗
        (N.space.curry.obj (op ⦋0⦌) ⊗ N.space.curry.obj (op ⦋0⦌)) ⟶
      N.space.curry.obj (op ⦋0⦌) ⊗ N.space.curry.obj (op ⦋0⦌))
    (h₁ : tripleEnds N ≫ γ = N.space.curry.map φ.op ≫ stepEnds N)
    (h₂ : tripleRows A T U ≫ γ = 𝟙 _ ≫ stepRows N A' T') (f : ⦋2⦌ ⟶ ⦋1⦌) (g : J ⟶ edgeLevel) :
    ((hoPullbackFunctor.map (N.space.curry.map φ.op) (𝟙 _) γ h₁ h₂).app (op J)).app (op ⦋0⦌)
        (E.tripleAt hN v hv hA hT hU f g) =
      E.arrowAt hN w' hw₁ hA' hT' (φ ≫ f) g := by
  subst hw'
  have ec : ((N.space.curry.map φ.op).app (op J)).app (op ⦋0⦌) (E.cellAt hN v hv f g) =
      E.cellAt hN _ hw₁ (φ ≫ f) g :=
    (E.map_cellAt hN v hv f g φ (𝟙 J)).trans (by rw [Category.id_comp])
  refine (hoPullbackFunctor.map_fibrePoint (f := tripleEnds N) (g := tripleRows A T U)
    (f' := stepEnds N) (g' := stepRows N A' T') (N.space.curry.map φ.op) γ h₁ h₂
    (E.cellAt hN v hv f g) (E.const_cellAt_triple hN v hv hA hT hU f g) ?_).trans
      (fibrePoint_congr (f := stepEnds N) (g := stepRows N A' T') ec _ _)
  exact (congrArg (fun t => (SSet.const t : (Δ[0] : SSet.{0}) ⟶ _) ≫ _) ec).trans
    (E.const_cellAt_ends hN _ hw₁ hA' hT' (φ ≫ f) g)

/-- **The endomorphisms at the faces of two steps come from one at the composable pair.** -/
theorem exists_carries_vcomp (f : ⦋2⦌ ⟶ ⦋1⦌) :
    ∃ η : hoCat.mk (triplesChart μ μ' h N v hv A T U hA hT hU).self ⟶
        hoCat.mk (triplesChart μ μ' h N v hv A T U hA hT hU).self,
      ∀ (φ : ⦋1⦌ ⟶ ⦋2⦌) (w' : S.obj (op (biIndex a 1)))
        (_ : S.map (biHom (K := biIndex a 2) (𝟙 ⦋a⦌) φ).op v = w') (hw₁ : IsOver μ o w')
        (A' T' : N.space.Obj)
        (hA' : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op w') A')
        (hT' : IsRow μ N (S.map (biHom (K := biIndex a 1) (𝟙 ⦋a⦌)
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op w') T')
        (γ : N.space.curry.obj (op ⦋0⦌) ⊗
            (N.space.curry.obj (op ⦋0⦌) ⊗ N.space.curry.obj (op ⦋0⦌)) ⟶
          N.space.curry.obj (op ⦋0⦌) ⊗ N.space.curry.obj (op ⦋0⦌))
        (h₁ : tripleEnds N ≫ γ = N.space.curry.map φ.op ≫ stepEnds N)
        (h₂ : tripleRows A T U ≫ γ = 𝟙 _ ≫ stepRows N A' T')
        (p : N.space.compSpace A T U ⟶ N.space.homSpace A' T')
        (_ : p = hoPullbackFunctor.map (N.space.curry.map φ.op) (𝟙 _) γ h₁ h₂),
        objMap p (triplesChart μ μ' h N v hv A T U hA hT hU).self =
            (pairsChart μ μ' h N w' hw₁ A' T' hA' hT').self →
          ClassChart.Carries (C := triplesChart μ μ' h N v hv A T U hA hT hU)
            (C' := pairsChart μ μ' h N w' hw₁ A' T' hA' hT') p η
            (E.endo hN w' hw₁ hA' hT' h (φ ≫ f)) := by
  refine ⟨hoCat.homOfEdge (X := N.space.compSpace A T U)
    (E.tripleAt hN v hv hA hT hU f (𝟙 edgeLevel))
    (E.map_tripleAt_vertex hN h v hv hA hT hU f _) (E.map_tripleAt_vertex hN h v hv hA hT hU f _),
    fun φ w' hw' hw₁ A' T' hA' hT' γ h₁ h₂ p hp hs => ?_⟩
  subst hp
  exact ⟨hs, eqToHom_comp_map_homOfEdge _ hs _ _
    (E.map_hoPullback_tripleAt hN v hv hA hT hU φ hw' hw₁ hA' hT' γ h₁ h₂ f _) _ _⟩

end Vertical

end CornerCells

end HigherFusion
