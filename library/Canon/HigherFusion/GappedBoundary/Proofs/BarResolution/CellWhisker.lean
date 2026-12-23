import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Arrows
import Canon.Lemmas.HigherCat.HoPullbackLift

/-!
# Cells with constant ends and whiskering

A cell with the first index `2` or `1` whose vertices are degenerate is a composition witness or an
arrow with constant paths, compatibly with faces. A cell of index `(2, 1, 0)` is so an arrow
between two witnesses, and its long side is the whiskering of the short one by the other.

## Main results

* `HigherFusion.CompSpan.nonempty_whiskerFst_image`
* `HigherFusion.exists_whiskerFst_twoCell`
-/

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

section Fibre

variable {J : Type*} [Category J] {F F' H H' : J ⥤ SSet.{v}} {f : F ⟶ H} {f' : F' ⟶ H'}
  {g : (Functor.const J).obj Δ[0] ⟶ H} {g' : (Functor.const J).obj Δ[0] ⟶ H'}

/-- The point of a homotopy fibre over a vertex above the base point, with constant path. -/
def fibreVertex {j : J} (v : (F.obj j) _⦋0⦌)
    (h : (f.app j).app (op ⦋0⦌) v = SSet.yonedaEquiv (g.app j)) :
    ((hoPullbackFunctor f g).obj j) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (a := SSet.yonedaEquiv.symm v) (b := 𝟙 Δ[0])
    (f := f.app j) (g := g.app j) (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, h]
      exact congrArg SSet.yonedaEquiv (Category.id_comp (g.app j)).symm)))

/-- Points with constant path over equal vertices agree. -/
theorem fibreVertex_congr {j : J} {v v' : (F.obj j) _⦋0⦌} (e : v = v') (h h') :
    fibreVertex (f := f) (g := g) v h = fibreVertex v' h' := by
  subst e
  rfl

/-- The functoriality in the index of the points with constant path. -/
theorem map_fibreVertex {j k : J} (φ : j ⟶ k) (v : (F.obj j) _⦋0⦌)
    (h : (f.app j).app (op ⦋0⦌) v = SSet.yonedaEquiv (g.app j))
    (h' : (f.app k).app (op ⦋0⦌) ((F.map φ).app (op ⦋0⦌) v) = SSet.yonedaEquiv (g.app k)) :
    ((hoPullbackFunctor f g).map φ).app (op ⦋0⦌) (fibreVertex v h) =
      fibreVertex ((F.map φ).app (op ⦋0⦌) v) h' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.lift_map _ (F.map φ) _ _ (f.naturality φ).symm
    (g.naturality φ).symm).trans ?_
  refine hoPullback.lift_congr _ ?_ (Category.id_comp _)
  exact SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

/-- The images of the points with constant path under a map of fibres. -/
theorem hoPullbackFunctor_map_fibreVertex {a : F ⟶ F'} {c : H ⟶ H'}
    (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = 𝟙 _ ≫ g') {j : J} (v : (F.obj j) _⦋0⦌)
    (h : (f.app j).app (op ⦋0⦌) v = SSet.yonedaEquiv (g.app j))
    (h' : (f'.app j).app (op ⦋0⦌) ((a.app j).app (op ⦋0⦌) v) = SSet.yonedaEquiv (g'.app j)) :
    ((hoPullbackFunctor.map a (𝟙 _) c h₁ h₂).app j).app (op ⦋0⦌) (fibreVertex v h) =
      fibreVertex ((a.app j).app (op ⦋0⦌) v) h' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.lift_map _ (a.app j) _ (c.app j)
    (by rw [← NatTrans.comp_app, h₁, NatTrans.comp_app])
    (by rw [← NatTrans.comp_app, h₂, NatTrans.comp_app])).trans ?_
  refine hoPullback.lift_congr _ ?_ (Category.id_comp _)
  exact SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

end Fibre

namespace CompSpan

variable {n : ℕ} {A B D : NUpleSimplicialSpace.{v} (n + 2)} {s : CompSpan A B D} {a a' : A.Obj}
  {b b' : B.Obj} {d d' : D.Obj}

/-- An arrow between two composable pairs shows its long side as the whiskering of its second
short side by the first. -/
theorem nonempty_whiskerFst_image (τ : s.Point a b d) (τ' : s.Point a' b' d')
    (u : (s.apex.homSpace τ.pt τ'.pt).Obj) :
    Nonempty ((s.whiskerFst τ τ'
        (hoCat.mk (objMap (homSpaceMapOfEq s.first τ.fst_eq τ'.fst_eq) u))).obj
          (hoCat.mk (objMap (homSpaceMapOfEq s.second τ.snd_eq τ'.snd_eq) u)) ≅
      hoCat.mk (objMap (homSpaceMapOfEq s.third τ.third_eq τ'.third_eq) u)) :=
  ⟨(spanCompIso (isPairSpan_homSpaceMapOfEq s.isPairSpan τ.fst_eq τ'.fst_eq τ.snd_eq τ'.snd_eq)
    (homSpaceMapOfEq s.third τ.third_eq τ'.third_eq)).app (hoCat.mk u)⟩

end CompSpan

section Cells

variable {n : ℕ} (X : NUpleSimplicialSpace.{v} (n + 1))

/-- The degenerate image of an object, as a vertex. -/
def objVertex (x : X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ) : ((X.curry _⦋0⦌).obj K) _⦋0⦌ :=
  SSet.yonedaEquiv ((X.objPoint x).app K)

theorem map_objVertex (x : X.Obj) {K L : (Fin n → SimplexCategory)ᵒᵖ} (φ : K ⟶ L) :
    ((X.curry _⦋0⦌).map φ).app (op ⦋0⦌) (objVertex X x K) = objVertex X x L :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    (congrArg SSet.yonedaEquiv (((X.objPoint x).naturality φ).symm.trans (Category.id_comp _)))

/-- A vertex of a cell in the first direction. -/
abbrev cellEnd {a : ℕ} (j : Fin (a + 1)) {K : (Fin n → SimplexCategory)ᵒᵖ}
    (v : ((X.curry _⦋a⦌).obj K) _⦋0⦌) : ((X.curry _⦋0⦌).obj K) _⦋0⦌ :=
  ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ j).op).app K).app (op ⦋0⦌) v

theorem cellEnd_map {a b : ℕ} (f : ⦋a⦌ ⟶ ⦋b⦌) (j : Fin (a + 1))
    {K : (Fin n → SimplexCategory)ᵒᵖ} (v : ((X.curry _⦋b⦌).obj K) _⦋0⦌) :
    cellEnd X j (((X.curry.map f.op).app K).app (op ⦋0⦌) v) =
      cellEnd X (f.toOrderHom j) v := by
  refine Eq.trans ?_ (congrArg (fun t => (t.app K).app (op ⦋0⦌) v) (congrArg X.curry.map
    (congrArg Quiver.Hom.op (SimplexCategory.const_comp _ f j))))
  rw [op_comp, X.curry.map_comp]
  rfl

theorem cellEnd_natural {a : ℕ} (j : Fin (a + 1)) {K L : (Fin n → SimplexCategory)ᵒᵖ}
    (φ : K ⟶ L) (v : ((X.curry _⦋a⦌).obj K) _⦋0⦌) :
    cellEnd X j (((X.curry _⦋a⦌).map φ).app (op ⦋0⦌) v) =
      ((X.curry _⦋0⦌).map φ).app (op ⦋0⦌) (cellEnd X j v) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ j).op).naturality φ) (op ⦋0⦌)) v

variable {X}

/-- A cell with first index `1` between two objects, with constant paths. -/
def arrowAt {x y : X.Obj} {K : (Fin n → SimplexCategory)ᵒᵖ} (v : ((X.curry _⦋1⦌).obj K) _⦋0⦌)
    (h : ∀ j, cellEnd X j v = objVertex X (![x, y] j) K) :
    ((X.homSpace x y).obj K) _⦋0⦌ :=
  fibreVertex v (Prod.ext (h 0) (h 1))

theorem arrowAt_congr {x y : X.Obj} {K : (Fin n → SimplexCategory)ᵒᵖ}
    {v v' : ((X.curry _⦋1⦌).obj K) _⦋0⦌} (e : v = v') (h h') :
    arrowAt (x := x) (y := y) v h = arrowAt v' h' :=
  fibreVertex_congr e _ _

/-- A cell with first index `2` over three objects, with constant paths. -/
def witnessAt {x y z : X.Obj} {K : (Fin n → SimplexCategory)ᵒᵖ}
    (v : ((X.curry _⦋2⦌).obj K) _⦋0⦌) (h : ∀ j, cellEnd X j v = objVertex X (![x, y, z] j) K) :
    ((X.compSpace x y z).obj K) _⦋0⦌ :=
  fibreVertex v (Prod.ext (h 0) (Prod.ext (h 1) (h 2)))

/-- A cell of first index `1` over another, in an index of the later directions. -/
theorem map_arrowAt {x y : X.Obj} {K L : (Fin n → SimplexCategory)ᵒᵖ} (φ : K ⟶ L)
    (v : ((X.curry _⦋1⦌).obj K) _⦋0⦌) (h : ∀ j, cellEnd X j v = objVertex X (![x, y] j) K) :
    ((X.homSpace x y).map φ).app (op ⦋0⦌) (arrowAt v h) =
      arrowAt (((X.curry _⦋1⦌).map φ).app (op ⦋0⦌) v)
        (fun j => (cellEnd_natural X j φ v).trans ((congrArg _ (h j)).trans
          (map_objVertex X _ φ))) :=
  map_fibreVertex φ v _ _

/-- A cell of first index `2` over another, in an index of the later directions. -/
theorem map_witnessAt {x y z : X.Obj} {K L : (Fin n → SimplexCategory)ᵒᵖ} (φ : K ⟶ L)
    (v : ((X.curry _⦋2⦌).obj K) _⦋0⦌) (h : ∀ j, cellEnd X j v = objVertex X (![x, y, z] j) K) :
    ((X.compSpace x y z).map φ).app (op ⦋0⦌) (witnessAt v h) =
      witnessAt (((X.curry _⦋2⦌).map φ).app (op ⦋0⦌) v)
        (fun j => (cellEnd_natural X j φ v).trans ((congrArg _ (h j)).trans
          (map_objVertex X _ φ))) :=
  map_fibreVertex φ v _ _

section Faces

variable {x y z : X.Obj} {K : (Fin n → SimplexCategory)ᵒᵖ} (v : ((X.curry _⦋2⦌).obj K) _⦋0⦌)
  (h : ∀ j, cellEnd X j v = objVertex X (![x, y, z] j) K)

include h in
theorem cellEnd_face (i : Fin 3) (j : Fin 2) :
    cellEnd X j (((X.curry.δ i).app K).app (op ⦋0⦌) v) =
      objVertex X (![x, y, z] (i.succAbove j)) K :=
  (cellEnd_map X (SimplexCategory.δ i) j v).trans (h _)

theorem compFirst_witnessAt :
    ((X.compFirst x y z).app K).app (op ⦋0⦌) (witnessAt v h) =
      arrowAt (((X.curry.δ 2).app K).app (op ⦋0⦌) v) (fun j => (cellEnd_face v h 2 j).trans
        (by fin_cases j <;> rfl)) :=
  hoPullbackFunctor_map_fibreVertex _ _ v _ _

theorem compSecond_witnessAt :
    ((X.compSecond x y z).app K).app (op ⦋0⦌) (witnessAt v h) =
      arrowAt (((X.curry.δ 0).app K).app (op ⦋0⦌) v) (fun j => (cellEnd_face v h 0 j).trans
        (by fin_cases j <;> rfl)) :=
  hoPullbackFunctor_map_fibreVertex _ _ v _ _

theorem compComposite_witnessAt :
    ((X.compComposite x y z).app K).app (op ⦋0⦌) (witnessAt v h) =
      arrowAt (((X.curry.δ 1).app K).app (op ⦋0⦌) v) (fun j => (cellEnd_face v h 1 j).trans
        (by fin_cases j <;> rfl)) :=
  hoPullbackFunctor_map_fibreVertex _ _ v _ _

end Faces

/-- The arrows over cells with constant paths are carried to such arrows. -/
theorem homSpaceMapOfEq_arrowAt {Y : NUpleSimplicialSpace.{v} (n + 1)} (f : X ⟶ Y) {x y : X.Obj}
    {x' y' : Y.Obj} (hx : objMap f x = x') (hy : objMap f y = y') (v : (X.curry _⦋1⦌).Obj)
    (h : ∀ j, cellEnd X j v = objVertex X (![x, y] j) (op (zeroIndex n)))
    (h' : ∀ j, cellEnd Y j (objMap ((curryMap f).app (op ⦋1⦌)) v) =
      objVertex Y (![x', y'] j) (op (zeroIndex n))) :
    objMap (homSpaceMapOfEq f hx hy) (arrowAt v h) =
      arrowAt (objMap ((curryMap f).app (op ⦋1⦌)) v) h' :=
  hoPullbackFunctor_map_fibreVertex _ _ v _ _

/-- The arrow over a degenerate cell with constant paths is the identity. -/
theorem arrowAt_degenerate {x : X.Obj} (v : (X.curry _⦋1⦌).Obj)
    (e : v = objMap (X.curry.σ 0) (objVertex X x (op (zeroIndex n))))
    (h : ∀ j, cellEnd X j v = objVertex X (![x, x] j) (op (zeroIndex n))) :
    arrowAt v h = X.idHom x := by
  subst e
  refine congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ ?_ rfl)
  exact SSet.yonedaEquiv.injective
    ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_comp _ _).symm)

end Cells

section Levels

variable {n : ℕ}

/-- The index `(1, 0, …, 0)`. -/
abbrev oneIndex (n : ℕ) : (Fin (n + 1) → SimplexCategory)ᵒᵖ :=
  op ((consFunctor n).obj (⦋1⦌, zeroIndex n))

/-- The map to the end `i` of the first direction. -/
def rowIndexMap (n : ℕ) (i : Fin 2) : oneIndex n ⟶ op (zeroIndex (n + 1)) :=
  Quiver.Hom.op (Fin.cases (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (fun _ => 𝟙 ⦋0⦌) :
    zeroIndex (n + 1) ⟶ (consFunctor n).obj (⦋1⦌, zeroIndex n))

variable (Y : NUpleSimplicialSpace.{v} (n + 1))

/-- A vertex of index `(1, 0, …, 0)`, in the level `1` of the first direction. -/
def levelOne (v : (Y.obj (oneIndex n)) _⦋0⦌) : (Y.curry _⦋1⦌).Obj :=
  v

/-- The ends of a cell of index `(1, 0, …, 0)` are its restrictions. -/
theorem cellEnd_levelOne (v : (Y.obj (oneIndex n)) _⦋0⦌) (i : Fin 2) :
    cellEnd Y (a := 1) i (levelOne Y v) =
      objVertex Y ((Y.map (rowIndexMap n i)).app (op ⦋0⦌) v) (op (zeroIndex n)) := by
  let K₀ := (consFunctor n).obj (⦋0⦌, zeroIndex n)
  let φ : K₀ ⟶ (consFunctor n).obj (⦋1⦌, zeroIndex n) :=
    (consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 (zeroIndex n)) :
      ((⦋0⦌, zeroIndex n) : SimplexCategory × (Fin n → SimplexCategory)) ⟶
        (⦋1⦌, zeroIndex n))
  have e : φ.op = rowIndexMap n i ≫ (toZero K₀).op := by
    refine Quiver.Hom.unop_inj (funext fun j => ?_)
    induction j using Fin.cases with
    | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
    | succ j => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _
  refine Eq.trans ?_ (SSet.yonedaEquiv_const _).symm
  refine (congrArg (fun t => (Y.map t).app (op ⦋0⦌) v) e).trans ?_
  rw [Functor.map_comp]
  rfl

/-- The restriction of a cell of index `(1, 0, …, 0)` to an end. -/
abbrev rowEnd (i : Fin 2) (v : (Y.obj (oneIndex n)) _⦋0⦌) : Y.Obj :=
  (Y.map (rowIndexMap n i)).app (op ⦋0⦌) v

variable {Y}

/-- A cell of index `(1, 0, …, 0)`, as an arrow with constant paths between its named ends. -/
def levelArrow {a b : Y.Obj} (v : (Y.obj (oneIndex n)) _⦋0⦌) (ha : rowEnd Y 0 v = a)
    (hb : rowEnd Y 1 v = b) : (Y.homSpace a b).Obj :=
  arrowAt (levelOne Y v) fun j => (cellEnd_levelOne Y v j).trans (by
    fin_cases j
    · exact congrArg (objVertex Y · _) ha
    · exact congrArg (objVertex Y · _) hb)

theorem levelArrow_congr {a b : Y.Obj} {v v' : (Y.obj (oneIndex n)) _⦋0⦌} (e : v = v')
    (ha hb ha' hb') : levelArrow (a := a) (b := b) v ha hb = levelArrow v' ha' hb' :=
  arrowAt_congr (congrArg (levelOne Y) e) _ _

/-- A map carries the ends of a cell to those of its image. -/
theorem objMap_rowEnd {Z : NUpleSimplicialSpace.{v} (n + 1)} (f : Y ⟶ Z) (i : Fin 2)
    (v : (Y.obj (oneIndex n)) _⦋0⦌) :
    objMap f (rowEnd Y i v) = rowEnd Z i ((f.app (oneIndex n)).app (op ⦋0⦌) v) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality (rowIndexMap n i)) (op ⦋0⦌)) v

/-- Arrows over cells are carried to arrows over cells. -/
theorem homSpaceMapOfEq_levelArrow {Z : NUpleSimplicialSpace.{v} (n + 1)} (f : Y ⟶ Z)
    {a b : Y.Obj} {a' b' : Z.Obj} (v : (Y.obj (oneIndex n)) _⦋0⦌) (ha : rowEnd Y 0 v = a)
    (hb : rowEnd Y 1 v = b) (hx : objMap f a = a') (hy : objMap f b = b') :
    objMap (homSpaceMapOfEq f hx hy) (levelArrow v ha hb) =
      levelArrow ((f.app (oneIndex n)).app (op ⦋0⦌) v)
        ((objMap_rowEnd f 0 v).symm.trans ((congrArg (objMap f) ha).trans hx))
        ((objMap_rowEnd f 1 v).symm.trans ((congrArg (objMap f) hb).trans hy)) :=
  homSpaceMapOfEq_arrowAt f hx hy (levelOne Y v) _ _

/-- The degenerate cell of index `(1, 0, …, 0)` on an object. -/
def constRow (a : Y.Obj) : (Y.obj (oneIndex n)) _⦋0⦌ :=
  (Y.map (toZero (oneIndex n).unop).op).app (op ⦋0⦌) a

/-- The ends of a degenerate cell. -/
theorem rowEnd_constRow (a : Y.Obj) (i : Fin 2) : rowEnd Y i (constRow a) = a := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_comp _ (rowIndexMap n i))
    (op ⦋0⦌)) a).symm.trans ?_
  refine (congrArg (fun t => (Y.map t).app (op ⦋0⦌) a)
    (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ (𝟙 _)))).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (CategoryTheory.Functor.map_id _ _) _) _

/-- The arrow over a degenerate cell is the identity. -/
theorem levelArrow_degenerate {a : Y.Obj} (v : (Y.obj (oneIndex n)) _⦋0⦌)
    (e : v = constRow a) (ha : rowEnd Y 0 v = a)
    (hb : rowEnd Y 1 v = a) : levelArrow v ha hb = Y.idHom a := by
  refine arrowAt_degenerate (levelOne Y v) ?_ _
  have h₀ : objVertex Y a (op (zeroIndex n)) =
      (Y.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌) a :=
    SSet.yonedaEquiv_const _
  rw [h₀]
  refine e.trans (Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (Y.map_comp _ _)
    (op ⦋0⦌)) a))
  exact congrArg (fun t => (Y.map t).app (op ⦋0⦌) a)
    (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

end Levels

namespace CompSpan

variable {n : ℕ} {A B D : NUpleSimplicialSpace.{v} (n + 2)} {s : CompSpan A B D} {a a' : A.Obj}
  {b b' : B.Obj} {d d' : D.Obj}

/-- A cell of pairs of index `(1, 0, …, 0)` shows the arrow over its long side as the whiskering
of that over its second side by that over its first. -/
theorem nonempty_whiskerFst_levelArrow (τ : s.Point a b d) (τ' : s.Point a' b' d')
    (w : (s.apex.obj (oneIndex (n + 1))) _⦋0⦌) (hw : rowEnd s.apex 0 w = τ.pt)
    (hw' : rowEnd s.apex 1 w = τ'.pt) {va : (A.obj (oneIndex (n + 1))) _⦋0⦌}
    {vb : (B.obj (oneIndex (n + 1))) _⦋0⦌} {vd : (D.obj (oneIndex (n + 1))) _⦋0⦌}
    (ea : (s.first.app _).app (op ⦋0⦌) w = va) (eb : (s.second.app _).app (op ⦋0⦌) w = vb)
    (ed : (s.third.app _).app (op ⦋0⦌) w = vd)
    (ha : rowEnd A 0 va = a) (ha' : rowEnd A 1 va = a') (hb : rowEnd B 0 vb = b)
    (hb' : rowEnd B 1 vb = b') (hd : rowEnd D 0 vd = d) (hd' : rowEnd D 1 vd = d') :
    Nonempty ((s.whiskerFst τ τ' (hoCat.mk (levelArrow va ha ha'))).obj
        (hoCat.mk (levelArrow vb hb hb')) ≅ hoCat.mk (levelArrow vd hd hd')) := by
  subst ea eb ed
  rw [← homSpaceMapOfEq_levelArrow s.first w hw hw' τ.fst_eq τ'.fst_eq,
    ← homSpaceMapOfEq_levelArrow s.second w hw hw' τ.snd_eq τ'.snd_eq,
    ← homSpaceMapOfEq_levelArrow s.third w hw hw' τ.third_eq τ'.third_eq]
  exact nonempty_whiskerFst_image τ τ' _

end CompSpan

namespace CompSpan

variable {n : ℕ} {A B D : NUpleSimplicialSpace.{v} (n + 2)} {s : CompSpan A B D} {a a' : A.Obj}
  {b : B.Obj} {d d' : D.Obj}

/-- If the second side of a cell of pairs is degenerate, the long side is the whiskering of the
first side by the identity of the second. -/
theorem nonempty_whiskerFst_idHom (τ : s.Point a b d) (τ' : s.Point a' b d')
    (w : (s.apex.obj (oneIndex (n + 1))) _⦋0⦌) (hw : rowEnd s.apex 0 w = τ.pt)
    (hw' : rowEnd s.apex 1 w = τ'.pt) {va : (A.obj (oneIndex (n + 1))) _⦋0⦌}
    {vd : (D.obj (oneIndex (n + 1))) _⦋0⦌} (ea : (s.first.app _).app (op ⦋0⦌) w = va)
    (eb : (s.second.app _).app (op ⦋0⦌) w = constRow b)
    (ed : (s.third.app _).app (op ⦋0⦌) w = vd) (ha : rowEnd A 0 va = a) (ha' : rowEnd A 1 va = a')
    (hd : rowEnd D 0 vd = d) (hd' : rowEnd D 1 vd = d') :
    Nonempty ((s.swap.whiskerFst τ.swap τ'.swap (hoCat.mk (B.idHom b))).obj
        (hoCat.mk (levelArrow va ha ha')) ≅ hoCat.mk (levelArrow vd hd hd')) := by
  rw [← levelArrow_degenerate _ eb
    ((objMap_rowEnd s.second 0 w).symm.trans ((congrArg (objMap s.second) hw).trans τ.snd_eq))
    ((objMap_rowEnd s.second 1 w).symm.trans ((congrArg (objMap s.second) hw').trans τ'.snd_eq))]
  exact nonempty_whiskerFst_levelArrow (s := s.swap) τ.swap τ'.swap w hw hw' rfl ea ed _ _ _ _ _ _

end CompSpan

section TwoCell

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {x y z : X.Obj}

/-- `vd` is the composite of `va` with the degenerate cell on `b`. -/
def IsDegenerateComposite (va : ((X.homSpace x y).obj (oneIndex (n + 1))) _⦋0⦌)
    (b : (X.homSpace y z).Obj) (vd : ((X.homSpace x z).obj (oneIndex (n + 1))) _⦋0⦌) : Prop :=
  ∃ W : ((X.compSpace x y z).obj (oneIndex (n + 1))) _⦋0⦌,
    ((X.compFirst x y z).app _).app (op ⦋0⦌) W = va ∧
    ((X.compSecond x y z).app _).app (op ⦋0⦌) W = constRow b ∧
    ((X.compComposite x y z).app _).app (op ⦋0⦌) W = vd

/-- A cell of first index `2` shows its long side as a composite. -/
theorem isDegenerateComposite_witnessAt (β : ((X.curry _⦋2⦌).obj (oneIndex (n + 1))) _⦋0⦌)
    (h : ∀ j, cellEnd X j β = objVertex X (![x, y, z] j) (oneIndex (n + 1)))
    {u v : ((X.curry _⦋1⦌).obj (oneIndex (n + 1))) _⦋0⦌} {c : (X.curry _⦋1⦌).Obj}
    (e₂ : ((X.curry.δ 2).app _).app (op ⦋0⦌) β = v) (e₁ : ((X.curry.δ 1).app _).app (op ⦋0⦌) β = u)
    (e₀ : ((X.curry.δ 0).app _).app (op ⦋0⦌) β =
      ((X.curry _⦋1⦌).map (toZero (oneIndex (n + 1)).unop).op).app (op ⦋0⦌) c)
    (hv : ∀ j, cellEnd X j v = objVertex X (![x, y] j) (oneIndex (n + 1)))
    (hc : ∀ j, cellEnd X j c = objVertex X (![y, z] j) (op (zeroIndex (n + 2))))
    (hu : ∀ j, cellEnd X j u = objVertex X (![x, z] j) (oneIndex (n + 1))) :
    IsDegenerateComposite (arrowAt v hv) (arrowAt c hc) (arrowAt u hu) :=
  ⟨witnessAt β h, (compFirst_witnessAt β h).trans (arrowAt_congr e₂ _ _),
    (compSecond_witnessAt β h).trans ((arrowAt_congr e₀ _
      (fun j => (cellEnd_natural X j (toZero (oneIndex (n + 1)).unop).op c).trans
        ((congrArg _ (hc j)).trans (map_objVertex X _ _)))).trans (map_arrowAt _ _ _).symm),
    (compComposite_witnessAt β h).trans (arrowAt_congr e₁ _ _)⟩

/-- **A cell of index `(2, 1, 0)` over three objects whose second side is degenerate**: its long
side is the whiskering of its first side by the identity of the second. -/
theorem exists_whiskerFst_twoCell {va : ((X.homSpace x y).obj (oneIndex (n + 1))) _⦋0⦌}
    {b : (X.homSpace y z).Obj} {vd : ((X.homSpace x z).obj (oneIndex (n + 1))) _⦋0⦌}
    (hW : IsDegenerateComposite va b vd)
    {a a' : (X.homSpace x y).Obj} {d d' : (X.homSpace x z).Obj}
    (ha : rowEnd (X.homSpace x y) 0 va = a) (ha' : rowEnd (X.homSpace x y) 1 va = a')
    (hd : rowEnd (X.homSpace x z) 0 vd = d) (hd' : rowEnd (X.homSpace x z) 1 vd = d') :
    ∃ (τ : (arrowSpan hX x y z).Point a b d) (τ' : (arrowSpan hX x y z).Point a' b d'),
      Nonempty (((arrowSpan hX x y z).swap.whiskerFst τ.swap τ'.swap
          (hoCat.mk ((X.homSpace y z).idHom b))).obj
          (hoCat.mk (levelArrow va ha ha')) ≅ hoCat.mk (levelArrow vd hd hd')) := by
  obtain ⟨W, ea, eb, ed⟩ := hW
  have hb : ∀ i, rowEnd (X.homSpace y z) i (((X.compSecond x y z).app _).app (op ⦋0⦌) W) = b :=
    fun i => (congrArg (rowEnd (X.homSpace y z) i) eb).trans (rowEnd_constRow b i)
  exact ⟨⟨_, (objMap_rowEnd _ 0 _).trans ((congrArg (rowEnd _ 0) ea).trans ha),
      (objMap_rowEnd _ 0 _).trans (hb 0),
      (objMap_rowEnd _ 0 _).trans ((congrArg (rowEnd _ 0) ed).trans hd)⟩,
    ⟨_, (objMap_rowEnd _ 1 _).trans ((congrArg (rowEnd _ 1) ea).trans ha'),
      (objMap_rowEnd _ 1 _).trans (hb 1),
      (objMap_rowEnd _ 1 _).trans ((congrArg (rowEnd _ 1) ed).trans hd')⟩,
    CompSpan.nonempty_whiskerFst_idHom (s := arrowSpan hX x y z) _ _ W rfl rfl
      ea eb ed ha ha' hd hd'⟩

end TwoCell

end HigherFusion

end
