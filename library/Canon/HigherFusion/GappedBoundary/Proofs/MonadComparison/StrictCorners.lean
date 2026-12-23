import Canon.Bridge.Proofs.HigherCat.Cells.Iterated
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerProduct
import Canon.Lemmas.HigherCat.HoCatSegalSpace

/-!
# Strict 3-cells with degenerate sides

In an injectively fibrant space the strict morphisms between strict morphisms are weakly
equivalent to the iterated homotopy fibres. So every endomorphism of the identity of a strict
arrow is the class of a cell all of whose sides are degenerate.

## Main definitions

* `HigherFusion.strictVal`: the cell under a strict morphism.

## Main results

* `HigherFusion.exists_homToMap_app_app`: the comparison with homotopy fibres on points.
* `HigherFusion.exists_strict_corner`: every endomorphism of an identity is the class of such a
  cell.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon (MultiSimplex)
open Canon.MultiSimplicialSpace (Hom homι identity)

noncomputable section

namespace HigherFusion

section StrictVal

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} {x y : X.Obj}

/-- The cell under a strict morphism. -/
abbrev strictVal {k : (Fin n → SimplexCategory)ᵒᵖ} (σ : ((Hom x y).obj k) _⦋0⦌) :
    ((X.curry.obj (op ⦋1⦌)).obj k) _⦋0⦌ :=
  ((homι x y ≫ (sliceIso X).hom.app (op ⦋1⦌)).app k).app (op ⦋0⦌) σ

/-- The cell under a restricted strict morphism is the restricted cell. -/
theorem map_strictVal {k k' : (Fin n → SimplexCategory)ᵒᵖ} (φ : k ⟶ k')
    (σ : ((Hom x y).obj k) _⦋0⦌) :
    ((X.curry.obj (op ⦋1⦌)).map φ).app (op ⦋0⦌) (strictVal σ) =
      strictVal (((Hom x y).map φ).app (op ⦋0⦌) σ) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    ((homι x y ≫ (sliceIso X).hom.app (op ⦋1⦌)).naturality φ) (op ⦋0⦌)) σ).symm

/-- The cell under a strict morphism has the objects as its vertices. -/
theorem strictVal_vertex {k : (Fin n → SimplexCategory)ᵒᵖ} (σ : ((Hom x y).obj k) _⦋0⦌)
    (r : Fin 2) :
    ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app k).app (op ⦋0⦌) (strictVal σ) =
      (X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) (![x, y] r) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (homι_sliceIso_ends_app x y k) (op ⦋0⦌)) σ
  have pt : ∀ z : X.Obj, ((X.objPoint z).app k).app (op ⦋0⦌)
      (((toTerminal (Hom x y)).app k).app (op ⦋0⦌) σ) =
      (X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌) z := fun z => by
    simp [objPoint, SSet.const]
    rfl
  fin_cases r
  · exact (congrArg Prod.fst h).trans (pt x)
  · exact (congrArg Prod.snd h).trans (pt y)

/-- A cell under a strict morphism lies over the objects. -/
theorem const_strictVal_ends {k : (Fin n → SimplexCategory)ᵒᵖ} (σ : ((Hom x y).obj k) _⦋0⦌) :
    (SSet.const (strictVal σ) : (Δ[0] : SSet.{0}) ⟶ _) ≫
        (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k =
      𝟙 _ ≫ (lift (X.objPoint x) (X.objPoint y)).app k := by
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact (Category.assoc _ _ _).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (strictVal_vertex σ 0)))
  · exact (Category.assoc _ _ _).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const (strictVal_vertex σ 1)))

/-- The comparison sends a strict morphism to its cell with constant paths. -/
theorem homTo_app_app {k : (Fin n → SimplexCategory)ᵒᵖ} (σ : ((Hom x y).obj k) _⦋0⦌) :
    ((homTo X x y).app k).app (op ⦋0⦌) σ =
      cornerFibrePoint (strictVal σ) (const_strictVal_ends σ) := by
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv
    ((hoPullback.comp_lift (homι_sliceIso_ends_app x y k) (SSet.const σ)).trans
      (hoPullback.lift_congr _ (SSet.const_comp _ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))))
  exact ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (SSet.yonedaEquiv_const _))).symm

/-- The cell under an identity is degenerate. -/
theorem strictVal_identity (x : X.Obj) :
    strictVal (k := op (zeroIndex n)) (identity x) =
      (X.map (toZero ((consFunctor n).obj (⦋1⦌, zeroIndex n))).op).app (op ⦋0⦌) x := by
  change (X.map _ ≫ X.map _).app (op ⦋0⦌) x = _
  rw [← X.map_comp]
  exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) x) (hom_zeroIndex_ext _ _)

end StrictVal

/-- **The comparison along a map sends a strict morphism to the image of its cell, with constant
paths.** -/
theorem exists_homToMap_app_app {n : ℕ} {W V : NUpleSimplicialSpace.{0} (n + 1)} (p : W ⟶ V)
    {F F' : W.Obj} {k : (Fin n → SimplexCategory)ᵒᵖ} (z : ((Hom F F').obj k) _⦋0⦌) :
    (∀ r : Fin 2, ((V.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app k).app (op ⦋0⦌)
        ((((curryMap p).app (op ⦋1⦌)).app k).app (op ⦋0⦌) (strictVal z)) =
      (V.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌)
        (![objMap p F, objMap p F'] r)) ∧
    ∃ h, ((homToMap p F F').app k).app (op ⦋0⦌) z =
      cornerFibrePoint
        (f := lift (V.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (V.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
        (g := lift (V.objPoint (objMap p F)) (V.objPoint (objMap p F')))
        ((((curryMap p).app (op ⦋1⦌)).app k).app (op ⦋0⦌) (strictVal z)) h := by
  have hend : ∀ r : Fin 2, ((V.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ r).op).app k).app (op ⦋0⦌)
      ((((curryMap p).app (op ⦋1⦌)).app k).app (op ⦋0⦌) (strictVal z)) =
      (V.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op).app (op ⦋0⦌)
        (![objMap p F, objMap p F'] r) := fun r => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      ((curryMap p).naturality _) k) (op ⦋0⦌)) _).symm.trans ?_
    refine (congrArg ((((curryMap p).app _).app k).app (op ⦋0⦌)) (strictVal_vertex z r)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality _) (op ⦋0⦌)) _).trans ?_
    fin_cases r <;> rfl
  refine ⟨hend, ?_, ?_⟩
  · refine Eq.trans ?_ (Category.id_comp _).symm
    exact CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans ((SSet.const_comp _ _).trans (congrArg SSet.const (hend 0))))
      ((Category.assoc _ _ _).trans ((SSet.const_comp _ _).trans (congrArg SSet.const (hend 1))))
  · exact (congrArg (((homSpaceMap p F F').app k).app (op ⦋0⦌)) (homTo_app_app z)).trans
      (hoPullbackFunctor.map_fibrePoint _ _ _ _ (strictVal z) (const_strictVal_ends z) _)

/-- **Without further indices it is the class of an edge.** -/
theorem exists_objMap_homToMap_eq_point {W V : NUpleSimplicialSpace.{0} (0 + 1)} (p : W ⟶ V)
    {F F' : W.Obj} (z : ((Hom F F').obj (op (zeroIndex 0))) _⦋0⦌) :
    ∃ hs ht, objMap (homToMap p F F') z = mapSpace.point V.zeroSlice (x := V.objZero (objMap p F))
      (y := V.objZero (objMap p F'))
      ((p.app (op edgeLevel)).app (op ⦋0⦌) (strictVal z)) hs ht := by
  obtain ⟨hend, h, e⟩ := exists_homToMap_app_app p z
  exact ⟨hend 0, hend 1, e⟩

/-- A component in the image of a strict morphism is the class of the edge under it. -/
theorem exists_homOfEdge_eq {W V : NUpleSimplicialSpace.{0} (0 + 1)} (p : W ⟶ V)
    {F F' : W.Obj} (z : ((Hom F F').obj (op (zeroIndex 0))) _⦋0⦌)
    {f : (V.zeroSlice _⦋1⦌) _⦋0⦌} (hf : (p.app (op edgeLevel)).app (op ⦋0⦌) (strictVal z) = f)
    {g : (V.homSpace (objMap p F) (objMap p F')).Obj}
    (hg : SSet.mapπ₀ ((homToMap p F F').app (op (zeroIndex 0))) (SSet.π₀.mk z) = SSet.π₀.mk g) :
    ∃ hs ht, hoCat.homOfEdge (x := objMap p F) (y := objMap p F') f hs ht = hoCat.homMk g := by
  subst hf
  obtain ⟨hs, ht, k⟩ := exists_objMap_homToMap_eq_point p z
  refine ⟨hs, ht, ?_⟩
  refine Eq.trans ?_ (congrArg (fun q => (CategoryTheory.Quotient.functor _).map
    ((Paths.of (HoQuiver _)).map q))
      (hoCat.class_eq_of_π₀_mk_eq ((SSet.mapπ₀_mk _ _).symm.trans hg)))
  exact congrArg hoCat.homMk k.symm

variable {X : NUpleSimplicialSpace.{0} 3}

/-- A strict arrow, as a cell with no steps in the last two directions. -/
abbrev arrowCell {x y : X.Obj} (M : (Hom x y).Object) :
    (X.obj (op (cubeIndex 1 0 (zeroIndex 1)))) _⦋0⦌ :=
  strictVal (((Hom x y).map (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op).app (op ⦋0⦌) M)

/-- A strict arrow, as an arrow. -/
abbrev arrowPoint {x y : X.Obj} (M : (Hom x y).Object) : (X.homSpace x y).Obj :=
  objMap (homTo X x y) M

/-- The identity of a strict arrow, as an arrow between arrows. -/
abbrev arrowUnit {x y : X.Obj} (M : (Hom x y).Object) :
    ((X.homSpace x y).homSpace (arrowPoint M) (arrowPoint M)).Obj :=
  objMap (homTo₂ X M M) (identity M)

/-- Maps of the first index as maps of three indices. -/
theorem curry_map_app {J : MultiSimplex 1} {a a' b : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    (X.curry.map θ.op).app (op ((consFunctor 1).obj (⦋b⦌, J))) =
      X.map (cubeHom θ (𝟙 ⦋b⦌) (𝟙 J)).op :=
  congrArg (fun t => X.map (Quiver.Hom.op ((consFunctor 2).map ((θ, t) :
    ((⦋a'⦌, (consFunctor 1).obj (⦋b⦌, J)) : SimplexCategory × MultiSimplex 2) ⟶
      (⦋a⦌, (consFunctor 1).obj (⦋b⦌, J))))))
    ((consFunctor 1).map_id (⦋b⦌, J)).symm

/-- Restricting the last two indices of the cell under a strict morphism. -/
theorem map_strictVal_snd {x y : X.Obj} {b b' : ℕ} {J J' : MultiSimplex 1} (φ : ⦋b'⦌ ⟶ ⦋b⦌)
    (ψ : J' ⟶ J) (σ : ((Hom x y).obj (op ((consFunctor 1).obj (⦋b⦌, J)))) _⦋0⦌) :
    (X.map (cubeHom (𝟙 ⦋1⦌) φ ψ).op).app (op ⦋0⦌) (strictVal σ) =
      strictVal (((Hom x y).map ((consFunctor 1).map ((φ, ψ) :
        ((⦋b'⦌, J') : SimplexCategory × MultiSimplex 1) ⟶ (⦋b⦌, J))).op).app (op ⦋0⦌) σ) :=
  map_strictVal _ σ

/-- Degeneracies of a strict arrow. -/
theorem map_arrowCell {x y : X.Obj} (M : (Hom x y).Object) {b : ℕ} {J : MultiSimplex 1}
    (φ : ⦋b⦌ ⟶ ⦋0⦌) (ψ : J ⟶ zeroIndex 1) :
    (X.map (cubeHom (𝟙 ⦋1⦌) φ ψ).op).app (op ⦋0⦌) (arrowCell M) =
      strictVal (((Hom x y).map (toZero ((consFunctor 1).obj (⦋b⦌, J))).op).app (op ⦋0⦌) M) := by
  refine (map_strictVal_snd φ ψ _).trans (congrArg strictVal ?_)
  refine Eq.trans (ConcreteCategory.congr_hom (NatTrans.congr_app ((Hom x y).map_comp _ _)
    (op ⦋0⦌)) M).symm ?_
  exact congrArg (fun t => ((Hom x y).map (Quiver.Hom.op t)).app (op ⦋0⦌) M)
    (hom_zeroIndex_ext _ _)

/-- A vertex of a strict cell between arrows. -/
theorem map_strictVal_fst {x y : X.Obj} {M N : (Hom x y).Object} {J : MultiSimplex 1}
    (σ : ((Hom M N).obj (op J)) _⦋0⦌) (r : Fin 2) :
    ((Hom x y).map ((consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ r, 𝟙 J) :
        ((⦋0⦌, J) : SimplexCategory × MultiSimplex 1) ⟶ (⦋1⦌, J))).op).app (op ⦋0⦌) (strictVal σ) =
      ((Hom x y).map (toZero ((consFunctor 1).obj (⦋0⦌, J))).op).app (op ⦋0⦌) (![M, N] r) :=
  strictVal_vertex σ r

/-- Restricting the last index of a strict cell between arrows. -/
theorem map_strictVal_last {x y : X.Obj} {M N : (Hom x y).Object} {J J' : MultiSimplex 1}
    (σ : ((Hom M N).obj (op J)) _⦋0⦌) (ψ : J' ⟶ J) :
    ((Hom x y).map ((consFunctor 1).map ((𝟙 ⦋1⦌, ψ) :
        ((⦋1⦌, J') : SimplexCategory × MultiSimplex 1) ⟶ (⦋1⦌, J))).op).app (op ⦋0⦌) (strictVal σ) =
      strictVal (((Hom M N).map ψ.op).app (op ⦋0⦌) σ) :=
  map_strictVal ψ.op σ

/-- The cell under the identity of a strict arrow. -/
theorem strictVal_identity_arrow {x y : X.Obj} (M : (Hom x y).Object) :
    strictVal (k := op (zeroIndex 1)) (identity M) =
      ((Hom x y).map (toZero ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))).op).app (op ⦋0⦌) M :=
  strictVal_identity (X := Hom x y) M

/-- A cell under a strict cell between arrows has the objects as its vertices, as the arrow
does. -/
theorem map_strictVal_vertex {x y : X.Obj} (M : (Hom x y).Object) {J : MultiSimplex 1}
    (z : ((Hom x y).obj (op ((consFunctor 1).obj (⦋1⦌, J)))) _⦋0⦌) (i : Fin 2) :
    (X.map (cubeHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋1⦌) (𝟙 J)).op).app (op ⦋0⦌)
        (strictVal z) =
      (X.map (cubeHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
        (toZero J)).op).app (op ⦋0⦌) (arrowCell M) := by
  refine Eq.trans ?_ ((map_cubeHom_map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 (zeroIndex 1)) (toZero J) (arrowCell M)).trans
      (congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) (arrowCell M))
        (by rw [Category.id_comp, Category.comp_id, Category.comp_id])))
  rw [← curry_map_app, ← curry_map_app]
  refine (strictVal_vertex z i).trans ?_
  refine Eq.trans ?_ (congrArg ((X.map _).app (op ⦋0⦌)) (strictVal_vertex _ i).symm)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (X.map_comp _ _)
    (op ⦋0⦌)) _)
  exact congrArg (fun t => (X.map (Quiver.Hom.op t)).app (op ⦋0⦌) (![x, y] i))
    (hom_zeroIndex_ext _ _)

/-- Where the last index is at a vertex of an endomorphism of an identity, its cell is degenerate
on the arrow. -/
theorem map_strictVal_of_map_eq {x y : X.Obj} {M : (Hom x y).Object} {J : MultiSimplex 1}
    (σ : ((Hom M M).obj (op J)) _⦋0⦌) (g : zeroIndex 1 ⟶ J)
    (h : ((Hom M M).map g.op).app (op ⦋0⦌) σ = identity M) :
    (X.map (cubeHom (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) g).op).app (op ⦋0⦌) (strictVal (strictVal σ)) =
      (X.map (cubeHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 _)).op).app (op ⦋0⦌)
        (arrowCell M) := by
  refine (map_strictVal_snd (x := x) (y := y) (𝟙 ⦋1⦌) g (strictVal σ)).trans ?_
  refine Eq.trans ?_ (map_arrowCell M _ _).symm
  refine congrArg strictVal ((map_strictVal_last σ g).trans ?_)
  exact (congrArg strictVal h).trans (strictVal_identity_arrow M)

/-- Where the second index is at a vertex of a strict cell from an arrow to itself, its cell is
degenerate on the arrow. -/
theorem map_strictVal_snd_vertex {x y : X.Obj} {M : (Hom x y).Object} {J : MultiSimplex 1}
    (σ : ((Hom M M).obj (op J)) _⦋0⦌) (r : Fin 2) :
    (X.map (cubeHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ r) (𝟙 J)).op).app (op ⦋0⦌)
        (strictVal (strictVal σ)) =
      (X.map (cubeHom (𝟙 ⦋1⦌) (𝟙 ⦋0⦌) (toZero J)).op).app (op ⦋0⦌) (arrowCell M) := by
  refine (map_strictVal_snd (x := x) (y := y) _ (𝟙 J) (strictVal σ)).trans ?_
  refine Eq.trans ?_ (map_arrowCell M _ _).symm
  refine congrArg strictVal ((map_strictVal_fst σ r).trans ?_)
  exact congrArg _ ((by intro t; fin_cases t <;> rfl : ∀ t : Fin 2, ![M, M] t = M) r)

/-- Where the last index is at a vertex, an endomorphism is the object. -/
theorem map_strictVal_eq {x y : X.Obj} {M : (Hom x y).Object} {F : (Hom M M).Object}
    (z : ((Hom F F).obj (op (zeroIndex 0))) _⦋0⦌) (g : zeroIndex 1 ⟶ edgeLevel) :
    ((Hom M M).map g.op).app (op ⦋0⦌) (strictVal z) = F := by
  let C₀ : MultiSimplex 1 := (consFunctor 0).obj (⦋0⦌, zeroIndex 0)
  let r : Fin 2 := (g 0).toOrderHom 0
  have eg : g = fromZero C₀ ≫ (consFunctor 0).map
      ((SimplexCategory.const ⦋0⦌ ⦋1⦌ r, 𝟙 _) :
        ((⦋0⦌, zeroIndex 0) : SimplexCategory × MultiSimplex 0) ⟶ (⦋1⦌, zeroIndex 0)) :=
    funext fun j => by
      fin_cases j
      exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => by fin_cases t; rfl))
  rw [eg, op_comp, Functor.map_comp]
  refine Eq.trans ?_ (map_fromZero_objZero (V := Hom M M) F)
  refine congrArg (((Hom M M).map (fromZero C₀).op).app (op ⦋0⦌)) ?_
  refine (strictVal_vertex z r).trans ?_
  exact congrArg (((Hom M M).map (toZero C₀).op).app (op ⦋0⦌))
    ((by intro t; fin_cases t <;> rfl : ∀ t : Fin 2, ![F, F] t = F) r)

/-- The comparison of 2-morphisms sends a strict cell to its cell with constant paths. -/
theorem exists_homTo₂_app_app {x y : X.Obj} {M : (Hom x y).Object} {J : MultiSimplex 1}
    (σ : ((Hom M M).obj (op J)) _⦋0⦌) :
    ∃ (h₁ : _) (h₂ : _), ((homTo₂ X M M).app (op J)).app (op ⦋0⦌) σ =
      cornerFibrePoint (f := stepEnds (arrowsSpan x y))
        (g := stepRows (arrowsSpan x y) (arrowPoint M) (arrowPoint M)) (j := op J)
        (cornerFibrePoint (f := (arrowsSpan x y).vertices) (g := (arrowsSpan x y).objects)
          (j := op ((consFunctor 1).obj (⦋1⦌, J))) (strictVal (strictVal σ)) h₁) h₂ := by
  obtain ⟨-, h, e⟩ := exists_homToMap_app_app (homTo X x y) σ
  have k : (((curryMap (homTo X x y)).app (op ⦋1⦌)).app (op J)).app (op ⦋0⦌) (strictVal σ) =
      cornerFibrePoint (strictVal (strictVal σ)) (const_strictVal_ends (strictVal σ)) :=
    homTo_app_app (strictVal σ)
  have h' := h
  rw [k] at h'
  exact ⟨const_strictVal_ends (strictVal σ), h', e.trans (fibrePoint_congr k h h')⟩

/-- **Every endomorphism of the identity of a strict arrow is the class of a cell with degenerate
sides.** -/
theorem exists_strict_corner (hX : Canon.IsInjectivelyFibrant X) {x y : X.Obj}
    (M : (Hom x y).Object)
    (hS : IsSegalSpace ((X.homSpace x y).homSpace (arrowPoint M) (arrowPoint M)).zeroSlice)
    (e : hoCat.mk (arrowUnit M) ⟶ hoCat.mk (arrowUnit M)) :
    ∃ ε : (X.obj (op (cubeIndex 1 1 edgeLevel))) _⦋0⦌,
      (∀ g : zeroIndex 1 ⟶ edgeLevel, (X.map (cubeHom (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) g).op).app (op ⦋0⦌) ε =
        (X.map (cubeHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 _)).op).app (op ⦋0⦌)
          (arrowCell M)) ∧
      (∀ r, (X.map (cubeHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)
          (𝟙 edgeLevel)).op).app (op ⦋0⦌) ε =
        (X.map (cubeHom (𝟙 ⦋1⦌) (𝟙 ⦋0⦌) (toZero edgeLevel)).op).app (op ⦋0⦌) (arrowCell M)) ∧
      (∀ i, (X.map (cubeHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋1⦌)
          (𝟙 edgeLevel)).op).app (op ⦋0⦌) ε =
        (X.map (cubeHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
          (toZero edgeLevel)).op).app (op ⦋0⦌) (arrowCell M)) ∧
      ∃ (h₁ : _) (h₂ : _) (hs : _) (ht : _),
        hoCat.homOfEdge (X := (X.homSpace x y).homSpace (arrowPoint M) (arrowPoint M))
          (cornerFibrePoint (f := stepEnds (arrowsSpan x y))
            (g := stepRows (arrowsSpan x y) (arrowPoint M) (arrowPoint M))
            (j := op edgeLevel)
            (cornerFibrePoint (f := (arrowsSpan x y).vertices) (g := (arrowsSpan x y).objects)
              (j := op ((consFunctor 1).obj (⦋1⦌, edgeLevel))) ε h₁) h₂) hs ht = e := by
  obtain ⟨g₀, rfl⟩ := hoCat.exists_homMk_eq hS e
  obtain ⟨c, hc⟩ := (isWeakEquivalence_homTo₃ hX (identity M) (identity M)
    (op (zeroIndex 0))).bijective_mapπ₀.2 (SSet.π₀.mk g₀)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  let z₂ : ((Hom M M).obj (op edgeLevel)) _⦋0⦌ := strictVal (k := op (zeroIndex 0)) z
  let z₁ : ((Hom x y).obj (op ((consFunctor 1).obj (⦋1⦌, edgeLevel)))) _⦋0⦌ :=
    strictVal (k := op edgeLevel) z₂
  refine ⟨strictVal z₁, fun g => map_strictVal_of_map_eq z₂ g (map_strictVal_eq z g),
    fun r => map_strictVal_snd_vertex z₂ r, fun i => map_strictVal_vertex M z₁ i, ?_⟩
  obtain ⟨h₁, h₂, k₂⟩ := exists_homTo₂_app_app z₂
  refine ⟨h₁, h₂, ?_⟩
  exact exists_homOfEdge_eq (homTo₂ X M M) z k₂ hc

end HigherFusion
