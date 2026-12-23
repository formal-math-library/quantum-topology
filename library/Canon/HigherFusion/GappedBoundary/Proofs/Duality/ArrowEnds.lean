/-
Endomorphisms of an arrow depend only on its component among all arrows.
-/
import Canon.FusionFieldTheory.Proofs.Core.Endpoints
import Canon.FusionFieldTheory.Proofs.RotationSphere.PinnedConnection
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds
import Canon.Lemmas.HigherCat.PathHom
import Canon.Lemmas.HigherCat.PathSpaceRetract

/-!
# Moving the chosen ends of an arrow

A point of a space of arrows is an arrow together with paths from its ends to two objects. The
connection on those two paths is a point over the paths of objects from the one with constant
paths to the given one, so both have equivalent endomorphism categories. Along a path of arrows
the points with constant paths correspond. So arrows in one component of the space of all arrows
have equivalent endomorphism categories, whatever their chosen ends.

* `HigherFusion.ArrowEnds.connection`: the connection of a path space.
* `HigherFusion.ArrowEnds.nonempty_endEquivalence`: the equivalence.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace HigherFusion.ArrowEnds

section Paths

/-- The connection: at each time, the path up to that time. -/
def connection (Z : SSet.{0}) : pathSpace Z ⟶ pathSpace (pathSpace Z) :=
  MonoidalClosed.curry ((β_ Δ[1] (pathSpace Z)).hom ≫ pathSpace.contraction Z)

/-- The connection starts at the constant path at the start. -/
theorem connection_ev_zero (Z : SSet.{0}) :
    connection Z ≫ pathSpace.ev _ 0 = pathSpace.ev Z 0 ≫ pathSpace.const Z := by
  rw [connection, pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← pathSpace.ι₀_contraction,
    ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext : 1 <;> simp [pathSpace.incl]

/-- The connection ends at the path. -/
theorem connection_ev_one (Z : SSet.{0}) : connection Z ≫ pathSpace.ev _ 1 = 𝟙 _ := by
  rw [connection, pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← Category.assoc]
  refine Eq.trans (congrArg (· ≫ _) ?_) (pathSpace.ι₁_contraction Z)
  ext : 1 <;> simp [pathSpace.incl]

/-- The starts of the connection are constant. -/
theorem connection_map_ev_zero (Z : SSet.{0}) :
    connection Z ≫ (ihom Δ[1]).map (pathSpace.ev Z 0) =
      pathSpace.ev Z 0 ≫ pathSpace.const Z := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [connection, MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
    Category.assoc, pathSpace.contraction_ev_zero, MonoidalClosed.uncurry_natural_left,
    pathSpace.const, MonoidalClosed.uncurry_curry]
  simp

/-- The ends of the connection are the path. -/
theorem connection_map_ev_one (Z : SSet.{0}) :
    connection Z ≫ (ihom Δ[1]).map (pathSpace.ev Z 1) = 𝟙 _ := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [connection, MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry,
    Category.assoc, FusionFieldTheory.pathSpace_contraction_ev_one,
    MonoidalClosed.uncurry_id_eq_ev, ← Category.assoc,
    SymmetricCategory.symmetry, Category.id_comp]

variable {K X Y X' Y' : SSet.{0}}

/-- Maps of products act on pairs of paths componentwise. -/
theorem pair_map (p₁ : K ⟶ pathSpace X) (p₂ : K ⟶ pathSpace Y) (f : X ⟶ X') (g : Y ⟶ Y') :
    pathSpace.pair p₁ p₂ ≫ (ihom Δ[1]).map (f ⊗ₘ g) =
      pathSpace.pair (p₁ ≫ (ihom Δ[1]).map f) (p₂ ≫ (ihom Δ[1]).map g) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_right, pathSpace.pair, pathSpace.pair,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right]
  ext : 1 <;> simp

/-- A family of paths in a product is the pair of its components. -/
theorem pair_eta (P : K ⟶ pathSpace (X ⊗ Y)) :
    pathSpace.pair (P ≫ (ihom Δ[1]).map (fst X Y)) (P ≫ (ihom Δ[1]).map (snd X Y)) = P := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [pathSpace.pair, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_natural_right]
  ext : 1 <;> simp

/-- A pair of constant paths is constant. -/
theorem pair_const (a : K ⟶ X) (b : K ⟶ Y) :
    pathSpace.pair (a ≫ pathSpace.const X) (b ≫ pathSpace.const Y) =
      lift a b ≫ pathSpace.const (X ⊗ Y) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [pathSpace.pair, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left, pathSpace.const,
    pathSpace.const, pathSpace.const, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]
  ext : 1 <;> simp

/-- The connection of a pair of paths. -/
def pairConnection {O : SSet.{0}} (P : K ⟶ pathSpace (O ⊗ O)) :
    K ⟶ pathSpace (pathSpace O ⊗ pathSpace O) :=
  pathSpace.pair ((P ≫ (ihom Δ[1]).map (fst O O)) ≫ connection O)
    ((P ≫ (ihom Δ[1]).map (snd O O)) ≫ connection O)

variable {A O : SSet.{0}} {P : K ⟶ pathSpace (O ⊗ O)}

/-- The components of the start of a pair of paths. -/
theorem component_ev (j : O ⊗ O ⟶ O) (i : Fin 2) :
    (P ≫ (ihom Δ[1]).map j) ≫ pathSpace.ev O i = (P ≫ pathSpace.ev (O ⊗ O) i) ≫ j := by
  rw [Category.assoc, pathSpace.map_ev, Category.assoc]

/-- The connection of a pair starts at the constant paths at the starts. -/
theorem pairConnection_ev_zero {s t : A ⟶ O} {a : K ⟶ A}
    (h : P ≫ pathSpace.ev _ 0 = a ≫ lift s t) :
    pairConnection P ≫ pathSpace.ev _ 0 =
      (a ≫ pathSpace.const A) ≫ lift ((ihom Δ[1]).map s) ((ihom Δ[1]).map t) := by
  rw [pairConnection, pathSpace.pair_ev, Category.assoc (P ≫ _), Category.assoc (P ≫ _),
    connection_ev_zero, ← Category.assoc (P ≫ _), ← Category.assoc (P ≫ _), component_ev,
    component_ev, h]
  ext : 1 <;> simp [pathSpace.const_map]

/-- The connection of a pair ends at the pair. -/
theorem pairConnection_ev_one :
    pairConnection P ≫ pathSpace.ev _ 1 =
      lift (P ≫ (ihom Δ[1]).map (fst O O)) (P ≫ (ihom Δ[1]).map (snd O O)) := by
  rw [pairConnection, pathSpace.pair_ev, Category.assoc (P ≫ _), Category.assoc (P ≫ _),
    connection_ev_one, Category.comp_id, Category.comp_id]

/-- The starts of the connection of a pair are constant. -/
theorem pairConnection_map_ev_zero {s t : A ⟶ O} {a : K ⟶ A}
    (h : P ≫ pathSpace.ev _ 0 = a ≫ lift s t) :
    pairConnection P ≫ (ihom Δ[1]).map (pathSpace.ev O 0 ⊗ₘ pathSpace.ev O 0) =
      a ≫ lift s t ≫ pathSpace.const _ := by
  rw [pairConnection, pair_map, Category.assoc (P ≫ _), Category.assoc (P ≫ _),
    connection_map_ev_zero, ← Category.assoc (P ≫ _), ← Category.assoc (P ≫ _), component_ev,
    component_ev, h, pair_const, ← Category.assoc a]
  refine congrArg (· ≫ pathSpace.const _) ?_
  ext : 1 <;> simp

/-- The ends of the connection of a pair are the pair. -/
theorem pairConnection_map_ev_one :
    pairConnection P ≫ (ihom Δ[1]).map (pathSpace.ev O 1 ⊗ₘ pathSpace.ev O 1) = P := by
  rw [pairConnection, pair_map, Category.assoc (P ≫ _), Category.assoc (P ≫ _),
    connection_map_ev_one, Category.comp_id, Category.comp_id, pair_eta]

end Paths

section Based

/-- An object as a point of the level of objects. -/
abbrev pt {m : ℕ} {Z : NUpleSimplicialSpace.{0} m} (z : Z.Obj) :
    Δ[0] ⟶ Z.obj (op (zeroIndex m)) :=
  SSet.const z

/-- A point of an image is the image of the point. -/
theorem pt_objMap {m : ℕ} {Z Z' : NUpleSimplicialSpace.{0} m} (f : Z ⟶ Z') (z : Z.Obj) :
    pt (objMap f z) = pt z ≫ f.app (op (zeroIndex m)) :=
  (SSet.const_comp _ _).symm

/-- A point is determined by its map. -/
theorem pt_injective {m : ℕ} {Z : NUpleSimplicialSpace.{0} m} :
    Function.Injective (pt (Z := Z)) := fun z z' h =>
  (SSet.yonedaEquiv_const z).symm.trans
    ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const z'))

variable (X : NUpleSimplicialSpace.{0} 3)

/-- The ends of all arrows. -/
abbrev endsMap : (X.curry _⦋1⦌).obj (op (zeroIndex 2)) ⟶
    (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op (zeroIndex 2)) :=
  (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 2))

variable {X}

/-- The arrow of a point. -/
abbrev arrowOf {p u : X.Obj} (e : (X.homSpace p u).Obj) :
    Δ[0] ⟶ (X.curry _⦋1⦌).obj (op (zeroIndex 2)) :=
  pt e ≫ (homSpaceArrow X p u).app (op (zeroIndex 2))

/-- The paths of a point are constant. -/
def IsBased {p u : X.Obj} (e : (X.homSpace p u).Obj) : Prop :=
  pt e ≫ hoPullback.path (endsMap X) ((lift (X.objPoint p) (X.objPoint u)).app _) =
    arrowOf e ≫ endsMap X ≫ pathSpace.const _

/-- The degenerate image of an object restricts to the object. -/
theorem map_map_toZero_app {K : Fin 3 → SimplexCategory} (g : zeroIndex 3 ⟶ K) (q : X.Obj) :
    (X.map g.op).app (op ⦋0⦌) ((X.map (toZero K).op).app (op ⦋0⦌) q) = q := by
  refine (ConcreteCategory.congr_hom
    (NatTrans.congr_app (X.map_comp _ _).symm (op ⦋0⦌)) q).trans ?_
  rw [← op_comp, hom_zeroIndex_ext (g ≫ _) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
  rfl

/-- The degenerate image of objects is injective. -/
theorem eq_of_objPoint_eq {p p' : X.Obj}
    (h : (X.objPoint p).app (op (zeroIndex 2)) = (X.objPoint p').app (op (zeroIndex 2))) :
    p = p' := by
  let g : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
    fun _ => SimplexCategory.const _ _ 0
  have h' : (X.map (toZero _).op).app (op ⦋0⦌) p = (X.map (toZero _).op).app (op ⦋0⦌) p' :=
    (SSet.yonedaEquiv_const _).symm.trans ((congrArg SSet.yonedaEquiv h).trans
      (SSet.yonedaEquiv_const _))
  exact (map_map_toZero_app g p).symm.trans
    ((congrArg ((X.map g.op).app (op ⦋0⦌)) h').trans (map_map_toZero_app g p'))

/-- A point with constant paths is determined by its arrow. -/
theorem nonempty_endEquivalence_of_based {p u p' u' : X.Obj} {e : (X.homSpace p u).Obj}
    {e' : (X.homSpace p' u').Obj} (he : IsBased e) (he' : IsBased e')
    (h : arrowOf e = arrowOf e') :
    Nonempty (hoCat ((X.homSpace p u).homSpace e e) ≌
      hoCat ((X.homSpace p' u').homSpace e' e')) := by
  have ends : ∀ {p u : X.Obj} {e : (X.homSpace p u).Obj}, IsBased e →
      (lift (X.objPoint p) (X.objPoint u)).app (op (zeroIndex 2)) = arrowOf e ≫ endsMap X := by
    intro p u e he
    have c := congrArg (pt e ≫ ·) (hoPullback.condition₁ (endsMap X)
      ((lift (X.objPoint p) (X.objPoint u)).app (op (zeroIndex 2))))
    have r : (arrowOf e ≫ endsMap X ≫ pathSpace.const _) ≫ pathSpace.ev _ 1 =
        arrowOf e ≫ endsMap X := by
      simp only [Category.assoc, pathSpace.const_ev, Category.comp_id]
    refine Eq.trans ?_ (c.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) he).trans r)))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact ((congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext (pt e ≫ _)
      (𝟙 (Δ[0] : SSet.{0})))).trans (Category.id_comp _)).symm
  have k := (ends he).trans ((congrArg (· ≫ endsMap X) h).trans (ends he').symm)
  obtain rfl : p = p' := eq_of_objPoint_eq (congrArg (· ≫ fst _ _) k)
  obtain rfl : u = u' := eq_of_objPoint_eq (congrArg (· ≫ snd _ _) k)
  obtain rfl : e = e' := by
    refine pt_injective (hoPullback.hom_ext h
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    exact he.trans ((congrArg (· ≫ endsMap X ≫ pathSpace.const _) h).trans he'.symm)
  exact ⟨CategoryTheory.Equivalence.refl⟩

/-- The ends of all arrows are natural. -/
theorem endsMap_naturality {Y : NUpleSimplicialSpace.{0} 3} (φ : X ⟶ Y) :
    endsMap X ≫ ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)).app (op (zeroIndex 2)) =
      ((curryMap φ).app (op ⦋1⦌)).app (op (zeroIndex 2)) ≫ endsMap Y :=
  congrArg (fun t => t.app (op (zeroIndex 2))) (ends_comp_tensorHom φ)

/-- The arrow of the image of a point. -/
theorem arrowOf_objMap {Y : NUpleSimplicialSpace.{0} 3} (φ : X ⟶ Y) {p u : X.Obj} {p' u' : Y.Obj}
    (hp : objMap φ p = p') (hu : objMap φ u = u') (e : (X.homSpace p u).Obj) :
    arrowOf (objMap (homSpaceMapOfEq φ hp hu) e) =
      arrowOf e ≫ ((curryMap φ).app (op ⦋1⦌)).app (op (zeroIndex 2)) := by
  subst hp hu
  refine (congrArg (· ≫ _) (pt_objMap _ e)).trans ((Category.assoc _ _ _).trans ?_)
  refine Eq.trans (congrArg (pt e ≫ ·) ?_) (Category.assoc _ _ _).symm
  exact homSpaceMap_app_comp_fst φ p u (op (zeroIndex 2))

/-- The paths of the image of a point are the images of its paths. -/
theorem path_objMap {Y : NUpleSimplicialSpace.{0} 3} (φ : X ⟶ Y) {p u : X.Obj} {p' u' : Y.Obj}
    (hp : objMap φ p = p') (hu : objMap φ u = u') (e : (X.homSpace p u).Obj) :
    pt (objMap (homSpaceMapOfEq φ hp hu) e) ≫
        hoPullback.path (endsMap Y) ((lift (Y.objPoint p') (Y.objPoint u')).app _) =
      (pt e ≫ hoPullback.path (endsMap X) ((lift (X.objPoint p) (X.objPoint u)).app _)) ≫
        (ihom Δ[1]).map (((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)).app
          (op (zeroIndex 2))) := by
  subst hp hu
  refine (congrArg (· ≫ _) (pt_objMap _ e)).trans ((Category.assoc _ _ _).trans ?_)
  refine Eq.trans (congrArg (pt e ≫ ·) ?_) (Category.assoc _ _ _).symm
  exact hoPullback.map_path _ _ _ (endsMap_naturality φ)
    (congrArg (fun t => t.app (op (zeroIndex 2))) (show lift (X.objPoint p) (X.objPoint u) ≫
      ((curryMap φ).app (op ⦋0⦌) ⊗ₘ (curryMap φ).app (op ⦋0⦌)) =
        𝟙 _ ≫ lift (Y.objPoint (objMap φ p)) (Y.objPoint (objMap φ u)) by
      ext : 1 <;> simp [objPoint_comp_curryMap]))

/-- Maps keep constant paths and carry arrows to arrows. -/
theorem IsBased.map {Y : NUpleSimplicialSpace.{0} 3} (φ : X ⟶ Y) {p u : X.Obj} {p' u' : Y.Obj}
    (hp : objMap φ p = p') (hu : objMap φ u = u') {e : (X.homSpace p u).Obj} (he : IsBased e) :
    IsBased (objMap (homSpaceMapOfEq φ hp hu) e) ∧
      arrowOf (objMap (homSpaceMapOfEq φ hp hu) e) =
        arrowOf e ≫ ((curryMap φ).app (op ⦋1⦌)).app (op (zeroIndex 2)) := by
  refine ⟨?_, arrowOf_objMap φ hp hu e⟩
  rw [IsBased] at he ⊢
  rw [path_objMap, arrowOf_objMap, he]
  refine (Category.assoc _ _ _).trans ((congrArg (arrowOf e ≫ ·) ?_).trans
    (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).trans ((congrArg (endsMap X ≫ ·) (pathSpace.const_map _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pathSpace.const _) (endsMap_naturality φ)).trans (Category.assoc _ _ _))

/-- **The connection of a point**: a point over the paths of objects that runs from one with
constant paths and the same arrow to the given one. -/
theorem exists_connection {p u : X.Obj} (e : (X.homSpace p u).Obj) :
    ∃ (γ δ : (pathUple X).Obj) (p₀ u₀ : X.Obj) (hγ₀ : objMap (pathUple.ev X 0) γ = p₀)
      (hδ₀ : objMap (pathUple.ev X 0) δ = u₀) (hγ₁ : objMap (pathUple.ev X 1) γ = p)
      (hδ₁ : objMap (pathUple.ev X 1) δ = u) (k : ((pathUple X).homSpace γ δ).Obj),
      IsBased (objMap (homSpaceMapOfEq (pathUple.ev X 0) hγ₀ hδ₀) k) ∧
        arrowOf (objMap (homSpaceMapOfEq (pathUple.ev X 0) hγ₀ hδ₀) k) = arrowOf e ∧
        objMap (homSpaceMapOfEq (pathUple.ev X 1) hγ₁ hδ₁) k = e := by
  let O := (X.curry _⦋0⦌).obj (op (zeroIndex 2))
  let f := endsMap X
  let g := (lift (X.objPoint p) (X.objPoint u)).app (op (zeroIndex 2))
  let P : Δ[0] ⟶ pathSpace (O ⊗ O) := pt e ≫ hoPullback.path f g
  let l : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
    fun _ => SimplexCategory.const _ _ 0
  have hl : toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2)) ≫ l = 𝟙 _ :=
    funext (Fin.cases (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
      fun _ => Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
  let obj : (Δ[0] ⟶ pathSpace O) → (pathUple X).Obj := fun q =>
    SSet.yonedaEquiv (q ≫ (ihom Δ[1]).map (X.map l.op))
  have hobj : ∀ q, ((pathUple X).objPoint (obj q)).app (op (zeroIndex 2)) = q := fun q => by
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_const _).trans ?_)
    refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine Eq.trans (congrArg (q ≫ ·) ?_) (Category.comp_id q)
    refine ((ihom Δ[1]).map_comp _ _).symm.trans ?_
    exact (congrArg (ihom Δ[1]).map ((X.map_comp _ _).symm.trans
      ((congrArg (fun a => X.map a.op) hl).trans (X.map_id _)))).trans ((ihom Δ[1]).map_id _)
  have hend : ∀ (q : Δ[0] ⟶ pathSpace O) (i : Fin 2) (z : X.Obj),
      q ≫ pathSpace.ev O i = (X.objPoint z).app (op (zeroIndex 2)) →
        objMap (pathUple.ev X i) (obj q) = z := fun q i z hz => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
      ((congrArg (q ≫ ·) (pathSpace.map_ev (X.map l.op) i)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.map l.op) hz))))).trans ?_
    refine (SSet.yonedaEquiv_comp _ _).trans ?_
    refine (congrArg ((X.map l.op).app (op ⦋0⦌)) (SSet.yonedaEquiv_const _)).trans ?_
    exact map_map_toZero_app l z
  let q₀ := P ≫ (ihom Δ[1]).map (fst O O)
  let q₁ := P ≫ (ihom Δ[1]).map (snd O O)
  have hP₁ : P ≫ pathSpace.ev (O ⊗ O) 1 = g := by
    refine (Category.assoc _ _ _).trans ((congrArg (pt e ≫ ·)
      (hoPullback.condition₁ f g).symm).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext (pt e ≫ _) (𝟙 (Δ[0] : SSet.{0})))).trans
        (Category.id_comp g))
  have hP₀ : P ≫ pathSpace.ev (O ⊗ O) 0 = arrowOf e ≫ f :=
    (Category.assoc _ _ _).trans ((congrArg (pt e ≫ ·)
      (hoPullback.condition₀ f g).symm).trans (Category.assoc _ _ _).symm)
  let γ := obj q₀
  let δ := obj q₁
  let F := endsMap (pathUple X)
  let G := (lift ((pathUple X).objPoint γ) ((pathUple X).objPoint δ)).app (op (zeroIndex 2))
  let A := arrowOf e ≫ pathSpace.const _
  let H := pairConnection P
  let s := (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op (zeroIndex 2))
  let t := (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op (zeroIndex 2))
  have hP₀' : P ≫ pathSpace.ev (O ⊗ O) 0 = arrowOf e ≫ lift s t := hP₀
  have h₀ : A ≫ F = H ≫ pathSpace.ev _ 0 := (pairConnection_ev_zero hP₀').symm
  have h₁ : 𝟙 _ ≫ G = H ≫ pathSpace.ev _ 1 :=
    (Category.id_comp G).trans
      ((congrArg₂ lift (hobj q₀) (hobj q₁)).trans (pairConnection_ev_one (P := P)).symm)
  let k : ((pathUple X).homSpace γ δ).Obj :=
    SSet.yonedaEquiv (hoPullback.mk (f := F) (g := G) A (𝟙 _) H h₀ h₁)
  have hk : pt k = hoPullback.mk (f := F) (g := G) A (𝟙 _) H h₀ h₁ :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)
  obtain ⟨p₀, hp₀⟩ : ∃ p₀, objMap (pathUple.ev X 0) γ = p₀ := ⟨_, rfl⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, objMap (pathUple.ev X 0) δ = u₀ := ⟨_, rfl⟩
  have hγ₁ : objMap (pathUple.ev X 1) γ = p :=
    hend q₀ 1 p ((component_ev (P := P) _ 1).trans
      ((congrArg (· ≫ fst O O) hP₁).trans (lift_fst _ _)))
  have hδ₁ : objMap (pathUple.ev X 1) δ = u :=
    hend q₁ 1 u ((component_ev (P := P) _ 1).trans
      ((congrArg (· ≫ snd O O) hP₁).trans (lift_snd _ _)))
  have harr : ∀ (i : Fin 2) {a b : X.Obj} (ha : objMap (pathUple.ev X i) γ = a)
      (hb : objMap (pathUple.ev X i) δ = b),
      arrowOf (objMap (homSpaceMapOfEq (pathUple.ev X i) ha hb) k) = arrowOf e := by
    intro i a b ha hb
    refine (arrowOf_objMap _ ha hb k).trans ?_
    refine (congrArg (· ≫ _) ((congrArg (· ≫ _) hk).trans (hoPullback.mk_fst _ _ _ _ _))).trans ?_
    exact (Category.assoc _ _ _).trans
      ((congrArg (arrowOf e ≫ ·) (pathSpace.const_ev _ i)).trans (Category.comp_id _))
  have hpath : ∀ (i : Fin 2) {a b : X.Obj} (ha : objMap (pathUple.ev X i) γ = a)
      (hb : objMap (pathUple.ev X i) δ = b),
      pt (objMap (homSpaceMapOfEq (pathUple.ev X i) ha hb) k) ≫
          hoPullback.path (endsMap X) ((lift (X.objPoint a) (X.objPoint b)).app _) =
        H ≫ (ihom Δ[1]).map (pathSpace.ev O i ⊗ₘ pathSpace.ev O i) := by
    intro i a b ha hb
    refine (path_objMap _ ha hb k).trans ?_
    refine (congrArg (· ≫ _) ((congrArg (· ≫ _) hk).trans
      (hoPullback.mk_path _ _ _ _ _))).trans ?_
    rfl
  refine ⟨γ, δ, p₀, u₀, hp₀, hu₀, hγ₁, hδ₁, k, ?_, harr 0 hp₀ hu₀, ?_⟩
  · exact (hpath 0 hp₀ hu₀).trans ((pairConnection_map_ev_zero hP₀').trans
      (congrArg (· ≫ f ≫ pathSpace.const _) (harr 0 hp₀ hu₀).symm))
  · exact pt_injective (hoPullback.hom_ext (harr 1 hγ₁ hδ₁)
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      ((hpath 1 hγ₁ hδ₁).trans (pairConnection_map_ev_one (P := P))))

end Based

variable {X : NUpleSimplicialSpace.{0} 3}

/-- The images at the two ends of a point over the paths have equivalent endomorphisms. -/
theorem nonempty_endEquivalence_ends (hX : IsCompleteNFoldSegal X) {γ δ : (pathUple X).Obj}
    {a b a' b' : X.Obj} (ha : objMap (pathUple.ev X 0) γ = a) (hb : objMap (pathUple.ev X 0) δ = b)
    (ha' : objMap (pathUple.ev X 1) γ = a') (hb' : objMap (pathUple.ev X 1) δ = b')
    (k : ((pathUple X).homSpace γ δ).Obj) :
    Nonempty (hoCat ((X.homSpace a b).homSpace (objMap (homSpaceMapOfEq (pathUple.ev X 0) ha hb) k)
        (objMap (homSpaceMapOfEq (pathUple.ev X 0) ha hb) k)) ≌
      hoCat ((X.homSpace a' b').homSpace (objMap (homSpaceMapOfEq (pathUple.ev X 1) ha' hb') k)
        (objMap (homSpaceMapOfEq (pathUple.ev X 1) ha' hb') k))) := by
  have hP := isCompleteNFoldSegal_homSpace (FusionFieldTheory.Core.isCompleteNFoldSegal_pathUple hX)
    γ δ
  have := FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq (n := 0) hP
    (isCompleteNFoldSegal_homSpace hX a b)
    (FusionFieldTheory.Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 0 ha hb)
    (x := k) (x' := k) rfl rfl
  have := FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq (n := 0) hP
    (isCompleteNFoldSegal_homSpace hX a' b')
    (FusionFieldTheory.Core.isWeakEquivalence_homSpaceMapOfEq_ev hX 1 ha' hb')
    (x := k) (x' := k) rfl rfl
  exact ⟨(hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq (pathUple.ev X 0) ha hb)
      (x := k) (y := k) rfl rfl)).asEquivalence.symm.trans
    (hoCat.map (homSpaceMapOfEq (homSpaceMapOfEq (pathUple.ev X 1) ha' hb')
      (x := k) (y := k) rfl rfl)).asEquivalence⟩

/-- **Arrows in one component have equivalent endomorphisms**, whatever their chosen ends. -/
theorem nonempty_endEquivalence (hX : IsCompleteNFoldSegal X) {p u p' u' : X.Obj}
    {e : (X.homSpace p u).Obj} {e' : (X.homSpace p' u').Obj}
    (h : SSet.π₀.mk (objMap (homSpaceArrow X p u) e) =
      SSet.π₀.mk (objMap (homSpaceArrow X p' u') e')) :
    Nonempty (hoCat ((X.homSpace p u).homSpace e e) ≌
      hoCat ((X.homSpace p' u').homSpace e' e')) := by
  obtain ⟨γ, δ, p₀, u₀, h₀, k₀, h₁, k₁, k, hb, ha, rfl⟩ := exists_connection e
  obtain ⟨γ', δ', p₀', u₀', h₀', k₀', h₁', k₁', k', hb', ha', rfl⟩ := exists_connection e'
  obtain ⟨E⟩ := nonempty_endEquivalence_ends hX h₀ k₀ h₁ k₁ k
  obtain ⟨E'⟩ := nonempty_endEquivalence_ends hX h₀' k₀' h₁' k₁' k'
  have := hX.2.1 ((consFunctor 2).obj (⦋1⦌, zeroIndex 2))
  obtain ⟨Γ, g₀, g₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge _ _).2
    (nonempty_edge_of_π₀_mk_eq (X.obj (op ((consFunctor 2).obj (⦋1⦌, zeroIndex 2)))) h)
  obtain ⟨α, β, f, hf⟩ := exists_homSpaceArrow_eq (pathUple X) (SSet.yonedaEquiv Γ)
  obtain ⟨ε, η, α₀, β₀, i₀, j₀, -, -, m, hm, hma, -⟩ := exists_connection f
  have hf' : arrowOf f = Γ :=
    (SSet.const_comp _ _).trans ((congrArg SSet.const hf).trans
      (SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _)))
  obtain ⟨b₀, c₀⟩ := hm.map (pathUple.ev X 0) rfl rfl
  obtain ⟨b₁, c₁⟩ := hm.map (pathUple.ev X 1) rfl rfl
  rw [hma, hf'] at c₀ c₁
  obtain ⟨G₀⟩ := nonempty_endEquivalence_of_based hb b₀
    (ha.trans ((SSet.const_comp _ _).trans (g₀.symm.trans c₀.symm)))
  obtain ⟨G₁⟩ := nonempty_endEquivalence_of_based hb' b₁
    (ha'.trans ((SSet.const_comp _ _).trans (g₁.symm.trans c₁.symm)))
  obtain ⟨Gm⟩ := nonempty_endEquivalence_ends hX
    (a := objMap (pathUple.ev X 0) α₀) (b := objMap (pathUple.ev X 0) β₀) rfl rfl
    (a' := objMap (pathUple.ev X 1) α₀) (b' := objMap (pathUple.ev X 1) β₀) rfl rfl
    (objMap (homSpaceMapOfEq (pathUple.ev (pathUple X) 0) i₀ j₀) m)
  exact ⟨E.symm.trans (G₀.trans (Gm.trans (G₁.symm.trans E')))⟩

end HigherFusion.ArrowEnds

end
