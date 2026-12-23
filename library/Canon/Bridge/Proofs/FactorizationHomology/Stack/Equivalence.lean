/-
Sheaves on the character stack and on its trivial points.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Stack.Extension

/-!
# Quasi-coherent sheaves are determined by the trivial points

For a path connected space, restricting a quasi-coherent sheaf on the character stack to the
points with trivial torsors is an equivalence with the sheaves on the prestack of homomorphisms
and conjugations.

## Main definitions

* `Stack.restriction`: the restriction functor;
* `Stack.extension`: the extension functor;
* `Stack.equivalencePointsStack`: the equivalence.
-/

open AffineGroup CategoryTheory

universe u v w w'

noncomputable section

namespace FactorizationHomology.Bridge.Stack

section Iso

variable {k : Type u} [CommRing k] {𝒳 : BasedCategory.{w, w'} (CommAlgCat.{u} k)}

/-- A map of sheaves that is bijective at every point is an isomorphism. -/
def isoOfBijective {F G : 𝒳.QCoh} (α : F ⟶ G) (h : ∀ x, Function.Bijective (α.1 x)) : F ≅ G where
  hom := α
  inv := ⟨fun x => (LinearEquiv.ofBijective (α.1 x) (h x)).symm.toLinearMap, fun {x y} φ m => by
    refine (h y).1 ?_
    show LinearEquiv.ofBijective (α.1 y) (h y)
        ((LinearEquiv.ofBijective (α.1 y) (h y)).symm (G.map φ m)) =
      α.1 y (F.map φ ((LinearEquiv.ofBijective (α.1 x) (h x)).symm m))
    rw [LinearEquiv.apply_symm_apply, α.2]
    exact congrArg (G.map φ) ((LinearEquiv.ofBijective (α.1 x) (h x)).apply_symm_apply m).symm⟩
  hom_inv_id := Subtype.ext (funext fun x => LinearMap.ext fun m =>
    (LinearEquiv.ofBijective (α.1 x) (h x)).symm_apply_apply m)
  inv_hom_id := Subtype.ext (funext fun x => LinearMap.ext fun m =>
    (LinearEquiv.ofBijective (α.1 x) (h x)).apply_symm_apply m)

/-- The identity is an extension of scalars. -/
theorem isScalarExtension_id {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M] :
    IsScalarExtension (LinearMap.id : M →ₗ[A] M) :=
  fun _ g' => ⟨g', fun _ => rfl, fun _ e => LinearMap.ext e⟩

/-- An extension of scalars along the identity is bijective. -/
theorem bijective_of_isScalarExtension {A M N : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] {g : M →ₗ[A] N} (hg : IsScalarExtension g) :
    Function.Bijective g :=
  isScalarExtension_id.bijective_of_comp_eq hg g fun _ => rfl

end Iso

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
variable {Γ : Type u} [Group Γ] {X : Type v} [TopologicalSpace X] [Unique (ZerothHomotopy X)]
  (e : ∀ c : ZerothHomotopy X, FundamentalGroup X c.out ≃* Γ)

/-- The restriction of a sheaf to the points with trivial torsors. -/
def restrictSheaf (M : (CharacterStack k H X).QCoh) : (pointsStack k H Γ).QCoh where
  module q := M.module (trivialObj e q)
  map j := M.map (trivialMap e j)
  map_id q m := (congrArg (fun j => M.map j m) (trivialMap_id e q) :).trans (M.map_id _ m)
  map_comp j j' m :=
    (congrArg (fun i => M.map i m) (trivialMap_comp e j j') :).trans (M.map_comp _ _ m)
  cartesian j := M.cartesian (trivialMap e j)

/-- The restriction functor to the points with trivial torsors. -/
def restriction : (CharacterStack k H X).QCoh ⥤ (pointsStack k H Γ).QCoh where
  obj := restrictSheaf e
  map α := ⟨fun q => α.1 (trivialObj e q), fun j m => α.2 (trivialMap e j) m⟩

/-- The extension functor from the points with trivial torsors. -/
def extension : (pointsStack k H Γ).QCoh ⥤ (CharacterStack k H X).QCoh where
  obj := extend e
  map α := extendMap e α

variable {e} in
theorem move_restrictSheaf (M : (CharacterStack k H X).QCoh) {y : (CharacterStack k H X).obj}
    (c c' : Cover e y) (f : c.point.ring ⟶ c'.point.ring) (hf : c.base ≫ f = c'.base)
    (m : M.module y) :
    move (restrictSheaf e M) c c' f hf (M.map c.toTrivial m) = M.map c'.toTrivial m :=
  (M.map_comp _ _ m).symm.trans (congrArg (fun j => M.map j m) (c.toTrivial_comp f hf))

/-- The comparison of a sheaf at a point with the extension of its restriction. -/
def toExtend (M : (CharacterStack k H X).QCoh) (y : (CharacterStack k H X).obj) :
    M.module y →ₗ[(CharacterStack k H X).p.obj y] ((extension e).obj (restrictSheaf e M)).module y
    where
  toFun m := ⟨M.map (Cover.baseCover e y).toTrivial m, fun c f f' hf hf' =>
    (move_restrictSheaf M _ c f hf m).trans (move_restrictSheaf M _ c f' hf' m).symm⟩
  map_add' a b := Subtype.ext ((M.map _).map_add a b)
  map_smul' r m := Subtype.ext ((M.map _).map_smulₛₗ r m)

theorem eval_toExtend (M : (CharacterStack k H X).QCoh) {y : (CharacterStack k H X).obj}
    (c : Cover e y) (m : M.module y) :
    eval (restrictSheaf e M) c (toExtend e M y m) = M.map c.toTrivial m :=
  move_restrictSheaf M _ c _ (Cover.baseCover_comp c) m

theorem bijective_toExtend (M : (CharacterStack k H X).QCoh)
    (y : (CharacterStack k H X).obj) : Function.Bijective (toExtend e M y) := by
  let : Module y.1 (M.module y) := (M.module y).isModule
  let L : M.module y →ₗ[y.1] value e (restrictSheaf e M) y := toExtend e M y
  have hff : letI := (Cover.baseCover e y).base.hom.toRingHom.toAlgebra
      Module.FaithfullyFlat y.1 (Cover.baseCover e y).point.ring :=
    (y.2 default).torsor.faithfullyFlat
  exact bijective_of_isScalarExtension (g := L)
    (IsScalarExtension.of_comp_faithfullyFlat (g' := inclusion e (restrictSheaf e M) y) hff
      (isScalarExtension_value e (restrictSheaf e M) y)
      (M.cartesian (Cover.baseCover e y).toTrivial))

/-- A sheaf is the extension of its restriction. -/
def unitIso : 𝟭 (CharacterStack k H X).QCoh ≅ restriction e ⋙ extension e :=
  NatIso.ofComponents
    (fun M => isoOfBijective (⟨toExtend e M, fun {_ y'} ψ m => Subtype.ext
      ((((M.map_comp ψ _ m).symm.trans
        (congrArg (fun j => M.map j m) (Cover.comp_toTrivial ψ (Cover.baseCover e y')))).trans
        (eval_toExtend e M ((Cover.baseCover e y').pullback ψ) m).symm))⟩ :
        M ⟶ (extension e).obj (restrictSheaf e M)) (bijective_toExtend e M))
    (fun α => Subtype.ext (funext fun y => LinearMap.ext fun m => Subtype.ext
      ((α.2 (Cover.baseCover e y).toTrivial m).symm)))

/-- The comparison of the restriction of an extension with the sheaf. -/
def evalUnit (N : (pointsStack k H Γ).QCoh) (q : Canon.CharacterStackPoint (points k H) Γ) :
    ((restriction e).obj (extend e N)).module q →ₗ[q.ring] N.module q where
  toFun m := eval N (Cover.unit e q) m
  map_add' a b := (eval N (Cover.unit e q)).map_add a b
  map_smul' r m := (eval N (Cover.unit e q)).map_smulₛₗ r m

theorem evalUnit_map (N : (pointsStack k H Γ).QCoh) {q q' : (pointsStack k H Γ).obj}
    (j : q ⟶ q') (m : ((restriction e).obj (extend e N)).module q) :
    evalUnit e N q' (((restriction e).obj (extend e N)).map j m) =
      N.map j (evalUnit e N q m) := by
  have h : (Cover.unit e q).base ≫ j.ringHom =
      ((Cover.unit e q').pullback (trivialMap e j)).base :=
    (Category.id_comp _).trans (Category.comp_id _).symm
  exact (eval_restrict N (trivialMap e j) (Cover.unit e q') m).trans
    ((move_eval N m (Cover.unit e q) ((Cover.unit e q').pullback (trivialMap e j))
        j.ringHom h).symm.trans
      (congrArg (fun i => N.map i (eval N (Cover.unit e q) m)) (Cover.arrow_unit j h :)))

/-- The restriction of an extension is the sheaf. -/
def counitIso : extension e ⋙ restriction e ≅ 𝟭 (pointsStack k H Γ).QCoh :=
  NatIso.ofComponents
    (fun N => isoOfBijective (⟨evalUnit e N, fun j m => evalUnit_map e N j m⟩ :
      (restriction e).obj (extend e N) ⟶ N) fun q => bijective_of_isScalarExtension
        (g := evalUnit e N q) (isScalarExtension_eval N (Cover.unit e q)))
    (fun α => Subtype.ext (funext fun _ => LinearMap.ext fun _ =>
      (α.2 _ _).symm))

/-- Sheaves on the character stack of a path connected space are sheaves on the prestack of
homomorphisms of its fundamental group and their conjugations. -/
def equivalencePointsStack : (CharacterStack k H X).QCoh ≌ (pointsStack k H Γ).QCoh :=
  CategoryTheory.Equivalence.mk (restriction e) (extension e) (unitIso e) (counitIso e)

end FactorizationHomology.Bridge.Stack
