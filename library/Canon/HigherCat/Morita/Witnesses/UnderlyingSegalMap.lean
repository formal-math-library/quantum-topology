import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.ChaoticNerveSegal
import Canon.Lemmas.HigherCat.UnderlyingSegalCounit
import Canon.Lemmas.HigherCat.UnderlyingSegalObjects
import Canon.Lemmas.HigherCat.UnderlyingSegalZero

/-!
# Equivalent objects of the underlying Segal space from maps of fold Segal spaces

A map from an n-fold Segal space into an n-uple Segal space carries equivalent objects to
objects whose lifts to the underlying n-fold Segal space are equivalent: the underlying fold
Segal space of a fold Segal space is the space itself up to levelwise weak equivalence.  With
the 2-fold Segal space of tuples of the codiscrete category on two objects as source this turns
a pair of mutually inverse arrows in the first direction into an equivalence.

## Main results

* `HigherCat.isEquivalentObj_underlyingSegal_of_map`
* `HigherCat.isEquivalentObj_underlyingSegal_of_map_chaoticNerve`
* `HigherCat.exists_arrow_underlyingSegal_two`: a point at the level `(1, 0)` of a 2-uple simplicial
  space gives an arrow of the underlying 2-fold Segal space between lifts of its ends.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- A map `φ` from an n-fold Segal space `P` to an n-uple Segal space `Y` sends equivalent
objects `a` and `b` to objects whose lifts `w` and `w'` to the underlying n-fold Segal space of
`Y` are equivalent. -/
theorem isEquivalentObj_underlyingSegal_of_map {n : ℕ}
    {P Y : NUpleSimplicialSpace.{u} (n + 1)} (hP : IsNFoldSegal P) (hY : IsNUpleSegal Y)
    (φ : P ⟶ Y) {a b : P.Obj} (h : IsEquivalentObj P a b)
    {w w' : ((underlyingSegal (n + 1)).obj Y).Obj}
    (hw : objMap ((underlyingSegalCounit (n + 1)).app Y) w = objMap φ a)
    (hw' : objMap ((underlyingSegalCounit (n + 1)).app Y) w' = objMap φ b) :
    IsEquivalentObj ((underlyingSegal (n + 1)).obj Y) w w' := by
  have kP : ∀ K, SSet.KanComplex (P.obj K) := fun K => hP.1.kanComplex_obj 0 K.unop
  have kY : ∀ K, SSet.KanComplex (Y.obj K) := fun K => hY.kanComplex_obj 0 K.unop
  have sUP := isNFoldSegal_underlyingSegal (n + 1) P kP hP.1
  have sUY := isNFoldSegal_underlyingSegal (n + 1) Y kY hY
  have hε : IsDwyerKanEquivalence ((underlyingSegalCounit (n + 1)).app P) :=
    isDwyerKanEquivalence_of_forall_isWeakEquivalence _
      (fun K => sUP.1.kanComplex_obj 0 K.unop) kP
      fun K => isWeakEquivalence_underlyingSegalCounit_app_app (n + 1) P kP hP.2 K
  obtain ⟨va, hva⟩ := objMap_underlyingSegalCounit_surjective (n + 1) P a
  obtain ⟨vb, hvb⟩ := objMap_underlyingSegalCounit_surjective (n + 1) P b
  have hv : IsEquivalentObj ((underlyingSegal (n + 1)).obj P) va vb :=
    hε.isEquivalentObj_of_map_of_isNFoldSegal sUP hP (by rwa [hva, hvb])
  have hnat : ∀ v, objMap ((underlyingSegalCounit (n + 1)).app Y)
      (objMap ((underlyingSegal (n + 1)).map φ) v) =
        objMap φ (objMap ((underlyingSegalCounit (n + 1)).app P) v) := fun v =>
    congrArg (fun t => objMap t v) ((underlyingSegalCounit (n + 1)).naturality φ)
  have same : ∀ v v' : ((underlyingSegal (n + 1)).obj Y).Obj,
      objMap ((underlyingSegalCounit (n + 1)).app Y) v =
        objMap ((underlyingSegalCounit (n + 1)).app Y) v' →
        IsEquivalentObj ((underlyingSegal (n + 1)).obj Y) v v' := fun v v' hvv' => by
    have := sUY.1.kanComplex_obj 0 (zeroIndex (n + 1))
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _
      ((bijective_mapπ₀_of_isWeakEquivalence
        (isWeakEquivalence_underlyingSegalCounit_app_zeroIndex (n + 1) Y kY)).1
        (congrArg SSet.π₀.mk hvv') : SSet.π₀.mk v = SSet.π₀.mk v')
    exact isEquivalentObj_of_edge _ e
  exact ((same w _ (by rw [hnat, hva, hw])).trans_of_isNFoldSegal sUY
    (IsEquivalentObj.map ((underlyingSegal (n + 1)).map φ) hv)).trans_of_isNFoldSegal sUY
    (same _ w' (by rw [hnat, hvb, hw']))

/-- If the tuples of simplices of the nerve of a category `C` with common vertices map to a
2-uple Segal space `Y`, then objects of the underlying 2-fold Segal space of `Y` over the images
of two objects of `C` with morphisms in both directions are equivalent. -/
theorem isEquivalentObj_underlyingSegal_of_map_chaoticNerve {C : Type u} [Category.{u} C]
    {Y : NUpleSimplicialSpace.{u} 2} (hY : IsNUpleSegal Y)
    (φ : chaoticNerve.obj (nerve C) ⟶ Y) {a b : C} (f : a ⟶ b) (g : b ⟶ a)
    {w w' : ((underlyingSegal 2).obj Y).Obj}
    (hw : objMap ((underlyingSegalCounit 2).app Y) w =
      objMap φ (chaoticNerve.vertex _ (nerveEquiv.symm a)))
    (hw' : objMap ((underlyingSegalCounit 2).app Y) w' =
      objMap φ (chaoticNerve.vertex _ (nerveEquiv.symm b))) :
    IsEquivalentObj ((underlyingSegal 2).obj Y) w w' :=
  isEquivalentObj_underlyingSegal_of_map (chaoticNerve.isNFoldSegal (nerve C)) hY φ
    ((isEquivalentObj_chaoticNerve_iff a b).2 ⟨⟨f⟩, ⟨g⟩⟩) hw hw'

/-- A point at the level `(1, 0)` of a 2-uple simplicial space `Y` is the image of the arrow of
the tuples of simplices of the interval: there is a map from these tuples to `Y` sending the
two ends to the restrictions of the point along the two vertices of `⦋1⦌`. -/
theorem exists_map_chaoticNerve_fin_two (Y : NUpleSimplicialSpace.{0} 2)
    (c : (Y.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌) :
    ∃ φ : chaoticNerve.obj (nerve (Fin 2)) ⟶ Y,
      ∀ f : zeroIndex 2 ⟶ (consFunctor 1).obj (⦋1⦌, zeroIndex 1),
        objMap φ (chaoticNerve.vertex _ (nerveEquiv.symm ((f 0).toOrderHom 0))) =
          (Y.map f.op).app _ c := by
  let K₁ : Fin 2 → SimplexCategory := (consFunctor 1).obj (⦋1⦌, zeroIndex 1)
  let g : ∀ K : (Fin 2 → SimplexCategory)ᵒᵖ, (chaoticCells (nerve (Fin 2))).obj K →
      (K.unop ⟶ K₁) := fun K s => fun
    | 0 => SimplexCategory.mkHom ⟨fun j => (s.1 0).obj j, fun _ _ h =>
        ((s.1 0).map (homOfLE h)).le⟩
    | 1 => SimplexCategory.const _ ⦋0⦌ 0
  refine ⟨{ app := fun K => discreteVertexMap fun s => (Y.map (g K s).op).app _ c
            naturality := fun K K' ψ => discrete_source_hom_ext fun s => ?_ }, fun f => ?_⟩
  · refine (discreteVertexMap_app_zero _ _).trans (Eq.trans ?_
      (congrArg ((Y.map ψ).app (op ⦋0⦌)) (discreteVertexMap_app_zero _ _).symm))
    have hg : g K' ((chaoticCells (nerve (Fin 2))).map ψ s) = ψ.unop ≫ g K s := by
      refine funext fun
        | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => ?_))
        | 1 => Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _
      exact congrArg (fun F : ComposableArrows (Fin 2) 0 => F.obj 0)
        (s.2 ((ψ.unop 1).toOrderHom 0) ((ψ.unop 0).toOrderHom j))
    exact (congrArg (fun h => (Y.map h.op).app (op ⦋0⦌) c) hg).trans
      (congrArg (fun t => t.app (op ⦋0⦌) c) (Y.map_comp (g K s).op ψ))
  · refine (discreteVertexMap_app_zero _ _).trans
      (congrArg (fun h => (Y.map (Quiver.Hom.op h)).app (op ⦋0⦌) c) (funext fun
        | 0 => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => congrArg (f 0).toOrderHom
            (Subsingleton.elim (α := Fin 1) 0 j)))
        | 1 => Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _))

/-- Along a Dwyer–Kan equivalence `f` and any map `g` of 2-uple simplicial spaces, an arrow
between the images under `f` gives an arrow between the images under `g`. -/
theorem IsDwyerKanEquivalence.nonempty_homSpace_obj_of_span
    {X Y Z : NUpleSimplicialSpace.{u} 2} {f : X ⟶ Y} (hf : IsDwyerKanEquivalence f) (g : X ⟶ Z)
    (x x' : X.Obj) {y y' : Y.Obj} (hy : objMap f x = y) (hy' : objMap f x' = y')
    (e : (Y.homSpace y y').Obj) : Nonempty (Z.homSpace (objMap g x) (objMap g x')).Obj := by
  subst hy hy'
  obtain ⟨e', -⟩ := (hf.2 x x').1 e
  exact ⟨objMap (homSpaceMap g x x') e'⟩

/-- A point at the level `(1, 0)` of a 2-uple simplicial space `Y` gives an arrow of the underlying
2-fold Segal space of `Y` between two objects over its two ends. -/
theorem exists_arrow_underlyingSegal_two {Y : NUpleSimplicialSpace.{0} 2}
    (c : (Y.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌)
    (f₀ f₁ : zeroIndex 2 ⟶ (consFunctor 1).obj (⦋1⦌, zeroIndex 1))
    (h₀ : (f₀ 0).toOrderHom 0 = (0 : Fin 2)) (h₁ : (f₁ 0).toOrderHom 0 = (1 : Fin 2)) :
    ∃ w w' : ((underlyingSegal 2).obj Y).Obj,
      objMap ((underlyingSegalCounit 2).app Y) w = (Y.map f₀.op).app _ c ∧
      objMap ((underlyingSegalCounit 2).app Y) w' = (Y.map f₁.op).app _ c ∧
        Nonempty (((underlyingSegal 2).obj Y).homSpace w w').Obj := by
  obtain ⟨φ, hφ⟩ := exists_map_chaoticNerve_fin_two Y c
  let P := chaoticNerve.obj (nerve (Fin 2))
  have hP : IsNFoldSegal P := chaoticNerve.isNFoldSegal _
  have kP : ∀ K, SSet.KanComplex (P.obj K) := fun K => hP.1.kanComplex_obj 0 K.unop
  have sUP := isNFoldSegal_underlyingSegal 2 P kP hP.1
  have hε : IsDwyerKanEquivalence ((underlyingSegalCounit 2).app P) :=
    isDwyerKanEquivalence_of_forall_isWeakEquivalence _
      (fun K => sUP.1.kanComplex_obj 0 K.unop) kP
      fun K => isWeakEquivalence_underlyingSegalCounit_app_app 2 P kP hP.2 K
  choose v hv using fun i : Fin 2 => objMap_underlyingSegalCounit_surjective 2 P
    (chaoticNerve.vertex _ (nerveEquiv.symm i))
  have hw : ∀ (f : zeroIndex 2 ⟶ (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) (i : Fin 2),
      (f 0).toOrderHom 0 = i →
        objMap ((underlyingSegalCounit 2).app Y) (objMap ((underlyingSegal 2).map φ) (v i)) =
          (Y.map f.op).app _ c := by
    intro f i hi
    subst hi
    exact (congrArg (fun t => objMap t (v _)) ((underlyingSegalCounit 2).naturality φ)).trans
      ((congrArg (objMap φ) (hv _)).trans (hφ f))
  refine ⟨_, _, hw f₀ 0 h₀, hw f₁ 1 h₁, ?_⟩
  obtain ⟨q, -⟩ := chaoticNerve.exists_objEdge_eq (nerve (Fin 2)) _ _
    (nerve.edgeMk (homOfLE (Fin.zero_le (1 : Fin 2))))
  exact hε.nonempty_homSpace_obj_of_span ((underlyingSegal 2).map φ) (v 0) (v 1) (hv 0) (hv 1) q

end HigherCat
