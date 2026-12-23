import Canon.HigherCat.HomSpace
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherCat.Suspension
import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.SourceTarget

/-!
# Strict and homotopy spaces of arrows

The space of morphisms `Canon.MultiSimplicialSpace.Hom x y` of a multi-simplicial
space is the strict fibre of source and target over `(x, y)`, formed from the slice along the
first index that puts a simplex in front by `Fin.cons`. It maps to the space of arrows
`HigherCat.NUpleSimplicialSpace.homSpace x y`, the homotopy fibre, by constant paths:
`HigherCat.homTo`. The map is natural, carries identities to identity arrows and, for an
injectively fibrant space, is a weak homotopy equivalence at every level, source and target
being Kan fibrations there.

## Main definitions

* `HigherCat.sliceIso`: the two ways of splitting off the first index agree.
* `HigherCat.homTo`: the comparison map.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen
open Canon.MultiSimplicialSpace (sliceMap sourceMap targetMap objectSimplex homι mapHom)

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ}

/-- The two functors that put a simplex in front of a multi-index agree. -/
def consIso (n : ℕ) : Canon.MultiSimplex.cons n ≅ consFunctor n :=
  NatIso.ofComponents
    (fun p => CategoryTheory.Pi.isoMk fun i =>
      eqToIso (by cases i using Fin.cases <;> rfl))
    fun {p q} f => by
      funext i
      cases i using Fin.cases with
      | zero =>
        change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1
        simp
      | succ i =>
        change f.2 i ≫ 𝟙 _ = 𝟙 _ ≫ f.2 i
        simp

/-- The two ways of splitting off the first index of an (n+1)-uple simplicial space agree. -/
def sliceIso (X : NUpleSimplicialSpace.{u} (n + 1)) :
    Canon.MultiSimplicialSpace.slice X ≅ X.curry :=
  Functor.curry.mapIso (Functor.isoWhiskerLeft _
    (Functor.isoWhiskerRight (NatIso.op (consIso n).symm) X))

variable {X Y : NUpleSimplicialSpace.{u} (n + 1)}

/-- The comparison of the two slices is natural in the space. -/
theorem sliceMap_comp_sliceIso (F : X ⟶ Y) (a : SimplexCategoryᵒᵖ) :
    sliceMap F a ≫ (sliceIso Y).hom.app a = (sliceIso X).hom.app a ≫ (curryMap F).app a := by
  ext k : 2
  exact (F.naturality _).symm

/-- The comparison of the two slices carries the degenerate images of an object to each
other. -/
theorem const_objectSimplex_comp_sliceIso (x : X.Obj) (k : Fin n → SimplexCategory) :
    SSet.const (objectSimplex x k) ≫ ((sliceIso X).hom.app (op ⦋0⦌)).app (op k) =
      (X.objPoint x).app (op k) := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  change (X.map _ ≫ X.map _).app (op ⦋0⦌) x = (X.map _).app (op ⦋0⦌) x
  rw [← X.map_comp]
  congr 3

/-- The strict space of morphisms is the fibre of source and target over the degenerate images
of the two objects. -/
theorem isPullback_homι (x y : X.Obj) (k : Fin n → SimplexCategory) :
    IsPullback ((homι x y).app (op k)) (SSet.stdSimplex.isTerminalObj₀.from _)
      (lift ((sourceMap X).app (op k)) ((targetMap X).app (op k)))
      (lift (SSet.const (objectSimplex x k)) (SSet.const (objectSimplex y k))) := by
  have key : ∀ {S : SSet.{u}} (a : S _⦋0⦌) {l : SimplexCategoryᵒᵖ} (σ : S.obj l)
      (t : (Δ[0] : SSet.{u}).obj l),
      σ ∈ (SSet.Subcomplex.ofSimplex a).obj l ↔ σ = (SSet.const a : Δ[0] ⟶ S).app l t := by
    intro S a l σ t
    rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
    constructor
    · rintro ⟨f, rfl⟩
      exact congrArg (fun g : l.unop ⟶ ⦋0⦌ => S.map g.op a) (Subsingleton.elim _ _)
    · exact fun h => ⟨SimplexCategory.const _ _ 0, h.symm⟩
  refine isPullback_of_forall_app ?_ (fun l σ τ h _ => Subtype.ext h) ?_
  · refine SSet.hom_ext fun l => ?_
    ext σ
    exact Prod.ext ((key _ _ _).1 σ.2.1) ((key _ _ _).1 σ.2.2)
  · intro l σ t h
    exact ⟨⟨σ, (key _ _ t).2 (congrArg Prod.fst h), (key _ _ t).2 (congrArg Prod.snd h)⟩,
      rfl, point_obj_ext _ _⟩

/-- Sources and targets in the two slices correspond. -/
theorem lift_sourceMap_comp_sliceIso (X : NUpleSimplicialSpace.{u} (n + 1))
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    lift ((sourceMap X).app k) ((targetMap X).app k) ≫
        (((sliceIso X).hom.app (op ⦋0⦌)).app k ⊗ₘ ((sliceIso X).hom.app (op ⦋0⦌)).app k) =
      ((sliceIso X).hom.app (op ⦋1⦌)).app k ≫
        (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k := by
  rw [lift_map, ← SimplexCategory.δ_one_eq_const, ← SimplexCategory.δ_zero_eq_const]
  have h : ∀ i : Fin 2,
      (((Canon.MultiSimplicialSpace.slice X).map (SimplexCategory.δ i).op).app k) ≫
          ((sliceIso X).hom.app (op ⦋0⦌)).app k =
        ((sliceIso X).hom.app (op ⦋1⦌)).app k ≫
          (X.curry.map (SimplexCategory.δ i).op).app k := fun i => by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, (sliceIso X).hom.naturality]
  refine (congrArg₂ lift (h 1) (h 0)).trans ?_
  exact (comp_lift _ _ _).symm

/-- The morphisms from `x` to `y` lie over the degenerate images of `x` and `y`, in the slice
of `HigherCat.NUpleSimplicialSpace.curry`. -/
theorem homι_sliceIso_ends (x y : X.Obj) :
    (homι x y ≫ (sliceIso X).hom.app (op ⦋1⦌)) ≫
        lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      toTerminal _ ≫ lift (X.objPoint x) (X.objPoint y) := by
  refine NatTrans.ext (funext fun k => ?_)
  refine ((Category.assoc _ _ _).trans
    (congrArg ((homι x y).app k ≫ ·) (lift_sourceMap_comp_sliceIso X k).symm)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (isPullback_homι x y k.unop).w).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine (lift_map _ _ _ _).trans ?_
  exact congrArg₂ lift (const_objectSimplex_comp_sliceIso x k.unop)
    (const_objectSimplex_comp_sliceIso y k.unop)

/-- At each level the morphisms from `x` to `y` lie over the degenerate images of `x` and
`y`. -/
theorem homι_sliceIso_ends_app (x y : X.Obj) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (homι x y ≫ (sliceIso X).hom.app (op ⦋1⦌)).app k ≫
        (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k =
      (toTerminal (Canon.MultiSimplicialSpace.Hom x y)).app k ≫
        (lift (X.objPoint x) (X.objPoint y)).app k :=
  congrArg (fun φ => NatTrans.app φ k) (homι_sliceIso_ends x y)

/-- The map from the strict space of morphisms to the space of arrows, by constant paths. -/
noncomputable def homTo (X : NUpleSimplicialSpace.{u} (n + 1)) (x y : X.Obj) :
    Canon.MultiSimplicialSpace.Hom x y ⟶ X.homSpace x y :=
  hoPullbackFunctor.lift (homι_sliceIso_ends x y)

/-- A map of spaces commutes with the comparison maps. -/
theorem mapHom_comp_homTo (F : X ⟶ Y) (x y : X.Obj) :
    mapHom F x y ≫ homTo Y (objMap F x) (objMap F y) = homTo X x y ≫ homSpaceMap F x y := by
  refine NatTrans.ext (funext fun k => ?_)
  have hf : lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
      ((curryMap F).app (op ⦋0⦌) ⊗ₘ (curryMap F).app (op ⦋0⦌)) =
      (curryMap F).app (op ⦋1⦌) ≫ lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    ext : 1 <;> simp
  have hg : lift (X.objPoint x) (X.objPoint y) ≫
      ((curryMap F).app (op ⦋0⦌) ⊗ₘ (curryMap F).app (op ⦋0⦌)) =
      𝟙 _ ≫ lift (Y.objPoint (objMap F x)) (Y.objPoint (objMap F y)) := by
    ext : 1 <;> simp [objPoint_comp_curryMap]
  refine (hoPullback.comp_lift (homι_sliceIso_ends_app (objMap F x) (objMap F y) k)
    ((mapHom F x y).app k)).trans ((hoPullback.lift_congr _ ?_
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
      (hoPullback.lift_map (homι_sliceIso_ends_app x y k) _ _ _
        (congrArg (fun φ => NatTrans.app φ k) hf) (congrArg (fun φ => NatTrans.app φ k) hg)).symm)
  exact congrArg (fun φ => (homι x y).app k ≫ φ)
    (congrArg (fun φ => NatTrans.app φ k) (sliceMap_comp_sliceIso F (op ⦋1⦌)))

/-- The identity morphism goes to the identity arrow. -/
theorem objMap_homTo_identity (x : X.Obj) :
    objMap (homTo X x x) (Canon.MultiSimplicialSpace.identity x) = X.idHom x := by
  have ha : (SSet.const (Canon.MultiSimplicialSpace.identity x) :
        Δ[0] ⟶ (Canon.MultiSimplicialSpace.Hom x x).obj (op (zeroIndex n))) ≫
      (homι x x).app (op (zeroIndex n)) ≫
        ((sliceIso X).hom.app (op ⦋1⦌)).app (op (zeroIndex n)) =
      (X.objPoint x).app (op (zeroIndex n)) ≫ (X.curry.σ 0).app (op (zeroIndex n)) := by
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
    refine congrArg SSet.const ?_
    change (X.map _ ≫ X.map _).app (op ⦋0⦌) x = (X.map _ ≫ X.map _).app (op ⦋0⦌) x
    rw [← X.map_comp, ← X.map_comp]
    congr 3
  unfold idHom
  refine Eq.trans ?_ (congrArg SSet.yonedaEquiv ((hoPullback.comp_lift
    (homι_sliceIso_ends_app x x (op (zeroIndex n)))
    (SSet.const (Canon.MultiSimplicialSpace.identity x))).trans
      (hoPullback.lift_congr _ ha (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))))
  exact ((SSet.yonedaEquiv_comp _ _).trans
    (congrArg _ (SSet.yonedaEquiv_const _))).symm

/-- For an injectively fibrant space the comparison map is a weak homotopy equivalence at
every level: strict fibres of Kan fibrations are homotopy fibres. -/
theorem isWeakEquivalence_homTo (hX : Canon.IsInjectivelyFibrant X) (x y : X.Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((homTo X x y).app k) := by
  have := Canon.MultiSimplicialSpace.fibration_source_target hX k.unop
  have h := isWeakEquivalence_hoPullback_lift_of_fibration_fst
    (isPullback_homι x y k.unop)
  have hγ : (lift (SSet.const (objectSimplex x k.unop)) (SSet.const (objectSimplex y k.unop))) ≫
      (((sliceIso X).hom.app (op ⦋0⦌)).app k ⊗ₘ ((sliceIso X).hom.app (op ⦋0⦌)).app k) =
      𝟙 _ ≫ (lift (X.objPoint x) (X.objPoint y)).app k := by
    rw [lift_map, Category.id_comp]
    exact congrArg₂ lift (const_objectSimplex_comp_sliceIso x k.unop)
      (const_objectSimplex_comp_sliceIso y k.unop)
  have hi := hoPullback.isIso_map _ (𝟙 (Δ[0] : SSet.{u})) _
    (lift_sourceMap_comp_sliceIso X k) hγ
  refine (congrArg IsWeakEquivalence ((hoPullback.lift_map (isPullback_homι x y k.unop).w _ _ _
    (lift_sourceMap_comp_sliceIso X k) hγ).trans (hoPullback.lift_congr
      (p' := (homι x y ≫ (sliceIso X).hom.app (op ⦋1⦌)).app k)
      (q' := (toTerminal (Canon.MultiSimplicialSpace.Hom x y)).app k) _ rfl
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))).mp ?_
  exact h.comp (@isWeakEquivalence_of_isIso _ _ _ hi)

end HigherCat
