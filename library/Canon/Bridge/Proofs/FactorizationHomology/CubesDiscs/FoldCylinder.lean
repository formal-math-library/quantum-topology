import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.Fold
import Canon.Lemmas.InfinityCat.CoherentReplacement
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoherentNerve.Factor

/-!
# The fold as a homotopy on the active simplices of the collage

On the simplices of the collage whose objects have at most one piece and whose morphisms forget
no member, the lifts along the folds form a cylinder in the families of pieces, from the map
forgetting the sides to the map that puts all cubes of an object in their union.

## Main definitions and results

* `FactorizationHomology.CubeCollage.foldable`, `foldCylinder`.
* `FactorizationHomology.CubeCollage.ι₀_foldCylinder`.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory CoherentNerve

noncomputable section

namespace FactorizationHomology.CubeCollage

open Canon.coherentNerve (objAt)

variable {n : ℕ}

/-- The simplices of the collage on objects with at most one piece whose morphisms forget no
member. -/
def foldable (n : ℕ) : (nerve n).Subcomplex where
  obj m := {S | (∀ z, IsUnary (objAt S z)) ∧ ∀ z w L p t i,
    FrFam.Hom.index (homAt ((S.map z w).app L p) t).1 i ≠ none}
  map g S hS := by
    let F := SimplicialThickening.functor g.unop.toOrderHom.uliftMap
    exact ⟨fun z => hS.1 (F.obj z),
      fun z w L p t i => hS.2 (F.obj z) (F.obj w) L ((F.map z w).app L p) t i⟩

/-- Simplices of morphisms that forget no member lift uniquely to the ends of the fold. -/
theorem existsUnique_sideSimplex {s t : Fin 2} (hst : s ≤ t) {B C : CubeCollage n}
    (hC : IsUnary C) {d : SimplexCategoryᵒᵖ} (e : (B ⟶[SSet.{0}] C).obj d)
    (he : ∀ τ i, FrFam.Hom.index (homAt e τ).1 i ≠ none) :
    ∃! y : (sHom (foldEnd.{w} s B) (foldEnd t C)).obj d,
      ∀ τ, IsSideLift s t (homAt e τ) (FrFam.simplexMap y τ) := by
  refine (TopCat.toSSetObjEquiv (TopCat.of (foldEnd.{w} s B ⟶ foldEnd t C)) d).existsUnique_congr
    (p := fun y => ∀ τ, IsSideLift s t (homAt e τ) (FrFam.simplexMap y τ))
    (q := fun z => ∀ τ, IsSideLift s t (homAt e τ) (z τ)) (fun _ => Iff.rfl) |>.2 ?_
  exact existsUnique_sideLift hst hC (TopCat.toSSetObjEquiv (TopCat.of (B ⟶ C)) d e) he

/-- The lift of a simplex of morphisms to the ends of the fold. -/
def sideSimplex {s t : Fin 2} (hst : s ≤ t) {B C : CubeCollage n} (hC : IsUnary C)
    {d : SimplexCategoryᵒᵖ} (e : (B ⟶[SSet.{0}] C).obj d)
    (he : ∀ τ i, FrFam.Hom.index (homAt e τ).1 i ≠ none) :
    (sHom (foldEnd.{w} s B) (foldEnd t C)).obj d :=
  (existsUnique_sideSimplex hst hC e he).choose

theorem isSideLift_sideSimplex {s t : Fin 2} (hst : s ≤ t) {B C : CubeCollage n} (hC : IsUnary C)
    {d : SimplexCategoryᵒᵖ} (e : (B ⟶[SSet.{0}] C).obj d)
    (he : ∀ τ i, FrFam.Hom.index (homAt e τ).1 i ≠ none) (τ) :
    IsSideLift s t (homAt e τ) (FrFam.simplexMap (sideSimplex.{w} hst hC e he) τ) :=
  (existsUnique_sideSimplex hst hC e he).choose_spec.1 τ

theorem eq_sideSimplex {s t : Fin 2} (hst : s ≤ t) {B C : CubeCollage n} (hC : IsUnary C)
    {d : SimplexCategoryᵒᵖ} (e : (B ⟶[SSet.{0}] C).obj d)
    (he : ∀ τ i, FrFam.Hom.index (homAt e τ).1 i ≠ none)
    {y : (sHom (foldEnd.{w} s B) (foldEnd t C)).obj d}
    (hy : ∀ τ, IsSideLift s t (homAt e τ) (FrFam.simplexMap y τ)) :
    y = sideSimplex hst hC e he :=
  (existsUnique_sideSimplex hst hC e he).choose_spec.2 y hy

/-- The values of the cylinder on a simplex. -/
def foldDiagram {m : SimplexCategoryᵒᵖ} (S : (foldable n : SSet.{0}).obj m)
    (τ : Fin (m.unop.len + 1) →o Fin 2) :
    CoherentNerve.Diagram fun i : ULift.{0} (Fin (m.unop.len + 1)) =>
      foldEnd.{w} (τ i.down) (objAt S.1 ⟨i⟩) where
  app i j d s := sideSimplex (τ.monotone (Chains.le_of_chain s : i ≤ j)) (S.2.1 ⟨j⟩)
    ((S.1.map ⟨i⟩ ⟨j⟩).app d s) fun t => S.2.2 ⟨i⟩ ⟨j⟩ d s t
  app_map i j d d' θ s := by
    refine (eq_sideSimplex _ _ _ _ fun t => ?_).symm
    rw [NatTrans.naturality_apply (S.1.map ⟨i⟩ ⟨j⟩) θ s]
    exact isSideLift_sideSimplex _ _ _ _ (stdSimplex.map θ.unop t)
  app_id i d := by
    refine (eq_sideSimplex _ _ _ _ fun t => ?_).symm
    have hid : (S.1.map ⟨i⟩ ⟨i⟩).app d (Chains.id i d) =
        (eId SSet.{0} (objAt S.1 ⟨i⟩)).app d PUnit.unit :=
      congrArg (fun φ => φ.app d PUnit.unit) (S.1.map_id ⟨i⟩)
    rw [hid, homAt_id]
    exact isSideLift_id _ _
  app_comp i j k d s s' := by
    refine (eq_sideSimplex _ _ _ _ fun t => ?_).symm
    have hcomp : (S.1.map ⟨i⟩ ⟨k⟩).app d (Chains.comp s s') =
        (eComp SSet.{0} (objAt S.1 ⟨i⟩) (objAt S.1 ⟨j⟩) (objAt S.1 ⟨k⟩)).app d
          ((S.1.map ⟨i⟩ ⟨j⟩).app d s, (S.1.map ⟨j⟩ ⟨k⟩).app d s') :=
      congrArg (fun φ : ((SimplicialThickening.mk i ⟶[SSet] SimplicialThickening.mk j) ⊗
        (SimplicialThickening.mk j ⟶[SSet] SimplicialThickening.mk k) : SSet.{0}) ⟶
          (objAt S.1 ⟨i⟩ ⟶[SSet.{0}] objAt S.1 ⟨k⟩) => φ.app d (s, s'))
            (S.1.map_comp ⟨i⟩ ⟨j⟩ ⟨k⟩)
    rw [hcomp]
    refine (congrArg₂ (IsSideLift.{w} (τ i.down) (τ k.down)) (homAt_comp _ _ t)
      (FrFam.simplexMap_sComp _ _ t)).mpr ?_
    exact (isSideLift_sideSimplex _ _ _ _ t).comp (isSideLift_sideSimplex _ _ _ _ t)

/-- The cylinder from the families of single cubes to their unions. -/
def foldCylinder (n : ℕ) :
    SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0}) ⊗ Δ[1] ⟶ FrOp.{w} n where
  app m := ↾fun q => (foldDiagram q.1.down (SSet.stdSimplex.asOrderHom q.2)).toFunctor
  naturality m m' g := by
    ext q
    exact EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans rfl

/-- The cylinder starts at the map forgetting the sides. -/
theorem ι₀_foldCylinder :
    SSet.ι₀ ≫ foldCylinder.{w} n =
      SSet.uliftFunctor.{w, 0}.map (foldable n).ι ≫ upToFrOp n := by
  ext m ⟨S⟩
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => (Category.comp_id _).trans ?_
  ext d s
  exact Eq.symm (eq_sideSimplex.{w} (s := 0) (t := 0) le_rfl (S.2.1 j) ((S.1.map i j).app d s)
    (S.2.2 i j d s) fun t => isSideLift_zero _ (S.2.2 i j d s t))

end FactorizationHomology.CubeCollage
