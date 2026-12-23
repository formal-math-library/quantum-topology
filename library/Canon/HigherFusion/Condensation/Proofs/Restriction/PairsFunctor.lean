import Canon.HigherFusion.Condensation.Proofs.Restriction.Pairs

/-!
# Functors into categories of pairs

A functor acts by composing with an action, and a functor into the category acting together with
compatible maps between the targets gives a functor into the pairs that agree.

## Main definitions

* `HigherFusion.Condensation.FamilyAction.comp φ G`: the action through a functor.
* `HigherFusion.Condensation.Pairs.liftFunctor`: the functor into the pairs.
* `HigherFusion.Condensation.Pairs.mapFunctor`: the pairs through a functor, in the pairs.
-/

open CategoryTheory MonoidalCategory Limits

universe u

namespace HigherFusion.Condensation

open Canon HigherCat

variable {n : ℕ} {B : MultiSimplicialSpace.{u} (n + 1)} {C C' D : Type u}
  [EnrichedCategory (NUpleSimplicialSpace.{u} n) C]
  [EnrichedCategory (NUpleSimplicialSpace.{u} n) C']
  [EnrichedCategory (NUpleSimplicialSpace.{u} n) D]

/-- The action of a category through a functor to the category acting. -/
def FamilyAction.comp {x : C → Over B} (φ : FamilyAction C x)
    (G : EnrichedFunctor (NUpleSimplicialSpace.{u} n) C' C) :
    FamilyAction C' (fun i => x (G.obj i)) where
  map i j := G.map i j ≫ φ.map (G.obj i) (G.obj j)
  map_id i := by rw [← Category.assoc, G.map_id, φ.map_id]
  map_comp i j l := by
    rw [← Category.assoc, G.map_comp, Category.assoc, φ.map_comp, ← Category.assoc,
      tensorHom_comp_tensorHom]

namespace Pairs

variable {x y : C → Over B} (φ : FamilyAction C x) (s : ∀ i, x i ⟶ y i)
  (G : EnrichedFunctor (NUpleSimplicialSpace.{u} n) D C)
  (H : ∀ i j : D, enrichedHom (n := n) i j ⟶ mapsAlongLevels (y (G.obj i)) (y (G.obj j)))

/-- The functor into the pairs given by a functor and compatible maps between the targets. -/
noncomputable def liftFunctor
    (Hid : ∀ i, enrichedId i ≫ H i i = mapsAlongLevels.id (y (G.obj i)))
    (Hcomp : ∀ i j l, enrichedComp i j l ≫ H i l =
      (H i j ⊗ₘ H j l) ≫ mapsAlongLevels.comp _ _ _)
    (w : ∀ i j, (G.map i j ≫ φ.map (G.obj i) (G.obj j)) ≫
        mapsAlongLevels.postcomp (x (G.obj i)) (s (G.obj j)) =
      H i j ≫ mapsAlongLevels.precomp (s (G.obj i)) (y (G.obj j))) :
    EnrichedFunctor (NUpleSimplicialSpace.{u} n) D (Pairs φ s) where
  obj i := G.obj i
  map i j := pullback.lift (G.map i j) (H i j) (by rw [← Category.assoc]; exact w i j)
  map_id i := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      exact (G.map_id i).trans (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, pullback.lift_snd]
      exact (Hid i).trans (pullback.lift_snd _ _ _).symm
  map_comp i j l := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.assoc]
      refine (G.map_comp i j l).trans (Eq.trans ?_
        (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm)
      rw [tensorHom_comp_tensorHom_assoc, pullback.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]
      refine (Hcomp i j l).trans (Eq.trans ?_ (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm)
      rw [tensorHom_comp_tensorHom_assoc, pullback.lift_snd, pullback.lift_snd]

/-- The pairs through a functor to the category acting, in the pairs of the action. -/
noncomputable def mapFunctor (K : EnrichedFunctor (NUpleSimplicialSpace.{u} n) C' C) :
    EnrichedFunctor (NUpleSimplicialSpace.{u} n) (Pairs (φ.comp K) fun i => s (K.obj i))
      (Pairs φ s) :=
  liftFunctor φ s ((fstFunctor (φ.comp K) fun i => s (K.obj i)).comp _ K)
    (fun _ _ => pullback.snd _ _) (fun _ => pullback.lift_snd _ _ _)
    (fun _ _ _ => pullback.lift_snd _ _ _) fun i j => by
      refine Eq.trans ?_ pullback.condition
      exact congrArg (· ≫ _) (Category.assoc _ _ _) |>.trans (Category.assoc _ _ _)

end Pairs

end HigherFusion.Condensation
