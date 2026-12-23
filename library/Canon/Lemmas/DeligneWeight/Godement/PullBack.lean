/-
Naturality of the pull-back of Godement's resolutions.
-/
import Canon.Lemmas.DeligneWeight.Godement.Basic

/-!
# The pull-back of Godement's resolutions

The pull-back of Godement's resolutions along a continuous map commutes with their coboundaries and
with the maps of resolutions that maps of presheaves give.

## Main results

* `ComparisonTheorems.DeligneWeight.godementMap_comp_godementPullback`
* `ComparisonTheorems.DeligneWeight.godementCoboundary_comp_godementPullback`
-/

open CategoryTheory TopologicalSpace Opposite TopCat.Presheaf
open scoped AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.DeligneWeight

variable {X Y : TopCat.{0}} (f : X ⟶ Y) {F F' : RationalPresheaf X}

variable (F) in
/-- The germs of a section commute with the pull-back. -/
theorem toDiscontinuous_comp_discontinuousPullback :
    toDiscontinuous (f _* F) ≫ discontinuousPullback f F =
      (pushforward _ f).map (toDiscontinuous F) :=
  NatTrans.ext <| funext fun V => ModuleCat.hom_ext <| LinearMap.ext fun s => funext fun x =>
    ConcreteCategory.congr_hom (stalkPushforward_germ _ f F V.unop x.1 x.2) s

/-- The maps of stalks that a continuous map gives are natural in the presheaf. -/
theorem stalkPushforward_stalkMap (φ : F ⟶ F') (x : X) (s : (f _* F).stalk (f x)) :
    F'.stalkPushforward _ f x (stalkMap ((pushforward _ f).map φ) (f x) s) =
      stalkMap φ x (F.stalkPushforward _ f x s) := by
  obtain ⟨V, hV, s, rfl⟩ := exists_germ_eq (f _* F) s
  have h (F : RationalPresheaf X) (s : (f _* F).obj (op V)) :
      F.stalkPushforward _ f x ((f _* F).germ V (f x) hV s) =
        F.germ ((Opens.map f).obj V) x hV s :=
    ConcreteCategory.congr_hom (stalkPushforward_germ _ f F V x hV) s
  rw [stalkMap_germ, h, h]
  exact (stalkMap_germ φ (U := (Opens.map f).obj V) hV s).symm

/-- The pull-back of discontinuous sections is natural in the presheaf. -/
theorem discontinuousMap_comp_discontinuousPullback (φ : F ⟶ F') :
    discontinuousMap ((pushforward _ f).map φ) ≫ discontinuousPullback f F' =
      discontinuousPullback f F ≫ (pushforward _ f).map (discontinuousMap φ) :=
  NatTrans.ext <| funext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun s => funext fun x =>
    stalkPushforward_stalkMap f φ x.1 (s ⟨f x.1, x.2⟩)

/-- **The pull-back of Godement's resolutions is natural** in the presheaf. -/
theorem godementMap_comp_godementPullback (φ : F ⟶ F') (n : ℕ) :
    godementMap ((pushforward _ f).map φ) n ≫ godementPullback f F' n =
      godementPullback f F n ≫ (pushforward _ f).map (godementMap φ n) := by
  induction n with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ n ih =>
    change discontinuousMap (godementMap ((pushforward _ f).map φ) n) ≫
      discontinuousMap (godementPullback f F' n) ≫ discontinuousPullback f (godement F' n) =
        (discontinuousMap (godementPullback f F n) ≫ discontinuousPullback f (godement F n)) ≫
          (pushforward _ f).map (discontinuousMap (godementMap φ n))
    rw [← Category.assoc, ← discontinuousMap_comp, ih, discontinuousMap_comp, Category.assoc,
      Category.assoc, discontinuousMap_comp_discontinuousPullback]

variable (F) in
/-- **The pull-back of Godement's resolutions commutes with the coboundaries.** -/
theorem godementCoboundary_comp_godementPullback (n : ℕ) :
    godementCoboundary (f _* F) n ≫ godementPullback f F (n + 1) =
      godementPullback f F n ≫ (pushforward _ f).map (godementCoboundary F n) := by
  induction n with
  | zero =>
    change toDiscontinuous (f _* F) ≫ discontinuousMap (𝟙 _) ≫ discontinuousPullback f F =
      𝟙 _ ≫ (pushforward _ f).map (toDiscontinuous F)
    rw [← toDiscontinuous_comp_discontinuousPullback, ← Category.assoc, ← comp_toDiscontinuous,
      Category.assoc]
  | succ n ih =>
    have h₁ : toDiscontinuous (godement (f _* F) (n + 1)) ≫ godementPullback f F (n + 2) =
        godementPullback f F (n + 1) ≫ (pushforward _ f).map (toDiscontinuous _) := by
      change _ ≫ discontinuousMap (godementPullback f F (n + 1)) ≫ discontinuousPullback f _ = _
      rw [← Category.assoc, ← comp_toDiscontinuous, Category.assoc,
        toDiscontinuous_comp_discontinuousPullback]
    have h₂ : discontinuousMap (godementCoboundary (f _* F) n) ≫ godementPullback f F (n + 2) =
        godementPullback f F (n + 1) ≫
          (pushforward _ f).map (discontinuousMap (godementCoboundary F n)) := by
      change _ ≫ discontinuousMap (godementPullback f F (n + 1)) ≫ discontinuousPullback f _ =
        (discontinuousMap (godementPullback f F n) ≫ discontinuousPullback f _) ≫ _
      rw [← Category.assoc, ← discontinuousMap_comp, ih, discontinuousMap_comp, Category.assoc,
        Category.assoc, discontinuousMap_comp_discontinuousPullback]
    exact (Preadditive.sub_comp _ _ _).trans
      ((congrArg₂ (· - ·) h₁ h₂).trans (Preadditive.comp_sub _ _ _).symm)

end ComparisonTheorems.DeligneWeight
