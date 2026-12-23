import Canon.DerivedGeometry.DModFamily
import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.InfinityCat.OverSliceSquare
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# Extensions of points along arrows exist

The identity arrows are left anodyne in the pairs of a point and an arrow out of its image: the
pairs contract onto them by shrinking the arrows to their sources.  So points of a prestack extend
along arrows.

## Main results

* `DerivedGeometry.arrowsFrom.shrink`: the contraction.
* `DerivedGeometry.arrowsFrom.leftAnodyne_identity`.
* `DerivedGeometry.Prestack.exists_isPointExtension`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {K : SSet.{u + 1}}

/-- The shrinking of the source is the source. -/
theorem const_zero_lift_minOne (Z : SSet.{u}) (f : Z ⟶ Δ[1]) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) f ≫ InfinityCat.minOne =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  ext ⟨⟨m⟩⟩ z i
  exact congrArg Fin.val (min_eq_left (Fin.zero_le _))

namespace arrowsFrom

/-- The arrow of a pair of a point and an arrow out of its image. -/
abbrev arrow (p : K ⟶ animatedAlgebras k) :
    (arrowsFrom p : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (animatedAlgebras k) :=
  (arrowsFrom p).ι ≫ snd _ _

/-- The point of such a pair. -/
abbrev base (p : K ⟶ animatedAlgebras k) : (arrowsFrom p : SSet.{u + 1}) ⟶ K :=
  (arrowsFrom p).ι ≫ fst _ _

variable (p : K ⟶ animatedAlgebras k)

/-- The arrow starts at the image of the point. -/
theorem uncurry_arrow_zero :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ uncurry (arrow p) = base p ≫ p := by
  have hsrc : arrow p ≫ InfinityCat.arrowSource (animatedAlgebras k) = base p ≫ p := by
    ext d x
    exact x.2.symm
  rw [← hsrc, InfinityCat.arrowSource_eq, ← SSet.curry_comp_evalAt, curry_uncurry]

/-- The arrows with the time of their end: `(s, x, t) ↦ x (min s t)`. -/
def shrinkArrow : Δ[1] ⊗ ((arrowsFrom p : SSet.{u + 1}) ⊗ Δ[1]) ⟶ animatedAlgebras k :=
  lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ InfinityCat.minOne) (snd _ _ ≫ fst _ _) ≫
    uncurry (arrow p)

theorem range_shrink_le :
    Subcomplex.range (lift (fst _ _ ≫ base p) (curry (shrinkArrow p))) ≤ arrowsFrom p := by
  rintro d _ ⟨x, rfl⟩
  have e : fst _ _ ≫ base p ≫ p = curry (shrinkArrow p) ≫ InfinityCat.arrowSource _ := by
    rw [InfinityCat.arrowSource_eq, SSet.curry_comp_evalAt, shrinkArrow, comp_lift_assoc,
      comp_lift_assoc, lift_fst, lift_snd_assoc, Category.id_comp, const_zero_lift_minOne,
      lift_snd_assoc, Category.id_comp, ← uncurry_arrow_zero, comp_lift_assoc, SSet.comp_const,
      Category.comp_id]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e d) x

/-- The pairs shrink onto the identity arrows, keeping their points and shortening their
arrows. -/
def shrink : (arrowsFrom p : SSet.{u + 1}) ⊗ Δ[1] ⟶ arrowsFrom p :=
  Subcomplex.lift (lift (fst _ _ ≫ base p) (curry (shrinkArrow p))) (range_shrink_le p)

theorem shrink_ι : shrink p ≫ (arrowsFrom p).ι =
    lift (fst _ _ ≫ base p) (curry (shrinkArrow p)) :=
  Subcomplex.lift_ι _ _

theorem identity_base : identity p ≫ base p = 𝟙 K := by
  rw [base, identity, Subcomplex.lift_ι_assoc, lift_fst]

theorem identity_arrow : identity p ≫ arrow p = p ≫ InfinityCat.constantArrows _ := by
  rw [arrow, identity, Subcomplex.lift_ι_assoc, lift_snd]

theorem uncurry_comp_curry_shrinkArrow {W : SSet.{u + 1}}
    (g : W ⟶ (arrowsFrom p : SSet.{u + 1}) ⊗ Δ[1]) :
    uncurry (g ≫ curry (shrinkArrow p)) =
      lift (lift (fst _ _) (snd _ _ ≫ g ≫ snd _ _) ≫ InfinityCat.minOne)
        (snd _ _ ≫ g ≫ fst _ _) ≫ uncurry (arrow p) := by
  rw [uncurry_natural_left, uncurry_curry, shrinkArrow, comp_lift_assoc, comp_lift_assoc,
    whiskerLeft_fst, whiskerLeft_snd_assoc, whiskerLeft_snd_assoc]

theorem uncurry_comp_constantArrows {W : SSet.{u + 1}} (g : W ⟶ animatedAlgebras k) :
    uncurry (g ≫ InfinityCat.constantArrows _) = snd _ _ ≫ g := by
  rw [InfinityCat.constantArrows, uncurry_natural_left, uncurry_curry, whiskerLeft_snd]

/-- At the start the arrows are identities. -/
@[reassoc]
theorem ι₀_shrink : ι₀ ≫ shrink p = base p ≫ identity p := by
  rw [← cancel_mono (arrowsFrom p).ι, Category.assoc, Category.assoc, shrink_ι, identity,
    Subcomplex.lift_ι, comp_lift, comp_lift, ι₀_fst_assoc, Category.comp_id]
  refine congrArg (lift (base p)) (uncurry_injective ?_)
  rw [uncurry_comp_curry_shrinkArrow, ← Category.assoc (base p), uncurry_comp_constantArrows,
    ← uncurry_arrow_zero]
  ext ⟨⟨m⟩⟩ ⟨s, e⟩
  refine congrArg (fun t => (uncurry (arrow p)).app _ (t, e)) ?_
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  exact min_eq_right (Fin.zero_le _)

/-- At the end nothing has moved. -/
@[reassoc]
theorem ι₁_shrink : ι₁ ≫ shrink p = 𝟙 _ := by
  rw [← cancel_mono (arrowsFrom p).ι, Category.assoc, shrink_ι, comp_lift, ι₁_fst_assoc,
    Category.id_comp]
  refine (congrArg (lift (base p)) (uncurry_injective ?_ : _ = arrow p)).trans
    (lift_comp_fst_snd _)
  rw [uncurry_comp_curry_shrinkArrow]
  ext ⟨⟨m⟩⟩ ⟨s, e⟩
  refine congrArg (fun t => (uncurry (arrow p)).app _ (t, e)) ?_
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  exact min_eq_left (Fin.le_last _)

/-- The identity arrows are fixed. -/
theorem whiskerRight_shrink : identity p ▷ Δ[1] ≫ shrink p = fst _ _ ≫ identity p := by
  rw [← cancel_mono (arrowsFrom p).ι, Category.assoc, Category.assoc, shrink_ι,
    identity, Subcomplex.lift_ι, comp_lift, comp_lift, ← identity, whiskerRight_fst_assoc,
    identity_base, Category.comp_id]
  refine congrArg (lift _) (uncurry_injective ?_)
  have key : uncurry (identity p ≫ arrow p) = snd _ _ ≫ p := by
    rw [identity_arrow, uncurry_comp_constantArrows]
  have split : ∀ {W : SSet.{u + 1}} (a : W ⟶ Δ[1]) (b : W ⟶ K),
      lift a (b ≫ identity p) ≫ uncurry (arrow p) = b ≫ p := fun a b => by
    rw [← lift_whiskerLeft, Category.assoc, ← uncurry_natural_left, key, lift_snd_assoc]
  rw [uncurry_comp_curry_shrinkArrow, whiskerRight_fst,
    ← Category.assoc (snd _ _) (fst _ _) (identity p), split,
    ← Category.assoc (fst _ _), uncurry_comp_constantArrows, Category.assoc]

/-- The ends of the shortened arrows trace the arrows. -/
@[reassoc]
theorem shrink_target : shrink p ≫ target p = (β_ _ Δ[1]).hom ≫ uncurry (arrow p) := by
  rw [target, ← Category.assoc, shrink_ι, lift_snd_assoc, InfinityCat.arrowTarget_eq,
    SSet.curry_comp_evalAt, shrinkArrow]
  ext ⟨⟨m⟩⟩ ⟨e, s⟩
  refine congrArg (fun t => (uncurry (arrow p)).app _ (t, e)) ?_
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  exact min_eq_right (Fin.le_last _)

/-- **The identity arrows are left anodyne** among the arrows out of the values of `p`. -/
theorem leftAnodyne_identity : leftAnodyne (identity p) := by
  have : Mono (identity p) := mono_of_mono_fac (identity_base p)
  exact leftAnodyne_of_deformation (identity p) (base p) (shrink p) (fst _ _) (ι₀_shrink p)
    (ι₁_shrink p) (whiskerRight_shrink p)

end arrowsFrom

namespace Prestack

variable {Y : Prestack k}

/-- **Points extend along arrows.** -/
theorem exists_isPointExtension (f : K ⟶ Y.points) : ∃ ev, IsPointExtension f ev := by
  have := arrowsFrom.leftAnodyne_identity (f ≫ Y.proj) _ Y.property
  have sq : CommSq f (arrowsFrom.identity (f ≫ Y.proj)) Y.proj
      (arrowsFrom.target (f ≫ Y.proj)) := ⟨by
    rw [arrowsFrom.identity, Subcomplex.lift_ι_assoc, lift_snd_assoc, Category.assoc,
      InfinityCat.constantArrows_arrowTarget, Category.comp_id]⟩
  exact ⟨sq.lift, sq.fac_right, sq.fac_left⟩

end Prestack

end DerivedGeometry

end
