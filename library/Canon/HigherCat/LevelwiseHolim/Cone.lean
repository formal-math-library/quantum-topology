import Canon.HigherCat.LevelwiseHolim

/-!
# Strict cones over diagrams of n-uple simplicial spaces

A cone of maps which commute strictly with a diagram gives a map into the homotopy limit of the
diagram: all the coherent homotopies are taken degenerate.

## Main definitions

* `HigherCat.levelwiseHolim.lift X c`: the map into the homotopy limit given by the cone `c`.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

variable {n : ℕ} {J : Type} [SmallCategory J]

/-- The family given by a simplex `z` of `W`: on every chain it is the map of `z`, read on the
parameter. -/
def constFamily {W : SSet.{u}} {Δ : SimplexCategoryᵒᵖ} (z : W.obj Δ) :
    CoherentFamily (𝟙_ (J ⥤ SSet.{u})) ((Functor.const J).obj W)
      (SSet.stdSimplex.obj Δ.unop) :=
  fun _ _ => snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm z

/-- The family of a simplex is coherent. -/
theorem constFamily_isCoherent {W : SSet.{u}} {Δ : SimplexCategoryᵒᵖ} (z : W.obj Δ) :
    (constFamily (J := J) z).IsCoherent := by
  intro k m θ σ
  ext q a
  rfl

/-- A simplicial set maps to the homotopy coherent transformations from the point to the constant
diagram at it. -/
def constToCoherentNat (W : SSet.{u}) :
    W ⟶ coherentNat (𝟙_ (J ⥤ SSet.{u})) ((Functor.const J).obj W) where
  app Δ := ↾fun z => ⟨constFamily z, constFamily_isCoherent z⟩
  naturality Δ Δ' f := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_
    funext m σ
    show snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (W.map f z) = _
    rw [← Quiver.Hom.op_unop f, ← SSet.yonedaEquiv_symm_naturality_left]
    rfl

/-- The map to the homotopy limit given by a cone of maps that commute strictly: a simplex goes
to the family of its images with degenerate homotopies. -/
def levelwiseHolim.lift (X : J ⥤ NUpleSimplicialSpace.{u} n) {Y : NUpleSimplicialSpace.{u} n}
    (c : (Functor.const J).obj Y ⟶ X) : Y ⟶ levelwiseHolim X where
  app K := constToCoherentNat (Y.obj K) ≫
    coherentNat.postcomp _ (Functor.whiskerRight c ((evaluation _ _).obj K))
  naturality K K' f := by
    refine SSet.hom_ext fun q => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_
    funext m σ
    show (snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm ((Y.map f).app q z)) ≫ (c.app σ.right).app K' =
      ((snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm z) ≫ (c.app σ.right).app K) ≫
        (X.obj σ.right).map f
    have h : SSet.yonedaEquiv.symm ((Y.map f).app q z) = SSet.yonedaEquiv.symm z ≫ Y.map f :=
      SSet.yonedaEquiv.symm_apply_eq.2 ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg ((Y.map f).app q) (Equiv.apply_symm_apply _ _))).symm
    rw [h]
    simp only [Category.assoc]
    exact congrArg (fun t => snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm z ≫ t)
      ((c.app σ.right).naturality f)

end HigherCat
