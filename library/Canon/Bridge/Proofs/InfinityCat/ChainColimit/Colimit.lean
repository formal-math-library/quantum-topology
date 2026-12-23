import Canon.Bridge.Proofs.InfinityCat.ChainColimit.Chains
import Canon.Bridge.Proofs.InfinityCat.ClassificationUlift
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Lemmas.InfinityCat.Proofs.RelativeFunctorColimits
import Canon.Lemmas.InfinityCat.Stable.SquareDuality

/-!
# Colimits of diagrams inverting a class of arrows

Let a functor respecting classes of arrows induce weak equivalences on the categories of chains of
every length with transformations in the classes. Then it gives the same localization, so in every
quasicategory the colimit cocones of the diagrams inverting the class restrict along it.

See more: Mazel-Gee, *The universality of the Rezk nerve*, Theorem 3.8.

## Main results

* `Canon.ChainLevel.isColimitCylinder_iff_of_isWeakEquivalence`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat

universe u

namespace Canon.ChainLevel

variable {Y : SSet.{u}} [SSet.Quasicategory Y] {K K' : Type} [SmallCategory K] [SmallCategory K']
  {W : MorphismProperty K} [W.IsMultiplicative] {W' : MorphismProperty K'} [W'.IsMultiplicative]
  {j : K ⥤ K'} {hj : ∀ ⦃a b : K⦄ (f : a ⟶ b), W f → W' (j.map f)}

/-- For a functor respecting classes of arrows and inducing weak equivalences on chains of every
length, colimit cylinders of diagrams inverting the class are the cylinders restricting to colimit
cylinders. -/
theorem isColimitCylinder_iff_of_isWeakEquivalence
    (hweq : ∀ k, IsWeakEquivalence (nerveMap (ChainLevel.map j hj k)))
    {k : SSet.uliftFunctor.{u, 0}.obj (nerve K') ⊗ Δ[1] ⟶ Y} {z : Y _⦋0⦌}
    (hk : SSet.ι₁ ≫ k = SSet.const z)
    (hd : ∀ ⦃a b : K'⦄ (f : a ⟶ b), W' f → SSet.IsEquivalenceEdge_o
      (SSet.Edge.mk' ((SSet.ι₀ ≫ k).app (op ⦋1⦌) ⟨ComposableArrows.mk₁ f⟩))) :
    SSet.IsColimitCylinder (SSet.uliftFunctor.{u, 0}.map (nerveMap j) ▷ Δ[1] ≫ k) z ↔
      SSet.IsColimitCylinder k z := by
  let J : AsSmall.{u} K ⥤ AsSmall.{u} K' := AsSmall.down ⋙ j ⋙ AsSmall.up
  have hJ : W.inverseImage AsSmall.down ≤ (W'.inverseImage AsSmall.down).inverseImage J :=
    fun _ _ f hf => hj _ hf
  have hw (m : SimplexCategoryᵒᵖ) : IsWeakEquivalence ((chainsMap J hJ).app m) := by
    have e : (chainsMap J hJ).app m = (chainsAsSmallIso.{u} W m).inv ≫
        SSet.uliftFunctor.{u, 0}.map (nerveMap (ChainLevel.map j hj m.unop.len)) ≫
          (chainsAsSmallIso.{u} W' m).hom := rfl
    rw [e]
    exact (IsWeakEquivalence.of_isIso _).comp
      ((hweq m.unop.len).uliftFunctor_map.comp
        (IsWeakEquivalence.of_isIso (chainsAsSmallIso.{u} W' m).hom))
  rw [← isColimitCocone_iff_isColimitCylinder, ← isColimitCocone_iff_isColimitCylinder,
    ← isColimitCocone_whiskerRight_iff (nerveAsSmallIso.{u} K') k z hk,
    ← isColimitCocone_whiskerRight_iff_of_chainsMap hw
      (by rw [SSet.ι₁_comp_assoc, hk, SSet.comp_const]) ?_,
    ← isColimitCocone_whiskerRight_iff (nerveAsSmallIso.{u} K) _ z
      (by rw [SSet.ι₁_comp_assoc, hk, SSet.comp_const])]
  · rfl
  · intro e he
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine SSet.isEquivalenceEdge_of_edge_eq ?_ (hd (AsSmall.down.map f) he)
    rw [SSet.ι₀_comp_assoc]
    exact congrArg (fun w ↦ (SSet.ι₀ ≫ k).app (op ⦋1⦌) (ULift.up w))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

end Canon.ChainLevel
