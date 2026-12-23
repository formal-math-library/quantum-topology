import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.ValuesPresheaf
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedFamilies
import Canon.Lemmas.CobordismGeneral.Localisation.Components

/-!
# Right adjoints of the functors extending a map of small quasicategories

A functor `Ψ : P(K') ⟶ P(K)` that extends `s : K' ⟶ K` along the Yoneda embeddings classifies,
through a right adjoint, the same arrows out of the values of `s` as the identity; so that right
adjoint is the restriction along `s`.

See more: Lurie, *Higher topos theory*, Proposition 5.2.6.3.

## Main result

* `InfinityCat.natEquiv_restriction_of_isLeftAdjoint`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open InfinityFoundations (evaluation IsYonedaEmbedding)
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {K K' : SSet.{w + 1}} [Quasicategory K] [Quasicategory K']
  [∀ n, Small.{w} (K.obj n)] [∀ n, Small.{w} (K'.obj n)]

/-- **A right adjoint of an extension of `s` to presheaves is the restriction along `s`.** -/
theorem natEquiv_restriction_of_isLeftAdjoint {y : K ⟶ presheaves.{w} K} (hy : IsYonedaEmbedding y)
    {y' : K' ⟶ presheaves.{w} K'} (hy' : IsYonedaEmbedding y') {s : K' ⟶ K}
    [Quasicategory (presheaves.{w} K)] [Quasicategory (presheaves.{w} K')]
    {Ψ : presheaves.{w} K' ⟶ presheaves.{w} K} {R : presheaves.{w} K ⟶ presheaves.{w} K'}
    (hΨ : IsLeftAdjoint Ψ R) (h : NatEquiv (y' ≫ Ψ) (s ≫ y)) :
    NatEquiv R ((MonoidalClosed.pre (opFunctor.map s)).app kanComplexNerve.{w}) := by
  obtain ⟨φ, hφ, hu⟩ := exists_isUniversalFamily_leftAdjoint y' hΨ h
  obtain ⟨hφ₀, hu₀⟩ := isUniversalFamily_id (s ≫ y)
  rw [← Category.id_comp y'] at hφ hu
  have e := natEquiv_comp_left (β_ K'.op (presheaves.{w} K)).hom
    (hu.natEquiv_evaluation hy' hy hφ hu₀ hφ₀)
  have e₁ : (β_ K'.op (presheaves.{w} K)).hom ≫
      lift (snd _ _ ≫ opFunctor.map (𝟙 K')) (fst _ _ ≫ R) ≫ evaluation K' = uncurry R := by
    rw [MonoidalClosed.uncurry_eq, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  have e₂ : (β_ K'.op (presheaves.{w} K)).hom ≫
      lift (snd _ _ ≫ opFunctor.map s) (fst _ _) ≫ evaluation K =
        uncurry ((MonoidalClosed.pre (opFunctor.map s)).app kanComplexNerve.{w}) := by
    rw [MonoidalClosed.uncurry_pre, ← Category.assoc]
    refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp
  rw [e₁, e₂] at e
  simpa only [curry_uncurry] using natEquiv_curry e

end InfinityCat
