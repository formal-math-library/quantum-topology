/-
Composite algebras of pointed objects.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Compatible
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Proofs.Detection

/-!
# Composite algebras of pointed objects

The forgetful functor from pointed objects is a left fibration, so it creates the colimits whose
shape has a first object.  The values of a composite algebra are such colimits.  So an algebra of
pointed objects is composite if it is so without the pointings.

## Main results

* `InfinityCat.IsPointedObjects.exists_isColimitCocone_of_forget`
* `InfinityCat.IsPointedObjects.isComposite_of_forget`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open ComparisonTheorems.CompositeAlgebra

variable {n : ℕ} {V V₁ C C₁ : SSet.{u}} {q : V ⟶ NFin.{u}} {q₁ : V₁ ⟶ NFin.{u}} {U : V₁ ⟶ V}
  {p : C ⟶ NDelta.{u} n} {t : C ⟶ V} {p₁ : C₁ ⟶ NDelta.{u} n} {t₁ : C₁ ⟶ V₁}

/-- The value of an algebra of pointed objects at `ξ` is the colimit of its values at the
factorisations of `ξ` if it is so without the pointings. -/
theorem IsPointedObjects.exists_isColimitCocone_of_forget (h : IsPointedObjects q q₁ U)
    (hq : IsCoCartesianFibration q) (ht : IsCutPullback q p t) (ht₁ : IsCutPullback q₁ p₁ t₁)
    {I : Fin n → SimplexCategory} {M : NDelta.over.{u} I ⟶ C} {M₁ : NDelta.over.{u} I ⟶ C₁}
    (hM : M ≫ p = NDelta.overProj I) (hM₁ : M₁ ≫ p₁ = NDelta.overProj I)
    (e : AreNaturallyEquivalentOver q (M₁ ≫ t₁ ≫ U) (M ≫ t))
    {ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of I}
    (H : ∃ k x, FactorsThrough p (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M) k ∧
      IsColimitCocone k x) :
    ∃ k x, FactorsThrough p₁ (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ M₁) k ∧
      IsColimitCocone k x := by
  obtain ⟨hq₁, ⟨hqU, hUc⟩, hU, hall, -⟩ := h
  subst hqU
  have hp₁ : IsCoCartesianFibration p₁ := hq₁.isCoCartesianFibration.of_isPullback ht₁
  obtain ⟨k, x, H₁, hx⟩ := exists_factorsThrough_nerveCocone hp₁ hM₁ ξ
  refine ⟨k, x, H₁, ?_⟩
  obtain ⟨W, hWt, hWp⟩ : ∃ W : C₁ ⟶ C, W ≫ t = t₁ ≫ U ∧ W ≫ p = p₁ :=
    ⟨ht.lift (t₁ ≫ U) p₁ ((Category.assoc _ _ _).trans ht₁.w), ht.lift_fst _ _ _, ht.lift_snd _ _ _⟩
  subst hWp
  have sq : IsPullback t₁ W U t := IsPullback.of_bot ht₁ hWt.symm ht
  obtain ⟨hW₁, hWall₁⟩ := isCoCartesianFibration_fibreComp (hU.of_isPullback sq)
    (fun _ => .of_isPullback sq (hall _)) p (NDelta.corolla n)
  obtain ⟨s, ⟨hs⟩⟩ := exists_isTerminal_actCell ξ
  have hk₀ : IsStronglyInitial (nerveEquiv.symm (op s) : (nerve (DeltaN.ActCell ξ)ᵒᵖ) _⦋0⦌) :=
    fun n σ hσ => nerve_boundary_extension_of_isInitial (initialOpOfTerminal hs) n σ hσ
  exact isColimitCocone_of_comp_leftFibration hW₁ hWall₁ hk₀ hx
    (isColimitCocone_comp_fibreMap hq hq₁.1 hUc ht ht₁ hWt rfl hM hM₁ e H₁ hx H)

/-- **Composition of pointed bimodules.**  An algebra of pointed objects is composite if, without
the pointings, it is equivalent to a composite algebra. -/
theorem IsPointedObjects.isComposite_of_forget (h : IsPointedObjects q q₁ U)
    (hq : IsSymmetricMonoidal q) (ht : IsCutPullback q p t) (ht₁ : IsCutPullback q₁ p₁ t₁)
    (hp₁ : IsDeltaMonoidal n p₁) (hg : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal p₁ k r → HasGoodRelativeTensorProducts r) {I : Fin n → SimplexCategory}
    {M : NDelta.over.{u} I ⟶ C} {M₁ : NDelta.over.{u} I ⟶ C₁} (hM : DeltaAlg.IsComposite p I M)
    (hM₁ : IsDeltaAlg (NDelta.overProj I) p₁ M₁)
    (e : AreNaturallyEquivalentOver q (M₁ ≫ t₁ ≫ U) (M ≫ t)) : DeltaAlg.IsComposite p₁ I M₁ := by
  refine ⟨hp₁, hg, hM₁, fun ξ => ?_⟩
  obtain ⟨G, k, x, h₁, h₂, h₀, hx⟩ := hM.2.2.2 ξ
  obtain ⟨k', x', ⟨G', h₁', h₂', h₀'⟩, hx'⟩ := h.exists_isColimitCocone_of_forget hq.1 ht ht₁
    hM.2.2.1.1 hM₁.1 e ⟨k, x, ⟨G, h₁, h₂, h₀⟩, hx⟩
  exact ⟨G', k', x', h₁', h₂', h₀', hx'⟩

end InfinityCat
