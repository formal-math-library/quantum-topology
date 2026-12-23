import Canon.Lemmas.ComplementaryLemmas.Quasicategory.ProductCone
import Canon.Lemmas.FurtherNotions.MappingSpectrum.CorepresentedExact

/-!
# Functors of points preserve finite limits

The functor of points of a stack `X` sends an algebra `a` to the space of maps from the spectrum of
`a` to `X`.  As a functor of `X` its value at `a` is corepresented, so it preserves finite limits;
hence it preserves product cones and carries commutative monoid objects to commutative monoid
objects.  The tie to maps is given by universal points, or by the twisted arrows of the stacks.

See more: Lurie, *Elliptic cohomology I*, Remark 1.4.5.

## Main results

* `ComplementaryLemmas.isLeftExact_of_evalAt`: left exactness of functors to functors, value by value.
* `ComplementaryLemmas.isLeftExact_of_isUniversalArrow`: corepresented functors are left exact.
* `ComplementaryLemmas.isLeftExact_of_isClassifiedBySpaces`: so are functors of points.
* `ComplementaryLemmas.preservesProductCones_of_isLeftExact`: left exact functors preserve product cones.
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityFoundations FurtherNotions.MappingSpectrum

noncomputable section

namespace ComplementaryLemmas

section Values

variable {A D Y : SSet.{u}} [Quasicategory D] [Quasicategory Y]

omit [Quasicategory D] in
/-- A functor to functors preserves finite limits if its values do. -/
theorem isLeftExact_of_evalAt {F : D ⟶ (ihom A).obj Y}
    (hF : ∀ a : A _⦋0⦌, SSet.IsLeftExact (F ≫ SSet.evalAt Y a)) : SSet.IsLeftExact F := by
  refine (isLeftExact_iff_forall_mapsToLimit F).2 fun K _ p c hc => ?_
  rw [mapsToLimit_iff_isLimitCone_coneSpaceMap, isLimitCone_iff_isFinalCone,
    coneCylinder_coneSpaceMap, coneApex_coneSpaceMap]
  refine isFinalCone_of_evalAt fun a => ?_
  have h := (isLeftExact_iff_forall_mapsToLimit _).1 (hF a) K p c hc
  rw [mapsToLimit_iff_isLimitCone_coneSpaceMap, isLimitCone_iff_isFinalCone,
    coneCylinder_coneSpaceMap, coneApex_coneSpaceMap] at h
  rwa [Category.assoc]

/-- Left exact functors preserve product cones. -/
theorem preservesProductCones_of_isLeftExact {F : D ⟶ Y} (hF : SSet.IsLeftExact F) :
    PreservesProductCones F :=
  preservesProductCones_of_preservesFiniteProducts fun K _ _ => hF K

end Values

variable {A D Z : SSet.{w + 1}} [Quasicategory D]

/-- **Corepresented functors to spaces preserve finite limits.** -/
theorem isLeftExact_of_isUniversalArrow {G : D ⟶ kanComplexNerve.{w}} {d : D _⦋0⦌}
    {e : Edge kanComplexNerve.point.{w} (G.app _ d)} (he : IsUniversalArrow G e) :
    SSet.IsLeftExact G := by
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  obtain ⟨H, hH₀, hH₁, -⟩ := IsStronglyInitial.exists_contraction
    (underObjects.isStronglyInitial_of_isUniversalArrow he)
  exact isLeftExact_of_finite_cones (fun N _ v => ⟨_, v ▷ Δ[1] ≫ H,
    by rw [ι₀_comp_assoc, hH₀, SSet.comp_const], by rw [ι₁_comp_assoc, hH₁, Category.comp_id]⟩)
      exists_isColimitCocone_ι₀_eq_const_point

/-- The functor of points at `a` is corepresented by the object `s a`. -/
theorem exists_isStronglyInitial_evalAt {s : A ⟶ D.op} {i : Z ⟶ edgewiseSubdivision.obj D}
    {t : Z ⟶ A ⊗ D} (h : IsPullback i t D.twistedDiagonal (s ▷ D))
    {F : D ⟶ (ihom A).obj kanComplexNerve.{w}}
    (hF : IsClassifiedBySpaces t (MonoidalClosed.uncurry F)) (a : A _⦋0⦌) :
    ∃ v, (classifiedFibration.proj (F ≫ SSet.evalAt _ a)).app _ v = opObjEquiv (s.app _ a) ∧
      IsStronglyInitial v := by
  have hs : lift (SSet.const a) (𝟙 D) ≫ s ▷ D = lift (SSet.const (s.app _ a)) (𝟙 D) := by
    rw [lift_whiskerRight, const_comp]
  have h' := IsPullback.of_hasPullback t (lift (SSet.const a) (𝟙 D))
  obtain ⟨v, hv, hi⟩ := exists_isStronglyInitial_source (s.app _ a) (hs ▸ h'.paste_horiz h)
  rw [comp_evalAt, ← hv]
  exact exists_isStronglyInitial_of_isClassifiedBySpaces (isClassifiedBySpaces_comp hF h') hi

/-- **Functors of points preserve finite limits.** -/
theorem isLeftExact_of_isClassifiedBySpaces {s : A ⟶ D.op} {i : Z ⟶ edgewiseSubdivision.obj D}
    {t : Z ⟶ A ⊗ D} (h : IsPullback i t D.twistedDiagonal (s ▷ D))
    {F : D ⟶ (ihom A).obj kanComplexNerve.{w}}
    (hF : IsClassifiedBySpaces t (MonoidalClosed.uncurry F)) : SSet.IsLeftExact F := by
  have : Quasicategory kanComplexNerve.{w} := kanComplexNerve_isQuasicategory
  refine isLeftExact_of_evalAt fun a => ?_
  obtain ⟨v, -, hv⟩ := exists_isStronglyInitial_evalAt h hF a
  exact isLeftExact_of_isStronglyInitial _ hv

end ComplementaryLemmas

end
