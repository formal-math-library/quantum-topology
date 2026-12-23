/-
Smoothness of a reduced closed subscheme, checked on affine charts.
-/
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Smoothness of a reduced closed subscheme on charts

A reduced closed subscheme of the spectrum of `A` is the spectrum of the quotient of `A` by the
ideal of the functions that vanish on it.  So a reduced closed subscheme of a scheme with affine
charts is smooth over the base exactly when these quotients are smooth algebras.

## Main results

* `AlgebraicGeometry.exists_iso_spec_quotient_vanishingIdeal`.
* `AlgebraicGeometry.smooth_comp_iff_forall_smooth_quotient`.
-/

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- A reduced closed subscheme of an affine scheme is given by the ideal of the functions that
vanish on it. -/
theorem exists_iso_spec_quotient_vanishingIdeal {R : CommRingCat.{u}} {Z : Scheme.{u}} [IsReduced Z]
    (i : Z ⟶ Spec R) [IsClosedImmersion i] :
    ∃ e : Z ≅ Spec (.of (R ⧸ PrimeSpectrum.vanishingIdeal (Set.range i))),
      i = e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk _)) := by
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.1 ‹IsClosedImmersion i›
  have hI : PrimeSpectrum.vanishingIdeal (Set.range i) = I := by
    have hr := (affine_isReduced_iff _).1 (isReduced_of_isOpenImmersion e.inv)
    have hr' : I.IsRadical := (Ideal.isRadical_iff_quotient_reduced I).2 hr
    have hrange : Set.range i = PrimeSpectrum.zeroLocus (I : Set R) := by
      rw [he, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        Set.range_eq_univ.2 e.hom.surjective, Set.image_univ]
      have h := range_comap_of_surjective _ (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective
      rwa [Ideal.mk_ker] at h
    exact (congrArg PrimeSpectrum.vanishingIdeal hrange).trans
      ((PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical I).trans hr'.radical)
  rw [hI]
  exact ⟨e, he⟩

/-- A reduced closed subscheme of an affine scheme is smooth over the base exactly when the quotient
by the functions that vanish on it is a smooth algebra. -/
theorem smooth_comp_spec_iff_smooth_quotient (k : Type u) [CommRing k] {A : Type u} [CommRing A]
    [Algebra k A] {Z : Scheme.{u}} [IsReduced Z] (i : Z ⟶ Spec (.of A)) [IsClosedImmersion i] :
    Smooth (i ≫ Spec.map (CommRingCat.ofHom (algebraMap k A))) ↔
      Algebra.Smooth k (A ⧸ PrimeSpectrum.vanishingIdeal (Set.range i)) := by
  obtain ⟨e, he⟩ := exists_iso_spec_quotient_vanishingIdeal i
  have h : i ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = e.hom ≫ Spec.map
      (CommRingCat.ofHom (algebraMap k (A ⧸ PrimeSpectrum.vanishingIdeal (Set.range i)))) := by
    nth_rw 1 [he]
    rw [Category.assoc, ← Spec.map_comp]
    rfl
  have := smooth_isStableUnderBaseChange.{u}.respectsIso
  rw [h, MorphismProperty.cancel_left_of_respectsIso @Smooth.{u},
    HasRingHomProperty.Spec_iff (P := @Smooth.{u}), CommRingCat.hom_ofHom,
    RingHom.smooth_algebraMap]

/-- **Smoothness of a reduced closed subscheme on charts.**  A reduced closed subscheme of a scheme
with affine charts is smooth over the base exactly when, for every chart, the quotient by the
functions that vanish on it is a smooth algebra. -/
theorem smooth_comp_iff_forall_smooth_quotient {k : Type u} [CommRing k] {X Z : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsReduced Z] (i : Z ⟶ X) [IsClosedImmersion i] {J : Type*}
    (A : J → Type u) [∀ j, CommRing (A j)] [∀ j, Algebra k (A j)] (c : ∀ j, Spec (.of (A j)) ⟶ X)
    [∀ j, IsOpenImmersion (c j)]
    (hf : ∀ j, c j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (A j))))
    (hc : ∀ x, ∃ j, x ∈ Set.range (c j)) :
    Smooth (i ≫ f) ↔
      ∀ j, Algebra.Smooth k (A j ⧸ PrimeSpectrum.vanishingIdeal (c j ⁻¹' Set.range i)) := by
  let 𝒰 : Scheme.OpenCover Z := .mkOfCovers J (fun j ↦ pullback i (c j))
    (fun j ↦ pullback.fst i (c j)) (fun x ↦ by
      obtain ⟨j, hj⟩ := hc (i x)
      have : x ∈ Set.range (pullback.fst i (c j)) := by
        rw [Scheme.Pullback.range_fst]
        exact hj
      exact ⟨j, this⟩) inferInstance
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth.{u}) (Q := RingHom.Smooth)
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth.{u}) 𝒰]
  refine forall_congr' fun (j : J) ↦ ?_
  have : IsReduced (pullback i (c j)) := isReduced_of_isOpenImmersion (pullback.fst i (c j))
  have h : pullback.fst i (c j) ≫ i ≫ f = pullback.snd i (c j) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k (A j))) := by
    rw [← hf j, pullback.condition_assoc]
  refine (Iff.of_eq (congrArg Smooth h)).trans
    ((smooth_comp_spec_iff_smooth_quotient k (pullback.snd i (c j))).trans (Iff.of_eq ?_))
  exact congrArg (fun T : Set (PrimeSpectrum (A j)) ↦
    Algebra.Smooth k (A j ⧸ PrimeSpectrum.vanishingIdeal T)) (Scheme.Pullback.range_snd i (c j))

end AlgebraicGeometry
