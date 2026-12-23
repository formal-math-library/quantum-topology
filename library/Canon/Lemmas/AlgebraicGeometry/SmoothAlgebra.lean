import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Algebras that are smooth of a relative dimension

## Main results

* `AlgebraicGeometry.smoothOfRelativeDimension_spec_of_away`: smoothness of the spectrum of an
  algebra is local.
* `AlgebraicGeometry.smoothOfRelativeDimension_spec_mvPolynomial`: affine space.
-/

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] {d : ℕ}

/-- Smoothness of an algebra of relative dimension `d` is local on its spectrum. -/
theorem smoothOfRelativeDimension_spec_of_away
    (h : ∀ p : PrimeSpectrum A, ∃ (a : A) (S : CommAlgCat.{u} k) (φ : A →ₐ[k] S), a ∉ p.asIdeal ∧
      (letI := φ.toRingHom.toAlgebra; IsLocalization.Away a S) ∧
      SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k S)))) :
    SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k A))) := by
  choose a S φ ha hloc hS using h
  let 𝒰 : (Spec (CommRingCat.of A)).OpenCover :=
    { I₀ := PrimeSpectrum A
      X := fun p => Spec (CommRingCat.of (S p))
      f := fun p => Spec.map (CommRingCat.ofHom (φ p).toRingHom)
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨fun p => ⟨p, ?_⟩, fun p => ?_⟩
        · let := (φ p).toRingHom.toAlgebra
          have := hloc p
          exact (PrimeSpectrum.localization_away_comap_range (S p) (a p)).ge (ha p)
        · let := (φ p).toRingHom.toAlgebra
          have := hloc p
          exact IsOpenImmersion.of_isLocalization (a p) }
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension d) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension d) 𝒰 fun p => ?_
  change SmoothOfRelativeDimension d (Spec.map _ ≫ Spec.map _)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h₂ : (φ p).toRingHom.comp (algebraMap k A) = algebraMap k (S p) := (φ p).comp_algebraMap
  rw [h₂]
  exact hS p

/-- Smoothness of relative dimension `d` passes along isomorphisms of algebras. -/
theorem smoothOfRelativeDimension_spec_of_algEquiv (e : A ≃ₐ[k] B)
    (h : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k A)))) :
    SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  refine smoothOfRelativeDimension_spec_of_away fun p => ⟨1, CommAlgCat.of k A, e.symm.toAlgHom,
    fun h₁ => p.2.ne_top (p.asIdeal.eq_top_iff_one.2 h₁), ?_, h⟩
  let := e.symm.toAlgHom.toRingHom.toAlgebra
  exact IsLocalization.away_of_isUnit_of_bijective A isUnit_one e.symm.bijective

/-- Smoothness of relative dimension `d` passes to localisations. -/
theorem smoothOfRelativeDimension_spec_of_isLocalization (φ : A →ₐ[k] B) (a : A)
    (hφ : letI := φ.toRingHom.toAlgebra; IsLocalization.Away a B)
    (h : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k A)))) :
    SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k B))) := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
    letI := φ.toRingHom.toAlgebra
    haveI := hφ
    IsOpenImmersion.of_isLocalization a
  have h' : SmoothOfRelativeDimension (0 + d) (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k A))) := inferInstance
  rw [zero_add, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at h'
  rwa [show φ.toRingHom.comp (algebraMap k A) = algebraMap k B from φ.comp_algebraMap] at h'

/-- An algebra with smooth spectrum is smooth, so that its differentials are finite projective. -/
theorem algebra_smooth_of_smoothOfRelativeDimension
    (h : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k A)))) :
    Algebra.Smooth k A :=
  have := SmoothOfRelativeDimension.smooth d (Spec.map (CommRingCat.ofHom (algebraMap k A)))
  RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth)).1 this)

variable (k) in
/-- **Affine space** of dimension `m` is smooth of relative dimension `m`. -/
theorem smoothOfRelativeDimension_spec_mvPolynomial (m : ℕ) :
    SmoothOfRelativeDimension m
      (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin m) k)))) := by
  have h := Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k (Fin m)
  rw [Nat.card_fin] at h
  exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension m)).2
    (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap m).2 h))

end AlgebraicGeometry
