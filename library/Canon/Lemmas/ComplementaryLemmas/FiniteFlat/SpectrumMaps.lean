import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.Converse
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Maps of affine schemes over a commutative ring, as maps of spectra

In the geometry of schemes over a commutative ring, the maps of spectra are described by maps of
algebras.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet AlgebraicGeometry
open ComplementaryLemmas.Spectral

noncomputable section

namespace ComplementaryLemmas.FiniteFlat

/-- A flat map between finitely generated projective algebras is finitely generated and
projective. -/
theorem finite_projective_of_flat (R T S : Type*) [CommRing R] [CommRing T]
    [CommRing S] [Algebra R T]
    [Algebra R S] [Algebra T S] [IsScalarTower R T S] [Module.Finite R T] [Module.Finite R S]
    [Module.Projective R S] [Module.Flat T S] : Module.Finite T S ∧ Module.Projective T S := by
  have := Module.Finite.of_restrictScalars_finite R T S
  obtain ⟨n, l, hl⟩ := Module.Finite.exists_fin' T S
  have h := (Module.FinitePresentation.fg_ker (h := Module.finitePresentation_of_projective R S)
    (l.restrictScalars R) hl)
  have := Module.finitePresentation_of_surjective l hl (.of_restrictScalars R h)
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

variable {P : Operad.EInfinityPair.{u}} {R : CommRingCat.{u}}

/-- Every map of spectra comes from a map of algebras. -/
theorem exists_algSpec_map_eq {S S' : CommAlgCat.{u} R}
    (v : (algSpec R).obj (op S') ⟶ (algSpec R).obj (op S)) :
    ∃ u : S ⟶ S', (algSpec R).map u.op = v :=
  let ⟨u, hu⟩ := (algSpec R).map_surjective v
  ⟨u.unop, hu⟩

/-- The closed immersions of spectra come from the surjective maps of algebras. -/
theorem isClosedImmersion_algSpec_map_iff {S S' : CommAlgCat.{u} R} (u : S ⟶ S') :
    IsClosedImmersion ((algSpec R).map u.op).left ↔ Function.Surjective u.hom :=
  HasAffineProperty.SpecMap_iff_of_affineAnd (P := @IsClosedImmersion)
    (Q := fun f ↦ Function.Surjective f)
    IsClosedImmersion.hasAffineProperty RingHom.surjective_respectsIso
      (CommRingCat.ofHom u.hom.toRingHom)

/-- The flat surjective maps of spectra. -/
theorem flat_surjective_iff {S S' : CommAlgCat.{u} R} (u : S ⟶ S') :
    Flat ((algSpec R).map u.op).left ∧
        AlgebraicGeometry.Surjective ((algSpec R).map u.op).left ↔
      u.hom.toRingHom.Flat ∧ Function.Surjective (PrimeSpectrum.comap u.hom.toRingHom) := by
  refine and_congr (Flat.SpecMap_iff (f := CommRingCat.ofHom u.hom.toRingHom)) ?_
  exact AlgebraicGeometry.surjective_iff _

end ComplementaryLemmas.FiniteFlat

end
