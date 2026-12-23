import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationEdge
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalisationPush

/-!
# Localisations of animated algebras

When semifree algebras model animated algebras, every animated algebra has a localisation at
every element of `π₀`: the localisation of `π₀` is étale, so it lifts to a coCartesian edge.

## Main results

* `DerivedGeometry.hasLocalisations_piZero`: localisations exist.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Animated algebras have localisations.** -/
theorem hasLocalisations_piZero (hT : InfinityCat.IsEquivalence (toAnimated k)) :
    HasLocalisations (animatedAlgebras.piZero k) := by
  intro s r
  let A₀ : CommAlgCat.{u} k := pointRing (animatedAlgebras.piZero k) (𝟙 _) s
  let L := CommAlgCat.of k (Localization.Away (M := A₀) r)
  let φ : A₀ →ₐ[k] L := IsScalarTower.toAlgHom k A₀ (Localization.Away (M := A₀) r)
  have hφ : (CommAlgCat.ofHom φ).hom.toRingHom.Etale := by
    change (algebraMap A₀ (Localization.Away (M := A₀) r)).Etale
    rw [RingHom.Etale, toAlgebra_algebraMap]
    exact Algebra.Etale.of_isLocalizationAway r
  obtain ⟨t, e, i, -, hec, hi⟩ := animatedAlgebras.exists_etale_edge hT s (B₀ := L)
    (CommAlgCat.ofHom φ) hφ
  let i' : pointRing (animatedAlgebras.piZero k) (𝟙 _) t ≅ L := i
  have hsq : edgeMap (animatedAlgebras.piZero k) e = CommAlgCat.ofHom φ ≫ i'.inv :=
    (Iso.eq_comp_inv i).2 hi
  obtain ⟨hu, huniv⟩ := existsUnique_of_isLocalization_away φ (x := (r : A₀))
    (by
      rw [show φ.toRingHom.toAlgebra =
        (inferInstance : Algebra A₀ (Localization.Away (M := A₀) r)) from toAlgebra_algebraMap]
      infer_instance)
    (A := A₀) (B := pointRing (animatedAlgebras.piZero k) (𝟙 _) t) (𝟙 A₀) i'.inv
    (edgeMap (animatedAlgebras.piZero k) e)
    ((Category.id_comp _).trans hsq)
  exact ⟨t, e, hec, hu, huniv⟩

end DerivedGeometry

end
