import Canon.Lemmas.Checks.RingTheory.SmoothEtaleCovering
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.Over

/-!
# Étale local sections of smooth morphisms

A smooth morphism has sections over étale neighbourhoods of the points of its image. So a smooth
surjective morphism has a section over an étale covering, and is covering for the étale topology.

## Main results

* `AlgebraicGeometry.Smooth.exists_etale_localSection`: étale local sections.
* `AlgebraicGeometry.Smooth.exists_etale_section`: a section over an étale covering.
* `AlgebraicGeometry.Smooth.generate_mem_etaleTopology`: the covering sieve.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- **A smooth morphism has sections over étale neighbourhoods** of the points of its image. -/
theorem Smooth.exists_etale_localSection {P Y : Scheme.{u}} (f : P ⟶ Y) [Smooth f] (p : P) :
    ∃ (V : Scheme.{u}) (e : V ⟶ Y) (t : V ⟶ P), Etale e ∧ f p ∈ Set.range e ∧ t ≫ f = e := by
  obtain ⟨U, hU, W, hW, hp, h, -⟩ := Smooth.exists_isStandardSmooth f p
  let _ : Algebra Γ(Y, U) Γ(P, W) := (f.appLE U W h).hom.toAlgebra
  have : Algebra.Smooth Γ(Y, U) Γ(P, W) := f.smooth_appLE hU hW h
  obtain ⟨q, rfl⟩ : p ∈ Set.range hW.fromSpec := by rwa [hW.range_fromSpec]
  obtain ⟨S, _, _, hS, ⟨r, hr⟩, ⟨φ⟩⟩ :=
    Checks.SmoothEtale.exists_etale_algHom_over (R := Γ(Y, U)) (A := Γ(P, W)) q
  let j : Spec (.of S) ⟶ Spec Γ(Y, U) := Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U) S))
  have hj : Etale j := HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 hS)
  have hsq := hU.SpecMap_appLE_fromSpec f hW h
  refine ⟨Spec (.of S), j ≫ hU.fromSpec, Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ hW.fromSpec,
    inferInstance, ⟨r, ?_⟩, ?_⟩
  · have h₁ : j r = Spec.map (f.appLE U W h) q := hr
    exact (congrArg hU.fromSpec h₁).trans (congrArg (fun g : Spec Γ(P, W) ⟶ Y ↦ g q) hsq)
  · have h₂ : f.appLE U W h ≫ CommRingCat.ofHom φ.toRingHom =
        CommRingCat.ofHom (algebraMap Γ(Y, U) S) := CommRingCat.hom_ext φ.comp_algebraMap
    rw [Category.assoc, ← hsq, ← Spec.map_comp_assoc, h₂]

/-- **A smooth surjective morphism has a section over an étale covering.** -/
theorem Smooth.exists_etale_section {P Y : Scheme.{u}} (f : P ⟶ Y) [Smooth f] [Surjective f] :
    ∃ (V : Scheme.{u}) (q : V ⟶ Y) (t : V ⟶ P), Etale q ∧ Surjective q ∧ t ≫ f = q := by
  choose p hp using f.surjective
  choose V e t he hpe ht using fun y ↦ Smooth.exists_etale_localSection f (p y)
  have : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource
  refine ⟨∐ V, Sigma.desc e, Sigma.desc t, IsZariskiLocalAtSource.sigmaDesc he,
    Surjective.sigmaDesc_of_union_range_eq_univ (Set.eq_univ_of_forall fun y ↦
      Set.mem_iUnion.2 ⟨y, by simpa only [hp] using hpe y⟩), Sigma.hom_ext _ _ fun y ↦ ?_⟩
  rw [Sigma.ι_desc_assoc, ht, Sigma.ι_desc]

/-- The maps that lift along a smooth surjective morphism form a covering sieve. -/
theorem Smooth.generate_mem_etaleTopology {P Y : Scheme.{u}} (f : P ⟶ Y) [Smooth f]
    [Surjective f] : Sieve.generate (Presieve.singleton f) ∈ Scheme.etaleTopology Y := by
  obtain ⟨V, q, t, hq, hs, ht⟩ := exists_etale_section f
  refine GrothendieckTopology.superset_covering _ ?_ (Precoverage.generate_mem_toGrothendieck
    ((Scheme.singleton_mem_precoverage_iff (P := @Etale) q).2 ⟨hs.1, hq⟩))
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  exact ⟨_, t, f, ⟨⟩, ht⟩

/-- Over a base, too, the maps that lift along a smooth surjective morphism form a covering
sieve. -/
theorem Smooth.generate_mem_etaleTopology_over {S : Scheme.{u}} {P Y : Over S} (f : P ⟶ Y)
    [Smooth f.left] [Surjective f.left] :
    Sieve.generate (Presieve.singleton f) ∈ Scheme.etaleTopology.over S Y := by
  rw [GrothendieckTopology.mem_over_iff]
  refine GrothendieckTopology.superset_covering _ ?_ (generate_mem_etaleTopology f.left)
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  exact (Sieve.overEquiv_iff _ _).2
    ⟨P, Over.homMk (𝟙 _), f, ⟨⟩, Over.OverMorphism.ext (Category.id_comp _)⟩

end AlgebraicGeometry
