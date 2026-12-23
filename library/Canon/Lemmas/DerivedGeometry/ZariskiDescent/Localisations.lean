import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LocalizationEdge
import Mathlib.RingTheory.Etale.StandardEtale

/-!
# Localisations of animated algebras

A class `r` of `π₀` of an animated algebra is inverted, universally on `π₀`, by an étale edge
which is coCartesian for `π₀`, so the arrows that invert it have a strongly initial one.

## Main results

* `DerivedGeometry.exists_localisation_edge`: the edge.
* `DerivedGeometry.exists_isStronglyInitial_localisation`: the initial arrow.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A class of `π₀` is inverted universally by an étale edge. -/
theorem exists_localisation_edge (hT : InfinityCat.IsEquivalence (toAnimated k))
    (s : (animatedAlgebras k) _⦋0⦌) (r : pointRing (animatedAlgebras.piZero k) (𝟙 _) s) :
    ∃ (t : (animatedAlgebras k) _⦋0⦌) (e : SSet.Edge s t), animatedAlgebras.IsEtale e.edge ∧
      (letI := (edgeMap (animatedAlgebras.piZero k) e).hom.toRingHom.toAlgebra;
        IsLocalization.Away r (pointRing (animatedAlgebras.piZero k) (𝟙 _) t)) ∧
      IsUnit ((edgeMap (animatedAlgebras.piZero k) e).hom r) ∧
      ∀ (T : CommAlgCat.{u} k) (g : pointRing (animatedAlgebras.piZero k) (𝟙 _) s ⟶ T),
        IsUnit (g.hom r) → ∃! f, edgeMap (animatedAlgebras.piZero k) e ≫ f = g := by
  let R : Type u := pointRing (animatedAlgebras.piZero k) (𝟙 _) s
  let φ : R →ₐ[k] Localization.Away r := IsScalarTower.toAlgHom k R (Localization.Away r)
  have : Algebra.IsStandardEtale R (Localization.Away r) := .of_isLocalizationAway r
  have hφ : φ.toRingHom.Etale := RingHom.etale_algebraMap.2 inferInstance
  obtain ⟨t, e, i, he, -, hi⟩ :=
    animatedAlgebras.exists_etale_edge hT s (CommAlgCat.ofHom φ) hφ
  refine ⟨t, e, he, ?_, existsUnique_of_isLocalization_away φ (x := r) ?_
    (𝟙 (CommAlgCat.of k R)) i.inv _ ?_⟩
  · let := (edgeMap (animatedAlgebras.piZero k) e).hom.toRingHom.toAlgebra
    let j := CommAlgCat.algEquivOfIso i.symm
    refine IsLocalization.isLocalization_of_algEquiv (Submonoid.powers r)
      (AlgEquiv.ofRingEquiv (R := R) (f := j.toRingEquiv) fun x => ?_)
    exact (congrArg (fun h : CommAlgCat.of k R ⟶ pointRing (animatedAlgebras.piZero k) (𝟙 _) t =>
      h.hom x) ((Iso.eq_comp_inv i).2 hi)).symm
  · have : φ.toRingHom.toAlgebra = (inferInstance : Algebra R (Localization.Away r)) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    rw [this]
    exact Localization.isLocalization
  · refine (Category.id_comp _).trans ((Iso.eq_comp_inv i).2 ?_)
    exact hi

/-- The arrows out of `s` that invert a class have a strongly initial one, given by an edge out
of `s` with the universal property on `π₀`. -/
theorem exists_isStronglyInitial_localisation (hT : InfinityCat.IsEquivalence (toAnimated k))
    (s : (animatedAlgebras k) _⦋0⦌) (r : pointRing (animatedAlgebras.piZero k) (𝟙 _) s) :
    ∃ (c : (slice s) _⦋0⦌) (hc : c ∈ unitArrows (animatedAlgebras.piZero k) ![r]),
      animatedAlgebras.IsEtale (sliceEdge c).edge ∧
        IsStronglyInitial
          (X := (fullSubcomplex (slice s) (unitArrows (animatedAlgebras.piZero k) ![r]) :
            SSet.{u + 1}))
          ⟨c, (vertex_mem_fullSubcomplex_iff _).2 hc⟩ := by
  have := animatedAlgebras.quasicategory k
  have := innerFibration_of_quasicategory_nerve (animatedAlgebras.piZero k)
  obtain ⟨t, e, he, -, hr, huniv⟩ := exists_localisation_edge hT s r
  obtain ⟨c, hc, hce, hci⟩ := exists_isStronglyInitial_unitArrows (animatedAlgebras.piZero k) e
    (animatedAlgebras.isCoCartesianEdge_of_isEtale hT he) r hr huniv
  exact ⟨c, hc, hce ▸ he, hci⟩

end DerivedGeometry
