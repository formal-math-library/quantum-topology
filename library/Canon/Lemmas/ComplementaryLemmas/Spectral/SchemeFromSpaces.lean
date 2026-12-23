import Canon.Lemmas.ComplementaryLemmas.Spectral.DiscretePoints
import Canon.Lemmas.ComplementaryLemmas.Spectral.ClassicalStacks
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.FullyFaithfulWhisker
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SchemePoints
import Mathlib.Topology.KrullDimension

/-!
# Schemes are determined by their spaces of points

The functor of points of a scheme over a commutative ring `R`, on the `R`-algebras and with values
in discrete spaces, determines the scheme up to isomorphism.

## Main results

* `ComplementaryLemmas.Spectral.nonempty_iso_of_natEquiv`: the functor of points determines the scheme.
* `ComplementaryLemmas.Spectral.topologicalKrullDim_pullback_eq`: isomorphic schemes have base changes of
  the same dimension.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat AlgebraicGeometry CobordismGeneral.Localisation

namespace ComplementaryLemmas.Spectral

/-- Functors to sets are determined by the functors to discrete spaces. -/
theorem nonempty_iso_of_comp_discreteMap {J : Type 1} [Category.{0} J] {T T' : J ⥤ Type}
    (h : NatEquiv (nerveMap T ≫ discreteMap) (nerveMap T' ≫ discreteMap)) : Nonempty (T ≅ T') := by
  have := quasicategory_infinityCategoryOfSpaces.{0}
  refine nonempty_iso_of_areNaturallyEquivalent_nerveMap
    (areNaturallyEquivalent_of_comp_isFullyFaithful (Ψ := discreteMap) (S := Set.univ)
      ((FoundationalLemmas.FullyFaithful.isFullyFaithful_iff_infinityCat _).2
        (isFullyFaithful_comp_of_quasicategory (isFullyFaithful_fullSubcomplex_ι _)
          RepresentableTwoPoints.isFullyFaithful_discreteMap))
      (fun _ => trivial) (fun _ => trivial) (areNaturallyEquivalent_of_natEquiv h))

/-- **A scheme is determined by its spaces of points with values in algebras.** -/
theorem nonempty_iso_of_natEquiv {R : CommRingCat.{0}} {X Y : Over (Spec R)}
    (h : NatEquiv
      (homOfVertex ((discretePoints (spectralPoints (algSpec R))).app _ (nerveEquiv.symm X)))
      (homOfVertex ((discretePoints (spectralPoints (algSpec R))).app _ (nerveEquiv.symm Y)))) :
    Nonempty (X ≅ Y) := by
  rw [homOfVertex_discretePoints, homOfVertex_discretePoints] at h
  exact WebsterWilliamson.nonempty_iso_of_points (nonempty_iso_of_comp_discreteMap h).some

/-- Base changes of isomorphic schemes have the same dimension. -/
theorem topologicalKrullDim_pullback_eq {S T : Scheme.{u}} {X Y : Over S} (e : X ≅ Y) (f : T ⟶ S) :
    topologicalKrullDim ↥(Limits.pullback X.hom f) =
      topologicalKrullDim ↥(Limits.pullback Y.hom f) := by
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).map e.hom))
  exact IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso (asIso (Limits.pullback.map
    X.hom f Y.hom f e.hom.left (𝟙 _) (𝟙 _) (by simp) (by simp)))).isHomeomorph

end ComplementaryLemmas.Spectral
