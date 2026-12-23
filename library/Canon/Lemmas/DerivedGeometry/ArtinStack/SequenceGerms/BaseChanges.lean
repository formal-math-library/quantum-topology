import Canon.Lemmas.DerivedGeometry.ArtinStack.AffineDiagonal
import Canon.Lemmas.DerivedGeometry.ArtinStack.LevelIndependence
import Canon.Lemmas.DerivedGeometry.ArtinStack.SequenceGerms.Atlas

/-!
# The universal sequence is not smooth over the germs of sequences

The base change of the affine of a universal sequence to itself is no Artin stack: its diagonal is
affine, but only empty affines are smooth over it.

## Main results

* `DerivedGeometry.sequenceGerms.not_isSmoothOver`
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat FurtherNotions
open DerivedGeometry.animatedAlgebras (piZero)

namespace DerivedGeometry.sequenceGerms

variable {k : Type u} [CommRing k] {y : (elementsPrestack (sequenceGerms k)).points _⦋0⦌}
  {ξ : ℕ → pointRing (piZero k) (elementsPrestack (sequenceGerms k)).proj y}

/-- **The affine of a universal sequence is not smooth** over the germs of sequences. -/
theorem not_isSmoothOver [Nontrivial k] (hy : elementAt y = sequenceGerm ξ)
    (hξ : IsUniversalSequence ξ) :
    ¬Prestack.IsSmoothOver (elementsPrestack (sequenceGerms k)) y := fun ⟨_, n, hn, _⟩ ↦ by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (elementsPrestack (sequenceGerms k)).property
  let B : Prestack k := ⟨Over.mk (affineFibreProduct.proj (elementsPrestack _).proj y y),
    affineFibreProduct.leftFibrations_proj (elementsPrestack _).property y y⟩
  have hd : HasAffineDiagonal B.proj :=
    affineFibreProduct.hasAffineDiagonal (isDiscreteLeftFibration_nerveElements (piZero k) _) y y
  obtain ⟨-, ι, -, v, hv, hj⟩ := (hn y).succ n B.property
  -- the diagonal has a prime
  obtain ⟨φ, -⟩ := hξ fun _ ↦ (0 : CommAlgCat.of k k)
  have := φ.hom.toRingHom.domain_nontrivial
  obtain ⟨c, hc, -, -⟩ := affineFibreProduct.exists_of_edges (Edge.id y) (Edge.id y)
  have : Nontrivial (pointRing (piZero k) B.proj c) :=
    congrArg (pointRing (piZero k) (elementsPrestack (sequenceGerms k)).proj) hc ▸ this
  obtain ⟨i, z, e, e', q, -⟩ := hj c Classical.ofNonempty
  have : Subsingleton (pointRing (piZero k) B.proj (v i)) :=
    subsingleton hy hξ ((Prestack.isSmoothOfLevel_iff_isSmoothPoint hd).1 (hv i))
  have := (pointMap (piZero k) B.proj e').hom.toRingHom.codomain_trivial
  exact q.2.ne_top (Subsingleton.elim _ _)

end DerivedGeometry.sequenceGerms
