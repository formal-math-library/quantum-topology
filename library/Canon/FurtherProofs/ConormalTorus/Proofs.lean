/-
The unit conormal torus of a knot in Euclidean three-space determines the knot up to reflection.
-/
import Canon.Lemmas.FurtherProofs.ConormalTorus.FirstHalf
import Canon.Lemmas.FurtherProofs.ConormalTorus.Proofs.SecondHalf

/-!
# The conormal torus is a complete knot invariant

## Main results

* `FurtherProofs.ConormalTorus.legendrianIsotopic_unitConormal`: the theorem of Shende for knots
  in `ℝ³`.
-/

open scoped Manifold

namespace FurtherProofs.ConormalTorus

/-- **The conormal torus determines the knot up to its mirror image** (Shende). Let `K` and `K'` be
knots in `ℝ³`. If an ambient isotopy carries `K` onto `K'`, then their unit conormal tori are
Legendrian isotopic in the unit cotangent bundle of `ℝ³`. If the unit conormal tori are Legendrian
isotopic, then `K'` is isotopic to `K` or to the mirror image of `K`. Nothing is claimed about the
tori of a knot and its mirror image.

Convention: a knot is the image of a parametrised one, without orientation; an ambient isotopy has compact support, which for knots is no restriction; the mirror image is that under (x, y, z) ↦ (x, y, -z).

Route: that of the source, over the field with two elements. Gray's stability theorem is
`LegendrianIsotopic.exists_isHomogeneousHamiltonianIsotopy`. The equivalence of Guillermou,
Kashiwara and Schapira is `MicrolocalSheaf.exists_sheafEquivalence`: restriction of sheaves on the
movie of the isotopy to its two ends, without kernels. The category of the sheaves is described by
`MicrolocalSheaf.microClass_knotConormal_iff`. The source finds meridian and longitude by
microlocalisation; here they are read off the extensions of the local systems on the knot by those
on its complement (`Knot.ConormalSheaf.exists_mulEquiv_of_equivalence`), and knots with commutative
group are treated apart. That the group ring of a knot group has only trivial units comes from
`Knot.IsTube.uniqueProds`. Waldhausen's theorem is `ambientIsotopic_or_mirror_of_mulEquiv`. -/
theorem legendrianIsotopic_unitConormal
    (K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (Skein.AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K.carrier K'.carrier →
      LegendrianIsotopic (KnotContact.unitConormal K) (KnotContact.unitConormal K')) ∧
    (LegendrianIsotopic (KnotContact.unitConormal K) (KnotContact.unitConormal K') →
      Skein.AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K.carrier K'.carrier ∨
        Skein.AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K.mirror.carrier K'.carrier) :=
  ⟨legendrianIsotopic_of_ambientIsotopic, LegendrianIsotopic.ambientIsotopic_or_mirror⟩

end FurtherProofs.ConormalTorus
