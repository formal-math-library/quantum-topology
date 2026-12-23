/-
Shende's theorem on conormal tori: proof.
-/
import Canon.Knot.ConormalTorus.Statements
import Canon.Lemmas.Knot.ConormalR3.AmbientIsotopy
import Canon.Lemmas.Knot.ConormalR3.Proofs.Converse

/-!
# The conormal torus determines the knot up to mirroring: proof

Isotopic knots have Legendrian isotopic conormal tori, and knots with Legendrian isotopic conormal
tori are isotopic or mirror images.
-/

open KnotContact
open scoped Manifold

namespace Knot

-- As in the statement, the atlas of the space is that of the model; `TopCat.of.chartedSpace`, which
-- is in scope here, would give another, equal one.
attribute [local instance 2000] chartedSpaceSelf in
/-- **The unit conormal torus is a complete knot invariant up to mirroring (Shende).**

Route: the argument of the source, over the field with two elements instead of the integers. What it
cites, and the lemmas here: Gray's theorem, that a Legendrian isotopy extends to a contact isotopy
(`KnotContact.exists_isHomogeneousHamiltonianIsotopy`); the sheaf quantization of Guillermou,
Kashiwara and Schapira (`KnotContact.exists_isEquivalenceOn_timeSlice`); the theorem of Howie and
Short that knot groups are left orderable, of which only unique products are used
(`KnotContact.uniqueProds_fundamentalGroup`); Higman's theorem on the units of a group ring
(`MonoidAlgebra.exists_eq_single_of_mul_eq_one`); and Waldhausen's theorem
(`Knot.GenusOneFibred.exists_homeomorph_knotExterior`). The source's own theorem, that the stalk far
from the knots recovers the group ring and so the group, is the isomorphism of groups of
`TopCat.Sheaf.Microlocal.IsSlice.exists_matchesLoopsNear`. Departures: the source compares the
peripheral subgroups by microlocalization, with the meridians and the longitudes in them. Here local
systems are extended by the constant sheaf along the knot
(`TopCat.Sheaf.Microlocal.IsSlice.exists_section`), so that powers of the loops near the one knot
are conjugate to loops near the other. This gives the peripheral subgroups without the meridians,
and the theorem of Gordon and Luecke on surgeries that give the sphere
(`Canon.areHomeoEquivalent_standardCircle_of_surgery_homeomorph_sphere_proved`) replaces the latter,
through `Canon.GordonLuecke.areHomeoEquivalent_of_exteriorHomeomorph`. -/
theorem legendrianIsotopic_unitConormalTorus_proved
    (K K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    (Skein.AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K.carrier K'.carrier →
        KnotContact.LegendrianIsotopic (unitConormal K) (unitConormal K')) ∧
      (KnotContact.LegendrianIsotopic (unitConormal K) (unitConormal K') →
        Skein.AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K.carrier K'.carrier ∨
          Skein.AmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) K.mirror.carrier K'.carrier) :=
  ⟨legendrianIsotopic_unitConormal, ambientIsotopic_of_legendrianIsotopic⟩

end Knot
