/-
Triangulations by glued tetrahedra along homeomorphisms between spaces of two universes.
-/
import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Bridge.Proofs.TuraevViro.StateSum
import Canon.Lemmas.SingularHomology.EulerUniverse

/-!
# Transport of triangulations and state sums

A homeomorphism carries a triangulation by glued tetrahedra to one of the target with the same
tetrahedra, gluings and state sums, whatever the universes of the two spaces, and keeps the Euler
characteristic.  So the state sum and the Euler characteristic of any space can be read in the
other part of the library on a homeomorphic space of the lowest universe.

## Main definitions

* `TuraevViro.GluedTetrahedra.mapHomeo`: the carried triangulation.

## Main results

* `TuraevViro.GluedTetrahedra.turaevViroSO3_mapHomeo`
* `TuraevViro.GluedTetrahedra.turaevViroSO3_eq_other_of_homeomorph`
* `AlgebraicTopology.eulerCharacteristic_eq_other_of_homeomorph`
-/

noncomputable section

universe u v w

namespace TuraevViro.GluedTetrahedra

variable {M : Type u} [TopologicalSpace M] {N : Type v} [TopologicalSpace N]

/-- The triangulation of `N` with the tetrahedra and gluings of a triangulation of `M`, carried
by a homeomorphism. -/
@[reducible]
def mapHomeo (T : GluedTetrahedra M) (e : M ≃ₜ N) : GluedTetrahedra N where
  Tet := T.Tet
  Face := T.Face
  fintypeTet := T.fintypeTet
  fintypeFace := T.fintypeFace
  side := T.side
  perm := T.perm
  perm_apex := T.perm_apex
  ideal := T.ideal
  ideal_perm := T.ideal_perm
  homeo := T.homeo.trans e

/-- The carried triangulation has the same SO(3) state sums. -/
theorem turaevViroSO3_mapHomeo (T : GluedTetrahedra M) (e : M ≃ₜ N) {K : Type w} [Field K]
    (r : ℕ) (A : Kˣ) : (T.mapHomeo e).turaevViroSO3 r A = T.turaevViroSO3 r A :=
  rfl

/-- The SO(3) state sum of a triangulation of any space is that, in the other part of the library, of the
carried triangulation of a homeomorphic 3-manifold of the lowest universe. -/
theorem turaevViroSO3_eq_other_of_homeomorph (T : GluedTetrahedra M) {N : Type}
    [TopologicalSpace N] (e : M ≃ₜ N) (hN : Canon.IsTopologicalManifoldWithBoundary 3 N) {r : ℕ}
    (hr : 2 ≤ r) (A : ℂˣ) :
    T.turaevViroSO3 r A = ((T.mapHomeo e).toOtherTriangulation hN).so3TuraevViroSum r (A ^ 2) :=
  (T.turaevViroSO3_mapHomeo e r A).symm.trans ((T.mapHomeo e).turaevViroSO3_eq_other hN hr A)

end TuraevViro.GluedTetrahedra

namespace AlgebraicTopology

/-- The Euler characteristic of a space is that, in the other part of the library, of every homeomorphic
space of the lowest universe. -/
theorem eulerCharacteristic_eq_other_of_homeomorph {M : Type u} [TopologicalSpace M] {N : Type}
    [TopologicalSpace N] (e : M ≃ₜ N) : eulerCharacteristic M = Canon.eulerCharacteristic N :=
  (eulerCharacteristic_congr e).trans (eulerCharacteristic_eq_other N)

end AlgebraicTopology

end
