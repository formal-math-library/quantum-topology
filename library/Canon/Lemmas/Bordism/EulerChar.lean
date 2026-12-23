/-
The Euler characteristic of bordisms: classes, cylinders and disjoint unions.
-/
import Canon.Bordism.Monoidal
import Canon.Lemmas.Bordism.EulerCharGluing
import Mathlib.Analysis.Convex.Contractible

/-!
# The Euler characteristic of bordisms

The Euler characteristic `AlgebraicTopology.eulerCharacteristic` of singular homology, on the
manifolds and bordisms of the bordism category:

* `BordismB.Equiv.eulerCharacteristic_eq`: equivalent bordisms have the same Euler
  characteristic;
* `BordismB.eulerCharacteristic_cylinder`, `BordismB.eulerCharacteristic_ofDiffeo`: the cylinder
  over `M`, and the bordism attached to a diffeomorphism of `M`, have the Euler characteristic
  of `M`;
* `BordismB.ClosedOrientedManifold.eulerCharacteristic_eq_of_diffeomorph`: diffeomorphic
  manifolds have the same Euler characteristic;
* `BordismB.eulerCharacteristic_sum`, `BordismB.ClosedOrientedManifold.eulerCharacteristic_sum`:
  the Euler characteristic of a disjoint union is the sum;
* `BordismB.ClosedOrientedManifold.eulerCharacteristic_empty`: the empty manifold has Euler
  characteristic `0`.

The Euler characteristic of a gluing is `BordismB.IsGluing.eulerCharacteristic_add`.
-/

open Set Manifold Topology AlgebraicTopology
open scoped ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m}

/-- Equivalent bordisms have the same Euler characteristic. -/
theorem Equiv.eulerCharacteristic_eq {W W' : BordismB M N} (h : W.Equiv W') :
    eulerCharacteristic W.carrier = eulerCharacteristic W'.carrier := by
  obtain ⟨ψ, -⟩ := h
  exact eulerCharacteristic_eq_of_homeomorph ψ.toHomeomorph

/-- The cylinder over `M` has the Euler characteristic of `M`. -/
theorem eulerCharacteristic_cylinder (M : ClosedOrientedManifold m) :
    eulerCharacteristic (cylinder M).carrier = eulerCharacteristic M.carrier := by
  have : ContractibleSpace (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, left_mem_Icc.2 zero_le_one⟩
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (Icc (0 : ℝ) 1)
  rw [eulerCharacteristic_eq_of_homeomorph (cylinderDiffeomorph M).toHomeomorph,
    eulerCharacteristic_eq_of_homotopyEquiv
      (e.prodCongr (ContinuousMap.HomotopyEquiv.refl M.carrier)),
    eulerCharacteristic_eq_of_homeomorph (Homeomorph.punitProd M.carrier)]

/-- The bordism attached to a diffeomorphism of `M` onto `N` has the Euler characteristic of
`M`. -/
theorem eulerCharacteristic_ofDiffeo (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)
    (hf : M.orientation.Preserves N.orientation f) :
    eulerCharacteristic (ofDiffeo f hf).carrier = eulerCharacteristic M.carrier :=
  eulerCharacteristic_cylinder M

/-- Diffeomorphic closed manifolds have the same Euler characteristic. -/
theorem ClosedOrientedManifold.eulerCharacteristic_eq_of_diffeomorph
    (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier) :
    eulerCharacteristic M.carrier = eulerCharacteristic N.carrier :=
  eulerCharacteristic_eq_of_homeomorph f.toHomeomorph

/-- The Euler characteristic of a disjoint union of bordisms is the sum of the Euler
characteristics. -/
theorem eulerCharacteristic_sum (W : BordismB M N) (W' : BordismB M' N') :
    eulerCharacteristic (W.sum W').carrier =
      eulerCharacteristic W.carrier + eulerCharacteristic W'.carrier := by
  obtain ⟨n, f⟩ := W.exists_isHomologyFinite
  obtain ⟨n', f'⟩ := W'.exists_isHomologyFinite
  exact ((f.mono (le_max_left n n')).sum (f'.mono (le_max_right n n'))).2

/-- The Euler characteristic of a disjoint union of closed manifolds is the sum of the Euler
characteristics. -/
theorem ClosedOrientedManifold.eulerCharacteristic_sum (M M' : ClosedOrientedManifold m) :
    eulerCharacteristic (M.sum M').carrier =
      eulerCharacteristic M.carrier + eulerCharacteristic M'.carrier := by
  obtain ⟨n, f⟩ := M.exists_isHomologyFinite
  obtain ⟨n', f'⟩ := M'.exists_isHomologyFinite
  exact ((f.mono (le_max_left n n')).sum (f'.mono (le_max_right n n'))).2

/-- The empty manifold has Euler characteristic `0`. -/
theorem ClosedOrientedManifold.eulerCharacteristic_empty (m : ℕ) :
    eulerCharacteristic (ClosedOrientedManifold.empty m).carrier = 0 :=
  eulerCharacteristic_of_isEmpty

end BordismB
