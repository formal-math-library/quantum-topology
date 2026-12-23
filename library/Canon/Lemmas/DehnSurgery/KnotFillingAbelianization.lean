/-
The abelianised fundamental group of a Dehn filling of a knot exterior, and the slopes for which
it shows that the filling is not simply connected.
-/
import Canon.DehnSurgery.Knot
import Canon.Lemmas.Manifold3.SurgeryHomology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Fillings of slope `p / q` with `|p| ≠ 1`

The filling `S³_{p/q}(K)` has first homology `ℤ / p`.  For `|p| ≠ 1` it is therefore not simply
connected; this is the elementary part of Property P.

## Main results

* `DehnSurgery.IsKnotFilling.nonempty_abelianization_mulEquiv_zmod`: the abelianised fundamental
  group is `ℤ / |p|`.
* `DehnSurgery.IsKnotFilling.nontrivial_fundamentalGroup`: the fundamental group is non-trivial
  for `|p| ≠ 1`.
* `DehnSurgery.IsKnotFilling.not_simplyConnectedSpace`: the filling is then not simply connected.
-/

universe u

open scoped Manifold ContDiff

namespace DehnSurgery.IsKnotFilling

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K} {p q : ℤ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A filling of a knot exterior is path-connected. -/
theorem pathConnectedSpace (hM : IsKnotFilling T p q M) : PathConnectedSpace M := by
  obtain ⟨-, oM, hs⟩ := hM
  exact hs.pathConnectedSpace_of_sphere

/-- The abelianised fundamental group of the filling of slope `p / q` is cyclic of order `|p|`. -/
theorem nonempty_abelianization_mulEquiv_zmod (hM : IsKnotFilling T p q M) (x : M) :
    Nonempty (Abelianization (FundamentalGroup M x) ≃* Multiplicative (ZMod p.natAbs)) := by
  obtain ⟨hT, oM, hs⟩ := hM
  have h := hs.nonempty_abelianization_mulEquiv_zmod
    (T.isZeroFramed_iff_forall_hasFraming_zero.1 hT 0) x
  have hk : p + q * 0 = p := by ring
  rwa [hk] at h

/-- For `|p| ≠ 1` the fundamental group of the filling of slope `p / q` is non-trivial, as it has
the group `ℤ / |p|` as a quotient. -/
theorem nontrivial_fundamentalGroup (hM : IsKnotFilling T p q M) (hp : p.natAbs ≠ 1) (x : M) :
    Nontrivial (FundamentalGroup M x) := by
  obtain ⟨E⟩ := hM.nonempty_abelianization_mulEquiv_zmod x
  have : Nontrivial (ZMod p.natAbs) := ZMod.nontrivial_iff.2 hp
  exact (E.surjective.comp (QuotientGroup.mk_surjective)).nontrivial

/-- For `|p| ≠ 1` the filling of slope `p / q` is not simply connected. -/
theorem not_simplyConnectedSpace (hM : IsKnotFilling T p q M) (hp : p.natAbs ≠ 1) :
    ¬ SimplyConnectedSpace M := by
  intro hsc
  obtain ⟨x⟩ : Nonempty M := hM.pathConnectedSpace.nonempty
  exact not_nontrivial (FundamentalGroup M x) (hM.nontrivial_fundamentalGroup hp x)

end DehnSurgery.IsKnotFilling
