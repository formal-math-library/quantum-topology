import Canon.Algebra.Vertex.FreeBoson.RationalTorus
import Canon.Geometry.Manifold.RiemannSurface.PeriodMatrix
import Canon.Topology.MappingClassGroup.Torelli
import Mathlib.RingTheory.LaurentSeries

noncomputable section

variable {g : ℕ}

namespace FreeBoson

/-- Not the library's main version. The `ℤ₂` orbifold partition function `Z_orb(R) = T^g Σ_{[δ;ε]} Z_{ε,δ}(R)`: the sum over the
`2^{2g}` topological sectors of double-valued fields, indexed by their monodromies `[δ;ε]` around
the `A`- and `B`-cycles, of the sector partition functions `Z_{ε,δ}(R)`, normalised by `T^g`.
Here the prefactor `T` is an arbitrary complex number; the main definition fixes it to
`2⁻¹`. -/
def orbifoldPartitionFunctionOld (T : ℂ) (Z : (Fin g → ZMod 2) × (Fin g → ZMod 2) → ℂ) : ℂ :=
  T ^ g * ∑ s, Z s

end FreeBoson

open FreeBoson

namespace HigherGenusSanity

/-- As it stood:
Genus zero: only the untwisted sector, and `T⁰ = 1`. -/
theorem orbifoldPartitionFunction_genus_zero_old (T : ℂ)
    (Z : (Fin 0 → ZMod 2) × (Fin 0 → ZMod 2) → ℂ) :
    orbifoldPartitionFunctionOld T Z = Z default := by
  rw [orbifoldPartitionFunctionOld, Finset.sum_eq_single default
    (fun b _ hb => (hb (Subsingleton.elim _ _)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
  simp

/-- As it stood:
Genus one with every sector equal to `1`: four sectors and one factor of `T`. -/
theorem orbifoldPartitionFunction_genus_one_const_old (T : ℂ) :
    orbifoldPartitionFunctionOld (g := 1) T (fun _ => 1) = 4 * T := by
  simp [orbifoldPartitionFunctionOld, Fintype.card_prod, ZMod.card]
  ring

end HigherGenusSanity
