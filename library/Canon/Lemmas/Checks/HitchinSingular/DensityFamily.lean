/-
Densities on the irreducible locus for Hitchin's connection.
-/
import Canon.Lemmas.Checks.HitchinSingular.ClosedForms
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.QuantumDensity
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts

/-!
# Densities on the irreducible locus

## Main result

* `HitchinSingular.exists_isDensityFamily`: a multiple of the Kähler forms of the irreducible locus
  is the Ricci form, up to the Levi forms of smooth functions, with or without reducible classes.
-/

open FurtherTheory.Faithful Manifold QuantumRep.SUn
open scoped Manifold ContDiff

namespace HitchinSingular

/-- **The densities of Hitchin's connection** on the irreducible locus, over the coordinate space of
Teichmüller space, unless the genus and `n` are two. -/
theorem exists_isDensityFamily {g n m N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
    (hgn : ¬(g = 2 ∧ n = 2)) (C : TeichmullerCoordinates g N) (hm : moduliDim g n = 2 * m) :
    ∃ φ, IsDensityFamily Q C m φ := by
  have := (LaszloCone.hasConeCharts (d := d) Q.two_le_genus Q.rank_pos).preconnectedSpace
    Q.two_le_genus Q.rank_pos
  let := Q.charted
  have := Q.isManifold
  obtain ⟨φ, hφ, hφ'⟩ := exists_quantumDensity_of_exact (Q := Q)
    (fun _ hγ hγ' => exists_primitive Q.two_le_genus Q.rank_pos hgn hγ hγ')
    C.isTeichmullerPoint_lift C.contDiff_lift hm
  exact ⟨φ, hφ, fun y τ z hτ => (hφ' y τ z hτ).trans (by push_cast; rfl)⟩

end HitchinSingular
