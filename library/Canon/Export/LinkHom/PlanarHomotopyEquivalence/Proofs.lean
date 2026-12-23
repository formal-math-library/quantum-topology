import Canon.Export.LinkHom.PlanarHomotopyEquivalence.Statements
import Canon.Lemmas.BarNatan.ComplexOperation

/-!
# Planar composition of homotopy equivalent complexes: proof
-/

open CategoryTheory BarNatan

namespace Export

/-- Planar composition preserves homotopy equivalence.

Route: `nonempty_homotopyEquiv_complexOverOp` is the published argument, that planar composition,
being linear in each hole, carries chain maps and homotopies of the factors to those of the
composed complexes: `isSlotAdditive_multiLiftLin` gives the linearity over `R` and
`BarNatan.nonempty_homotopyEquiv_complexOperation` the homotopy equivalence of the total
complexes. -/
theorem nonempty_homotopyEquiv_complexOverOp_proved (R : Type) [CommRing R] {d l : ℕ}
    {ks : Fin d → ℕ} (D : PlanarArcDiagram (Fin d) ks l)
    (K L : ∀ i, Kom (Mat_ (Cob3lOver R (ks i))))
    (h : ∀ i, Nonempty (HomotopyEquiv (K i).obj (L i).obj)) :
    Nonempty (HomotopyEquiv (complexOverOp R D K).obj (complexOverOp R D L).obj) := by
  rw [complexOverOp_eq, complexOverOp_eq]
  exact nonempty_homotopyEquiv_complexOperation
    (isSlotAdditive_multiLiftLin R (fun i => localRelOver R (ks i)) _
      (killsRelLin_cob R D.toArcDiagram D.planar))
    fun i => (h i).some

end Export
