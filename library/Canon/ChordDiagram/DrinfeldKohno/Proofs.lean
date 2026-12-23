import Canon.ChordDiagram.DrinfeldKohno.Statements
import Canon.Lemmas.ChordDiagram.DrinfeldKohno

/-!
# The presentation of the Drinfeld–Kohno Lie algebra: proof

The map exists because the free Lie algebra maps the relations to zero, and it is unique because
the generators generate.
-/

namespace ChordDiagram.DrinfeldKohnoLieAlgebra

/-- **Presentation of the Drinfeld–Kohno Lie algebra `t_n`.** A family indexed by pairs of
distinct strands with the infinitesimal pure braid relations is the image of the generators
under exactly one homomorphism of Lie algebras.

Route: elementary, the universal properties of the free Lie algebra and of the quotient by an ideal
(`ChordDiagram.DrinfeldKohnoLieAlgebra.exists_lieHom`,
`ChordDiagram.DrinfeldKohnoLieAlgebra.lieHom_ext`). -/
theorem existsUnique_lieHom_proved (n : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℚ L]
    (x : Fin n → Fin n → L) (hsymm : ∀ i j, i ≠ j → x i j = x j i)
    (hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m → ⁅x i j, x l m⁆ = 0)
    (h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ⁅x i j, x i l + x j l⁆ = 0) :
    ∃! φ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ L,
      ∀ (i j : Fin n) (h : i ≠ j), φ (gen ℚ i j h) = x i j := by
  obtain ⟨φ, hφ⟩ := exists_lieHom ℚ x hsymm hcomm h4T
  exact ⟨φ, hφ, fun ψ hψ => lieHom_ext ℚ fun i j h => (hψ i j h).trans (hφ i j h).symm⟩

end ChordDiagram.DrinfeldKohnoLieAlgebra
