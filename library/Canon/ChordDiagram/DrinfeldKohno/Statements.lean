import Canon.ChordDiagram.DrinfeldKohno

/-!
# The presentation of the Drinfeld–Kohno Lie algebra

The universal property of the Lie algebra presented by the infinitesimal pure braid relations.
-/

namespace ChordDiagram.DrinfeldKohnoLieAlgebra

/-- **Presentation of the Drinfeld–Kohno Lie algebra `t_n`.** Let `L` be a Lie algebra over `ℚ`
and `x` a family of elements of `L`, one for every pair of distinct strands, such that the
elements of two pairs on four distinct strands commute and, for three distinct strands `i`, `j`,
`l`, the element of `ij` commutes with the sum of those of `il` and `jl`. Then exactly one
homomorphism of Lie algebras from `t_n` to `L` sends every generator `t_ij` to the element of
`ij`.

Catalogue: qt-thm-w-presentation-of-the-drinfeldkohno-lie-algebra-t
First proved or stated (we believe): Kohno (1985) (defining relations; the universal property itself is standard).
See more: cdm-vassiliev-book p.279 -/
theorem existsUnique_lieHom (n : ℕ) (L : Type*) [LieRing L] [LieAlgebra ℚ L]
    (x : Fin n → Fin n → L) (hsymm : ∀ i j, i ≠ j → x i j = x j i)
    (hcomm : ∀ i j l m, i ≠ j → l ≠ m → i ≠ l → i ≠ m → j ≠ l → j ≠ m → ⁅x i j, x l m⁆ = 0)
    (h4T : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → ⁅x i j, x i l + x j l⁆ = 0) :
    ∃! φ : DrinfeldKohnoLieAlgebra ℚ n →ₗ⁅ℚ⁆ L,
      ∀ (i j : Fin n) (h : i ≠ j), φ (gen ℚ i j h) = x i j :=
  sorry

end ChordDiagram.DrinfeldKohnoLieAlgebra
