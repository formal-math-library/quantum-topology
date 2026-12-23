/-
The hexagonal ring as a graph clasper for six vertical lines, one through each of its disk-leaves.
-/
import Canon.Lemmas.Clasper.HexLattice

/-!
# The hexagonal ring with a line through each disk-leaf

The hexagonal ring `Clasper.hexRing` is a flat graph clasper for the empty link.  Here the same
surface is taken as a graph clasper for the six vertical lines of `ℝ × ℂ` over the centres
`52/5 e^{iπd/3}` of its disk-leaves.

## Main definitions

* `Clasper.hexLines`: the six lines.
* `Clasper.hexRingLines`: the hexagonal ring as a graph clasper for them; by
  `Clasper.hexChart_hexRing_mem_hexLines_iff` the lines meet the charts of the disk-leaves in the
  vertical segments over their centres and miss the charts of the nodes.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The six vertical lines of `ℝ × ℂ` over the centres `52/5 e^{iπd/3}` of the disk-leaves of
the hexagonal ring. -/
def hexLines : Set (ℝ × ℂ) := {p | ∃ d : Fin 6, p.2 = 52 / 5 * hexDir ((d : ℕ) : ℤ)}

/-- The centre `52/5 e^{iπd/3}` of the disk-leaf `d` of the hexagonal ring, as a point of the
lattice. -/
theorem hexPoint_two_mul (d : ℤ) : hexPoint (2 * hexRe d) (2 * hexIm d) = 52 / 5 * hexDir d := by
  rw [two_mul, two_mul, hexPoint_add, hexPoint_hexRe_hexIm]
  ring

/-- A chart of the hexagonal ring meets the six lines only if it is the chart of a disk-leaf,
and then in the vertical segment over its centre. -/
theorem hexChart_hexRing_mem_hexLines_iff (c : Fin 0 ⊕ Fin 6 ⊕ Fin 6) {p : ℝ × ℂ}
    (hp : p ∈ chartDomain c) :
    hexChart (hexRingDir c) (hexRingRe c) (hexRingIm c) p ∈ hexLines ↔
      (∃ d : Fin 6, c = Sum.inr (Sum.inl d)) ∧ p.2 = 0 := by
  have key : ∀ (c : Fin 0 ⊕ Fin 6 ⊕ Fin 6) (d : Fin 6),
      (2 * hexRe ((d : ℕ) : ℤ) - hexRingRe c) ^ 2 +
        3 * (2 * hexIm ((d : ℕ) : ℤ) - hexRingIm c) ^ 2 < 3 → c = Sum.inr (Sum.inl d) := by
    decide
  constructor
  · rintro ⟨d, hd⟩
    have h1 : hexDir (hexRingDir c) * p.2 =
        hexPoint (2 * hexRe ((d : ℕ) : ℤ) - hexRingRe c)
          (2 * hexIm ((d : ℕ) : ℤ) - hexRingIm c) := by
      rw [hexPoint_sub, hexPoint_two_mul]
      have hd' : hexDir (hexRingDir c) * p.2 + hexPoint (hexRingRe c) (hexRingIm c) =
          52 / 5 * hexDir ((d : ℕ) : ℤ) := hd
      rw [← hd']
      ring
    have h2 : ‖hexDir (hexRingDir c) * p.2‖ = ‖p.2‖ := by
      rw [norm_mul, norm_hexDir, one_mul]
    have h3 := norm_lt_of_mem_chartDomain c hp
    have h4 := sq_norm_hexPoint (2 * hexRe ((d : ℕ) : ℤ) - hexRingRe c)
      (2 * hexIm ((d : ℕ) : ℤ) - hexRingIm c)
    rw [← h1, h2] at h4
    have h5 : (((2 * hexRe ((d : ℕ) : ℤ) - hexRingRe c) ^ 2 +
        3 * (2 * hexIm ((d : ℕ) : ℤ) - hexRingIm c) ^ 2 : ℤ) : ℝ) < 3 := by
      have h8 := mul_self_lt_mul_self (norm_nonneg p.2) h3
      push_cast at h4 ⊢
      linarith
    have h6 : (2 * hexRe ((d : ℕ) : ℤ) - hexRingRe c) ^ 2 +
        3 * (2 * hexIm ((d : ℕ) : ℤ) - hexRingIm c) ^ 2 < 3 := by exact_mod_cast h5
    have hc := key c d h6
    refine ⟨⟨d, hc⟩, ?_⟩
    subst hc
    have h7 : hexDir (hexRingDir (Sum.inr (Sum.inl d))) * p.2 = 0 := by
      rw [h1]
      show hexPoint (2 * hexRe ((d : ℕ) : ℤ) - 2 * hexRe ((d : ℕ) : ℤ))
        (2 * hexIm ((d : ℕ) : ℤ) - 2 * hexIm ((d : ℕ) : ℤ)) = 0
      rw [sub_self, sub_self]
      apply Complex.ext <;> simp [hexPoint]
    rcases mul_eq_zero.1 h7 with h | h
    · have := norm_hexDir (hexRingDir (Sum.inr (Sum.inl d)))
      rw [h, norm_zero] at this
      exact absurd this (by norm_num)
    · exact h
  · rintro ⟨⟨d, rfl⟩, h0⟩
    refine ⟨d, ?_⟩
    show hexDir (hexRingDir (Sum.inr (Sum.inl d))) * p.2 +
      hexPoint (2 * hexRe ((d : ℕ) : ℤ)) (2 * hexIm ((d : ℕ) : ℤ)) = _
    rw [h0, mul_zero, zero_add, hexPoint_two_mul]

/-- The hexagonal ring as a graph clasper for the six vertical lines over the centres of its
disk-leaves: one line runs through each disk-leaf. -/
def hexRingLines :
    GraphClasper (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      hexLines :=
  hexLatticeClasper hexLines hexRingEnds hexRingDir hexRingRe hexRingIm (by decide)
    (fun l => l.elim0)
    (fun v p hp h => by
      obtain ⟨⟨d, hd⟩, -⟩ := (hexChart_hexRing_mem_hexLines_iff (Sum.inr (Sum.inr v)) hp).1 h
      cases hd)
    (fun d => ⟨{0}, fun ζ hζ => by rw [Finset.mem_singleton.1 hζ, norm_zero]; norm_num,
      fun p hp => by
        rw [hexChart_hexRing_mem_hexLines_iff (Sum.inr (Sum.inl d)) hp, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨⟨d, rfl⟩, h⟩⟩⟩)

end Clasper
