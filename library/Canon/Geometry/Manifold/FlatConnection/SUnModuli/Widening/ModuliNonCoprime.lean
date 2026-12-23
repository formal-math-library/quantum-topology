import Canon.Geometry.Manifold.FlatConnection.SUnModuli

open FlatConnection Complex
open scoped Real

noncomputable section

namespace FlatConnection.SUnModuli.Widening.ModuliNonCoprime

/-- At `n = 2`, `d = 0` the centre element `e^{2πi·0/2}·1` is the identity matrix. -/
theorem specialUnitaryCentre_two_zero :
    ((specialUnitaryCentre 2 0 : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  show exp (((2 * π * ((0 : ZMod 2).val : ℝ) / ((2 : ℕ) : ℝ)) : ℝ) * Complex.I) •
    (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
  rw [ZMod.val_zero]
  simp

/-- Widening witness: the moduli space `Hom_d(π̃₁(Σ₃), SU(2))/SU(2)` at `d = 0` is nonempty (the
class of the trivial tuple lies in it), while the source's standing assumption fails at
`(g, n, d) = (3, 2, 0)`: `2` and `0` are not coprime, and the exception `(n, d) = (2, 0)` is
allowed only in genus `2`. The witness point is the trivial representation, a reducible one.
Catalogue: qt-con-moduli-space-of-flat-su-n-connections-on-a-punctured-surface. -/
theorem nonempty_specialUnitaryModuli_three_two_zero :
    Nonempty (SpecialUnitaryModuli 3 2 0) ∧
      ¬ (Nat.Coprime 2 (0 : ZMod 2).val ∨ ((3 : ℕ) = 2 ∧ (2 : ℕ) = 2 ∧ (0 : ZMod 2) = 0)) := by
  refine ⟨⟨Quotient.mk'' ⟨fun _ => 1, ?_, ?_⟩⟩, by decide⟩
  · intro r _
    have h : (FreeGroup.lift fun _ : Option (Fin 3 × Fin 2) =>
        (1 : Matrix.specialUnitaryGroup (Fin 2) ℂ)) = 1 :=
      FreeGroup.ext_hom _ _ fun x => by simp
    rw [h]
    rfl
  · apply Subtype.ext
    rw [specialUnitaryCentre_two_zero]
    rfl

/-- The same space at the printed exception `(g, n, d) = (2, 2, 0)`, where the source's assumption
holds: the class of the trivial tuple inhabits it too.
Catalogue: qt-con-moduli-space-of-flat-su-n-connections-on-a-punctured-surface. -/
theorem nonempty_specialUnitaryModuli_two_two_zero :
    Nonempty (SpecialUnitaryModuli 2 2 0) ∧
      (Nat.Coprime 2 (0 : ZMod 2).val ∨ ((2 : ℕ) = 2 ∧ (2 : ℕ) = 2 ∧ (0 : ZMod 2) = 0)) := by
  refine ⟨⟨Quotient.mk'' ⟨fun _ => 1, ?_, ?_⟩⟩, by decide⟩
  · intro r _
    have h : (FreeGroup.lift fun _ : Option (Fin 2 × Fin 2) =>
        (1 : Matrix.specialUnitaryGroup (Fin 2) ℂ)) = 1 :=
      FreeGroup.ext_hom _ _ fun x => by simp
    rw [h]
    rfl
  · apply Subtype.ext
    rw [specialUnitaryCentre_two_zero]
    rfl

end FlatConnection.SUnModuli.Widening.ModuliNonCoprime
