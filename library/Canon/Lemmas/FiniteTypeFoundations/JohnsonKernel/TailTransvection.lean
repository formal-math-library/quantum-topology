/-
A symplectic transvection of the first two handles in the twist group.
-/
import Canon.Lemmas.FiniteTypeFoundations.JohnsonKernel.SymplecticStabiliser

/-!
# The transvection of the first two handles

The symplectic map `v ↦ v + ω(v, b 1) b 0 + ω(v, b 0) b 1` sends `a 0` to `a 0 + b 1` and `a 1` to
`a 1 + b 0` and fixes the other standard classes, and it is the action of a product of twists.

## Main results

* `FiniteTypeFoundations.JohnsonKernel.exists_transvection_twist`
-/

noncomputable section

namespace FiniteTypeFoundations.JohnsonKernel

open Surface.Johnson (wordStabilizer)
open MoritaCore (Vec omega omega_single_inl omega_single_inr omega_swap)

variable {n : ℕ}

/-- **The transvection.**  A product of twists sends `a 0` to `a 0 + b 1` and `a 1` to `a 1 + b 0`
and fixes every other standard class. -/
theorem exists_transvection_twist (n : ℕ) : ∃ φ ∈ twistGroup (n + 2),
    homologyHom (n + 2) φ (Pi.single (.inl 0) 1) =
        Pi.single (.inl 0) 1 + Pi.single (.inr 1) 1 ∧
      homologyHom (n + 2) φ (Pi.single (.inl 1) 1) =
        Pi.single (.inl 1) 1 + Pi.single (.inr 0) 1 ∧
      ∀ x : Fin (n + 2) ⊕ Fin (n + 2), x ≠ .inl 0 → x ≠ .inl 1 →
        homologyHom (n + 2) φ (Pi.single x 1) = Pi.single x 1 := by
  let b : Fin (n + 2) → Vec (n + 2) := fun i => Pi.single (.inr i) 1
  let L : Vec (n + 2) →ₗ[ℤ] Vec (n + 2) :=
    LinearMap.id + (omega.flip (b 1)).smulRight (b 0) + (omega.flip (b 0)).smulRight (b 1)
  have hL : ∀ v, L v = v + omega v (b 1) • b 0 + omega v (b 0) • b 1 := fun v => rfl
  obtain ⟨φ, hφ, hφL⟩ := exists_homologyHom_eq L fun u v => by
    simp only [hL, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [omega_swap v (b 0), omega_swap v (b 1)]
    simp [b]
    ring
  refine ⟨φ, hφ, ?_, ?_, fun x h0 h1 => ?_⟩
  · rw [hφL, hL]; simp [b]
  · rw [hφL, hL]; simp [b]
  · rw [hφL, hL]
    rcases x with i | i
    · have e0 : i ≠ 0 := fun h => h0 (h ▸ rfl)
      have e1 : i ≠ 1 := fun h => h1 (h ▸ rfl)
      simp [b, e0, e1]
    · simp [b]

end FiniteTypeFoundations.JohnsonKernel

end
