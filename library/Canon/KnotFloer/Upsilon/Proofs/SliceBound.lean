/-
The bound of Υ by the slice genus and the value of the trefoil, from the agreement.
-/
import Canon.KnotFloer.Upsilon
import Canon.KnotFloer.Upsilon.Proofs.GridAgreement
import Canon.KnotFloer.Upsilon.Proofs.Trefoil

/-!
# Υ and the slice genus

Given that `Υ` is read off from the level classes of grid diagrams, it exists, its absolute value
is at most `t` times the four-ball genus, and the right-handed trefoil has `Υ(t) = -t` on
`[0, 1]`.

## Main results

* `KnotFloer.abs_isUpsilon_le_mul_fourBallGenus_of_agreement`.
-/

open scoped Manifold
open Metric

namespace KnotFloer

/-- **`Υ` bounds the slice genus, and its value on the right-handed trefoil**, given the
agreement. -/
theorem abs_isUpsilon_le_mul_fourBallGenus_of_agreement
    (h : ∀ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {n : ℕ}
      (G : Grid.Diagram n) (μ : Fin n), G.Presents K →
        (∃ f, IsUpsilon K f) ∧ ∀ f, IsUpsilon K f →
          f ∈ piecewiseLinearFunctions 0 2 ∧ f ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ = 0 ∧
            ∀ t : Set.Icc (0 : ℝ) 2, 0 < (t : ℝ) →
              IsLeast {s | G.HasLevelClass μ t s} (-(f t) / 2)) :
    (∀ K, (∃ f, IsUpsilon K f) ∧
        ∀ f, IsUpsilon K f → ∀ t : Set.Icc (0 : ℝ) 2,
          |f t| ≤ (t : ℝ) * (Knot.fourBallGenus K : ℝ)) ∧
      ∀ f, IsUpsilon Knot.rightTrefoil.toSphere f →
        ∀ t : Set.Icc (0 : ℝ) 2, (t : ℝ) ≤ 1 → f t = -(t : ℝ) := by
  refine ⟨fun K => ⟨(existsUnique_isUpsilon_of_agreement h).exists,
    fun f hf => abs_isUpsilon_le_of_agreement h hf⟩, fun f hf t ht1 => ?_⟩
  obtain ⟨n, G, -, hG⟩ :=
    Grid.Diagram.exists_presents_of_smooth le_rfl Knot.rightTrefoil.toSphere
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨-, hf0, hfl⟩ := (h _ G 0 hG).2 f hf
  rcases t.2.1.eq_or_lt with ht | ht
  · rw [show t = ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ from Subtype.ext ht.symm, hf0]
    simp
  · linarith [(hfl t ht).unique (Grid.isLeast_hasLevelClass_rightTrefoil hG 0 ht ht1)]

end KnotFloer
