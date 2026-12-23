import Canon.Lemmas.Braid.ClosedBraid.SumLoop
import Canon.Lemmas.Braid.ConfLoop.Trans
import Canon.Lemmas.Braid.ConfLoop.Translate

/-!
# The model loop of `(w₁ ⊗ w₂) σ_k^{±1}` is a loop of configurations

The model loop `Braid.sumLoop w₁ w₂ b R` is the closed braid of the word `Braid.sumWord w₁ w₂ b`
with the angle reparametrised and the radius translated.  Both operations are homotopies of
loops of configurations:

* `Braid.confHomotopic_strandPos_sumLoop`: the model loop is homotopic to the closed braid of
  the word;
* `Braid.isConfLoop_sumLoop`: the model loop is a loop of configurations whose monodromy is the
  permutation of the strands of the word.
-/

open scoped ContDiff

namespace Braid

open ClosedBraid

variable {k l : ℕ} (w₁ : List (Fin (k + 1 - 1) × Bool)) (w₂ : List (Fin (l + 1 - 1) × Bool))
  (b : Bool) {R : ℝ}

/-- **The model loop is homotopic to the closed braid of the word** `(w₁ ⊗ w₂) σ_k^{±1}`: the
reparametrisation of the angle commutes with full turns, and the translation of the radius keeps
the radii positive. -/
theorem confHomotopic_strandPos_sumLoop (hR : (l : ℝ) + 1 < R) :
    ConfHomotopic (strandPerm (sumWord w₁ w₂ b))
      (fun a θ => (strandPos (sumWord w₁ w₂ b) a θ).1)
      (fun a θ => (strandPos (sumWord w₁ w₂ b) a θ).2)
      (fun a θ => (sumLoop w₁ w₂ b R a θ).1) (fun a θ => (sumLoop w₁ w₂ b R a θ).2) := by
  have hn : ((w₁.length : ℝ) + w₂.length + 1) ≠ 0 := by positivity
  -- the reparametrisation of the angle
  have hΨ : ContDiff ℝ ∞ fun θ : ℝ =>
      2 * Real.pi * sumDepth w₁.length w₂.length θ / (w₁.length + w₂.length + 1) :=
    (contDiff_const.mul (contDiff_sumDepth w₁.length w₂.length)).div_const _
  have hΨs : ∀ θ : ℝ,
      2 * Real.pi * sumDepth w₁.length w₂.length (θ + 2 * Real.pi) /
          (w₁.length + w₂.length + 1) =
        2 * Real.pi * sumDepth w₁.length w₂.length θ / (w₁.length + w₂.length + 1) +
          2 * Real.pi := by
    intro θ
    rw [sumDepth_add_two_pi]
    field_simp
  have h₀ := isConfLoop_strandPos (sumWord w₁ w₂ b)
  have h₁ := ConfHomotopic.comp_reparam h₀ hΨ hΨs
  -- the translation of the radius
  have h₂ := ConfHomotopic.add_const (h₀.comp_reparam hΨ hΨs) (d := R - (l + 3 / 2))
    fun a θ => by
      have := one_le_strandPos_fst (sumWord w₁ w₂ b) a
        (2 * Real.pi * sumDepth w₁.length w₂.length θ / (w₁.length + w₂.length + 1))
      linarith
  exact h₁.trans h₂

/-- **The model loop of `(w₁ ⊗ w₂) σ_k^{±1}` is a loop of configurations**, whose monodromy is
the permutation of the strands of the word. -/
theorem isConfLoop_sumLoop (hR : (l : ℝ) + 1 < R) :
    IsConfLoop (strandPerm (sumWord w₁ w₂ b)) (fun a θ => (sumLoop w₁ w₂ b R a θ).1)
      (fun a θ => (sumLoop w₁ w₂ b R a θ).2) :=
  (confHomotopic_strandPos_sumLoop w₁ w₂ b hR).isConfLoop_right

end Braid
