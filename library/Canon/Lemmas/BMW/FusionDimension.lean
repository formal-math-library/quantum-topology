/-
The dimensions on the fusion graph of O(m).
-/
import Canon.Lemmas.BMW.MarkovModel.RootOfUnity

/-!
# The dimensions on the fusion graph of `O(m)`

On the diagrams in the alcove of `O(m)` at `exp (π i / ℓ)` the quantum dimensions are positive and
form an eigenvector of the fusion graph whose eigenvalue is the value of a loop.

## Main results

* `BWMAlgebra.exists_dimension_orthogonal`: the eigenvector.
-/

namespace BWMAlgebra

open BMW

/-- The positive dimensions of the simple objects of the fusion category of `O(m)` at
`exp (π i / ℓ)`, with that of the unit object `1`: an eigenvector of the fusion graph for the value
of a loop. -/
theorem exists_dimension_orthogonal {m ℓ : ℕ} {r q : ℂˣ} (hm : 3 ≤ m) (hl : m + 1 ≤ ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ℓ))
    (hr : r = (ClassicalGroup.orthogonal m).parameter q) :
    ∃ d : YoungDiagram → ℝ, d ⊥ = 1 ∧
      ∀ lam, IsAlcoveDiagram (.orthogonal m) ℓ lam → 0 < d lam ∧
        ∃ s : Finset YoungDiagram, (∀ mu, mu ∈ s ↔ FusionAdj (.orthogonal m) ℓ lam mu) ∧
          loopValue (r : ℂ) q * d lam = ∑ mu ∈ s, (d mu : ℂ) := by
  classical
  set R := Orthogonal.rule m ℓ hm hl
  have hφ := vertexDiagram_injective R
  refine ⟨Function.extend (vertexDiagram R)
    (fun a => Orthogonal.weight ℓ (Orthogonal.weightRow a.1)) 0, ?_, fun lam h => ?_⟩
  · rw [← show vertexDiagram R ⟨0, R.P_zero⟩ = ⊥ from rowsDiagram_zero _, hφ.extend_apply,
      show Orthogonal.weightRow (0 : Fin m → ℕ) = 0 from
        funext fun u => by simp [Orthogonal.weightRow]]
    exact Orthogonal.weight_zero hm hl
  · obtain ⟨a, rfl⟩ := (isAlcoveDiagram_iff_exists_vertexDiagram hm hl lam).1 h
    rw [hφ.extend_apply]
    refine ⟨Orthogonal.weight_pos hm hl (Orthogonal.inAlcove_of_allowed a.2),
      (R.nbr a).image (vertexDiagram R), fun mu => ?_, ?_⟩
    · rw [fusionAdj_orthogonal hm hl, Finset.mem_image]
      exact ⟨fun ⟨b, hb, hmu⟩ => ⟨a, b, hb, rfl, hmu⟩,
        fun ⟨a', b, hb, ha, hmu⟩ => ⟨b, hφ ha ▸ hb, hmu⟩⟩
    · obtain ⟨hsum, hnorm, -⟩ := Orthogonal.loopValue_facts hm hl
        (hq.trans (exp_pi_mul_I_div ℓ)) ((congrArg _ hr).trans (Units.val_pow_eq_pow_val q _)) a
      rw [Finset.sum_image fun x _ y _ h => hφ h]
      simp only [hφ.extend_apply]
      rw [← Complex.ofReal_sum, hsum, Complex.ofReal_mul, ← hnorm]

end BWMAlgebra
