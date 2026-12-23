/-
The residue terms in the surgery sum of a Seifert manifold.
-/
import Canon.Lemmas.FurtherTheory.SeifertIteratedResidue
import Canon.Lemmas.FurtherTheory.SeifertResidueSplitting
import Canon.Lemmas.FurtherTheory.SeifertSummand

/-!
# Residue terms off the walls and on them

The residue terms `ChernSimons.seifertResidueTerms` are residues in one variable after another.  At
a weight off the walls the function in front of the kernel is analytic
(`FurtherTheory.analyticAt_seifertWeightFunction`), and there the residue is a limit in all
variables together.  On the walls the order of the variables matters for single terms, but not for
the signed sum over the Weyl group.

See more: Mariño, *Chern–Simons theory, matrix integrals, and perturbative three-manifold
invariants*.

## Main results

* `ChernSimons.seifertResidueTerms_eq_sum_limits`
* `ChernSimons.seifertResidueTerms_fibreSum_comp_perm`
-/

open Complex Filter Finset Topology
open scoped Real

noncomputable section

namespace ChernSimons

/-- **The residue terms off the walls.**  Let `f` be analytic at the points `n` of `M`, which are
integral, and let `L n` be the limit of `∏ (β_i - n_i) h (β)` as all `β_i` go to `n_i`, for
`h (β) = f (β) / ∏ (1 - exp (-2πi β_i))`.  Then the residue terms are `(2πi)^r` times the sum of
these limits. -/
theorem seifertResidueTerms_eq_sum_limits {r : ℕ} {f L : (Fin r → ℂ) → ℂ}
    {M : Finset (Fin r → ℂ)}
    (hM : ∀ a ∈ M, AnalyticAt ℂ f a ∧ ∃ m : Fin r → ℤ, a = fun i => (m i : ℂ))
    (hL : ∀ a ∈ M, Tendsto
      (fun β => (∏ i, (β i - a i)) * (f β / ∏ i, (1 - exp (-(2 * π * I) * β i))))
      (𝓝[{β | ∀ i, β i ≠ a i}] a) (𝓝 (L a))) :
    seifertResidueTerms f M = (2 * π * I) ^ r * ∑ a ∈ M, L a := by
  refine congrArg _ (sum_congr rfl fun a ha => ?_)
  obtain ⟨hf, m, rfl⟩ := hM a ha
  have hne : (𝓝[{β : Fin r → ℂ | ∀ i, β i ≠ (m i : ℂ)}] fun i => (m i : ℂ)).NeBot := by
    have h := closure_pi_set Set.univ fun i : Fin r => ({(m i : ℂ)}ᶜ : Set ℂ)
    simp only [(dense_compl_singleton (_ : ℂ)).closure_eq, Set.pi_univ] at h
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    convert Set.mem_univ (fun i => (m i : ℂ))
    rw [← h]
    congr 1
    ext β
    simp
  rw [tendsto_nhds_unique (hL _ ha)
    (FurtherTheory.tendsto_prod_sub_mul_div_expKernel m hf.continuousAt), eq_div_iff (by
      simp [Real.pi_ne_zero]), mul_comm]
  exact FurtherTheory.two_pi_I_pow_mul_iteratedResidue m hf

/-- **The order of the variables is harmless** for the signed sum over the Weyl group: at a set of
weights that permutations preserve, such as all those on the walls of one period, the residue terms
in the order `β_{σ 1}, β_{σ 2}, …` are the same. -/
theorem seifertResidueTerms_fibreSum_comp_perm {N n : ℕ} (k : ℕ) {p : Fin n → ℕ} (q : Fin n → ℤ)
    (hp : ∀ m, p m ≠ 0) (δ : ℂ) {M : Finset (Fin N → ℂ)}
    (hM : ∀ a ∈ M, ∀ τ : Equiv.Perm (Fin N), a ∘ τ ∈ M) (σ : Equiv.Perm (Fin N)) :
    seifertResidueTerms (fun β => FurtherTheory.fibreSum k p q δ (β ∘ σ.symm))
        (M.image fun a => a ∘ σ) =
      seifertResidueTerms (FurtherTheory.fibreSum k p q δ) M := by
  obtain ⟨c, hc⟩ := FurtherTheory.SeifertSplitting.exists_fibreSum_eq (N := N) k p q hp δ
  have hF : (fun β => FurtherTheory.fibreSum k p q δ (β ∘ σ.symm)) =
      FurtherTheory.fibreSum k p q δ := funext fun β =>
    (hc _).trans (Eq.trans (congrArg _ (FurtherTheory.seifertSurgerySummand_comp_perm k p q σ.symm
      fun i => β i + δ)) (hc _).symm)
  have hI : (M.image fun a => a ∘ σ) = M := by
    ext a
    refine ⟨fun h => ?_, fun h => mem_image.2 ⟨_, hM a h σ.symm, funext fun i => by simp⟩⟩
    obtain ⟨b, hb, rfl⟩ := mem_image.1 h
    exact hM b hb σ
  rw [hF, hI]

end ChernSimons

end
