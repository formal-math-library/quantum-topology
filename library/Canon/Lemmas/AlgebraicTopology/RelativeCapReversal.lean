import Canon.Lemmas.AlgebraicTopology.CapReversal
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.RelativeCohomology.CapCycle

/-!
# Front and back cap products of relative cocycles

A relative cycle is homologous to its reversal up to a chain in the subset. Hence capping a
relative cycle by back faces with a relative cocycle is capping by front faces with the reversed
cocycle, up to sign and a boundary.

## Main results

* `AlgebraicTopology.exists_boundary_eq_reversalChain_sub_sub`
* `AlgebraicTopology.exists_boundary_eq_capChain_sub_frontCap_of_mem`
-/

open CategoryTheory Simplicial Opposite SingularSimplex

universe u

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {S : Set X}

/-- Reversing twice is the identity. -/
theorem reversal_reversal_cochain {A : Type*} [AddCommGroup A] (q : ℕ)
    (φ : singularCochain X A q) : reversal q (reversal q φ) = φ := by
  funext s
  rw [reversal, reversal, smul_smul, revSign_mul_self, one_smul,
    pull_pull (f := rev q) (g := rev q) (fun k _ => Nat.sub_le q k),
    pull_of_forall_eq fun k hk => by simp only [Function.comp_apply, rev]; omega]

/-- Capping a chain in the subset by front faces with a relative cochain gives zero. -/
theorem frontCapChain_eq_zero_of_mem_relativeCochains {p q n : ℕ} {α : singularCochain X ℤ q}
    (hα : α ∈ relativeCochains ℤ X ℤ S q) {c : singularChain X n}
    (hc : c ∈ singularChainsIn X S n) : frontCapChain q p n α c = 0 := by
  rw [frontCapChain, Finsupp.linearCombination_apply]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  dsimp only
  rw [mem_relativeCochains_iff_forall.1 hα _ fun t => ?_, Finsupp.single_zero, smul_zero]
  rw [map_eq_reindex, reindex, toMap_ofMap]
  exact (mem_singularChainsIn_iff c).1 hc σ hσ _

/-- A relative cycle of positive degree is, up to a chain in the subset, homologous to its
reversal. -/
theorem exists_boundary_eq_reversalChain_sub_sub (n : ℕ) {z : singularChain X (n + 1)}
    (hz : singularChainBoundary X (n + 1) z ∈ singularChainsIn X S n) :
    ∃ v ∈ singularChainsIn X S (n + 1), ∃ w,
      singularChainBoundary X (n + 2) w = reversalChain (n + 1) z - z - v := by
  set K := reversalHomotopy n (fun s => Finsupp.single s (1 : ℤ) :
    singularCochain X (singularChain X (n + 1)) (n + 1))
  refine ⟨Finsupp.linearCombination ℤ K (singularChainBoundary X (n + 1) z), ?_, ?_⟩
  · rw [Finsupp.linearCombination_apply]
    refine Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ ?_
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact single_mem_singularChainsIn_of_forall_mem _
      (by
        intro t
        simp only [pull, reindex, toMap_ofMap]
        exact (mem_singularChainsIn_iff _).1 hz s hs _) _
  have e : reversalChain (n + 1) z - z = Finsupp.linearCombination ℤ
      (reversal (n + 1) (fun s => Finsupp.single s (1 : ℤ)) - fun s => Finsupp.single s 1) z := by
    rw [reversalChain, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    simp only [Pi.sub_apply, smul_sub, Finsupp.sum_sub, Finsupp.smul_single_one,
      Finsupp.sum_single]
  rw [e, reversal_sub_eq ℤ]
  simp only [Finsupp.linearCombination_apply, Pi.add_apply, smul_add, Finsupp.sum_add]
  simp only [← Finsupp.linearCombination_apply]
  rw [linearCombination_singularCoboundary_eq, add_sub_cancel_left,
    ← LinearMap.mem_range, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ ?_
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ⟨Finsupp.single
    (pull (n + 1 + 1) (fold (n + 1) i) s) 1, ?_⟩
  rw [singularChainBoundary_single_succ, singularCoboundary_apply_eq_sum]

/-- **The two cap products on a relative cycle**: on a relative cocycle, capping by back faces is
capping by front faces with the reversed cocycle, with the sign `(-1) ^ (p q)`, up to a boundary,
once the latter is a cycle. -/
theorem exists_boundary_eq_capChain_sub_frontCap_of_mem (p q n : ℕ) (hn : n + 1 = p + 1 + q)
    {α : singularCochain X ℤ q} (hα : α ∈ relativeCocycles ℤ X ℤ S q)
    {μ : singularChain X (n + 1)}
    (hμ : singularChainBoundary X (n + 1) μ ∈ singularChainsIn X S n)
    (hf : singularChainBoundary X (p + 1)
      (frontCapChain q (p + 1) (n + 1) (reversal q α) μ) = 0) :
    ∃ w, singularChainBoundary X (p + 2) w = capChain (p + 1) q (n + 1) α μ -
      (-1 : ℤ) ^ ((p + 1) * q) • frontCapChain q (p + 1) (n + 1) (reversal q α) μ := by
  obtain ⟨v, hv, w, hw⟩ := exists_boundary_eq_reversalChain_sub_sub n hμ
  obtain ⟨b, hb⟩ := exists_boundary_eq_reversalChain_sub p _ hf
  have hα' := (mem_relativeCocycles_iff.1 hα).2
  have h1 : singularChainBoundary X (p + 2) (capChain (p + 2) q (n + 2) α w) =
      capChain (p + 1) q (n + 1) α (reversalChain (n + 1) μ - μ - v) := by
    rw [← hw]
    exact (capChain_singularChainBoundary (p + 1) q (n + 2) (by omega) α hα' w).symm
  refine ⟨(-1 : ℤ) ^ ((p + 1) * q) • b - capChain (p + 2) q (n + 2) α w, ?_⟩
  rw [map_sub, map_zsmul, hb, h1, map_sub, map_sub,
    capChain_eq_zero_of_mem_relativeCochains hα.1 hv,
    capChain_reversalChain (p + 1) q (n + 1) hn α μ, smul_sub, sub_zero, sub_sub_sub_cancel_left]

end AlgebraicTopology
