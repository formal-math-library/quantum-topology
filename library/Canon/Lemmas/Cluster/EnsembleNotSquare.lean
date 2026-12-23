import Canon.Lemmas.Cluster.EnsembleChart

/-!
# The projection of a cluster ensemble is not a square

The projection `p` of a cluster ensemble pulls the coordinate `X_a` back to `∏_b A_b^(ε_ab)`.
For the seed `allFrozenB2`, with `ε = !![0, 2; -1, 0]` and both indices frozen, every seed of
the class has an exchange number `-1`, so at every seed of the class some character `X^v` is
pulled back to a character `A^u` whose weight `u` is not the double of a weight.  This tells the
exponents `ε_ab` from `2 ε_ab` and from `0`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace ClusterEnsemble.LatticeSeed

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ]

/-- No cluster step changes the statement that all the indices are frozen and that some exchange
number is `c`: a seed with all its indices frozen has no mutation, and a seed isomorphism keeps
the exchange numbers. -/
theorem frozenEntry_iff_of_clusterStep (c : ℚ) {v w : LatticeSeed I Λ} (e : v.ClusterStep w) :
    (v.frozen = Set.univ ∧ ∃ a b, v.toSeed.ε a b = c) ↔
      (w.frozen = Set.univ ∧ ∃ a b, w.toSeed.ε a b = c) := by
  cases e with
  | mutate k hk =>
    exact ⟨fun h => absurd (h.1 ▸ Set.mem_univ k) hk, fun h => absurd (h.1 ▸ Set.mem_univ k) hk⟩
  | iso e =>
    have hε (a b : I) : w.toSeed.ε (e.σ a) (e.σ b) = v.toSeed.ε a b := by
      show w.form (w.basis (e.σ a)) (w.basis (e.σ b)) * w.d (e.σ b) =
        v.form (v.basis a) (v.basis b) * v.d b
      rw [e.form_eq, e.d_eq]
    refine ⟨fun h => ⟨Set.eq_univ_of_forall fun b => ?_, ?_⟩,
      fun h => ⟨Set.eq_univ_of_forall fun a => ?_, ?_⟩⟩
    · have := (e.frozen_iff (e.σ.symm b)).2 (h.1 ▸ Set.mem_univ _)
      rwa [Equiv.apply_symm_apply] at this
    · obtain ⟨a, b, hab⟩ := h.2
      exact ⟨e.σ a, e.σ b, (hε a b).trans hab⟩
    · exact (e.frozen_iff a).1 (h.1 ▸ Set.mem_univ _)
    · obtain ⟨a, b, hab⟩ := h.2
      refine ⟨e.σ.symm a, e.σ.symm b, ?_⟩
      rw [← hε, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hab

/-- If an exchange number `ε_ab` of a seed is `-1`, the lattice map of its projection does not
send `e_a` to the double of a vector: the coordinate of `p e_a = ∑_b ⌊ε_ab⌋ f_b` at `f_b` is
odd. -/
theorem pLattice_basis_ne_add_self (s : LatticeSeed I Λ) {a b : I} (hab : s.toSeed.ε a b = -1)
    (w : s.quasidualLattice) : pLattice s (s.basis a) ≠ w + w := by
  intro h
  have h1 := congrArg (fun x => s.quasidualBasis.repr x b) h
  simp only [pLattice_basis, map_sum, map_smul, Module.Basis.repr_self, map_add,
    Finsupp.coe_finsetSum, Finsupp.coe_smul, Finsupp.coe_add, Finset.sum_apply, Pi.smul_apply,
    Pi.add_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hab] at h1
  have h2 : ⌊(-1 : ℚ)⌋ = -1 := by norm_num
  omega

end ClusterEnsemble.LatticeSeed

namespace ClusterEnsemble

open LatticeSeed

/-- At every seed of the class of `allFrozenB2` the projection of the cluster ensemble pulls some
character `X^v` back to a character `A^u` whose weight is not the double of a weight. -/
theorem ensembleMap_allFrozenB2_not_square
    (t : ClusterModularGroupoid.Component allFrozenB2.toLatticeSeed) :
    ∃ v : Fin 2 → ℤ, ∀ w : (seedAt t).quasidualLattice,
      PositiveMap.pullback
          ((ensembleMap allFrozenB2.toLatticeSeed integralAll_allFrozenB2).m.app t)
          ((seedAt t).xPositive.character v) ≠
        (seedAt t).aPositive.character (w + w) := by
  obtain ⟨-, a, b, hab⟩ := of_mem_component _ (frozenEntry_iff_of_clusterStep (-1))
    (s := allFrozenB2.toLatticeSeed) ⟨rfl, 1, 0, (toSeed_toLatticeSeed_ε _ 1 0).trans rfl⟩ t
  refine ⟨(seedAt t).basis a, fun w h => ?_⟩
  exact pLattice_basis_ne_add_self (seedAt t) hab w
    (PositiveTorus.character_injective _
      (((isEnsembleMap_ensembleMap _ _).2 t _).symm.trans h))

end ClusterEnsemble
