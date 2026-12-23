import Canon.Skein.Cluster.FockGoncharov.ClusterSpaces.EnsembleSquares
import Canon.Lemmas.Cluster.SeedClass
import Canon.Lemmas.Cluster.FrozenRankTwo

/-!
# Seeds with integral exchange numbers

The projection of a cluster ensemble is defined for the seeds all of whose exchange numbers
`ε_ab` are integers, the pairs of frozen indices included.  The seed of rank one and the seeds
`frozenB2` and `allFrozenB2` are such seeds.
-/

namespace ClusterEnsemble

open LatticeSeed

/-- The exchange numbers of the lattice seed of a seed `(I, I₀, ε, d)` are the numbers `ε_ab`, so
it has integral exchange numbers as soon as all the `ε_ab` are integers. -/
theorem Seed.integralAll_toLatticeSeed {I : Type} [Fintype I] [DecidableEq I] (s : Seed I)
    (h : ∀ a b, ∃ n : ℤ, s.ε a b = n) : IntegralAll s.toLatticeSeed := fun a b => by
  obtain ⟨n, hn⟩ := h a b
  exact ⟨n, (toSeed_toLatticeSeed_ε s a b).trans hn⟩

/-- The seed of rank one has integral exchange numbers. -/
theorem integralAll_rankOneSeed : IntegralAll rankOneSeed.toLatticeSeed :=
  integralAll_of_frozen_eq_empty _ rfl

/-- The seed `frozenB2` has integral exchange numbers, the frozen index included. -/
theorem integralAll_frozenB2 : IntegralAll frozenB2.toLatticeSeed :=
  Seed.integralAll_toLatticeSeed _ fun a b =>
    ⟨(!![0, 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) a b, by
      show (!![0, 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ) a b = _
      fin_cases a <;> fin_cases b <;> simp⟩

/-- The seed `allFrozenB2` has integral exchange numbers. -/
theorem integralAll_allFrozenB2 : IntegralAll allFrozenB2.toLatticeSeed :=
  Seed.integralAll_toLatticeSeed _ fun a b =>
    ⟨(!![0, 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) a b, by
      show (!![0, 2; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ) a b = _
      fin_cases a <;> fin_cases b <;> simp⟩

end ClusterEnsemble
