/-
The magnetisation of large tori in the two phases on the Nishimori line.
-/
import Canon.Lemmas.FerromagneticPoint.SpinCorrelations

/-!
# The magnetisation of large tori

In the ordered phase of the random-bond Ising model on the Nishimori line the mean squared
magnetisation per site stays above a positive constant on all large tori, and not only on infinitely
many of them.  In the disordered phase it tends to zero.

## Main results

* `AdditionalLemmas.RandomBond.exists_le_meanSquaredMagnetisation_of_lt`: the ordered phase.
* `AdditionalLemmas.RandomBond.tendsto_meanSquaredMagnetisation_of_gt`: the disordered phase.
* `AdditionalLemmas.RandomBond.isDomainWallOrdered_iff_exists_le_meanSquaredMagnetisation`: the domain
  walls order the model exactly when the magnetisation stays away from zero.

## See more

* E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, p. 24
-/

open Filter Topology
open ComparisonTheorems.RandomBond
open ToricCode (nishimoriCoupling nishimoriCriticalPoint)

namespace AdditionalLemmas.RandomBond

variable {p : ℝ}

/-- **The ordered phase.** Below the critical point of the domain walls the mean squared
magnetisation per site stays above a positive constant on all large tori. -/
theorem exists_le_meanSquaredMagnetisation_of_lt (hp : 0 < p) (hpc : p < nishimoriCriticalPoint) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c ≤ meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p := by
  obtain ⟨q, hq, hpq, h⟩ := exists_isDomainWallOrdered hp hpc
  obtain ⟨b, hb, h'⟩ := exists_forall_rectTells hq ⟨hp, hpq⟩ (.inl h)
  obtain ⟨c, hc, N, hN⟩ := exists_le_meanSquaredMagnetisation hp (hpq.trans hq) hb h'
  exact ⟨c, hc, eventually_atTop.2 ⟨N, hN⟩⟩

/-- **The disordered phase.** Beyond the critical point of the domain walls the mean squared
magnetisation per site tends to zero. -/
theorem tendsto_meanSquaredMagnetisation_of_gt (hpc : nishimoriCriticalPoint < p) (hp : p < 1 / 2) :
    Tendsto (fun n : ℕ => meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p) atTop (𝓝 0) :=
  not_not.1 fun h => hpc.not_ge (ferromagneticCriticalPoint_eq ▸
    le_csSup ⟨1 / 2, fun _ hq => hq.1.2.le⟩
      ⟨⟨(Real.sSup_nonneg fun _ hq => hq.1.1.le).trans_lt hpc, hp⟩, h⟩)

/-- **Domain walls and magnetisation.** Between `0` and `1 / 2` and away from the critical point,
the domain walls order the random-bond Ising model on the Nishimori line exactly when its mean
squared magnetisation per site stays above a positive constant on all large tori. -/
theorem isDomainWallOrdered_iff_exists_le_meanSquaredMagnetisation
    (hp : p ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hne : p ≠ nishimoriCriticalPoint) :
    ToricCode.IsDomainWallOrdered p ↔ ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c ≤ meanSquaredMagnetisation (n + 2) (nishimoriCoupling p) p := by
  refine ⟨fun h => exists_le_meanSquaredMagnetisation_of_lt hp.1
    ((le_nishimoriCriticalPoint hp h).lt_of_ne hne), fun ⟨c, hc, h⟩ => ?_⟩
  rcases hne.lt_or_gt with hlt | hgt
  · obtain ⟨q, hq, hpq, h'⟩ := exists_isDomainWallOrdered hp.1 hlt
    exact (order_of_order hq ⟨hp.1, hpq⟩ (.inl h')).1
  · obtain ⟨n, hn, hn'⟩ := (((tendsto_meanSquaredMagnetisation_of_gt hgt hp.2).eventually_lt_const
      hc).and h).exists
    exact (hn.not_ge hn').elim

end AdditionalLemmas.RandomBond
