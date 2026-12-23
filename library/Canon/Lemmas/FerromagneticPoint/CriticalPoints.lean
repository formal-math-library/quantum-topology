/-
The two critical points on the Nishimori line agree.
-/
import Canon.Lemmas.FerromagneticPoint.Criterion
import Canon.Lemmas.FerromagneticPoint.PinwheelAnnuli
import Canon.Lemmas.FerromagneticPoint.TorusWalls

/-!
# The two critical points on the Nishimori line agree

The finite-size criterion holds up to some noise.  Beyond it neither the domain walls nor the
magnetisation order the random-bond Ising model, so both have the same critical point.

## Main results

* `AdditionalLemmas.RandomBond.order_of_order`: order in one sense gives order in both senses at smaller
  noise.
* `AdditionalLemmas.RandomBond.ferromagneticCriticalPoint_eq`: the two critical points agree.
-/

namespace AdditionalLemmas.RandomBond

open ComparisonTheorems.RandomBond

/-- If all numbers below an element of `F` lie in `N`, then the supremum of `F` is at most that of
`N`. -/
theorem sSup_le_sSup_of_forall_lt {F N : Set ℝ} (hF : F ⊆ Set.Ioo 0 (1 / 2))
    (hN : N ⊆ Set.Ioo 0 (1 / 2)) (h : ∀ q ∈ F, ∀ p ∈ Set.Ioo 0 q, p ∈ N) : sSup F ≤ sSup N := by
  refine Real.sSup_le (fun q hq => le_of_forall_lt fun p hpq => ?_)
    (Real.sSup_nonneg fun p hp => (hN hp).1.le)
  obtain ⟨r, hr, hrq⟩ := exists_between (max_lt hpq (hF hq).1)
  exact ((le_max_left p 0).trans_lt hr).trans_le (le_csSup ⟨1 / 2, fun s hs => (hN hs).2.le⟩
    (h q hq r ⟨(le_max_right p 0).trans_lt hr, hrq⟩))

/-- If the random-bond Ising model on the Nishimori line is ordered at `q`, by the cost of its
domain walls or by its magnetisation, then with less noise the bonds in one rectangle tell its left
side from its right side. -/
theorem exists_forall_rectTells {p q : ℝ} (hq : q < 1 / 2) (hp : p ∈ Set.Ioo 0 q)
    (h : ToricCode.IsDomainWallOrdered q ∨
      IsFerromagneticallyOrdered (ToricCode.nishimoriCoupling q) q) :
    ∃ b ≥ 1, ∀ (L : ℕ) [NeZero L], 2 * b + 2 ≤ L → RectTells L p (2 * b) b (1 / 4000) := by
  by_contra! h'
  exact h.elim (not_isDomainWallOrdered hp.1 hp.2 hq h')
    (not_isFerromagneticallyOrdered hp.1 hp.2 hq h')

/-- **Order at smaller noise.** If the random-bond Ising model on the Nishimori line is ordered at
`q`, by the cost of its domain walls or by its magnetisation, then it is ordered in both ways at
every `p < q`. -/
theorem order_of_order {p q : ℝ} (hq : q < 1 / 2) (hp : p ∈ Set.Ioo 0 q)
    (h : ToricCode.IsDomainWallOrdered q ∨
      IsFerromagneticallyOrdered (ToricCode.nishimoriCoupling q) q) :
    ToricCode.IsDomainWallOrdered p ∧
      IsFerromagneticallyOrdered (ToricCode.nishimoriCoupling p) p := by
  obtain ⟨b, hb, h'⟩ := exists_forall_rectTells hq hp h
  have hp' : p < 1 / 2 := hp.2.trans hq
  exact ⟨isNishimoriOrdered_of_rectTells hp.1 (by linarith) hb h',
    isFerromagneticallyOrdered_of_rectTells hp.1 hp' hb h'⟩

/-- **The two critical points agree**: the noise up to which the domain walls order the random-bond
Ising model on the Nishimori line is that up to which it has a magnetisation. -/
theorem ferromagneticCriticalPoint_eq :
    ferromagneticCriticalPoint = ToricCode.nishimoriCriticalPoint :=
  le_antisymm
    (sSup_le_sSup_of_forall_lt (Set.sep_subset _ _) (Set.sep_subset _ _) fun _ hq _ hp =>
      ⟨⟨hp.1, hp.2.trans hq.1.2⟩, (order_of_order hq.1.2 hp (.inr hq.2)).1⟩)
    (sSup_le_sSup_of_forall_lt (Set.sep_subset _ _) (Set.sep_subset _ _) fun _ hq _ hp =>
      ⟨⟨hp.1, hp.2.trans hq.1.2⟩, (order_of_order hq.1.2 hp (.inl hq.2)).2⟩)

end AdditionalLemmas.RandomBond
