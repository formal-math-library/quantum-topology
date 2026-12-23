/-
The solutions on long necks, modulo symmetry, are the glued approximate solutions.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Normed.Group.Basic

/-!
# The solutions on a long neck modulo symmetry

The equations on a long neck have a symmetry group, so their zeros are only counted in a quotient
`Z n`, and near each approximate solution `i` they are read in a chart `E n i`, a slice, with the
map `π n i` to the quotient.  Let the small zeros of every chart be unique and land in the set
`T n` to be counted (the solutions of one class), let small zeros of different charts stay
different in the quotient, and let, by compactness, every element of `T n` be a small zero of some
chart.  Then for long necks `T n` is in bijection with the approximate solutions, and a weight
which is `σ i` on the small zeros of the `i`-th chart, as a sign is, sums to the sum of the `σ i`.

This is `LongNeck.eventually_exists_zeros` in the presence of symmetries.

## Main results

* `LongNeck.eventually_exists_equiv_charts`: the bijection.
* `LongNeck.eventually_finsum_charts_eq`: the weighted count.
-/

open Filter Set

namespace LongNeck

variable {α ι : Type*} {l : Filter α} {Z : α → Type*} {T : ∀ n, Set (Z n)}
  {E : α → ι → Type*} [∀ n i, SeminormedAddCommGroup (E n i)] {P : ∀ n i, E n i → Prop}
  {π : ∀ n i, E n i → Z n} {ρ : ℝ}

/-- **The solutions on a long neck are in bijection with the approximate solutions**, each being
the image of a small zero of the chart at its approximation. -/
theorem eventually_exists_equiv_charts
    (hzero : ∀ r ∈ Ioc 0 ρ, ∀ᶠ n in l, ∀ i, ∃! y, ‖y‖ ≤ r ∧ P n i y)
    (hmem : ∀ᶠ n in l, ∀ i y, ‖y‖ ≤ ρ → P n i y → π n i y ∈ T n)
    (hsep : ∀ᶠ n in l, ∀ i j y y', ‖y‖ ≤ ρ → P n i y → ‖y'‖ ≤ ρ → P n j y' →
      π n i y = π n j y' → i = j)
    (hclose : ∀ r ∈ Ioc 0 ρ, ∀ᶠ n in l, ∀ z ∈ T n, ∃ i y, ‖y‖ ≤ r ∧ P n i y ∧ π n i y = z)
    {r : ℝ} (hr : r ∈ Ioc 0 ρ) :
    ∀ᶠ n in l, ∃ e : ι ≃ T n, ∀ i, ∃ y, ‖y‖ ≤ r ∧ P n i y ∧ π n i y = (e i : Z n) := by
  filter_upwards [hzero r hr, hmem, hsep, hclose r hr] with n hz hm hs hc
  choose y hy huniq using hz
  have hyρ : ∀ i, ‖y i‖ ≤ ρ := fun i => (hy i).1.trans hr.2
  refine ⟨Equiv.ofBijective (fun i => ⟨π n i (y i), hm i _ (hyρ i) (hy i).2⟩)
    ⟨fun i j h => hs i j _ _ (hyρ i) (hy i).2 (hyρ j) (hy j).2 (congrArg Subtype.val h),
      fun z => ?_⟩, fun i => ⟨y i, (hy i).1, (hy i).2, rfl⟩⟩
  obtain ⟨i, y', hy', hP, hπ⟩ := hc z.1 z.2
  exact ⟨i, Subtype.ext (by simp only; rw [← huniq i y' ⟨hy', hP⟩, hπ])⟩

/-- **The weighted count on a long neck modulo symmetry.** -/
theorem eventually_finsum_charts_eq [Finite ι]
    (hzero : ∀ r ∈ Ioc 0 ρ, ∀ᶠ n in l, ∀ i, ∃! y, ‖y‖ ≤ r ∧ P n i y)
    (hmem : ∀ᶠ n in l, ∀ i y, ‖y‖ ≤ ρ → P n i y → π n i y ∈ T n)
    (hsep : ∀ᶠ n in l, ∀ i j y y', ‖y‖ ≤ ρ → P n i y → ‖y'‖ ≤ ρ → P n j y' →
      π n i y = π n j y' → i = j)
    (hclose : ∀ r ∈ Ioc 0 ρ, ∀ᶠ n in l, ∀ z ∈ T n, ∃ i y, ‖y‖ ≤ r ∧ P n i y ∧ π n i y = z)
    {M : Type*} [AddCommMonoid M] (w : ∀ n, Z n → M) (σ : ι → M) {r : ℝ} (hr : r ∈ Ioc 0 ρ)
    (hw : ∀ᶠ n in l, ∀ i y, ‖y‖ ≤ r → P n i y → w n (π n i y) = σ i) :
    ∀ᶠ n in l, (T n).Finite ∧ ∑ᶠ z : T n, w n z = ∑ᶠ i, σ i := by
  filter_upwards [eventually_exists_equiv_charts hzero hmem hsep hclose hr, hw]
    with n ⟨e, he⟩ hwn
  refine ⟨Set.finite_coe_iff.1 (Finite.of_equiv ι e), ?_⟩
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun i => ?_
  obtain ⟨y, hy, hP, hπ⟩ := he i
  rw [← hπ, hwn i y hy hP]

end LongNeck
