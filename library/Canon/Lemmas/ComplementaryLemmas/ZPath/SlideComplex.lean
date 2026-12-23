/-
Parallel transport across a handle slide is a chain map.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.SlideComplex.Morse
import Canon.Lemmas.ComplementaryLemmas.ZPath.SlideComplex.Paths

/-!
# The Morse complexes at a handle slide

Over the line we look at a family of functions on the plane with the saddles `p` and `q` and two
minima. Over `0` a trajectory runs from `p` to `q`. Parallel transport from `-1` to `1` sends `p` to
`p + q` and all other critical points to themselves. The trajectory from `p` down ends at one
minimum over `-1` and at the other one over `1`, so the boundary operators differ, and parallel
transport is a chain map.

## Main results

* `ComplementaryLemmas.ZPath.SlideComplex.boundary_comp_transport`: parallel transport is a chain map.
* `ComplementaryLemmas.ZPath.SlideComplex.boundary_ne_zero`: the boundary operators are not zero.
* `ComplementaryLemmas.ZPath.SlideComplex.transport_gen`: parallel transport of the critical points.
-/

open Set Bundle Manifold
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.ZPath.SlideComplex

open HandleSlide (Tot h η α)

theorem sq_neg_one : (-1 : ℝ) ^ 2 = 1 := by norm_num

section Sums

variable {σ : ℝ} (hσ : σ ^ 2 = 1)

/-- The critical points of index `k`. -/
theorem mem_critOfIndex {k : ℕ} {x : Tot} :
    x ∈ (morseData hσ).critOfIndex k ↔ ∃ i, codimA i = k ∧ (⟨σ, crit i⟩ : Tot) = x := by
  refine Finset.mem_filter.trans ⟨fun ⟨hx, hk⟩ ↦ ?_, ?_⟩
  · exact ⟨num x.2, (morseIndex_of_mem hx).symm.trans hk, eq_of_mem_critIn hx⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨mem_critIn.2 ⟨i, rfl⟩, morseIndex_fiberRep σ i⟩

/-- A sum over the saddles. -/
theorem sum_saddle (g : Tot → ℤ) :
    ∑ z : (morseData hσ).critOfIndex 1, g z = g ⟨σ, crit 0⟩ + g ⟨σ, crit 1⟩ := by
  classical
  refine Fintype.sum_eq_add (f := fun z : (morseData hσ).critOfIndex 1 ↦ g z)
    ⟨⟨σ, crit 0⟩, (mem_critOfIndex hσ).2 ⟨0, rfl, rfl⟩⟩
    ⟨⟨σ, crit 1⟩, (mem_critOfIndex hσ).2 ⟨1, rfl, rfl⟩⟩ (fun h ↦ ?_) fun z hz ↦ ?_
  · exact zero_ne_one (congrArg (fun z : (morseData hσ).critOfIndex 1 ↦ z.1.2 0) h)
  · obtain ⟨i, hi, h⟩ := (mem_critOfIndex hσ).1 z.2
    match i with
    | 0 => exact absurd (Subtype.ext h).symm hz.1
    | 1 => exact absurd (Subtype.ext h).symm hz.2
    | 2 | 3 => exact absurd hi (by decide)

/-- A sum over the minima. -/
theorem sum_minimum (g : Tot → ℤ) :
    ∑ z : (morseData hσ).critOfIndex 0, g z = g ⟨σ, crit 2⟩ + g ⟨σ, crit 3⟩ := by
  classical
  refine Fintype.sum_eq_add (f := fun z : (morseData hσ).critOfIndex 0 ↦ g z)
    ⟨⟨σ, crit 2⟩, (mem_critOfIndex hσ).2 ⟨2, rfl, rfl⟩⟩
    ⟨⟨σ, crit 3⟩, (mem_critOfIndex hσ).2 ⟨3, rfl, rfl⟩⟩ (fun h ↦ ?_) fun z hz ↦ ?_
  · exact absurd (congrArg (fun z : (morseData hσ).critOfIndex 0 ↦ z.1.2 1) h)
      (show (1 : ℝ) ≠ -1 by norm_num)
  · obtain ⟨i, hi, h⟩ := (mem_critOfIndex hσ).1 z.2
    match i with
    | 0 | 1 => exact absurd hi (by decide)
    | 2 => exact absurd (Subtype.ext h).symm hz.1
    | 3 => exact absurd (Subtype.ext h).symm hz.2

end Sums

/-- A linear map that is given by a matrix. -/
theorem linearCombination_apply_apply {X Y : Type*} [Fintype X] [Finite Y] (a : X → Y → ℤ)
    (v : X →₀ ℤ) (y : Y) :
    Finsupp.linearCombination ℤ (fun x ↦ Finsupp.equivFunOnFinite.symm fun y ↦ a x y) v y =
      ∑ x, v x * a x y := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp), Finsupp.finsetSum_apply]
  rfl

/-- A sum with one summand. -/
theorem sum_single {X : Type*} [Fintype X] (x : X) (g : X → ℤ) :
    ∑ z, Finsupp.single x (1 : ℤ) z * g z = g x := by
  classical
  simp [Finsupp.single_apply]

/-- Parallel transport along `α`. -/
def transport (k : ℕ) :
    (morseData sq_neg_one).Chains k →ₗ[ℤ] (morseData (one_pow 2)).Chains k :=
  (morseData sq_neg_one).parallelTransport 𝓘(ℝ) (morseData (one_pow 2)) h η α
    (HandleSlide.isBaseFlowLine le_rfl (show (-1 : ℝ) < 1 by norm_num) le_rfl) signData
    (isRestrictionAt sq_neg_one) (isRestrictionAt (one_pow 2)) k

/-- The matrices of parallel transport and of the boundary operators commute. -/
theorem sum_count_mul_incidence {x y : Tot} (hx : x ∈ (morseData sq_neg_one).critOfIndex 1)
    (hy : y ∈ (morseData (one_pow 2)).critOfIndex 0) :
    ∑ z : (morseData (one_pow 2)).critOfIndex 1,
      Bundle.ZPath.count 𝓘(ℝ) f ξ h η α signData x z *
        (morseData (one_pow 2)).incidence z y =
    ∑ z : (morseData sq_neg_one).critOfIndex 0, (morseData sq_neg_one).incidence x z *
      Bundle.ZPath.count 𝓘(ℝ) f ξ h η α signData z y := by
  obtain ⟨i, hi, rfl⟩ := (mem_critOfIndex sq_neg_one).1 hx
  obtain ⟨j, hj, rfl⟩ := (mem_critOfIndex (one_pow 2)).1 hy
  refine (sum_saddle (one_pow 2) fun z ↦ Bundle.ZPath.count 𝓘(ℝ) f ξ h η α signData
    ⟨-1, crit i⟩ z * (morseData (one_pow 2)).incidence z ⟨1, crit j⟩).trans (Eq.trans ?_
      (sum_minimum sq_neg_one fun z ↦ (morseData sq_neg_one).incidence ⟨-1, crit i⟩ z *
        Bundle.ZPath.count 𝓘(ℝ) f ξ h η α signData z ⟨1, crit j⟩).symm)
  have h1 : (1 : ℝ) ≠ -1 := by norm_num
  have hi' := (by decide : ∀ i, codimA i = 1 → i = 0 ∨ i = 1) i hi
  have hj' := (by decide : ∀ j, codimA j = 0 → j = 2 ∨ j = 3) j hj
  rw [incidence_p _ hj', incidence_q _ hj', count_eq (i := i) (j := 0) hi,
    count_eq (i := i) (j := 1) hi, count_eq (i := 2) hj.symm, count_eq (i := 3) hj.symm]
  rcases hi' with rfl | rfl
  · rw [incidence_p _ (.inl rfl), incidence_p _ (.inr rfl)]
    rcases hj' with rfl | rfl <;> simp [crit, signs, h1, h1.symm]
  · rw [incidence_q _ (.inl rfl), incidence_q _ (.inr rfl)]
    rcases hj' with rfl | rfl <;> simp [signs]

/-- Parallel transport is a chain map. -/
theorem boundary_comp_transport (k : ℕ) :
    (morseData (one_pow 2)).boundary k ∘ₗ transport (k + 1) =
      transport k ∘ₗ (morseData sq_neg_one).boundary k := by
  refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (Finsupp.ext fun y ↦ ?_)
  obtain ⟨i, hi, -⟩ := (mem_critOfIndex sq_neg_one).1 x.2
  obtain rfl : k = 0 := by
    have : codimA i ≤ 1 := by fin_cases i <;> decide
    omega
  change (morseData (one_pow 2)).boundary 0 (transport 1 (Finsupp.single x 1)) y =
    transport 0 ((morseData sq_neg_one).boundary 0 (Finsupp.single x 1)) y
  simp only [MorseComplexData.boundary, transport, MorseComplexData.parallelTransport,
    linearCombination_apply_apply, sum_single]
  exact sum_count_mul_incidence x.2 y.2

/-- The generator given by a critical point. -/
def pt {σ : ℝ} (hσ : σ ^ 2 = 1) {k : ℕ} (i : Fin 4) (hi : codimA i = k) :
    (morseData hσ).critOfIndex k :=
  ⟨⟨σ, crit i⟩, (mem_critOfIndex hσ).2 ⟨i, hi, rfl⟩⟩

/-- The boundary operators are not zero. -/
theorem boundary_ne_zero {σ : ℝ} (hσ : σ ^ 2 = 1) : (morseData hσ).boundary 0 ≠ 0 := fun h ↦ by
  have h1 := DFunLike.congr_fun
    (LinearMap.congr_fun h ((morseData hσ).gen (pt hσ (k := 1) 1 rfl))) (pt hσ (k := 0) 2 rfl)
  have h2 : (morseData hσ).boundary 0 ((morseData hσ).gen (pt hσ (k := 1) 1 rfl))
      (pt hσ (k := 0) 2 rfl) = (morseData hσ).incidence ⟨σ, crit 1⟩ ⟨σ, crit 2⟩ :=
    (linearCombination_apply_apply _ _ _).trans (sum_single _ _)
  have h3 : signs 1 2 = 0 := (incidence_q hσ (.inl rfl)).symm.trans (h2.symm.trans h1)
  exact absurd h3 (by decide)

/-- Parallel transport sends `p` to `p + q` and all other critical points to themselves. -/
theorem transport_gen {k : ℕ} (i : Fin 4) (hi : codimA i = k) (j : Fin 4) (hj : codimA j = k) :
    transport k ((morseData sq_neg_one).gen (pt sq_neg_one i hi)) (pt (one_pow 2) j hj) =
      if i = j ∨ i = 0 ∧ j = 1 then 1 else 0 :=
  (linearCombination_apply_apply _ _ _).trans
    ((sum_single _ _).trans (count_eq (hi.trans hj.symm)))

end ComplementaryLemmas.ZPath.SlideComplex
