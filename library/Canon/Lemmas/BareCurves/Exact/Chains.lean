/-
Chains of links between the points of a compact space.
-/
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Chains of links

Two points of a compact space are linked if a continuous function of them is positive, and in the
next step if they are linked to the same point.  In a compact set where the points are linked to
themselves this ends after finitely many steps, and the links are bounded from below.

## Main result

* `BareCurves.Sheets.exists_forall_eq_zero_or_le`
-/

open Filter MeasureTheory Set Topology

noncomputable section

namespace BareCurves.Sheets

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
  {μ : Measure S} [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] {K : ℕ → S → S → ℝ}

/-- **Links.** For large `n` the points of the compact set `C` that are linked at all are linked by
`K (n + 1)`, and the relation is transitive. -/
theorem exists_forall_eq_zero_or_le (hc : ∀ n, Continuous fun x : S × S => K n x.1 x.2)
    (h0 : ∀ p z, 0 ≤ K 0 p z) (hK : ∀ n p z, K (n + 1) p z = ∫ y, K n p y * K n z y ∂μ)
    {C : Set S} (hC : IsCompact C) (hC0 : ∀ p ∈ C, 0 < K 0 p p) :
    ∃ n, ∃ c > 0, (∀ p ∈ C, K (n + 1) p p ≠ 0) ∧
      (∀ p ∈ C, ∀ z ∈ C, K (n + 1) p z = 0 ∨ c ≤ K (n + 1) p z) ∧ ∀ p ∈ C, ∀ z ∈ C, ∀ x ∈ C,
        K (n + 1) p z ≠ 0 → K (n + 1) x z ≠ 0 → K (n + 1) p x ≠ 0 := by
  have hn (n : ℕ) (p z : S) : 0 ≤ K n p z := by
    induction n generalizing p z with
    | zero => exact h0 p z
    | succ n ih =>
      rw [hK]
      exact integral_nonneg fun y => mul_nonneg (ih _ _) (ih _ _)
  have hs (n : ℕ) (p z : S) : K (n + 1) p z = K (n + 1) z p := by
    simp only [hK, mul_comm]
  -- two links in a row
  have h1 {n : ℕ} {p z y : S} (h : 0 < K n p y) (h' : 0 < K n z y) : 0 < K (n + 1) p z := by
    rw [hK]
    have h2 : Continuous fun y => K n p y * K n z y :=
      ((hc n).comp (.prodMk_right p)).mul ((hc n).comp (.prodMk_right z))
    exact h2.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _)
      (fun y => mul_nonneg (hn _ _ _) (hn _ _ _)) (mul_pos h h').ne'
  have h2 (n : ℕ) {p : S} (hp : p ∈ C) : 0 < K n p p := by
    induction n with
    | zero => exact hC0 p hp
    | succ n ih => exact h1 ih ih
  have h4 {n m : ℕ} (hnm : n ≤ m) {p z : S} (hz : z ∈ C) (h : 0 < K n p z) : 0 < K m p z := by
    induction m, hnm using Nat.le_induction with
    | base => exact h
    | succ m _ ih => exact h1 ih (h2 m hz)
  let U (n : ℕ) : Set (S × S) := {x | 0 < K (n + 1) x.1 x.2}
  have hU (n : ℕ) : IsOpen (U n) := isOpen_lt continuous_const (hc _)
  have hU' {n m : ℕ} (hnm : n ≤ m) {x : S × S} (hx : x ∈ C ×ˢ C) (h : x ∈ U n) : x ∈ U m :=
    h4 (Nat.succ_le_succ hnm) hx.2 h
  -- the pairs of linked points are a compact set
  have hD : IsCompact ((C ×ˢ C) ∩ ⋃ n, U n) := by
    have h5 : (C ×ˢ C) ∩ ⋃ n, U n = (C ×ˢ C) ∩ closure ((C ×ˢ C) ∩ ⋃ n, U n) := by
      refine subset_antisymm (fun x hx => ⟨hx.1, subset_closure hx⟩) fun x hx => ⟨hx.1, ?_⟩
      obtain ⟨y, ⟨h5, h6⟩, hy, hyU⟩ := mem_closure_iff.1 hx.2
        {y | 0 < K 1 x.1 y.1 ∧ 0 < K 1 x.2 y.2} ((isOpen_lt continuous_const ((hc 1).comp
          (by fun_prop : Continuous fun y : S × S => (x.1, y.1)))).inter
            (isOpen_lt continuous_const ((hc 1).comp
              (by fun_prop : Continuous fun y : S × S => (x.2, y.2)))))
        ⟨h2 1 hx.1.1, h2 1 hx.1.2⟩
      obtain ⟨n, hn⟩ := mem_iUnion.1 hyU
      refine mem_iUnion.2 ⟨n + 2, h1 (y := y.2) (h1 (y := y.1) (h4 (by omega) hy.1 h5) ?_)
        (h4 (by omega) hy.2 h6)⟩
      rw [hs]
      exact hn
    rw [h5]
    exact (hC.prod hC).inter_right isClosed_closure
  obtain ⟨T, hT⟩ := hD.elim_finite_subcover U hU inter_subset_right
  obtain ⟨n, hn'⟩ : ∃ n, ∀ x ∈ C ×ˢ C, x ∈ ⋃ n, U n → x ∈ U n := by
    refine ⟨T.sup id, fun x hx h => ?_⟩
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 (hT ⟨hx, h⟩)
    exact hU' (Finset.le_sup (f := id) hk) hx hxk
  obtain ⟨c, hc0, hcn⟩ : ∃ c > 0, ∀ x ∈ (C ×ˢ C) ∩ ⋃ n, U n, c ≤ K (n + 1) x.1 x.2 := by
    rcases ((C ×ˢ C) ∩ ⋃ n, U n).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨x, hx, hmin⟩ := hD.exists_isMinOn h (hc (n + 1)).continuousOn
      exact ⟨_, hn' x hx.1 hx.2, fun y hy => hmin hy⟩
  have h5 {p z : S} (h : K (n + 1) p z ≠ 0) : 0 < K (n + 1) p z := (hn _ _ _).lt_of_ne' h
  refine ⟨n, c, hc0, fun p hp => (h2 _ hp).ne', fun p hp z hz => ?_,
    fun p hp z hz x hx h6 h7 => ?_⟩
  · by_cases h : K (n + 1) p z = 0
    · exact .inl h
    · exact .inr (hcn (p, z) ⟨⟨hp, hz⟩, mem_iUnion.2 ⟨n, h5 h⟩⟩)
  · exact (hn' (p, x) ⟨hp, hx⟩ (mem_iUnion.2 ⟨n + 1, h1 (h5 h6) (h5 h7)⟩)).ne'

end BareCurves.Sheets
