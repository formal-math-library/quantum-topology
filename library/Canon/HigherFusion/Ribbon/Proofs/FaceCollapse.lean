import Canon.Bridge.Proofs.HigherBord.Comparison.Retraction
import Mathlib.Topology.UnitInterval

/-!
# Collapsing neighbourhoods of face hyperplanes

Near the union of some face hyperplanes an extended simplex deforms onto it, fixing it: the
coordinates opposite to the faces move towards zero by the least of their absolute values, kept
small, and are rescaled to add up to one.

## Main results

* `HigherBord.ExtSimplex.exists_faceCollapse`
-/

open Set
open scoped unitInterval

namespace HigherBord.ExtSimplex

variable {l : ℕ}

/-- The number `x` moved towards zero by `m`, not past it. -/
def towardsZero (x m : ℝ) : ℝ :=
  x - max (-m) (min x m)

/-- An extended simplex deforms, fixing some face hyperplanes, to a map which carries an open set
around them into them. -/
theorem exists_faceCollapse (F : Finset (Fin (l + 1))) :
    ∃ (r : C(ExtSimplex l × I, ExtSimplex l)) (U : Set (ExtSimplex l)), IsOpen U ∧
      (∀ j ∈ F, ∀ s : ExtSimplex l, s.1 j = 0 → s ∈ U) ∧ (∀ s, r (s, 0) = s) ∧
      (∀ j ∈ F, ∀ (s : ExtSimplex l) (t : I), s.1 j = 0 → r (s, t) = s) ∧
      ∀ s ∈ U, ∃ j ∈ F, (r (s, 1)).1 j = 0 := by
  classical
  set b : ℝ := (4 * ((l : ℝ) + 1))⁻¹
  have hb : 0 < b := by positivity
  let μ : ExtSimplex l → ℝ := fun s ↦
    (Finset.insertNone F).inf' ⟨none, Finset.none_mem_insertNone⟩
      fun o ↦ o.elim b fun j ↦ |s.1 j|
  have hμc : Continuous μ := continuous_iff_continuousAt.2 fun s ↦
    ContinuousAt.finset_inf'_apply
      (f := fun (o : Option (Fin (l + 1))) (s : ExtSimplex l) ↦ o.elim b fun j ↦ |s.1 j|) _
      fun o _ ↦ by
        cases o with
        | none => exact continuousAt_const
        | some j =>
          exact ((continuous_apply j).comp continuous_subtype_val).abs.continuousAt
  have hμ0 : ∀ s, 0 ≤ μ s := fun s ↦ Finset.le_inf' _ _ fun o _ ↦ by
    cases o with
    | none => exact hb.le
    | some j => exact abs_nonneg _
  have hμb : ∀ s, μ s ≤ b := fun s ↦
    Finset.inf'_le (f := fun o : Option (Fin (l + 1)) ↦ o.elim b fun j ↦ |s.1 j|)
      Finset.none_mem_insertNone
  have hμj : ∀ s, ∀ j ∈ F, μ s ≤ |s.1 j| := fun s j hj ↦
    Finset.inf'_le (f := fun o : Option (Fin (l + 1)) ↦ o.elim b fun j ↦ |s.1 j|)
      (Finset.some_mem_insertNone.2 hj)
  let y : ExtSimplex l × I → Fin (l + 1) → ℝ := fun q i ↦
    if i ∈ F then towardsZero (q.1.1 i) (q.2 * μ q.1) else q.1.1 i
  have hyc : Continuous y := continuous_pi fun i ↦ by
    have hx : Continuous fun q : ExtSimplex l × I ↦ q.1.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    have hm : Continuous fun q : ExtSimplex l × I ↦ (q.2 : ℝ) * μ q.1 :=
      (continuous_subtype_val.comp continuous_snd).mul (hμc.comp continuous_fst)
    by_cases hi : i ∈ F
    · simp only [y, if_pos hi]
      exact hx.sub (hm.neg.max (hx.min hm))
    · simpa only [y, if_neg hi] using hx
  have hnear : ∀ q i, q.1.1 i - b ≤ y q i := fun q i ↦ by
    by_cases hi : i ∈ F
    · simp only [y, if_pos hi, towardsZero]
      have h₁ : (q.2 : ℝ) * μ q.1 ≤ b :=
        (mul_le_of_le_one_left (hμ0 _) q.2.2.2).trans (hμb _)
      have h₂ : max (-((q.2 : ℝ) * μ q.1)) (min (q.1.1 i) ((q.2 : ℝ) * μ q.1)) ≤ b :=
        max_le (by nlinarith [hμ0 q.1, q.2.2.1]) ((min_le_right _ _).trans h₁)
      linarith
    · simp only [y, if_neg hi]
      linarith
  have hsum : ∀ q, 0 < ∑ i, y q i := fun q ↦ by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hnear q i
    rw [Finset.sum_sub_distrib, q.1.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    have : ((l + 1 : ℕ) : ℝ) * b = 1 / 4 := by
      simp only [b, Nat.cast_add, Nat.cast_one]
      field_simp
    linarith
  let r : C(ExtSimplex l × I, ExtSimplex l) :=
    ⟨fun q ↦ ⟨fun i ↦ y q i / ∑ j, y q j, by
        rw [← Finset.sum_div, div_self (hsum q).ne']⟩,
      Continuous.subtype_mk (show Continuous fun q i ↦ y q i / ∑ j, y q j from
        continuous_pi fun i ↦ ((continuous_apply i).comp hyc).div
          (continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp hyc)
          fun q ↦ (hsum q).ne') fun q ↦ by rw [← Finset.sum_div, div_self (hsum q).ne']⟩
  have hfix : ∀ q : ExtSimplex l × I, (q.2 : ℝ) * μ q.1 = 0 → r q = q.1 := fun q hq ↦ by
    have hy : y q = q.1.1 := funext fun i ↦ by
      by_cases hi : i ∈ F
      · simp only [y, if_pos hi, towardsZero, hq, neg_zero]
        rcases le_total (q.1.1 i) 0 with h | h
        · rw [min_eq_left h, max_eq_left h, sub_zero]
        · rw [min_eq_right h, max_self, sub_zero]
      · simp only [y, if_neg hi]
    exact ext (funext fun i ↦ by
      change y q i / ∑ j, y q j = _
      rw [hy, q.1.2, div_one])
  refine ⟨r, {s | μ s < b}, isOpen_lt hμc continuous_const,
    fun j hj s hs ↦ ((hμj s j hj).trans_eq (by rw [hs, abs_zero])).trans_lt hb,
    fun s ↦ hfix (s, 0) (by simp), fun j hj s t hs ↦ hfix (s, t) ?_, fun s hs ↦ ?_⟩
  · have : μ s = 0 := le_antisymm ((hμj s j hj).trans_eq (by rw [hs, abs_zero])) (hμ0 s)
    simp [this]
  · obtain ⟨o, ho, he⟩ := Finset.exists_mem_eq_inf' (⟨none, Finset.none_mem_insertNone⟩ :
      (Finset.insertNone F).Nonempty) fun o : Option (Fin (l + 1)) ↦ o.elim b fun j ↦ |s.1 j|
    cases o with
    | none => exact absurd (lt_of_eq_of_lt (show b = μ s from he.symm) hs) (lt_irrefl b)
    | some j =>
      refine ⟨j, Finset.some_mem_insertNone.1 ho, ?_⟩
      have hy : y (s, 1) j = 0 := by
        simp only [y, if_pos (Finset.some_mem_insertNone.1 ho), towardsZero,
          show μ s = |s.1 j| from he, Set.Icc.coe_one, one_mul]
        rcases le_total (s.1 j) 0 with h | h
        · rw [abs_of_nonpos h, neg_neg, min_eq_left (by linarith), max_self, sub_self]
        · rw [abs_of_nonneg h, min_self, max_eq_right (by linarith), sub_self]
      change y (s, 1) j / _ = 0
      rw [hy, zero_div]

end HigherBord.ExtSimplex
