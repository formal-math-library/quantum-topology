/-
Unimodular rows over the finite adeles.
-/
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

/-!
# Unimodular rows over the finite adeles

At every prime one of the two entries of a row that generates the unit ideal divides the other.  The
entries of this kind are an idele, and dividing by it makes the row integral.
-/

open IsDedekindDomain

namespace ComplementaryLemmas.GLTwoIwasawa

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Two finite adeles that generate the unit ideal are the multiples by one idele of two integral
adeles that generate the unit ideal of the integral adeles. -/
theorem exists_unit_mul_integral {c d x y : FiniteAdeleRing R K} (h : c * x + d * y = 1) :
    ∃ (a : (FiniteAdeleRing R K)ˣ) (c' d' s t : FiniteAdeleRing R K),
      c = a * c' ∧ d = a * d' ∧ s * d' + t * c' = 1 ∧
        ∀ v : HeightOneSpectrum R, c' v ∈ v.adicCompletionIntegers K ∧
          d' v ∈ v.adicCompletionIntegers K ∧ s v ∈ v.adicCompletionIntegers K ∧
            t v ∈ v.adicCompletionIntegers K := by
  classical
  let P (v : HeightOneSpectrum R) : Prop := Valued.v (d v) ≤ Valued.v (c v)
  let a (v : HeightOneSpectrum R) : v.adicCompletion K := if P v then c v else d v
  let s (v : HeightOneSpectrum R) : v.adicCompletion K := if P v then 0 else 1
  let t (v : HeightOneSpectrum R) : v.adicCompletion K := if P v then 1 else 0
  have hv (v : HeightOneSpectrum R) : c v * x v + d v * y v = 1 :=
    congrArg (fun z : FiniteAdeleRing R K => z v) h
  have hca (v : HeightOneSpectrum R) : Valued.v (c v) ≤ Valued.v (a v) := by
    by_cases hP : P v
    · simp only [a, if_pos hP, le_rfl]
    · simpa only [a, if_neg hP] using (not_le.1 hP).le
  have hda (v : HeightOneSpectrum R) : Valued.v (d v) ≤ Valued.v (a v) := by
    by_cases hP : P v
    · simpa only [a, if_pos hP] using hP
    · simp only [a, if_neg hP, le_rfl]
  have ha0 (v : HeightOneSpectrum R) : a v ≠ 0 := fun h0 => by
    have h1 := hca v
    have h2 := hda v
    rw [h0, map_zero, le_zero_iff, map_eq_zero] at h1 h2
    simpa [h1, h2] using hv v
  have hst (v : HeightOneSpectrum R) : s v * (d v / a v) + t v * (c v / a v) = 1 := by
    by_cases hP : P v
    · simp only [s, t, if_pos hP, zero_mul, one_mul, zero_add]
      rw [show a v = c v from if_pos hP]
      exact div_self fun h0 => ha0 v ((if_pos hP).trans h0)
    · simp only [s, t, if_neg hP, zero_mul, one_mul, add_zero]
      rw [show a v = d v from if_neg hP]
      exact div_self fun h0 => ha0 v ((if_neg hP).trans h0)
  have hc' (v : HeightOneSpectrum R) : c v / a v ∈ v.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_div₀]
    exact div_le_one_of_le₀ (hca v) zero_le
  have hd' (v : HeightOneSpectrum R) : d v / a v ∈ v.adicCompletionIntegers K := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_div₀]
    exact div_le_one_of_le₀ (hda v) zero_le
  have hs (v : HeightOneSpectrum R) : s v ∈ v.adicCompletionIntegers K := by
    by_cases hP : P v
    · simp only [s, if_pos hP, zero_mem]
    · simp only [s, if_neg hP, one_mem]
  have ht (v : HeightOneSpectrum R) : t v ∈ v.adicCompletionIntegers K := by
    by_cases hP : P v
    · simp only [t, if_pos hP, one_mem]
    · simp only [t, if_neg hP, zero_mem]
  have ha : ∀ᶠ v in Filter.cofinite, a v ∈ v.adicCompletionIntegers K := by
    filter_upwards [c.2, d.2] with v h1 h2
    by_cases hP : P v
    · rw [show a v = c v from if_pos hP]
      exact h1
    · rw [show a v = d v from if_neg hP]
      exact h2
  have ha' : ∀ᶠ v in Filter.cofinite, (a v)⁻¹ ∈ v.adicCompletionIntegers K := by
    filter_upwards [x.2, y.2] with v h1 h2
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀]
    refine inv_le_one_of_one_le₀ ?_
    have h3 := congrArg Valued.v (hv v)
    rw [map_one] at h3
    rw [← h3]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_right' h1).trans (hca v)
    · rw [map_mul]
      exact (mul_le_of_le_one_right' h2).trans (hda v)
  refine ⟨⟨⟨a, ha⟩, ⟨fun v => (a v)⁻¹, ha'⟩, ?_, ?_⟩, ⟨fun v => c v / a v, .of_forall hc'⟩,
    ⟨fun v => d v / a v, .of_forall hd'⟩, ⟨s, .of_forall hs⟩, ⟨t, .of_forall ht⟩, ?_, ?_, ?_,
    fun v => ⟨hc' v, hd' v, hs v, ht v⟩⟩
  · exact FiniteAdeleRing.ext _ fun v => mul_inv_cancel₀ (ha0 v)
  · exact FiniteAdeleRing.ext _ fun v => inv_mul_cancel₀ (ha0 v)
  · exact FiniteAdeleRing.ext _ fun v => (mul_div_cancel₀ _ (ha0 v)).symm
  · exact FiniteAdeleRing.ext _ fun v => (mul_div_cancel₀ _ (ha0 v)).symm
  · exact FiniteAdeleRing.ext _ hst

end ComplementaryLemmas.GLTwoIwasawa
