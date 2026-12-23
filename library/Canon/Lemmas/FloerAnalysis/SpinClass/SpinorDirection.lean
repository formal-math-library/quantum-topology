/-
The direction of a fixed spinor.
-/
import Canon.Lemmas.EulerStructure.Vect.DiscDegree

/-!
# The direction of a fixed spinor

A fixed spinor of `-u` projects to zero over the direction of `u` only.
-/

open scoped ContDiff Topology
open Set Filter Metric Function PoleDegree EulerVect ComplexConjugate

noncomputable section

namespace FloerAnalysis.SpinClass

/-- The projection of a fixed spinor of `-u` is zero only over the direction of `u`. -/
theorem exists_pos_smul_of_project_eq_zero {u v : ℝ × ℂ} {t : ℂ × ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (ht : IsSpinor (-u) t) (ht0 : t ≠ 0) (h : project v t = 0) : ∃ c : ℝ, 0 < c ∧ v = c • u := by
  have hlv : len (-v) = len v := by simp [len]
  have h1 : ((len v + v.1 : ℝ) : ℂ) * t.1 + conj v.2 * t.2 = 0 := congrArg Prod.fst h
  have h2 : v.2 * t.1 + ((len v - v.1 : ℝ) : ℂ) * t.2 = 0 := congrArg Prod.snd h
  have hs : IsSpinor (-v) t := by
    refine ⟨?_, ?_⟩ <;> rw [hlv] <;> simp only [Prod.fst_neg, Prod.snd_neg, map_neg] <;>
      push_cast at h1 h2 ⊢
    · linear_combination -h1
    · linear_combination -h2
  have hN := normSq_add_pos ht0
  have a := spinorRotation_north hs
  have b := spinorRotation_north ht
  have hlu := len_pos (neg_ne_zero.2 hu)
  have hlv' := len_pos (neg_ne_zero.2 hv)
  refine ⟨len (-v) / len (-u), div_pos hlv' hlu, neg_injective ?_⟩
  rw [← smul_neg]
  refine smul_right_injective (ℝ × ℂ) hN.ne' ?_
  show _ • -v = _ • (_ • -u)
  rw [← a, smul_comm _ (len (-v) / len (-u)) (-u), ← b, smul_smul, div_mul_cancel₀ _ hlu.ne']

end FloerAnalysis.SpinClass
