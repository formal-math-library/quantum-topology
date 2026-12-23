/-
Uniform inverses of normal forms spliced from moved pieces, bordered by the moved borders.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingCuts
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GluingPatch

/-!
# Splicing bordered normal forms

Finitely many bordered operators with bounded inverses are moved to centres on the line.  If a
pair of coefficients agrees with each moved pair where a cut-off of small slope does not vanish,
the cut-offs are one near their centre and zero near the others, then its operator with all the
moved borders is invertible, with a bound independent of the centres.

## Main results

* `FloerAnalysis.Orientation.exists_inverse_spliced_bordered`: the inverse and its bound.
-/

open Set Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace FloerAnalysis.Orientation

open GLUA (IsCutoff)

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The window of a form moved with the section by `x`. -/
theorem form_congr_moved {n : ℕ} {ℓ ℓ' : Fin n → TR.StripSections d p →L[ℝ] ℝ} {ρ x : ℝ}
    (hwin : ∀ j, ∀ v w : TR.StripSections d p,
      (∀ q ∈ HeegaardFloer.strip, |q.2| ≤ ρ → CR.rep v q = CR.rep w q) → ℓ j v = ℓ j w)
    (hℓ : ∀ j v, ℓ' j (moveSection x v) = ℓ j v) (j : Fin n) {v w : TR.StripSections d p}
    (h : ∀ q ∈ HeegaardFloer.strip, |q.2 - x| ≤ ρ → CR.rep v q = CR.rep w q) :
    ℓ' j v = ℓ' j w := by
  have hid : ∀ u : TR.StripSections d p, moveSection x (moveSection (-x) u) = u := fun u => by
    simpa using moveSection_neg_moveSection (-x) u
  rw [← hid v, ← hid w, hℓ, hℓ]
  refine hwin j _ _ fun q hq hqρ => ?_
  rw [rep_moveSection _ v hq, rep_moveSection _ w hq]
  exact h _ ⟨hq.1, mem_univ _⟩ (by simpa using hqρ)

/-- **The spliced inverse.** -/
theorem exists_inverse_spliced_bordered [CompleteSpace (TR.StripSections d p)] {ι : Type*} [Fintype ι] [DecidableEq ι] {m n : ι → ℕ}
    {μ ν : ℕ} {pos : ∀ i, Fin (m i) → Fin μ} {posn : ∀ i, Fin (n i) → Fin ν}
    (hm : Function.Bijective fun z : Σ i, Fin (m i) => pos z.1 z.2)
    (hn : Function.Bijective fun z : Σ i, Fin (n i) => posn z.1 z.2)
    {A B : ι → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ∀ i, ContinuousOn (A i) HeegaardFloer.strip)
    (hB : ∀ i, ContinuousOn (B i) HeegaardFloer.strip)
    (hb : ∀ i, ∃ C, ∀ q ∈ HeegaardFloer.strip, ‖A i q‖ ≤ C ∧ ‖B i q‖ ≤ C)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ i, ∀ q ∈ HeegaardFloer.strip, ‖A i q‖ ≤ Λ)
    {e : ∀ i, Fin (m i) → StripLp d p} {ℓ : ∀ i, Fin (n i) → TR.StripSections d p →L[ℝ] ℝ}
    {M : ∀ i, Matrix (Fin (n i)) (Fin (m i)) ℝ} {ρ : ℝ}
    (hwin : ∀ i j, ∀ v w : TR.StripSections d p,
      (∀ q ∈ HeegaardFloer.strip, |q.2| ≤ ρ → CR.rep v q = CR.rep w q) → ℓ i j v = ℓ i j w)
    (a : ∀ i, (TR.StripSections d p × (Fin (m i) → ℝ)) ≃L[ℝ] StripLp d p × (Fin (n i) → ℝ))
    (ha : ∀ i z, a i z =
      bordered (fieldMap (p := p) (A i) (B i)) (e i) (ℓ i) (M i) z)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (haM : ∀ i, ‖((a i).symm : StripLp d p × (Fin (n i) → ℝ) →L[ℝ]
      TR.StripSections d p × (Fin (m i) → ℝ))‖ ≤ M₀)
    {x : ι → ℝ} {FA FB : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hFA : ContinuousOn FA HeegaardFloer.strip) (hFB : ContinuousOn FB HeegaardFloer.strip)
    (hFb : ∃ C, ∀ q ∈ HeegaardFloer.strip, ‖FA q‖ ≤ C ∧ ‖FB q‖ ≤ C)
    (hFΛ : ∀ q ∈ HeegaardFloer.strip, ‖FA q‖ ≤ Λ)
    {eG : Fin μ → StripLp d p} {ℓG : Fin ν → TR.StripSections d p →L[ℝ] ℝ}
    {MG : Matrix (Fin ν) (Fin μ) ℝ}
    (he : ∀ i j, eG (pos i j) = moveTarget (x i) (e i j))
    (hℓ : ∀ i j v, ℓG (posn i j) (moveSection (x i) v) = ℓ i j v)
    (hMG : ∀ i j l, MG (posn i j) (pos i l) = M i j l)
    (hMG0 : ∀ i k j l, i ≠ k → MG (posn i j) (pos k l) = 0)
    {χ φ : ι → ℝ → ℝ} (hχ : ∀ i, IsCutoff (χ i)) (hφ : ∀ i, IsCutoff (φ i))
    (hsum : ∀ t, ∑ i, χ i t * φ i t = 1) (hsupp : ∀ i t, χ i t = 0 → φ i t = 0)
    {η δ r : ℝ} (hη : η ≤ 1) (hδ : 0 ≤ δ) (hη0 : 0 ≤ η)
    (hslope : ∀ i t, |deriv (χ i) t| ≤ η ∧ |deriv (φ i) t| ≤ η)
    (hagree : ∀ i, ∀ q ∈ HeegaardFloer.strip, χ i q.2 ≠ 0 →
      FA q = A i (q.1, q.2 - x i) ∧ FB q = B i (q.1, q.2 - x i))
    (hnear : ∀ i t, |t - x i| ≤ max r ρ →
      χ i t = 1 ∧ φ i t = 1 ∧ ∀ k, k ≠ i → χ k t = 0)
    (htail : ∀ i j (y : ℝ) {ψ : ℝ → ℝ} (hψ : IsCutoff ψ),
      ((∀ t, |t - y| ≤ r → ψ t = 0) → ‖cutTarget hψ (moveTarget y (e i j))‖ ≤ δ) ∧
      ((∀ t, |t - y| ≤ r → ψ t = 1) →
        ‖cutTarget hψ (moveTarget y (e i j)) - moveTarget y (e i j)‖ ≤ δ))
    (hsmall : Fintype.card ι * 2 * M₀ * (η * Λ + μ * δ) ≤ 1 / 2) :
    ∃ E : (TR.StripSections d p × (Fin μ → ℝ)) ≃L[ℝ] StripLp d p × (Fin ν → ℝ),
      (∀ z, E z = bordered (fieldMap (p := p) FA FB) eG ℓG MG z) ∧
      ‖(E.symm : StripLp d p × (Fin ν → ℝ) →L[ℝ]
        TR.StripSections d p × (Fin μ → ℝ))‖ ≤ 2 * Fintype.card ι * 2 * 2 * M₀ ∧
      ∀ i z, ‖E (cutSection (hχ i) (moveSection (x i) z.1), blockInclusion hm i z.2) -
        (cutTarget (hχ i) (moveTarget (x i) (a i z).1), blockInclusion hn i (a i z).2)‖ ≤
          (η * Λ + μ * δ) * ‖z‖ := by
  have hm' : ∀ i, MapsTo (fun q : ℝ × ℝ => (q.1, q.2 - x i)) HeegaardFloer.strip
      HeegaardFloer.strip := fun i q hq => ⟨hq.1, mem_univ _⟩
  have hA' : ∀ i, ContinuousOn (fun q : ℝ × ℝ => A i (q.1, q.2 - x i)) HeegaardFloer.strip :=
    fun i => (hA i).comp (by fun_prop) (hm' i)
  have hB' : ∀ i, ContinuousOn (fun q : ℝ × ℝ => B i (q.1, q.2 - x i)) HeegaardFloer.strip :=
    fun i => (hB i).comp (by fun_prop) (hm' i)
  have hb' : ∀ i, ∃ C, ∀ q ∈ HeegaardFloer.strip,
      ‖A i (q.1, q.2 - x i)‖ ≤ C ∧ ‖B i (q.1, q.2 - x i)‖ ≤ C := fun i =>
    (hb i).imp fun C hC q hq => hC _ (hm' i hq)
  have hz : ∀ i k t, i ≠ k → |t - x k| ≤ max r ρ → χ i t = 0 ∧ φ i t = 0 := fun i k t hik ht =>
    ⟨(hnear k t ht).2.2 i hik, hsupp i t ((hnear k t ht).2.2 i hik)⟩
  have hform : ∀ i j {v w : TR.StripSections d p},
      (∀ q ∈ HeegaardFloer.strip, |q.2 - x i| ≤ max r ρ → CR.rep v q = CR.rep w q) →
      ℓG (posn i j) v = ℓG (posn i j) w := fun i j v w h =>
    form_congr_moved (hwin i) (hℓ i) j fun q hq hqx => h q hq (hqx.trans (le_max_right r ρ))
  exact exists_inverse_bordered_patching_moved hm hn
    (fun i => moveSection (x i)) (fun i => moveTarget (x i))
    (L := fieldMap (p := p) FA FB)
    (L' := fun i => fieldMap (p := p) (fun q => A i (q.1, q.2 - x i))
      fun q => B i (q.1, q.2 - x i))
    (fun i v => linOperator_moveSection (hA i) (hB i) (hb i) (x i) v) he hℓ hMG hMG0 a ha
    (fun i => cutSection (hχ i)) (fun i => cutSection (hφ i))
    (fun i => cutTarget (hχ i)) (fun i => cutTarget (hφ i)) (c := 2) (η := η * Λ) (δ := δ)
    one_le_two hM₀ (mul_nonneg hη0 hΛ0) hδ (sum_cutSection hχ hφ hsum) (sum_cutTarget hχ hφ hsum) haM
    (fun i => (norm_cutSection_le (hχ i) fun t => (hslope i t).1).trans (by linarith))
    (fun i => (norm_cutTarget_le (hφ i)).trans one_le_two)
    (fun i w => norm_linOperator_cutSection_sub_le hFA hFB hFb (hA' i) (hB' i) (hb' i) (hχ i)
      (fun t => (hslope i t).1) hFΛ (hagree i) w)
    (fun i w => by
      rw [norm_sub_rev]
      exact norm_linOperator_cutSection_sub_le (hA' i) (hB' i) (hb' i) hFA hFB hFb (hφ i)
        (fun t => (hslope i t).2) (fun q hq => hΛ i _ (hm' i hq))
        (fun q hq h => (hagree i q hq fun h0 => h (hsupp i _ h0)).imp Eq.symm Eq.symm) w)
    (fun i j => (htail i j (x i) (hχ i)).2 fun t ht =>
      (hnear i t (ht.trans (le_max_left r ρ))).1)
    (fun i j => (htail i j (x i) (hφ i)).2 fun t ht =>
      (hnear i t (ht.trans (le_max_left r ρ))).2.1)
    (fun i k j hik => (htail k j (x k) (hφ i)).1 fun t ht =>
      (hz i k t hik (ht.trans (le_max_left r ρ))).2)
    (fun i j w => hform i j fun q hq hqx => by
      rw [rep_cutSection _ _ hq, (hnear i _ hqx).1, one_smul])
    (fun i k j w hik => (hform k j (w := 0) fun q hq hqx => by
      rw [rep_cutSection _ _ hq, (hz i k _ hik hqx).1, zero_smul, map_zero]
      rfl).trans (map_zero _))
    (fun i j w => hform i j fun q hq hqx => by
      rw [rep_cutSection _ _ hq, (hnear i _ hqx).2.1, one_smul])
    hsmall

end FloerAnalysis.Orientation
