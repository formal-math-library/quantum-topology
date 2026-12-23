/-
The integral along a seam with one field that meets a form alone.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.ContractionFront
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeamExponent.SlotTerm

/-!
# A form passes from one piece to the other

In the Gaussian integral over the fields on a seam a field `𝔹` that is only integrated against a
form `χ` can be integrated out.  What remains is the integral with `χ` as a field `𝔸` among the
outer variables of the other piece.

## Main results

* `BVBFV.IsFieldIntegral.slot`: the field is integrated out.
-/

open Set
open scoped Manifold ContDiff
open FieldTheoryResults.BVBFV
open QuantisationTheory.BVBFV (signParity coeff_koszulSign_mul_stateRing sum_ite_succAbove
  isSeamMap_seam₂ MovesToFront)

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {M₁ M₂ M : PolarisedManifold n} {G : BoundaryGluing M₂ M₁ M}
  {ι ρ₁ ρ₂ : Type} {deg₁ : ρ₁ → ℕ} {deg₂ : ρ₂ → ℕ}

/-- The sum of terms in which one more field has a fixed component and brings a power of `ħ`. -/
theorem termSum_slot [Fintype ι] [DecidableEq ι] {t t' : ∀ k, (Fin k → ι) → ℕ → ℤ → ℕ → ℤ → ℂ}
    {K m : ℕ} (ht : ∀ k i, ∀ K₂ ≤ K, ∀ e₂ : ℤ, m < k ∨ m < |e₂| → ∀ K₁ e₁, t k i K₂ e₂ K₁ e₁ = 0)
    (i₀ : ι) (z : ℂ) (h0 : ∀ i K₂ e₂ K₁ e₁, t' 0 i K₂ e₂ K₁ e₁ = 0)
    (hs : ∀ k (i : Fin (k + 1) → ι) K₂ e₂ K₁ e₁, t' (k + 1) i K₂ e₂ K₁ e₁ = ∑ r, if i r = i₀ then
      z * t k (fun j => i (r.succAbove j)) K₂ (e₂ + 1) K₁ e₁ else 0) (e : ℤ) :
    termSum t' K e (m + 1) = Complex.I * z * termSum t K e m := by
  have hin : ∀ k (i : Fin k → ι), ∑ K₂ ∈ Finset.range (K + 1),
      ∑ e₂ ∈ Finset.Icc (-(m + 1 : ℕ) : ℤ) (m + 1 : ℕ), z * t k i K₂ (e₂ + 1) (K - K₂)
        (e - e₂ - (k + 1 : ℕ)) = z * ∑ K₂ ∈ Finset.range (K + 1), ∑ e₂ ∈ Finset.Icc (-m : ℤ) m,
          t k i K₂ e₂ (K - K₂) (e - e₂ - k) := by
    intro k i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K₂ hK => ?_
    rw [← Finset.mul_sum]
    refine congrArg (z * ·) ?_
    have hsh : ∑ e₂ ∈ Finset.Icc (-(m + 1 : ℕ) : ℤ) (m + 1 : ℕ), t k i K₂ (e₂ + 1) (K - K₂)
        (e - e₂ - (k + 1 : ℕ)) = ∑ e₂ ∈ Finset.Icc (-m : ℤ) (m + 2), t k i K₂ e₂ (K - K₂)
          (e - e₂ - k) := by
      refine Finset.sum_nbij' (· + 1) (· - 1) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_Icc] at hx ⊢
        push_cast at hx
        omega
      · intro x hx
        rw [Finset.mem_Icc] at hx ⊢
        push_cast
        omega
      · exact fun x _ => add_sub_cancel_right x 1
      · exact fun x _ => sub_add_cancel x 1
      · exact fun x _ => congrArg (t k i K₂ (x + 1) (K - K₂)) (by push_cast; ring)
    rw [hsh]
    refine Eq.symm (Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega)) fun e₂ _ he₂ =>
      ht k i K₂ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hK)) e₂ (Or.inr ?_) _ _)
    rw [Finset.mem_Icc, ← abs_le] at he₂
    exact not_le.1 he₂
  rw [termSum, Finset.sum_range_succ', termSum]
  simp only [h0, Finset.sum_const_zero, mul_zero, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let g : (Fin k → ι) → ℂ := fun i => ∑ K₂ ∈ Finset.range (K + 1),
    ∑ e₂ ∈ Finset.Icc (-m : ℤ) m, t k i K₂ e₂ (K - K₂) (e - e₂ - k)
  have hg : ∀ i : Fin (k + 1) → ι, ∑ K₂ ∈ Finset.range (K + 1),
      ∑ e₂ ∈ Finset.Icc (-(m + 1 : ℕ) : ℤ) (m + 1 : ℕ), t' (k + 1) i K₂ e₂ (K - K₂)
        (e - e₂ - (k + 1 : ℕ)) = ∑ r, if i r =
          i₀ then z * g (fun j => i (r.succAbove j)) else 0 := by
    intro i
    simp only [hs]
    refine (Finset.sum_congr rfl fun K₂ _ => Finset.sum_comm).trans <| Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun r _ => ?_
    split_ifs
    · exact hin k _
    · simp
  rw [Finset.sum_congr rfl fun i _ => hg i, sum_ite_succAbove k i₀ fun i => z * g i, nsmul_eq_mul,
    ← Finset.mul_sum, Nat.factorial_succ, pow_succ]
  have h1 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  have h2 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  push_cast
  field_simp
  rfl

/-- **A field on the seam that meets a form alone is integrated out**: the form becomes a field of
the other piece. -/
theorem IsFieldIntegral.slot [Fintype ι] [DecidableEq ι] (hn : n ≠ 0)
    {gd₂ : GaugeData n M₂.M M₂.N} {gd₁ : GaugeData n M₁.M M₁.N}
    (hincl₂ : gd₂.incl = M₂.incl) (heta₂ : IsSmoothOnTwoPoints M₂ gd₂.eta)
    (hincl₁ : gd₁.incl = M₁.incl) (heta₁ : IsSmoothOnTwoPoints M₁ gd₁.eta)
    {Ψ₂ : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point → StateRing}
    {Ψ₁ : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point → StateRing}
    {a : List (compositeSpace n M₂.N ι ρ₂ M₂.aPart deg₂).Point}
    {c : List (compositeSpace n M₁.N ι ρ₁ M₁.aPart deg₁).Point} (hmove : MovesToFront Ψ₁)
    {p : ℕ} (hp : p ≤ n) (α : formsOn M₁ (range G.seam₂) p) (i₀ : ι) {d : ℤ} {w : StateRing}
    (h₂ : ∀ k (i : Fin k → ι) K, IsSingleExpansion gd₂ (range G.seam₁)
      (fieldCoeff (fieldSeries false Ψ₂ a) i K))
    (h₁ : ∀ k (i : Fin k → ι) K, IsSingleExpansion gd₁ (range G.seam₂)
      (fieldCoeff (fieldSeries true Ψ₁ c) i K))
    (h₁' : ∀ k (i : Fin k → ι) K, IsSingleExpansion gd₁ (range G.seam₂)
      (fieldCoeff (fieldSeries true Ψ₁ (seamField G deg₁ i₀ α :: c)) i K))
    (h : IsFieldIntegral G (fieldSeries false Ψ₂ a)
      (fieldSeries true Ψ₁ (seamField G deg₁ i₀ α :: c)) d w) :
    IsFieldIntegral G (slotSeries i₀ (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ α.1)
        (fieldSeries false Ψ₂ a)) (fieldSeries true Ψ₁ c) (1 - p + d)
      (koszulSign StateRing (1 - p) d * w) := by
  classical
  obtain ⟨t, ht, hw⟩ := h
  set σ := signParity ((1 - p) * d)
  let t' : ∀ k, (Fin k → ι) → ℕ → ℤ → ℕ → ℤ → ℂ
    | 0, _, _, _, _, _ => 0
    | k + 1, i, K₂, e₂, K₁, e₁ => ∑ r, if i r = i₀ then
        -(σ * Complex.I * t k (fun j => i (r.succAbove j)) K₂ (e₂ + 1) K₁ e₁) else 0
  have hker : ∀ {k : ℕ} (i : Fin k → ι) K e, ∃ κ : (Fin k → Fin (n + 1)) → SeamForm G k,
      ∀ q, IsFieldKernel G G.seam₂ true (fieldCoeff (fieldSeries true Ψ₁ c) i K e q) (κ q) := by
    intro k i K e
    choose κ hκ using exists_isFieldKernel (isSeamMap_seam₂ G) hincl₁ heta₁
      (Submodule.subset_span (h₁ k i K)) e
    exact ⟨κ, hκ⟩
  refine ⟨t', fun k i K₂ e₂ K₁ e₁ => ?_, fun K => ?_⟩
  · cases k with
    | zero =>
      refine (IsSeamTerm.sum_left (G := G) (∅ : Finset Unit) 0 (v := fun _ _ => 0) (t := 0)
        (e := 0) (by simp) (by simp) (hker i K₁ e₁)).congr (fun q β _ => ?_) fun _ _ _ => rfl
      rfl
    | succ k =>
      have h0 :=
        IsSeamTerm.sum_left (G := G) (d := 1 - p + d) (Finset.univ.filter fun r => i r = i₀)
        (fun _ => 1) (v := fun r => slotFunction r (Manifold.pullback (𝓡 n) (𝓡 n) G.seam₂ α.1)
          (fieldCoeff (fieldSeries false Ψ₂ a) (fun j => i (r.succAbove j)) K₂ (e₂ + 1)))
        (t := fun r => -(σ * Complex.I * t k (fun j => i (r.succAbove j)) K₂ (e₂ + 1) K₁ e₁))
        (e := fun _ => 1 - p + d) (fun r hr => ?_) (by simp) (hker i K₁ e₁)
      · simp only [one_mul, Finset.sum_filter] at h0
        exact h0.congr (fun q β _ => (fieldCoeff_slotSeries i₀ _ _ i K₂ e₂ q β).symm)
          fun _ _ _ => rfl
      · have hr' : i r = i₀ := (Finset.mem_filter.1 hr).2
        exact IsSeamTerm.slot hn hincl₂ heta₂ hincl₁ heta₁ hmove hp α r i (h₂ _ _ _) (h₁ _ _ _)
          (by rw [hr']; exact h₁' _ _ _) (by rw [hr']; exact ht _ _ _ _ _ _)
  · obtain ⟨m, hm, he⟩ := hw K
    refine ⟨m + 1, fun k i q K' hK' e hke β hβ => ?_, fun e => ?_⟩
    · cases k with
      | zero => rfl
      | succ k =>
        rw [fieldCoeff_slotSeries]
        refine Finset.sum_eq_zero fun r _ => ?_
        split_ifs
        · refine mul_eq_zero_of_right _ (hm k _ _ K' hK' (e + 1) ?_ _ fun j => hβ _)
          rcases hke with h | h
          · exact Or.inl (by omega)
          · refine Or.inr ?_
            have := abs_add_le (e + 1) (-1)
            simp at this
            push_cast at h
            linarith
        · rfl
    · rw [coeff_koszulSign_mul_stateRing, he, termSum_slot (ht.eq_zero hm) i₀ (-(σ * Complex.I))
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => by simp [t'])]
      linear_combination σ * termSum t K e m * Complex.I_mul_I

end BVBFV
