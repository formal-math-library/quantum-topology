import Canon.Lemmas.ComplementaryLemmas.Quantum.GapPath
import Canon.Quantum.SchemaPath

/-!
# The number of ground states along a path

Along a path on which the energy gap stays open, no energy crosses the gap, once a triangulation is
so large that the lowest energies are closer to one another than the gap is wide. So two schemas of
the path with isolated ground energies have equally many ground states there.

## Main results

* `ComplementaryLemmas.finrank_groundSpace_eq_of_gapStaysOpen`: two schemas of the path with isolated
  ground energies have ground spaces of the same dimension.
-/

open Module Quantum

namespace ComplementaryLemmas

section Hamiltonian

variable {ι : Type*} [Fintype ι] {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}

/-- If every energy lies above the ground energy by at most `ε` or by at least `Λ`, then some first
energy levels lie within `ε` of each other, and the later ones are greater than these by `Λ - ε` or
more. -/
theorem exists_card_low [Nonempty ι] (hH : IsSelfAdjoint H) {ε Λ : ℝ} (hε : 0 ≤ ε)
    (h : ∀ E : ℝ, End.HasEigenvalue H.toLinearMap (E : ℂ) →
      E ≤ groundEnergy H + ε ∨ groundEnergy H + Λ ≤ E) :
    ∃ k : ℕ, (1 ≤ k ∧ k ≤ Fintype.card ι) ∧
      (∀ i j : Fin (Fintype.card ι), (i : ℕ) < k → (j : ℕ) < k →
        |energyLevel H i - energyLevel H j| ≤ ε) ∧
      ∀ i j : Fin (Fintype.card ι), k ≤ i → (j : ℕ) < k →
        energyLevel H j + (Λ - ε) ≤ energyLevel H i := by
  let low := Finset.univ.filter fun i => energyLevel H i ≤ groundEnergy H + ε
  have hmem : ∀ i : Fin (Fintype.card ι),
      (i : ℕ) < low.card ↔ energyLevel H i ≤ groundEnergy H + ε := fun i => by
    constructor
    · intro hi
      by_contra hne
      have hsub : low ⊆ Finset.Iio i := fun j hj => Finset.mem_Iio.2 (lt_of_not_ge fun hij =>
        hne ((energyLevel_monotone H hij).trans (Finset.mem_filter.1 hj).2))
      exact ((Finset.card_le_card hsub).trans_eq (Fin.card_Iio i)).not_gt hi
    · intro hi
      have hsub : Finset.Iic i ⊆ low := fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ j,
        (energyLevel_monotone H (Finset.mem_Iic.1 hj)).trans hi⟩
      simpa [Fin.card_Iic] using Finset.card_le_card hsub
  have h0 : energyLevel H ⟨0, Fintype.card_pos⟩ = groundEnergy H :=
    energyLevel_eq_groundEnergy hH rfl
  have hle : ∀ i, groundEnergy H ≤ energyLevel H i := fun i =>
    h0 ▸ energyLevel_monotone H (Fin.le_def.2 (Nat.zero_le _))
  refine ⟨low.card, ⟨(hmem ⟨0, Fintype.card_pos⟩).2 (h0.trans_le (le_add_of_nonneg_right hε)),
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)⟩, fun i j hi hj => ?_,
    fun i j hi hj => ?_⟩
  · have hi' := (hmem i).1 hi
    have hj' := (hmem j).1 hj
    exact abs_le.2 ⟨by linarith [hle i], by linarith [hle j]⟩
  · have hj' := (hmem j).1 hj
    have hi' := (h _ ((exists_energyLevel_eq_iff hH _).1 ⟨i, rfl⟩)).resolve_left
      fun hi' => hi.not_gt ((hmem i).2 hi')
    linarith

end Hamiltonian

variable {d : ℕ} {c : Set ℕ} {γ : unitInterval → HamiltonianSchema d c}
  {size : ∀ n : ℕ, AbstractSimplicialComplex (Fin n) → ℝ} {Y : Type} [TopologicalSpace Y]
  [T2Space Y] [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]

/-- The numbers `exp (-ξ x)` are as small as one likes for large `x`. -/
theorem exists_exp_neg_lt {ξ ε : ℝ} (hξ : 0 < ξ) (hε : 0 < ε) :
    ∃ r : ℝ, ∀ x, r ≤ x → Real.exp (-(ξ * x)) < ε := by
  refine ⟨(1 - Real.log ε) / ξ, fun x hx => ?_⟩
  rw [div_le_iff₀' hξ] at hx
  rw [← Real.lt_log_iff_exp_lt hε]
  linarith

/-- **The number of ground states along a path on which the energy gap stays open.** If the ground
energies of two schemas of the path are isolated, on a surface with arbitrarily large
triangulations, then on some triangulation their ground spaces have the same dimension. -/
theorem finrank_groundSpace_eq_of_gapStaysOpen (hγ : HamiltonianSchema.IsPath γ)
    (h : GapStaysOpen size γ)
    (hlarge : ∀ r : ℝ, ∃ T : TriangulationB Y, r ≤ size T.numVertices T.complex) {δ : ℝ}
    (hδ : 0 < δ) {t t' : unitInterval}
    (hiso : ∀ x ∈ ({t, t'} : Set unitInterval), ∀ (T : TriangulationB Y) (μ : ℝ),
      End.HasEigenvalue ((γ x).hamiltonian T.complex).toLinearMap (μ : ℂ) →
        μ ≠ groundEnergy ((γ x).hamiltonian T.complex) →
          groundEnergy ((γ x).hamiltonian T.complex) + δ ≤ μ) :
    ∃ T : TriangulationB Y, finrank ℂ (groundSpace ((γ t).hamiltonian T.complex)) =
      finrank ℂ (groundSpace ((γ t').hamiltonian T.complex)) := by
  obtain ⟨Λ, hΛ, ξ, hξ, hgap⟩ := h Y
  obtain ⟨r, hr⟩ := exists_exp_neg_lt hξ (lt_min (half_pos hΛ) hδ)
  obtain ⟨T, hT⟩ := hlarge r
  have hε := lt_min_iff.1 (hr _ hT)
  refine ⟨T, ?_⟩
  rcases isEmpty_or_nonempty (sites c T.complex → Fin d) with hempty | hne
  · rw [finrank_zero_of_subsingleton, finrank_zero_of_subsingleton]
  · exact GapPath.finrank_groundSpace_eq (fun t => (γ t).isSelfAdjoint_hamiltonian T.complex)
      (GapPath.continuous_hamiltonian _ (hγ _ _)) (Real.exp_pos _).le
      (lt_sub_iff_add_lt.2 ((add_lt_add hε.1 hε.1).trans_eq (add_halves Λ)))
      (fun t => exists_card_low ((γ t).isSelfAdjoint_hamiltonian T.complex) (Real.exp_pos _).le
        (hgap t T))
      (fun μ hμ hne => (add_lt_add_right hε.2 _).trans_le (hiso t (by simp) T μ hμ hne))
      fun μ hμ hne => (add_lt_add_right hε.2 _).trans_le (hiso t' (by simp) T μ hμ hne)

end ComplementaryLemmas
