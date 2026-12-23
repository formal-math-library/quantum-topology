import Canon.Quantum.EnergyLevel
import Canon.Lemmas.Quantum.DiagonalLevels
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Properties of the energy levels

The energy levels of a Hermitian operator increase, and a number occurs among them as often as the
dimension of its eigenspace says. These two properties determine the levels. The ground energy is
the lowest level, and it occurs as often as the dimension of the ground space says. For a diagonal
Hamiltonian this is the number of the basis states of least energy.
-/

open Module Module.End Quantum

namespace ComplementaryLemmas

variable {ι : Type*} [Fintype ι] {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}

/-- The energy levels increase. -/
theorem energyLevel_monotone (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    Monotone (energyLevel H) := fun i j hij => by
  by_cases hH : IsSelfAdjoint H
  · simpa only [energyLevel, dif_pos hH] using
      hH.isSymmetric.eigenvalues_antitone _ (Fin.rev_le_rev.2 hij)
  · simp [energyLevel, hH]

/-- The number of energy levels equal to `μ` is the dimension of the eigenspace of `μ`. -/
theorem card_energyLevel_eq (hH : IsSelfAdjoint H) (μ : ℝ) :
    (Finset.univ.filter fun i => energyLevel H i = μ).card =
      finrank ℂ (eigenspace H.toLinearMap (μ : ℂ)) := by
  rw [← hH.isSymmetric.card_filter_eigenvalues_eq finrank_euclideanSpace (μ : ℂ)]
  exact Finset.card_equiv Fin.revPerm fun i => by simp [energyLevel, hH]

/-- An increasing list, in which every number occurs as often as the dimension of its eigenspace
says, is the list of the energy levels. -/
theorem energyLevel_eq_of_card_eq (hH : IsSelfAdjoint H) {f : Fin (Fintype.card ι) → ℝ}
    (hf : Monotone f) (hcard : ∀ μ : ℝ, (Finset.univ.filter fun i => f i = μ).card =
      finrank ℂ (eigenspace H.toLinearMap (μ : ℂ))) : energyLevel H = f := by
  let σ : Equiv.Perm (Fin (Fintype.card ι)) := Equiv.ofFiberEquiv (f := energyLevel H) (g := f)
    fun μ => Fintype.equivOfCardEq <| by
      rw [Fintype.card_subtype, Fintype.card_subtype, card_energyLevel_eq hH, hcard]
  have hσ : f ∘ σ = energyLevel H := funext (Equiv.ofFiberEquiv_map _)
  rw [← hσ]
  exact Tuple.unique_monotone (τ := 1) (hσ ▸ energyLevel_monotone H) hf

/-- The real eigenvalues are the numbers that occur among the energy levels. -/
theorem exists_energyLevel_eq_iff (hH : IsSelfAdjoint H) (μ : ℝ) :
    (∃ i, energyLevel H i = μ) ↔ HasEigenvalue H.toLinearMap (μ : ℂ) := by
  rw [hasEigenvalue_iff, ← Submodule.one_le_finrank_iff, ← card_energyLevel_eq hH,
    Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Finset.filter_nonempty_iff]
  simp

/-- All energy levels of the zero Hamiltonian are zero. -/
theorem energyLevel_zero (i : Fin (Fintype.card ι)) :
    energyLevel (0 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) i = 0 := by
  obtain ⟨v, hv, hv0⟩ := ((exists_energyLevel_eq_iff
    (IsSelfAdjoint.zero (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) _).1
      ⟨i, rfl⟩).exists_hasEigenvector
  rw [mem_eigenspace_iff] at hv
  simpa [hv0] using hv.symm

/-- The lowest energy level is the ground energy. -/
theorem energyLevel_eq_groundEnergy (hH : IsSelfAdjoint H) {i : Fin (Fintype.card ι)}
    (hi : (i : ℕ) = 0) : energyLevel H i = groundEnergy H := by
  refine (groundEnergy_eq_of_isLeast H _ ⟨(exists_energyLevel_eq_iff hH _).1 ⟨i, rfl⟩, ?_⟩).symm
  intro μ hμ
  obtain ⟨j, rfl⟩ := (exists_energyLevel_eq_iff hH μ).2 hμ
  exact energyLevel_monotone H (Fin.le_def.2 (by omega))

/-- On a space that is not zero, the ground energy of a Hamiltonian is an eigenvalue. -/
theorem hasEigenvalue_groundEnergy [Nonempty ι] (hH : IsSelfAdjoint H) :
    End.HasEigenvalue H.toLinearMap (groundEnergy H : ℂ) :=
  (exists_energyLevel_eq_iff hH _).1
    ⟨⟨0, Fintype.card_pos⟩, energyLevel_eq_groundEnergy hH rfl⟩

/-- The first energy levels, as many as the dimension of the ground space, are equal to the ground
energy, and the others are not. -/
theorem energyLevel_eq_groundEnergy_iff (hH : IsSelfAdjoint H) (i : Fin (Fintype.card ι)) :
    energyLevel H i = groundEnergy H ↔ (i : ℕ) < finrank ℂ (groundSpace H) := by
  have h0 : ∀ j, groundEnergy H ≤ energyLevel H j := fun j =>
    energyLevel_eq_groundEnergy hH (i := ⟨0, j.pos⟩) rfl ▸
      energyLevel_monotone H (Fin.le_def.2 (Nat.zero_le _))
  rw [groundSpace_eq_eigenspace hH, ← card_energyLevel_eq hH]
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ Finset.univ.filter fun j => energyLevel H j = groundEnergy H :=
      fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ j,
        le_antisymm ((energyLevel_monotone H (Finset.mem_Iic.1 hj)).trans_eq hi) (h0 j)⟩
    simpa [Fin.card_Iic] using Finset.card_le_card hsub
  · intro hlt
    by_contra hne
    have hsub : (Finset.univ.filter fun j => energyLevel H j = groundEnergy H) ⊆ Finset.Iio i :=
      fun j hj => Finset.mem_Iio.2 (lt_of_not_ge fun hij => hne (le_antisymm
        ((energyLevel_monotone H hij).trans_eq (Finset.mem_filter.1 hj).2) (h0 i)))
    exact ((Finset.card_le_card hsub).trans_eq (Fin.card_Iio i)).not_gt hlt

/-- The dimension of the eigenspace of a diagonal Hamiltonian for `μ` is the number of indices at
which the energy is `μ`. -/
theorem finrank_eigenspace_diagonalHamiltonian [DecidableEq ι] (a : ι → ℝ) (μ : ℝ) :
    finrank ℂ (eigenspace (diagonalHamiltonian a).toLinearMap (μ : ℂ)) =
      (Finset.univ.filter fun i => a i = μ).card := by
  have mem := mem_eigenspace_diagonalHamiltonian_iff a μ
  let e : eigenspace (diagonalHamiltonian a).toLinearMap (μ : ℂ) ≃ₗ[ℂ] ({i // a i = μ} → ℂ) :=
    { toFun := fun v i => (v : EuclideanSpace ℂ ι).ofLp i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨WithLp.toLp 2 fun i => if h : a i = μ then w ⟨i, h⟩ else 0,
        (mem _).2 fun i hi => dif_neg hi⟩
      left_inv := fun v => Subtype.ext <| PiLp.ext fun i => by
        by_cases h : a i = μ
        · simp [h]
        · simpa [h] using ((mem v).1 v.2 i h).symm
      right_inv := fun w => funext fun i => dif_pos i.2 }
  rw [e.finrank_eq, finrank_fintype_fun_eq_card, Fintype.card_subtype]

/-- Let a diagonal Hamiltonian have the energy `0` at some basis state, and let its other energies
be at least `Λ ≥ 0`. Then the dimension of its ground space is the number of basis states of energy
`0`, and its other eigenvalues lie above the ground energy by at least `Λ`. -/
theorem groundSpace_diagonalHamiltonian [DecidableEq ι] {e : ι → ℝ} {x₀ : ι} (hx₀ : e x₀ = 0)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hgap : ∀ x, e x ≠ 0 → Λ ≤ e x) :
    finrank ℂ (groundSpace (diagonalHamiltonian e)) = (Finset.univ.filter fun x => e x = 0).card ∧
      ∀ μ : ℝ, HasEigenvalue (diagonalHamiltonian e).toLinearMap (μ : ℂ) →
        μ ≠ groundEnergy (diagonalHamiltonian e) →
          groundEnergy (diagonalHamiltonian e) + Λ ≤ μ := by
  have h0 : groundEnergy (diagonalHamiltonian e) = 0 := by
    refine groundEnergy_diagonalHamiltonian _ _ ⟨⟨x₀, hx₀⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    by_cases hy : e y = 0
    · exact hy.ge
    · exact hΛ.trans (hgap y hy)
  constructor
  · rw [groundSpace_eq_eigenspace (isSelfAdjoint_diagonalHamiltonian _), h0,
      finrank_eigenspace_diagonalHamiltonian]
  · intro μ hμ hne
    obtain ⟨x, rfl⟩ := (hasEigenvalue_diagonalHamiltonian_iff _ μ).1 hμ
    rw [h0] at hne ⊢
    rw [zero_add]
    exact hgap x hne

end ComplementaryLemmas
