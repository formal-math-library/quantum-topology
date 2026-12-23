/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Quantum.GroundSpace
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The ground state manifold of a many-body quantum system

Rowell and Wang list the eigenvalues of the Hamiltonian in increasing order, `λ 0 < λ 1 < …`. The
eigenspace of `λ 0` is the ground state manifold, and the states of its complement, the sum of the
other eigenspaces, are excited. The ground space of the library is this eigenspace.

## Main results

* `Checks.GroundSpace.existsUnique_energies`: the list of the eigenvalues.
* `Checks.GroundSpace.groundSpace_eq`: the ground space is the eigenspace of the first one, and its
  orthogonal complement the sum of the other eigenspaces.
-/

namespace Checks.GroundSpace

open Module.End Quantum

variable {ι : Type*} [Fintype ι] {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}

/-- The numbers `l 0 < … < l n` are the eigenvalues of `H`. -/
def AreEnergies (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) {n : ℕ} (l : Fin (n + 1) → ℝ) :
    Prop :=
  StrictMono l ∧ ∀ μ : ℂ, HasEigenvalue (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) μ ↔
    ∃ i, (l i : ℂ) = μ

omit [Fintype ι] in
/-- There are `n + 1` eigenvalues. -/
theorem AreEnergies.card_eq {n : ℕ} {l : Fin (n + 1) → ℝ} (hl : AreEnergies H l) {s : Finset ℝ}
    (hs : ∀ μ : ℝ, μ ∈ s ↔
      HasEigenvalue (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ : ℂ)) :
    s.card = n + 1 := by
  have h : s = Finset.univ.map ⟨l, hl.1.injective⟩ := by
    ext μ
    simp [hs, hl.2]
  rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- A Hermitian operator on a non-zero space has exactly one list of eigenvalues in increasing
order. -/
theorem existsUnique_energies [Nonempty ι] (hH : IsSelfAdjoint H) :
    ∃! l : Σ n, Fin (n + 1) → ℝ, AreEnergies H l.2 := by
  let T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι := H
  have hfin : {μ : ℝ | HasEigenvalue T (μ : ℂ)}.Finite :=
    (finite_hasEigenvalue T).preimage Complex.ofReal_injective.injOn
  let s := hfin.toFinset
  have hs (μ : ℝ) : μ ∈ s ↔ HasEigenvalue T (μ : ℂ) := hfin.mem_toFinset
  have hreal {μ : ℂ} (hμ : HasEigenvalue T μ) : ((μ.re : ℝ) : ℂ) = μ :=
    Complex.conj_eq_iff_re.1 (hH.isSymmetric.conj_eigenvalue_eq_self hμ)
  have hpos : 0 < s.card := Finset.card_pos.2
    ⟨_, (hs _).2 (hH.isSymmetric.hasEigenvalue_eigenvalues rfl ⟨0, Module.finrank_pos⟩)⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one.2 hpos
  refine ⟨⟨n, s.orderEmbOfFin hn⟩, ⟨(s.orderEmbOfFin hn).strictMono, fun μ => ⟨fun hμ => ?_, ?_⟩⟩,
    fun ⟨m, l⟩ hl => ?_⟩
  · have h : μ.re ∈ Set.range (s.orderEmbOfFin hn) := by
      rw [Finset.range_orderEmbOfFin]
      exact (hs _).2 ((hreal hμ).symm ▸ hμ)
    obtain ⟨i, hi⟩ := h
    exact ⟨i, (congrArg Complex.ofReal hi).trans (hreal hμ)⟩
  · rintro ⟨i, rfl⟩
    exact (hs _).1 (s.orderEmbOfFin_mem hn i)
  · obtain rfl : m = n := by
      exact Nat.succ_injective ((hl.card_eq hs).symm.trans hn)
    exact congrArg _ (s.orderEmbOfFin_unique hn (fun i => (hs _).2 ((hl.2 _).2 ⟨i, rfl⟩)) hl.1)

/-- **The ground space is the eigenspace of the first eigenvalue**, and its complement is the sum of
the other eigenspaces. -/
theorem groundSpace_eq (hH : IsSelfAdjoint H) {n : ℕ} {l : Fin (n + 1) → ℝ}
    (hl : AreEnergies H l) :
    groundSpace H = eigenspace (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (l 0 : ℂ) ∧
      (groundSpace H)ᗮ = ⨆ i : Fin n,
        eigenspace (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (l i.succ : ℂ) := by
  let T : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι := H
  have hE : groundEnergy H = l 0 := by
    refine IsLeast.csInf_eq ⟨(hl.2 _).2 ⟨0, rfl⟩, fun μ hμ => ?_⟩
    obtain ⟨i, hi⟩ := (hl.2 _).1 hμ
    exact (hl.1.monotone i.zero_le).trans_eq (Complex.ofReal_injective hi)
  have h₀ : groundSpace H = eigenspace T (l 0 : ℂ) := by
    rw [groundSpace, if_pos hH, hE]
  have hle : ⨆ i : Fin n, eigenspace T (l i.succ : ℂ) ≤ (groundSpace H)ᗮ := by
    rw [h₀]
    refine iSup_le fun i => ?_
    have h := hH.isSymmetric.orthogonalFamily_eigenspaces.isOrtho (i := (l i.succ : ℂ))
      (j := (l 0 : ℂ)) fun h => Fin.succ_ne_zero i (hl.1.injective (Complex.ofReal_injective h))
    exact h
  have htop : groundSpace H ⊔ ⨆ i : Fin n, eigenspace T (l i.succ : ℂ) = ⊤ := by
    have h := Submodule.orthogonal_eq_bot_iff.1
      hH.isSymmetric.orthogonalComplement_iSup_eigenspaces_eq_bot
    rw [eq_top_iff, ← h]
    refine iSup_le fun μ => ?_
    by_cases hμ : HasEigenvalue T μ
    · obtain ⟨i, rfl⟩ := (hl.2 _).1 hμ
      refine Fin.cases ?_ (fun i => ?_) i
      · exact h₀.ge.trans le_sup_left
      · exact (le_iSup (fun i : Fin n => eigenspace T (l i.succ : ℂ)) i).trans le_sup_right
    · exact (not_not.1 hμ).le.trans bot_le
  refine ⟨h₀, le_antisymm ?_ hle⟩
  intro v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (htop.ge (Submodule.mem_top (x := v)))
  have h₁ : a ∈ (groundSpace H)ᗮ := by
    simpa using Submodule.sub_mem _ hv (hle hb)
  rw [Submodule.disjoint_def.1 (groundSpace H).orthogonal_disjoint a ha h₁, zero_add]
  exact hb

end Checks.GroundSpace
