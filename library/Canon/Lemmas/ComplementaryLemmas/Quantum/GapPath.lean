/-
The number of lowest energy levels is constant along a path with an energy gap.
-/
import Canon.Lemmas.ComplementaryLemmas.Quantum.EnergyLevel
import Canon.Lemmas.Checks.EnergyLevel
import Canon.Lemmas.Quantum.HamiltonianSchema
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Energy levels along a path of Hamiltonians

The energy levels of a Hamiltonian, counted with multiplicity, depend continuously on the
Hamiltonian. If along a path the lowest levels stay within `ε` of each other and a gap `Λ > ε`
separates them from the others, then their number does not change. So two Hamiltonians with ground
spaces of different dimensions are not joined by such a path, if `ε` is smaller than the distances
from their ground energies to the next levels.

## Main results

* `ComplementaryLemmas.GapPath.continuous_energyLevel`: continuity of the levels.
* `ComplementaryLemmas.GapPath.continuous_hamiltonian`: the Hamiltonian of a schema depends continuously on
  its terms.
* `ComplementaryLemmas.GapPath.card_low_eq`: the number of lowest levels is constant.
* `ComplementaryLemmas.GapPath.finrank_groundSpace_eq`: the ground spaces at two points of such a path have
  the same dimension.
-/

open Module Quantum Topology

namespace ComplementaryLemmas.GapPath

variable {X : Type*} [TopologicalSpace X]

/-- The energy levels of a continuous family of Hermitian operators are continuous. -/
theorem continuous_energyLevel {ι : Type*} [Fintype ι]
    {H : X → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (hH : ∀ x, IsSelfAdjoint (H x))
    (hc : Continuous H) (i : Fin (Fintype.card ι)) : Continuous fun x => energyLevel (H x) i := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun y => Checks.EnergyLevel.abs_energyLevel_sub_le (hH x) (hH y) i) ?_)
  simpa using ((hc.tendsto x).sub_const (H x)).norm

/-- An operator on some of the sites depends continuously on its matrix. -/
theorem continuous_localOpOn {V : Type*} [Fintype V] [DecidableEq V] {L : V → Type*}
    [∀ v, Fintype (L v)] [∀ v, DecidableEq (L v)] (S : Finset V)
    {A : X → Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ} (hA : Continuous A) :
    Continuous fun x => localOpOn S (A x) := by
  unfold localOpOn
  refine (LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanCLM (n := ∀ v, L v)
    (𝕜 := ℂ)).toAlgEquiv.toLinearMap).comp (continuous_matrix fun y z => ?_)
  simp only [Matrix.of_apply]
  split_ifs
  exacts [hA.matrix_elem _ _, continuous_const]

/-- The Hamiltonian of a schema depends continuously on its terms. -/
theorem continuous_hamiltonian {d : ℕ} {c : Set ℕ} {γ : X → HamiltonianSchema d c} {n : ℕ}
    (K : AbstractSimplicialComplex (Fin n))
    (h : ∀ s : Finset (Fin n), Continuous fun x => (γ x).localTerm K s) :
    Continuous fun x => (γ x).hamiltonian K := by
  unfold HamiltonianSchema.hamiltonian sumLocalTerms
  exact continuous_finsetSum _ fun s _ => continuous_localOpOn (L := fun _ : sites c K => Fin d) _
    (h s)

/-- **The number of lowest levels is constant.** Let the numbers `f x i` depend continuously on a
point `x` of a connected space. At every point let the first `k x` of them, at least one, lie
within `ε` of each other, and let the later ones be greater than these by `Λ` or more. If `ε < Λ`,
then `k` is constant. -/
theorem card_low_eq [PreconnectedSpace X] {n : ℕ} {f : X → Fin n → ℝ}
    (hf : ∀ i, Continuous fun x => f x i) {ε Λ : ℝ} (hεΛ : ε < Λ) {k : X → ℕ}
    (hk : ∀ x, 1 ≤ k x ∧ k x ≤ n)
    (hlow : ∀ x, ∀ i j : Fin n, (i : ℕ) < k x → (j : ℕ) < k x → |f x i - f x j| ≤ ε)
    (hgap : ∀ x, ∀ i j : Fin n, k x ≤ i → (j : ℕ) < k x → f x j + Λ ≤ f x i) (x y : X) :
    k x = k y := by
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    ((IsLocallyConstant.iff_eventually_eq k).2 fun x => ?_) x y
  have hev : ∀ᶠ y in 𝓝 x, ∀ i, |f y i - f x i| < (Λ - ε) / 2 :=
    Filter.eventually_all.2 fun i =>
      ((hf i).tendsto x).eventually (Metric.ball_mem_nhds _ (by linarith))
  refine hev.mono fun y hy => ?_
  let o : Fin n := ⟨0, (hk x).1.trans (hk x).2⟩
  have ho := abs_lt.1 (hy o)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · let i : Fin n := ⟨k y, h.trans_le (hk x).2⟩
    have hi := abs_lt.1 (hy i)
    have h1 := hgap y i o le_rfl (hk y).1
    have h2 := (abs_le.1 (hlow x i o h (hk x).1)).2
    linarith
  · let i : Fin n := ⟨k x, h.trans_le (hk y).2⟩
    have hi := abs_lt.1 (hy i)
    have h1 := hgap x i o le_rfl (hk x).1
    have h2 := (abs_le.1 (hlow y i o h (hk y).1)).2
    linarith

/-- If the first `k` levels of a Hermitian operator lie within `ε` of each other, the later ones are
greater, and every level above the ground energy is greater than it by more than `ε`, then `k` is
the dimension of the ground space. -/
theorem eq_finrank_groundSpace {ι : Type*} [Fintype ι]
    {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (hH : IsSelfAdjoint H) {k : ℕ} {ε : ℝ}
    (hk : 1 ≤ k ∧ k ≤ Fintype.card ι)
    (hlow : ∀ i j : Fin (Fintype.card ι), (i : ℕ) < k → (j : ℕ) < k →
      |energyLevel H i - energyLevel H j| ≤ ε)
    (hgap : ∀ i j : Fin (Fintype.card ι), k ≤ i → (j : ℕ) < k → energyLevel H j < energyLevel H i)
    (hε : ∀ μ : ℝ, Module.End.HasEigenvalue H.toLinearMap (μ : ℂ) → μ ≠ groundEnergy H →
      groundEnergy H + ε < μ) :
    k = finrank ℂ (groundSpace H) := by
  let o : Fin (Fintype.card ι) := ⟨0, hk.1.trans hk.2⟩
  have ho : energyLevel H o = groundEnergy H := energyLevel_eq_groundEnergy hH rfl
  have key : ∀ i : Fin (Fintype.card ι), (i : ℕ) < k ↔ (i : ℕ) < finrank ℂ (groundSpace H) := by
    intro i
    rw [← energyLevel_eq_groundEnergy_iff hH i]
    constructor
    · intro hi
      by_contra hne
      have h1 := hε _ ((exists_energyLevel_eq_iff hH _).1 ⟨i, rfl⟩) hne
      have h2 := (abs_le.1 (hlow i o hi hk.1)).2
      linarith
    · intro hi
      by_contra hne
      have h1 := hgap i o (not_lt.1 hne) hk.1
      linarith
  have hg : finrank ℂ (groundSpace H) ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans_eq finrank_euclideanSpace
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact lt_irrefl k ((key ⟨k, h.trans_le hg⟩).2 h)
  · exact lt_irrefl _ ((key ⟨_, h.trans_le hk.2⟩).1 h)

/-- **Ground spaces along a path with an energy gap.** Let `H x` be a continuous family of Hermitian
operators over a connected space, such that for every `x` some number of lowest levels of `H x` lie
within `ε` of each other and are separated by `Λ > ε` from the others. If at two points the levels
above the ground energy are greater than it by more than `ε`, the ground spaces at these points
have the same dimension. -/
theorem finrank_groundSpace_eq [PreconnectedSpace X] {ι : Type*} [Fintype ι]
    {H : X → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι} (hH : ∀ x, IsSelfAdjoint (H x))
    (hc : Continuous H) {ε Λ : ℝ} (hε : 0 ≤ ε) (hεΛ : ε < Λ)
    (h : ∀ x, ∃ k : ℕ, (1 ≤ k ∧ k ≤ Fintype.card ι) ∧
      (∀ i j : Fin (Fintype.card ι), (i : ℕ) < k → (j : ℕ) < k →
        |energyLevel (H x) i - energyLevel (H x) j| ≤ ε) ∧
      ∀ i j : Fin (Fintype.card ι), k ≤ i → (j : ℕ) < k →
        energyLevel (H x) j + Λ ≤ energyLevel (H x) i) {x y : X}
    (hx : ∀ μ : ℝ, Module.End.HasEigenvalue (H x).toLinearMap (μ : ℂ) → μ ≠ groundEnergy (H x) →
      groundEnergy (H x) + ε < μ)
    (hy : ∀ μ : ℝ, Module.End.HasEigenvalue (H y).toLinearMap (μ : ℂ) → μ ≠ groundEnergy (H y) →
      groundEnergy (H y) + ε < μ) :
    finrank ℂ (groundSpace (H x)) = finrank ℂ (groundSpace (H y)) := by
  choose k hk hlow hgap using h
  have hgap' : ∀ x, ∀ i j : Fin (Fintype.card ι), k x ≤ i → (j : ℕ) < k x →
      energyLevel (H x) j < energyLevel (H x) i := fun x i j hi hj => by
    linarith [hgap x i j hi hj]
  rw [← eq_finrank_groundSpace (hH x) (hk x) (hlow x) (hgap' x) hx,
    ← eq_finrank_groundSpace (hH y) (hk y) (hlow y) (hgap' y) hy]
  exact card_low_eq (continuous_energyLevel hH hc) hεΛ hk hlow hgap x y

end ComplementaryLemmas.GapPath
