import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex.Sanity

noncomputable section
namespace HoneycombVortexSanity
open Complex HoneycombLattice Matrix
section Doubled
variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Ring A] [Algebra ℂ A]

/-- Under the source's relations (8) within each layer (each `c l j` squares to `1`, distinct ones
anticommute), together with anticommutation across the two layers (inferred from (63), not printed
in (8)), `doubledMajoranaHamiltonian` is the source's Hamiltonian of (63) in its
second form `∑_{j,k} i A_jk a_j† a_k`, with `a_k = electronMode c k`.
The algebra carries no star: Hermiticity of the `c l j` is not asked, and `a_j†` is written out
as `½(c 0 j − i c 1 j)`, the adjoint of `electronMode c j` when the `c l j` are Hermitian.
Relations (8) are taken in anticommutator form, `c l j * c l' k + c l' k * c l j = 2` or `0`,
which over a `ℂ`-algebra says the same; the proof uses only the anticommutation across
layers.
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (63), §8.2, p. 31; relations
(8), §2.1, p. 11.
Catalogue: qt-con-doubled-majorana-system-as-an-ordinary-fermion-electron-syst. -/
theorem doubledMajoranaHamiltonian_eq_electron (c : Fin 2 → ι → A)
    (hc : ∀ l l' j k, c l j * c l' k + c l' k * c l j = if l = l' ∧ j = k then 2 else 0)
    (M : LieAlgebra.Orthogonal.so ι ℝ) :
    doubledMajoranaHamiltonian c M = ∑ j, ∑ k, (I * ((M : Matrix ι ι ℝ) j k : ℂ)) •
      (((1 / 2 : ℂ) • (c 0 j - I • c 1 j)) * electronMode c k) := by
  set m : ι → ι → ℂ := fun j k => (((M : Matrix ι ι ℝ) j k : ℝ) : ℂ) with hm
  show _ = ∑ j, ∑ k, (I * m j k) • (((1 / 2 : ℂ) • (c 0 j - I • c 1 j)) * electronMode c k)
  have hskew : ∀ j k, m k j = -m j k := fun j k => by
    have h := congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so _ _ _).1 M.2) j) k
    simp only [transpose_apply] at h
    simp only [hm]
    rw [h, Matrix.neg_apply, ofReal_neg]
  have hanti : ∀ j k, c 1 k * c 0 j = -(c 0 j * c 1 k) := fun j k => by
    have h := hc 1 0 k j
    simp only [one_ne_zero, false_and, if_false] at h
    exact eq_neg_of_add_eq_zero_left h
  have hcross : ∑ j, ∑ k, m j k • (c 1 j * c 0 k) = ∑ j, ∑ k, m j k • (c 0 j * c 1 k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hskew, hanti, neg_smul, smul_neg, neg_neg]
  have hterm : ∀ j k, (I * m j k) • (((1 / 2 : ℂ) • (c 0 j - I • c 1 j)) * electronMode c k) =
      (I / 4) • (m j k • (c 0 j * c 0 k) + m j k • (c 1 j * c 1 k)) -
        (1 / 4 : ℂ) • (m j k • (c 0 j * c 1 k) - m j k • (c 1 j * c 0 k)) := fun j k => by
    simp only [electronMode, sub_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_sub, smul_smul]
    match_scalars <;> ring_nf <;> simp [I_sq] <;> ring
  have hlhs : doubledMajoranaHamiltonian c M =
      (I / 4) • ∑ j, ∑ k, (m j k • (c 0 j * c 0 k) + m j k • (c 1 j * c 1 k)) := by
    simp only [doubledMajoranaHamiltonian, quadraticMajoranaHamiltonian, Fin.sum_univ_two,
      ← smul_add, ← Finset.sum_add_distrib, hm]
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum, hcross, sub_self, smul_zero,
    sub_zero, hlhs]

end Doubled
end HoneycombVortexSanity
end
