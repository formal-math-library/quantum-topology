import Canon.Lemmas.Cluster.Laurent

/-!
# Binomials have no inverse in the based quantum torus of a seed

A sum of two distinct monomials of a quantum seed is not a unit of the based quantum torus of the
seed. In particular the inverse of an exchangeable variable is not a Laurent polynomial in the
variables of the seed mutated at that index, and so it is not in the upper bound of the seed.

## Main results

* `Cluster.QuantumSeed.inv_add_not_mem_torus`: the inverse of a sum of two distinct monomials is
  not in the based quantum torus.
* `Cluster.QuantumSeed.inv_M_single_not_mem_torus_of_isMutation`: the inverse of an exchangeable
  variable is not in the based quantum torus of the mutation at its index.
* `Cluster.QuantumSeed.inv_M_single_not_mem_torus_of_isMutation'`: the inverse of the new variable
  of a mutation is not in the based quantum torus of the seed.
-/

namespace Cluster

namespace QuantumSeed

open Matrix

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- Two distinct monomials of a seed satisfy no linear relation. -/
theorem pair_eq_zero (S : QuantumSeed v F ex) {γ₁ γ₂ : ι → ℤ} (hne : γ₁ ≠ γ₂) {c₁ c₂ : k}
    (h : c₁ • S.M γ₁ + c₂ • S.M γ₂ = 0) : c₁ = 0 ∧ c₂ = 0 := by
  have hli := S.M_linearIndependent
  rw [linearIndependent_iff'] at hli
  have h1 := hli {γ₁, γ₂} (fun γ => if γ = γ₁ then c₁ else c₂)
    (by rw [Finset.sum_pair hne]; simpa [hne.symm] using h)
  exact ⟨by simpa using h1 γ₁ (by simp), by simpa [hne.symm] using h1 γ₂ (by simp)⟩

/-- If `c * (M p + M m) = 1` in the based quantum torus and the additive degree `d` is smaller at
`p` than at `m`, then all exponents of `c` have degree at least `-d p`. -/
theorem mem_Mspan_of_mul_add_eq_one (S : QuantumSeed v F ex) (d : (ι → ℤ) → ℤ)
    (hd : ∀ α β, d (α + β) = d α + d β) {p m : ι → ℤ} (hpm : d p < d m) {c : F}
    (hc : c ∈ S.Mspan Set.univ) (h : c * (S.M p + S.M m) = 1) :
    c ∈ S.Mspan {α | -d p ≤ d α} := by
  have hd0 : d 0 = 0 := by
    have := hd 0 0
    rw [add_zero] at this
    omega
  have hdneg : d (-p) = -d p := by
    have := hd p (-p)
    rw [add_neg_cancel, hd0] at this
    omega
  have hpp : S.M p * S.M (-p) = 1 := by
    rw [S.M_neg, mul_inv_cancel₀ (S.M_ne_zero p)]
  have hV : S.M (-p) * (S.M p + S.M m) = 1 + v ^ S.form (-p) m • S.M (-p + m) := by
    rw [mul_add, S.M_mul_M (-p) m, S.M_neg p, inv_mul_cancel₀ (S.M_ne_zero p)]
  have h1 : c * S.M p * (1 + v ^ S.form (-p) m • S.M (-p + m)) = 1 := by
    rw [← hV, mul_assoc, ← mul_assoc (S.M p), hpp, one_mul, h]
  have hone : (1 : F) ∈ S.Mspan {α | d α = 0} := by
    rw [← S.M_zero]
    exact S.M_mem_Mspan hd0
  have hM : v ^ S.form (-p) m • S.M (-p + m) ∈ S.Mspan {α | 1 ≤ d α} := by
    refine Submodule.smul_mem _ _ (S.M_mem_Mspan ?_)
    change 1 ≤ d (-p + m)
    rw [hd, hdneg]
    omega
  have hsub0 : {α : ι → ℤ | d α = 0} ⊆ {α | 0 ≤ d α} := by
    intro α hα
    change 0 ≤ d α
    have : d α = 0 := hα
    omega
  have hsub1 : {α : ι → ℤ | 1 ≤ d α} ⊆ {α | 0 ≤ d α} := by
    intro α hα
    change 0 ≤ d α
    have : 1 ≤ d α := hα
    omega
  have hV0 : 1 + v ^ S.form (-p) m • S.M (-p + m) ∈ S.Mspan {α | 0 ≤ d α} :=
    Submodule.add_mem _ (S.Mspan_mono hsub0 hone) (S.Mspan_mono hsub1 hM)
  have hV1 : 1 + v ^ S.form (-p) m • S.M (-p + m) ∉ S.Mspan {α | 1 ≤ d α} := by
    intro hmem
    have h2 : (1 : F) ∈ S.Mspan {α | 1 ≤ d α} := by
      have := Submodule.sub_mem _ hmem hM
      rwa [add_sub_cancel_right] at this
    have hdisj : Disjoint {α : ι → ℤ | d α = 0} {α | 1 ≤ d α} := by
      rw [Set.disjoint_left]
      intro α h0 h1
      simp only [Set.mem_ofPred_eq] at h0 h1
      omega
    exact one_ne_zero (S.Mspan_disjoint hdisj hone h2)
  have hcp : c * S.M p ∈ S.Mspan Set.univ :=
    S.mul_mem_Mspan_of hc (S.M_mem_Mspan (Set.mem_univ p)) fun _ _ _ _ => Set.mem_univ _
  have h3 : c * S.M p ∈ S.Mspan {α | 0 ≤ d α} := by
    refine S.mem_Mspan_le_of_mul_mem d hd hcp hV0 hV1 ?_
    rw [h1]
    exact S.Mspan_mono hsub0 hone
  have h4 : c = c * S.M p * S.M (-p) := by
    rw [mul_assoc, hpp, mul_one]
  rw [h4]
  refine S.mul_mem_Mspan_of h3 (S.M_mem_Mspan (Set.mem_singleton (-p))) ?_
  intro α hα β hβ
  rw [Set.mem_singleton_iff] at hβ
  subst hβ
  change -d p ≤ d (α + -p)
  rw [hd, hdneg]
  have : 0 ≤ d α := hα
  omega

/-- A sum of two distinct monomials of a seed has no inverse in the based quantum torus: the
units of a quantum torus are its monomials. -/
theorem inv_add_not_mem_torus (S : QuantumSeed v F ex) {p m : ι → ℤ} (hne : p ≠ m) :
    (S.M p + S.M m)⁻¹ ∉ S.torus := by
  intro hmem
  rw [S.mem_torus_iff] at hmem
  have hV : S.M p + S.M m ≠ 0 := by
    intro h0
    have h1 : (1 : k) • S.M p + (1 : k) • S.M m = 0 := by rwa [one_smul, one_smul]
    have h2 := (S.pair_eq_zero hne h1).1
    have : Nontrivial k := (algebraMap k F).domain_nontrivial
    exact one_ne_zero h2
  have hc : (S.M p + S.M m)⁻¹ * (S.M p + S.M m) = 1 := inv_mul_cancel₀ hV
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have key : ∀ p m : ι → ℤ, p j < m j → ∀ c : F, c ∈ S.Mspan Set.univ →
      c * (S.M p + S.M m) = 1 → False := by
    intro p m hlt c hc hcV
    have h1 := S.mem_Mspan_of_mul_add_eq_one (fun α => α j) (fun _ _ => rfl) hlt hc hcV
    have h2 := S.mem_Mspan_of_mul_add_eq_one (fun α => -α j) (fun α β => by simp; ring)
      (p := m) (m := p) (by simpa using hlt) hc (by rwa [add_comm])
    have hdisj : Disjoint {α : ι → ℤ | -p j ≤ α j} {α | - -m j ≤ -α j} := by
      rw [Set.disjoint_left]
      intro α h0 h1
      simp only [Set.mem_ofPred_eq] at h0 h1
      omega
    have h0 : c = 0 := S.Mspan_disjoint hdisj h1 h2
    rw [h0, zero_mul] at hcV
    exact zero_ne_one hcV
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact key p m hlt _ hmem hc
  · exact key m p hgt _ hmem (by rwa [add_comm (S.M m) (S.M p)])

/-- The inverse of an exchangeable variable of a seed is not a Laurent polynomial in the
variables of the seed mutated at that index. -/
theorem inv_M_single_not_mem_torus_of_isMutation {i : ex} {S S' : QuantumSeed v F ex}
    (h : S.IsMutation i S') : (S.M (Pi.single (i : ι) 1))⁻¹ ∉ S'.torus := by
  have h1 : S.M (Pi.single (i : ι) 1) = S'.exch i := h.symm.2.2.2
  rw [h1]
  exact S'.inv_add_not_mem_torus (S'.ePlus_ne_eMinus i)

/-- The inverse of the new variable of a mutation of a seed is not a Laurent polynomial in the
variables of the seed. -/
theorem inv_M_single_not_mem_torus_of_isMutation' {i : ex} {S S' : QuantumSeed v F ex}
    (h : S.IsMutation i S') : (S'.M (Pi.single (i : ι) 1))⁻¹ ∉ S.torus :=
  inv_M_single_not_mem_torus_of_isMutation h.symm

end QuantumSeed

end Cluster
