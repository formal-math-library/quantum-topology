/-
Eigenvectors of a degree-shifting basis involution on the homology of a filtered based module.
-/
import Canon.Lemmas.Filtration.Involution

/-!
# Eigenvectors of a degree-shifting involution

Setting of `Canon/Lemmas/Filtration/Involution.lean`: a vector space with a basis `b`, a degree
`q` on the basis, an endomorphism `d` preserving the degree modulo four and an involution `τ` of
the basis that shifts the degree by two and commutes with `d`.  If all degrees are congruent to
`a` modulo two and the filtration induced on homology vanishes from `a + 3` on, then a homology
class that the involution multiplies by a nonzero scalar and that lies in the term `a + 1` of the
filtration is zero (`FilteredComplex.eq_zero_of_basisPermH_eq_smul`): its two components by the
degree modulo four are exchanged by the involution, and the one of residue `a` lies in the term
`a + 4`.

For the Lee homology of a knot this says that Lee's canonical generators have the least grading.
-/

namespace FilteredComplex

open Module

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M]
  (b : Basis ι k M) (q : ι → ℤ) (d : M →ₗ[k] M)
  (hd : ∀ i, d (b i) ∈ Submodule.span k (b '' {j | ((q j : ℤ) : ZMod 4) = ((q i : ℤ) : ZMod 4)}))
  (τ : ι → ι) (hτd : basisPerm b τ ∘ₗ d = d ∘ₗ basisPerm b τ)

include hd in
/-- **Eigenvectors of the involution have the least grading.**  Suppose all degrees are congruent
to `a` or to `a + 2` modulo four and the induced filtration of the homology vanishes at
`a + 3`.  A homology class that the basis involution multiplies by a nonzero scalar and that
lies in the term `a + 1` of the induced filtration is zero. -/
theorem eq_zero_of_basisPermH_eq_smul (hτq : ∀ i, q (τ i) = q i + 2 ∨ q (τ i) = q i - 2) {a : ℤ}
    (hpar : ∀ i, ((q i : ℤ) : ZMod 4) = (a : ZMod 4) ∨ ((q i : ℤ) : ZMod 4) = (a : ZMod 4) + 2)
    (htop : inducedFiltration d (degreeFiltration b q) (a + 3) = ⊥)
    {v : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)} {σ : k}
    (hσ : σ ≠ 0) (hv : basisPermH b d τ hτd v = σ • v)
    (hmem : v ∈ inducedFiltration d (degreeFiltration b q) (a + 1)) : v = 0 := by
  have h0 : residueProjH b q d hd (a : ZMod 4) v = 0 := by
    have hm := residueProjH_mem b q d hd (a : ZMod 4) (n := a + 1) (m := a + 3)
      (fun t ht hta => by
        have h4 : ((t - a : ℤ) : ZMod 4) = 0 := by
          push_cast
          rw [hta]
          ring
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h4
        omega) hmem
    rw [htop] at hm
    exact (Submodule.mem_bot k).1 hm
  have h2 : residueProjH b q d hd ((a : ZMod 4) + 2) v = 0 := by
    have h := basisPermH_residueProjH b q d hd τ hτd hτq (a : ZMod 4) v
    rw [h0, map_zero, hv, map_smul] at h
    exact (smul_eq_zero.1 h.symm).resolve_left hσ
  rw [← sum_residueProjH b q d hd v]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_contra hr
  obtain ⟨i, hi⟩ := exists_residue_of_residueProjH_ne_zero b q d hd r hr
  rcases hpar i with h | h
  · rw [← hi, h] at hr
    exact hr h0
  · rw [← hi, h] at hr
    exact hr h2

end FilteredComplex
