/-
Even and odd pairings of the superplane.
-/
import Canon.Lemmas.OpenClosedTFT.RankOneProducts

/-!
# Even and odd pairings of the superplane

The pairing `x ⊗ y ↦ x.1 * y.1` of the even coordinates is even, and the pairing
`x ⊗ y ↦ x.1 * y.2` of an even with an odd coordinate is odd.

## Main results

* `ComplementaryLemmas.OpenClosedTFT.hasDegree_zero_fst`: the even pairing.
* `ComplementaryLemmas.OpenClosedTFT.hasDegree_one_fst_snd`,
  `ComplementaryLemmas.OpenClosedTFT.not_hasDegree_zero_fst_snd`: the odd pairing.
-/

noncomputable section

namespace ComplementaryLemmas.OpenClosedTFT

open OpenClosedTopologicalFieldTheory

/-- The pairing `x ⊗ y ↦ x.1 * y.1` of the even coordinates has degree zero. -/
theorem hasDegree_zero_fst (v : Fin 0 → ℂ × ℂ) :
    HasDegree (fun _ : Fin 2 => superPlane) (fun _ : Fin 0 => superPlane)
      (rankOneProduct (fun _ => LinearMap.fst ℂ ℂ ℂ) v) 0 := by
  have h := hasDegree_rankOneProduct (m := 2) v (d' := fun _ => 0) fun j => j.elim0
  rwa [Finset.sum_const_zero] at h

/-- The pairing `x ⊗ y ↦ x.1 * y.2` of an even with an odd state has degree one. -/
theorem hasDegree_one_fst_snd (v : Fin 0 → ℂ × ℂ) :
    HasDegree (fun _ : Fin 2 => superPlane) (fun _ : Fin 0 => superPlane)
      (rankOneProduct
        (fun i : Fin 2 => if (i : ℕ) = 0 then LinearMap.fst ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ)
        v) 1 := by
  refine hasDegree_of_tprod fun d x hx => ?_
  rw [rankOneProduct_tprod, Fin.prod_univ_two, Fin.sum_univ_two]
  have h0 := hx 0
  have h1 := hx 1
  rcases zmodTwo_eq_zero_or_one (d 0) with hd0 | hd0
  · rcases zmodTwo_eq_zero_or_one (d 1) with hd1 | hd1
    · rw [hd1, mem_superPlane_zero] at h1
      have hz : (if ((1 : Fin 2) : ℕ) = 0 then LinearMap.fst ℂ ℂ ℂ
          else LinearMap.snd ℂ ℂ ℂ) (x 1) = 0 := by simpa using h1
      rw [hz, mul_zero, zero_smul]
      exact Submodule.zero_mem _
    · rw [hd0, hd1, show (0 : ZMod 2) + 1 + 1 = ∑ j : Fin 0, (fun _ => 0) j by decide]
      exact Submodule.smul_mem _ _
        (tprod_mem_tensorPart (fun _ : Fin 0 => superPlane) fun j => j.elim0)
  · rw [hd0, mem_superPlane_one] at h0
    have hz : (if ((0 : Fin 2) : ℕ) = 0 then LinearMap.fst ℂ ℂ ℂ
        else LinearMap.snd ℂ ℂ ℂ) (x 0) = 0 := by simpa using h0
    rw [hz, zero_mul, zero_smul]
    exact Submodule.zero_mem _

/-- The pairing `x ⊗ y ↦ x.1 * y.2` does not have degree zero. -/
theorem not_hasDegree_zero_fst_snd (v : Fin 0 → ℂ × ℂ) :
    ¬ HasDegree (fun _ : Fin 2 => superPlane) (fun _ : Fin 0 => superPlane)
      (rankOneProduct
        (fun i : Fin 2 => if (i : ℕ) = 0 then LinearMap.fst ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ)
        v) 0 := fun hd => by
  have h := mul_eq_zero_of_hasDegree_rankOneProduct _ _ hd (d₀ := 0) (d₁ := 1)
    (x₀ := (1, 0)) (x₁ := (0, 1)) (mem_superPlane_zero.2 rfl) (mem_superPlane_one.2 rfl)
    (by decide)
  simp at h

end ComplementaryLemmas.OpenClosedTFT

end
