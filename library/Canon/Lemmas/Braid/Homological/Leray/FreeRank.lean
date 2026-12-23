import Canon.Lemmas.Braid.Homological.Leray.Assembly
import Canon.Lemmas.Braid.Homological.Leray.Linear
import Canon.Lemmas.Braid.Homological.Leray.SheetKernelFree

/-!
# The second homology of the Lawrence–Krammer cover is free of rank `n (n - 1) / 2`

For the disc with its `n` standard punctures, the second homology of the Lawrence–Krammer cover
is a free module of rank `n (n - 1) / 2` over the group ring `ℤ[ℤ × ℤ]` of the covering group:
the first half of Bigelow's Theorem 4.1.  Three results are put together here.

* Topology (`Braid.Leray.exists_addEquiv_sheetKernel`): the homology is the group
  `Braid.Leray.sheetKernel n` of combinations of sheets, the covering transformation `q` acting
  by the shift of sheets and `t` by minus the swap of sheets.
* Algebra (`Braid.Leray.exists_equiv_sheetKernel`): with these two actions, `sheetKernel n` is
  the free module of rank `n (n - 1) / 2`.
* `Braid.Leray.free_rank_coverHomology_of_equiv`: an additive isomorphism that carries the
  covering transformations to the multiplications by `q` and `t` is linear over the group ring.

## Main results

* `Braid.Leray.free_rank_coverHomology_standardPunctures`: the second homology of the cover is a
  free module of rank `n (n - 1) / 2`.
-/

namespace Braid

namespace Leray

open AlgebraicTopology CategoryTheory

/-- The coordinates of the standard punctures increase strictly. -/
theorem strictMono_standardCoord (n : ℕ) : StrictMono fun j : Fin n => standardCoord n j := by
  intro j k hjk
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h' : ((j : ℕ) : ℝ) < ((k : ℕ) : ℝ) := by exact_mod_cast hjk
  show (2 * ((j : ℕ) : ℝ) + 1 - n) / (n + 1) < (2 * ((k : ℕ) : ℝ) + 1 - n) / (n + 1)
  rw [div_lt_div_iff_of_pos_right hn]
  linarith

/-- **The second homology of the Lawrence–Krammer cover of the disc with its `n` standard
punctures is a free module of rank `n (n - 1) / 2`** over the group ring of the covering
group. -/
theorem free_rank_coverHomology_standardPunctures (n : ℕ) :
    Module.Free (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
        (coverHomology (standardPunctures n) 2) ∧
      Module.rank (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
        (coverHomology (standardPunctures n) 2) = (n.choose 2 : Cardinal) := by
  obtain ⟨Φ, hΦq, hΦt⟩ := exists_addEquiv_sheetKernel (strictMono_standardCoord n)
    fun j => abs_standardCoord_lt j.isLt
  obtain ⟨Ψ, hΨq, hΨt⟩ := exists_equiv_sheetKernel n
  refine free_rank_coverHomology_of_equiv (enumerates_standardPunctures n) 2 (Φ.trans Ψ.symm)
    (fun z => ?_) fun z => ?_
  · show Ψ.symm (Φ _) = _ • Ψ.symm (Φ z)
    rw [AddEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    rw [hΦq]
    exact ((hΨq _).trans (by rw [AddEquiv.apply_symm_apply])).symm
  · show Ψ.symm (Φ _) = _ • Ψ.symm (Φ z)
    rw [AddEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    rw [hΦt]
    exact ((hΨt _).trans (by rw [AddEquiv.apply_symm_apply])).symm

end Leray

end Braid
