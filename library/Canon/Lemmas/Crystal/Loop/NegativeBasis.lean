/-
The crystal basis of the negative part from the outputs of the grand loop.
-/
import Canon.Lemmas.Crystal.CrystalImage
import Canon.Lemmas.Crystal.Loop.InfinityBasis
import Canon.Lemmas.Crystal.NegativeCrystalBasis

/-!
# `(L(∞), B(∞))` is a crystal basis of the negative part

From the outputs of the grand loop (`QuantumGroup.IntegrableModule.RootForm.LoopOutput`), the pair
`(L(∞), B(∞))` satisfies the conditions of a crystal basis of the negative part `f`
(`QuantumGroup.LusztigAlgebraB.IsCrystalBasis`), with the weight spaces of `f`: the lattice
`L(∞)` is spanned by the monomials `f̃_{i₁} ⋯ f̃_{iᵣ} 1`, each of which lies in a weight space.
The conditions are checked on the image of `B(∞)` in the quotient of `f` by `q L(∞)`.
-/

namespace QuantumGroup

open scoped Pointwise

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- `L(∞)` is the sum of its parts in the weight spaces of `f`. -/
theorem crystalLattice_eq_iSup_inf_weightSpace :
    crystalLattice C =
      ⨆ ν, crystalLattice C ⊓ (weightSpace C ν).restrictScalars Crystal.regularAtZero := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun ν => inf_le_left)
  rintro _ ⟨w, rfl⟩
  exact Submodule.mem_iSup_of_mem (LusztigFree.weight w)
    ⟨mono_mem_crystalLattice C w, mono_mem_weightSpace C w⟩

end LusztigAlgebraB

namespace IntegrableModule.RootForm

variable {I : Type*} {C : CartanDatum I}

/-- **The crystal basis of the negative part.**  From the outputs of the grand loop,
`(L(∞), B(∞))` is a crystal basis of the negative part `f`. -/
theorem LoopOutput.lusztigIsCrystalBasis (h : LoopOutput C) :
    LusztigAlgebraB.IsCrystalBasis C (LusztigAlgebraB.crystalLattice C)
      (LusztigAlgebraB.crystal C) := by
  rw [LusztigAlgebraB.isCrystalBasis_iff_ambient, LusztigAlgebraB.image_toAmbient_crystal]
  exact
    { lattice := h.lattice
      basis_indep := h.basis_indep
      basis_span := fun _ hx =>
        Crystal.mk_mem_span_monomialResidues (LusztigAlgebraB.kashiwaraF C) 1 hx
      basis_mem := by
        rintro b ⟨-, l, rfl⟩
        exact ⟨LusztigFree.weight l, _, LusztigAlgebraB.mono_mem_crystalLattice C l,
          LusztigAlgebraB.mono_mem_weightSpace C l, rfl⟩
      weight_sum := LusztigAlgebraB.crystalLattice_eq_iSup_inf_weightSpace C
      stable_e := fun i _ hx => h.kashiwaraE_mem_crystalLattice i hx
      stable_f := fun i _ hx => LusztigAlgebraB.kashiwaraF_mem_crystalLattice C i hx
      e_basis := fun i _ _ hb => h.e_basis i hb
      f_basis := fun i _ _ hb => LusztigAlgebraB.f_basis C i hb
      f_eq_iff := fun i _ _ _ _ hbx hby => h.f_eq_iff i hbx hby }

end IntegrableModule.RootForm

end QuantumGroup
