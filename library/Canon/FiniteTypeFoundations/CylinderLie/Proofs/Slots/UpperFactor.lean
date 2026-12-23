/-
The upper factor over a cap is Lagrangian.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Factor.UpperLagrangian
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Forms

/-!
# Upper factors over caps

The product beside a Lagrangian cobordism to `F_0` creates no classes, so what lies above it in a
Lagrangian composite is Lagrangian.

## Main results

* `FiniteTypeFoundations.Slots.exists_upper_of_comp_tensor`.
-/

open TopManifold

noncomputable section

namespace FiniteTypeFoundations

namespace Slots

/-- **What lies over the product beside a cap in a Lagrangian class is Lagrangian.** -/
theorem exists_upper_of_comp_tensor {g f m : ℕ} {R : CobordismClass g (f + m)}
    {X₁ : LagrangianClass m 0} {Y : LagrangianClass g f}
    (h : CobordismClass.comp R
      (CobordismClass.tensor (Quot.mk _ (Cobordism.identity f)) X₁.1) = Y.1) :
    ∃ R' : LagrangianClass g (f + m), R'.1 = R ∧ withCap R' X₁ = Y := by
  obtain ⟨M, rfl⟩ := R.exists_rep
  obtain ⟨C, hC, hCL⟩ := X₁.2
  obtain ⟨N, hN⟩ := Cobordism.exists_isTensor (Cobordism.identity f) C
  obtain ⟨Z, hZ⟩ := Cobordism.exists_isComposite M N
  rw [← hC, CobordismClass.tensor_mk hN] at h
  replace h : Quot.mk _ Z = Y.1 := (CobordismClass.comp_mk hZ).symm.trans h
  obtain ⟨A, hA, hAL⟩ := Y.2
  have hM : M.IsLagrangian := Cobordism.IsLagrangian.upper_of_isComposite hZ
    (hAL.of_equivalent (Cobordism.equivalent_of_mk_eq (hA.trans h.symm)))
    (Cobordism.comap_top_idTensor hCL hN)
  refine ⟨⟨_, M, rfl, hM⟩, rfl, Subtype.ext ?_⟩
  show CobordismClass.comp (Quot.mk _ M)
    (CobordismClass.tensor (Quot.mk _ (Cobordism.identity f)) X₁.1) = Y.1
  rw [← hC, CobordismClass.tensor_mk hN]
  exact (CobordismClass.comp_mk hZ).trans h

end Slots

end FiniteTypeFoundations

end
