/-
For invertible `z` the skein of the annulus has the relations of the circles already.
-/
import Canon.Homfly.AnnulusClosure.Tangle

/-!
# The relations of the circles for invertible `z`

## Main results

* `ComparisonTheorems.AnnulusClosure.circleRelations_eq_bot`: for invertible `z` the relations
  `D ⊔ O = δ D` hold in the skein of the annulus.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Homfly

/-- For invertible `z` the skein has the circle relations already. -/
theorem circleRelations_eq_bot {R : Type*} [CommRing R] (x v z : Rˣ) (δ : R) :
    circleRelations x v (z : R) δ = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨hδ, φ, D, D', hφ, h, h', ha, rfl⟩
  have hmem : Finsupp.single (Quot.mk _ D) ((↑v⁻¹ : R) - v) -
      Finsupp.single (Quot.mk _ D') (z : R) ∈ circleRelators Annulus.region v (z : R) :=
    ⟨φ, D, D', hφ, h, h', ha, rfl⟩
  have h1 : ((↑v⁻¹ : R) - v) • ClosedSkein.mk x v (z : R) D =
      (z : R) • ClosedSkein.mk x v (z : R) D' := by
    rw [← sub_eq_zero]
    refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Or.inr ?_))
    simpa [Finsupp.smul_single] using hmem
  have h2 : (z : R) • (ClosedSkein.mk x v (z : R) D' - δ • ClosedSkein.mk x v (z : R) D) = 0 := by
    rw [smul_sub, smul_smul, hδ, h1, sub_self]
  exact (Submodule.mem_bot R).2 (by simpa [smul_smul] using congrArg (fun c => (↑z⁻¹ : R) • c) h2)

end ComparisonTheorems.AnnulusClosure
