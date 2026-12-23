/-
The trace of the fourth power of the surface weight of a simple datum is not zero.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Average.UnitEnd
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.Adjoint
import Canon.Lemmas.TensorCat.EndScalar

/-!
# `tr ψ⁴` of a simple datum in a fusion category

The weight of the unit object of `C_A` is `ψ⁴`, it pairs non-trivially with some endomorphism of
`A` in `C`, and averaging makes that endomorphism a scalar without changing the pairing.

* `DefectTQFT.SpecialOrbifoldDatum.IsSimple.ribbonTrace_psi_ne_zero`,
  `DefectTQFT.SpecialOrbifoldDatum.IsSimple.endScalar_psi_ne_zero`: the trace is not zero.
* `DefectTQFT.SpecialOrbifoldDatum.IsSimple.sqrtDim_ne_zero`: nor is `sqrtDim r` for `r ≠ 0`.
-/

universe w v u

noncomputable section

namespace DefectTQFT.SpecialOrbifoldDatum

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}

variable (D) in
/-- The weight of the unit object is `ψ⁴`. -/
theorem weightSq_unitObject :
    D.unitObject.weightSq = D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom := by
  have hg : IsCentralEnd (D.psi.hom ≫ D.psi.hom) := D.isCentralEnd_psi.comp D.isCentralEnd_psi
  change actLeftBy (MonObj.mul : D.A ⊗ D.A ⟶ D.A) _ ≫
    actRightBy (MonObj.mul : D.A ⊗ D.A ⟶ D.A) _ = _
  rw [actLeftBy_mul hg, actRightBy_mul hg, Category.assoc]

variable [IsAlgClosed k] [TensorCat.IsFusion k C]

/-- The trace of `ψ⁴` of a simple datum in a fusion category is not zero. -/
theorem IsSimple.ribbonTrace_psi_ne_zero (hD : D.IsSimple) :
    TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom) ≠ 0 := by
  rw [← D.weightSq_unitObject]
  have hW : D.unitObject.weightSq ≠ 0 := fun h => hD.1 ((Limits.IsZero.iff_id_eq_zero _).2 (by
    rw [D.weightSq_unitObject] at h
    have e := (D.psi ≪≫ D.psi ≪≫ D.psi ≪≫ D.psi).hom_inv_id
    simp only [Iso.trans_hom] at e
    rw [← e, h]
    exact Limits.zero_comp))
  obtain ⟨q, hq⟩ := TensorCat.exists_ribbonTrace_comp_ne_zero k θ hW
  rw [TensorCat.ribbonTrace_comm, ← CrossingObject.ribbonTrace_averageMap] at hq
  obtain ⟨c, hc⟩ := hD.bijective_algebraMap_unitObject.2 (CrossingObject.averageMap q)
  intro h0
  refine hq ?_
  rw [← hc, Algebra.algebraMap_eq_smul_one]
  change TensorCat.ribbonTrace θ ((c • 𝟙 D.unitObject.X) ≫ D.unitObject.weightSq) = 0
  rw [Linear.smul_comp, Category.id_comp, TensorCat.ribbonTrace_smul]
  exact (congrArg (c • ·) h0).trans (smul_zero c)

/-- The scalar of the trace of `ψ⁴` of a simple datum is not zero. -/
theorem IsSimple.endScalar_psi_ne_zero (hD : D.IsSimple) :
    TensorCat.endScalar k
      (TensorCat.ribbonTrace θ (D.psi.hom ≫ D.psi.hom ≫ D.psi.hom ≫ D.psi.hom)) ≠ 0 :=
  fun h => hD.ribbonTrace_psi_ne_zero
    ((TensorCat.endScalar_eq_zero_iff TensorCat.IsFusion.unit_end _).1 h)

/-- The square root of the dimension of `C_A` of a simple datum is not zero. -/
theorem IsSimple.sqrtDim_ne_zero (hD : D.IsSimple) {r : k} (hr : r ≠ 0) : D.sqrtDim r ≠ 0 :=
  div_ne_zero hr (mul_ne_zero (Units.ne_zero _) hD.endScalar_psi_ne_zero)

end DefectTQFT.SpecialOrbifoldDatum

end
