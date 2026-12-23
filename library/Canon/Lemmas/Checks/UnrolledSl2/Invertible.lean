/-
The invertible weight modules of the unrolled quantum group of `sl(2)`.
-/
import Canon.Lemmas.Checks.UnrolledSl2.SimpleModules
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# The invertible weight modules of `U_q^H sl(2)` at `q = exp (π i / r)`

For `r ≥ 2` the weight modules with an inverse for the tensor product are the one-dimensional
modules `ℂ^H_(k r)`, and those of degree zero are the modules `σ ^ k`. So the powers of `σ` are
not a choice: they are all the invertible objects in degree zero.

## Main results

* `Checks.UnrolledSl2.exists_tensor_iso_unit_iff`: the invertible weight modules.
* `Checks.UnrolledSl2.exists_iso_sigmaModule_iff`: the invertible weight modules of degree zero.
-/

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.UnrolledSl2

namespace Checks.UnrolledSl2

variable {r : ℕ} [NeZero r]

/-- For `r ≥ 2` a weight module is invertible for the tensor product exactly when it is one of the
modules `ℂ^H_(k r)`. -/
theorem exists_tensor_iso_unit_iff (hr : 2 ≤ r) (V : WeightModuleB r) :
    (∃ W : WeightModuleB r, Nonempty (V ⊗ W ≅ 𝟙_ (WeightModuleB r))) ↔
      ∃ k : ℤ, Nonempty (V ≅ oneDimModule r k) := by
  have hr0 : r ≠ 0 := NeZero.ne r
  constructor
  · rintro ⟨W, ⟨e⟩⟩
    have h1 : Module.finrank ℂ V.obj.V * Module.finrank ℂ W.obj.V = 1 := by
      have h2 := finrank_eq_of_fdRep_iso ((isWeightModule r).ι.mapIso e)
      rw [← Module.finrank_tensorProduct]
      exact h2.trans (Module.finrank_self ℂ)
    have hV : Module.finrank ℂ V.obj.V = 1 := Nat.eq_one_of_mul_eq_one_right h1
    have : Nontrivial V.obj.V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    have hsimple : IsSimpleModule ℂ V.obj.V := isSimpleModule_iff_finrank_eq_one.mpr hV
    obtain ⟨n, lam, h, hn, -, -, ⟨e'⟩⟩ :=
      exists_highestWeight_iso V fun U _ => eq_bot_or_eq_top U
    have hn1 : n = 1 := by
      have h3 := finrank_eq_of_fdRep_iso e'
      rw [hV, Module.finrank_fin_fun] at h3
      exact h3.symm
    subst hn1
    have h4 : CGP.qBrace r lam = 0 := by
      have h5 : CGP.qBrace r 1 ≠ 0 := CGP.QBrace.one_ne_zero hr
      rw [hwCoeff, div_eq_zero_iff, or_iff_left (pow_ne_zero 2 h5)] at h
      simpa using (mul_eq_zero.mp h).resolve_left (by simpa using h5)
    obtain ⟨k, rfl⟩ := (CGP.QBrace.eq_zero_iff hr0 _).mp h4
    exact ⟨k, ⟨ObjectProperty.isoMk _ e'⟩⟩
  · rintro ⟨k, ⟨e⟩⟩
    obtain ⟨e1⟩ := nonempty_tensor_oneDim_iso hr0 (hwCoeff_intCast_mul_one hr0 k) (-k) rfl
      (hwCoeff_intCast_mul_one hr0 (-k)) (lam' := 0) (by push_cast; ring)
      (by simpa using hwCoeff_intCast_mul_one hr0 0)
    obtain ⟨e2⟩ := nonempty_oneDim_zero_iso_unit (r := r) rfl
      (by simpa using hwCoeff_intCast_mul_one hr0 0)
    exact ⟨oneDimModule r (-k), ⟨whiskerRightIso e _ ≪≫ ObjectProperty.isoMk _ (e1 ≪≫ e2)⟩⟩

omit [NeZero r] in
/-- Isomorphic weight modules have the same degrees. -/
theorem hasDegree_of_iso {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} {V W : WeightModuleB r}
    (e : V ≅ W) (hV : WeightModuleB.hasDegree r g V) : WeightModuleB.hasDegree r g W := by
  intro μ hμ
  obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
  have h1 : V.obj.ρ H (e.inv.hom.1 w) = μ • e.inv.hom.1 w := by
    have h2 := LinearMap.congr_fun (e.inv.hom.2 H) w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hw.apply_eq_smul, map_smul] at h2
    exact h2.symm
  have h3 : e.hom.hom.1 (e.inv.hom.1 w) = w :=
    LinearMap.congr_fun (congrArg (fun f : W ⟶ W => f.hom.1) e.inv_hom_id) w
  refine hV μ (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 h1, fun h0 => hw.2 ?_⟩)
  rw [← h3, h0, map_zero]

/-- For `r ≥ 2` the invertible weight modules of degree zero are the modules `σ ^ k`. -/
theorem exists_iso_sigmaModule_iff (hr : 2 ≤ r) (V : WeightModuleB r) :
    (∃ k : ℤ, Nonempty (V ≅ sigmaModule r k)) ↔
      (∃ W : WeightModuleB r, Nonempty (V ⊗ W ≅ 𝟙_ (WeightModuleB r))) ∧
        WeightModuleB.hasDegree r 0 V := by
  rw [exists_tensor_iso_unit_iff hr]
  -- the degree of `ℂ^H_(m r)` is the class of `m r`
  have hdeg : ∀ m : ℤ, WeightModuleB.hasDegree r 0 (oneDimModule r m) ↔ Even (m * r) := by
    intro m
    have h1 : WeightModuleB.hasDegree r 0 (oneDimModule r m) ↔
        ((m * r : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = 0 := by
      refine ⟨fun h => h _ ((hasEigenvalue_highestWeightRep_H_iff _ _).2 ⟨0, by simp⟩),
        fun h μ hμ => ?_⟩
      obtain ⟨j, rfl⟩ := (hasEigenvalue_highestWeightRep_H_iff _ μ).1 hμ
      rw [show ((j : Fin 1) : ℕ) = 0 by omega]
      simpa using h
    rw [h1, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨a, ha⟩
      rw [zsmul_eq_mul] at ha
      exact ⟨a, by rw [← mul_two]; exact_mod_cast ha.symm⟩
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      rw [zsmul_eq_mul, mul_two]
      exact_mod_cast ha.symm
  constructor
  · rintro ⟨k, ⟨e⟩⟩
    refine ⟨⟨_, ⟨e⟩⟩, hasDegree_of_iso e.symm ((hdeg _).mpr ?_)⟩
    split_ifs with h
    · exact ((Int.even_coe_nat r).mpr h).mul_left k
    · exact (even_two_mul k).mul_right _
  · rintro ⟨⟨m, ⟨e⟩⟩, hV⟩
    have hm := (hdeg m).mp (hasDegree_of_iso e hV)
    by_cases h : Even r
    · exact ⟨m, ⟨e ≪≫ eqToIso (by rw [sigmaModule, if_pos h])⟩⟩
    · obtain ⟨k, hk⟩ : Even m :=
        (Int.even_mul.mp hm).resolve_right fun h' => h ((Int.even_coe_nat r).mp h')
      exact ⟨k, ⟨e ≪≫ eqToIso (by rw [sigmaModule, if_neg h, hk, two_mul])⟩⟩

end Checks.UnrolledSl2
