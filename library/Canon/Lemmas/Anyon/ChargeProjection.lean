/-
Completeness of the charge projections and the vacuum projection of a dual pair.
-/
import Canon.Anyon.MeasurementOnly.Charge
import Canon.Lemmas.TensorCat.Measurement.Local

/-!
# Charge projections: completeness and the vacuum channel of a dual pair

* `Anyon.sum_chargeProj`: the charge projections of an object add up to the identity.
* `Anyon.chargeProj_unit_eq`: on `a ⊗ b`, `b` dual to the simple `a`, the vacuum projection is
  `u† ≫ u` for a unit vector `u : 𝟙 ⟶ a ⊗ b`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- The charge projections of an object add up to the identity. -/
theorem sum_chargeProj [Fintype (SimpleClass C)] (X : C) :
    ∑ c : SimpleClass C, chargeProj c X = 𝟙 X := by
  obtain ⟨d⟩ := nonempty_isometricDecomposition X
  refine d.hom_ext fun a => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single (d.cls a)
    (fun c _ hc => comp_chargeProj_of_ne hc.symm _) (fun h => absurd (Finset.mem_univ _) h),
    comp_chargeProj, Category.comp_id]

omit [DaggerCategory C] [IsCStarFusion C] in
/-- The representative of the vacuum class is isomorphic to the unit object. -/
theorem nonempty_unit_out_iso : Nonempty ((SimpleClass.unit ℂ C).out ≅ 𝟙_ C) := by
  have := IsFusion.simple_unit ℂ C
  exact SimpleClass.nonempty_out_mk_iso (𝟙_ C)

/-- The vacuum projection of a simple object and its dual is the projection on the line of a unit
vector of `𝟙 ⟶ a ⊗ b`. -/
theorem chargeProj_unit_eq {a b : C} [Simple a] (p : ExactPairing a b) {u : 𝟙_ C ⟶ a ⊗ b}
    (hu : u ≫ dagger u = 𝟙 (𝟙_ C)) :
    chargeProj (SimpleClass.unit ℂ C) (a ⊗ b) = dagger u ≫ u := by
  obtain ⟨e⟩ := nonempty_unit_out_iso (C := C)
  refine (chargeProj_unique _ _ (fun f => ?_) fun d hd f => ?_).symm
  · obtain ⟨c, hc⟩ := Measurement.exists_eq_smul_of_ne_zero p
      (Measurement.ne_zero_of_isometry hu) (e.inv ≫ f)
    have hf : f = c • (e.hom ≫ u) := by rw [← Linear.comp_smul, ← hc, Iso.hom_inv_id_assoc]
    rw [hf, Linear.smul_comp, Category.assoc, reassoc_of% hu]
  · have h : (f ≫ dagger u) ≫ e.inv = 0 := SimpleClass.hom_out_eq_zero_of_ne hd _
    rw [Preadditive.IsIso.comp_right_eq_zero] at h
    rw [← Category.assoc, h, Limits.zero_comp]

end Anyon
