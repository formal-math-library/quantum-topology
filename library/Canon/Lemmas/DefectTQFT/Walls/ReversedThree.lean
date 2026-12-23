/-
The reverse of the pointed category of `ℤ/3` keeps the objects and loses the twist.
-/
import Canon.Lemmas.DefectTQFT.Walls.TransparentWitt
import Canon.Lemmas.TensorCat.RevBraided
import Canon.Lemmas.TensorCat.SurfaceDefectModels

/-!
# `ℤ/3` with the reversed braiding and the old twist

* `DefectTQFT.ReversedThree.pair`: the transparent pairing, read on the category with the reversed
  braiding.
* `DefectTQFT.ReversedThree.not_isTwist`: the twist of `ℤ/3` is none for the reversed braiding.
-/

noncomputable section

namespace DefectTQFT.ReversedThree

open CategoryTheory MonoidalCategory TensorCat groupCohomology
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open SurfaceDefectModels (three gen)

/-- The category with the reversed braiding. -/
abbrev C : Type 1 :=
  RevBraided three.carrier

/-- The twist of `ℤ/3`, read on the category with the reversed braiding. -/
abbrev theta : 𝟭 C ≅ 𝟭 C :=
  pivotalTwist three.carrier pivotalIso pivotalIso_naturality

/-- The transparent pairing, read on the category with the reversed braiding. -/
abbrev pair : C × three.carrier ⥤ DrinfeldCenter three.carrier :=
  SurfaceDefectModels.pair three.carrier

instance : pair.Monoidal :=
  (inferInstance : (SurfaceDefectModels.pair three.carrier).Monoidal)

/-- The old twist is no twist for the reversed braiding. -/
theorem not_isTwist : ¬ IsTwist theta := by
  intro h
  have hC : IsTwist (pivotalTwist three.carrier pivotalIso pivotalIso_naturality) :=
    isTwist_pivotalTwist _
  let θ := pivotalTwist three.carrier pivotalIso pivotalIso_naturality
  have h1 : (β_ gen gen).inv ≫ (β_ gen gen).inv ≫ (θ.hom.app gen ⊗ₘ θ.hom.app gen) =
      (β_ gen gen).hom ≫ (β_ gen gen).hom ≫ (θ.hom.app gen ⊗ₘ θ.hom.app gen) :=
    (h gen gen).symm.trans (hC gen gen)
  simp only [← Category.assoc] at h1
  rw [cancel_mono, ← cancel_epi ((β_ gen gen).hom ≫ (β_ gen gen).hom)] at h1
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id] at h1
  -- four crossings of the generator with itself are the identity only if `ω ^ 4 = 1`
  let z : ℂˣ := VecG.cyclicThreeComplex.1.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  have hd : (β_ gen gen).hom ≫ (β_ gen gen).hom = ((z * z : ℂˣ) : ℂ) • 𝟙 (gen ⊗ gen) :=
    VecG.double_braiding_single _ _
  simp only [hd, Linear.comp_smul, Category.comp_id, smul_smul] at h1
  have h2 : ((z * z * (z * z) : ℂˣ) : ℂ) = 1 := by
    have h3 : (1 : ℂ) = ((z * z : ℂˣ) : ℂ) * ((z * z : ℂˣ) : ℂ) *
        VecG.mat (𝟙 (gen ⊗ gen)) (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) :=
      (VecG.mat_id_apply_self (gen ⊗ gen) (PUnit.unit, PUnit.unit)).symm.trans (congrArg
        (fun f => VecG.mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) h1)
    rw [Units.val_mul]
    exact (h3.trans ((congrArg (_ * ·) (VecG.mat_id_apply_self (gen ⊗ gen) _)).trans
        (mul_one _))).symm
  have h4 : z * z * (z * z) = 1 := Units.ext h2
  simp only [z, VecG.cyclicThreeComplex_braid, ← pow_add] at h4
  rw [← pow_zero VecG.cubeRootUnit, VecG.cubeRootUnit_pow_eq_pow_iff] at h4
  revert h4
  decide

end DefectTQFT.ReversedThree

end
