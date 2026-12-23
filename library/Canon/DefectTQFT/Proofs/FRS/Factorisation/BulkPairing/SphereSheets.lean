/-
The sheets of two-point spheres are the round sphere with two fields, up to isomorphism.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.SphereIso
import Canon.Lemmas.DefectTQFT.FRS.RoundTwoPoint

/-!
# The sheets of two-point spheres

A world sheet isomorphic to that of a two-point sphere has the coordinates carried along. So the
sheets of two-point spheres are the round sphere with the two fields at its poles.

## Main results

* `DefectTQFT.FRS.TwoPointSphere.exists_sheet_eq_iff_nonempty_iso`: these are all.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS.TwoPointSphere

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A]

/-- A world sheet isomorphic to that of a two-point sphere, with the coordinates carried along. -/
def ofIso {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
    (T : TwoPointSphere A i j i' j' φ φ') {X : WorldSheet k A} (f : WorldSheet.Iso X T.sheet) :
    TwoPointSphere A i j i' j' φ φ' where
  sheet := X
  coord := T.coord ∘ f.toDiffeomorph
  coord_smooth := T.coord_smooth.comp f.toDiffeomorph.contMDiff
  coord_injective := T.coord_injective.comp f.toDiffeomorph.injective
  coord_range := (f.toDiffeomorph.surjective.range_comp T.coord).trans T.coord_range
  coord_positive x u v h := by
    rw [mfderiv_comp_apply x (T.coord_smooth.mdifferentiableAt (by simp))
      (f.toDiffeomorph.mdifferentiable (by simp) x),
      mfderiv_comp_apply x (T.coord_smooth.mdifferentiableAt (by simp))
      (f.toDiffeomorph.mdifferentiable (by simp) x)]
    exact T.coord_positive _ _ _ ((isPositivePair_mfderiv_iff (f.preserves x)).2 h)
  bulkEquiv := T.bulkEquiv.trans f.bulkEquiv.symm
  isEmpty_bdry := have := T.isEmpty_bdry; f.bdryEquiv.isEmpty
  bulk_pole b := by
    obtain ⟨b', hb'⟩ : ∃ b', f.bulkEquiv b' = T.bulkEquiv b := f.bulkEquiv.surjective _
    obtain ⟨h, c, hc, hv⟩ := T.bulk_pole b
    obtain ⟨d, hd, hw⟩ := f.map_bulkVec b'
    rw [Equiv.trans_apply, ← hb', Equiv.symm_apply_apply]
    rw [← hb'] at h hv
    refine ⟨(congrArg T.coord (f.map_bulkPt b')).trans h, d * c, mul_pos hd hc, ?_⟩
    rw [mfderiv_comp_apply _ (T.coord_smooth.mdifferentiableAt (by simp))
      (f.toDiffeomorph.mdifferentiable (by simp) _)]
    have key : ∀ y, y = T.sheet.bulkPt (f.bulkEquiv b') → ∀ w : TangentSpace (𝓡∂ 2) y,
        tangentCoord w = d • tangentCoord (T.sheet.bulkVec (f.bulkEquiv b')) →
        T.rate w = (-(d * c * side b), (0 : ℝ), (0 : ℝ)) := by
      rintro _ rfl w hw
      refine (congrArg T.rate (show w = d • T.sheet.bulkVec (f.bulkEquiv b') from hw)).trans
        ((T.rate_smul d _).trans ((congrArg (d • ·) hv).trans ?_))
      show ((d * -(c * side b), d * 0, d * 0) : ℝ × ℝ × ℝ) = _
      simp [mul_assoc]
    exact key _ (f.map_bulkPt b') _ hw
  upper_field := by
    obtain ⟨b', hb'⟩ : ∃ b', f.bulkEquiv b' = T.bulkEquiv true := f.bulkEquiv.surjective _
    have hl := f.bulkLeft_eq b'
    have hr := f.bulkRight_eq b'
    have hf := f.bulkField_eq b'
    rw [hb'] at hl hr hf
    rw [Equiv.trans_apply, ← hb', Equiv.symm_apply_apply]
    exact ⟨hl.symm.trans T.upper_field.1, hr.symm.trans T.upper_field.2.1,
      hf.symm.trans T.upper_field.2.2⟩
  lower_field := by
    obtain ⟨b', hb'⟩ : ∃ b', f.bulkEquiv b' = T.bulkEquiv false := f.bulkEquiv.surjective _
    have hl := f.bulkLeft_eq b'
    have hr := f.bulkRight_eq b'
    have hf := f.bulkField_eq b'
    rw [hb'] at hl hr hf
    rw [Equiv.trans_apply, ← hb', Equiv.symm_apply_apply]
    exact ⟨hl.symm.trans T.lower_field.1, hr.symm.trans T.lower_field.2.1,
      hf.symm.trans T.lower_field.2.2⟩

variable {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
  (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))

/-- **The sheets of two-point spheres are exactly the world sheets isomorphic to the round sphere
with the two fields at its poles.** -/
theorem exists_sheet_eq_iff_nonempty_iso (X : WorldSheet k A) :
    (∃ T : TwoPointSphere A (l true) (r true) (l false) (r false) ⟨φ true, hφ true⟩
      ⟨φ false, hφ false⟩, T.sheet = X) ↔
      Nonempty (WorldSheet.Iso X (RoundSheets.spherePair φ hφ)) :=
  ⟨fun ⟨T, h⟩ => h ▸ (T.exists_iso (RoundSheets.sphereTwoPoint φ hφ)).nonempty,
    fun ⟨f⟩ => ⟨(RoundSheets.sphereTwoPoint φ hφ).ofIso f, rfl⟩⟩

end DefectTQFT.FRS.TwoPointSphere

end
