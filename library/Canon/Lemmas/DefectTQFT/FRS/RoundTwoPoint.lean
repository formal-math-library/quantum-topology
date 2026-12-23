/-
The round sphere with two bulk fields as a two-point sphere.
-/
import Canon.DefectTQFT.FRS.TwoPointSheets
import Canon.Lemmas.DefectTQFT.FRS.FlatDouble
import Canon.Lemmas.DefectTQFT.FRS.RoundCut

/-!
# The round two-point sphere

The round sphere with fields at its poles is a two-point sphere by its own points, and its double,
two round spheres, is read by their own points.

## Main definitions

* `DefectTQFT.RoundSheets.sphereTwoPoint φ hφ`: the two-point sphere.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set DefectTQFT.FRS
open DefectTQFT.RoundSphere DefectTQFT.FlatDisc
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.RoundSheets

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
  (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))

/-- The round sphere with two fields at its poles, as a two-point sphere. -/
def sphereTwoPoint : TwoPointSphere A (l true) (r true) (l false) (r false)
    ⟨φ true, hφ true⟩ ⟨φ false, hφ false⟩ where
  sheet := spherePair φ hφ
  coord := RoundSheets.coord
  coord_smooth := contMDiff_coord
  coord_injective := coord_injective
  coord_range := range_coord
  coord_positive _ _ _ h := det3_coord h
  bulkEquiv := Equiv.refl Bool
  isEmpty_bdry := inferInstanceAs (IsEmpty Empty)
  bulk_pole b := by
    have hp : sqLength (0, 0, heightSign b) = 1 := by
      cases b <;> norm_num [sqLength, heightSign]
    refine ⟨((congrArg RoundSheets.coord (spaceMap_pole b)).symm.trans (coord_spaceMap hp)).trans
      rfl, 1 / 2, by norm_num, ?_⟩
    have h1 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) RoundSheets.coord (spaceMap (0, 0, heightSign b))
        ((1 / 2 : ℝ) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap (0, 0, heightSign b)
          (-heightSign b, 0, 0)) : ℝ × ℝ × ℝ) = (1 / 2 : ℝ) • (-heightSign b, 0, 0) :=
      (map_smul _ _ _).trans (congrArg ((1 / 2 : ℝ) • ·) (mfderiv_coord_spaceMap hp (by simp)))
    have key : ∀ x, x = spaceMap (0, 0, heightSign b) → ∀ u : EuclideanSpace ℝ (Fin 2),
        u = ((1 / 2 : ℝ) • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) spaceMap (0, 0, heightSign b)
          (-heightSign b, 0, 0) :) →
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) RoundSheets.coord x u : ℝ × ℝ × ℝ) =
          (1 / 2 : ℝ) • (-heightSign b, 0, 0) := by
      rintro _ rfl _ rfl
      exact h1
    refine (key _ (spaceMap_pole b).symm _ (mfderiv_spaceMap_pole b _)).trans ?_
    show ((1 / 2 : ℝ) * -heightSign b, (1 / 2 : ℝ) * 0, (1 / 2 : ℝ) * 0) =
      ((-(1 / 2 * side b), 0, 0) : ℝ × ℝ × ℝ)
    simp [side, heightSign]
  upper_field := ⟨rfl, rfl, rfl⟩
  lower_field := ⟨rfl, rfl, rfl⟩

/-- The two spheres of the double are read by their own points, the lower one being the
reflected sheet. -/
theorem isSphereDoubleCoord_sphereTwoPoint :
    IsSphereDoubleCoord (sphereTwoPoint φ hφ) (sphereDouble φ hφ)
      (Sum.elim (fun q => (0, spacePoint q)) fun q => (1, spacePoint q)) := by
  rintro (q | q)
  · refine Eq.trans ?_ (if_pos zero_lt_one).symm
    exact (congrArg (fun z => ((0 : Fin 2), spacePoint z)) (toSheet.symm_apply_apply q)).symm
  · refine Eq.trans ?_ (if_neg (by norm_num : ¬ (0 : ℝ) < -1)).symm
    have h : spacePoint (RoundSheets.flip q) =
        ((spacePoint q).1, -(spacePoint q).2.1, (spacePoint q).2.2) := by
      have hq := sqLength_spacePoint q
      conv_lhs => rw [← ofSpace_spacePoint q, RoundSheets.flip_ofSpace (hq.symm ▸ one_pos)]
      exact spacePoint_ofSpace (by simpa [sqLength] using hq)
    have key : ∀ z : ℝ × ℝ × ℝ, z = spacePoint (RoundSheets.flip q) →
        ((1 : Fin 2), spacePoint q) = (1, (z.1, -z.2.1, z.2.2)) := by
      rintro _ rfl
      rw [h]
      simp
    exact key _ (congrArg spacePoint (toSheet.symm_apply_apply _))

end DefectTQFT.RoundSheets

end
