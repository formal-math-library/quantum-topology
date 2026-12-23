import Canon.CategoryTheory.Monoidal.Fusion.SVec

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory
open PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

namespace SVecSanity

/-- Killer row (the sign): `b(1, 1) = -1`. -/
theorem superSign_one_one : superSign.b 1 1 = -1 := by decide

/-- The sign is `1` whenever a degree is `0`. -/
theorem superSign_of_zero (x : ZMod 2) : superSign.b 0 x = 1 ∧ superSign.b x 0 = 1 := by
  revert x; decide

/-- `Rep(ℤ/2)`'s sign is `1` at `(1, 1)`: the two carriers differ exactly there. -/
theorem trivialSign_one_one : trivialSign.b 1 1 = 1 := rfl

/-- Killer row (the odd line): its one basis vector has degree `1`. -/
theorem odd_deg : SVecFD.odd.deg PUnit.unit = 1 := rfl

/-- Killer row (the braiding's sign at `(odd, odd)`): `c_{f,f} = -𝟙`. -/
theorem braiding_odd : (β_ SVecFD.odd SVecFD.odd).hom = -𝟙 (SVecFD.odd ⊗ SVecFD.odd) := by
  refine Subtype.ext ?_
  rw [GMat.braiding_hom_val, GMat.neg_val, GMat.id_val]
  refine HMat.hom_ext fun ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ => ?_
  have hc : GMat.bc superSign 1 1 = -1 := by simp only [GMat.bc, superSign]; norm_num
  change _ = -((𝟙 (SVecFD.odd ⊗ SVecFD.odd).X :
    (SVecFD.odd ⊗ SVecFD.odd).X ⟶ (SVecFD.odd ⊗ SVecFD.odd).X) _ _)
  simp [HMat.wperm, HMat.id_apply, hc]

/-- Killer row (the twist): `θ_f = -𝟙`. -/
theorem twist_odd : (BalancedCategory.twist SVecFD.odd).hom = -𝟙 SVecFD.odd := by
  refine Subtype.ext ?_
  rw [GMat.twist_hom_val, GMat.neg_val, GMat.id_val]
  refine HMat.hom_ext fun ⟨⟩ ⟨⟩ => ?_
  have hc : GMat.bc superSign 1 1 = -1 := by simp only [GMat.bc, superSign]; norm_num
  change _ = -((𝟙 SVecFD.odd.X : SVecFD.odd.X ⟶ SVecFD.odd.X) _ _)
  simp [HMat.wperm, HMat.id_apply, hc]

/-- `-𝟙 ≠ 𝟙` on `f ⊗ f` (`𝟙 ≠ 0` there and `2 ≠ 0` in `ℂ`). -/
theorem neg_one_ne_one_odd : (-𝟙 (SVecFD.odd ⊗ SVecFD.odd)) ≠ 𝟙 _ := fun h => by
  have hs : Simple (SVecFD.odd ⊗ SVecFD.odd) := Simple.of_iso SVecFD.oddSq
  have h2 : (2 : ℂ) • 𝟙 (SVecFD.odd ⊗ SVecFD.odd) = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact id_nonzero _ ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

/-- The braiding of `sVec` is not the bosonic one. -/
theorem braiding_odd_ne_one : (β_ SVecFD.odd SVecFD.odd).hom ≠ 𝟙 _ := by
  rw [braiding_odd]; exact neg_one_ne_one_odd

/-- The label-free object of `sVec` (the zero object). -/
abbrev zeroObj : SVecFD := ⟨⟨PEmpty⟩, PEmpty.elim⟩

/-- Empty case: the label-free object is transparent. -/
theorem transparent_zero : IsTransparent zeroObj := SVecFD.transparent _

/-- Smallest case: the odd line is simple. -/
theorem simple_odd : Simple SVecFD.odd := inferInstance

/-- Smallest case: the odd line is transparent, and `sVec` is symmetric there. -/
theorem monodromy_odd :
    (β_ SVecFD.odd SVecFD.odd).hom ≫ (β_ SVecFD.odd SVecFD.odd).hom = 𝟙 _ :=
  SymmetricCategory.symmetry _ _

#print axioms superSign_one_one
#print axioms odd_deg
#print axioms braiding_odd
#print axioms twist_odd
#print axioms braiding_odd_ne_one

end SVecSanity
