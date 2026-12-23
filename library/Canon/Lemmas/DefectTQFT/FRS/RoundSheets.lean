/-
The double of the two-point world sheet on the round sphere.
-/
import Canon.DefectTQFT.FRS.Double
import Canon.Lemmas.DefectTQFT.FRS.RoundSpherePair

/-!
# The double of the round sphere

The double of the round sphere with two bulk insertions is two round spheres: the upper one lies
over the sheet by the identity and the lower one by the reflection in the plane `y = 0`.

## Main definitions

* `DefectTQFT.RoundSheets.sphereDouble φ hφ`: the double of the sphere with two insertions.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory MonObj BordismB DGGPR Set AlgebraicTopology
open DefectTQFT.RoundSphere DefectTQFT.FRS

noncomputable section

universe w v u

namespace DefectTQFT.RoundSheets

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {l r : Bool → C}

/-- The double of the sphere with two bulk insertions: two round spheres. -/
def sphereDouble (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b)) :
    Double (spherePair φ hφ) where
  height _ := 1
  isBoundaryDefining :=
    { contMDiff := contMDiff_const
      nonneg := fun _ => zero_le_one
      eq_zero_iff := fun x => iff_of_false one_ne_zero (notMem_boundary_sheet x)
      mfderiv_ne_zero := fun x hx => absurd hx (notMem_boundary_sheet x) }
  surface := doubleSurface l r
  incl := incl
  contMDiff_incl := contMDiff_incl
  injective_incl := by
    rintro (p | p) (q | q) h
    · exact congrArg Sum.inl (toSheet.injective (congrArg Prod.fst h))
    · have h2 : (1 : ℝ) = -1 := congrArg Prod.snd h
      norm_num at h2
    · have h2 : (-1 : ℝ) = 1 := congrArg Prod.snd h
      norm_num at h2
    · exact congrArg Sum.inr (flip.injective (toSheet.injective (congrArg Prod.fst h)))
  injective_mfderiv_incl := injective_mfderiv_incl
  range_incl := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨p | p, h⟩
      · obtain rfl : (1 : ℝ) = t := congrArg Prod.snd h
        exact one_pow 2
      · obtain rfl : (-1 : ℝ) = t := congrArg Prod.snd h
        exact neg_one_sq
    · intro h
      rcases sq_eq_one_iff.1 h with rfl | rfl
      · exact ⟨Sum.inl (toSheet.symm x), Prod.ext (toSheet.apply_symm_apply x) rfl⟩
      · exact ⟨Sum.inr (flip.symm (toSheet.symm x)), Prod.ext
          ((congrArg toSheet (flip.apply_symm_apply _)).trans (toSheet.apply_symm_apply x)) rfl⟩
  upper_orientation := by
    rintro (p | p) h
    · exact preservesAt_fst_inl p
    · exact absurd (show (0 : ℝ) < -1 from h) (by norm_num)
  lower_orientation := by
    rintro (p | p) h
    · exact absurd (show (1 : ℝ) < 0 from h) (by norm_num)
    · exact preservesAt_fst_inr p
  lagrangian_eq := by
    have h : Subsingleton (singularCohomologyB ℝ (S2 ⊕ S2) ℝ 1) := inferInstance
    exact SetLike.ext fun a => iff_of_true ((h.elim a 0) ▸ zero_mem _) ((h.elim a 0) ▸ zero_mem _)
  marks_bulk b above := by
    cases above
    · exact ⟨MarkedPoint.inr (poleMark false r b), Or.inr ⟨_, ⟨b, rfl⟩, rfl⟩,
        Prod.ext (congrArg toSheet (flip_polePt b)) (show (-1 : ℝ) = -1 * Real.sqrt 1 by simp),
        rfl, rfl, isPositivePair_below b⟩
    · exact ⟨MarkedPoint.inl (poleMark false l b), Or.inl ⟨_, ⟨b, rfl⟩, rfl⟩,
        Prod.ext rfl (show (1 : ℝ) = 1 * Real.sqrt 1 by simp),
        rfl, rfl, isPositivePair_above b⟩
  marks_bulk_opposite b m hm m' hm' h1 h1' h2 h2' := by
    rcases hm with ⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨_, ⟨a, rfl⟩, rfl⟩
    swap
    · exact absurd (show (0 : ℝ) < -1 from h2) (by norm_num)
    rcases hm' with ⟨_, ⟨a', rfl⟩, rfl⟩ | ⟨_, ⟨a', rfl⟩, rfl⟩
    · exact absurd (show (1 : ℝ) < 0 from h2') (by norm_num)
    obtain rfl : a = b := polePt_injective (toSheet.injective h1)
    obtain rfl : a' = a :=
      polePt_injective (toSheet.injective ((congrArg toSheet (flip_polePt a')).symm.trans h1'))
    exact ⟨1, one_pos, tangentCoord_below a'⟩
  marks_bdry b := b.elim
  marks_over := by
    rintro _ (⟨_, ⟨b, rfl⟩, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩)
    · exact Or.inl ⟨b, rfl⟩
    · exact Or.inl ⟨b, (congrArg toSheet (flip_polePt b)).symm⟩

end DefectTQFT.RoundSheets

end
