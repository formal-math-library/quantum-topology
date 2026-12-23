/-
Two-point spheres with the same fields are isomorphic world sheets.
-/
import Canon.DefectTQFT.FRS.Symmetry
import Canon.DefectTQFT.FRS.TwoPointSheets
import Canon.DefectTQFT.Proofs.FRS.DoubleExists
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CutSheet.Maps
import Canon.Lemmas.DefectTQFT.Manifold.RegionLift
import Canon.Lemmas.DefectTQFT.FRS.RoundCap

/-!
# Two-point spheres by their coordinates

The coordinates of a two-point sphere are immersed and tell positive pairs by a determinant.  So
two such spheres with the same fields are isomorphic by the map which keeps the coordinates.

## Main results

* `DefectTQFT.FRS.TwoPointSphere.injective_mfderiv_coord`: the coordinates are immersed.
* `DefectTQFT.FRS.TwoPointSphere.exists_iso`: the isomorphism.
-/

open CategoryTheory RibbonGraphB Set
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.FRS.TwoPointSphere

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {i j i' j' : C} {φ : bulkFields k A i j} {φ' : bulkFields k A i' j'}
  (T T' : TwoPointSphere A i j i' j' φ φ')

/-- The differential of the coordinates. -/
def rate {x : T.sheet.carrier} (v : TangentSpace (𝓡∂ 2) x) : ℝ × ℝ × ℝ :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) T.coord x v

theorem rate_smul {x : T.sheet.carrier} (c : ℝ) (v : TangentSpace (𝓡∂ 2) x) :
    T.rate (c • v) = c • T.rate v :=
  map_smul _ c v

theorem coord_mem (x : T.sheet.carrier) : T.coord x ∈ roundSphere :=
  T.coord_range ▸ mem_range_self x

theorem eq_zero_of_rate {x : T.sheet.carrier} {v : TangentSpace (𝓡∂ 2) x} (h : T.rate v = 0) :
    v = 0 := by
  by_contra hv
  obtain ⟨u, hu, -⟩ := exists_isPositivePair T.sheet.orientation x hv
  have h2 : 0 < det3 (T.coord x) (T.rate u) (T.rate v) := T.coord_positive x u v hu
  simp [h, det3] at h2

/-- The coordinates are immersed. -/
theorem injective_mfderiv_coord (x : T.sheet.carrier) :
    Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) T.coord x) := fun u v e => by
  refine sub_eq_zero.1 (T.eq_zero_of_rate (v := u - v) ?_)
  show mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) T.coord x (u - v) = 0
  rw [map_sub, e, sub_self]

/-- A pair with positive determinant after the point is positive. -/
theorem isPositivePair_of_det3 {x : T.sheet.carrier} (u v : TangentSpace (𝓡∂ 2) x)
    (h : 0 < det3 (T.coord x) (T.rate u) (T.rate v)) :
    IsPositivePair T.sheet.orientation x u v := by
  obtain ⟨σ, hσ0, hσ⟩ := exists_sign_isPositivePair T.sheet.orientation x
  by_contra hn
  rw [hσ, not_lt] at hn
  rcases hn.lt_or_eq with hn | hn
  · have h' : IsPositivePair T.sheet.orientation x v u := by
      rw [hσ, area_swap]
      nlinarith
    have h2 : 0 < det3 (T.coord x) (T.rate v) (T.rate u) := T.coord_positive x v u h'
    simp only [det3] at h h2
    linarith
  · -- the vectors are dependent
    have hv : v ≠ 0 := by
      rintro rfl
      rw [show T.rate (0 : TangentSpace (𝓡∂ 2) x) = 0 from map_zero _] at h
      simp [det3] at h
    obtain ⟨w, hw, -⟩ := exists_isPositivePair T.sheet.orientation x hv
    have hwv := (hσ w v).1 hw
    have harea : area (tangentCoord u) (tangentCoord v) = 0 :=
      (mul_eq_zero.1 hn).resolve_left hσ0
    have hne : area (tangentCoord w) (tangentCoord v) ≠ 0 := right_ne_zero_of_mul hwv.ne'
    set b := area (tangentCoord w) (tangentCoord u) / area (tangentCoord w) (tangentCoord v)
    have hu : u = b • v := by
      have key : ∀ i : Fin 2, tangentCoord u i = b * tangentCoord v i := fun i => by
        simp only [area] at harea hne
        simp only [b, area]
        fin_cases i <;> field_simp <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
          first
          | linear_combination tangentCoord w 0 * harea
          | linear_combination tangentCoord w 1 * harea
      exact PiLp.ext fun i => key i
    rw [hu, T.rate_smul] at h
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
    linarith

/-- A two-point sphere has no boundary. -/
theorem notMem_boundary (x : T.sheet.carrier) : x ∉ (𝓡∂ 2).boundary T.sheet.carrier := by
  have hd : ∀ y, Function.Injective
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) RoundSheets.coord y) := fun y u v e => by
    have hc : ∀ w : TangentSpace (𝓡∂ 2) y, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) RoundSheets.spaceMap
        (RoundSheets.coord y) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ × ℝ) RoundSheets.coord y w) = w :=
      fun w => by
        refine (mfderiv_comp_apply y ((RoundSheets.contMDiffAt_spaceMap
          (RoundSheets.sqLength_coord y ▸ one_pos)).mdifferentiableAt (by simp))
          (RoundSheets.contMDiff_coord.mdifferentiableAt (by simp)) w).symm.trans ?_
        rw [show RoundSheets.spaceMap ∘ RoundSheets.coord = id from
          funext RoundSheets.spaceMap_coord, mfderiv_id]
        rfl
    rw [← hc u, e, hc]
  obtain ⟨g, -⟩ := Manifold.exists_diffeomorph_comp_eq RoundSheets.contMDiff_coord
    RoundSheets.coord_injective hd T.coord_smooth T.coord_injective T.injective_mfderiv_coord
    (Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞)
    (by rw [Diffeomorph.coe_refl, image_id, RoundSheets.range_coord, T.coord_range]; rfl)
  obtain ⟨y, rfl⟩ := g.surjective x
  refine fun hy => RoundSheets.notMem_boundary_sheet y ?_
  have hy' : y ∈ ⇑g ⁻¹' (𝓡∂ 2).boundary T.sheet.carrier := hy
  rwa [IsLocalDiffeomorph.preimage_boundary (by simp) g.isLocalDiffeomorph] at hy'

variable {T T'} in
/-- A map that keeps the coordinates keeps their differentials. -/
theorem rate_mfderiv {g : T.sheet.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ T'.sheet.carrier}
    (hg : ∀ x, T'.coord (g x) = T.coord x) {x : T.sheet.carrier} (v : TangentSpace (𝓡∂ 2) x) :
    T'.rate (mfderiv (𝓡∂ 2) (𝓡∂ 2) g x v) = T.rate v := by
  refine (mfderiv_comp_apply x (T'.coord_smooth.mdifferentiableAt (by simp))
    (g.mdifferentiable (by simp) x) v).symm.trans ?_
  rw [show T'.coord ∘ g = T.coord from funext hg]
  rfl

/-- **Two-point spheres with the same fields are isomorphic**, keeping the coordinates. -/
theorem exists_iso : ∃ f : WorldSheet.Iso T.sheet T'.sheet,
    ∀ x, T'.coord (f.toDiffeomorph x) = T.coord x := by
  obtain ⟨g, hg⟩ := Manifold.exists_diffeomorph_comp_eq T.coord_smooth T.coord_injective
    T.injective_mfderiv_coord T'.coord_smooth T'.coord_injective T'.injective_mfderiv_coord
    (Diffeomorph.refl 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞)
    (by rw [Diffeomorph.coe_refl, image_id, T.coord_range, T'.coord_range])
  replace hg : ∀ x, T'.coord (g x) = T.coord x := hg
  have hrate : ∀ x (v : TangentSpace (𝓡∂ 2) x),
      T'.rate (mfderiv (𝓡∂ 2) (𝓡∂ 2) g x v) = T.rate v := fun x v => rate_mfderiv hg v
  have hpres : T.sheet.orientation.Preserves T'.sheet.orientation g := fun x => by
    obtain ⟨e, he⟩ : ∃ e : TangentSpace (𝓡∂ 2) x, e ≠ 0 :=
      ⟨(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)),
        (PiLp.single_eq_zero_iff (β := fun _ : Fin 2 => ℝ) 2 0).not.2 one_ne_zero⟩
    obtain ⟨u, hu, -⟩ := exists_isPositivePair T.sheet.orientation x he
    refine preservesAt_of_isPositivePair hu (T'.isPositivePair_of_det3 _ _ ?_)
    rw [hrate, hrate, hg]
    exact T.coord_positive _ _ _ hu
  have hpt : ∀ b, g (T.sheet.bulkPt (T.bulkEquiv b)) = T'.sheet.bulkPt (T'.bulkEquiv b) := fun b =>
    T'.coord_injective ((hg _).trans ((T.bulk_pole b).1.trans (T'.bulk_pole b).1.symm))
  have hvec : ∀ b, ∃ c > (0 : ℝ),
      tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) g (T.sheet.bulkPt (T.bulkEquiv b))
        (T.sheet.bulkVec (T.bulkEquiv b))) =
      c • tangentCoord (T'.sheet.bulkVec (T'.bulkEquiv b)) := fun b => by
    obtain ⟨-, c, hc, hv⟩ := T.bulk_pole b
    obtain ⟨-, c', hc', hv'⟩ := T'.bulk_pole b
    refine ⟨c / c', div_pos hc hc', ?_⟩
    have key : ∀ y, y = g (T.sheet.bulkPt (T.bulkEquiv b)) → ∀ w : TangentSpace (𝓡∂ 2) y,
        T'.rate w = (-(c' * side b), (0 : ℝ), (0 : ℝ)) →
        tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) g (T.sheet.bulkPt (T.bulkEquiv b))
          (T.sheet.bulkVec (T.bulkEquiv b))) = (c / c') • tangentCoord w := by
      rintro _ rfl w hw
      refine T'.injective_mfderiv_coord _ ((hrate _ _).trans (hv.trans ?_))
      refine Eq.trans ?_ (T'.rate_smul (c / c') w).symm
      rw [hw]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_zero, mul_neg]
      field_simp [hc'.ne']
    exact key _ (hpt b).symm _ hv'
  have := T.isEmpty_bdry
  have := T'.isEmpty_bdry
  refine ⟨{
    toDiffeomorph := g
    preserves := hpres
    bulkEquiv := T.bulkEquiv.symm.trans T'.bulkEquiv
    map_bulkPt := T.bulkEquiv.surjective.forall.2 fun b => by simpa using hpt b
    map_bulkVec := T.bulkEquiv.surjective.forall.2 fun b => by
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hvec b
    bulkLeft_eq := T.bulkEquiv.surjective.forall.2 fun b => ?_
    bulkRight_eq := T.bulkEquiv.surjective.forall.2 fun b => ?_
    bulkField_eq := T.bulkEquiv.surjective.forall.2 fun b => ?_
    bdryEquiv := Equiv.equivOfIsEmpty _ _
    map_bdryPt := isEmptyElim
    map_bdryVec := isEmptyElim
    bdryColour_eq := isEmptyElim
    bdrySource_eq := isEmptyElim
    bdryTarget_eq := isEmptyElim
    bdryField_eq := isEmptyElim
    segmentLabel_eq := fun x => absurd x.2.1 (T.notMem_boundary x.1) }, hg⟩
  all_goals rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  all_goals cases b
  exacts [T'.lower_field.1.trans T.lower_field.1.symm, T'.upper_field.1.trans T.upper_field.1.symm,
    T'.lower_field.2.1.trans T.lower_field.2.1.symm,
    T'.upper_field.2.1.trans T.upper_field.2.1.symm,
    T'.lower_field.2.2.trans T.lower_field.2.2.symm,
    T'.upper_field.2.2.trans T.upper_field.2.2.symm]

end DefectTQFT.FRS.TwoPointSphere

end
