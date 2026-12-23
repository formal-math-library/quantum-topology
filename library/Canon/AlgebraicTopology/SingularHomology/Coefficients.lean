import Canon.AlgebraicTopology.SingularHomology.Basic
import Canon.Geometry.Manifold.FlatConnection.Torsion
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.LinearAlgebra.Quotient.Defs


universe u

noncomputable section

open CategoryTheory Limits AlgebraicTopology
open scoped ContDiff

namespace TopPair

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)




abbrev singularCochainComplex (P : TopPair.{u}) : CochainComplex (ModuleCat.{u} R) ℕ :=
  (((linearYoneda R (ModuleCat.{u} R)).obj M).mapHomologicalComplex _).obj
    (singularChainComplex R P).op

end TopPair

namespace TopCat

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

abbrev singularCochainComplex (X : TopCat.{u}) : CochainComplex (ModuleCat.{u} R) ℕ :=
  (((linearYoneda R (ModuleCat.{u} R)).obj M).mapHomologicalComplex _).obj
    ((singularChainComplex R).obj X).op

end TopCat

namespace DeRham

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H')
  (M : Type*) [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]

include I'

def smoothForms (q : ℕ) : Submodule ℝ (M → E' [⋀^Fin q]→L[ℝ] ℝ) where
  carrier := {σ | LieGroup.IsSmoothForm I' σ}
  add_mem' hσ hτ x := ((hσ x).add (hτ x)).congr fun _ _ ↦ rfl
  zero_mem' _ := (contDiffOn_const (c := (0 : E' [⋀^Fin q]→L[ℝ] ℝ))).congr fun _ _ ↦ rfl
  smul_mem' c _ hσ x := ((hσ x).const_smul c).congr fun _ _ ↦ rfl

variable {I' M} in
omit [FiniteDimensional ℝ E'] in
/-- A member of `DeRham.smoothForms` is a smooth form in the sense of `LieGroup.IsSmoothForm`. -/
theorem isSmoothForm_of_mem_smoothForms {q : ℕ} {σ : M → E' [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : σ ∈ smoothForms I' M q) : LieGroup.IsSmoothForm I' σ :=
  hσ

def extDerivOn (q : ℕ) : smoothForms I' M q →ₗ[ℝ] (M → E' [⋀^Fin (q + 1)]→L[ℝ] ℝ) where
  toFun σ := LieGroup.extDerivForm I' (σ : M → E' [⋀^Fin q]→L[ℝ] ℝ)
  map_add' σ τ := funext fun x ↦ extDerivWithin_add
    (I'.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x)))
    ((((isSmoothForm_of_mem_smoothForms σ.2 x).contDiffWithinAt
      (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin x)).differentiableWithinAt
          (WithTop.coe_ne_zero.2 ENat.top_ne_zero))
    ((((isSmoothForm_of_mem_smoothForms τ.2 x).contDiffWithinAt
      (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin x)).differentiableWithinAt
          (WithTop.coe_ne_zero.2 ENat.top_ne_zero))
  map_smul' c σ := funext fun x ↦ extDerivWithin_smul c
    (LieGroup.formInChartFin I' (σ : M → E' [⋀^Fin q]→L[ℝ] ℝ) x)
    (I'.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x)))


section Plumbing

variable {I' M}

omit [FiniteDimensional ℝ E'] in
theorem mfderivWithin_extChartAt_symm_eq_tangentCoordChange {x : M} {y : E'}
    (hy : y ∈ (extChartAt I' x).target) :
    (mfderivWithin (modelWithCornersSelf ℝ E') I' (extChartAt I' x).symm (Set.range I') y :
      E' →L[ℝ] E') =
      tangentCoordChange I' x ((extChartAt I' x).symm y) ((extChartAt I' x).symm y) := by
  rw [tangentCoordChange_def, (extChartAt I' x).right_inv hy,
    (mdifferentiableWithinAt_extChartAt_symm hy).mfderivWithin]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, Function.comp_id, id_eq, Set.preimage_id_eq,
    modelWithCornersSelf_coe, Set.range_id, Set.inter_univ]
  rfl

omit [FiniteDimensional ℝ E'] in
theorem formInChartFin_eq_pullback {q : ℕ} (σ : M → E' [⋀^Fin q]→L[ℝ] ℝ) {x z : M}
    {y : E'} (hy : y ∈ (extChartAt I' x).target)
    (hz : (extChartAt I' x).symm y ∈ (extChartAt I' z).source) :
    LieGroup.formInChartFin I' σ x y =
      ContinuousAlternatingMap.compContinuousLinearMap
        (LieGroup.formInChartFin I' σ z ((extChartAt I' z ∘ (extChartAt I' x).symm) y))
        (fderivWithin ℝ (extChartAt I' z ∘ (extChartAt I' x).symm) (Set.range I') y) := by
  set w := (extChartAt I' x).symm y with hw
  have hwx : w ∈ (extChartAt I' x).source := (extChartAt I' x).map_target hy
  have hτ : (extChartAt I' z ∘ (extChartAt I' x).symm) y ∈ (extChartAt I' z).target :=
    (extChartAt I' z).map_source hz
  have hzw : (extChartAt I' z).symm ((extChartAt I' z ∘ (extChartAt I' x).symm) y) = w :=
    (extChartAt I' z).left_inv hz
  have hD : fderivWithin ℝ (extChartAt I' z ∘ (extChartAt I' x).symm) (Set.range I') y =
      tangentCoordChange I' x z w := by
    rw [tangentCoordChange_def, hw, (extChartAt I' x).right_inv hy]
  unfold LieGroup.formInChartFin
  rw [mfderivWithin_extChartAt_symm_eq_tangentCoordChange hy,
    mfderivWithin_extChartAt_symm_eq_tangentCoordChange hτ, hzw, hD, ← hw]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
  congr 1
  funext i
  exact (tangentCoordChange_comp ⟨⟨hwx, hz⟩, mem_extChartAt_source w⟩).symm

omit [FiniteDimensional ℝ E'] in
theorem formInChartFin_extDerivForm {q : ℕ} {σ : M → E' [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : LieGroup.IsSmoothForm I' σ) {x : M} {y : E'} (hy : y ∈ (extChartAt I' x).target) :
    LieGroup.formInChartFin I' (LieGroup.extDerivForm I' σ) x y =
      extDerivWithin (LieGroup.formInChartFin I' σ x) (Set.range I') y := by
  set z := (extChartAt I' x).symm y with hzdef
  have hzx : z ∈ (extChartAt I' x).source := (extChartAt I' x).map_target hy
  have hyz : extChartAt I' x z = y := (extChartAt I' x).right_inv hy
  have hsrc : y ∈ ((extChartAt I' x).symm.trans (extChartAt I' z)).source :=
    ⟨hy, mem_extChartAt_source z⟩
  have hτ : ContDiffWithinAt ℝ ∞ (extChartAt I' z ∘ (extChartAt I' x).symm) (Set.range I') y :=
    contDiffWithinAt_ext_coord_change z x hsrc
  have hω : DifferentiableWithinAt ℝ (LieGroup.formInChartFin I' σ z) (Set.range I')
      ((extChartAt I' z ∘ (extChartAt I' x).symm) y) :=
    (((hσ z).contDiffWithinAt (mem_extChartAt_target z)).mono_of_mem_nhdsWithin
      (extChartAt_target_mem_nhdsWithin z)).differentiableWithinAt
        (WithTop.coe_ne_zero.2 ENat.top_ne_zero)
  have hmaps : Set.MapsTo (extChartAt I' z ∘ (extChartAt I' x).symm) (Set.range I')
      (Set.range I') := fun _ _ ↦ by
    simp only [Function.comp_apply, extChartAt_coe, Set.mem_range_self]
  have hnhds :
      (extChartAt I' x).symm ⁻¹' (extChartAt I' z).source ∈ nhdsWithin y (Set.range I') := by
    have := extChartAt_preimage_mem_nhdsWithin' (I := I') (s := Set.univ) hzx
      (nhdsWithin_le_nhds (extChartAt_source_mem_nhds (I := I') z))
    rwa [Set.preimage_univ, Set.univ_inter, hyz] at this
  have hev : LieGroup.formInChartFin I' σ x =ᶠ[nhdsWithin y (Set.range I')] fun y' ↦
      ContinuousAlternatingMap.compContinuousLinearMap
        (LieGroup.formInChartFin I' σ z ((extChartAt I' z ∘ (extChartAt I' x).symm) y'))
        (fderivWithin ℝ (extChartAt I' z ∘ (extChartAt I' x).symm) (Set.range I') y') := by
    filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hy, hnhds] with y' h1 h2
    exact formInChartFin_eq_pullback σ h1 h2
  rw [hev.extDerivWithin_eq (formInChartFin_eq_pullback σ hy (mem_extChartAt_source z)),
    extDerivWithin_pullback hω hτ
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out) I'.uniqueDiffOn
      (I'.range_subset_closure_interior (extChartAt_target_subset_range x hy))
      (extChartAt_target_subset_range x hy) hmaps]
  unfold LieGroup.formInChartFin LieGroup.extDerivForm
  rw [mfderivWithin_extChartAt_symm_eq_tangentCoordChange hy, tangentCoordChange_def, ← hzdef,
    hyz]
  rfl

omit [FiniteDimensional ℝ E'] in
theorem isSmoothForm_extDerivForm {q : ℕ} {σ : M → E' [⋀^Fin q]→L[ℝ] ℝ}
    (hσ : LieGroup.IsSmoothForm I' σ) :
    LieGroup.IsSmoothForm I' (LieGroup.extDerivForm I' σ) := by
  intro x
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ (LieGroup.formInChartFin I' σ x)
      (extChartAt I' x).target) (extChartAt I' x).target :=
    (hσ x).fderivWithin (uniqueDiffOn_extChartAt_target x) (by simp)
  have hd' :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E' ℝ (n := q)).contDiff.comp_contDiffOn hd
  refine hd'.congr fun y hy ↦ ?_
  rw [Function.comp_apply, formInChartFin_extDerivForm hσ hy, extDerivWithin,
    fderivWithin_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin_of_mem hy)
      (I'.uniqueDiffOn _ (extChartAt_target_subset_range x hy))
      (((hσ x) y hy).differentiableWithinAt (WithTop.coe_ne_zero.2 ENat.top_ne_zero)),
    ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]

end Plumbing

omit [FiniteDimensional ℝ E'] in
/-- The chartwise exterior derivative of a member of `DeRham.smoothForms` is again a member, one
degree up. -/
theorem extDerivForm_mem_smoothForms {q : ℕ} (σ : smoothForms I' M q) :
    LieGroup.extDerivForm I' (σ : M → E' [⋀^Fin q]→L[ℝ] ℝ) ∈ smoothForms I' M (q + 1) :=
  isSmoothForm_extDerivForm (isSmoothForm_of_mem_smoothForms σ.2)

def exteriorDerivative (q : ℕ) : smoothForms I' M q →ₗ[ℝ] smoothForms I' M (q + 1) :=
  (extDerivOn I' M q).codRestrict (smoothForms I' M (q + 1))
    (extDerivForm_mem_smoothForms I' M)

def closedForms (q : ℕ) : Submodule ℝ (M → E' [⋀^Fin q]→L[ℝ] ℝ) :=
  (LinearMap.ker (extDerivOn I' M q)).map (smoothForms I' M q).subtype

def exactForms : (q : ℕ) → Submodule ℝ (M → E' [⋀^Fin q]→L[ℝ] ℝ)
  | 0 => ⊥
  | q + 1 => LinearMap.range (extDerivOn I' M q)

abbrev cohomology (q : ℕ) : Type _ :=
  ↥((closedForms I' M q).map (exactForms I' M q).mkQ)

end DeRham
