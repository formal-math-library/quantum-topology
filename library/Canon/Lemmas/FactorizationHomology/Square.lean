/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FactorizationHomology.Orthant
import Canon.Lemmas.Manifold.TangentFramingContinuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# The square as a framed manifold with corners

The unit square is a manifold with corners over the quadrant of the plane. Its framing is the
derivative of the projection of the plane to the square.

## Main results

* `FactorizationHomology.isBoundaryPoint_square_iff`: the boundary of the square consists of its
  four sides.
* `FactorizationHomology.squareCorners_chartAt_eq_zero_iff`: both coordinates of the chart at a
  point vanish exactly at the four vertices.
* `FactorizationHomology.isTangentFraming_squareFrame`: the coordinate vectors are a framing.
-/

open scoped Manifold ContDiff
open Set

namespace FactorizationHomology

/-- The plane as the product of two lines. -/
noncomputable def planeProd : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.finAddEquivProd (n := 1) (m := 1)).symm

theorem planeProd_apply (x : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    planeProd x = !₂[x.1 0, x.2 0] := by
  ext i
  fin_cases i <;> rfl

/-- The quadrant as the product of two half-lines. -/
noncomputable def squareCorners : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) :=
  ((𝓡∂ 1).prod (𝓡∂ 1)).transContinuousLinearEquiv planeProd

theorem range_squareCorners : range squareCorners = {y | ∀ i, 0 ≤ y i} := by
  ext y
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩ i
    have : squareCorners (a, b) = !₂[a.1 0, b.1 0] := planeProd_apply _
    rw [this]
    fin_cases i
    exacts [a.2, b.2]
  · intro h
    refine ⟨(⟨!₂[y 0], h 0⟩, ⟨!₂[y 1], h 1⟩), (planeProd_apply _).trans ?_⟩
    ext i
    fin_cases i <;> rfl

/-- The coordinate of the chart at a point of the unit interval vanishes at the endpoints. -/
theorem chartAt_unitInterval_eq_zero_iff (x : unitInterval) :
    (chartAt (EuclideanHalfSpace 1) x x).val 0 = 0 ↔ x = 0 ∨ x = 1 := by
  by_cases h : x.1 < 1
  · have h1 : x ≠ 1 := fun e => h.ne (congrArg Subtype.val e)
    rw [Icc_chartedSpaceChartAt_of_le_top h, IccLeftChart_apply]
    simp [h1]
  · have h1 : x = 1 := Subtype.ext (le_antisymm x.2.2 (not_lt.1 h))
    rw [Icc_chartedSpaceChartAt_of_top_le (not_lt.1 h), IccRightChart_apply]
    simp [h1]

/-- The coordinates of the chart at a point of the square. -/
theorem squareCorners_chartAt (x : unitInterval × unitInterval) :
    squareCorners (chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) x x) =
      !₂[(chartAt (EuclideanHalfSpace 1) x.1 x.1).val 0,
        (chartAt (EuclideanHalfSpace 1) x.2 x.2).val 0] :=
  planeProd_apply _

/-- Both coordinates of the chart at a point of the square vanish at the four vertices. -/
theorem squareCorners_chartAt_eq_zero_iff (x : unitInterval × unitInterval) :
    squareCorners (chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) x x) = 0 ↔
      (x.1 = 0 ∨ x.1 = 1) ∧ (x.2 = 0 ∨ x.2 = 1) := by
  rw [← chartAt_unitInterval_eq_zero_iff, ← chartAt_unitInterval_eq_zero_iff,
    squareCorners_chartAt]
  constructor
  · intro h
    exact ⟨congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0) h,
      congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) h⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i
    exacts [h0, h1]

/-- The boundary of the square consists of its four sides. -/
theorem isBoundaryPoint_square_iff (x : unitInterval × unitInterval) :
    squareCorners.IsBoundaryPoint x ↔ (x.1 = 0 ∨ x.1 = 1) ∨ (x.2 = 0 ∨ x.2 = 1) := by
  have h : range squareCorners = {y | ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ y i} := by
    simpa using range_squareCorners
  have hx := h ▸ mem_range_self (f := squareCorners)
    (chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 1)) x x)
  rw [ModelWithCorners.isBoundaryPoint_iff, h, Orthant.frontier_setOf_nonneg,
    ← chartAt_unitInterval_eq_zero_iff, ← chartAt_unitInterval_eq_zero_iff]
  constructor
  · rintro ⟨-, i, -, hi⟩
    replace hi := (congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y i)
      (squareCorners_chartAt x)).symm.trans hi
    fin_cases i
    exacts [Or.inl hi, Or.inr hi]
  · rintro (h0 | h1)
    · exact ⟨hx, 0, Finset.mem_univ _, (congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 0)
        (squareCorners_chartAt x)).trans h0⟩
    · exact ⟨hx, 1, Finset.mem_univ _, (congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1)
        (squareCorners_chartAt x)).trans h1⟩

/-- The position in the plane of a point of the square. -/
noncomputable def squarePos (x : unitInterval × unitInterval) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(x.1 : ℝ), (x.2 : ℝ)]

/-- The nearest point of the square. -/
noncomputable def squareProj (y : EuclideanSpace ℝ (Fin 2)) : unitInterval × unitInterval :=
  (projIcc 0 1 zero_le_one (y 0), projIcc 0 1 zero_le_one (y 1))

theorem squareProj_pos (x : unitInterval × unitInterval) : squareProj (squarePos x) = x := by
  simp [squareProj, squarePos]

/-- The square in the plane. -/
def squareSet : Set (EuclideanSpace ℝ (Fin 2)) := {y | ∀ i, y i ∈ Icc (0 : ℝ) 1}

theorem squarePos_mem (x : unitInterval × unitInterval) : squarePos x ∈ squareSet := by
  intro i
  fin_cases i
  exacts [x.1.2, x.2.2]

theorem squarePos_proj {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ squareSet) :
    squarePos (squareProj y) = y := by
  ext i
  fin_cases i
  · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (hy 0))
  · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (hy 1))

theorem contMDiff_squarePos :
    ContMDiff squareCorners 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ squarePos := by
  refine (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left planeProd).2 ?_
  have h : squarePos = fun x : unitInterval × unitInterval =>
      (x.1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (x.2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext x
    ext i
    fin_cases i <;> simp [squarePos]
  rw [h]
  exact ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).smul contMDiff_const).add
    ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).smul contMDiff_const)

theorem contMDiffOn_squareProj :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) squareCorners ∞ squareProj squareSet := by
  refine (ContinuousLinearEquiv.contMDiffOn_transContinuousLinearEquiv_right planeProd).2 ?_
  have h (i : Fin 2) : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) ∞
      (fun y : EuclideanSpace ℝ (Fin 2) => y i) squareSet :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contMDiff.contMDiffOn
  exact (contMDiffOn_projIcc.comp (h 0) fun y hy => hy 0).prodMk
    (contMDiffOn_projIcc.comp (h 1) fun y hy => hy 1)

theorem uniqueDiffOn_squareSet : UniqueDiffOn ℝ squareSet := by
  refine uniqueDiffOn_convex (fun x hx y hy a b ha hb hab i => ?_) ⟨!₂[1 / 2, 1 / 2], ?_⟩
  · exact convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab
  · rw [mem_interior_iff_mem_nhds]
    have h (i : Fin 2) : ∀ᶠ y : EuclideanSpace ℝ (Fin 2) in nhds !₂[1 / 2, 1 / 2],
        y i ∈ Icc (0 : ℝ) 1 := by
      refine (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.eventually
        (Icc_mem_nhds ?_ ?_) <;> fin_cases i <;> norm_num
    filter_upwards [h 0, h 1] with y h0 h1 i
    fin_cases i
    exacts [h0, h1]

/-- The derivative of the projection to the square is injective on the square. -/
theorem injective_mfderivWithin_squareProj (x : unitInterval × unitInterval) :
    Function.Injective (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) squareCorners squareProj
      squareSet (squarePos x)) := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) squareSet (squarePos x) :=
    (uniqueDiffOn_squareSet _ (squarePos_mem x)).uniqueMDiffWithinAt
  have h := mfderiv_comp_mfderivWithin (squarePos x)
    (contMDiff_squarePos.mdifferentiableAt (by simp))
    ((contMDiffOn_squareProj _ (squarePos_mem x)).mdifferentiableWithinAt (by simp)) hu
  replace h := ((mfderivWithin_congr_of_mem (f₁ := squarePos ∘ squareProj) (f := id)
    (fun y hy => squarePos_proj hy) (squarePos_mem x)).symm.trans h).symm.trans
      (mfderivWithin_id hu)
  exact Function.LeftInverse.injective (g := mfderiv squareCorners
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) squarePos (squareProj (squarePos x)))
      fun v => DFunLike.congr_fun h v

instance : IsManifold squareCorners ∞ (unitInterval × unitInterval) :=
  ContinuousLinearEquiv.instIsManifoldtransContinuousLinearEquiv planeProd

instance : IsManifold squareCorners 1 (unitInterval × unitInterval) :=
  .of_le (m := 1) (n := ∞) (by simp)

/-- The coordinate vectors of the plane as tangent vectors of the square. -/
noncomputable def squareFrame (x : unitInterval × unitInterval) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace squareCorners x :=
  LinearEquiv.ofInjectiveEndo (V := EuclideanSpace ℝ (Fin 2))
    (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) squareCorners squareProj squareSet
      (squarePos x)).toLinearMap (injective_mfderivWithin_squareProj x)

theorem isTangentFraming_squareFrame : Manifold.IsTangentFraming squareFrame := by
  refine Manifold.IsTangentFraming.of_continuous ?_
  have h := (contMDiffOn_squareProj.continuousOn_tangentMapWithin (by simp)
    uniqueDiffOn_squareSet.uniqueMDiffOn).comp_continuous
      (f := fun q : (unitInterval × unitInterval) × EuclideanSpace ℝ (Fin 2) =>
        (⟨squarePos q.1, q.2⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) _))
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))).symm.continuous.comp
        ((contMDiff_squarePos.continuous.comp continuous_fst).prodMk continuous_snd))
      fun q => squarePos_mem q.1
  refine h.congr fun q => ?_
  exact Bundle.TotalSpace.ext (squareProj_pos q.1) (heq_of_eq rfl)

end FactorizationHomology
