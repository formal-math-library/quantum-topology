/-
Two twists of the torus and the lines of its first real cohomology.
-/
import Canon.Lemmas.Bordism.ExtendedMorphismLaws
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Manifold.TorusMatrixCohomology

/-!
# Two twists of the torus and the lines of its first cohomology

The first real cohomology of the torus `ℝ² / ℤ²` is a plane with the basis of the two winding
classes `a` and `b`, and every line of it is a Lagrangian subspace.  This file follows the lines
of `a` and of `a - b` under the isotopy classes of two diffeomorphisms which do not commute up
to isotopy: the Dehn twist `T : (x, y) ↦ (x + y, y)` and the twist `U : (x, y) ↦ (x, x + y)`.
They are the examples on which the composition of extended morphisms of the torus is evaluated.

## Main definitions

* `BordismB.flatTorusOne`, `BordismB.flatTorusTwo`: the torus with the line of `a` and with the
  line of `b`, as extended surfaces.
* `BordismB.flatTorusTwist`, `BordismB.flatTorusShear`: the twists `T` and `U`, as oriented
  diffeomorphisms of the torus.

## Main results

* `BordismB.push_mk_flatTorusTwist`: the class of `T` carries the line of `a` onto the line of
  `a - b`, the line of `a - b` onto the line of `a - 2 b`, and the line of `b` onto itself.
* `BordismB.push_mk_flatTorusShear`: the class of `U` carries the line of `a` onto itself and the
  line of `a - b` onto the line of `2 a - b`.
* `BordismB.push_mk_flatTorusTwist_trans_flatTorusShear`,
  `BordismB.push_mk_flatTorusShear_trans_flatTorusTwist`: the class of `U ∘ T` carries the line
  of `a` onto the line of `2 a - b`, and the class of `T ∘ U` carries it onto the line of
  `a - b`.
* `BordismB.mk_flatTorusTwist_trans_flatTorusShear_ne`: the composites `U ∘ T` and `T ∘ U` are
  not isotopic.
-/

open AlgebraicTopology Manifold.FlatTorus

noncomputable section

namespace BordismB

open ClosedOrientedManifold

/-- The vectors which an injective linear map sends into the line of `u` are the multiples of a
vector which it sends to `u`. -/
theorem comap_span_singleton_of_injective {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {φ : W →ₗ[ℝ] V} (hφ : Function.Injective φ) {u : V} {w : W}
    (h : φ w = u) : (ℝ ∙ u).comap φ = ℝ ∙ w := by
  ext v
  rw [Submodule.mem_comap, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, hφ (by rw [map_smul, h, hc])⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [map_smul, h]⟩

/-- The torus `ℝ² / ℤ²` with the line of its first winding class `a`, an extended surface. -/
abbrev flatTorusOne : ExtendedSurface :=
  ⟨flatTorus, Submodule.span ℝ {windingClassOne ℝ}, _, isIntersectionForm_flatTorus_periodForm ℝ,
    isLagrangian_periodForm_span_singleton (windingClassOne_ne_zero ℝ)⟩

/-- The torus `ℝ² / ℤ²` with the line of its second winding class `b`, an extended surface. -/
abbrev flatTorusTwo : ExtendedSurface :=
  ⟨flatTorus, Submodule.span ℝ {windingClassTwo ℝ}, _, isIntersectionForm_flatTorus_periodForm ℝ,
    isLagrangian_periodForm_span_singleton (windingClassTwo_ne_zero ℝ)⟩

/-- The Dehn twist `T : (x, y) ↦ (x + y, y)` of the torus `ℝ² / ℤ²`, as an oriented
diffeomorphism. -/
def flatTorusTwist : OrientedDiffeo flatTorus flatTorus :=
  ⟨dehnTwist, preserves_dehnTwist⟩

/-- The twist `U : (x, y) ↦ (x, x + y)` of the torus `ℝ² / ℤ²` along its second circle, as an
oriented diffeomorphism: its matrix is the transpose of the matrix of the Dehn twist. -/
def flatTorusShear : OrientedDiffeo flatTorus flatTorus :=
  ⟨matrixDiffeo dehnTwistMatrix.transpose, preserves_matrixDiffeo dehnTwistMatrix.transpose⟩

/-- The first period of the pull-back of a class along the twist `U` is the sum of the two
periods of the class. -/
theorem periodOne_map_flatTorusShear (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) :
    periodOne ℝ (singularCohomologyB.map ℝ ℝ 1
        ⟨matrixDiffeo dehnTwistMatrix.transpose,
          (matrixDiffeo dehnTwistMatrix.transpose).continuous⟩ v) =
      periodOne ℝ v + periodTwo ℝ v := by
  have h₁ : dehnTwistMatrix.transpose.1 0 0 = 1 := rfl
  have h₂ : dehnTwistMatrix.transpose.1 1 0 = 1 := rfl
  refine (periodOne_map_matrixContinuousMap ℝ dehnTwistMatrix.transpose.1 v).trans ?_
  rw [h₁, h₂, one_smul, one_smul]

/-- The twist `U` keeps the second period of a class. -/
theorem periodTwo_map_flatTorusShear (v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) :
    periodTwo ℝ (singularCohomologyB.map ℝ ℝ 1
        ⟨matrixDiffeo dehnTwistMatrix.transpose,
          (matrixDiffeo dehnTwistMatrix.transpose).continuous⟩ v) =
      periodTwo ℝ v := by
  have h₁ : dehnTwistMatrix.transpose.1 0 1 = 0 := rfl
  have h₂ : dehnTwistMatrix.transpose.1 1 1 = 1 := rfl
  refine (periodTwo_map_matrixContinuousMap ℝ dehnTwistMatrix.transpose.1 v).trans ?_
  rw [h₁, h₂, zero_smul, one_smul, zero_add]

/-- **The Dehn twist on the lines of the torus**: the class of `T` carries the line of `a` onto
the line of `a - b`, the line of `a - b` onto the line of `a - 2 b`, and the line of `b` onto
itself. -/
theorem push_mk_flatTorusTwist :
    (IsotopyClass.mk flatTorusTwist).push (Submodule.span ℝ {windingClassOne ℝ}) =
        Submodule.span ℝ {windingClassOne ℝ - windingClassTwo ℝ} ∧
      (IsotopyClass.mk flatTorusTwist).push
          (Submodule.span ℝ {windingClassOne ℝ - windingClassTwo ℝ}) =
        Submodule.span ℝ {windingClassOne ℝ - (2 : ℝ) • windingClassTwo ℝ} ∧
      (IsotopyClass.mk flatTorusTwist).push (Submodule.span ℝ {windingClassTwo ℝ}) =
        Submodule.span ℝ {windingClassTwo ℝ} := by
  have hT : Function.Injective
      (singularCohomologyB.map ℝ ℝ 1 ⟨dehnTwist, dehnTwist.continuous⟩) :=
    flatTorusTwist.map_bijective.1
  refine ⟨?_, ?_, ?_⟩
  · exact comap_span_singleton_of_injective hT (by
      rw [map_sub, map_dehnTwist_windingClassOne, map_dehnTwist_windingClassTwo,
        add_sub_cancel_right])
  · exact comap_span_singleton_of_injective hT (by
      rw [map_sub, map_smul, map_dehnTwist_windingClassOne, map_dehnTwist_windingClassTwo,
        two_smul]
      abel)
  · exact comap_span_singleton_of_injective hT (map_dehnTwist_windingClassTwo ℝ)

/-- **The twist `U` on the lines of the torus**: the class of `U` carries the line of `a` onto
itself, and the line of `a - b` onto the line of `2 a - b`. -/
theorem push_mk_flatTorusShear :
    (IsotopyClass.mk flatTorusShear).push (Submodule.span ℝ {windingClassOne ℝ}) =
        Submodule.span ℝ {windingClassOne ℝ} ∧
      (IsotopyClass.mk flatTorusShear).push
          (Submodule.span ℝ {windingClassOne ℝ - windingClassTwo ℝ}) =
        Submodule.span ℝ {(2 : ℝ) • windingClassOne ℝ - windingClassTwo ℝ} := by
  have hU : Function.Injective (singularCohomologyB.map ℝ ℝ 1
      ⟨matrixDiffeo dehnTwistMatrix.transpose,
        (matrixDiffeo dehnTwistMatrix.transpose).continuous⟩) :=
    flatTorusShear.map_bijective.1
  constructor
  · refine comap_span_singleton_of_injective hU (eq_of_periodOne_eq_of_periodTwo_eq ℝ ?_ ?_)
    · rw [periodOne_map_flatTorusShear, periodOne_windingClassOne, periodTwo_windingClassOne,
        add_zero]
    · rw [periodTwo_map_flatTorusShear]
  · refine comap_span_singleton_of_injective hU (eq_of_periodOne_eq_of_periodTwo_eq ℝ ?_ ?_)
    · rw [periodOne_map_flatTorusShear]
      simp only [map_sub, map_smul, periodOne_windingClassOne, periodOne_windingClassTwo,
        periodTwo_windingClassOne, periodTwo_windingClassTwo, smul_eq_mul]
      norm_num
    · rw [periodTwo_map_flatTorusShear]
      simp only [map_sub, map_smul, periodTwo_windingClassOne, periodTwo_windingClassTwo,
        smul_eq_mul]
      norm_num

/-- **The composite `U ∘ T` on the line of `a`**: the class of `T` followed by `U` carries the
line of `a` onto the line of `2 a - b`. -/
theorem push_mk_flatTorusTwist_trans_flatTorusShear :
    (IsotopyClass.mk (flatTorusTwist.trans flatTorusShear)).push
        (Submodule.span ℝ {windingClassOne ℝ}) =
      Submodule.span ℝ {(2 : ℝ) • windingClassOne ℝ - windingClassTwo ℝ} :=
  (IsotopyClass.comp_push (IsotopyClass.mk flatTorusShear) (IsotopyClass.mk flatTorusTwist)
    _).trans ((congrArg (IsotopyClass.mk flatTorusShear).push push_mk_flatTorusTwist.1).trans
      push_mk_flatTorusShear.2)

/-- **The composite `T ∘ U` on the line of `a`**: the class of `U` followed by `T` carries the
line of `a` onto the line of `a - b`. -/
theorem push_mk_flatTorusShear_trans_flatTorusTwist :
    (IsotopyClass.mk (flatTorusShear.trans flatTorusTwist)).push
        (Submodule.span ℝ {windingClassOne ℝ}) =
      Submodule.span ℝ {windingClassOne ℝ - windingClassTwo ℝ} :=
  (IsotopyClass.comp_push (IsotopyClass.mk flatTorusTwist) (IsotopyClass.mk flatTorusShear)
    _).trans ((congrArg (IsotopyClass.mk flatTorusTwist).push push_mk_flatTorusShear.1).trans
      push_mk_flatTorusTwist.1)

/-- The lines of `2 a - b` and of `a - b` are different. -/
theorem span_two_smul_windingClassOne_sub_ne :
    Submodule.span ℝ {(2 : ℝ) • windingClassOne ℝ - windingClassTwo ℝ} ≠
      Submodule.span ℝ {windingClassOne ℝ - windingClassTwo ℝ} := by
  intro h
  have hmem : (2 : ℝ) • windingClassOne ℝ - windingClassTwo ℝ ∈
      Submodule.span ℝ {windingClassOne ℝ - windingClassTwo ℝ} :=
    h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have h1 := congrArg (periodOne ℝ) hc
  have h2 := congrArg (periodTwo ℝ) hc
  simp only [map_sub, map_smul, periodOne_windingClassOne, periodOne_windingClassTwo,
    periodTwo_windingClassOne, periodTwo_windingClassTwo, smul_eq_mul] at h1 h2
  linarith

/-- **The two twists do not commute up to isotopy**: the class of `U ∘ T` is not the class of
`T ∘ U`, since they carry the line of `a` onto different lines. -/
theorem mk_flatTorusTwist_trans_flatTorusShear_ne :
    IsotopyClass.mk (flatTorusTwist.trans flatTorusShear) ≠
      IsotopyClass.mk (flatTorusShear.trans flatTorusTwist) := fun h =>
  span_two_smul_windingClassOne_sub_ne (push_mk_flatTorusTwist_trans_flatTorusShear.symm.trans
    ((congrArg (fun c : IsotopyClass flatTorus flatTorus =>
      c.push (Submodule.span ℝ {windingClassOne ℝ})) h).trans
        push_mk_flatTorusShear_trans_flatTorusTwist))

end BordismB
