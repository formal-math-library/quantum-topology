/-
Morphisms of the torus without marked points given by integer matrices, and their composites.
-/
import Canon.Bordism.MarkedMorphismComp
import Canon.Lemmas.Bordism.MarkedMorphismLaws
import Canon.Lemmas.Bordism.MarkedTorusComp
import Canon.Lemmas.Bordism.MarkedTorusLines

/-!
# The torus without marked points and its matrix diffeomorphisms

On the torus `ℝ² / ℤ²` without marked points every diffeomorphism which preserves the
orientation is a diffeomorphism of marked surfaces, so the integer matrices of determinant one
give morphisms of marked surfaces which do not commute.  This file evaluates the composition of
morphisms of marked surfaces on two of them, the Dehn twist `T : (x, y) ↦ (x + y, y)` and the
twist `U : (x, y) ↦ (x, x + y)`, for the Lagrangian subgroup `ℤ a` spanned by the first winding
class.

## Main definitions

* `BordismB.MarkedSurface.plainTorus hL`: the torus without marked points, with the Lagrangian
  subgroup `L`; `BordismB.MarkedSurface.plainTorusOne`: with the subgroup `ℤ a`.
* `BordismB.MarkedSurface.plainTorusMatrix hL hL' A`: the diffeomorphism of the torus given by
  an integer matrix `A` of determinant one, as a diffeomorphism of marked surfaces between two
  tori without marked points; `BordismB.MarkedSurface.shearMatrix`: the matrix of `U`;
  `BordismB.MarkedSurface.plainTorusDehnTwist`, `BordismB.MarkedSurface.plainTorusShear`: the
  twists `T` and `U` of the torus with the subgroup `ℤ a`.

## Main results

* `BordismB.MarkedSurface.map_matrixDiffeo_smul_add_smul`: the pull-back of the class
  `m a + n b` along the diffeomorphism of an integer matrix.
* `BordismB.MarkedSurface.Morphism.comp_shear_dehnTwist`:
  `(U, s₂) ∘ (T, s₁) = (U ∘ T, s₂ + s₁)`, as `U` carries `ℤ a` to itself.
* `BordismB.MarkedSurface.Morphism.push_mk_dehnTwist_trans_shear`,
  `BordismB.MarkedSurface.Morphism.push_mk_shear_trans_dehnTwist`: the composite `U ∘ T`
  carries `ℤ a` to `ℤ (2 a - b)` and `T ∘ U` carries it to `ℤ (a - b)`.
* `BordismB.MarkedSurface.Morphism.mk_dehnTwist_trans_shear_ne`: the composites `U ∘ T` and
  `T ∘ U` are not isotopic.
-/

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology Manifold.FlatTorus

noncomputable section

namespace BordismB.MarkedSurface

variable {S₁ S₂ S₃ : MarkedSurface}

/-- The pull-back along a composite of diffeomorphisms of marked surfaces is the composite of
the pull-backs, in the opposite order. -/
theorem Morphism.MarkedDiffeo.map_trans (f : Morphism.MarkedDiffeo S₁ S₂)
    (g : Morphism.MarkedDiffeo S₂ S₃) (u : singularCohomologyB ℤ S₃.surface.carrier ℤ 1) :
    singularCohomologyB.map ℤ ℤ 1
        (⟨(f.trans g).1, (f.trans g).1.continuous⟩ : C(S₁.surface.carrier, S₃.surface.carrier))
        u =
      singularCohomologyB.map ℤ ℤ 1
        (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier))
        (singularCohomologyB.map ℤ ℤ 1
          (⟨g.1, g.1.continuous⟩ : C(S₂.surface.carrier, S₃.surface.carrier)) u) := by
  change singularCohomologyB.map ℤ ℤ 1
    ((⟨g.1, g.1.continuous⟩ : C(S₂.surface.carrier, S₃.surface.carrier)).comp
      (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier))) u = _
  rw [singularCohomologyB.map_comp]
  rfl

section Torus

variable {L L' : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}

/-! ### The torus without marked points -/

/-- The torus `ℝ² / ℤ²` without marked points, with the Lagrangian subgroup `L`. -/
abbrev plainTorus (hL : flatTorus.IsCupLagrangian L) : MarkedSurface :=
  markedTorus ∅ single_zero_one_ne_zero hL

/-- The diffeomorphism of the torus with an integer matrix `A` of determinant one, the class of
`x` going to the class of `A x`, as a diffeomorphism of marked surfaces between the tori without
marked points which carry any two Lagrangian subgroups: it preserves the orientation, and there
is no marked point. -/
def plainTorusMatrix (hL : flatTorus.IsCupLagrangian L)
    (hL' : flatTorus.IsCupLagrangian L') (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Morphism.MarkedDiffeo (plainTorus hL) (plainTorus hL') :=
  ⟨matrixDiffeo A, (Morphism.isMarkedDiffeo_markedTorus_iff _ _ _ _ _ hL hL').2
    ⟨preserves_matrixDiffeo A, by simp, fun p hp => absurd hp (Finset.notMem_empty p)⟩⟩

/-- The diffeomorphism of the torus with the integer matrix `A` pulls the class `m a + n b`
back to `(A₀₀ m + A₁₀ n) a + (A₀₁ m + A₁₁ n) b`. -/
theorem map_matrixDiffeo_smul_add_smul (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m n : ℤ) :
    singularCohomologyB.map ℤ ℤ 1
        (⟨matrixDiffeo A, (matrixDiffeo A).continuous⟩ :
          C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
        (m • windingClassOne ℤ + n • windingClassTwo ℤ) =
      (A.1 0 0 * m + A.1 1 0 * n) • windingClassOne ℤ +
        (A.1 0 1 * m + A.1 1 1 * n) • windingClassTwo ℤ := by
  refine eq_of_periodOne_eq_of_periodTwo_eq ℤ ?_ ?_
  · refine (periodOne_map_matrixContinuousMap ℤ A.1 _).trans ?_
    simp only [map_add, map_zsmul, periodOne_windingClassOne, periodOne_windingClassTwo,
      periodTwo_windingClassOne, periodTwo_windingClassTwo, smul_eq_mul]
    ring
  · refine (periodTwo_map_matrixContinuousMap ℤ A.1 _).trans ?_
    simp only [map_add, map_zsmul, periodOne_windingClassOne, periodOne_windingClassTwo,
      periodTwo_windingClassOne, periodTwo_windingClassTwo, smul_eq_mul]
    ring

/-- The matrix with the rows `(1, 0)` and `(1, 1)`, of determinant one: the matrix of the twist
`(x, y) ↦ (x, x + y)` of the torus along its second circle. -/
def shearMatrix : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

/-- The twist `(x, y) ↦ (x, x + y)` pulls the class `m a + n b` back to `(m + n) a + n b`. -/
theorem map_matrixDiffeo_shearMatrix (m n : ℤ) :
    singularCohomologyB.map ℤ ℤ 1
        (⟨matrixDiffeo shearMatrix, (matrixDiffeo shearMatrix).continuous⟩ :
          C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
        (m • windingClassOne ℤ + n • windingClassTwo ℤ) =
      (m + n) • windingClassOne ℤ + n • windingClassTwo ℤ := by
  rw [map_matrixDiffeo_smul_add_smul]
  simp [shearMatrix]

/-- The Dehn twist `(x, y) ↦ (x + y, y)` pulls the class `m a + n b` back to
`m a + (m + n) b`. -/
theorem map_matrixDiffeo_dehnTwistMatrix (m n : ℤ) :
    singularCohomologyB.map ℤ ℤ 1
        (⟨matrixDiffeo dehnTwistMatrix, (matrixDiffeo dehnTwistMatrix).continuous⟩ :
          C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))
        (m • windingClassOne ℤ + n • windingClassTwo ℤ) =
      m • windingClassOne ℤ + (m + n) • windingClassTwo ℤ := by
  rw [map_matrixDiffeo_smul_add_smul]
  simp [dehnTwistMatrix]

/-- The torus without marked points, with the Lagrangian subgroup `ℤ a` spanned by the first
winding class. -/
abbrev plainTorusOne : MarkedSurface :=
  plainTorus isIntegralLagrangian_flatTorus_span_windingClassOne

/-- The Dehn twist `T : (x, y) ↦ (x + y, y)`, as a diffeomorphism of marked surfaces of the
torus without marked points with the Lagrangian subgroup `ℤ a`. -/
def plainTorusDehnTwist : Morphism.MarkedDiffeo plainTorusOne plainTorusOne :=
  plainTorusMatrix _ _ dehnTwistMatrix

/-- The twist `U : (x, y) ↦ (x, x + y)`, as a diffeomorphism of marked surfaces of the torus
without marked points with the Lagrangian subgroup `ℤ a`. -/
def plainTorusShear : Morphism.MarkedDiffeo plainTorusOne plainTorusOne :=
  plainTorusMatrix _ _ shearMatrix

/-- The twist `U` carries the subgroup `ℤ a` to itself. -/
theorem Morphism.push_mk_plainTorusShear :
    Morphism.push (Quot.mk _ plainTorusShear) (Submodule.span ℤ {windingClassOne ℤ}) =
      Submodule.span ℤ {windingClassOne ℤ} := by
  refine Morphism.push_mk_span_singleton plainTorusShear ?_
  have h := map_matrixDiffeo_shearMatrix 1 0
  rw [add_zero, ← windingClassOne_eq_smul_add_smul] at h
  exact h

/-- **The twist `U` after the Dehn twist `T`.**  On the torus without marked points with the
Lagrangian subgroup `ℤ a`, which `U` carries to itself,
`(U, s₂) ∘ (T, s₁) = (U ∘ T, s₂ + s₁)`. -/
theorem Morphism.comp_shear_dehnTwist (s₁ s₂ : ℤ) :
    (⟨Quot.mk _ plainTorusShear, s₂⟩ : Morphism plainTorusOne plainTorusOne).comp
      (⟨Quot.mk _ plainTorusDehnTwist, s₁⟩ : Morphism plainTorusOne plainTorusOne) =
    ⟨Quot.mk _ (plainTorusDehnTwist.trans plainTorusShear), s₂ + s₁⟩ :=
  Morphism.ext rfl (Morphism.comp_weight_of_push_eq _ _ Morphism.push_mk_plainTorusShear)

/-- The composite `U ∘ T` carries the subgroup `ℤ a` to `ℤ (2 a - b)`. -/
theorem Morphism.push_mk_dehnTwist_trans_shear :
    Morphism.push (Quot.mk _ (plainTorusDehnTwist.trans plainTorusShear))
        (Submodule.span ℤ {windingClassOne ℤ}) =
      Submodule.span ℤ {(2 : ℤ) • windingClassOne ℤ + (-1 : ℤ) • windingClassTwo ℤ} := by
  refine Morphism.push_mk_span_singleton _ ?_
  refine (Morphism.MarkedDiffeo.map_trans plainTorusDehnTwist plainTorusShear _).trans ?_
  refine (congrArg _ (map_matrixDiffeo_shearMatrix 2 (-1))).trans ?_
  refine (map_matrixDiffeo_dehnTwistMatrix (2 + -1) (-1)).trans ?_
  norm_num

/-- The composite `T ∘ U` carries the subgroup `ℤ a` to `ℤ (a - b)`. -/
theorem Morphism.push_mk_shear_trans_dehnTwist :
    Morphism.push (Quot.mk _ (plainTorusShear.trans plainTorusDehnTwist))
        (Submodule.span ℤ {windingClassOne ℤ}) =
      Submodule.span ℤ {(1 : ℤ) • windingClassOne ℤ + (-1 : ℤ) • windingClassTwo ℤ} := by
  refine Morphism.push_mk_span_singleton _ ?_
  refine (Morphism.MarkedDiffeo.map_trans plainTorusShear plainTorusDehnTwist _).trans ?_
  refine (congrArg _ (map_matrixDiffeo_dehnTwistMatrix 1 (-1))).trans ?_
  refine (map_matrixDiffeo_shearMatrix 1 (1 + -1)).trans ?_
  norm_num

/-- The subgroups `ℤ (2 a - b)` and `ℤ (a - b)` of the first cohomology of the torus are
different. -/
theorem span_two_smul_sub_ne_span_sub :
    Submodule.span ℤ {(2 : ℤ) • windingClassOne ℤ + (-1 : ℤ) • windingClassTwo ℤ} ≠
      Submodule.span ℤ {(1 : ℤ) • windingClassOne ℤ + (-1 : ℤ) • windingClassTwo ℤ} := fun h => by
  have h1 : (1 : ℤ) • windingClassOne ℤ + (-1 : ℤ) • windingClassTwo ℤ ∈
      Submodule.span ℤ {(2 : ℤ) • windingClassOne ℤ + (-1 : ℤ) • windingClassTwo ℤ} := by
    rw [h]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have h2 := congrArg (periodOne ℤ) hc
  simp only [map_add, map_smul, map_zsmul, periodOne_windingClassOne, periodOne_windingClassTwo,
    smul_eq_mul] at h2
  omega

/-- **The two twists of the torus do not commute up to isotopy**: the composites `U ∘ T` and
`T ∘ U` of the Dehn twist `T : (x, y) ↦ (x + y, y)` and of the twist `U : (x, y) ↦ (x, x + y)`
of the torus without marked points are not isotopic, as they carry the subgroup `ℤ a` to
different subgroups. -/
theorem Morphism.mk_dehnTwist_trans_shear_ne :
    (Quot.mk _ (plainTorusDehnTwist.trans plainTorusShear) :
        Quot (Morphism.Isotopic (S₁ := plainTorusOne) (S₂ := plainTorusOne))) ≠
      Quot.mk _ (plainTorusShear.trans plainTorusDehnTwist) := fun h =>
  span_two_smul_sub_ne_span_sub (Morphism.push_mk_dehnTwist_trans_shear.symm.trans
    ((congrArg (fun c : Quot (Morphism.Isotopic (S₁ := plainTorusOne) (S₂ := plainTorusOne)) =>
      Morphism.push c (Submodule.span ℤ {windingClassOne ℤ})) h).trans
      Morphism.push_mk_shear_trans_dehnTwist))

end Torus

end BordismB.MarkedSurface
