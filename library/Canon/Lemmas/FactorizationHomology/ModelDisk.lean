/-
A model space in another universe, as a manifold with one chart.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Topology.Compactness.Paracompact
import Canon.Manifold.Orientation
import Canon.Manifold.TangentFraming
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Model spaces in another universe

The model space `H` of a model with corners `I` is a manifold over itself.  To have it in every
universe, `FactorizationHomology.ModelDisk H` is a copy of `H` in the universe `u`, a manifold
with the single chart `ModelDisk.down` onto `H`.

## Main results

* `ModelDisk.diffeomorph`: the chart is a diffeomorphism onto the model space.
* `ModelDisk.mfderiv_down`, `ModelDisk.mfderiv_up`: its differential and that of its inverse
  are the identity of the model vector space.
* `ModelDisk.orientation I o`: the constant orientation.
* `ModelDisk.isTangentFraming_refl`: the identity is a framing.
-/

universe u

open scoped Manifold ContDiff Topology
open Module

noncomputable section

namespace FactorizationHomology

/-- A copy of the model space `H` in the universe `u`. -/
def ModelDisk (H : Type) : Type u :=
  ULift.{u} H

namespace ModelDisk

variable {H : Type}

/-- The point of the copy over a point of the model space. -/
def up (x : H) : ModelDisk.{u} H :=
  ULift.up x

/-- The point of the model space under a point of the copy. -/
def down (x : ModelDisk.{u} H) : H :=
  ULift.down x

@[simp] theorem down_up (x : H) : down (up.{u} x) = x := rfl

@[simp] theorem up_down (x : ModelDisk.{u} H) : up (down x) = x := rfl

variable [TopologicalSpace H]

instance : TopologicalSpace (ModelDisk.{u} H) :=
  inferInstanceAs (TopologicalSpace (ULift.{u} H))

/-- The copy is homeomorphic to the model space. -/
def homeomorph : ModelDisk.{u} H ≃ₜ H :=
  Homeomorph.ulift

@[simp] theorem homeomorph_apply (x : ModelDisk.{u} H) : homeomorph x = down x := rfl

@[simp] theorem homeomorph_symm_apply (x : H) : (homeomorph.{u}).symm x = up x := rfl

theorem continuous_down : Continuous (down : ModelDisk.{u} H → H) :=
  homeomorph.continuous

theorem continuous_up : Continuous (up : H → ModelDisk.{u} H) :=
  homeomorph.symm.continuous

instance [T2Space H] : T2Space (ModelDisk.{u} H) :=
  homeomorph.symm.t2Space

instance [ParacompactSpace H] : ParacompactSpace (ModelDisk.{u} H) :=
  homeomorph.paracompactSpace_iff.2 inferInstance

/-- The atlas of the copy of a model space: the one chart `ModelDisk.down`. -/
instance : ChartedSpace H (ModelDisk.{u} H) :=
  (homeomorph.{u}.toOpenPartialHomeomorph).singletonChartedSpace rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (I : ModelWithCorners ℝ E H)

instance (n : WithTop ℕ∞) : IsManifold I n (ModelDisk.{u} H) :=
  (homeomorph.{u}.toOpenPartialHomeomorph).isManifold_singleton rfl

theorem chartAt_eq (x : ModelDisk.{u} H) :
    chartAt H x = homeomorph.{u}.toOpenPartialHomeomorph := rfl

theorem contMDiff_down (n : WithTop ℕ∞) : ContMDiff I I n (down : ModelDisk.{u} H → H) := by
  have h := contMDiffOn_chart (I := I) (n := n) (x := (up (I.symm 0) : ModelDisk.{u} H))
  rw [chartAt_eq] at h
  exact contMDiffOn_univ.1 h

theorem contMDiff_up (n : WithTop ℕ∞) : ContMDiff I I n (up : H → ModelDisk.{u} H) := by
  have h := contMDiffOn_chart_symm (I := I) (n := n) (x := (up (I.symm 0) : ModelDisk.{u} H))
  rw [chartAt_eq] at h
  exact contMDiffOn_univ.1 h

/-- The chart of the copy of a model space is a diffeomorphism onto the model space. -/
def diffeomorph (n : WithTop ℕ∞) : Diffeomorph I I (ModelDisk.{u} H) H n where
  toEquiv := homeomorph.toEquiv
  contMDiff_toFun := contMDiff_down I n
  contMDiff_invFun := contMDiff_up I n

theorem tangentCoordChange_eq (x y z : ModelDisk.{u} H) (v : E) :
    tangentCoordChange I x y z v = v :=
  tangentCoordChange_self (I := I) (x := x) (z := z) (v := v) (by simp)


/-- The differential of the chart of the copy of a model space is the identity of the model
vector space. -/
theorem mfderiv_down (x : ModelDisk.{u} H) :
    mfderiv I I (down : ModelDisk.{u} H → H) x = ContinuousLinearMap.id ℝ E := by
  have h := mfderiv_chartAt_eq_tangentCoordChange (I := I) (x := x) (y := x) (by simp)
  rw [chartAt_eq] at h
  refine ContinuousLinearMap.ext fun v => ?_
  exact (DFunLike.congr_fun h v).trans (tangentCoordChange_eq I x x x v)

/-- The differential of the inverse of the chart of the copy of a model space is the identity
of the model vector space. -/
theorem mfderiv_up (y : H) :
    mfderiv I I (up : H → ModelDisk.{u} H) y = ContinuousLinearMap.id ℝ E := by
  have h := mfderiv_comp (I := I) (I' := I) (I'' := I) y
    (((contMDiff_down.{u} I 1) (up y)).mdifferentiableAt one_ne_zero)
    (((contMDiff_up.{u} I 1) y).mdifferentiableAt one_ne_zero)
  have hid : (down ∘ up.{u} : H → H) = id := rfl
  rw [hid, mfderiv_id, mfderiv_down] at h
  exact h.symm

/-- The constant orientation of the copy of a model space: every tangent space is the model
vector space, with the given orientation. -/
def orientation (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    Manifold.Orientation I (ModelDisk.{u} H) where
  toFun _ := o
  locally_const x₀ := Filter.Eventually.of_forall fun x =>
    ⟨LinearEquiv.refl ℝ E, fun v => (tangentCoordChange_eq I x x₀ x v).symm,
      DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) o⟩

/-- The chart of the copy of a model space preserves the constant orientations. -/
theorem preserves_down (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (orientation.{u} I o).Preserves (Manifold.Orientation.ofModel I o) down := by
  rw [Manifold.Orientation.preserves_iff]
  intro x
  refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
  · rw [mfderiv_down]
    rfl
  · exact DFunLike.congr_fun
      (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) o

/-- The inverse of the chart of the copy of a model space preserves the constant
orientations. -/
theorem preserves_up (o : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    (Manifold.Orientation.ofModel I o).Preserves (orientation.{u} I o) up := by
  rw [Manifold.Orientation.preserves_iff]
  intro x
  refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
  · rw [mfderiv_up]
    rfl
  · exact DFunLike.congr_fun
      (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) o

/-- Every trivialisation of the tangent bundle of the copy of a model space is the identity on
the fibres. -/
theorem trivializationAt_apply (x₀ : ModelDisk.{u} H) (z : TangentBundle I (ModelDisk.{u} H)) :
    trivializationAt E (TangentSpace I) x₀ z = (z.proj, z.2) := by
  rw [TangentBundle.trivializationAt_apply]
  exact Prod.ext rfl (tangentCoordChange_eq I z.proj x₀ z.proj z.2)

/-- The identity is a framing of the copy of a model space. -/
theorem isTangentFraming_refl {n : ℕ} (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) :
    Manifold.IsTangentFraming (I := I)
      (fun _ : ModelDisk.{u} H => LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) := by
  have x₀ : ModelDisk.{u} H := up (I.symm 0)
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) x₀ with he
  have hsource : e.source = Set.univ := by
    rw [he, TangentBundle.trivializationAt_source]
    simp
  have htarget : e.target = Set.univ := by
    rw [he, TangentBundle.trivializationAt_target]
    simp
  constructor
  · have h : Continuous fun q : ModelDisk.{u} H × EuclideanSpace ℝ (Fin n) =>
        e.toOpenPartialHomeomorph.symm q := by
      rw [← continuousOn_univ, ← htarget]
      exact e.continuousOn_invFun
    refine h.congr fun q => ?_
    have hq : e.toOpenPartialHomeomorph ⟨q.1, q.2⟩ = q :=
      trivializationAt_apply I x₀ ⟨q.1, q.2⟩
    have h' := e.left_inv (x := ⟨q.1, q.2⟩) (hsource ▸ Set.mem_univ _)
    rw [hq] at h'
    exact h'
  · have h : Continuous fun x : TangentBundle I (ModelDisk.{u} H) => e x := by
      rw [← continuousOn_univ, ← hsource]
      exact e.continuousOn
    exact h.congr fun x => trivializationAt_apply I x₀ x

end ModelDisk

end FactorizationHomology
