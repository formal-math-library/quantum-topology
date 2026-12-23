/-
Orientations and positive frames.
-/
import Canon.Manifold.Orientation.Pullback
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Orientations and positive frames

* `Canon.preservesOrientation_iff_exists_linearEquiv`: the two linear conditions agree.
* `Canon.preservesOrientation_self_iff_exists_linearEquiv`: between copies of one space no index
  change is needed.
* `Manifold.Orientation.toOther`: the orientation of a manifold, as a field of orientations locally
  constant in the sense of positive frames.
* `Manifold.Orientation.ofOther`: a field of orientations locally constant in the sense of positive
  frames, as an orientation of the manifold.
* `Manifold.Orientation.preservesAt_iff_other`: preservation at a point is the positive-frame
  condition on the differential there.
-/

open Module
open scoped Manifold Topology ContDiff

noncomputable section

namespace Canon

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A linear map carries `o` to `o'` in the sense of positive frames exactly when it is a linear
equivalence under which the ray of forms of `o` goes to that of `o'`. -/
theorem preservesOrientation_iff_exists_linearEquiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (A : E →ₗ[ℝ] F) (o : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (o' : _root_.Orientation ℝ F (Fin (finrank ℝ F))) :
    PreservesOrientation A o o' ↔ ∃ e : E ≃ₗ[ℝ] F, (∀ v, e v = A v) ∧
      _root_.Orientation.reindex ℝ F (finCongr e.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ E)) e o) = o' := by
  constructor
  · intro hA
    have he : PreservesOrientation (LinearEquiv.ofBijective A hA.bijective).toLinearMap o o' := hA
    exact ⟨LinearEquiv.ofBijective A hA.bijective, fun _ => rfl,
      (preservesOrientation_push _ o).unique he⟩
  · rintro ⟨e, he, rfl⟩
    obtain rfl : e.toLinearMap = A := LinearMap.ext he
    exact preservesOrientation_push e o

/-- Between copies of one space no index change is needed. -/
theorem preservesOrientation_self_iff_exists_linearEquiv [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) (o o' : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    PreservesOrientation A o o' ↔ ∃ e : E ≃ₗ[ℝ] E, (∀ v, e v = A v) ∧
      _root_.Orientation.map (Fin (finrank ℝ E)) e o = o' := by
  simp only [preservesOrientation_iff_exists_linearEquiv, finCongr_refl,
    _root_.Orientation.reindex_refl, Equiv.refl_apply]

end Canon

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The orientation of a manifold, as a field of orientations locally constant in the sense of
positive frames. -/
def Orientation.toOther (o : Orientation I M) : Canon.ManifoldOrientation I M where
  orient x := o.toFun x
  eventually_preserves x := by
    filter_upwards [o.locally_const x] with y hy
    exact (Canon.preservesOrientation_self_iff_exists_linearEquiv (E := E) _ _ _).2 hy

/-- A field of orientations locally constant in the sense of positive frames, as an orientation
of the manifold. -/
def Orientation.ofOther (o : Canon.ManifoldOrientation I M) : Orientation I M where
  toFun x := o.orient x
  locally_const x := by
    filter_upwards [o.eventually_preserves x] with y hy
    exact (Canon.preservesOrientation_self_iff_exists_linearEquiv (E := E) _ _ _).1 hy

/-- Preservation at a point is the positive-frame condition on the differential there. -/
theorem Orientation.preservesAt_iff_other (o : Orientation I M) (o' : Orientation I' M')
    (f : M → M') (x : M) :
    o.PreservesAt o' f x ↔ Canon.PreservesOrientation
      (Canon.differential I I' f x).toLinearMap (o.toFun x) (o'.toFun (f x)) :=
  (Canon.preservesOrientation_iff_exists_linearEquiv (E := E) (F := E') _ _ _).symm

end Manifold
