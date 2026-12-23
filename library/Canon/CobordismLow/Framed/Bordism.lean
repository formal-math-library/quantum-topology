import Canon.CobordismLow.Framed.Surface
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Framed points and framed 1-bordisms

An object of the framed bordism bicategory is a finite subset of `ℓ²` with a basis of the plane
at each of its points. Its sheet is the product with the plane, framed by these bases; this is the
two-dimensional thickening of the points. A 1-morphism is a Moore bordism: a framed surface that
is invariant under translation in height, with a length, and equal to the sheets of source and
target near and beyond its two ends.

## Main definitions

* `CobordismLow.FramedPoints`: framed compact 0-manifolds.
* `CobordismLow.FramedPoints.sheet`: the framed two-dimensional thickening.
* `CobordismLow.FramedBordism X Y`: framed 1-bordisms.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedSurface

/-- `S` and `T` have the same points in `U` and the same framing there. -/
def AgreeOn (U : Set SurfaceSpace) (S T : FramedSurface) : Prop :=
  ∀ q ∈ U, (q ∈ S.carrier ↔ q ∈ T.carrier) ∧ S.frame q = T.frame q

/-- The points of height less than `a`. -/
def belowHeight (a : ℝ) : Set SurfaceSpace := {q | q.1 < a}

/-- The points of height greater than `a`. -/
def aboveHeight (a : ℝ) : Set SurfaceSpace := {q | a < q.1}

/-- The points of time less than `a`. -/
def beforeTime (a : ℝ) : Set SurfaceSpace := {q | q.2.1 < a}

/-- The points of time greater than `a`. -/
def afterTime (a : ℝ) : Set SurfaceSpace := {q | a < q.2.1}

end FramedSurface

/-- A compact 0-manifold embedded in `ℓ²` with a framing of its thickening to dimension two: a
finite subset of `ℓ²` with a trivialisation of its tangent bundle stabilised to rank two, that is,
with an ordered basis of the plane `ℝ × ℝ` of heights and times at each of its points.

See more: pstragowski-dualizable-objects-bicategories p.56
Convention: manifolds are embedded in ℝ^∞, taken to be ℓ²; the halo of a point is replaced by the plane of heights and times through it, on which the framing is constant. -/
@[ext]
structure FramedPoints where
  /-- The points. -/
  carrier : Finset Ambient
  /-- The basis of the plane at each point. -/
  frame : Ambient → Fin 2 → ℝ × ℝ
  linearIndependent : ∀ x ∈ carrier, LinearIndependent ℝ (frame x)
  frame_eq_zero : ∀ x ∉ carrier, frame x = 0

/-- The chart of the product of the plane with a finite set at one of its points. -/
def sheetChart (X : Finset Ambient) (x : Ambient) (hx : x ∈ X) :
    SubmanifoldChart 2 {q : SurfaceSpace | q.2.2 ∈ X} where
  domain := univ
  source := {q | q.2.2 ∈ ((X : Set Ambient) \ {x})ᶜ}
  param v := (v 0, (v 1, x))
  coord q := ![q.1, q.2.1]
  isOpen_domain := isOpen_univ
  isOpen_source := ((X.finite_toSet.subset sdiff_subset).isClosed.isOpen_compl).preimage
    (continuous_snd.comp continuous_snd)
  contDiffOn_param := ((contDiff_apply ℝ ℝ (0 : Fin 2)).prodMk
    ((contDiff_apply ℝ ℝ (1 : Fin 2)).prodMk contDiff_const)).contDiffOn
  contDiffOn_coord := (contDiff_pi.2 fun i ↦ by
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_fst.comp contDiff_snd).contDiffOn
  param_mem _ _ := ⟨hx, fun h ↦ h.2 rfl⟩
  coord_mem _ _ := trivial
  coord_param v _ := by
    ext i
    fin_cases i <;> rfl
  param_coord q hq := by
    have : q.2.2 = x := by_contra fun h ↦ hq.2 ⟨hq.1, h⟩
    simp [← this]

/-- The product of the plane with the points, framed by the bases of the plane: the
two-dimensional thickening of a framed 0-manifold. -/
def FramedPoints.sheet (X : FramedPoints) : FramedSurface where
  carrier := {q | q.2.2 ∈ X.carrier}
  frame q i := ((X.frame q.2.2 i).1, ((X.frame q.2.2 i).2, 0))
  isSubmanifold q hq := ⟨sheetChart X.carrier q.2.2 hq, fun h ↦ h.2 rfl⟩
  contDiffOn_frame := fun q hq ↦ by
    refine (contDiffWithinAt_const (c := fun i ↦ ((X.frame q.2.2 i).1,
      ((X.frame q.2.2 i).2, (0 : Ambient))))).congr_of_eventuallyEq_of_mem ?_ hq
    filter_upwards [nhdsWithin_le_nhds
      ((sheetChart X.carrier q.2.2 hq).isOpen_source.mem_nhds fun h ↦ h.2 rfl),
      self_mem_nhdsWithin] with p hp hpX
    have : p.2.2 = q.2.2 := by_contra fun h ↦ hp ⟨hpX, h⟩
    simp [this]
  isTangentFrame q hq := by
    refine ⟨hq, ?_, fun i ↦ Submodule.subset_span ?_⟩
    · refine LinearIndependent.of_comp
        ((LinearMap.fst ℝ ℝ (ℝ × Ambient)).prod
          ((LinearMap.fst ℝ ℝ Ambient).comp (LinearMap.snd ℝ ℝ (ℝ × Ambient)))) ?_
      exact X.linearIndependent _ hq
    · set w := ((X.frame q.2.2 i).1, ((X.frame q.2.2 i).2, (0 : Ambient)))
      have hseg : segment ℝ q (q + w) ⊆ {p : SurfaceSpace | p.2.2 ∈ X.carrier} := by
        rw [segment_eq_image']
        rintro _ ⟨r, -, rfl⟩
        simpa [w] using hq
      simpa using mem_tangentConeAt_of_segment_subset hseg
  frame_eq_zero q hq := by
    funext i
    rw [X.frame_eq_zero _ hq]
    rfl

/-- A framed 1-bordism from `X` to `Y`: a length `L ≥ 0` and a framed surface, invariant under
translation in height and compact over the interval `[0, L]` of times at height zero, which is
the sheet of `X` at all times before some positive time and the sheet of `Y` at all times after
some time less than `L`.
The surface is the product of the line with a 1-manifold with product collars at both ends, and
its framing is a trivialisation of the tangent bundle of that 1-manifold stabilised to rank two,
equal to the framings of `X` and `Y` on the collars.

See more: pstragowski-dualizable-objects-bicategories p.58
Convention: a halo is replaced by product collars and the product with a line, along which the framing is constant; a bordism carries a length L ≥ 0 and is continued by cylinders beyond both ends, so that gluing is strictly associative and a bordism of length 0 is an identity. -/
@[ext]
structure FramedBordism (X Y : FramedPoints) where
  /-- The length. -/
  length : ℝ
  /-- The surface, continued beyond both ends. -/
  toSurface : FramedSurface
  length_nonneg : 0 ≤ length
  isHeightInvariant : toSurface.IsHeightInvariant
  isCompact_slab : IsCompact (toSurface.carrier ∩ heightTime ⁻¹' ({0} ×ˢ Icc 0 length))
  exists_collar : ∃ δ > 0,
    FramedSurface.AgreeOn (FramedSurface.beforeTime δ) toSurface X.sheet ∧
      FramedSurface.AgreeOn (FramedSurface.afterTime (length - δ)) toSurface Y.sheet

end CobordismLow
