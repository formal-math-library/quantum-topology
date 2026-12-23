import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Framed surfaces in a Hilbert space

The framed bordism bicategory is built from framed smooth surfaces in `ℝ × (ℝ × ℓ²)`, with
coordinates the height `s`, the time `t` and the position `u`. A framing of a surface is a pair of
smooth vector fields on it that form a basis of the tangent space at every point.

## Main definitions

* `CobordismLow.SubmanifoldChart`, `CobordismLow.IsSubmanifold`: smooth submanifolds of normed
  spaces.
* `CobordismLow.IsTangentFrame`: linearly independent families of tangent vectors.
* `CobordismLow.FramedSurface`: framed surfaces in `ℝ × (ℝ × ℓ²)`.
* `CobordismLow.FramedSurface.translate`: translation in the height and the time.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- The Hilbert space `ℓ²` of square-summable real sequences, in which manifolds are embedded. -/
abbrev Ambient : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The space `ℝ × (ℝ × ℓ²)` in which surfaces are embedded, with coordinates the height `s`, the
time `t` and the position `u`. -/
abbrev SurfaceSpace : Type := ℝ × (ℝ × Ambient)

/-- The height and the time of a point. -/
def heightTime (q : SurfaceSpace) : ℝ × ℝ := (q.1, q.2.1)

/-- The height and the time depend continuously on the point. -/
theorem continuous_heightTime : Continuous heightTime :=
  continuous_fst.prodMk (continuous_fst.comp continuous_snd)

section Submanifold

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ}

/-- A smooth parametrisation of a piece of `S` by an open subset of `ℝ^d`, with a smooth
retraction onto the parameters from an open subset of the ambient space.

See more: standard textbooks
Convention: the ambient space may be infinite-dimensional, so the chart carries a smooth retraction from an open subset of it. -/
structure SubmanifoldChart (d : ℕ) (S : Set V) where
  /-- The open set of parameters. -/
  domain : Set (Fin d → ℝ)
  /-- The open subset of `V` in which `S` is parametrised. -/
  source : Set V
  /-- The parametrisation. -/
  param : (Fin d → ℝ) → V
  /-- The retraction onto the parameters. -/
  coord : V → Fin d → ℝ
  isOpen_domain : IsOpen domain
  isOpen_source : IsOpen source
  contDiffOn_param : ContDiffOn ℝ ∞ param domain
  contDiffOn_coord : ContDiffOn ℝ ∞ coord source
  param_mem : ∀ x ∈ domain, param x ∈ S ∩ source
  coord_mem : ∀ p ∈ source, coord p ∈ domain
  coord_param : ∀ x ∈ domain, coord (param x) = x
  param_coord : ∀ p ∈ S ∩ source, param (coord p) = p

/-- `S` is a smooth `d`-dimensional submanifold without boundary of the normed space `V`: each of
its points lies in the source of a chart. -/
def IsSubmanifold (d : ℕ) (S : Set V) : Prop :=
  ∀ p ∈ S, ∃ c : SubmanifoldChart d S, p ∈ c.source

/-- `v` is a linearly independent family of vectors tangent to `S` at the point `p` of `S`. On a
`d`-dimensional submanifold these are the bases of the tangent space. -/
def IsTangentFrame (S : Set V) (p : V) (v : Fin d → V) : Prop :=
  p ∈ S ∧ LinearIndependent ℝ v ∧ ∀ i, v i ∈ Submodule.span ℝ (tangentConeAt ℝ S p)

variable {S : Set V}

/-- The translate of a chart. -/
def SubmanifoldChart.translate (c : SubmanifoldChart d S) (a : V) :
    SubmanifoldChart d {p | p - a ∈ S} where
  domain := c.domain
  source := {p | p - a ∈ c.source}
  param x := c.param x + a
  coord p := c.coord (p - a)
  isOpen_domain := c.isOpen_domain
  isOpen_source := c.isOpen_source.preimage (by fun_prop)
  contDiffOn_param := c.contDiffOn_param.add contDiffOn_const
  contDiffOn_coord :=
    c.contDiffOn_coord.comp (contDiff_id.sub contDiff_const).contDiffOn fun _ hp ↦ hp
  param_mem x hx := by simpa using c.param_mem x hx
  coord_mem p hp := c.coord_mem _ hp
  coord_param x hx := by simpa using c.coord_param x hx
  param_coord p hp := by simp [c.param_coord _ hp]

/-- A translate of a submanifold is a submanifold. -/
theorem IsSubmanifold.translate (hS : IsSubmanifold d S) (a : V) :
    IsSubmanifold d {p | p - a ∈ S} := fun p hp ↦
  (hS _ hp).elim fun c hc ↦ ⟨c.translate a, hc⟩

/-- A tangent frame of a set is one of each of its translates, at the translated point. -/
theorem IsTangentFrame.translate {p : V} {v : Fin d → V} (h : IsTangentFrame S p v) (a : V) :
    IsTangentFrame {q | q - a ∈ S} (p + a) v := by
  refine ⟨by simpa using h.1, h.2.1, fun i ↦ Submodule.span_mono (fun w hw ↦ ?_) (h.2.2 i)⟩
  have := (((hasFDerivAt_id (𝕜 := ℝ) p).add_const a).hasFDerivWithinAt
    (s := S)).mapsTo_tangent_cone hw
  refine tangentConeAt_mono ?_ this
  rintro _ ⟨q, hq, rfl⟩
  simpa using hq

end Submanifold

/-- A framed surface in `ℝ × (ℝ × ℓ²)`: a smooth two-dimensional submanifold without boundary,
not required to be compact, with two vector fields, smooth along it, that form a basis of its
tangent space at each of its points, that is, with a trivialisation of its tangent bundle. The
vector fields are zero away from the surface, so that two framed surfaces with the same carrier
and the same fields on it are equal.

See more: pstragowski-dualizable-objects-bicategories p.55
Convention: surfaces are embedded in ℝ × ℝ × ℓ², with the height and time as the first two coordinates; a framing is an ordered pair of smooth tangent vector fields forming a basis, extended by zero off the surface. -/
@[ext]
structure FramedSurface where
  /-- The underlying set. -/
  carrier : Set SurfaceSpace
  /-- The two vector fields. -/
  frame : SurfaceSpace → Fin 2 → SurfaceSpace
  isSubmanifold : IsSubmanifold 2 carrier
  contDiffOn_frame : ContDiffOn ℝ ∞ frame carrier
  isTangentFrame : ∀ p ∈ carrier, IsTangentFrame carrier p (frame p)
  frame_eq_zero : ∀ p ∉ carrier, frame p = 0

namespace FramedSurface

/-- The framed surface moved by `a` in height and by `b` in time. -/
def translate (S : FramedSurface) (a b : ℝ) : FramedSurface where
  carrier := {q | q - (a, (b, 0)) ∈ S.carrier}
  frame q := S.frame (q - (a, (b, 0)))
  isSubmanifold := S.isSubmanifold.translate _
  contDiffOn_frame :=
    S.contDiffOn_frame.comp (contDiff_id.sub contDiff_const).contDiffOn fun _ hp ↦ hp
  isTangentFrame p hp := by
    simpa using (S.isTangentFrame _ hp).translate (a, ((b, 0) : ℝ × Ambient))
  frame_eq_zero _ hp := S.frame_eq_zero _ hp

/-- A framed surface is invariant under all translations in height. -/
def IsHeightInvariant (S : FramedSurface) : Prop :=
  ∀ a, S.translate a 0 = S

end FramedSurface

end CobordismLow
