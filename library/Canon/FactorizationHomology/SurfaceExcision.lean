/-
Collar-gluings of surfaces with corners.
-/
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Canon.FactorizationHomology.Surface

/-!
# Collar-gluings of surfaces

A collar-gluing presents a surface `M` as the union of two open pieces that overlap in a
collar, the product of a curve with an open interval.  It is recorded by a real function `f` on
`M` with values in `[-1, 1]`: the pieces are `f ⁻¹' [-1, 1)` and `f ⁻¹' (-1, 1]`, the collar is
`f ⁻¹' (-1, 1)`, a neighbourhood of the curve `f ⁻¹' {0}`.  The surfaces may have boundary and
corners, and then so may the curve.

## Main definitions

* `FactorizationHomology.IsManifoldWithCorners n X`: the space `X` is a topological manifold
  with corners of dimension `n`.
* `FactorizationHomology.Surface.IsCollarGluing M f`: the function `f` is a collar-gluing of
  the surface `M`.
* `FactorizationHomology.Surface.collar M hf`: for a collar-gluing `f`, with `hf` the proof that it
  is one, the collar `f ⁻¹' (-1, 1)`, as a surface.
* `FactorizationHomology.Surface.IsCollarTrivialization M f g`: the homeomorphism `g` from the
  collar onto a product `Y × ℝ` is a trivialisation of the collar.
-/

universe u

open scoped NNReal

noncomputable section

namespace FactorizationHomology

/-- The topological space `X` is a *manifold with corners* of dimension `n`: it is Hausdorff
and paracompact, and it is locally modelled on the spaces `ℝ≥0^k × ℝ^l` with `k + l = n`:
every point of `X` has an open neighbourhood that is homeomorphic to an open subset of one of
them.  For `n = 1` the models are the line and the closed half-line, and the manifolds with
corners of dimension one are the curves with or without end points: disjoint unions of lines,
circles and intervals.

See more: bzbj-integrating-quantum-groups p.16
Convention: a topological notion, without a smooth structure; the number `k` of nonnegative coordinates of the model may differ from point to point, and a chart need not send its point to a corner of the model. -/
def IsManifoldWithCorners (n : ℕ) (X : Type*) [TopologicalSpace X] : Prop :=
  T2Space X ∧ ParacompactSpace X ∧
    ∀ x : X, ∃ (k l : ℕ) (e : OpenPartialHomeomorph X ((Fin k → ℝ≥0) × (Fin l → ℝ))),
      k + l = n ∧ x ∈ e.source

namespace Surface

variable {s : Bool}

/-- The continuous real function `f` on the surface `M` is a *collar-gluing* of `M`:

* `f` takes its values in the closed interval `[-1, 1]`;
* the restriction `f ⁻¹' (-1, 1) → (-1, 1)` of `f` over the open interval is a bundle of
  manifolds: the level set `f ⁻¹' {0}` is a manifold with corners of dimension one, and every
  point of `(-1, 1)` lies in the base set of a local trivialisation of the restricted map whose
  fibre is this level set.

The two pieces that are glued are `X₊ = f ⁻¹' [-1, 1)` and `X₋ = f ⁻¹' (-1, 1]`; they overlap
in the collar `f ⁻¹' (-1, 1)`, which is homeomorphic to the product of `Y = f ⁻¹' {0}` with an
open interval.

See more: bzbj-integrating-quantum-groups p.17 ; ayala-francis-factorization-homology p.18
Convention: a manifold bundle is a locally trivial bundle of topological spaces whose fibre is a manifold with corners of dimension one less; the fibre is the level set over 0 (the base is connected, so every fibre is homeomorphic to it); nothing smooth is asked of `f`. -/
def IsCollarGluing (M : Surface.{u} s) (f : C(M, ℝ)) : Prop :=
  (∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) ∧
  IsManifoldWithCorners 1 (f ⁻¹' {(0 : ℝ)}) ∧
  ∀ t : Set.Ioo (-1 : ℝ) 1,
    ∃ e : Bundle.Trivialization (f ⁻¹' {(0 : ℝ)}) ((Set.Ioo (-1 : ℝ) 1).restrictPreimage f),
      t ∈ e.baseSet

/-- The *collar* of the collar-gluing `f` of the surface `M`: the overlap `f ⁻¹' (-1, 1)` of the
two pieces `f ⁻¹' [-1, 1)` and `f ⁻¹' (-1, 1]`, as an open subsurface, with the framing or the
orientation restricted from `M`.  It is the part of `M` over which `f` is a bundle with fibre the
curve `Y = f ⁻¹' {0}`, and so a tubular neighbourhood `Y × ℝ` of that curve.

See more: bzbj-integrating-quantum-groups p.18 ; ayala-francis-factorization-homology p.18 -/
@[nolint unusedArguments]
def collar (M : Surface.{u} s) {f : C(M, ℝ)} (_hf : M.IsCollarGluing f) : Surface.{u} s :=
  M.restrict ⟨f ⁻¹' Set.Ioo (-1 : ℝ) 1, isOpen_Ioo.preimage f.continuous⟩

/-- The homeomorphism `g`, from the collar `f ⁻¹' (-1, 1)` of the real function `f` on the
surface `M` onto the product of a space `Y` with the real line, is a *trivialisation of the
collar*: it is a homeomorphism over an increasing bijection `ψ` from the line onto the open
interval `(-1, 1)`, which means that `f x = ψ t` for every point `x` of the collar with
`g x = (y, t)`.  So `g` carries the level sets of `f` in the collar to the slices `Y × {t}`,
and the piece `f ⁻¹' [-1, 1)` lies on the side where the coordinate `t` decreases.
The space `Y` is then a copy of the level set `f ⁻¹' {0}`.

See more: bzbj-integrating-quantum-groups p.18
See more: ayala-francis-factorization-homology p.18
Convention: g trivialises the bundle of Definition 3.13 of Ayala–Francis, so it lies over (-1, 1), read on the line by an increasing bijection; Y is any space, then homeomorphic to the level set over 0; f need not be assumed a collar-gluing: with values in [-1, 1] and Y a curve with or without end points it is one. -/
def IsCollarTrivialization (M : Surface.{u} s) (f : C(M, ℝ)) {Y : Type*} [TopologicalSpace Y]
    (g : ↥(f ⁻¹' Set.Ioo (-1 : ℝ) 1) ≃ₜ Y × ℝ) : Prop :=
  ∃ ψ : ℝ ≃o Set.Ioo (-1 : ℝ) 1, ∀ x : ↥(f ⁻¹' Set.Ioo (-1 : ℝ) 1), f x.1 = ψ (g x).2

end Surface

end FactorizationHomology
