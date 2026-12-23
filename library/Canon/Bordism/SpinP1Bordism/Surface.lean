/-
Closed oriented surfaces with a spin structure and a p₁-structure.
-/
import Canon.AlgebraicTopology.TQFT.Invertible.CentralExtension
import Canon.Bordism.SpinBordism

/-!
# Surfaces with a spin structure and a p₁-structure

The quantum invariants of spin three-manifolds have a framing anomaly, so the theory that extends
them lives on surfaces that carry a p₁-structure besides the spin structure.  These are the objects
of a symmetric monoidal category, with the disjoint union as product and the surface without points
as unit; its morphisms are in `Canon.Bordism.SpinP1Bordism`.

## Main definitions

* `BordismB.SpinP1Surface`: surfaces with both structures.
* `BordismB.SpinP1Surface.empty`: the surface without points.
* `BordismB.SpinP1Surface.IsSum S S' σ α`: disjoint unions.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Manifold.P1Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Orientation I M} {o' : Orientation I' M'} {k : ℕ}

/-- The p₁-structure `α` of `M` is the pull-back of the p₁-structure `β` of `M'` by the differential
of the map `f`. -/
def IsPullback (α : P1Lift o k) (f : M → M') (β : P1Lift o' k) : Prop :=
  ∀ (x : M) (u : (Fin k → ℝ) × TangentSpace I x),
    α.toFun x u = β.toFun (f x) (u.1, mfderiv I I' f x u.2)

/-- The p₁-structure of a manifold without points. -/
def ofIsEmpty [IsEmpty M] (o : Orientation I M) (h : k + finrank ℝ E = 3) : P1Lift o k where
  toFun x := isEmptyElim x
  continuous_toFun := continuous_iff_continuousAt.2 fun q => isEmptyElim q.2.proj
  add_finrank := h
  det_sign x := isEmptyElim x

end Manifold.P1Lift

namespace BordismB

/-- A **spin surface with p₁-structure**: a closed oriented surface with a spin structure and a
p₁-structure.  The spin structures are the double coverings of the bundle of frames, nontrivial on
every fibre, with one point marked over every frame, by
`Checks.MarkedSpinCovering.existsUnique_of_isDoubleCovering` and
`Checks.MarkedSpinCovering.exists_isCoveringOf`.  The p₁-structures are the lifts of the classifying
map of the tangent bundle to the homotopy fibre of `p₁`, up to homotopy, by
`Manifold.P1Fibre.exists_natural_bijection`.  These surfaces are the objects of the category on
which spin topological quantum field theories are defined.

See more: Freed, Bordism: old and new, Definition 9.19 (after Blanchet and Masbaum, 1996)
See more: schommer-pries-invertible-tft p.61
See more: freed-teleman-gapped-boundary-3d p.3
See more: rowell-wang-math-tqc p.42
Convention: the tangential structure is a p₁-structure, on the tangent bundle with a line in front, and a spin structure at once; a spin structure is a lift of the frame bundle given by its transport along paths of oriented frames; the surface is closed, possibly disconnected or empty. -/
structure SpinP1Surface where
  /-- The surface. -/
  manifold : ClosedOrientedManifold 2
  /-- The p₁-structure. -/
  p1Structure : Manifold.P1Lift manifold.orientation 1
  /-- The spin structure. -/
  spin : Manifold.RigidSpinStructure manifold.orientation

namespace SpinP1Surface

/-- The spin surface, the p₁-structure forgotten. -/
def toSpinSurface (S : SpinP1Surface) : SpinSurface :=
  ⟨S.manifold, S.spin⟩

/-- The **empty** spin surface with p₁-structure: the surface without points, with its one spin
structure and its one p₁-structure (`BordismB.SpinP1BordismSanity.eq_empty`).  It is the monoidal
unit for disjoint union (`BordismB.SpinP1Surface.carries_sumEmpty`).

See more: rowell-wang-math-tqc p.42
See more: freed-teleman-gapped-boundary-3d p.3
See more: schommer-pries-invertible-tft p.61
Convention: the unit for disjoint union; without points there is no choice of a spin structure or a p₁-structure. -/
def empty : SpinP1Surface :=
  haveI : IsEmpty (ClosedOrientedManifold.empty 2).carrier :=
    ExtendedSurface.isEmpty_surface_empty
  { manifold := ClosedOrientedManifold.empty 2
    p1Structure := .ofIsEmpty _ (congrArg (1 + ·) finrank_euclideanSpace_fin)
    spin := SpinSurface.empty.spin }

instance : EmptyCollection SpinP1Surface :=
  ⟨empty⟩

/-- The spin structure `σ` and the p₁-structure `α` on the disjoint union of the surfaces of `S` and
`S'` are the **unions** of those of `S` and `S'`: they pull back to them along the two inclusions.
This holds exactly if the surface so obtained is the monoidal product of `S` and `S'` in the
category of spin bordisms with p₁-structure: `BordismB.SpinP1Surface.isSum_iff_union_eq_tensorObj`.

See more: rowell-wang-math-tqc p.42
See more: schommer-pries-invertible-tft p.61
Convention: the monoidal product of objects, as a predicate on the structures of the disjoint union, `S` first; pull-backs are exact, so `σ` and `α` are unique. -/
def IsSum (S S' : SpinP1Surface)
    (σ : Manifold.RigidSpinStructure (S.manifold.sum S'.manifold).orientation)
    (α : Manifold.P1Lift (S.manifold.sum S'.manifold).orientation 1) : Prop :=
  (S.spin.IsPullback (M' := (S.manifold.sum S'.manifold).carrier) Sum.inl σ Set.univ ∧
    S'.spin.IsPullback (M' := (S.manifold.sum S'.manifold).carrier) Sum.inr σ Set.univ) ∧
  S.p1Structure.IsPullback (M' := (S.manifold.sum S'.manifold).carrier) Sum.inl α ∧
    S'.p1Structure.IsPullback (M' := (S.manifold.sum S'.manifold).carrier) Sum.inr α

end SpinP1Surface

end BordismB
