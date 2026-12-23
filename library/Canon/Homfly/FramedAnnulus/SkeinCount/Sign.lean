/-
The signs of rigid holomorphic curves with boundary on an oriented spin Lagrangian threefold.
-/
import Canon.Geometry.Manifold.RiemannSurface.Bordered
import Canon.Geometry.Manifold.Symplectic.Tame
import Canon.InstantonFloer.Orientation
import Canon.Manifold.SpinStructure

/-!
# Signs of holomorphic curves with boundary

Let `u : S → X` be an immersed curve in a symplectic manifold, holomorphic for a tame almost
complex structure `J`, with boundary on a Lagrangian threefold `L` that is oriented and has a spin
structure.  Surfaces near `u` are graphs of normal fields, so the deformations of the curve are
governed by a Cauchy-Riemann operator `D` on the normal bundle `N`, with the normal directions of
`L` as boundary condition.  An orientation of the index of `D` gives a sign to each framing of `D`,
that is, to each way to make `D` bijective by finitely many unknowns and equations.  For a rigid
curve that is cut out transversally `D` is bijective, and the sign of the curve is that of the
framing that adds nothing.

The spin structure orients the index of every such curve.  Along the boundary the normal
directions of `L` are oriented planes; their rotation by a right angle is extended to a rotation
`I` of `N` that commutes with `J`.  The operator `D` is deformed to its part that commutes with
`I`, and this part has a complex orientation.  Two extensions `I` differ by the degree of the
complex line bundle `I = J`.  So the extension is fixed by a field without zeros in this line
bundle, with the boundary values `ξ - J ν`, where `ξ` and `ν` complete the direction of the
boundary to a positive frame of `L` that closes up around the boundary in the spin structure.
Components without boundary are oriented by `J` itself.

## Main definitions

* `SkeinCount.linearisedEquation`: the linearised Cauchy-Riemann equation.
* `SkeinCount.IsNormalRotation`, `SkeinCount.IsBoundaryFrame`, `SkeinCount.IsAdapted`: the
  rotation `I`, the frames of `L` along the boundary, and the field that links them.
* `SkeinCount.normalOperator`: the normal operator and its deformation.
* `Supplements.HasIndexSign`: the orientation of the index.
* `SkeinCount.HasSign`: the sign of a rigid curve.
-/

open scoped Manifold ContDiff Topology
open Set SingularInstanton Manifold

noncomputable section

namespace SkeinCount

/-- Multiplication by `i` on the tangent planes of a surface, where the vector `v` is the complex
number `v 1 + i v 0`. -/
def turn : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (EuclideanSpace.single 0 (1 : ℝ)) -
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single 1 (1 : ℝ))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type*} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]
  (J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (u : S → X)

/-- The almost complex structure at the point `x`, in the chart at `x`. -/
def structureAt (x : X) : E →L[ℝ] E :=
  J x

/-- The almost complex structure at the point with the coordinates `y` in the chart at `x₀`, in
this chart. -/
def structureInChart (x₀ : X) (y : E) : E →L[ℝ] E :=
  let x := (extChartAt 𝓘(ℝ, E) x₀).symm y
  (tangentCoordChange 𝓘(ℝ, E) x x₀ x).comp
    ((structureAt J x).comp (tangentCoordChange 𝓘(ℝ, E) x₀ x x))

/-- The differential of the curve `u` at `p`. -/
def curveDeriv (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u p

/-- The derivative at `p` of the field `w` of tangent vectors along `u`, in the chart at `u p`. -/
def alongDeriv (w : S → E) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q) (w q)) p

/-- The derivative of `du + J ∘ du ∘ i` when the holomorphic curve `u` moves along the field `w`,
at `p` and in the chart at `u p`. -/
def linearisedEquation (w : S → E) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  alongDeriv u w p + (structureAt J (u p)).comp ((alongDeriv u w p).comp turn) +
    (fderiv ℝ (structureInChart J (u p)) (extChartAt 𝓘(ℝ, E) (u p) (u p)) (w p)).comp
      ((curveDeriv u p).comp turn)

/-- The field `w` of tangent vectors along `u` is smooth. -/
def IsSmoothAlong (w : S → E) : Prop :=
  ContMDiff (𝓡∂ 2) 𝓘(ℝ, E).tangent ∞ fun p => (⟨u p, w p⟩ : TangentBundle 𝓘(ℝ, E) X)

/-- `I` is a smooth field of rotations by a right angle of planes normal to `u`, and commutes with
`J`: it kills the tangent planes of the curve, and `-I²` is a projection along them. -/
def IsNormalRotation (I : S → E →L[ℝ] E) : Prop :=
  (∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => I p (w p)) ∧
    ∀ p e, (I p e = 0 ↔ e ∈ range (curveDeriv u p)) ∧ I p (I p (I p e)) = -I p e ∧
      I p (structureAt J (u p) e) = structureAt J (u p) (I p e)

/-- The operator `D - (r / 2) (D + I D I)` on normal fields, where `D` is the normal part of the
linearised equation: it is `D` for `r = 0`, and the part of `D` that commutes with `I` for
`r = 1`. -/
def normalOperator (I : S → E →L[ℝ] E) (r : ℝ) (w : S → E) (p : S) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
  -(I p).comp ((1 - r / 2) • (I p).comp (linearisedEquation J u w p) +
    (r / 2) • linearisedEquation J u (fun q => I q (w q)) p)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] (i : M → X) {o : Orientation (𝓡 3) M}

/-- The differential of the threefold at `m`. -/
def threefoldDeriv (m : M) : EuclideanSpace ℝ (Fin 3) →L[ℝ] E :=
  mfderiv (𝓡 3) 𝓘(ℝ, E) i m

/-- The normal fields with boundary condition: the smooth fields in the planes of `I` that are, at
the boundary, normal parts of vectors tangent to the threefold. -/
def normalSections (I : S → E →L[ℝ] E) : Set (S → E) :=
  {w | IsSmoothAlong u w ∧ (∀ p, I p (I p (w p)) = -w p) ∧
    ∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧ ∃ v, w p = -I p (I p (threefoldDeriv i m v))}

/-- The right-hand sides of the normal equation: the smooth antilinear forms on the surface with
values in the planes of `I` that vanish near the boundary. -/
def normalForms [BorderedRiemannSurface S] (I : S → E →L[ℝ] E) :
    Set (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :=
  {f | ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, E).tangent ∞ (fun v : TangentBundle (𝓡∂ 2) S =>
      (⟨u v.1, f v.1 v.2⟩ : TangentBundle 𝓘(ℝ, E) X)) ∧
    (∀ p v, I p (I p (f p v)) = -f p v ∧ f p (turn v) = -structureAt J (u p) (f p v)) ∧
    ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f p = 0}

/-- The linear forms on fields along the surface that depend on the value at one point. -/
def pointForms (S E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Set ((S → E) → ℝ) :=
  {l | ∃ (p : S) (a : E →L[ℝ] ℝ), l = fun w => a (w p)}

/-- The `k`-th vector of a frame of the threefold, as a tangent vector of `X`. -/
def frameVector (b : OrientedFrameBundle o) (k : Fin 3) : E :=
  threefoldDeriv i b.proj (b.vec (finCongr finrank_euclideanSpace_fin.symm k))

/-- The positive frames `f` of the threefold along the boundary of `u` begin with the direction of
the boundary, the surface on its left, and close up around the boundary in the spin structure. -/
def IsBoundaryFrame [ConnectedSpace M] {p₀ : OrientedFrameBundle o} (s : SpinStructureB o p₀)
    (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)) : Prop :=
  (∀ p, i (f p).proj = u p ∧
      ∃ r > 0, frameVector i (f p) 0 = curveDeriv (E := E) u p (EuclideanSpace.single 1 r)) ∧
    ∀ (γ : C(Circle, (𝓡∂ 2).boundary S)) (g : FundamentalGroup (OrientedFrameBundle o) p₀),
      FundamentalGroup.RepresentsLoop g (f.comp γ) → s.1 g = 1

/-- The rotation `I` turns the second vector `ξ` of the boundary frames `f` to the third, `ν`, and
the normal part of `ξ - J ν` extends to a field without zeros on which `I` is `J`.  On components
without boundary `I` is the normal part of `J`. -/
def IsAdapted (I : S → E →L[ℝ] E) (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)) : Prop :=
  (∀ p, Disjoint (connectedComponent p) ((𝓡∂ 2).boundary S) →
      ∀ v, I p v = -I p (I p (structureAt J (u p) v))) ∧
    (∀ p : (𝓡∂ 2).boundary S,
      I p (frameVector i (f p) 1) = -I p (I p (frameVector i (f p) 2))) ∧
    ∃ e : S → E, IsSmoothAlong u e ∧ (∀ p, e p ≠ 0 ∧ I p (e p) = structureAt J (u p) (e p)) ∧
      ∀ p : (𝓡∂ 2).boundary S, e p =
        -I p (I p (frameVector i (f p) 1 - structureAt J (u p) (frameVector i (f p) 2)))

/-- The spin structure `s` of the oriented Lagrangian threefold `i` orients the index of every
immersed compact holomorphic curve `u` with boundary on `i`: the border `b`, whose finitely many
unknowns and equations make the normal operator of `u` bijective, has the sign `σ` for this
orientation.

Here the almost complex structure `J` is tamed by a symplectic form for which `i` is Lagrangian, and
the normal operator `D` acts on fields in the planes of the projection `P`.  Positive frames of the
threefold along the boundary that close up in the spin structure trivialise the boundary condition
of `D`, and a rotation `I` of the normal planes is adapted to them.  Transport along the operators
`D - (r / 2) (D + I D I)` carries the orientation that `b` gives to `σ` times the complex
orientation of the part of `D` that commutes with `I`.  Another rotation or other frames give the
same sign; forms that vanish near the boundary see the whole cokernel.  The field that links `I` to
the frames makes `u` smooth.

The source deforms a curve with boundary into a closed curve with discs attached.  It orients the
closed part by `J`, where `I` is used here.  For a connected curve of genus `g` with boundary, on a
Lagrangian of Maslov class zero, the sign for `J` is `(-1) ^ (g - 1)` times the sign for `I`.  Only
with `I` does the relation `L₊ - L₋ = z L₀` hold at all crossings.

See more: ekholm-shende-skeins-branes p.33
Convention: closed components have the complex orientation; with boundary, the constants on attached discs and the bundle on a closed curve, into which the source deforms, are both complex for I and oriented so; the free sign is that of L₊ - L₋ = z L₀ (p. 42), as the line where I is J is trivial. -/
def _root_.Supplements.HasIndexSign [FiniteDimensional ℝ E] [BorderedRiemannSurface S]
    [ConnectedSpace M] {p₀ : OrientedFrameBundle o} (s : SpinStructureB o p₀)
    (P : S → E →L[ℝ] E) (b : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)) (σ : ℤˣ) :
    Prop :=
  IsAlmostComplexStructure J ∧
    (∃ η : SymplecticForm 𝓘(ℝ, E) X, η.IsTamed J ∧ η.IsLagrangianEmbedding (𝓡 3) i) ∧
    CompactSpace S ∧ (∀ p v, curveDeriv u p (turn v) = structureAt J (u p) (curveDeriv u p v)) ∧
    ∃ (I : S → E →L[ℝ] E) (f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o))
      (c : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)),
      (∀ p, (I p).comp (I p) = -P p) ∧ IsNormalRotation J u I ∧ IsBoundaryFrame (E := E) u i s f ∧
      IsAdapted J u i I f ∧
      c.IsComplexFraming (normalOperator J u I 1) (fun w p => I p (w p))
        (fun h p => (I p).comp (h p)) (normalSections u i I) (normalForms J u I)
        (pointForms S E) ∧
      TransportSign (normalOperator J u I) (normalSections u i I) (normalForms J u I)
        (pointForms S E) b c σ

/-- The compact holomorphic curve `u`, with boundary on the oriented Lagrangian threefold `i` with
the spin structure `s`, is cut out transversally and has the sign `σ`.

That is, the normal operator of `u` is bijective, and the border without unknowns and equations has
the sign `σ` for the orientation of the index.  Other normal planes give the same sign.

See more: ekholm-shende-skeins-branes p.33
See more: ekholm-shende-skeins-branes p.42
See more: ekholm-shende-skeins-branes p.37
Convention: closed components have the complex orientation; with boundary, the constants on attached discs and the bundle on a closed curve, into which the source deforms, are both complex for I and oriented so; the free sign is that of L₊ - L₋ = z L₀ (p. 42), as the line where I is J is trivial. -/
def HasSign [FiniteDimensional ℝ E] [BorderedRiemannSurface S] [ConnectedSpace M]
    {p₀ : OrientedFrameBundle o} (s : SpinStructureB o p₀) (σ : ℤˣ) : Prop :=
  ∃ P, Supplements.HasIndexSign J u i s P ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩ σ

end SkeinCount
