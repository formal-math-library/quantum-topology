/-
Systems of arcs and closed curves in a manifold: parameters, velocities, homotopy.
-/
import Canon.Clasper.Link
import Canon.Manifold.Orientation

/-!
# Systems of arcs and closed curves

A link with `a` arcs and `c` circles, a singular link of the same pattern, and the members of a
homotopy between two of them are all maps into the manifold `M` of one parameter space: the
disjoint union of `a` copies of the interval `[0, 1]` and of `c` circles.  This file fixes that
parameter space and collects the vocabulary for such maps that does not depend on their being
embeddings.

## Main definitions

* `Clasper.CurveParam a c`: the parameter space, the circles being the real line modulo `2π`.
* `Clasper.SameParam`: two parameters stand for the same point.
* `Clasper.velocity`: the velocity vector of a curve system at a parameter.
* `Clasper.drift`: the velocity of a point of a family of curve systems when one coordinate of
  the parameter of the family varies.
* `Clasper.IsProper`: the arcs end transversally on the boundary of `M`, and nothing else of the
  curve system meets the boundary.
* `Clasper.IsPositiveFrame`: three tangent vectors form a positively oriented basis.
* `Clasper.CurveHomotopic`: homotopy of curve systems relative to the end points of the arcs.
* `Clasper.Link.curves`: the curve system of a link.
-/

open scoped Manifold ContDiff
open Set Module

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c k : ℕ}

/-- The points of the disjoint union of `a` copies of the interval `[0, 1]` and `c` circles, the
circles being parametrised by the real line modulo `2π`: a left summand `(i, t)` is the point `t`
of the `i`-th interval and a right summand `(j, s)` the point of the `j`-th circle with
parameter `s`.  A system of `a` arcs and `c` closed curves in `M` is a map `CurveParam a c → M`
that takes the same value on parameters standing for the same point of a circle. -/
abbrev CurveParam (a c : ℕ) : Type :=
  (Fin a × Icc (0 : ℝ) 1) ⊕ (Fin c × ℝ)

/-- Two parameters stand for the same point: they are equal, or they lie on the same circle and
differ by a multiple of the period `2π`. -/
def SameParam (x y : CurveParam a c) : Prop :=
  Sum.LiftRel (fun p q => p = q) (fun p q => p.1 = q.1 ∧ ∃ n : ℤ, p.2 - q.2 = n * (2 * Real.pi)) x y

/-- The velocity of a curve system `S` in `M` at a parameter, as a vector of the model space `E`,
which is the tangent space of `M` at the point: the derivative of the arc, or of the closed curve,
through that parameter, applied to the unit tangent vector of the interval or of the line. -/
noncomputable def velocity (I : ModelWithCorners ℝ E H) (S : CurveParam a c → M) :
    CurveParam a c → E :=
  Sum.elim (fun p => mfderiv (𝓡∂ 1) I (fun t => S (Sum.inl (p.1, t))) p.2 1)
    (fun p => mfderiv 𝓘(ℝ, ℝ) I (fun s => S (Sum.inr (p.1, s))) p.2 (1 : ℝ))

/-- The velocity of the point `F u x` of a family `F` of curve systems when the coordinate `u l`
of the parameter `u` of the family varies and the point `x` of the parametrising curves is kept,
as a vector of the model space `E`. -/
noncomputable def drift (I : ModelWithCorners ℝ E H) (F : (Fin k → ℝ) → CurveParam a c → M)
    (u : Fin k → ℝ) (l : Fin k) (x : CurveParam a c) : E :=
  mfderiv 𝓘(ℝ, ℝ) I (fun s => F (Function.update u l s) x) (u l) (1 : ℝ)

/-- The curve system `S` sits properly in the manifold `M`: a point of an arc lies on the boundary
of `M` exactly when it is one of the two end points of the arc; at its end points an arc is not
tangent to the boundary, in the sense that some smooth function on `M` vanishing on the boundary
has a non-zero derivative along the arc there; and the closed curves lie in the interior
of `M`. -/
def IsProper (I : ModelWithCorners ℝ E H) (S : CurveParam a c → M) : Prop :=
  (∀ (i : Fin a) (t : Icc (0 : ℝ) 1),
    S (Sum.inl (i, t)) ∈ I.boundary M ↔ (t : ℝ) = 0 ∨ (t : ℝ) = 1) ∧
  (∀ (i : Fin a) (t : Icc (0 : ℝ) 1), ((t : ℝ) = 0 ∨ (t : ℝ) = 1) →
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ I.boundary M, f x = 0) ∧
      mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s => f (S (Sum.inl (i, s)))) t ≠ 0) ∧
  ∀ (j : Fin c) (s : ℝ), S (Sum.inr (j, s)) ∈ I.interior M

/-- The three tangent vectors `v 0, v 1, v 2` at the point `p` of the oriented manifold `M` form,
in this order, a positively oriented basis of the tangent space; in particular `M` has
dimension three. -/
def IsPositiveFrame [IsManifold I 1 M] (o : Manifold.Orientation I M) (p : M) (v : Fin 3 → E) :
    Prop :=
  ∃ (h : finrank ℝ E = 3) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p)),
    (∀ i, b i = v (Fin.cast h i)) ∧ b.orientation = o.toFun p

/-- Two systems of `a` arcs and `c` closed curves in `M` are homotopic relative to the end points:
there is a family `h s` of such systems, continuous in `s` and the point of the parametrising
curves together, with `h 0 = S` and `h 1 = S'`, in which every member takes the same value on
parameters standing for the same point of a circle and the arcs keep the end points of `S`.  No
member of the family need be an embedding or an immersion. -/
def CurveHomotopic (S S' : CurveParam a c → M) : Prop :=
  ∃ h : ℝ → CurveParam a c → M,
    Continuous (fun p : ℝ × CurveParam a c => h p.1 p.2) ∧ h 0 = S ∧ h 1 = S' ∧
    (∀ (s : ℝ) (i : Fin a), h s (Sum.inl (i, 0)) = S (Sum.inl (i, 0)) ∧
      h s (Sum.inl (i, 1)) = S (Sum.inl (i, 1))) ∧
    ∀ (s : ℝ) (x y : CurveParam a c), SameParam x y → h s x = h s y

/-- The curve system of a link: its arcs and its circle components. -/
def Link.curves {P : Fin a × Bool → M} (γ : Link I M P c) : CurveParam a c → M :=
  Sum.elim (fun p => γ.arc p.1 p.2) (fun p => γ.toFun p.1 p.2)

end Clasper
