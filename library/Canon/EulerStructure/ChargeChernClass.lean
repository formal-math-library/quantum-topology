import Canon.AlgebraicTopology.SingularChainComplex
import Canon.EulerStructure.Charge
import Canon.EulerStructure.Opposite
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Logic.Relation

/-!
# The Chern class of an Euler structure of an oriented three-manifold

Let `M` be a compact oriented 3-manifold whose boundary, which may be empty, consists of tori.
The first homology group of `M` acts on its smooth Euler structures: the class of an oriented knot
turns over, inside a solid torus about the knot, a field which runs against the knot there, and a
sum of classes of knots acts by one such twist after another.  The Chern class `c(σ) = σ / σ⁻¹` of
a structure is the class that carries the opposite structure `σ⁻¹` to `σ`.

For the closed manifold obtained by surgery on a framed link of the 3-sphere the structures are
the `e^M_k` of the charges `k`, and Turaev's formula (1.5.c) gives `c(e^M_k)` as the combination
of the meridian classes with the coefficients `k j - 1`.  The formula is a property, not the
definition, and neither is the class dependent on the presentation.

## Main definitions

* `FurtherTheory.IsEulerChernClass o σ h`: `h` is the Chern class `σ / σ⁻¹` of `σ`.
* `Manifold3.IsChargeChernClass o Tb φ k σ h`: `σ` is `e^M_k` and `h` is its Chern class.

The notions that the first is made of are in the namespace `FurtherTheory.IsEulerChernClass`:

* `IsSolidTorus I V`: the map `V` gives a solid torus about a knot its coordinates.
* `IsTwist V u v`: the field `v` is the field `u` twisted along the knot of `V`.
* `HomologyAction h s t`: the class `h` of first homology carries the structure `s` to `t`.
-/

universe u

open scoped Manifold ContDiff
open Set Metric AlgebraicTopology SmoothEulerStructure

noncomputable section

namespace FurtherTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

namespace IsEulerChernClass

/-- The map `V` gives a solid torus about an oriented knot in the interior of `M` its coordinates:
`V (θ, w)` is the point with the coordinate `θ`, modulo `2π`, along the knot and the coordinate
`w` in the discs transversal to it.  The knot is `θ ↦ V (θ, 0)` and the solid torus is `‖w‖ ≤ 1`,
inside the larger open one that is the image of `V`. -/
def IsSolidTorus (V : ℝ × ℂ → M) : Prop :=
  IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) I ∞ V ∧
    ∀ p q, V p = V q ↔ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * Real.pi)

variable {I}

/-- The vector field `v` is the vector field `u` twisted along the knot of the solid torus `V`.  On
the solid torus, with `θ` the coordinate along the knot and `r` the radial coordinate of the
discs, `u = -∂/∂θ` and `v = cos (π|r|) ∂/∂θ + sin (π|r|) ∂/∂r`; and `v = u` on the rest of `M`. -/
def IsTwist (V : ℝ × ℂ → M) (u v : ∀ x : M, TangentSpace I x) : Prop :=
  IsSolidTorus I V ∧
    (∀ (θ : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      u (V (θ, w)) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V (θ, w) (-1, 0) ∧
      v (V (θ, w)) = mfderiv 𝓘(ℝ, ℝ × ℂ) I V (θ, w)
        (Real.cos (Real.pi * ‖w‖), ((Real.sin (Real.pi * ‖w‖) / ‖w‖ : ℝ) : ℂ) * w)) ∧
    ∀ x, (∀ p, ‖p.2‖ ≤ 1 → V p ≠ x) → v x = u x

variable [IsManifold I ∞ M]

/-- The class `h` of `H₁(M; ℤ)` carries the Euler structure `s` to `t`, that is `t = h s` for the
action of first homology.  The class of an oriented knot carries the structure of a field to that
of the field twisted along the knot.  The classes of knots generate `H₁(M; ℤ)`, and their sums act
by one twist after another: `t` is reached from `s` by finitely many twists, along knots whose
classes add up to `h`. -/
def HomologyAction (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (s t : SmoothEulerStructure I M) : Prop :=
  Relation.ReflTransGen
    (fun a b => ∃ (V : ℝ × ℂ → M) (γ : C(stdSimplex ℝ (Fin 2), M))
      (u v : ∀ x : M, TangentSpace I x) (hu : IsRelativeVectorField I u)
      (hv : IsRelativeVectorField I v),
      IsTwist V u v ∧ (∀ x, γ x = V (2 * Real.pi * (x : Fin 2 → ℝ) 1, 0)) ∧
      cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) =
        b.1 - a.1 ∧
      SmoothEulerStructure.mk u hu = a.2 ∧ SmoothEulerStructure.mk v hv = b.2)
    (0, s) (h, t)

end IsEulerChernClass

variable {I} [IsManifold I ∞ M] [FiniteDimensional ℝ E] [TopologicalSpace.MetrizableSpace M]
  [HasTorusBoundary I M]

/-- The class `h` of `H₁(M; ℤ)` is the **Chern class** `c(σ) = σ / σ⁻¹` of the Euler structure `σ`
of the compact oriented 3-manifold `(M, o)` bounded by tori: the `h` with `σ = h σ⁻¹` for the
action of first homology (`FurtherTheory.IsEulerChernClass.HomologyAction`), where `σ⁻¹` is the
opposite structure (`SmoothEulerStructure.conj`).

See more: turaev-surgery-formula-torsions-sw p.4
Convention: for `M` a compact oriented 3-manifold, connected or not, with or without boundary; homology is written additively; a class acts by finitely many twists along knots, by one if `M` is connected, as it is that of one knot; the orientation grants every knot a solid torus about it, its sign is not used. -/
def IsEulerChernClass (_o : Manifold.Orientation I M) (σ : SmoothEulerStructure I M)
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) : Prop :=
  (CompactSpace M ∧ Module.finrank ℝ E = 3) ∧ IsEulerChernClass.HomologyAction h σ.conj σ

end FurtherTheory

namespace Manifold3

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The class `h` of `H₁(M; ℤ)` is Turaev's **`c(e^M_k)`**, the class that (1.5.c) evaluates: the
Chern class (`FurtherTheory.IsEulerChernClass`) of the Euler structure `σ = e^M_k` that the
charge `k` on the framed link of the tube `Tb` presents on the manifold `M` obtained by surgery
through `φ`, its solid tori directed by the meridians (`Manifold3.IsChargeStructure`).  As
`FurtherTheory.IsEulerChernClass` is intrinsic in `σ`, the class does not depend on the
presentation.

See more: turaev-surgery-formula-torsions-sw p.4; turaev-surgery-formula-torsions-sw p.8; turaev-surgery-formula-torsions-sw p.6
Convention: `H₁(M)` is singular homology, written additively; `h` acts by twists along oriented knots whose classes add up to `h`; a manifold obtained by surgery is metrisable, which the opposite structure asks for; a relation in `(σ, h)` for the given presentation. -/
def IsChargeChernClass (o : Manifold.Orientation (𝓡 3) M) (Tb : Knot.Tube L)
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (k : Fin n → ℤ)
    (σ : SmoothEulerStructure (𝓡 3) M)
    (h : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) : Prop :=
  IsChargeStructure o Tb φ k σ ∧
    ∃ _ : TopologicalSpace.MetrizableSpace M, FurtherTheory.IsEulerChernClass o σ h

end Manifold3
