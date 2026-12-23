/-
The lift to `SL(2, ℂ)` of the holonomy of a hyperbolic structure that a spin structure picks.
-/
import Canon.Hyperbolic.DevelopedFrame

/-!
# The spin lift of the holonomy

A developing map carries frames of a hyperbolic 3-manifold, orthonormal for the hyperbolic
metric, to orthonormal frames of `H³`. When such a frame moves along a loop of the manifold, its
developed image moves by a path of orientation preserving isometries that starts at the
identity and ends at the holonomy of the loop. The end of the lift of this path to `SL(2, ℂ)`
is one of the two matrices over the holonomy. Which of the two it is depends on the loop of
frames, and so does the monodromy of a spin structure on that loop; the product of the matrix
with the monodromy, a sign, does not.

## Main definitions

* `Hyperbolic.DevelopingPair.IsSpinLift P σ q₀ ρ`: `ρ` is the spin lift of the holonomy of `P`.
-/

open scoped Manifold Matrix MatrixGroups
open Module

namespace Hyperbolic

namespace DevelopingPair

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- The homomorphism `ρ : Γ → SL(2, ℂ)` is the **spin lift** of the holonomy of the hyperbolic
structure `P` on the oriented 3-manifold `X` for the spin structure `σ`, with respect to the
point `q₀` of the universal covering `E`.

The developing map is an immersion, so that `P` gives `X` a hyperbolic metric, and for every
covering transformation `γ` the following holds. Let `q` be a path in `E` from `q₀` to `γ • q₀`;
its projection is a loop of `X`, and every loop at the projection of `q₀` is of this kind for
exactly one `γ`. Let `F` be a closed path of positively oriented frames of `X` over this loop
whose developed frames are orthonormal for the hyperbolic metric, and let `A` be a path in
`SL(2, ℂ)` from `1` to `M` whose isometry at each time `t` carries the developed frame at time
`0` to the developed frame at time `t`. Then `ρ γ = ε M`, where the sign `ε` is the value of `σ`
on `F`: it is `1` when `F` lifts to a closed path of the double covering of the frame bundle
and `-1` otherwise.

See more: bonahon-wong-quantum-traces p.12
See more: bonahon-wong-quantum-traces p.12
Convention: X is any connected oriented 3-manifold (source: S × (0,1), σ its extended spin structure), E, Γ the covering of the developing pair, Γ standing for π1 via q₀; σ is a sign character of π1 of the positive frame bundle at p₀, carried to F by any path h; SL(2,ℂ) acts by moebius. -/
def IsSpinLift [ConnectedSpace X] {o : Manifold.Orientation I X}
    {p₀ : Manifold.OrientedFrameBundle o} (P : DevelopingPair e)
    (σ : Manifold.SpinStructureB o p₀) (q₀ : E) (ρ : Γ →* SL(2, ℂ)) : Prop :=
  P.IsImmersion I ∧
    ∀ (γ : Γ) (q : Path q₀ (γ • q₀)) (p : Manifold.OrientedFrameBundle o) (F : Path p p)
      (M : SL(2, ℂ)) (A : Path 1 M),
      (∀ t, Manifold.OrientedFrameBundle.proj (F t) = e.symm (Quotient.mk _ (q t))) →
      (∀ t, IsHyperbolicOrthonormal (P.dev (q t)) (P.developedFrame (q t) (F t))) →
      (∀ t, MapsFrame (A t) (P.dev q₀) (P.developedFrame q₀ p) (P.dev (q t))
        (P.developedFrame (q t) (F t))) →
      ∀ h : Path p p₀, (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) =
        (σ.1 (FundamentalGroup.fundamentalGroupMulEquivOfPath h
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk F))) : ℤ) •
            (M : Matrix (Fin 2) (Fin 2) ℂ)

end DevelopingPair

end Hyperbolic
