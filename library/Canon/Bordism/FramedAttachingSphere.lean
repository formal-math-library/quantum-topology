/-
Framed attaching spheres of elementary cobordisms.
-/
import Canon.Bordism.Cylinder
import Canon.Bordism.Ends
import Canon.Manifold.Morse
import Canon.Manifold.MappingClassGroupRel
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.SurgeryTrace

/-!
# Framed attaching spheres

An elementary cobordism `W` from `M` to `N`, with a Morse function `f` that has at most one
critical point, is the trace of a surgery on `M`.  A framed attaching sphere is a framed sphere
along which this surgery can be done: the symbol `∅` if `f` has no critical point, and otherwise a
framed sphere `S` whose trace `W(S)` is diffeomorphic to `W` relative to `M`.

The trace of a surgery is determined up to diffeomorphism, so a diffeomorphism from it to `W` is
given by its restrictions to the cylinder `M × [0, 1]` and to the handle.  Its restriction to the
outgoing boundary is a diffeomorphism `M(S) → N`, the attaching diffeomorphism.

## Main definitions

* `BordismB.TraceDiffeo W T`: the diffeomorphisms of the trace along `T` with `W`, relative to `M`.
* `BordismB.TraceDiffeo.setoid W T`: two of them are related when the diffeomorphisms
  `M(T) → N` that they induce are isotopic.
* `BordismB.IsFramedAttachingSphere W f T`: `T` is a framed attaching sphere for `W` and `f`.
-/

open scoped Manifold ContDiff
open Manifold Metric Set

noncomputable section

namespace BordismB

variable {n : ℕ} {M N : ClosedOrientedManifold n} (W : BordismB M N)

/-- The two ends of a bordism, as one map of their disjoint union. -/
def endsMap : M.carrier ⊕ N.carrier → W.carrier :=
  Sum.elim W.inEnd W.outEnd

/-- A diffeomorphism from the trace `W(T)` of surgery on `M` along the framed sphere `T` to the
bordism `W` which is the identity on `M`:

* for `∅` an orientation-preserving diffeomorphism of the cylinder over `M` with `W`;
* for `0` an orientation-preserving diffeomorphism of the disjoint union of the cylinder and the
  closed ball `Dⁿ⁺¹`, given as a diffeomorphism `c` of the cylinder with an open and closed part
  of `W` and a map `ι` which carries the other points of `W` diffeomorphically onto the ball,
  that is smoothly, bijectively and with bijective differentials; the values of `ι` at the points
  of the image of `c` are irrelevant;
* for a framed `k`-sphere the maps of the cylinder and of the handle that exhibit `W` as the
  trace of the surgery, in the sense of `Manifold.FramedSphere.Embedding.IsTraceWith`. -/
def TraceDiffeo : Manifold.FramedSphere M.orientation → Type
  | .empty =>
    {D : (cylinder M).carrier ≃ₘ^∞⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W.carrier //
      (cylinder M).orientation.Preserves W.orientation D ∧
        ∀ x, D ((cylinder M).inEnd x) = W.inEnd x}
  | .zero =>
    {p : ((cylinder M).carrier → W.carrier) × (W.carrier → EuclideanSpace ℝ (Fin (n + 1))) //
      IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ p.1 ∧ Function.Injective p.1 ∧
        (cylinder M).orientation.Preserves W.orientation p.1 ∧
        ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ p.2 (range p.1)ᶜ ∧
        InjOn p.2 (range p.1)ᶜ ∧ p.2 '' (range p.1)ᶜ = closedBall 0 1 ∧
        (∀ w ∈ (range p.1)ᶜ, W.orientation.PreservesAt
          (Manifold.Orientation.euclidean (n + 1)) p.2 w) ∧
        ∀ x, p.1 ((cylinder M).inEnd x) = W.inEnd x}
  | .sphere k m _ S =>
    {p : (M.carrier × unitInterval → W.carrier) ×
        (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin m) → W.carrier) //
      S.IsTraceWith N.orientation W.orientation W.endsMap p.1 p.2}

/-- The points from which the outgoing end `M(T)` of the trace along `T` is assembled: `M` for
`∅`; `M` and the sphere `Sⁿ` for `0`; for a framed `k`-sphere the points of `M` outside the open
tube and those of the part `Dᵏ⁺¹ × Sᵐ⁻¹` of the boundary of the handle. -/
def TopPoint : Manifold.FramedSphere M.orientation → Type
  | .empty => M.carrier
  | .zero => M.carrier ⊕ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  | .sphere k m _ S =>
    {x : M.carrier // ∀ p, S.toFun p = x → ‖(p.2 : EuclideanSpace ℝ (Fin m))‖ = 1} ⊕
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1)

namespace TraceDiffeo

/-- The restriction of a diffeomorphism `W(T) → W` to the outgoing end `M(T)` of the trace, read
on the points from which `M(T)` is assembled. -/
def top : {T : Manifold.FramedSphere M.orientation} → TraceDiffeo W T → TopPoint T → W.carrier
  | .empty, D, x => D.1 ((cylinder M).outEnd x)
  | .zero, p, .inl x => p.1.1 ((cylinder M).outEnd x)
  | .zero, p, .inr v => (p.2.2.2.2.2.2.1.ge (sphere_subset_closedBall v.2)).choose
  | .sphere _ _ _ _, p, .inl x => p.1.1 (x.1, 1)
  | .sphere _ _ _ _, p, .inr q => p.1.2 (q.1.1, q.2.1)

/-- Two diffeomorphisms `W(T) → W` induce isotopic diffeomorphisms `d, d' : M(T) → N`: there is a
diffeomorphism `ψ` of `N` isotopic to the identity with `d' = ψ ∘ d`. -/
def IsotopicTop {T : Manifold.FramedSphere M.orientation} (D D' : TraceDiffeo W T) : Prop :=
  ∃ ψ ∈ isotopicToOneRel (𝓡 n) (fun x : PEmpty.{1} => (x.elim : N.carrier)),
    ∀ p y, top W D p = W.outEnd y ↔
      top W D' p = W.outEnd ((ψ : N.carrier ≃ₜ N.carrier) y)

/-- Inducing isotopic diffeomorphisms `M(T) → N` is an equivalence relation. -/
theorem equivalence_isotopicTop (T : Manifold.FramedSphere M.orientation) :
    Equivalence (IsotopicTop W (T := T)) where
  refl _ := ⟨1, one_mem _, fun _ _ => Iff.rfl⟩
  symm := fun {D D'} ⟨ψ, hψ, h⟩ =>
    ⟨ψ⁻¹, inv_mem hψ, fun p y => ((h p _).trans (by simp)).symm⟩
  trans := fun {D D' D''} ⟨ψ, hψ, h⟩ ⟨φ, hφ, h'⟩ =>
    ⟨φ * ψ, mul_mem hφ hψ, fun p y => (h p y).trans (h' p _)⟩

/-- Diffeomorphisms `W(T) → W` up to isotopy of the diffeomorphisms `M(T) → N` they induce. -/
def setoid (T : Manifold.FramedSphere M.orientation) : Setoid (TraceDiffeo W T) :=
  ⟨IsotopicTop W, equivalence_isotopicTop W T⟩

end TraceDiffeo

/-- `f` is a Morse function `W → [a, b]`, for some `a < b`, with at most one critical point: its
levels at `a` and at `b` are the two ends and its critical points are interior and
non-degenerate. -/
def IsElementaryMorseFunction (f : W.carrier → ℝ) : Prop :=
  ∃ a b : ℝ, a < b ∧ ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, f x ∈ Set.Icc a b) ∧
    f ⁻¹' {a} = W.inCollar '' {p | p.1.1 0 = 0} ∧
    f ⁻¹' {b} = W.outCollar '' {p | p.1.1 0 = 0} ∧
    (∀ x, Manifold.IsCriticalPoint (𝓡∂ (n + 1)) f x → (𝓡∂ (n + 1)).IsInteriorPoint x ∧
      Manifold.IsNondegenerateCriticalPointB (𝓡∂ (n + 1)) f x) ∧
    {x | Manifold.IsCriticalPoint (𝓡∂ (n + 1)) f x}.Subsingleton

/-- Let `f` be a Morse function with at most one critical point on the elementary cobordism `W`
from `M` to `N`.  The framed sphere `T` in `M` is a **framed attaching sphere** for `W` and `f`
when either `f` has no critical point and `T` is the empty sphere `∅`, or `f` has a critical
point, `T` is not `∅`, and some diffeomorphism of the trace `W(T)` with `W` is the identity on
`M`.

See more: juhasz-tqft-via-surgery p.11
See more: juhasz-tqft-via-surgery p.11
Convention: framed spheres include the formal symbol `0`, whose trace is the cylinder and a ball; `M` sits in the trace as the bottom of the cylinder. The diffeomorphism preserves orientation, which is automatic on every component that meets `M`. -/
def IsFramedAttachingSphere (f : W.carrier → ℝ) (T : Manifold.FramedSphere M.orientation) :
    Prop :=
  W.IsElementaryMorseFunction f ∧
    ((¬ ∃ x, Manifold.IsCriticalPoint (𝓡∂ (n + 1)) f x) ∧ T = .empty ∨
      (∃ x, Manifold.IsCriticalPoint (𝓡∂ (n + 1)) f x) ∧ T ≠ .empty ∧
        Nonempty (W.TraceDiffeo T))

end BordismB
