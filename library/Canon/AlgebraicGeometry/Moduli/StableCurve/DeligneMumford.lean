/-
The Deligne–Mumford spaces with their intersection theory.
-/
import Canon.AlgebraicGeometry.Moduli.IntersectionData
import Canon.AlgebraicGeometry.Moduli.StableCurve.Gluing
import Canon.AlgebraicTopology.RelativeCohomology
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.StdBasis

/-!
# The Deligne–Mumford spaces with their intersection theory

The moduli spaces `M̄_{g,n}` with their maps, cotangent line classes and integration are singled
out among all intersection data by `ModuliIntersectionData.IsDeligneMumford`.  The maps are
determined by what they do to curves.  The integral is normalised by the complex orientation at a
point with a universal smooth family, weighted by the inverse number of automorphisms, so it is
the integral over the orbifold.  The class `ψ_i` is minus the self-intersection of the `i`-th
section of the forgetful map.

## Main definitions

* `StableNodalCurve.IsBallFamily`: curves are the fibres of a holomorphic family over a ball.
* `StableNodalCurve.IsLocalFamily`: a map from a ball into `M̄_{g,n}` is the classifying map of a
  holomorphic family of smooth curves and is an open embedding.
* `StableNodalCurve.automorphismCount`: the number of automorphisms of a smooth pointed curve.
* `ModuliIntersectionData.CountsPoint`, `ModuliIntersectionData.IntegratesCrossProducts` and
  `ModuliIntersectionData.IsMinusNormalClass`: the normalisation of an integral at a point, the
  integral over a product, and the normal class of a section.
* `ModuliIntersectionData.IsDeligneMumford`: the data are those of the Deligne–Mumford spaces.
-/

open Set Function DirectSum AlgebraicTopology CategoryTheory Simplicial Opposite
open scoped Manifold ContDiff

universe u

noncomputable section

namespace StableNodalCurve

variable {g n d : ℕ}

/-- The number of automorphisms of a stable curve without nodes: the biholomorphisms of the curve
that fix every marked point. -/
def automorphismCount (C : StableNodalCurve g n) : ℕ :=
  Nat.card {e : RiemannSurface.Biholomorph C.carrier C.carrier //
    ∀ i, e.toEquiv (C.mark i) = C.mark i}

/-- The curves `C b` are the fibres of a **holomorphic family of smooth curves** over the unit
ball of `ℂ^d`: there are a complex manifold `E` of dimension `d + 1` with a proper holomorphic
submersion onto the ball and `n` holomorphic sections, and each `C b`, which has no nodes, is
mapped biholomorphically onto the fibre at `b`, marked points to sections. -/
def IsBallFamily (d : ℕ) (C : Metric.ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n) : Prop :=
  (∀ b, (C b).nodes = 0) ∧
  ∃ (E : Type) (_ : TopologicalSpace E) (_ : T2Space E) (_ : ChartedSpace (Fin (d + 1) → ℂ) E)
    (_ : IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω E) (π : E → Fin d → ℂ)
    (σ : Fin n → (Fin d → ℂ) → E) (i : ∀ b, (C b).carrier → E),
    range π ⊆ Metric.ball 0 1 ∧ MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π ∧
    (∀ x, Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π x)) ∧
    (∀ K : Set (Fin d → ℂ), IsCompact K → K ⊆ Metric.ball 0 1 → IsCompact (π ⁻¹' K)) ∧
    (∀ j, MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (σ j) (Metric.ball 0 1) ∧
      ∀ b ∈ Metric.ball (0 : Fin d → ℂ) 1, π (σ j b) = b) ∧
    ∀ b, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b) ∧ Injective (i b) ∧
      (∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b) x)) ∧
      range (i b) = π ⁻¹' {(b : Fin d → ℂ)} ∧ ∀ j, i b ((C b).mark j) = σ j b

/-- The map `φ` of the unit ball of `ℂ^d` into `M̄_{g,n}` is a **local universal family** of smooth
curves: it is an open embedding and it is the classifying map `b ↦ [C b]` of a holomorphic
family.  This forces the automorphisms of `C b` to act trivially on the deformations, so `φ` is
a chart of the orbifold with its complex orientation.  Equivalently, `φ` classifies a holomorphic
family with the universal property: every holomorphic family, over a ball of any dimension, is near
each point where its curve occurs in this one classified by exactly one map of the parameters, which
is holomorphic (`FurtherTheory.isLocalFamily_iff`).  Every non-empty open set of `M̄_{g,n}` contains
the centre of one: `FurtherTheory.exists_isLocalFamily_mem`.

See more: standard textbooks
Convention: a family over the unit ball of `ℂ^d` of smooth curves only, whose classifying map to the coarse space is an open embedding. -/
def IsLocalFamily (d : ℕ) (φ : Metric.ball (0 : Fin d → ℂ) 1 → StableNodalCurve.Moduli g n)
    (C : Metric.ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n) : Prop :=
  Topology.IsOpenEmbedding φ ∧ (∀ b, φ b = Moduli.mk (C b)) ∧ IsBallFamily d C

end StableNodalCurve

namespace ModuliIntersectionData

/-- The affine singular simplex with the given vertices in the unit ball of `ℂ^d`, followed by a
map `φ` of the ball, is the singular simplex `s`. -/
def IsAffineSimplex {X : Type*} [TopologicalSpace X] {d : ℕ}
    (φ : Metric.ball (0 : Fin d → ℂ) 1 → X) (p : Fin (2 * d + 1) → (Fin d → ℂ))
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋2 * d⦌) : Prop :=
  ∀ (w : stdSimplex ℝ (Fin (2 * d + 1))) (h : ∑ j, (w.1 j : ℂ) • p j ∈ Metric.ball 0 1),
    TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋2 * d⦌) s w = φ ⟨_, h⟩

/-- The vertices form a positively oriented simplex with `0` in its interior, for the complex
orientation of `ℂ^d`, in which `(Re z₁, Im z₁, Re z₂, …)` are positive coordinates. -/
def IsPositiveSimplexAtZero {d : ℕ} (p : Fin (2 * d + 1) → (Fin d → ℂ)) : Prop :=
  (∀ j, p j ∈ Metric.ball (0 : Fin d → ℂ) 1) ∧
  (∃ w : Fin (2 * d + 1) → ℝ, (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧ ∑ j, (w j : ℂ) • p j = 0) ∧
  0 < (Matrix.of fun a c : Fin (2 * d) =>
    if c.val % 2 = 0 then (p a.succ ⟨c.val / 2, by omega⟩ - p 0 ⟨c.val / 2, by omega⟩).re
    else (p a.succ ⟨c.val / 2, by omega⟩ - p 0 ⟨c.val / 2, by omega⟩).im).det

/-- The functional `I` on the cohomology of `X` **counts the point `φ 0` with weight `1/a`**, for
the complex orientation carried by the chart `φ`: a cocycle of degree `2d` that vanishes off the
point has as integral its value on a small positive simplex around the point, divided by `a`. -/
def CountsPoint {X : Type u} [TopologicalSpace X] {d : ℕ}
    (φ : Metric.ball (0 : Fin d → ℂ) 1 → X) (a : ℕ) (I : ComplexCohomology X →ₗ[ℂ] ℂ) : Prop :=
  ∀ p, IsPositiveSimplexAtZero p → ∀ s, IsAffineSimplex φ p s →
    ∀ u : singularCocyclesB ℂ X ℂ (2 * d),
      u.1 ∈ relativeCochains ℂ X ℂ {φ ⟨0, by simp⟩}ᶜ (2 * d) →
        I (ComplexCohomology.of _ (Submodule.Quotient.mk u)) * a = u.1 s

/-- The functional `P` on the cohomology of a finite product **integrates cross products** for the
functionals `I i` on the factors: `∫ a_1 × ⋯ × a_N = ∫ a_1 ⋯ ∫ a_N`. -/
def IntegratesCrossProducts {N : ℕ} {X : Fin N → Type u} [∀ i, TopologicalSpace (X i)]
    (I : ∀ i, ComplexCohomology (X i) →ₗ[ℂ] ℂ) (P : ComplexCohomology (∀ i, X i) →ₗ[ℂ] ℂ) :
    Prop :=
  ∀ a : ∀ i, ComplexCohomology (X i),
    P (List.ofFn fun i => ComplexCohomology.pullback
      ⟨fun x : ∀ i, X i => x i, continuous_apply i⟩ (a i)).prod = ∏ i, I i (a i)

/-- The class `c` is **minus the normal class** `s^*s_*1` of the section `s`. -/
def IsMinusNormalClass {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (s : C(X, Y))
    (I : ComplexCohomology X →ₗ[ℂ] ℂ) (J : ComplexCohomology Y →ₗ[ℂ] ℂ)
    (c : ComplexCohomology X) : Prop :=
  ∃ D, IsPushforward s I J 1 D ∧ c = -ComplexCohomology.pullback s D

/-- The data `M` **are the Deligne–Mumford moduli spaces** `M̄_{g,n}`.  So they are, up to
isomorphism, the spaces of stable curves with their structure
(`ModuliIntersectionData.isDeligneMumford_iff_exists_equiv`).  Then `ψ_i = σ_i^*c₁(T^*_φ)`, for the
section `σ_i` at the `i`-th point of the map `φ` that forgets the last point
(`ModuliIntersectionData.exists_psiClass_eq_pullback_chern`), where `T^*_φ` is dual to the tangent
lines of the fibres of `φ` (`GromovWitten.exists_continuous_tangentBundle`); so `ψ_i` is the first
Chern class of the cotangent lines at the `i`-th point
(`ModuliIntersectionData.exists_psiClass_eq_chern_cotangentLine`).  Homeomorphisms of the `M(g, n)`
with the spaces `M̄_{g,n}` of stable curves make the relabelling and gluing maps glue curves, and
the forgetful map is stabilisation.  The integral over a stable `M̄_{g,n}` kills all degrees but
`2(3g - 3 + n)`, and a class supported at a point of a local universal family has as integral its
value on a small positive simplex there, divided by the number of automorphisms. Integrals of cross
products multiply.  The section `σ_i` glues on a sphere with three points.

Convention: the complex orbifold enters only through local universal families at points with generic automorphisms; integration is over the orbifold, a point with `a` automorphisms counting `1/a`; `ψ_i = c₁` of the cotangent line at the `i`-th point is written as minus the normal class `s^*s_*1` of the section.

See more: teleman-five-lectures-tft p.5 ; teleman-five-lectures-tft p.6 ; teleman-structure-2d-semi p.14 -/
def IsDeligneMumford (M : ModuliIntersectionData.{1}) : Prop :=
  ∃ e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n,
    -- relabelling
    (∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (C D : StableNodalCurve g n),
      D.IsGluing (ι := Unit) (fun _ => C) ∅ (fun j => ⟨(), σ.symm j⟩) →
        e g n (M.relabel σ ((e g n).symm (.mk C))) = .mk D) ∧
    -- separating gluing
    (∀ (gs ns : Bool → ℕ) (g n : ℕ) (h : gs false + gs true = g) (h' : ns false + ns true = n)
      (Cs : ∀ b, StableNodalCurve (gs b) (ns b + 1)) (C : StableNodalCurve g n),
      C.IsGluing Cs {s(⟨false, Fin.last _⟩, ⟨true, Fin.last _⟩)}
        (fun j => Sum.elim (fun a => ⟨false, a.castSucc⟩) (fun b => ⟨true, b.castSucc⟩)
          (finSumFinEquiv.symm (Fin.cast h'.symm j))) →
        e g n (M.glueSep h h' ((e _ _).symm (.mk (Cs false)), (e _ _).symm (.mk (Cs true)))) =
          .mk C) ∧
    -- non-separating gluing
    (∀ (g g' n : ℕ) (h : g' + 1 = g) (C₀ : StableNodalCurve g' (n + 2))
      (C : StableNodalCurve g n),
      C.IsGluing (ι := Unit) (fun _ => C₀)
        {s(⟨(), (Fin.last n).castSucc⟩, ⟨(), Fin.last (n + 1)⟩)}
        (fun j => ⟨(), j.castSucc.castSucc⟩) →
        e g n (M.glueNonsep h ((e _ _).symm (.mk C₀))) = .mk C) ∧
    -- gluing along a stable graph
    (∀ (g n : ℕ) (Γ : StableGraph g n)
      (Cs : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)) (C : StableNodalCurve g n)
      (leg : Fin n → Σ v, Fin (Γ.valence v)),
      (∀ j, Γ.slot (leg j).1 (leg j).2 = Sum.inl j) →
      C.IsGluing Cs {z | ∃ k a b, Γ.slot a.1 a.2 = Sum.inr (k, false) ∧
        Γ.slot b.1 b.2 = Sum.inr (k, true) ∧ z = s(a, b)} leg →
        e g n (M.glueGraph Γ fun v => (e _ _).symm (.mk (Cs v))) = .mk C) ∧
    -- forgetting the last point
    (∀ (g n : ℕ) (h : 2 < 2 * g + n) (C' : StableNodalCurve g (n + 1))
      (C : StableNodalCurve g n), C'.IsStabilisation C →
        e g n (M.forget h ((e _ _).symm (.mk C'))) = .mk C) ∧
    -- integration
    (∀ g n, 2 < 2 * g + n →
      (∀ k (a : singularCohomologyB ℂ (M.space g n) ℂ k), k ≠ 2 * (3 * g + n - 3) →
        M.integral g n (ComplexCohomology.of k a) = 0) ∧
      ∀ (φ : Metric.ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → StableNodalCurve.Moduli g n)
        (C : Metric.ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → StableNodalCurve g n),
        StableNodalCurve.IsLocalFamily (3 * g + n - 3) φ C →
          CountsPoint (fun b => (e g n).symm (φ b)) (C ⟨0, by simp⟩).automorphismCount
            (M.integral g n)) ∧
    (∀ (N : ℕ) (gs ns : Fin N → ℕ), IntegratesCrossProducts (fun i => M.integral (gs i) (ns i))
      (M.productIntegral gs ns)) ∧
    -- cotangent line classes
    ∀ (g m : ℕ) (i : Fin (m + 1)) (pt : M.space 0 3), 2 < 2 * g + (m + 1) →
      ∀ s : C(M.space g (m + 1), M.space g (m + 2)),
      (∀ x, s x = M.relabel (Equiv.swap i.castSucc (Fin.last m).castSucc)
        (M.glueSep (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl
          (M.relabel (Equiv.swap i (Fin.last m)) x, pt))) →
      IsMinusNormalClass s (M.integral g (m + 1)) (M.integral g (m + 2)) (M.psiClass i)

end ModuliIntersectionData
