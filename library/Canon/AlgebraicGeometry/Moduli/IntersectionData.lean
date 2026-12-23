/-
Moduli spaces with gluing and forgetful maps, `ψ`-classes and integration.
-/
import Canon.AlgebraicGeometry.Moduli.CohomologicalFieldTheory
import Canon.AlgebraicGeometry.Moduli.ComplexCohomology
import Canon.AlgebraicGeometry.Moduli.StableCurve.Gluing
import Canon.AlgebraicGeometry.Moduli.StableGraph
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.Lemmas.FurtherTheory.StableCurve.Unpointed
import Canon.Lemmas.SingularCohomology.RingMap
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.StdBasis

/-!
# Intersection theory data for moduli of pointed curves

The structure used by cohomological field theories and Givental's group action: the spaces
`M(g, n)` with relabelling and gluing maps, forgetful maps, gluing maps of stable graphs, the
tautological classes `ψ_i` and `κ_j` and integration of cohomology classes.  Push-forward along a
map is the adjoint of pullback for the integration pairing.  Where there are surfaces exactly for
the stable types, these are the Deligne–Mumford spaces; all else, such as a point for every type, is
a model.

## Main definitions

* `ModuliIntersectionData`: the data.
* `ModuliIntersectionData.IsPushforward`: a class is the push-forward of another.
* `ModuliIntersectionData.forgetMany`: the map forgetting the last `m` points.
-/

universe u

open DirectSum AlgebraicTopology CategoryTheory

noncomputable section

/-- The pullback `f^*` of cohomology with complex coefficients. -/
abbrev ComplexCohomology.pullback {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : ComplexCohomology Y →ₐ[ℂ] ComplexCohomology X :=
  singularCohomologyRingMap ℂ f

/-- The class in `H^*(X; ℂ)` of a homogeneous class of degree `k`. -/
abbrev ComplexCohomology.of {X : Type u} [TopologicalSpace X] (k : ℕ) :
    singularCohomologyB ℂ X ℂ k →ₗ[ℂ] ComplexCohomology X :=
  DirectSum.lof ℂ ℕ (fun i => singularCohomologyB ℂ X ℂ i) k

namespace ModuliIntersectionData

/-- A class `β` on `Y` **is the push-forward** `f_*α` of a class `α` on `X`, for integrations
`I` on `X` and `J` on `Y`: `∫_Y β ∪ γ = ∫_X α ∪ f^*γ` for every class `γ` on `Y`.  For compact
rational homology manifolds and their fundamental classes, such as the Deligne–Mumford spaces with
their integrals, Poincaré duality gives exactly one such `β`, the integral along the fibres when
`f` forgets points.  On the Deligne–Mumford spaces this is the Gysin map `D⁻¹ f_* D`, where `D` is
Poincaré duality, and every class has exactly one push-forward:
`Checks.PushForward.exists_isPushforward_iff_eq`.

See more: teleman-structure-2d-semi p.24
Convention: push-forward is given by its defining property, the projection formula under the integral: a relation, for any linear functionals as integrals. With fundamental classes (the source's case) it is the graph of `f_*`; where `J` pairs degenerately it may hold of several classes or none. -/
def IsPushforward {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (I : ComplexCohomology X →ₗ[ℂ] ℂ) (J : ComplexCohomology Y →ₗ[ℂ] ℂ)
    (α : ComplexCohomology X) (β : ComplexCohomology Y) : Prop :=
  ∀ γ, J (β * γ) = I (α * ComplexCohomology.pullback f γ)

end ModuliIntersectionData

open scoped Manifold ContDiff in
/-- The map `φ` of the unit ball of `ℂ^d` is a **chart of `M̄_{g,n}` at smooth curves**: it is an
open embedding and takes `b` to the class of the curve `C b`, and the curves `C b`, without nodes,
are the fibres of a holomorphic family.  The family is a complex manifold `E` with a proper
holomorphic submersion onto the ball and `n` holomorphic sections. -/
def StableNodalCurve.IsModuliChart {g n d : ℕ}
    (φ : Metric.ball (0 : Fin d → ℂ) 1 → StableNodalCurve.Moduli g n)
    (C : Metric.ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n) : Prop :=
  Topology.IsOpenEmbedding φ ∧ (∀ b, φ b = Moduli.mk (C b)) ∧ (∀ b, (C b).nodes = 0) ∧
  ∃ (E : Type) (_ : TopologicalSpace E) (_ : T2Space E) (_ : ChartedSpace (Fin (d + 1) → ℂ) E)
    (_ : IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω E) (π : E → Fin d → ℂ)
    (σ : Fin n → (Fin d → ℂ) → E) (i : ∀ b, (C b).carrier → E),
    Set.range π ⊆ Metric.ball 0 1 ∧ MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π ∧
    (∀ x, Function.Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π x)) ∧
    (∀ K : Set (Fin d → ℂ), IsCompact K → K ⊆ Metric.ball 0 1 → IsCompact (π ⁻¹' K)) ∧
    (∀ j, MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (σ j) (Metric.ball 0 1) ∧
      ∀ b ∈ Metric.ball (0 : Fin d → ℂ) 1, π (σ j b) = b) ∧
    ∀ b, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b) ∧ Function.Injective (i b) ∧
      (∀ x, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b) x)) ∧
      Set.range (i b) = π ⁻¹' {(b : Fin d → ℂ)} ∧ ∀ j, i b ((C b).mark j) = σ j b

namespace ModuliIntersectionData

/-- The points `p j` are the vertices of a **positively oriented simplex around `0`** in the unit
ball of `ℂ^d`, for the real coordinates `(Re z₁, Im z₁, Re z₂, …)`. -/
def IsPositiveSimplex {d : ℕ} (p : Fin (2 * d + 1) → Fin d → ℂ) : Prop :=
  (∀ j, p j ∈ Metric.ball (0 : Fin d → ℂ) 1) ∧
  (∃ w : Fin (2 * d + 1) → ℝ, (∀ j, 0 < w j) ∧ ∑ j, w j = 1 ∧ ∑ j, (w j : ℂ) • p j = 0) ∧
  0 < (Matrix.of fun a c : Fin (2 * d) =>
    if c.val % 2 = 0 then (p a.succ ⟨c.val / 2, by omega⟩ - p 0 ⟨c.val / 2, by omega⟩).re
    else (p a.succ ⟨c.val / 2, by omega⟩ - p 0 ⟨c.val / 2, by omega⟩).im).det

open Simplicial Opposite in
/-- The singular simplex `s` of `X` is, in the chart `φ`, the **affine simplex** with vertices
`p j`. -/
def IsSimplexInChart {X : Type u} [TopologicalSpace X] {d : ℕ}
    (φ : Metric.ball (0 : Fin d → ℂ) 1 → X) (p : Fin (2 * d + 1) → Fin d → ℂ)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋2 * d⦌) : Prop :=
  ∀ (w : stdSimplex ℝ (Fin (2 * d + 1))) (h : ∑ j, (w.1 j : ℂ) • p j ∈ Metric.ball 0 1),
    TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋2 * d⦌) s w = φ ⟨_, h⟩

/-- The functional `I` on the cohomology of `X` gives the point `φ 0` **the weight `1/a`**, for the
complex orientation carried by the chart `φ`: a cocycle of degree `2d` that vanishes off the point
has as integral its value on a small positive simplex around the point, divided by `a`. -/
def GivesWeight {X : Type u} [TopologicalSpace X] {d : ℕ}
    (φ : Metric.ball (0 : Fin d → ℂ) 1 → X) (a : ℕ) (I : ComplexCohomology X →ₗ[ℂ] ℂ) : Prop :=
  ∀ p, IsPositiveSimplex p → ∀ s, IsSimplexInChart φ p s →
    ∀ u : singularCocyclesB ℂ X ℂ (2 * d),
      u.1 ∈ relativeCochains ℂ X ℂ {φ ⟨0, by simp⟩}ᶜ (2 * d) →
        I (ComplexCohomology.of _ (Submodule.Quotient.mk u)) * a = u.1 s

/-- The functional `I` **integrates over the orbifold** `M̄_{g,n}`, of complex dimension
`3g - 3 + n`, where `e` identifies `X` with the space of stable curves: it kills all degrees but
twice the dimension, and in a chart at smooth curves it gives the point of the curve `C` at the
centre the weight `1/a`, where `a` is the number of automorphisms of `C` with its marked points. -/
def IsOrbifoldIntegral {g n : ℕ} {X : Type u} [TopologicalSpace X]
    (e : X ≃ₜ StableNodalCurve.Moduli g n) (I : ComplexCohomology X →ₗ[ℂ] ℂ) : Prop :=
  (∀ k (a : singularCohomologyB ℂ X ℂ k), k ≠ 2 * (3 * g + n - 3) →
    I (ComplexCohomology.of k a) = 0) ∧
  ∀ (φ : Metric.ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → StableNodalCurve.Moduli g n)
    (C : Metric.ball (0 : Fin (3 * g + n - 3) → ℂ) 1 → StableNodalCurve g n),
    StableNodalCurve.IsModuliChart φ C →
      GivesWeight (fun b => e.symm (φ b))
        (Nat.card {f : RiemannSurface.Biholomorph (C ⟨0, by simp⟩).carrier
          (C ⟨0, by simp⟩).carrier // ∀ i, f.toEquiv ((C ⟨0, by simp⟩).mark i) =
            (C ⟨0, by simp⟩).mark i}) I

/-- The class `c` on `X` **is minus the self-intersection** of the section `s : X → Y`, for the
integrations `I` on `X` and `J` on `Y`: it is `-s^*D`, where `D = s_*1` is the class dual to the
image of `s`.  This is the first Chern class of the conormal line of `s`. -/
def IsConormalClass {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (s : C(X, Y))
    (I : ComplexCohomology X →ₗ[ℂ] ℂ) (J : ComplexCohomology Y →ₗ[ℂ] ℂ)
    (c : ComplexCohomology X) : Prop :=
  ∃ D, IsPushforward s I J 1 D ∧ c = -ComplexCohomology.pullback s D

end ModuliIntersectionData

namespace ModularGluingData

variable (M : ModularGluingData.{u})

/-- The spaces `M(g, n)` with their relabelling and gluing maps **are the Deligne–Mumford spaces**
under the homeomorphisms `e` with the spaces `M̄_{g,n}` of stable curves, which are empty for
`2g - 2 + n ≤ 0`: the maps relabel the marked points of a curve and join two marked points, on two
curves or on one, to a node. -/
def GluesStableCurves (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n) : Prop :=
  (∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (C D : StableNodalCurve g n),
    D.IsGluing (ι := Unit) (fun _ => C) ∅ (fun j => ⟨(), σ.symm j⟩) →
      e g n (M.relabel σ ((e g n).symm (.mk C))) = .mk D) ∧
  (∀ (gs ns : Bool → ℕ) (g n : ℕ) (h : gs false + gs true = g) (h' : ns false + ns true = n)
    (Cs : ∀ b, StableNodalCurve (gs b) (ns b + 1)) (C : StableNodalCurve g n),
    C.IsGluing Cs {s(⟨false, Fin.last _⟩, ⟨true, Fin.last _⟩)}
      (fun j => Sum.elim (fun a => ⟨false, a.castSucc⟩) (fun b => ⟨true, b.castSucc⟩)
        (finSumFinEquiv.symm (Fin.cast h'.symm j))) →
      e g n (M.glueSep h h' ((e _ _).symm (.mk (Cs false)), (e _ _).symm (.mk (Cs true)))) =
        .mk C) ∧
  ∀ (g g' n : ℕ) (h : g' + 1 = g) (C₀ : StableNodalCurve g' (n + 2)) (C : StableNodalCurve g n),
    C.IsGluing (ι := Unit) (fun _ => C₀)
      {s(⟨(), (Fin.last n).castSucc⟩, ⟨(), Fin.last (n + 1)⟩)}
      (fun j => ⟨(), j.castSucc.castSucc⟩) →
      e g n (M.glueNonsep h ((e _ _).symm (.mk C₀))) = .mk C

/-- The section `σ_i` of the map forgetting the last marked point: a sphere with three marked
points is glued on at the `i`-th point, and its two free points become the `i`-th and the last
marked point. -/
def pointSection {g m : ℕ} (i : Fin (m + 1)) (sphere : M.space 0 3) :
    C(M.space g (m + 1), M.space g (m + 2)) :=
  (M.relabel (Equiv.swap i.castSucc (Fin.last m).castSucc)).hom.comp
    ((M.glueSep (g₁ := g) (n₁ := m) (g₂ := 0) (n₂ := 2) (Nat.add_zero g) rfl).hom.comp
      ((M.relabel (Equiv.swap i (Fin.last m))).hom.prodMk (ContinuousMap.const _ sphere)))

end ModularGluingData

/-- **The moduli spaces of pointed curves with their tautological classes**: spaces `M(g, n)` with
relabelling and gluing maps, the map `φ` forgetting the last point, a gluing map `ξ_Γ` for every
stable graph, the classes `ψ_i` and `κ_j`, and integration over each space and each finite product
of them.  On the Deligne–Mumford spaces `κ_j` is the only push-forward of `ψ ^ (j + 1)`
(`Supplements.kappa_eq_iff`), and `ψ_i = σ_i^*c₁(T^*_φ)` for the section `σ_i` of `φ` at the
`i`-th point (`ModuliIntersectionData.exists_psiClass_eq_pullback_chern`); the line `T^*_φ` is dual
to the tangent lines of the fibres of `φ` (`GromovWitten.exists_continuous_tangentBundle`).  If
there are surfaces for the types with `2g - 2 + n > 0` and for no others, the spaces are these, the
maps are those of curves and the integrals are those over the orbifolds.  Such data exist
(`StableMappingClass.Moduli.exists_moduliIntersectionData_isDeligneMumford`) and are unique up to
isomorphism (`FurtherTheory.DeligneMumford.exists_equiv_data`). For the spaces of stable curves
`ψ_i` is the first Chern class of the line bundle of cotangent lines at the `i`-th marked point
(`ModuliIntersectionData.exists_psiClass_eq_chern_cotangentLine`).

See more: teleman-five-lectures-tft p.5 ; teleman-structure-2d-semi p.14
Convention: data with `M(g, n)` empty exactly for `2g - 2 + n ≤ 0` are the source's `M̄_{g,n}`, a hypothesis where used (`IsDeligneMumford`); others lie outside the source and are free: any modular gluing data. `ψ_i` is written as minus the self-intersection of `σ_i`, `φ_*` by the projection formula. -/
structure ModuliIntersectionData extends ModularGluingData.{u} where
  /-- The map forgetting the last marked point. -/
  forget {g n : ℕ} : 2 < 2 * g + n → C(space g (n + 1), space g n)
  /-- The gluing map `ξ_Γ` of a stable graph. -/
  glueGraph {g n : ℕ} (Γ : StableGraph g n) :
    C(∀ v, space (Γ.genus v) (Γ.valence v), space g n)
  /-- The cotangent line class at a marked point. -/
  psi {g n : ℕ} (i : Fin n) : singularCohomologyB ℂ (space g n) ℂ 2
  /-- Integration over `M(g, n)`. -/
  integral (g n : ℕ) : ComplexCohomology (space g n) →ₗ[ℂ] ℂ
  /-- Integration over a product of moduli spaces. -/
  productIntegral {N : ℕ} (gs ns : Fin N → ℕ) :
    ComplexCohomology (∀ i, space (gs i) (ns i)) →ₗ[ℂ] ℂ
  /-- The class `κ_j`. -/
  kappa {g n : ℕ} (h : 2 < 2 * g + n) (j : ℕ) : ComplexCohomology (space g n) :=
    Classical.epsilon (ModuliIntersectionData.IsPushforward (forget h) (integral g (n + 1))
      (integral g n) (ComplexCohomology.of 2 (psi (Fin.last n)) ^ (j + 1)))
  /-- `κ_j` is the push-forward `φ_*(ψ_{n+1}^{j+1})`, if there is one. -/
  isPushforward_kappa {g n : ℕ} (h : 2 < 2 * g + n) (j : ℕ) (κ : ComplexCohomology (space g n)) :
    ModuliIntersectionData.IsPushforward (forget h) (integral g (n + 1)) (integral g n)
        (ComplexCohomology.of 2 (psi (Fin.last n)) ^ (j + 1)) κ →
      ModuliIntersectionData.IsPushforward (forget h) (integral g (n + 1)) (integral g n)
        (ComplexCohomology.of 2 (psi (Fin.last n)) ^ (j + 1)) (kappa h j) := by
    exact fun _ _ _ h => Classical.epsilon_spec ⟨_, h⟩
  /-- Spaces that are empty exactly for `2g - 2 + n ≤ 0` are those of stable curves.  The default
  proof is for models with a point in `M(0, 0)` or none in `M(0, 3)`. -/
  exists_gluesStableCurves (h : ∀ g n, IsEmpty (space g n) ↔ 2 * g + n ≤ 2) :
      ∃ e, toModularGluingData.GluesStableCurves e := by
    first
      | exact fun h => (((h 0 0).2 (by norm_num)).false
          (by first | assumption | exact Classical.arbitrary _)).elim
      | exact fun h => absurd ((h 0 3).1 ⟨isEmptyElim (α := PEmpty)⟩) (by norm_num)
  /-- On the spaces of stable curves, for one of the identifications `e` (complex conjugation of the
  curves gives another), the maps are those of curves, the integrals are those over the orbifolds
  and the `ψ_i` are the cotangent line classes.  The default proof is for models with a point in
  `M(0, 0)`. -/
  of_stableCurves (hM : ∃ e, toModularGluingData.GluesStableCurves e) :
    ∃ e, toModularGluingData.GluesStableCurves e ∧
      (∀ (g n : ℕ) (Γ : StableGraph g n)
        (Cs : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)) (C : StableNodalCurve g n)
        (leg : Fin n → Σ v, Fin (Γ.valence v)),
        (∀ j, Γ.slot (leg j).1 (leg j).2 = Sum.inl j) →
        C.IsGluing Cs {z | ∃ k a b, Γ.slot a.1 a.2 = Sum.inr (k, false) ∧
          Γ.slot b.1 b.2 = Sum.inr (k, true) ∧ z = s(a, b)} leg →
          e g n (glueGraph Γ fun v => (e _ _).symm (.mk (Cs v))) = .mk C) ∧
      (∀ (g n : ℕ) (h : 2 < 2 * g + n) (C' : StableNodalCurve g (n + 1))
        (C : StableNodalCurve g n), C'.IsStabilisation C →
          e g n (forget h ((e _ _).symm (.mk C'))) = .mk C) ∧
      (∀ g n, 2 < 2 * g + n →
        ModuliIntersectionData.IsOrbifoldIntegral (e g n) (integral g n)) ∧
      (∀ {N : ℕ} (gs ns : Fin N → ℕ) (a : ∀ i, ComplexCohomology (space (gs i) (ns i))),
        productIntegral gs ns (List.ofFn fun i => ComplexCohomology.pullback
          ⟨fun x : ∀ i, space (gs i) (ns i) => x i, continuous_apply i⟩ (a i)).prod =
            ∏ i, integral (gs i) (ns i) (a i)) ∧
      ∀ (g m : ℕ) (i : Fin (m + 1)) (sphere : space 0 3), 2 < 2 * g + (m + 1) →
        ModuliIntersectionData.IsConormalClass (toModularGluingData.pointSection i sphere)
          (integral g (m + 1)) (integral g (m + 2)) (ComplexCohomology.of 2 (psi i)) := by
    exact fun h => (StableNodalCurve.isEmpty_moduli_zero_zero.false
      (h.choose 0 0 (by first | assumption | exact Classical.arbitrary _))).elim

namespace ModuliIntersectionData

variable (M : ModuliIntersectionData.{u})

/-- The map forgetting the last `m` marked points. -/
def forgetMany {g n : ℕ} (h : 2 < 2 * g + n) : ∀ m, C(M.space g (n + m), M.space g n)
  | 0 => ContinuousMap.id _
  | m + 1 => (forgetMany h m).comp (M.forget (n := n + m) (by omega))

/-- The class `ψ_i` in the cohomology ring. -/
def psiClass {g n : ℕ} (i : Fin n) : ComplexCohomology (M.space g n) :=
  ComplexCohomology.of 2 (M.psi i)

end ModuliIntersectionData
