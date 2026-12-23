/-
Statements on generalized Dehn surgery coefficients of cusped hyperbolic 3-manifolds.
-/
import Canon.Hyperbolic.Completion
import Canon.Hyperbolic.CurveClass
import Canon.Hyperbolic.CuspBasis
import Canon.Hyperbolic.DeformationSpace
import Canon.Hyperbolic.GeneralizedDehnSurgery
import Canon.Hyperbolic.HolonomyGroup
import Canon.Manifold.Orientation
import Canon.Manifold3.BoundaryTori
import Canon.Manifold3.DehnFilling
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Topology.Path

/-!
# Hyperbolic structures on generalized Dehn surgeries

* `Hyperbolic.exists_hasDehnSurgeryCoefficient_nhds_infty`: Thurston's hyperbolic Dehn surgery
  theorem in the form of Theorem 5.8.2 of his notes: the generalized Dehn surgery coefficients
  of the hyperbolic structures obtained by deforming a complete cusped hyperbolic 3-manifold
  fill a neighbourhood of `(∞, …, ∞)`; where the coefficients are `∞` or coprime integers, the
  metric completion of the deformed structure is a complete hyperbolic structure on the manifold
  obtained by gluing in solid tori.
* `Hyperbolic.exists_analytic_parametrisation_complexLengths`: the theorem of Neumann and Zagier:
  the hyperbolic structures near the complete one are parametrised analytically by the complex
  lengths of the meridians, and their generalized Dehn surgery coefficients map the parameter
  space homeomorphically onto a neighbourhood of `(∞, …, ∞)`; at coprime integer coefficients
  the holonomy group of the structure is the group of a complete hyperbolic structure on the
  Dehn-filled manifold.
-/

open scoped Manifold ContDiff

namespace Hyperbolic

universe u

/-- Thurston's hyperbolic Dehn surgery theorem. Let `X` be a noncompact hyperbolic 3-manifold,
with complete hyperbolic structure `S`, whose ends are `k` rank two cusps, and let `c` be a basis
of its cusps: a meridian `m_i` and a longitude `l_i` in the fundamental group of each cusp torus.
Then the point `(∞, …, ∞)` of the product of `k` copies of the sphere `ℝ² ∪ {∞}` has a
neighbourhood `U` such that for every `d = (d_1, …, d_k)` in `U` the space `X` has a hyperbolic
structure `P`, obtained by deforming the complete one, whose `i`-th end has generalized Dehn
surgery coefficient `d_i` for every `i`: a cusp if `d_i = ∞`. Along a path `φ` of hyperbolic
structures from the complete one to `P`, the complex lengths `u_i` and `v_i` of `m_i` and `l_i`
vary continuously from `0`, and for `P` they satisfy `a u_i + b v_i = 2 π i` if `d_i = (a, b)`.
If `d_i = ∞`, both are `0` for `P`, as at every cusp
(`Links5.ConeDeformation.isComplexLength_iff_of_isCuspEnd`).

If every `d_i` is `∞` or a pair `(p_i, q_i)` of coprime integers, the completion of `P` is a
hyperbolic structure on the manifold obtained by gluing in solid tori: let `N` be a manifold with
interior `X` and with `k` boundary tori `T`, and let `Y` be obtained from `N` by attaching a
solid torus along the torus `T_j` for each end with `d_j ≠ ∞`, so that a closed curve `κ_j` of
slope `(p_j, q_j)` with respect to `m_j` and `l_j` bounds a disc. Then the interior of `Y`, in
which the ends with `d_j = ∞` are left open, has a complete hyperbolic structure `S'`, and with
the distance of `S'` it is the metric completion of `X` with the distance of `P`, through a
distance-preserving map `f` of `X` onto a dense subset.

Catalogue: qt-thm-thurston-s-hyperbolic-dehn-surgery-theorem-2
Convention: the filled manifold is the interior of `Y`, unfilled tori staying as boundary; hyperbolic structures on `X` are given with developing maps on `H³`, the universal cover of `X` that the complete structure provides, and a deformation is a path of such structures.
First proved or stated (we believe): Thurston (1980), The Geometry and Topology of Three-Manifolds. -/
theorem exists_hasDehnSurgeryCoefficient_nhds_infty {X : Type u} [TopologicalSpace X]
    [NoncompactSpace X] (S : CompleteStructure X) {k : ℕ} (c : S.CuspBasis k) :
    ∃ U ∈ nhds (fun _ : Fin k => (OnePoint.infty : OnePoint (ℝ × ℝ))),
      ∀ d ∈ U, ∃ (P : DevelopingPair S.universalCovering.homeomorph)
        (φ : Path S.developingPair P) (u v : unitInterval → Fin k → ℂ),
        Continuous u ∧ Continuous v ∧ u 0 = 0 ∧ v 0 = 0 ∧
        (∀ s i, ∃ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
          (φ s).IsComplexLength (c.meridian i) (c.longitude i) g L ∧
            L (1, 0) = u s i ∧ L (0, 1) = v s i) ∧
        (∀ i, (d i = OnePoint.infty → P.IsCuspEnd (c.meridian i) (c.longitude i)) ∧
          P.HasDehnSurgeryCoefficient (c.meridian i) (c.longitude i) (d i) ∧
          ∀ a b : ℝ, d i = ((a, b) : ℝ × ℝ) →
            a * u 1 i + b * v 1 i = 2 * Real.pi * Complex.I) ∧
        ∀ x : Fin k → ℤ × ℤ,
          (∀ i, d i = OnePoint.infty ∨ (IsCoprime (x i).1 (x i).2 ∧
            d i = ((((x i).1 : ℝ), ((x i).2 : ℝ)) : ℝ × ℝ))) →
          ∀ (N : Type u) [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
            [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
            (T : Manifold3.BoundaryTori N k) (ι : X → N)
            (κ : {i // d i ≠ OnePoint.infty} → Circle → N),
            Topology.IsEmbedding ι → Set.range ι = (𝓡∂ 3).interior N →
            (∀ j, S.HasSlope ι (κ j) (c.meridian j) (c.longitude j) (x j).1 (x j).2) →
            ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
              [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y],
              Manifold3.IsDehnFilling N
                (fun j : {i // d i ≠ OnePoint.infty} => Set.range (T.torus j)) κ Y →
              ∃ (S' : CompleteStructure ((𝓡∂ 3).interior Y)) (f : X → (𝓡∂ 3).interior Y),
                IsMetricCompletion P.hyperbolicEDist S'.developingPair.hyperbolicEDist f := sorry

/-- Analytic dependence of hyperbolic structures on generalized Dehn surgery coefficients
(Neumann and Zagier). Let `M` be an orientable 3-manifold whose interior `X` carries a complete
hyperbolic structure `S` of finite volume that has `k` cusps, and let `c` be a basis of the
cusps, a meridian `m_i` and a longitude `l_i` for each. Then there are an open neighbourhood `U`
of `0` in `ℂ^k`, hyperbolic structures `ρ u` on `X` for `u` in `U`, and functions `v`, `d`, `D`
and `σ` as follows.

1. `U` is invariant under each change of sign `u_i ↦ -u_i`. The structure `ρ 0` is the complete
   one, `ρ u` depends continuously on `u`, and its holonomy depends complex analytically on `u`.
   For `u` in `U`, the numbers `u_i` and `v_i(u)` are the complex lengths of `m_i` and `l_i` for
   `ρ u`, logarithms of the derivatives of their holonomies that vanish at a cusp; the function
   `v` is complex analytic on `U`, vanishes at `0`, and `v_i` changes sign with `u_i`. Every
   hyperbolic structure on `X` near the complete one has the holonomy of some `ρ u`, up to
   conjugation, and `ρ u` and `ρ u'` have the same holonomy up to conjugation exactly when
   `u'_i = ± u_i` for all `i`.
2. For the structure `ρ u`, the `i`-th cusp of `X` has generalized Dehn surgery coefficient
   `D_i(u)`. It is `∞` when `u_i = 0`, and otherwise it is the pair `d_i(u) = (p, q)` of real
   numbers, the only one with `p u_i + q v_i(u) = 2 π i`, which is a real analytic function of
   `u` where `u_i ≠ 0`.
3. The map `D` is a homeomorphism of `U` onto a neighbourhood of `(∞, …, ∞)` in the product of
   `k` copies of `ℝ² ∪ {∞}`. Through its inverse the structures become a family `σ`, with
   `σ (D u) = ρ u`, that depends continuously on the coefficients and whose holonomy depends real
   analytically on them where all of them are finite. In particular, when every coefficient
   `D_i(u)` is a pair `(p_i, q_i)` of coprime integers, the holonomy group of `ρ u` is the group
   of a complete hyperbolic structure on the Dehn-filled manifold: let `Y` be obtained from `M`
   by attaching solid tori along its `k` boundary tori `T_i`, so that closed curves `κ_i` of
   slope `(p_i, q_i)` with respect to `m_i` and `l_i` bound discs. Then `Y` has a complete
   hyperbolic structure whose group is the holonomy group of `ρ u`.

Catalogue: qt-thm-analytic-dependence-on-dehn-filling-coefficients
First proved or stated (we believe): Thurston (1980), The Geometry and Topology of Three-Manifolds; Neumann–Zagier (1985), Volumes of hyperbolic three-manifolds. -/
theorem exists_analytic_parametrisation_complexLengths
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (S : CompleteStructure ((𝓡∂ 3).interior M)) (hvol : S.volume < ⊤) {k : ℕ}
    (c : S.CuspBasis k) :
    ∃ (U : Set (Fin k → ℂ))
      (ρ : (Fin k → ℂ) → DevelopingPair S.universalCovering.homeomorph)
      (v : (Fin k → ℂ) → Fin k → ℂ) (d : (Fin k → ℂ) → Fin k → ℝ × ℝ)
      (D : (Fin k → ℂ) → Fin k → OnePoint (ℝ × ℝ))
      (σ : (Fin k → OnePoint (ℝ × ℝ)) → DevelopingPair S.universalCovering.homeomorph),
      (IsOpen U ∧ 0 ∈ U ∧ (∀ u ∈ U, ∀ i, Function.update u i (-u i) ∈ U) ∧
        ρ 0 = S.developingPair ∧ ContinuousOn ρ U ∧
        (∀ u ∈ U, HolonomyAnalyticAt ℂ (fun u' => (ρ u').hol) u) ∧
        (∀ u ∈ U, ∀ i, ∃ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (L : ℝ × ℝ →ₗ[ℝ] ℂ),
          (ρ u).IsComplexLength (c.meridian i) (c.longitude i) g L ∧
            L (1, 0) = u i ∧ L (0, 1) = v u i) ∧
        AnalyticOnNhd ℂ v U ∧ v 0 = 0 ∧
        (∀ u ∈ U, ∀ i, v (Function.update u i (-u i)) i = -v u i) ∧
        (∃ W ∈ nhds S.developingPair, ∀ P ∈ W, ∃ u ∈ U, IsHolonomyConj P.hol (ρ u).hol) ∧
        ∀ u ∈ U, ∀ u' ∈ U, IsHolonomyConj (ρ u).hol (ρ u').hol ↔ ∀ i, u' i = u i ∨ u' i = -u i) ∧
      ((∀ u ∈ U, ∀ i,
          (ρ u).HasDehnSurgeryCoefficient (c.meridian i) (c.longitude i) (D u i)) ∧
        (∀ u ∈ U, ∀ i, u i = 0 → D u i = OnePoint.infty) ∧
        ∀ u ∈ U, ∀ i, u i ≠ 0 → D u i = ((d u i : ℝ × ℝ) : OnePoint (ℝ × ℝ)) ∧
          (d u i).1 * u i + (d u i).2 * v u i = 2 * Real.pi * Complex.I ∧
          (∀ p q : ℝ, p * u i + q * v u i = 2 * Real.pi * Complex.I → (p, q) = d u i) ∧
          AnalyticAt ℝ (fun u' => d u' i) u) ∧
      Topology.IsEmbedding (fun u : U => D u) ∧
        D '' U ∈ nhds (fun _ : Fin k => (OnePoint.infty : OnePoint (ℝ × ℝ))) ∧
        (∀ u ∈ U, σ (D u) = ρ u) ∧ ContinuousOn σ (D '' U) ∧
        (∀ x : Fin k → ℝ × ℝ, (fun i => ((x i : ℝ × ℝ) : OnePoint (ℝ × ℝ))) ∈ D '' U →
          HolonomyAnalyticAt ℝ
            (fun y : Fin k → ℝ × ℝ => (σ fun i => ((y i : ℝ × ℝ) : OnePoint (ℝ × ℝ))).hol) x) ∧
        ∀ u ∈ U, ∀ x : Fin k → ℤ × ℤ,
          (∀ i, IsCoprime (x i).1 (x i).2 ∧
            D u i = ((((x i).1 : ℝ), ((x i).2 : ℝ)) : ℝ × ℝ)) →
          ∀ (T : Manifold3.BoundaryTori M k) (κ : Fin k → Circle → M),
            (∀ i, S.HasSlope Subtype.val (κ i) (c.meridian i) (c.longitude i)
              (x i).1 (x i).2) →
            ∀ (Y : Type u) [TopologicalSpace Y],
              Manifold3.IsDehnFilling M (fun i => Set.range (T.torus i)) κ Y →
              ∃ S' : CompleteStructure Y, (ρ u).HasHolonomyGroup S'.Γ := sorry

end Hyperbolic
