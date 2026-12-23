/-
Invariance of the skein-valued count on the Lagrangian of a knot.
-/
import Canon.Geometry.Manifold.TwoFormPullback
import Canon.Geometry.SkeinCount.Scheme
import Canon.Homfly.FramedAnnulus.SkeinCount.Conifold
import Canon.Homfly.FramedAnnulus.SkeinCount.KnotLagrangian
import Canon.Homfly.FramedAnnulus.SkeinCount.Sign
import Canon.Knot.Basic
import Canon.Manifold.Integral
import Canon.StatementNotions.HolomorphicVolumeForm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The skein-valued count on the Lagrangian of a knot

The bare holomorphic curves in the resolved conifold with boundary on the Lagrangian `L_K` of a knot
are counted by a series with values in the completed skein of `L_K`. Adequate perturbation schemes
make this series independent of the almost complex structure and of the perturbation, and invariant
under deformation.
-/

open AlgebraicTopology Set SkeinCount FurtherProofs.OoguriVafa
open Homfly (Annulus.region)
open scoped Manifold ContDiff

namespace SkeinsOnBranes

/-- **The skein-valued count** of the bare holomorphic curves in the resolved conifold `X` with
boundary on the Lagrangian `L_K` of a knot is well defined and invariant.

The branes `B` are a smooth family with a time `s`: at each time the Lagrangian is that of a knot
`K s`, the vector field and the four-chain `C` belong to it, and `T` is the set of the classes in
`H₂(X, L_K)` of positive area, which does not change. The orientation and the spin structure `𝔰` of
the solid torus are given on a copy `M`, which has coordinates in three-space.

For each class in a set `G`, which may be a single class or contain all of them, an adequate
perturbation scheme is chosen, with regular parameters `P₀` and weights `w`. A parameter has a time
and an almost complex structure `J`, which is compatible with the form and the brane and cylindrical
near infinity. Its maps are bare, with components of area at least some `ħ > 0`, the same for all
parameters nearby, and `J`-holomorphic along the boundary. The weight of a rigid holomorphic curve
is its sign for `𝔰`, times `(-1) ^ (g - 1)` for each closed component of genus `g`. So a closed
curve that passes through `L_K` has the weight of the curves with a hole that branch off from it, as
the source asks (p. 25). These weights fit the rules of a scheme at crossings: curves that pass a
node have them iff the curves that branch off have them
(`SkeinsOnBranes.NodeSigns.exists_weight_eq_iff`). The signs alone do not fit
(`SkeinsOnBranes.NodeSigns.not_exists_rule`).

A class is given by the winding `k` of its boundary and its degree `d` over `ℂP¹`. Here `D` is the
set of all degrees: `d` is zero at zero and grows by one when the zero section `P` is added, as for
the splittings of `H₂(X, L_K)` (`ComplementaryLemmas.exists_skeinCount_of_splitting`). For each of them
there is a series `∑ Q ^ d Z_{d, k}` with `Z_{d, k}` in the part of the completed skein that winds
`k` times. There are degrees with `d ≥ 0` on the classes of positive area, and then the series is
over `d ≥ 0`. An additive one is of this kind only if the area of each connected curve is an
integral multiple of that of `P` (`StatementNotions.CurveArea.exists_area_eq_of_additive`).

(i) At a regular parameter finitely many maps of a class in `G` have an Euler characteristic above
any given one, and their count is `Z_{d, k}`. Without `ħ` there can be infinitely many
(`SkeinsOnBranes.exists_isAdequate_infinite`).

(ii) So the series does not depend on the almost complex structure and the perturbation, and does
not change while the vector field and the four-chain move.

(iii) Nor does it change while the Lagrangian moves with them.

The four-chain `C` may come back to the Lagrangian, in a curve `γ`, and may pass through it while
the branes move. The linking form `κ` gives the linking numbers of closed curves with `γ`, and the
linking number `u · C` includes that of the boundary of `u`.

Catalogue: qt-thm-w-skein-valued-curve-count-on-the-knot-lagrangian

First proved or stated (we believe): Ekholm, Shende (2019), Skeins on Branes.
See more: ekholm-shende-skeins-branes p.14
See more: ekholm-shende-skeins-branes p.40
See more: ekholm-shende-skeins-branes p.39
Convention: a count per class, as printed; d is any splitting (p.39) or has d(A+[ℂP¹]) = d(A)+1, as no additive d need be ≥ 0 on classes of positive area; adequacy does not bound χ, so (i) needs bare maps with components of area ≥ ħ; weights in ℤ, by 𝔰 if u is holomorphic, and (-1)^(g-1) per closed part (p.25). -/
theorem skeinCount_knotLagrangian_invariant
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (Ω : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 3]→L[ℝ] ℂ)
    (hΩ : StatementNotions.IsHolomorphicVolumeForm Ω)
    (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) X]
    [IsManifold (𝓡 6) ∞ X] (e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ))
    (σ : SymplecticForm (𝓡 6) X) (he : SkeinCount.IsResolvedConifold η e σ)
    (P : OnePoint ℂ → X) (hP : Continuous P)
    (hP' : ∀ z : ℂ, e (P z) = ((1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1], 0))
    (K : ℝ → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (B : BraneFamily (fun _ => σ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)) (κ : B.LinkingForm)
    (hB : ∀ s, ∃ v i, SkeinCount.IsKnotLagrangian η (fun θ => K s 0 θ) v i ∧
      Set.range i = Set.range (e ∘ B.map s))
    (T : Set B.RelativeClass)
    (hT : ∀ s, T = {A : B.RelativeClass | ∃ u : Curve σ (Set.range (B.map s)),
      u.HasClass B s A ∧ 0 < u.area σ})
    (D : Set (B.RelativeClass → ℤ))
    (hD : D = {d | d 0 = 0 ∧
      ∀ A, d (A + B.absoluteClass 0 (JHolomorphic.sphereClass P)) = d A + 1})
    (M : Type) [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (φ : M ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ Circle × ℂ)
    (o : Manifold.Orientation (𝓡 3) M) (ho : o.Preserves B.orientation φ)
    (p₀ : Manifold.OrientedFrameBundle o) (𝔰 : Manifold.SpinStructureB o p₀)
    (G : Set B.RelativeClass) (S : ∀ A : G, PerturbationScheme B A.1) (P₀ : ∀ A, Set (S A).Param)
    (w : ∀ A, (S A).Param → (S A).Point → ℤ)
    (hS : ∀ A, (S A).IsAdequate (P₀ A) (w A) ∧ ∀ l₀, ∃ J, SkeinCount.IsConifoldStructure e σ J ∧
      B.IsCompatible ((S A).time l₀) J ∧
      (∃ ħ > 0, ∀ᶠ l in nhds l₀, ∀ u ∈ (S A).moduli l, ∀ p, ħ ≤ ((S A).curve u).componentArea σ p) ∧
      ∀ u ∈ (S A).moduli l₀, ((S A).curve u).IsHolomorphicOn J ((𝓡∂ 2).boundary _) ∧
        (l₀ ∈ P₀ A → ∀ ε : ℤˣ, SkeinCount.HasSign J ((S A).curve u).toFun
          (fun x => B.map ((S A).time l₀) (φ x)) 𝔰 ε → w A l₀ u = ((-1) ^ (eulerCharacteristic
            {p | connectedComponent p ⊆ (𝓡∂ 2).interior ((S A).curve u).carrier} / 2) * ε : ℤˣ))) :
    ∃ k : B.BoundaryGroup ≃+ ℤ, (∃ d ∈ D, ∀ A ∈ T, 0 ≤ d A) ∧ ∀ d ∈ D,
      Function.Bijective (fun A => (d A, k (B.boundaryClass A))) ∧
      ∃ Z : ℤ → ∀ n, CompletedSkein.windingPart B.orientation n,
        ((∀ A ∈ T, 0 ≤ d A) → ∀ m < 0, Z m = 0) ∧
        ∀ A, ∀ l ∈ P₀ A,
          (∀ n : ℤ, {u ∈ (S A).moduli l | n ≤ ((S A).curve u).smoothedEuler}.Finite) ∧
          ∀ x, (S A).IsLinkedCount κ (P₀ A) (w A) l x ↔ x = Z (d A) (k (B.boundaryClass A)) :=
  sorry

end SkeinsOnBranes
