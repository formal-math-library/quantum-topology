/-
LERF from quasiconvexity in the fibre.
-/
import Canon.Hyperbolic.VirtualProperties.Proofs.Lerf.PeriodicSides
import Canon.Hyperbolic.VirtualProperties.Proofs.Lerf.Reduction
import Canon.Hyperbolic.VirtualProperties.Proofs.Lerf.ShiftedArea
import Canon.Lemmas.LowDimensionalTopology.Lerf.Polyhedron.AreaBound

/-!
# LERF from quasiconvexity in the fibre

Let `K` be the group of a closed hyperbolic 3-manifold with an epimorphism onto `ℤ` whose kernel
is a surface group.  Free groups of isometries of rank `k` with quasiconvex orbits have, near the
hull of the orbit of a finite set `V`, convex sets with frontiers of area linear in `k + #V`.
Hence the dichotomy in `K`, and so LERF, follows when the finitely generated subgroups of infinite
index in the kernel are quasiconvex.

## Main definitions

* `LowDimensionalTopology.HasHullAreaBound`

## Main results

* `LowDimensionalTopology.hasKernelDichotomy_of_qc_of_area`
* `LowDimensionalTopology.isLERF_fundamentalGroup_of_qc`
-/

noncomputable section

open scoped Manifold ContDiff NNReal
open Set Function MeasureTheory Hyperbolic Hyperbolic.UpperHalfSpace
open Canon.SurfaceWord (orientableWord)

namespace LowDimensionalTopology

/-- The area bound: a constant `C` such that a free group of rank `k` acting properly with
segments between orbit points near the orbit has, for a finite set `V` of points, an invariant
convex set near the hull of the orbit of `V` whose frontier has area at most `C * (k + #V + 1)`
modulo the group. -/
def HasHullAreaBound (C : ℝ≥0) : Prop :=
  ∀ (k : ℕ) (ρ : FreeGroup (Fin k) →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (R : ℝ)
      (V : Finset UpperHalfSpace),
    (∀ r : ℝ, {u | dist basePoint (ρ u basePoint) ≤ r}.Finite) →
    (∀ u v x, dist (ρ u basePoint) x + dist x (ρ v basePoint) =
      dist (ρ u basePoint) (ρ v basePoint) → ∃ w, dist x (ρ w basePoint) ≤ R) →
    basePoint ∈ V →
    ∃ P F : Set UpperHalfSpace, IsClosed P ∧
      (∀ p ∈ P, ∀ q ∈ P, ∀ u, dist p u + dist u q = dist p q → u ∈ P) ∧
      (∀ u, ρ u '' P = P) ∧ (∀ v ∈ V, v ∈ P) ∧
      (∀ x ∈ P, ∃ y, dist x y ≤ 1 / 6 ∧ klein y ∈ closure (convexHull ℝ (klein ''
        {p | ∃ u, ∃ v ∈ V, ρ u v = p}))) ∧
      (∀ p ∈ frontier P, ∃ u, ρ u p ∈ F) ∧ μH[2] F ≤ C * (k + V.card + 1 : ℕ)

/-- The polyhedral area bound holds with the constant `7168`. -/
theorem hasHullAreaBound : HasHullAreaBound 7168 := fun k ρ R V hfin hR hV => by
  obtain ⟨P, F, hP, hconv, hinv, hVP, hhull, hcov, hμ⟩ :=
    Polyhedron.exists_convex_frontier_area_le ρ hfin hR V hV (by norm_num : (0 : ℝ) < 1 / 6)
  exact ⟨P, F, hP, hconv, hinv, fun v hv => by simpa using hVP 1 v hv, hhull, hcov,
    by simpa only [Nat.cast_mul, Nat.cast_ofNat, ENNReal.coe_ofNat] using hμ⟩

variable {N : Type} [TopologicalSpace N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **The dichotomy in a fibred group** from quasiconvexity in the fibre and the area bound. -/
theorem hasKernelDichotomy_of_qc_of_area (S : CompleteStructure N)
    (o : Manifold.Orientation (𝓡∂ 3) N) {x : N} (ε : FundamentalGroup N x ≃* S.Γ)
    (χ : FundamentalGroup N x →* Multiplicative ℤ) (hχ : Surjective χ) (hfg : χ.ker.FG) {g : ℕ}
    (e : χ.ker ≃* PresentedGroup {orientableWord g})
    (hSS : ∀ (T : Set (FundamentalGroup N x)), T.Finite → Subgroup.closure T = ⊤ →
      ∀ B : Subgroup (FundamentalGroup N x), B.FG → B ≤ χ.ker → B.relIndex χ.ker = 0 →
        B.IsQuasiconvex T)
    {C : ℝ≥0} (hArea : HasHullAreaBound C) :
    HasKernelDichotomy (FundamentalGroup N x) := by
  refine hasKernelDichotomy_of_parts S o ε χ hχ hfg hSS
    fun T hTsymm hTgen H t B hB hH hχt hshift a ha ha1 hq => ?_
  obtain ⟨D, hD⟩ := S.exists_dist_orbit_le basePoint
  have ht : t ∈ H := hH ▸ Subgroup.subset_closure (mem_insert t _)
  have hqc : ∀ n, (shifted (B : Set _) t n).IsQuasiconvex (T : Set _) := fun n => by
    obtain ⟨F, -, hF⟩ := exists_closure_eq_shifted B t n
    exact hSS _ T.finite_toSet hTgen _ ⟨F, hF⟩ ((shifted_le χ hB ht n).trans inf_le_right)
      (hshift n)
  obtain ⟨Λ, hΛ⟩ := exists_area_shifted (φ := S.Γ.subtype.comp ε.toMonoidHom) (D₀ := D)
    (fun p => by obtain ⟨g, hg⟩ := hD p; exact ⟨ε.symm g, by simpa using hg⟩)
    (fun r => ((S.finite_dist_orbit_le basePoint r).preimage ε.injective.injOn).subset
      fun g hg => hg) T hTgen χ e (hB.trans inter_subset_right) hqc hshift hArea
  exact exists_isPeriodicSide_of_parts S ε χ hSS T hTsymm hTgen hB hH hχt hshift ha ha1 hq hΛ

/-- The group of a closed hyperbolic 3-manifold is LERF, given quasiconvexity in the
fibre. -/
theorem isLERF_fundamentalGroup_of_qc {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (S : CompleteStructure M) (m : M)
    (hSS : ∀ {N : Type} [TopologicalSpace N] [CompactSpace N] [ConnectedSpace N],
      CompleteStructure N → ∀ {x : N} (χ : FundamentalGroup N x →* Multiplicative ℤ),
      ∀ {g : ℕ}, 2 ≤ g → (χ.ker ≃* PresentedGroup {orientableWord g}) →
      ∀ (T : Set (FundamentalGroup N x)), T.Finite → Subgroup.closure T = ⊤ →
      ∀ B : Subgroup (FundamentalGroup N x), B.FG → B ≤ χ.ker → B.relIndex χ.ker = 0 →
        B.IsQuasiconvex T) :
    Group.IsLERF (FundamentalGroup M m) := by
  obtain ⟨N, _, _, _, _, _, _, S', x, φ, g, ⟨o⟩, hle, hfi, hφ, hfg, hg, ⟨e⟩⟩ :=
    exists_surfaceKernel_finiteIndex S
  obtain ⟨ε⟩ := S'.nonempty_mulEquiv_fundamentalGroup x
  refine isLERF_fundamentalGroup_of_dichotomy S m
    (LowDimensionalTopology.hasKernelDichotomy_of_fibredSubgroup S S' m x hle hfi ?_)
  exact LowDimensionalTopology.hasKernelDichotomy_of_qc_of_area S' o ε φ hφ hfg e
    (hSS S' φ hg e) LowDimensionalTopology.hasHullAreaBound

end LowDimensionalTopology
