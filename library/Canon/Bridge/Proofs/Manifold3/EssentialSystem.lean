import Canon.Bridge.Proofs.Manifold3.Incompressible
import Canon.Manifold3.EssentialSystem
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InjectiveSurface
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.TorusBoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Closed
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective.Compressing

/-!
# Smooth essential surfaces as essential systems

A smooth two-sided surface in a compact, irreducible, orientable 3-manifold that has no
compressing disc, is π₁-injective and has no sphere component and no boundary parallel component
is an essential system in the sense of `Manifold3.IsEssentialSystem`. A component that is a disc
isotopic into the boundary is excluded because its rim would be null-homotopic in the boundary
and so bound a disc there.

## Main results

* `Manifold3.IsBoundaryParallel.toOther_component`.
* `Canon.IsSmoothTwoSidedSurface.isEssentialSystem`.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- A component of a smooth two-sided surface that is boundary parallel is so in the other
part of the library. -/
theorem IsBoundaryParallel.toOther_component {x : M}
    (h : IsBoundaryParallel (connectedComponentIn S x))
    (hS : Canon.IsSmoothTwoSidedSurface S) :
    Canon.IsBoundaryParallel (connectedComponentIn S x) := by
  have : CompactSpace (connectedComponentIn S x) :=
    isCompact_iff_compactSpace.1 (hS.isClosed_component x).1.isCompact
  obtain ⟨h, hh, h0, h1, hside⟩ := h
  rw [TopManifold.boundary_eq_other_of_chartedSpace] at h1 hside
  exact ⟨h, hh.continuous.isClosedEmbedding hh.injective, h0, h1, fun y hy =>
    hside y (((hS.component x).mem_boundary_iff y).1 hy)⟩

end Manifold3

namespace Canon.IsSmoothTwoSidedSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- In an irreducible manifold no component of an incompressible smooth two-sided surface without
boundary parallel component is a disc isotopic into the boundary. -/
theorem not_isIsotopicIntoBoundary_disc (hS : IsSmoothTwoSidedSurface S)
    (hcomp : ¬ IsCompressibleSurface S)
    (hpar : ∀ x ∈ S, ¬ IsBoundaryParallel (connectedComponentIn S x)) (hM : IsIrreducible M)
    (x : M) (φ : connectedComponentIn S x ≃ₜ closedBall (0 : ℂ) 1) :
    ¬ Manifold3.IsIsotopicIntoBoundary (connectedComponentIn S x) := by
  intro hiso
  have hB : TopManifold.boundary 3 M = manifoldBoundary 3 M :=
    TopManifold.boundary_eq_other_of_chartedSpace
  let G : C(closedBall (0 : ℂ) 1, connectedComponentIn S x) := ⟨φ.symm, φ.symm.continuous⟩
  have hrim : ∀ u : Circle, G (Circle.toClosedBall u) ∈
      TopManifold.boundary 2 (connectedComponentIn S x) := fun u => by
    rw [← TopManifold.image_boundary φ.symm, TopManifold.boundary_complexClosedBall]
    exact ⟨_, Circle.norm_coe u, rfl⟩
  have hmem : ∀ u : Circle, (G (Circle.toClosedBall u) : M) ∈ manifoldBoundary 3 M := fun u =>
    ((hS.component x).mem_boundary_iff _).1 (TopManifold.boundary_subset_other (hrim u))
  let γ : C(Circle, manifoldBoundary 3 M) := ⟨fun u => ⟨_, hmem u⟩,
    (continuous_subtype_val.comp (G.continuous.comp Circle.toClosedBall.continuous)).subtype_mk _⟩
  have hγ : Function.Injective γ := fun u v huv =>
    Subtype.ext (congrArg (fun p : closedBall (0 : ℂ) 1 => (p : ℂ))
      (φ.symm.injective (a₁ := Circle.toClosedBall u) (a₂ := Circle.toClosedBall v)
        (Subtype.ext (congrArg (fun p : manifoldBoundary 3 M => (p : M)) huv))))
  obtain ⟨f, hf, hfB, hfγ⟩ := Chartwise.exists_disc_of_nullhomotopic γ
    (hiso.nullhomotopic hB G hrim γ fun _ => rfl)
  let F : ℂ → manifoldBoundary 3 M := fun z =>
    ⟨f (Chartwise.discRetraction z), hfB (Chartwise.discRetraction_mem z)⟩
  have hF : Continuous F :=
    (hf.comp_continuous Chartwise.continuous_discRetraction
      Chartwise.discRetraction_mem).subtype_mk _
  have hFγ : ∀ u : Circle, F u = γ u := fun u => Subtype.ext <| by
    show f (Chartwise.discRetraction u) = _
    rw [Chartwise.discRetraction_of_mem (mem_closedBall_zero_iff.2 (Circle.norm_coe u).le), hfγ]
  have hFim : F '' sphere 0 1 = range γ := by
    ext b
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hFγ ⟨z, hz⟩).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.2, hFγ u⟩
  have hM' : TopManifold.IsTopologicalManifold 3 M := .ofOther hM.1
  have hsur : IsTopologicalManifoldWithBoundary 2 (manifoldBoundary 3 M) :=
    hB ▸ (hM'.isTopologicalManifold_boundary).toOther
  have hdisc : BoundsDiscIn univ (F '' sphere 0 1) :=
    boundsDiscIn_univ_of_injOn_sphere hsur hF.continuousOn fun z hz w hw h =>
      congrArg Subtype.val (hγ (((hFγ ⟨z, hz⟩).symm.trans h).trans (hFγ ⟨w, hw⟩)))
  have hγS : ∀ u, (γ u : M) ∈ S := fun u =>
    connectedComponentIn_subset S x (G (Circle.toClosedBall u)).2
  rw [hFim, hS.range_eq_connectedComponentIn γ hγ hγS] at hdisc
  obtain ⟨-, U, g, hU, hg, hSg, hreg⟩ := id hS
  obtain ⟨κ, ρ, τ, W, hκ, -⟩ := exists_boundaryCollar hS.1 hU hg hSg hreg
  exact hS.not_boundsDiscIn_boundary hcomp hpar hM hsur hκ (hγS 1) hdisc

/-- A smooth two-sided surface in a compact, irreducible, orientable 3-manifold that has no
compressing disc and is π₁-injective, and none of whose components is a sphere or boundary
parallel, is an essential system. -/
theorem isEssentialSystem (hS : IsSmoothTwoSidedSurface S) (hne : S.Nonempty)
    (hcomp : ¬ IsCompressibleSurface S) (hinj : IsPi1Injective S)
    (hsph : ∀ x ∈ S,
      IsEmpty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hpar : ∀ x ∈ S, ¬ IsBoundaryParallel (connectedComponentIn S x)) (hM : IsIrreducible M)
    (hor : IsOrientableManifold 3 M) : Manifold3.IsEssentialSystem S := by
  refine ⟨hS.isProperlyEmbeddedSurface.isProperSubmanifold, hne, hS.isTwoSided.toManifold3,
    fun s hs => ?_⟩
  have hC := hS.component s
  have hs' : s ∈ connectedComponentIn S s := mem_connectedComponentIn hs
  have hCC : ∀ y ∈ connectedComponentIn S s,
      connectedComponentIn (connectedComponentIn S s) y = connectedComponentIn S s :=
    fun y hy => connectedComponentIn_eq_self isPreconnected_connectedComponentIn hy
  refine ⟨IsIncompressible.toManifold3
    { properlyEmbedded := hC.isProperlyEmbeddedSurface
      isPi1Injective := hinj.connectedComponentIn s
      not_sphere := fun y hy => by rw [hCC y hy]; exact hsph s hs
      not_projectivePlane := fun y hy => by
        rw [hCC y hy]
        exact hC.isTwoSided.isEmpty_homeomorph_projectivePlane
          hC.isProperlyEmbeddedSurface.isSurface hor
      not_boundaryParallel_disc := fun y hy _ => by rw [hCC y hy]; exact hpar s hs }
    (.ofOther hM.1) hC.isTwoSided ⟨⟨s, hs'⟩, isPreconnected_connectedComponentIn⟩
    fun ⟨φ⟩ => hS.not_isIsotopicIntoBoundary_disc hcomp hpar hM s φ, ?_, fun h => hpar s hs
      (h.toOther_component hS)⟩
  rintro ⟨e⟩
  exact (hsph s hs).false e

end Canon.IsSmoothTwoSidedSurface
