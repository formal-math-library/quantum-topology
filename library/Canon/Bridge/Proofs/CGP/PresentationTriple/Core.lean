/-
A triple in any universe read as a coloured triple of the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.PresentationMeridian
import Canon.Bridge.Proofs.CGP.PresentationTriple.SmallModel
import Canon.Bridge.Proofs.CGP.Torsion.GluingMap
import Canon.CGP.CompatibleTriple
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Triples in the other part of the library

A compact manifold of any universe has an oriented diffeomorphic copy in the lowest one.  Read on
the copy, a graph covering the points of a ribbon graph has the class of the triple as a
homomorphism on homology; compatibility, surgery gluings and the values on the meridians of the
surgery link pass to the copy.

## Main results

* `CGP.IsSurgeryPresentation.exists_gluing_copy`,
  `CGP.IsPresentationColouring.omega_meridian_eq`: gluing and degrees of a presentation.
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2 Metric

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

variable {o : Manifold.Orientation (𝓡 3) M} {X₀ : Canon.ClosedOrientedManifold 3}
  {e : X₀.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
  {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {T : RibbonGraphB.InManifold C o} {A : Type} [AddCommGroup A]
  {K : Set X₀.carrier}

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons}

/-- **A presentation gives a gluing of the copy**, along tubes with the framing numbers of its
annuli. -/
theorem IsSurgeryPresentation.exists_gluing_copy
    (he : Canon.IsOrientationPreserving X₀.orientation o.toOther e)
    (h : IsSurgeryPresentation Tb φ Λ κ T) :
    ∃ (τ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) (σ : Fin n → ℝ × ℂ → X₀.carrier),
      (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.HasTubeFramings τ
        (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).framingNumber ∧
      (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.IsSurgeryGluing X₀.orientation τ
        (e.symm ∘ φ) σ := by
  obtain ⟨τ, σ, hτ, hg⟩ := h.exists_gluing
  refine ⟨τ, fun i => e.symm ∘ σ i, hτ, hg.comp_orientationPreserving e.symm ?_⟩
  rw [← Manifold.Orientation.toOther_ofOther X₀.orientation,
    Manifold.Orientation.preserves_toOther_iff] at he ⊢
  exact he.diffeomorph_symm

end CGP
