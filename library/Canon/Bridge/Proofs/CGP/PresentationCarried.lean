/-
The rest of a presentation, labelled in any colours, carried onto a drawing of the presented graph.
-/
import Canon.Bridge.Proofs.CGP.DrawingEmbedding
import Canon.Bridge.Proofs.CGP.Graph.Figure
import Canon.Bridge.Proofs.CGP.GraphCompose
import Canon.Bridge.Proofs.CGP.PresentationDrawing

/-!
# The rest of a presentation carried onto a drawing

Let colours go to other colours, and let coupons get labels that depend only on the colours and
directions of their legs and on their arrows. The rest of a presentation, embedded in space with
these labels, is carried by the surgery map onto the embedded graph of any drawing of the presented
graph, in any diffeomorphic copy of the manifold.

## Main results

* `RibbonGraphB.isEmbeddingOn_ofCoords3`: the coordinates of space embed it.
* `CGP.IsSurgeryPresentation.isCarriedBy_embedded`: the surgery map carries the rest.
-/

open CategoryTheory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace RibbonGraphB

/-- The coordinates of space embed it. -/
theorem isEmbeddingOn_ofCoords3 : IsEmbeddingOn (𝓡 3) Skein.ofCoords3 univ where
  isOpen := isOpen_univ
  smooth := Skein.ofCoords3.contMDiff.contMDiffOn
  injOn := injective_ofCoords3.injOn
  immersed p _ := by
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    exact injective_ofCoords3

end RibbonGraphB

namespace CGP

open Metric

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {T : RibbonGraphB.InManifold C o}
  {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons}
  {α : Type*} {Coupon : List (Canon.TangleEnd α) → List (Canon.TangleEnd α) → Type*}

/-- **The surgery map carries the rest of a presentation** onto the embedded graph of any drawing
of the presented graph, labelled alike, in any copy of the manifold. -/
theorem IsSurgeryPresentation.isCarriedBy_embedded [T2Space M]
    (h : IsSurgeryPresentation Tb φ Λ κ T) (R : h.rest.Realisation)
    (Q : RibbonGraphB.InManifold.Drawing C o) (hQ : Q.graph = T) (RQ : Q.diagram.Realisation)
    (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (Λ₁ : h.rest.graph.Labelling α Coupon) (Λ₂ : Q.diagram.graph.Labelling α Coupon) (F : C → α)
    (h₁ : ∀ r, Λ₁.col r = F (h.rest.colouring.ribbon r))
    (h₂ : ∀ r, Λ₂.col r = F (Q.diagram.colouring.ribbon r))
    (hlab : ∀ c c', (∀ top, (Q.diagram.graph.legs c top).map
          (fun b => (Q.diagram.colouring.ribbon b.1, Q.diagram.graph.upward b !top)) =
        (h.rest.graph.legs c' top).map
          fun b => (h.rest.colouring.ribbon b.1, h.rest.graph.upward b !top)) →
      Arrow.mk (Q.diagram.colouring.coupon c) = Arrow.mk (h.rest.colouring.coupon c') →
        Λ₂.lab c = Λ₁.lab c') :
    Canon.EmbeddedRibbonGraph.IsCarriedBy ((e.symm ∘ φ) ∘ Canon.toSphereThree)
      (R.embedded Λ₁ RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _)
        h.rest.not_isFree_empty).1
      (RQ.embedded Λ₂ (Q.isEmbeddingOn_comp e.symm) Q.support_subset_nhd
        Q.diagram.not_isFree_empty).1 := by
  set P := h.drawing
  have hchart : (φ ∘ Canon.toSphereThree) ∘ Skein.ofCoords3 = P.chart := funext fun p => by
    show φ (Canon.toSphereThree (Skein.ofCoords3 p)) = φ (sphereChart p)
    rw [sphereChart_eq_stereoInv, Knot.toSphereThree_eq_stereoInv]
  have hψ : RibbonGraphB.IsEmbeddingOn (𝓡 3)
      ((φ ∘ Canon.toSphereThree) ∘ Skein.ofCoords3) P.nhd := hchart ▸ P.isEmbeddingOn
  have hd : ∀ p ∈ h.rest.support,
      MDifferentiableAt (𝓡 3) (𝓡 3) (φ ∘ Canon.toSphereThree) (Skein.ofCoords3 p) := fun p hp => by
    obtain ⟨-, -, -, -, -, -, hsm, -⟩ := h.1
    have hat := (contMDiffAt_subtype_iff (U := L.complement)
      (x := ⟨sphereChart p, h.mem_complement_sphereChart hp⟩)).1 (hsm _)
    have he : Canon.toSphereThree (Skein.ofCoords3 p) = sphereChart p := by
      rw [sphereChart_eq_stereoInv, Knot.toSphereThree_eq_stereoInv]
    exact (ContMDiffAt.comp_of_eq hat Canon.contMDiff_toSphereThree.contMDiffAt
      he).mdifferentiableAt (by simp)
  have h1 := R.isCarriedBy_comp Λ₁
    RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _) hψ P.support_subset_nhd
    h.rest.not_isFree_empty hd
  have hfig : RibbonGraphB.Figure.image (𝓡 3) ((φ ∘ Canon.toSphereThree) ∘ Skein.ofCoords3)
      h.rest.figure = RibbonGraphB.Figure.image (𝓡 3) Q.chart Q.diagram.figure := by
    rw [hchart, ← Q.figure_graph, hQ]
    exact P.figure_graph.symm.trans (congrArg RibbonGraphB.InManifold.figure h.drawing_graph)
  have h2 := RibbonGraphB.Diagram.Realisation.isCarriedBy_of_image_eq (D' := h.rest)
    (D := Q.diagram) (o := o) (Λ' := Λ₁) (Λ := Λ₂) F h₂ h₁ hlab
    R RQ hψ P.support_subset_nhd h.rest.not_isFree_empty
    (fun p hp => hchart.symm ▸ P.preservesAt_chart p hp)
    Q.isEmbeddingOn Q.support_subset_nhd Q.diagram.not_isFree_empty Q.preservesAt_chart hfig
  have h3 := RQ.isCarriedBy_comp Λ₂ Q.isEmbeddingOn Q.support_subset_nhd
    (Q.isEmbeddingOn_comp e.symm) Q.support_subset_nhd
    Q.diagram.not_isFree_empty fun p _ => e.symm.mdifferentiable (by simp) _
  have hinj : ∀ y : M,
      Function.Injective (Canon.differential (𝓡 3) (𝓡 3) e.symm y) :=
    fun y => ((e.symm.isLocalDiffeomorph y).bijective_mfderiv (by simp)).1
  have hT : ∀ x ∈ (R.embedded Λ₁ RibbonGraphB.isEmbeddingOn_ofCoords3 (subset_univ _)
      h.rest.not_isFree_empty).1.image,
      MDifferentiableAt (𝓡 3) (𝓡 3) (φ ∘ Canon.toSphereThree) x := by
    rw [R.image_embedded]
    rintro _ ⟨p, hp, rfl⟩
    exact hd p hp
  have h12 := h1.trans_of_contMDiffOn (g := id) hT isOpen_univ (subset_univ _)
    contMDiff_id.contMDiffOn (fun y _ => ?_) h2
  · exact h12.trans_of_contMDiffOn (g := e.symm) hT isOpen_univ (subset_univ _)
      e.symm.contMDiff.contMDiffOn (fun y _ => hinj y) h3
  · show Function.Injective (mfderiv (𝓡 3) (𝓡 3) id y)
    rw [mfderiv_id]
    exact fun _ _ h => h

end CGP

end
