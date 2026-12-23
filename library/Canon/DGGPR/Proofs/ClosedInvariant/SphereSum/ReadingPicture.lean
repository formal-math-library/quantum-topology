/-
Readings of drawn graphs as pictures.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PicturedAlong
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfDescent
import Canon.Lyubashenko.Proofs.Bichrome.GraphValue
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow

/-!
# Readings of drawn graphs

A graph in space that is carried onto a drawing by the map of a surgery pictures the graph of the
drawing along that map.  Off finitely many colours, a graph that shows a straight row with an end
in the ideal is admissible with one red colour.

## Main results

* `DGGPR.SphereSum.exists_reading_of_notMem`, `DGGPR.SphereSum.exists_reading_isPicturedAlong`
* `DGGPR.SphereSum.exists_finite_forall_isAdmissibleGraph`
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory
open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph SpatialFramedLink
  SphereThree toSphereThree TangleEnd)
open Canon.Skein (RibbonPicture)
open Canon.Skein (IsStraightRow)
open RibbonSkein.OtherBridge (IsPictureOf)
open Lyubashenko.Bichrome (IsAdmissibleGraph)
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- When the new cores and the pole miss the graph, a graph in space beside the link is carried
onto it, as a picture. -/
theorem exists_reading_of_notMem {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} {X : Canon.ClosedOrientedManifold 3}
    {L : SpatialFramedLink}
    {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → X.carrier}
    {σ : Fin L.numComponents → ℝ × ℂ → X.carrier}
    (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) X.carrier)
    (hg : L.toLink.IsSurgeryGluing X.orientation τ ψ σ)
    (hcore : ∀ i t, σ i (t, 0) ∉ T.1.image) (hpole : ψ SphereThree.northPole ∉ T.1.image) :
    ∃ G : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) E3,
      Disjoint L.toLink.image G.1.image ∧
      EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) G.1 T.1 ∧
      (RibbonPicture.ofGraph G.1).map (ψ ∘ toSphereThree) = RibbonPicture.ofGraph T.1 := by
  have hcov : T.1.image ⊆ (ψ ∘ toSphereThree) '' L.toLink.imageᶜ := fun y hy => by
    rcases hg.cover y with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
    · have hn : q ≠ SphereThree.northPole := fun e => hpole (e ▸ hy)
      exact ⟨Canon.ofSphereThree q, fun h => hq ⟨_, h, Canon.toSphereThree_ofSphereThree hn⟩,
        congrArg ψ (Canon.toSphereThree_ofSphereThree hn)⟩
    · exact (hcore i t hy).elim
  obtain ⟨G, hn, hGV, hc, hP⟩ := EmbeddedRibbonGraph.exists_map_ofGraph_eq
    L.toLink.isCompact_image.isClosed.isOpen_compl hg.injOn_comp_toSphereThree
    (fun z hz => hg.isLocalDiffeomorphAt_comp_toSphereThree hz) T.1 hcov
  exact ⟨⟨G, hn.trans T.2⟩, disjoint_right.2 fun z hz => hGV hz, hc, hP⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **A reading pictures the graph.**  If the new cores and the image of the point at infinity are
off the graph of a drawing, the drawing is read beside the link by a graph in space that pictures
it along the map of the surgery. -/
theorem exists_reading_isPicturedAlong {M : BordismB.ClosedOrientedManifold 3}
    {L : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → E3}
    {ψ : SphereThree → M.toOther.carrier} {σ : Fin L.numComponents → ℝ × ℂ → M.toOther.carrier}
    (hg : L.toLink.IsSurgeryGluing M.toOther.orientation τ ψ σ)
    {T : RibbonGraphB.InManifold C M.orientation}
    (Q : RibbonGraphB.InManifold.Drawing C M.orientation) (RQ : Q.diagram.Realisation)
    (hQ : Q.graph = T) (hcore : ∀ i s, σ i (s, 0) ∉ T.carrier)
    (hpole : ψ SphereThree.northPole ∉ T.carrier) :
    ∃ G : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3,
      Disjoint L.toLink.image G.1.image ∧
      EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) G.1
        (RQ.embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
          Q.diagram.not_isFree_empty).1 ∧
      IsPicturedAlong (ψ ∘ toSphereThree) G T := by
  set S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M.toOther.carrier :=
    RQ.embedded Q.diagram.colourLabelling Q.isEmbeddingOn Q.support_subset_nhd
      Q.diagram.not_isFree_empty
  have hST : IsPictureOf S T :=
    hQ ▸ RibbonSkein.OtherBridge.isPictureOf_embedded Q RQ Q.isEmbeddingOn
  obtain ⟨G, hd, hc, hP⟩ := exists_reading_of_notMem S hg
    (fun i s hm => hcore i s (hST.carrier_eq.symm ▸ hm))
    (fun hm => hpole (hST.carrier_eq.symm ▸ hm))
  refine ⟨G, hd, hc, ((isPicturedAlong_id_iff.2 hST).comp hP (fun x hx => ?_)
    (fun _ _ => mdifferentiableAt_id) fun _ _ => Filter.EventuallyEq.rfl)⟩
  exact (hg.isLocalDiffeomorphAt_comp_toSphereThree (disjoint_right.1 hd hx)).mdifferentiableAt
    (by simp)

/-- **Finitely many colours.**  A graph in space with a straight row that has an end in the ideal
uses finitely many colours; with any other colour alone red it is admissible and the row is
blue. -/
theorem exists_finite_forall_isAdmissibleGraph {I : ObjectProperty C}
    (G : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3) {s : List (TangleEnd C)}
    {p : Fin s.length → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hrow : IsStraightRow (RibbonPicture.ofGraph G.1) s p a b) (hI : ∃ x ∈ s, I x.1) :
    ∃ S : Set C, S.Finite ∧ ∀ ρ ∉ S,
      IsAdmissibleGraph (fun W => W = ρ) I G ∧ ∀ x ∈ s, x.1 ≠ ρ := by
  refine ⟨range G.1.strandColour ∪ Prod.fst '' {x | x ∈ s} ∪
    ⋃ c, Prod.fst '' {x | x ∈ (G.1.label c).bottom ++ (G.1.label c).top}, ?_, fun ρ hρ => ?_⟩
  · exact ((finite_range _).union ((List.finite_toSet s).image _)).union
      (finite_iUnion fun c => (List.finite_toSet _).image _)
  simp only [mem_union, mem_range, mem_iUnion, mem_image, mem_ofPred_eq, not_or, not_exists,
    not_and] at hρ
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hρ
  refine ⟨⟨fun c x hx => h₃ c x hx, ?_⟩, h₂⟩
  obtain ⟨x, hx, hxI⟩ := hI
  obtain ⟨j, rfl⟩ := List.get_of_mem hx
  obtain ⟨d, hd, hdz⟩ := hrow.covered j a (left_mem_Icc.2 hab)
  have hend := hrow.isEnd (left_mem_Icc.2 hab) hd hdz
  obtain ⟨e, u, -, r, -, rfl⟩ := hd
  refine ⟨e, h₁ e, ?_⟩
  have hc : G.1.strandColour e = (s.get j).1 := hend.1
  exact hc.symm ▸ hxI

end DGGPR.SphereSum

end
