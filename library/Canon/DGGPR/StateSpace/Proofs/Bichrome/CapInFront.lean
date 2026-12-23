import Canon.DGGPR.StateSpace.Proofs.Linking.Windows
import Canon.Lemmas.Bordism.CylinderEnds
import Canon.Lemmas.Bordism.CylinderUnitLeft
import Canon.Lemmas.Bordism.SignatureCollarShrink
import Canon.Lemmas.LinearAlgebra.MaslovVanishing

/-!
# Gluing a cap in front

A decorated cobordism from a surface without marked points, glued to the cap of a site, is the same
bordism with one arch more, which stands on the incoming end in a low part of the collar.

## Main definitions

* `DGGPR.inWindow`: the window of the incoming collar over the plane of a site.

## Main results

* `DGGPR.exists_isGluing_cap`: the gluing, on the same bordism.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold DGGPR.Finger
open CGP (cylinderPoint)

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} {S T : DecoratedSurface C} (σ : Site S)

/-- The window of the incoming collar, cut down to the height `ε`, over the plane of a site. -/
def inWindow (W : BordismB S.surface T.surface) (ε : ℝ) (p : E3) : W.carrier :=
  shrunkCollar W.inCollar ε (halfLineMk (1 - p 2), σ.plane (planePart p))

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Gluing a cap in front**, on the same bordism. -/
theorem exists_isGluing_cap (hS : S.marks = ∅) (N : DecoratedCobordism S T) {ε : ℝ} (hε : 0 < ε)
    (hN : ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, halfLineCoord p.1 < ε →
      N.toBordismB.inCollar p ∉ N.graph.support) :
    ∃ X : CobordismGraph (S := σ.surface) (S' := T) N.toBordismB,
      X.figure = N.graph.figure ⊔
        (archBand (inWindow σ N.toBordismB ε) σ.spot.colour {b | b ^ 2 < 1 / 2}, ∅) ∧
      σ.cap.IsGluing N ⟨N.toBordismB, X, N.weight⟩ := by
  obtain ⟨X', hX'⟩ := DecoratedCobordism.exists_isGluing σ.cap N
  obtain ⟨k₁, k₂, hk, hks, hk1, hk2, bil, hbil, hw⟩ := hX'
  set W := N.toBordismB with hW
  set c := (W.shrinkInCollar hε).inCollar with hc
  have hcW : c = shrunkCollar W.inCollar ε := rfl
  have hci : Function.Injective c := (W.shrinkInCollar hε).injective_inCollar
  obtain ⟨Φ, hmono, hΦ0, hΦR⟩ := exists_diffeomorph_shift_eq_id one_pos
  have hβ := isCylinderReparam_reparam
  have hsame : ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × S.surface.carrier, p.1.1 0 < δ →
      (W.shrinkInCollar hε).inCollar p = W.inCollar p :=
    ⟨ε / 4, by linarith, fun p hp => shrunkCollar_of_lt hε hp⟩
  have hj := ((isGluing_cylinder_left (W.shrinkInCollar hε) (BordismB.cylinder S.surface)
    (BordismB.cylinderDiffeomorph S.surface) (fun _ => rfl) (fun _ => rfl) hβ Φ hmono hΦ0
    fun t ht => hΦR t (by linarith)).of_equiv_source (W₁' := BordismB.cylinder S.surface)
      (W₂' := W) (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _)
      ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩ (Diffeomorph.refl _ _ _)
      (Manifold.Orientation.Preserves.id _) hsame ⟨1, one_pos, fun _ _ => rfl⟩).of_equiv_target
      (X' := W) (Diffeomorph.refl _ _ _) (Manifold.Orientation.Preserves.id _) hsame
      ⟨1, one_pos, fun _ _ => rfl⟩
  set jC : (BordismB.cylinder S.surface).carrier → W.carrier := fun w =>
    c (halfLineMk (reparam (BordismB.cylinderDiffeomorph S.surface w).1),
      (BordismB.cylinderDiffeomorph S.surface w).2) with hjC
  set jW : W.carrier → W.carrier := collarTwist c Φ with hjW
  replace hj : BordismB.IsGluing (BordismB.cylinder S.surface) W W jC jW := hj
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := hk.exists_isBordismEquiv hj
  obtain ⟨hTs, hT1, hT2⟩ :=
    DecoratedCobordism.joined_graph_map hk X'.graph hks hk1 hk2 ψ hψ hψ₁ hψ₂
  set X := X'.graph.map ψ hψ
  have hweight : X'.weight = N.weight := by
    obtain ⟨bil', hbil', hL⟩ := S.isLagrangian
    have e : bil = bil' := hbil.eq (k := 1) hbil'
    subst e
    refine hw.trans ?_
    show 0 + N.weight - bil.maslovIndexB ((BordismB.cylinder S.surface).pushLagrangian
      S.lagrangian) _ _ = N.weight
    rw [show (BordismB.cylinder S.surface).pushLagrangian S.lagrangian = S.lagrangian from
      map_comap_map_inEnd_cylinder S.surface S.lagrangian,
      LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem bil hL.1 fun _ hx _ _ _ => hx,
      zero_add, sub_zero]
  refine ⟨X, ?_, jC, jW, hj, hTs, hT1, hT2, bil, hbil, hweight ▸ hw⟩
  have hcap : (σ.capGraph.figure.map jC).1 =
      archBand (inWindow σ W ε) σ.spot.colour {b | b ^ 2 < 1 / 2} := by
    show _ '' σ.capGraph.figure.1 = _
    rw [σ.figure_capGraph, hS, show ribbonsOver (fun q => cylinderPoint S.surface q.1 q.2)
      (∅ : Set (MarkedPoint C S.surface)) (Ioo 0 1) = ∅ from biUnion_empty _, empty_union]
    refine image_archBand _ (fun b hb => σ.mdifferentiableAt_capWindow
      (capHeight_mem_Ioo (arch_height_mem_Ioo hb))) (fun b hb => ?_) fun b hb => ?_
    · refine (hj.isLocalDiffeomorphAt_left _ fun h0 => ?_).mdifferentiableAt (by simp)
      obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 h0
      exact DecoratedCobordism.cylinderPoint_ne (capHeight_mem_Ioo (arch_height_mem_Ioo hb))
        (Or.inr rfl) _ y ((CGP.cylinder_outEnd_eq S.surface y).symm.trans hy.symm)
    · filter_upwards [isOpen_slab.mem_nhds (show arch b ∈ slab from arch_height_mem_Ioo hb)]
        with p hp
      have h := Ioo_subset_Icc_self (capHeight_mem_Ioo (u := p 2) hp)
      show jC (cylinderPoint S.surface (capHeight (p 2)) (σ.plane (planePart p))) = _
      rw [hjC]
      simp only [CGP.cylinderDiffeomorph_cylinderPoint, projIcc_of_mem _ h, reparam_capHeight]
      rfl
  have hfar : ∀ w ∈ N.graph.support, w ∉ range c := by
    rintro _ hw ⟨p, rfl⟩
    exact hN _ (halfLineCoord_halfLineMap_shrink_lt hε p.1) hw
  have hrest : N.graph.figure.map jW = N.graph.figure := by
    refine FieldTheoryResults.DGGPR.map_eq_self_of_eq_off
      (isClosed_image_halfLineCoord_le
        (W.shrinkInCollar hε).isLocalDiffeomorph_inCollar.contMDiff.continuous 3)
      (fun w hw => collarTwist_of_notMem_image hci (fun t ht => hΦR t (by linarith)) hw)
      (fun z hz ⟨p, _, hp⟩ => hfar _ (N.graph.fst_mem_of_mem_figure hz).1 ⟨p, hp⟩)
      fun z hz => disjoint_left.2 fun w hw ⟨p, _, hp⟩ => hfar w ?_ ⟨p, hp⟩
    refine Or.inl (Or.inl ?_)
    rw [N.graph.iUnion_chart_image_support_eq]
    exact Or.inr (mem_iUnion₂.2 ⟨z, hz, hw⟩)
  have hseam : {z ∈ X.figure.1 | z.1 ∉ range (jC ∘ (BordismB.cylinder S.surface).outEnd)} =
      X.figure.1 := sep_eq_self_iff_mem_true.2 fun z hz hs => by
    obtain ⟨_, ⟨m, hm, -⟩, -⟩ := DecoratedCobordism.fst_mem_of_mem_range_seam hj X hTs hz hs
    exact (hS ▸ hm : m ∈ (∅ : Set _))
  refine Prod.ext (hseam.symm.trans (hT1.trans ?_)) (hT2.trans ?_)
  · rw [hrest]
    exact (congrArg (· ∪ N.graph.figure.1) hcap).trans (union_comm _ _)
  · rw [hrest]
    refine (congrArg (· ∪ N.graph.figure.2) (?_ : _ = ∅)).trans (union_comm _ _)
    show _ '' σ.capGraph.figure.2 = _
    rw [σ.figure_capGraph_snd]
    exact image_empty _

end DGGPR

end
