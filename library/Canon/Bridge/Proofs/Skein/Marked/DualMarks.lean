/-
Marked points dual to given points of the boundary.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Skein.Marked.Setting
import Canon.Lemmas.Topology.CircleCuts
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Skein.MarkedCapping.ExtraMarks

/-!
# Dual marked points

Finitely many points of the boundary of a compact surface are separated by cuts on their boundary
circles; with the cuts as marked points the points are dual to the edges.

## Main statements

* `Skein.MarkedBridge.exists_isDual`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

/-- **Dual marked points exist.** -/
theorem exists_isDual {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation (𝓡∂ 2) F) {B : Set F} (hB : B.Finite)
    (hsub : B ⊆ (𝓡∂ 2).boundary F) :
    ∃ M : Finset F,
      IsDual { carrier := F, orientation := o.toOther, marked := M : Canon.MarkedSurface } B := by
  classical
  let S₀ : Canon.MarkedSurface := { carrier := F, orientation := o.toOther, marked := ∅ }
  obtain ⟨-, hcirc⟩ := (Canon.MarkedSurface.isTopologicalManifold (S := S₀)).boundary_circles
  have hb : Canon.manifoldBoundary 2 F = (𝓡∂ 2).boundary F := Canon.manifoldBoundary_eq_boundary
  rw [show Canon.manifoldBoundary 2 S₀.carrier = (𝓡∂ 2).boundary F from hb] at hcirc
  obtain ⟨M, hMf, hdisj, hmeet, huniq⟩ := Topology.exists_cuts_of_circle_components
    (X := (𝓡∂ 2).boundary F) (fun x => (hcirc x).2)
    (hB.preimage Subtype.val_injective.injOn (f := Subtype.val))
  set M' : Set F := Subtype.val '' M with hM'
  have hdiff : (𝓡∂ 2).boundary F \ M' = Subtype.val '' Mᶜ := by
    rw [image_compl_eq_range_sdiff_image Subtype.val_injective, Subtype.range_coe]
  refine ⟨(hMf.image Subtype.val).toFinset, ?_, hB, ?_, fun b hb => ?_, fun x hx hmx => ?_⟩
  · intro y hy
    obtain ⟨m, -, rfl⟩ := (hMf.image Subtype.val).mem_toFinset.1 hy
    exact m.2
  · intro b hb
    refine ⟨hsub hb, fun hbM => ?_⟩
    obtain ⟨m, hm, he⟩ := (hMf.image Subtype.val).mem_toFinset.1 hbM
    exact disjoint_left.1 hdisj (show (m : F) ∈ B from he ▸ hb) hm
  · obtain ⟨m, hm, hmb⟩ := hmeet ⟨b, hsub hb⟩ hb
    refine ⟨m, (hMf.image Subtype.val).mem_toFinset.2 ⟨m, hm, rfl⟩, ?_⟩
    change (m : F) ∈ connectedComponentIn ((𝓡∂ 2).boundary F) b
    rw [connectedComponentIn_eq_image (hsub hb)]
    exact ⟨m, hmb, rfl⟩
  · replace hx : x ∈ (𝓡∂ 2).boundary F \ M' :=
      ⟨hx.1, fun h => hx.2 ((hMf.image Subtype.val).mem_toFinset.2 h)⟩
    obtain ⟨hxb, hxM⟩ := hx
    obtain ⟨p, hp, hpx⟩ := hmx
    obtain ⟨m, hm, rfl⟩ := (hMf.image Subtype.val).mem_toFinset.1 hp
    change (m : F) ∈ connectedComponentIn ((𝓡∂ 2).boundary F) x at hpx
    rw [connectedComponentIn_eq_image hxb] at hpx
    obtain ⟨m', hm', he⟩ := hpx
    obtain rfl : m' = m := Subtype.ext he
    have hxM' : (⟨x, hxb⟩ : (𝓡∂ 2).boundary F) ∉ M := fun h => hxM ⟨_, h, rfl⟩
    obtain ⟨b, ⟨hbB, hbx⟩, hu⟩ := huniq ⟨x, hxb⟩ hxM' ⟨m', hm, hm'⟩
    have himg : connectedComponentIn ((𝓡∂ 2).boundary F \ ↑(hMf.image Subtype.val).toFinset) x =
        Subtype.val '' connectedComponentIn Mᶜ ⟨x, hxb⟩ := by
      rw [Finite.coe_toFinset, ← hM', hdiff]
      have hsub := connectedComponentIn_subset (Subtype.val '' Mᶜ) x
      refine subset_antisymm ?_
        ((isPreconnected_connectedComponentIn.image _
          continuous_subtype_val.continuousOn).subset_connectedComponentIn
            ⟨_, mem_connectedComponentIn hxM', rfl⟩
            (image_mono (connectedComponentIn_subset _ _)))
      rw [← image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))]
      refine image_mono (IsPreconnected.subset_connectedComponentIn ?_
        (mem_connectedComponentIn (F := Subtype.val '' Mᶜ) ⟨_, hxM', rfl⟩) fun y hy => ?_)
      · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
          image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))]
        exact isPreconnected_connectedComponentIn
      · obtain ⟨y', hy', h⟩ := hsub hy
        exact Subtype.ext h ▸ hy'
    refine ⟨b, ⟨hbB, himg.ge ⟨b, hbx, rfl⟩⟩, fun y ⟨hy, hyx⟩ => ?_⟩
    obtain ⟨c, hc, rfl⟩ := himg.le hyx
    rw [hu c ⟨hy, hc⟩]

end Skein.MarkedBridge
