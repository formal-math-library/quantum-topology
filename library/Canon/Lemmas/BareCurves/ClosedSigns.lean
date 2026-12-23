/-
The product of the signs of the closed components of a surface.
-/
import Canon.Lemmas.BareCurves.Nodes
import Canon.Lemmas.OpenClosedTFT.Boundary.SurfaceEuler
import Canon.Lemmas.SingularHomology.EulerParts

/-!
# The signs of closed components

A closed component of genus `g` has the sign `(-1) ^ (g - 1)`.  The product of these signs depends
on the Euler characteristic of the union of the closed components only.

## Main results

* `BareCurves.finprod_closedSign`: the product of the signs.
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **The product of the signs of closed components** is `(-1) ^ (χ / 2)`, where `χ` is the Euler
characteristic of their union. -/
theorem finprod_closedSign (S : Type) [TopologicalSpace S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] :
    ∏ᶠ c : ConnectedComponents S, closedSign (Quotient.out c) =
      (-1) ^ (eulerCharacteristic
        {p : S | Disjoint (connectedComponent p) ((𝓡∂ 2).boundary S)} / 2) := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have : Finite (ConnectedComponents S) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents S)
  let W (c : ConnectedComponents S) : Set S := connectedComponent (Quotient.out c)
  let s : Finset (ConnectedComponents S) := {c | ¬ (W c ∩ (𝓡∂ 2).boundary S).Nonempty}
  have hs (c) : c ∈ s ↔ Disjoint (W c) ((𝓡∂ 2).boundary S) := by
    rw [Finset.mem_filter_univ, disjoint_iff_inter_eq_empty, not_nonempty_iff_eq_empty]
  have hW (c) : ConnectedComponents.mk ⁻¹' {c} = W c :=
    (congrArg (fun c => ConnectedComponents.mk ⁻¹' {c}) (Quotient.out_eq c).symm).trans
      connectedComponents_preimage_singleton
  have h1 (c) (hc : c ∈ s) : ∃ g : ℤ, eulerCharacteristic (W c) = 2 * g := by
    obtain ⟨g, hg⟩ := OpenClosedTFT.exists_genus_component (BorderedRiemannSurface.orientation S) c
    have : IsEmpty {k : ConnectedComponents ((𝓡∂ 2).boundary S) //
        (continuous_subtype_val : Continuous (Subtype.val : (𝓡∂ 2).boundary S → S)
          ).connectedComponentsMap k = c} := ⟨fun ⟨k, hk⟩ => by
      obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe k
      exact disjoint_left.1 ((hs c).1 hc) ((hW c).subset hk) b.2⟩
    rw [hW, Nat.card_of_isEmpty, Nat.cast_zero, sub_zero] at hg
    exact ⟨1 - g, hg.trans (by ring)⟩
  choose! g hg using h1
  have h2 : ⋃ c ∈ s, W c = {p : S | Disjoint (connectedComponent p) ((𝓡∂ 2).boundary S)} := by
    ext p
    refine ⟨fun hp => ?_, fun hp => mem_iUnion₂.2 ⟨ConnectedComponents.mk p, ?_, ?_⟩⟩
    · obtain ⟨c, hc, hp⟩ := mem_iUnion₂.1 hp
      rw [mem_ofPred, ← connectedComponent_eq hp]
      exact (hs c).1 hc
    · rw [hs, ← hW, connectedComponents_preimage_singleton]
      exact hp
    · rw [← hW]
      rfl
  have h3 (c) : ∃ N, IsHomologyFinite (W c) N := by
    let U : TopologicalSpace.Opens S := ⟨W c, isOpen_connectedComponent⟩
    have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    exact exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) U
  choose N hN using h3
  obtain ⟨-, -, -, h4⟩ := exists_isHomologyFinite_of_parts W (fun c => isOpen_connectedComponent)
    (fun c c' h => by
      rw [Function.onFun, ← hW, ← hW]
      exact disjoint_left.2 fun x hx hx' => h (hx.symm.trans hx')) s fun c _ =>
    (hN c).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c))
  rw [h2, Finset.sum_congr rfl hg, ← Finset.mul_sum] at h4
  have h5 (t : Finset (ConnectedComponents S)) : (-1 : ℤˣ) ^ ∑ c ∈ t, g c = ∏ c ∈ t, (-1) ^ g c :=
    (congrArg (zpowersHom ℤˣ (-1)) (ofAdd_sum t g)).trans (map_prod (zpowersHom ℤˣ (-1)) _ t)
  rw [h4, Int.mul_ediv_cancel_left _ two_ne_zero, finprod_eq_prod_of_fintype, h5,
    ← Finset.prod_subset (Finset.subset_univ s)]
  · refine Finset.prod_congr rfl fun c hc => (if_neg ((Finset.mem_filter_univ c).1 hc)).trans ?_
    rw [show connectedComponent (Quotient.out c) = W c from rfl, hg c hc,
      Int.mul_ediv_cancel_left _ two_ne_zero]
  · exact fun c _ hc => if_pos (not_not.1 fun h => hc ((Finset.mem_filter_univ c).2 h))

end BareCurves
