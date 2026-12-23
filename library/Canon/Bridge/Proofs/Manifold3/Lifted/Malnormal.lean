/-
Malnormal sets stay malnormal after a cut.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Deck
import Canon.Bridge.Proofs.Manifold3.Lifted.Marking

/-!
# Malnormal sets after a cut

A lifted component of a set that each lifted surface meets in a connected set leaves one component
in each lifted piece of a cut.  So if a nontrivial homeomorphism over the base preserves at most one
lifted component of the set, the same holds in each lifted piece, and it does in every universal
cover of its component.

## Main results

* `Manifold3.IsSplitting.eq_of_preserved`: malnormality in a lifted piece.
* `Canon.IsUniversalCover.exists_homeomorph`: two universal covers are homeomorphic over the base.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold MulAction
open scoped Pointwise

universe u

namespace Canon.IsUniversalCover

/-- **Two universal covers of one space are homeomorphic over it.** -/
theorem exists_homeomorph {W W' X : Type*} [TopologicalSpace W] [TopologicalSpace W']
    [TopologicalSpace X] [LocallyPathConnectedSpace W] [LocallyPathConnectedSpace W'] {p : W → X}
    {p' : W' → X} (hp : IsUniversalCover p) (hp' : IsUniversalCover p') :
    ∃ e : W ≃ₜ W', ∀ w, p' (e w) = p w := by
  have := hp.simplyConnectedSpace
  have := hp'.simplyConnectedSpace
  obtain ⟨w⟩ : Nonempty W := inferInstance
  obtain ⟨w', hw'⟩ := hp'.surjective (p w)
  obtain ⟨F, ⟨hF, hFp⟩, -⟩ := hp'.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨p, hp.isCoveringMap.continuous⟩ w w' hw'
  obtain ⟨G, ⟨hG, hGp⟩, -⟩ := hp.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨p', hp'.isCoveringMap.continuous⟩ w' w hw'.symm
  have hFp' : ∀ y, p' (F y) = p y := congrFun hFp
  have hGp' : ∀ y, p (G y) = p' y := congrFun hGp
  have h1 : ∀ y, G (F y) = y := congrFun (hp.isCoveringMap.eq_of_comp_eq (g₁ := G ∘ F) (g₂ := id)
    (G.continuous.comp F.continuous) continuous_id
    (funext fun y => (hGp' _).trans (hFp' y)) w (by simp [hF, hG]))
  have h2 : ∀ y, F (G y) = y := congrFun (hp'.isCoveringMap.eq_of_comp_eq (g₁ := F ∘ G) (g₂ := id)
    (F.continuous.comp G.continuous) continuous_id
    (funext fun y => (hFp' _).trans (hGp' y)) w' (by simp [hF, hG]))
  exact ⟨⟨⟨F, G, h1, h2⟩, F.continuous, G.continuous⟩, hFp'⟩

end Canon.IsUniversalCover

namespace Manifold3.IsSplitting

variable {X X' : Type} {W : Type u} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {q : X' → X} {p : W → X} {A B : Set X'} {C : Canon.TwoSidedCut X}
  (hq : IsSplitting q C.surface A B) (hp : Canon.IsUniversalCover p) (w₀ : W)
  (hX' : IsTopologicalManifold 3 X') (hX : IsTopologicalManifold 3 X) [CompactSpace X']
  [LocallyPathConnectedSpace W] [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  {K : Set X} (honce : ∀ u v : W, IsPreconnected
    (connectedComponentIn (p ⁻¹' C.surface) u ∩ connectedComponentIn (p ⁻¹' K) v))
  (hmal : ∀ δ : Canon.deckTransformations p, δ ≠ 1 → ∀ u v : W, p u ∈ K → p v ∈ K →
    δ • connectedComponentIn (p ⁻¹' K) u = connectedComponentIn (p ⁻¹' K) u →
    δ • connectedComponentIn (p ⁻¹' K) v = connectedComponentIn (p ⁻¹' K) v →
    connectedComponentIn (p ⁻¹' K) u = connectedComponentIn (p ⁻¹' K) v)

include hq hX honce hmal

/-- **Malnormality in a lifted piece.**  A nontrivial homeomorphism of the lifted piece of a
vertex over its component preserves at most one component over a malnormal set that each lifted
surface meets in a connected set. -/
theorem eq_of_preserved (z : LiftedCut q p)
    {π : ↥(hq.vertex hp w₀ hX' ⁻¹' {hq.vertex hp w₀ hX' z}) → ↥(connectedComponent z.1.1)}
    (hπ : Canon.IsUniversalCover π) (hπq : ∀ y, (π y : X') = y.1.1.1)
    {t : Canon.deckTransformations π} (ht : t ≠ 1)
    {a b : ↥(hq.vertex hp w₀ hX' ⁻¹' {hq.vertex hp w₀ hX' z})}
    (ha : p a.1.1.2 ∈ K) (hb : p b.1.1.2 ∈ K)
    (hta : t • connectedComponentIn {y : ↥(hq.vertex hp w₀ hX' ⁻¹' {hq.vertex hp w₀ hX' z}) |
        p y.1.1.2 ∈ K} a = connectedComponentIn {y | p y.1.1.2 ∈ K} a)
    (htb : t • connectedComponentIn {y : ↥(hq.vertex hp w₀ hX' ⁻¹' {hq.vertex hp w₀ hX' z}) |
        p y.1.1.2 ∈ K} b = connectedComponentIn {y | p y.1.1.2 ∈ K} b) :
    connectedComponentIn {y : ↥(hq.vertex hp w₀ hX' ⁻¹' {hq.vertex hp w₀ hX' z}) |
        p y.1.1.2 ∈ K} a = connectedComponentIn {y | p y.1.1.2 ∈ K} b := by
  have hloc := exists_nhds_loops_null hX
  set v := hq.vertex hp w₀ hX' z
  have hcut : ∀ (w : W) (e : Canon.Piece (p w₀) C.surface),
      IsPreconnected (connectedComponentIn (p ⁻¹' K) w ∩ hp.pieceSet w₀ e) := fun w e => by
    obtain ⟨u, hu, rfl⟩ := hp.exists_pieceAt_eq w₀ e
    rw [← C.connectedComponentIn_preimage_surface hp w₀ hu, inter_comm]
    exact honce u w
  have hreg : ∀ y : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}), y.1.1.2 ∈ C.region hp w₀ v :=
    fun y => (hq.regionHomeomorph hp w₀ hX' hloc v y).2
  have hcomp : ∀ {y : ↥(hq.vertex hp w₀ hX' ⁻¹' {v})}, p y.1.1.2 ∈ K →
      connectedComponentIn {u : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) | p u.1.1.2 ∈ K} y =
        {u | u.1.1.2 ∈ connectedComponentIn (p ⁻¹' K) y.1.1.2} := fun {y} hy => by
    refine (hq.connectedComponentIn_vertex_preimage hp w₀ hX' hloc v (p ⁻¹' K) hy).trans ?_
    rw [C.connectedComponentIn_inter_region hp w₀ hloc ⟨hy, hreg y⟩ (hcut _)]
    ext u
    exact ⟨fun h => h.1, fun h => ⟨h, hreg u⟩⟩
  obtain ⟨f, hf⟩ := hq.exists_mulEquiv_deck hp w₀ hX' z hπ hπq
  obtain ⟨g, rfl⟩ := f.surjective t
  set δ := (TorusTheorem.deckLoopEquiv hp w₀).symm g.1
  have hδ : δ ≠ 1 := fun h => ht (by
    have : g = 1 := Subtype.ext ((TorusTheorem.deckLoopEquiv hp w₀).symm.map_eq_one_iff.1 h)
    rw [this, map_one])
  have hkeep : ∀ {y : ↥(hq.vertex hp w₀ hX' ⁻¹' {v})}, p y.1.1.2 ∈ K →
      f g • connectedComponentIn {u : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) | p u.1.1.2 ∈ K} y =
        connectedComponentIn {u : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) | p u.1.1.2 ∈ K} y →
      δ • connectedComponentIn (p ⁻¹' K) y.1.1.2 = connectedComponentIn (p ⁻¹' K) y.1.1.2 :=
    fun {y} hy h => by
      have hmem := h.le (smul_mem_smul_set (mem_connectedComponentIn
        (show y ∈ {u : ↥(hq.vertex hp w₀ hX' ⁻¹' {v}) | p u.1.1.2 ∈ K} from hy)))
      rw [hcomp hy, mem_ofPred_eq, (hf g y).2] at hmem
      have hpre : (δ.1 : W → W) '' (p ⁻¹' K) = p ⁻¹' K := by
        rw [δ.1.image_eq_preimage_symm]
        ext w
        simp only [mem_preimage]
        rw [← δ.2, δ.1.apply_symm_apply]
      have himg := δ.1.image_connectedComponentIn (show y.1.1.2 ∈ p ⁻¹' K from hy)
      rw [hpre] at himg
      exact himg.trans (connectedComponentIn_eq hmem).symm
  rw [hcomp ha, hcomp hb, hmal δ hδ _ _ ha hb (hkeep ha hta) (hkeep hb htb)]

end Manifold3.IsSplitting

end
