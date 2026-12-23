/-
Surgery along a connected clasper is surgery along the Y-graphs into which it splits.
-/
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Proofs.Beside
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Tubes

/-!
# The two definitions of surgery along a clasper

Surgery along a clasper is defined by its framed link, with two components for each edge, or by the
Y-graphs at its nodes: each edge between two nodes is cut into two edges with clasped leaves, and
the surgery is made along all the Y-graphs that are left.  The two definitions have the same
results.

Route: the split of a clasper at its edges gives one direction.  For the other one, the surgery
along the framed link has a result, and the surgery along the Y-graphs has no other.

## Main definitions

* `Checks.ClasperSplitting.IsSplit`: the Y-graphs into which a clasper splits.
* `Checks.ClasperSplitting.IsSplitSurgery`: the surgeries along these Y-graphs.

## Main results

* `Checks.ClasperSplitting.isSurgeryAlong_iff`
* `Checks.ClasperSplitting.isYkSurgery_iff_isSplitSurgery`
-/

open Set Clasper FiniteTypeFoundations FurtherTheory.SurgeryBracket
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ClasperSplitting

variable {g f : ℕ} {M N : Cobordism g f} {P : M.InteriorPiece}
  {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)} {k : ℕ}
  {S : Fin k → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
  {V : Fin k → Set P.space.carrier} {θ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → P.space.carrier}

/-- The clasper `G` **splits** into the Y-graphs `S`: these are left at its nodes when each edge
between two nodes is cut into two edges with new leaves, which are clasped so that surgery along
the framed link in the cut edge gives the edge back.  The cores of the two new leaves link once
(`FurtherTheorems.LMOFunctor.linksWith_cutLoop`). -/
def IsSplit (G : GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (S : Fin k → GraphClasper P.space.orientation (∅ : Set P.space.carrier)) : Prop :=
  ∃ (ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool)
    (twist : Fin G.numEdges → Bool)
    (χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → P.space.carrier)
    (h : IsAtlas P.space.orientation ∅ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (K : Bool → Space → Space) (τ σ : Bool → Circle × ℂ → Space) (φ : Space → Space) (B : Set Space)
    (hK : Cutting.IsEdgeSplit K τ σ φ B)
    (ha : (h.toOtherClasper ModelBridge.forthModel).IsAllowable)
    (ν : Fin k ≃ {v // (h.toOtherClasper ModelBridge.forthModel).kind v = .node}),
    S = fun i => Cutting.pieceClasper hK.isEdgeCut ha (ν i)

/-- `N` is obtained from `M` by surgery along the `k` disjoint Y-graphs into which a connected
clasper in the interior of `M` splits. -/
def IsSplitSurgery (k : ℕ) (M N : Cobordism g f) : Prop :=
  ∃ (P : M.InteriorPiece) (G : GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (S : Fin k → GraphClasper P.space.orientation (∅ : Set P.space.carrier))
    (V : Fin k → Set P.space.carrier)
    (θ : ∀ i, Fin (S i).numEdges × Bool → ℝ × ℂ → P.space.carrier),
    IsConnected G.carrier ∧ G.IsAllowable ∧ IsSplit G S ∧
      (∀ i, (S i).IsSurgeryTube (V i) (θ i)) ∧ (Pairwise fun i j => Disjoint (V i) (V j)) ∧
      M.IsSurgeryAlong P (fun x : (Σ i, Fin (S i).numEdges × Bool) => θ x.1 x.2) N

/-- If Y-graphs split the solid tori of a clasper, then surgery along these and surgery along all
the Y-graphs have the same results. -/
theorem isSurgeryAlong_iff_of_isFission {U : Set P.space.carrier}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier} (hκ : G.IsSurgeryTube U κ)
    (hS : IsFission κ S V θ) : M.IsSurgeryAlong P κ N ↔
      M.IsSurgeryAlong P (fun x : (Σ i, Fin (S i).numEdges × Bool) => θ x.1 x.2) N := by
  have : T2Space P.space.carrier :=
    have := M.isTopologicalManifold.2.1
    P.isOrientedPiece.1.isEmbedding.t2Space
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  let e : (Σ i : (Finset.univ : Finset (Fin k)), Fin (S i).numEdges × Bool) →
      Σ i, Fin (S i).numEdges × Bool := fun x => ⟨x.1, x.2⟩
  have he : Function.Bijective e :=
    ⟨fun ⟨⟨i, _⟩, x⟩ ⟨⟨j, _⟩, y⟩ h => by
      simp only [e, Sigma.mk.inj_iff] at h
      obtain ⟨rfl, h⟩ := h
      rw [eq_of_heq h], fun ⟨i, x⟩ => ⟨⟨⟨i, Finset.mem_univ i⟩, x⟩, rfl⟩⟩
  have all {N : Cobordism g f} (h : M.IsSurgeryAlong P κ N) :
      M.IsSurgeryAlong P (fun x : (Σ i, Fin (S i).numEdges × Bool) => θ x.1 x.2) N :=
    Cobordism.IsSurgeryAlong.of_bijective he (hS.all P.map P.isOrientedPiece N h)
  refine ⟨all, fun h => ?_⟩
  obtain ⟨R, hR⟩ := M.exists_isSurgeryAlong P hκ.isFramedTubes
  exact isSurgeryAlong_of_equivalent hR ((all hR).equivalent_of_isFramedTubes
    (isFramedTubes_sigma hS.isSurgeryTube hS.disjoint) h)

/-- **The two definitions agree**: surgery along the framed link of a connected clasper and surgery
along the Y-graphs into which it splits have the same results. -/
theorem isSurgeryAlong_iff (hc : IsConnected G.carrier) (ha : G.IsAllowable)
    {U : Set P.space.carrier} {κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hκ : G.IsSurgeryTube U κ)
    (hS : IsSplit G S) (hθ : ∀ i, (S i).IsSurgeryTube (V i) (θ i))
    (hV : Pairwise fun i j => Disjoint (V i) (V j)) : M.IsSurgeryAlong P κ N ↔
      M.IsSurgeryAlong P (fun x : (Σ i, Fin (S i).numEdges × Bool) => θ x.1 x.2) N := by
  obtain ⟨ends, twist, χ, h, K, τ, σ, φ, B, hK, hQ, ν, rfl⟩ := hS
  -- the solid tori of the atlas in which the edges are cut
  let κ₀ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier := fun z p =>
    χ (endConstituent (ends.symm z)) (slotRot (endSlot (ends.symm z)) (stdTube p))
  have h₀ : ∀ x t w, ‖w‖ ≤ 1 →
      κ₀ (ends x) (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) :=
    fun x t w _ => by simp only [κ₀, Equiv.symm_apply_apply]
  have hκ₀ : G.IsSurgeryTube (⋃ c, χ c '' chartDomain c) κ₀ := ⟨ends, twist, χ, h, rfl, h₀⟩
  obtain ⟨V₀, θ₀, hS⟩ := exists_isFission_pieceClasper hc ha h h₀ hK hQ ν
  exact ⟨fun hN => isSurgeryAlong_of_isSurgeryTube hS.isSurgeryTube hθ hS.disjoint hV
      ((isSurgeryAlong_iff_of_isFission hκ₀ hS).1 (hN.of_isSurgeryTube hκ hκ₀)),
    fun hN => ((isSurgeryAlong_iff_of_isFission hκ₀ hS).2
      (isSurgeryAlong_of_isSurgeryTube hθ hS.isSurgeryTube hV hS.disjoint hN)).of_isSurgeryTube
        hκ₀ hκ⟩

/-- **Surgery of degree `k` is surgery along the Y-graphs of a split clasper.** -/
theorem isYkSurgery_iff_isSplitSurgery : M.IsYkSurgery k N ↔ IsSplitSurgery k M N := by
  constructor
  · rintro ⟨P, G, hc, ha, hn, U, κ, hκ, hN⟩
    obtain ⟨ends, twist, χ, h, -, hχκ⟩ := id hκ
    obtain ⟨τ, hl, hτ⟩ := Cutting.exists_circleTubes h
    obtain ⟨K, τm, σm, φ, B, hK⟩ := Cutting.exists_isEdgeSplit
    have hQ := (Cutting.exists_toOtherClasper_gluing hc ha h hl hτ).2.1
    let ν := (finCongr (hn.symm.trans
      (h.numNodes_toOtherClasper ModelBridge.forthModel).symm)).trans (Finite.equivFin _).symm
    obtain ⟨V, θ, hS⟩ := exists_isFission_pieceClasper hc ha h hχκ hK hQ ν
    exact ⟨P, G, _, V, θ, hc, ha, ⟨ends, twist, χ, h, K, τm, σm, φ, B, hK, hQ, ν, rfl⟩,
      hS.isSurgeryTube, hS.disjoint, (isSurgeryAlong_iff_of_isFission hκ hS).1 hN⟩
  · rintro ⟨P, G, S, V, θ, hc, ha, hS, hθ, hV, hN⟩
    obtain ⟨ends, twist, χ, h, K, τ, σ, φ, B, hK, hQ, ν, -⟩ := id hS
    have : T2Space P.space.carrier :=
      have := M.isTopologicalManifold.2.1
      P.isOrientedPiece.1.isEmbedding.t2Space
    obtain ⟨U, κ, hκ, -⟩ := G.exists_isSurgeryTube_tube
    exact ⟨P, G, hc, ha, (h.numNodes_toOtherClasper ModelBridge.forthModel).symm.trans
      ((Nat.card_congr ν.symm).trans (Nat.card_fin k)), U, κ, hκ,
      (isSurgeryAlong_iff hc ha hκ hS hθ hV).2 hN⟩

end Checks.ClasperSplitting

end
