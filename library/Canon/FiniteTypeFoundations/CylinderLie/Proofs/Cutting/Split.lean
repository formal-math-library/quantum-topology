/-
A gluing of surgery on a clasper with k nodes gives one on k claspers with one node.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.PieceLink
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.ProperFamilies
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.TameTree

/-!
# One clasper for each node, with the map unchanged outside a compact set

A gluing of surgery on a connected allowable clasper gives one on a family of claspers, one at
each node and with three edges, which agrees with it outside a compact set, and surgery on every
proper subfamily gives the manifold back by a map which is the identity outside a compact set.

## Main results

* `FiniteTypeFoundations.Cutting.exists_splitPiece_gluing`: for the pieces of a given cut.
* `FiniteTypeFoundations.Cutting.exists_split_gluing`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.Cutting

open Canon Canon.Clasper Canon.GraphClasper
open Canon.UnknotTube (V)

variable {M N : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace V N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {o : ManifoldOrientation (𝓡 3) M} {o' : ManifoldOrientation (𝓡 3) N} {ψ : M → N}

/-- **A gluing of surgery on a clasper gives one on its pieces**, one at each node, with the same
map outside a compact set; every proper subfamily of the pieces changes nothing. -/
theorem exists_splitPiece_gluing {K : Bool → V → V} {τm σm : Bool → Circle × ℂ → V} {φ : V → V}
    {B : Set V} (hsplit : IsEdgeSplit K τm σm φ B) {G : Canon.GraphClasper o} (hc : G.IsConnected)
    (ha : G.IsAllowable) {n : ℕ} (ν : Fin n ≃ {v // G.kind v = .node})
    {τ : Fin G.numEdges × Bool → Circle × ℂ → M} {σ : Fin G.numEdges × Bool → Circle × ℂ → N}
    (hτ : G.IsSurgeryLink τ) (g : IsFramedSurgeryGluing o o' τ σ ψ) :
    let P : Fin n → Canon.GraphClasper o := fun a =>
      G.splitPiece hsplit.isEdgeCut (ν a).2 _ (ha.isPieceKind_leaf _)
    ∃ ρ : ∀ i, Fin (P i).numEdges × Bool → Circle × ℂ → M,
      (∀ i, (P i).IsConnected ∧ (P i).IsAllowable ∧ (P i).numNodes = 1 ∧ (P i).numEdges = 3 ∧
        (P i).IsSurgeryLink (ρ i)) ∧
      (Pairwise fun i j => Disjoint (P i).region (P j).region) ∧
      (∃ σ' ψ', IsFramedSurgeryGluing o o' (fun c : Σ i, Fin (P i).numEdges × Bool => ρ c.1 c.2)
        σ' ψ' ∧ ψ' =ᶠ[cocompact M] ψ) ∧
      ∀ T : Finset (Fin n), T ≠ Finset.univ → ∃ σ' χ, IsFramedSurgeryGluing o o
        (fun c : Σ i : T, Fin (P i).numEdges × Bool => ρ c.1 c.2) σ' χ ∧
          χ =ᶠ[cocompact M] id := by
  classical
  intro P
  set hK := hsplit.isEdgeCut
  obtain ⟨R, σ₁, ψ₁, hlink, hg, hψ⟩ := exists_pieceLink_gluing hsplit ha hτ g
  let E : (Σ _ : Fin n, Fin 3 × Bool) ≃ ({v // G.kind v = .node} × Fin 3) × Bool :=
    { toFun := fun c => ((ν c.1, c.2.1), c.2.2)
      invFun := fun x => ⟨ν.symm x.1.1, (x.1.2, x.2)⟩
      left_inv := fun ⟨_, _, _⟩ => by simp
      right_inv := fun _ => by simp }
  refine ⟨fun a x => R ((ν a, x.1), x.2),
    fun a => ⟨(splitPiece_isTree hK _ _).1, splitPiece_isAllowable hK _ _ fun _ => rfl,
      splitPiece_numNodes hK _ _, rfl, hlink (ν a)⟩,
    fun a b hab => disjoint_splitPiece hK _ _ (ν b).2
      (fun h => hab (ν.injective (Subtype.ext h))) _ fun _ _ _ => ⟨rfl, rfl⟩,
    ⟨σ₁ ∘ E, ψ₁, hg.reindex E, hψ⟩,
    exists_self_gluing_of_split (fun a => hlink (ν a)) (hg.reindex E).link fun T hT hne => ?_⟩
  obtain ⟨v, ⟨a, haT, rfl⟩, k, hk, hadm, hsub, hdis⟩ := exists_diskLeafPiece hK hc ha
    (S := ν '' T) (Set.Nonempty.image _ hne) fun h => hT (Finset.eq_univ_iff_forall.2 fun b =>
      (ν.injective.mem_set_image).1 (h ▸ mem_univ (ν b)))
  refine ⟨a, haT, G.splitPiece hK (ν a).2 k hk, Equiv.refl _,
    exists_isTamingMap_of_isAdmissible (splitPiece_isTree hK _ _) hadm,
    ⟨(hlink (ν a)).1, fun x => ?_⟩, fun b hb hba => hdis _ ⟨b, hb, rfl⟩ (ν.injective.ne hba)⟩
  obtain ⟨hr, hcore, hplane⟩ := (hlink (ν a)).2 x
  exact ⟨hr.trans (interior_mono hsub), hcore.trans (halfEdgeImage_congr hK _ _ hk x hairpin),
    fun z t ht => halfEdgeImage_congr hK _ _ hk x framingPlane ▸ hplane z t ht⟩

/-- **A gluing of surgery on a clasper gives one on claspers with one node each**, with the same
map outside a compact set; every proper subfamily of these changes nothing. -/
theorem exists_split_gluing {G : Canon.GraphClasper o} (hc : G.IsConnected) (ha : G.IsAllowable)
    {τ : Fin G.numEdges × Bool → Circle × ℂ → M} {σ : Fin G.numEdges × Bool → Circle × ℂ → N}
    (hτ : G.IsSurgeryLink τ) (g : IsFramedSurgeryGluing o o' τ σ ψ) :
    ∃ (P : Fin G.numNodes → Canon.GraphClasper o)
      (ρ : ∀ i, Fin (P i).numEdges × Bool → Circle × ℂ → M),
      (∀ i, (P i).IsConnected ∧ (P i).IsAllowable ∧ (P i).numNodes = 1 ∧ (P i).numEdges = 3 ∧
        (P i).IsSurgeryLink (ρ i)) ∧
      (Pairwise fun i j => Disjoint (P i).region (P j).region) ∧
      (∃ σ' ψ', IsFramedSurgeryGluing o o' (fun c : Σ i, Fin (P i).numEdges × Bool => ρ c.1 c.2)
        σ' ψ' ∧ ψ' =ᶠ[cocompact M] ψ) ∧
      ∀ T : Finset (Fin G.numNodes), T ≠ Finset.univ → ∃ σ' χ, IsFramedSurgeryGluing o o
        (fun c : Σ i : T, Fin (P i).numEdges × Bool => ρ c.1 c.2) σ' χ ∧
          χ =ᶠ[cocompact M] id := by
  obtain ⟨K, τm, σm, φ, B, hsplit⟩ := exists_isEdgeSplit
  exact ⟨_, exists_splitPiece_gluing hsplit hc ha (Finite.equivFin _).symm hτ g⟩

end FiniteTypeFoundations.Cutting

end
