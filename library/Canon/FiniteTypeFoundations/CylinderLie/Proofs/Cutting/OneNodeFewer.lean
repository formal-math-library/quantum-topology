/-
A gluing of surgery on a clasper gives one on a clasper with one node fewer.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.CutEdge
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Cutting.EndPart

/-!
# One node fewer, with the map unchanged outside a compact set

The edges which close cycles are cut, then an end node is cut off: surgery on it gives the manifold
back by a map which is the identity outside a compact set and carries the rest to a clasper with
one node fewer.

## Main results

* `FiniteTypeFoundations.Cutting.exists_isTree_gluing`
* `FiniteTypeFoundations.Cutting.exists_pred_numNodes_gluing`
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

omit [T2Space N] in
/-- If surgery on a part gives the manifold back by a map which is the identity outside a compact
set, a gluing on the whole clasper gives one on the other part, carried by that map. -/
theorem exists_transport_compl_gluing {G : Canon.GraphClasper o}
    {A : Set (Fin G.numConstituents)} (hA : G.IsUnionOfComponents A)
    {τ : Fin G.numEdges × Bool → Circle × ℂ → M} {σ : Fin G.numEdges × Bool → Circle × ℂ → N}
    (hτ : G.IsSurgeryLink τ) (g : IsFramedSurgeryGluing o o' τ σ ψ)
    {σA : Fin (G.restrict hA).numEdges × Bool → Circle × ℂ → M} {χ : M → M}
    (hχ : IsFramedSurgeryGluing o o (τ ∘ G.restrictEnd A) σA χ) (hid : χ =ᶠ[cocompact M] id) :
    ∃ (U : Set M) (hf : IsOpenPush o o U χ) (hU : (G.restrict hA.compl).region ⊆ U)
      (τ' : Fin ((G.restrict hA.compl).transport hf hU).numEdges × Bool → Circle × ℂ → M)
      (σ' : Fin ((G.restrict hA.compl).transport hf hU).numEdges × Bool → Circle × ℂ → N)
      (ψ' : M → N), ((G.restrict hA.compl).transport hf hU).IsSurgeryLink τ' ∧
        IsFramedSurgeryGluing o o' τ' σ' ψ' ∧ ψ' =ᶠ[cocompact M] ψ := by
  let Fmap : (Fin (Nat.card (G.restrictEdges A)) × Bool) ⊕
      (Fin (Nat.card (G.restrictEdges Aᶜ)) × Bool) → Fin G.numEdges × Bool :=
    Sum.elim (G.restrictEnd A) (G.restrictEnd Aᶜ)
  have hF : Bijective Fmap := by
    refine ⟨restrictEnd_injective.sumElim restrictEnd_injective fun a b h =>
      attach_restrictEnd_mem hA.compl b (h ▸ attach_restrictEnd_mem hA a), fun i => ?_⟩
    by_cases hi : (G.attach i).1 ∈ A
    · obtain ⟨x, hx⟩ := exists_restrictEnd_eq hA hi
      exact ⟨.inl x, hx⟩
    · obtain ⟨x, hx⟩ := exists_restrictEnd_eq hA.compl hi
      exact ⟨.inr x, hx⟩
  have g₂ : IsFramedSurgeryGluing o o' (Sum.elim (τ ∘ G.restrictEnd A) (τ ∘ G.restrictEnd Aᶜ))
      (σ ∘ Equiv.ofBijective Fmap hF) ψ := by
    rw [← show τ ∘ ⇑(Equiv.ofBijective Fmap hF) =
      Sum.elim (τ ∘ G.restrictEnd A) (τ ∘ G.restrictEnd Aᶜ) from
        Sum.comp_elim τ (G.restrictEnd A) (G.restrictEnd Aᶜ)]
    exact g.reindex _
  obtain ⟨φ, hφ, hφψ⟩ := hχ.exists_sublink_map g₂
  have hU : (G.restrict hA.compl).region ⊆ (⋃ x, coreCircle ((τ ∘ G.restrictEnd A) x))ᶜ :=
    fun p hp hm => by
      obtain ⟨x, hx⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (disjoint_restrict_compl hA)
        (interior_subset (((hτ.restrict hA).2 x).1 (coreCircle_subset_range _ hx))) hp
  refine ⟨_, hχ.isOpenPush, hU, _, _, φ,
    (G.restrict hA.compl).isSurgeryLink_transport hχ.isOpenPush hU (hτ.restrict hA.compl), hφ, ?_⟩
  have := g₂.link.finite
  filter_upwards [hid, (isCompact_iUnion fun c =>
    isCompact_range ((g₂.link.tube c).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).compl_mem_cocompact] with x hx hxc
  have h := hφψ x hxc
  rwa [hx] at h

/-- A gluing of surgery on a connected allowable clasper gives one on a tree with the same
nodes. -/
theorem exists_isTree_gluing {G : Canon.GraphClasper o} (hc : G.IsConnected) (ha : G.IsAllowable)
    {τ : Fin G.numEdges × Bool → Circle × ℂ → M} {σ : Fin G.numEdges × Bool → Circle × ℂ → N}
    (hτ : G.IsSurgeryLink τ) (g : IsFramedSurgeryGluing o o' τ σ ψ) :
    ∃ (T : Canon.GraphClasper o) (τ' : Fin T.numEdges × Bool → Circle × ℂ → M)
      (σ' : Fin T.numEdges × Bool → Circle × ℂ → N) (ψ' : M → N),
      T.IsTree ∧ T.IsAllowable ∧ T.numNodes = G.numNodes ∧ T.IsSurgeryLink τ' ∧
        IsFramedSurgeryGluing o o' τ' σ' ψ' ∧ ψ' =ᶠ[cocompact M] ψ := by
  classical
  induction k : G.numEdges + 1 - G.numConstituents using Nat.strong_induction_on
    generalizing G ψ with
  | _ k ih =>
    subst k
    have hle := hc.numConstituents_le
    by_cases htree : G.numEdges + 1 = G.numConstituents
    · exact ⟨G, τ, σ, ψ, ⟨hc, htree⟩, ha, rfl, hτ, g, .rfl⟩
    set r : Fin G.numConstituents := ⟨0, hc.1⟩
    obtain ⟨d, par, hpar, hinj⟩ := exists_parents hc r
    obtain ⟨e, he⟩ : ∃ e, ∀ v, (par v).1 ≠ e := by
      by_contra hcon
      push Not at hcon
      have hcard := Fintype.card_le_of_surjective (fun v => (par v).1) hcon
      simp at hcard
      have := hc.1
      omega
    obtain ⟨K, hK, hcut⟩ := exists_cutEdge_gluing G e
    obtain ⟨τ₁, σ₁, ψ₁, hτ₁, g₁, hψ₁⟩ := hcut hτ g
    have hroot : ∀ n v, d v = n → (G.cutEdge e hK).InSameComponent
        (G.cutConstituent (.inl v)) (G.cutConstituent (.inl r)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        rintro v rfl
        by_cases hv : v = r
        · subst hv; exact .refl
        obtain ⟨h1, h2⟩ := hpar ⟨v, hv⟩
        have h := adjacent_cutEdge hK e (he ⟨v, hv⟩)
        rw [h1] at h
        exact Relation.ReflTransGen.head h (ihn _ h2 _ rfl)
    have hto : ∀ x, (G.cutEdge e hK).InSameComponent x (G.cutConstituent (.inl r)) := fun x => by
      obtain ⟨b, hb⟩ := hc.inSameComponent_cutEdge hK e x
      exact (inSameComponent_symm hb).trans (hroot _ _ rfl)
    have hcon : (G.cutEdge e hK).IsConnected :=
      ⟨Nat.add_pos_right _ two_pos, fun v w => (hto v).trans (inSameComponent_symm (hto w))⟩
    have hallow : (G.cutEdge e hK).IsAllowable := by
      refine ⟨ha.ne_diskLeaf_cutEdge hK e, fun v => ?_⟩
      obtain ⟨w, -, hw⟩ := ha.2 r
      exact ⟨G.cutConstituent (.inl w), hcon.2 _ _, (G.cutKind_apply (.inl w)).trans hw⟩
    obtain ⟨T, τ', σ', ψ', h1, h2, h3, h4, h5, h6⟩ := ih
      ((G.numEdges + 1) + 1 - (G.numConstituents + 2)) (by omega)
      (G := G.cutEdge e hK) hcon hallow hτ₁ g₁ rfl
    exact ⟨T, τ', σ', ψ', h1, h2, h3.trans (numNodes_cutEdge hK e), h4, h5, h6.trans hψ₁⟩

/-- **A gluing of surgery on a connected allowable clasper with two nodes or more gives one on
such a clasper with one node fewer**, with the same map outside a compact set. -/
theorem exists_pred_numNodes_gluing {G : Canon.GraphClasper o} (hc : G.IsConnected)
    (ha : G.IsAllowable) (hn : 2 ≤ G.numNodes)
    {τ : Fin G.numEdges × Bool → Circle × ℂ → M} {σ : Fin G.numEdges × Bool → Circle × ℂ → N}
    (hτ : G.IsSurgeryLink τ) (g : IsFramedSurgeryGluing o o' τ σ ψ) :
    ∃ (T : Canon.GraphClasper o) (τ' : Fin T.numEdges × Bool → Circle × ℂ → M)
      (σ' : Fin T.numEdges × Bool → Circle × ℂ → N) (ψ' : M → N),
      T.IsConnected ∧ T.IsAllowable ∧ T.numNodes + 1 = G.numNodes ∧ T.IsSurgeryLink τ' ∧
        IsFramedSurgeryGluing o o' τ' σ' ψ' ∧ ψ' =ᶠ[cocompact M] ψ := by
  classical
  obtain ⟨T₀, τ₀, σ₀, ψ₀, htree, ha₀, hn₀, hτ₀, g₀, hψ₀⟩ := exists_isTree_gluing hc ha hτ g
  obtain ⟨v, hv, j₀, hcut, hfar, hother⟩ := htree.exists_endNode ha₀ (hn₀ ▸ hn)
  obtain ⟨K, hK, hcutg⟩ := exists_cutEdge_gluing T₀ (T₀.nodeEnd hv j₀).1
  obtain ⟨τ₁, σ₁, ψ₁, hτ₁, g₁, hψ₁⟩ := hcutg hτ₀ g₀
  set i₀ := T₀.nodeEnd hv j₀ with hi₀
  set G' := T₀.cutEdge i₀.1 hK with hG'
  obtain ⟨A, hA, hvA, hAnode, hself⟩ :
      ∃ (A : Set (Fin G'.numConstituents)) (hA : G'.IsUnionOfComponents A),
        T₀.cutConstituent (.inl v) ∈ A ∧
        (∀ x ∈ A, G'.kind x = .node → x = T₀.cutConstituent (.inl v)) ∧
        ∀ τA, (G'.restrict hA).IsSurgeryLink τA →
          ∃ σA χ, IsFramedSurgeryGluing o o τA σA χ ∧ χ =ᶠ[cocompact M] id :=
    exists_endPart_gluing hK ha₀ hv hcut hfar hother
  obtain ⟨σA, χ, hχ, hid⟩ := hself _ (hτ₁.restrict hA)
  obtain ⟨U, hf, hU, τ', σ', ψ', hτ', g', hψ'⟩ :=
    exists_transport_compl_gluing hA hτ₁ g₁ hχ hid
  set R := G'.restrict hA.compl with hR
  -- the rest is connected, through the other end of the cut edge
  set p := T₀.cutConstituent (.inl (T₀.attach (T₀.farEnd i₀)).1) with hp
  have hvp : ∀ x, x ∉ A → G'.InSameComponent p x := fun x hx => by
    obtain ⟨b, hb⟩ := htree.1.inSameComponent_cutEdge hK i₀.1 x
    rcases Bool.eq_or_eq_not b i₀.2 with rfl | rfl
    · rw [Prod.mk.eta, hi₀, attach_nodeEnd] at hb
      exact absurd ((hA.mem_iff hb).1 hvA) hx
    · exact hb
  have hpA : p ∉ A := fun h => hfar (Sum.inl_injective
    (T₀.cutConstituent.injective (hAnode p h ((T₀.cutKind_apply _).trans hcut))))
  let q : Fin R.numConstituents := (G'.restrictConstituent Aᶜ).symm ⟨p, hpA⟩
  have hcon : R.IsConnected := by
    refine ⟨Fin.pos q, fun a b => hA.compl.inSameComponent_restrict ?_⟩
    exact (inSameComponent_symm (hvp _ (G'.restrictConstituent Aᶜ a).2)).trans
      (hvp _ (G'.restrictConstituent Aᶜ b).2)
  have hallow : R.IsAllowable :=
    ⟨fun a => ha₀.ne_diskLeaf_cutEdge hK i₀.1 _, fun a => ⟨q, hcon.2 a q, by
      show G'.kind (G'.restrictConstituent Aᶜ ((G'.restrictConstituent Aᶜ).symm ⟨p, hpA⟩)) = _
      rw [Equiv.apply_symm_apply]
      exact (T₀.cutKind_apply _).trans hcut⟩⟩
  refine ⟨R.transport hf hU, τ', σ', ψ', R.isConnected_transport hf hU hcon,
    R.isAllowable_transport hf hU hallow, ?_, hτ', g', hψ'.trans (hψ₁.trans hψ₀)⟩
  show R.numNodes + 1 = G.numNodes
  rw [← hn₀, ← numNodes_cutEdge hK i₀.1]
  let P : Set (Fin G'.numConstituents) := {x | G'.kind x = .node}
  have hv' : T₀.cutConstituent (.inl v) ∈ P := (T₀.cutKind_apply (.inl v)).trans hv
  have hPd : P \ {T₀.cutConstituent (.inl v)} = P ∩ Aᶜ := by
    ext x
    exact ⟨fun h => ⟨h.1, fun hx => h.2 (hAnode x hx h.1)⟩,
      fun h => ⟨h.1, fun hx => h.2 (by rw [show x = _ from hx]; exact hvA)⟩⟩
  have hcard : R.numNodes = (P ∩ Aᶜ).ncard := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr ((Equiv.subtypeEquiv (G'.restrictConstituent Aᶜ)
      (p := fun a => R.kind a = .node)
      (q := fun x : (Aᶜ : Set _) => G'.kind x.1 = .node) fun _ => Iff.rfl).trans
      { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  rw [hcard, ← hPd]
  exact (Set.ncard_sdiff_singleton_add_one hv' P.toFinite).trans (Nat.card_coe_set_eq P).symm

end FiniteTypeFoundations.Cutting

end
