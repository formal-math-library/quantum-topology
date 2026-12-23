/-
A stage in the gluing of two surfaces that presents a stable surface is the last one.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Contraction

/-!
# The stage of a stable surface is the last one

If a stage in the gluing of two surfaces presents a stable surface, then it has no disc that can be
contracted.

## Main results

* `Presents.not_contracts`: no disc of the stage can be contracted.
-/

open Function Set Topology

noncomputable section

namespace ComplementaryLemmas.GluingStage

variable {Λ : Type*} {α β γ : OpenClosedBoundary Λ} {S : BorderedNodalSurface α β}
  {T : BorderedNodalSurface β γ} {G : GluingStage S T}

/-- A circle with a node to another circle has not just the two branches of one node. -/
theorem Listing.notMem_loops (L : Listing G) {q r : (Fin S.holes ⊕ Fin T.holes) × Circle}
    (h : s(q, r) ∈ G.node) (hne : r.1 ≠ q.1) : q.1 ∉ G.loops := by
  rintro ⟨-, a, b, hab, hs⟩
  have hq : q ∈ s(a, b) := by
    have : q ∈ G.special q.1 := mem_special_of_mem_node h (Sym2.mem_mk_left q r)
    rw [hs] at this
    exact Sym2.mem_iff.2 this
  have hr : r ∈ G.special q.1 := by
    have := L.node_eq_of_mem h hab (Sym2.mem_mk_left q r) hq ▸ Sym2.mem_mk_right q r
    rw [hs]
    exact Sym2.mem_iff.1 this
  exact hne hr.1

/-- **The stage of a stable surface is the last one.** -/
theorem Presents.not_contracts (L : Listing G) {U : BorderedNodalSurface α γ} (hU : G.Presents U)
    (H : GluingStage S T) : ¬ G.Contracts H := by
  rintro ⟨q, r, hqr, hne, hd, h2, -⟩
  obtain ⟨e, σ, -, he, hr, hc, hc', hnode, hin, hout, -⟩ := hU
  have hq := L.notMem_contracted_of_mem_node hqr (Sym2.mem_mk_left q r)
  have hql := L.notMem_loops hqr hne
  have hrl := L.notMem_loops (Sym2.eq_swap ▸ hqr) hne.symm
  have hcl : IsClosed (range e) := isClosed_of_range_eq hr
  have hinj : ∀ i ∉ G.contracted, σ i = σ q.1 → i = q.1 := fun i hi h =>
    injective_centre ((hc i hi).1.symm.trans (h ▸ (hc q.1 hq).1))
  obtain ⟨k, hk⟩ : Sym2.map (fun p => (σ p.1, p.2)) s(q, r) ∈
      range fun k => s((U.node k).1, (U.node k).2) := by
    rw [hnode]
    refine ⟨_, ⟨hqr, fun p hp => ?_⟩, rfl⟩
    rcases Sym2.mem_iff.1 hp with rfl | rfl
    exacts [hql, hrl]
  have hk1 : (U.node k).1.1 = σ q.1 ∨ (U.node k).2.1 = σ q.1 :=
    (Sym2.eq_iff.1 hk).imp (fun h => congrArg Prod.fst h.1) fun h => congrArg Prod.fst h.2
  have hfin : (G.special q.1).Finite :=
    (finite_range L.point).subset fun p hp => ((L.mem_special_iff _ _).1 hp).2
  have h3 := three_le_ncard_special U (i := σ q.1) ?_ (fun j hj => ?_) k hk1
  · refine absurd h3 (not_le.2 (lt_of_le_of_lt ?_ (Nat.lt_succ_of_le
      (Nat.cast_le.1 (hfin.cast_ncard_eq.trans_le h2)))))
    refine (ncard_le_ncard (t := (fun p => (σ p.1, p.2)) '' G.special q.1) ?_
      (hfin.image _)).trans (ncard_image_le hfin)
    rintro p ⟨hp, hp'⟩
    have key : ∀ x, x ∈ G.special x.1 → p = (σ x.1, x.2) →
        p ∈ (fun p => (σ p.1, p.2)) '' G.special q.1 := by
      rintro x hx rfl
      obtain ⟨-, u, hu⟩ := (L.mem_special_iff _ _).1 hx
      exact ⟨x, hinj _ (hu ▸ L.notMem_contracted u) hp ▸ hx, rfl⟩
    rcases (mem_range_specialPoints U p).1 hp' with ⟨a, rfl⟩ | ⟨b, rfl⟩ | ⟨l, hl⟩
    · exact key _ ⟨rfl, .inl ⟨a, rfl⟩⟩ (congrFun hin a)
    · exact key _ ⟨rfl, .inr (.inl ⟨b, rfl⟩)⟩ (congrFun hout b)
    · obtain ⟨z, hz, hz'⟩ : s((U.node l).1, (U.node l).2) ∈
          Sym2.map (fun p => (σ p.1, p.2)) '' {z ∈ G.node | ∀ p ∈ z, p.1 ∉ G.loops} :=
        hnode ▸ ⟨l, rfl⟩
      have : p ∈ Sym2.map (fun p => (σ p.1, p.2)) z := hz' ▸ Sym2.mem_iff.2 hl
      obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 this
      exact key x ⟨rfl, .inr (.inr ⟨z, hz.1, hx⟩)⟩ rfl
  · rw [← hasGenus_image he hcl, (hc _ hq).1]
    exact hd.1
  · rw [← apply_mem_connectedComponent he hcl, (hc _ hq).1] at hj
    by_cases hj' : j ∈ σ '' G.contractedᶜ
    · obtain ⟨i, hi, rfl⟩ := hj'
      rw [(hc i hi).1] at hj
      exact congrArg σ (hd.2 i hj)
    · obtain ⟨i, hi, h⟩ := hc' j hj'
      exact absurd (hd.2 i ((connectedComponent_eq hj).trans (connectedComponent_eq h).symm ▸
        mem_connectedComponent) ▸ hi) hql

end ComplementaryLemmas.GluingStage
