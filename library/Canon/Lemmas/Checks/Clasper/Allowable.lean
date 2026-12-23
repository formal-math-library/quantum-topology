import Canon.Clasper.YSurgery
import Canon.Lemmas.Clasper.EdgeIncidence
import Canon.Lemmas.Clasper.PieceComponents

/-!
# Allowable claspers have no component that is a basic clasper

A basic clasper consists of two annuli joined by a band. Allowable graph claspers for the empty link
are those without such a component. `Clasper.GraphClasper.IsAllowable` asks instead that there be no
disk-leaf and that every component contain a node. For claspers without disk-leaves the two
conditions agree, however many components there are.

## Main results

* `Checks.Clasper.exists_component_eq`: a component without nodes and disk-leaves consists
  of two leaves and the edge between them.
* `Checks.Clasper.isAllowable_iff_forall_component_ne`: a graph clasper without disk-leaves
  is allowable exactly when no component of it is a basic clasper.
-/

open Set
open scoped Manifold ContDiff

namespace Checks.Clasper

open _root_.Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- A node of a graph clasper is not contained in the union of two leaves and an edge: the centre
of the node lies in no other piece. -/
theorem not_node_subset (G : GraphClasper o γ) (v : Fin G.numNodes) (l l' : Fin G.numLeaves)
    (e : Fin G.numEdges) : ¬ G.node v ⊆ G.leaf l ∪ G.leaf l' ∪ G.edge e := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  have hdom := stdPiece_subset_chartDomain (nl := G.numLeaves) (nd := G.numDiskLeaves)
    (Sum.inr (Sum.inr v)) zero_mem_stdDisc
  have hrot : ∀ (k : Fin 3) (q : ℝ × ℂ), slotRot k q = (0, 0) → q.2 = 0 := fun k q hq => by
    have h2 : slotDir k * q.2 = 0 := congrArg Prod.snd hq
    have hk : slotDir k ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_slotDir]; exact one_ne_zero)
    exact (mul_eq_zero.1 h2).resolve_left hk
  have key : ∀ c p, p ∈ chartDomain c → χ c p = χ (Sum.inr (Sum.inr v)) (0, 0) →
      c = Sum.inr (Sum.inr v) ∧ p = (0, 0) := by
    intro c p hp hcp
    rcases (h.2.2.2.2.2.2.1 _ c _ p hdom hp).1 hcp.symm with
      ⟨h1, h2⟩ | ⟨x, y, -, -, -, -, q, hq, hxq, -⟩
    · exact ⟨h1.symm, h2.symm⟩
    · have h0 := hrot _ q hxq.symm
      have h1 := hq.2.1
      rw [h0] at h1
      norm_num at h1
  intro hs
  have hmem : χ (Sum.inr (Sum.inr v)) (0, 0) ∈ G.node v := by
    rw [h.2.2.2.2.1 v]
    exact mem_image_of_mem _ zero_mem_stdDisc
  have hleaf : ∀ m : Fin G.numLeaves, χ (Sum.inr (Sum.inr v)) (0, 0) ∉ G.leaf m := by
    intro m hm
    rw [h.2.2.1 m] at hm
    obtain ⟨p, hp, hpe⟩ := hm
    exact Sum.inl_ne_inr (key _ p (stdPiece_subset_chartDomain (Sum.inl m) hp) hpe).1
  rcases hs hmem with (hm | hm) | hm
  · exact hleaf l hm
  · exact hleaf l' hm
  · have he := h.2.2.2.2.2.1 (ends.symm (e, false))
    rw [Equiv.apply_symm_apply] at he
    rw [he] at hm
    obtain ⟨_, ⟨q, hq, rfl⟩, hpe⟩ := hm
    have h0 := hrot _ q (key _ _ (slotRot_image_stdBand_subset_chartDomain _
      (mem_image_of_mem _ hq)) hpe).2
    have h1 := hq.2.1
    rw [h0] at h1
    norm_num at h1

/-- A component of a graph clasper, in a Hausdorff manifold, that contains neither a node nor a
disk-leaf is a basic clasper: it consists of two leaves and the edge between them. -/
theorem exists_component_eq [T2Space M] (G : GraphClasper o γ) {x : M} (hx : x ∈ G.carrier)
    (hn : ∀ v, ¬ G.node v ⊆ connectedComponentIn G.carrier x)
    (hd : ∀ d, ¬ G.diskLeaf d ⊆ connectedComponentIn G.carrier x) :
    ∃ l l' e, l ≠ l' ∧ connectedComponentIn G.carrier x = G.leaf l ∪ G.leaf l' ∪ G.edge e := by
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  set K := connectedComponentIn G.carrier x with hK
  have hPK : ∀ c, (Sum.elim G.leaf (Sum.elim G.diskLeaf G.node) c ∩ K).Nonempty →
      Sum.elim G.leaf (Sum.elim G.diskLeaf G.node) c ⊆ K := by
    rintro c ⟨y, hy, hyK⟩
    rw [hK, connectedComponentIn_eq hyK]
    rcases c with l | d | v
    · exact G.leaf_subset_connectedComponentIn l hy
    · exact G.diskLeaf_subset_connectedComponentIn d hy
    · exact G.node_subset_connectedComponentIn v hy
  have hEK : ∀ e, (G.edge e ∩ K).Nonempty → G.edge e ⊆ K := by
    rintro e ⟨y, hy, hyK⟩
    rw [hK, connectedComponentIn_eq hyK]
    exact G.edge_subset_connectedComponentIn e hy
  have hleaf : ∀ c, Sum.elim G.leaf (Sum.elim G.diskLeaf G.node) c ⊆ K → ∃ l, c = Sum.inl l := by
    rintro (l | d | v) hc
    · exact ⟨l, rfl⟩
    · exact absurd hc (hd d)
    · exact absurd hc (hn v)
  have hplace : ∀ (y : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3)
      (l : Fin G.numLeaves), endConstituent y = Sum.inl l → y = Sum.inl l := by
    rintro (m | d | y) l hy
    · exact congrArg _ (Sum.inl.inj hy)
    · exact absurd hy Sum.inr_ne_inl
    · exact absurd hy Sum.inr_ne_inl
  have hmeet : ∀ y, G.edge (ends y).1 ⊆ K → ∃ l, y = Sum.inl l := by
    intro y hy
    obtain ⟨z, hz, hz'⟩ := h.edge_inter_endConstituent_nonempty y
    obtain ⟨l, hl⟩ := hleaf _ (hPK _ ⟨z, hz', hy hz⟩)
    exact ⟨l, hplace y l hl⟩
  have hxK : x ∈ K := mem_connectedComponentIn hx
  obtain ⟨e, heK⟩ : ∃ e, G.edge e ⊆ K := by
    have key : ∀ c, x ∈ Sum.elim G.leaf (Sum.elim G.diskLeaf G.node) c → ∃ e, G.edge e ⊆ K := by
      intro c hc
      obtain ⟨l, rfl⟩ := hleaf c (hPK c ⟨x, hc, hxK⟩)
      obtain ⟨z, hz, hz'⟩ := h.edge_inter_endConstituent_nonempty (Sum.inl l)
      exact ⟨_, hEK _ ⟨z, hz, hPK _ ⟨x, hc, hxK⟩ hz'⟩⟩
    rcases hx with ((hx | hx) | hx) | hx <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    · exact key (Sum.inl i) hi
    · exact key (Sum.inr (Sum.inl i)) hi
    · exact key (Sum.inr (Sum.inr i)) hi
    · exact ⟨i, hEK i ⟨x, hi, hxK⟩⟩
  obtain ⟨l, hl⟩ := hmeet (ends.symm (e, false)) (by rwa [Equiv.apply_symm_apply])
  obtain ⟨l', hl'⟩ := hmeet (ends.symm (e, true)) (by rwa [Equiv.apply_symm_apply])
  have hel : ends (Sum.inl l) = (e, false) := by rw [← hl, Equiv.apply_symm_apply]
  have hel' : ends (Sum.inl l') = (e, true) := by rw [← hl', Equiv.apply_symm_apply]
  have hend : ∀ y, (ends y).1 = e → y = Sum.inl l ∨ y = Sum.inl l' := by
    intro y hy
    cases hb : (ends y).2
    · exact Or.inl (ends.injective (by rw [hel]; exact Prod.ext hy hb))
    · exact Or.inr (ends.injective (by rw [hel']; exact Prod.ext hy hb))
  have hstar : ∀ m, (ends (Sum.inl m)).1 = e →
      χ (Sum.inl m) '' stdStar (nd := G.numDiskLeaves) (nn := G.numNodes) (Sum.inl m) ⊆
        G.leaf m ∪ G.edge e := by
    rintro m hm _ ⟨p, hp | hp, rfl⟩
    · exact Or.inl (by rw [h.2.2.1 m]; exact mem_image_of_mem _ hp)
    · obtain ⟨⟨y, hy⟩, hp⟩ := mem_iUnion.1 hp
      obtain rfl := hplace y m hy
      refine Or.inr ?_
      rw [← hm, h.2.2.2.2.2.1 (Sum.inl m)]
      exact mem_image_of_mem _ hp
  refine ⟨l, l', e, ?_, Subset.antisymm ?_ ?_⟩
  · rintro rfl
    rw [hel] at hel'
    exact Bool.false_ne_true (congrArg Prod.snd hel')
  · intro y hy
    have hcov : G.carrier = ⋃ c, χ c '' stdStar c := h.iUnion_image_stdStar.symm
    set S : Set (Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :=
      {Sum.inl l, Sum.inl l'} with hS
    have hclosed : ∀ T : Set (Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes),
        IsClosed (⋃ c ∈ T, χ c '' stdStar c) := fun T =>
      (Set.toFinite T).isClosed_biUnion fun c _ => ((isCompact_stdStar c).image_of_continuousOn
        ((h.1 c).continuousOn.mono (stdStar_subset_chartDomain c))).isClosed
    have hyS : ∀ z ∈ K, z ∈ (⋃ c ∈ S, χ c '' stdStar c) ∪ ⋃ c ∈ Sᶜ, χ c '' stdStar c := by
      intro z hz
      have hz' : z ∈ G.carrier := connectedComponentIn_subset _ _ hz
      rw [hcov] at hz'
      obtain ⟨c, hc⟩ := mem_iUnion.1 hz'
      by_cases hcS : c ∈ S
      · exact Or.inl (mem_iUnion₂.2 ⟨c, hcS, hc⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨c, hcS, hc⟩)
    rcases hyS y hy with hyS' | hyS'
    · obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hyS'
      rcases hc with rfl | rfl
      · rcases hstar l (by rw [hel]) hyc with hy' | hy'
        · exact Or.inl (Or.inl hy')
        · exact Or.inr hy'
      · rcases hstar l' (by rw [hel']) hyc with hy' | hy'
        · exact Or.inl (Or.inr hy')
        · exact Or.inr hy'
    · exfalso
      obtain ⟨z, hz, hz'⟩ := h.edge_inter_endConstituent_nonempty (Sum.inl l)
      rw [hel] at hz
      have hzS : z ∈ ⋃ c ∈ S, χ c '' stdStar c := by
        refine mem_iUnion₂.2 ⟨Sum.inl l, Or.inl rfl, ?_⟩
        rw [h.constituent_eq] at hz'
        exact image_mono subset_union_left hz'
      obtain ⟨w, -, hwS, hwS'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
        _ _ (hclosed S) (hclosed Sᶜ) hyS ⟨z, heK hz, hzS⟩ ⟨y, hy, hyS'⟩
      obtain ⟨c, hc, p, hp, rfl⟩ := mem_iUnion₂.1 hwS
      obtain ⟨c', hc', p', hp', hpp'⟩ := mem_iUnion₂.1 hwS'
      rcases (h.2.2.2.2.2.2.1 c c' p p' (stdStar_subset_chartDomain c hp)
        (stdStar_subset_chartDomain c' hp')).1 hpp'.symm with ⟨hcc, -⟩ | ⟨u, v, -, huv, hu, hv, -⟩
      · exact hc' (hcc ▸ hc)
      · have hue : (ends u).1 = e := by
          rcases hc with rfl | rfl
          · rw [hplace u l hu, hel]
          · rw [hplace u l' hu, hel']
        rcases hend v (huv.symm.trans hue) with rfl | rfl
        · exact hc' (hv ▸ Or.inl rfl)
        · exact hc' (hv ▸ Or.inr rfl)
  · refine union_subset (union_subset ?_ ?_) heK
    · obtain ⟨z, hz, hz'⟩ := h.edge_inter_endConstituent_nonempty (Sum.inl l)
      rw [hel] at hz
      exact hPK (Sum.inl l) ⟨z, hz', heK hz⟩
    · obtain ⟨z, hz, hz'⟩ := h.edge_inter_endConstituent_nonempty (Sum.inl l')
      rw [hel'] at hz
      exact hPK (Sum.inl l') ⟨z, hz', heK hz⟩

/-- A graph clasper without disk-leaves in a Hausdorff manifold is allowable exactly when no
component of it is a basic clasper, two leaves joined by an edge. -/
theorem isAllowable_iff_forall_component_ne [T2Space M] (G : GraphClasper o γ)
    (hd : G.numDiskLeaves = 0) :
    G.IsAllowable ↔ ∀ x ∈ G.carrier, ∀ l l' e,
      connectedComponentIn G.carrier x ≠ G.leaf l ∪ G.leaf l' ∪ G.edge e := by
  constructor
  · rintro ⟨-, h⟩ x hx l l' e he
    obtain ⟨v, hv⟩ := h x hx
    exact not_node_subset G v l l' e (he ▸ hv)
  · refine fun h => ⟨hd, fun x hx => ?_⟩
    by_contra! hn
    have : IsEmpty (Fin G.numDiskLeaves) := by rw [hd]; infer_instance
    obtain ⟨l, l', e, -, he⟩ := exists_component_eq G hx hn isEmptyElim
    exact h x hx l l' e he

end Checks.Clasper
