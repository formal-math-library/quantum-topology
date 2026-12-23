/-
Moves between pieces of nets on the generic circles.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Pieces

/-!
# Adding pieces

`DefectTQFT.Net.FineCover.related_pieces_insert`: adding the part of a net in one small disc is a
move.

Everything meeting a small disc is joined, inside the large disc around it, to its circle; the
circles are connected and leave the large disc.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace DefectTQFT.Net.FineCover

noncomputable section

variable {X : Type*} [MetricSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {M K : Set X} {𝒢 : Set (Set X)} {δ : ℝ} (g : FineCover M K 𝒢 δ)

/-- The circles lie in every collection of pieces. -/
theorem circlesAll_subset_pieces (B : Set X) (A : Fin g.n → Set X) (S : Finset (Fin g.n)) :
    g.circlesAll ⊆ g.pieces B A S :=
  subset_union_right.trans subset_union_left

/-- A point of the pieces in a disc is joined, within the discs meeting it, to its circle. -/
theorem exists_to_rim_pieces (hδ : 0 < δ) (hconn : IsSpread (univ : Set X) δ)
    {B : Set X} (hB : B ∈ 𝒢) (hspread : ∀ G ∈ 𝒢, IsSpread G δ) {A : Fin g.n → Set X}
    {S : Finset (Fin g.n)} (hA : ∀ j ∈ S, A j ∈ 𝒢) (i : Fin g.n) {x : X}
    (hx : x ∈ g.pieces B A S ∩ (g.disc i).carrier) :
    ∃ C, IsPreconnected C ∧ C ⊆ g.pieces B A S ∧
      C ⊆ (⋃ j ∈ {j | ((g.disc i).carrier ∩ (g.disc j).carrier).Nonempty}, (g.disc j).carrier) ∧
      x ∈ C ∧ (g.disc i).rim ⊆ C := by
  obtain ⟨hxG, hxi⟩ := hx
  have hself : i ∈ {j | ((g.disc i).carrier ∩ (g.disc j).carrier).Nonempty} := ⟨x, hxi, hxi⟩
  have hrimK : ∀ j, (g.disc j).rim ⊆ g.pieces B A S := fun j =>
    (subset_iUnion (fun a => (g.disc a).rim) j).trans (g.circlesAll_subset_pieces B A S)
  have hcar : ∀ {j}, ((g.disc i).carrier ∩ (g.disc j).carrier).Nonempty → (g.disc j).carrier ⊆
      ⋃ j ∈ {j | ((g.disc i).carrier ∩ (g.disc j).carrier).Nonempty}, (g.disc j).carrier :=
    fun {j} hj => subset_biUnion_of_mem (u := fun j => (g.disc j).carrier) hj
  rcases hxG with (hb | hK) | hP
  · obtain ⟨C, hC, hCsub, hxC, p, hpC, hpr⟩ := g.exists_to_rim hδ hB (hspread _ hB) i ⟨hb, hxi⟩
    refine ⟨C ∪ (g.disc i).rim, hC.union p hpC hpr (g.disc i).isPreconnected_rim,
      union_subset (fun y hy => Or.inl (Or.inl (hCsub hy).1)) (hrimK i),
      union_subset (fun y hy => hcar hself (hCsub hy).2)
        ((g.disc i).rim_subset_carrier.trans (hcar hself)),
      Or.inl hxC, subset_union_right⟩
  · obtain ⟨j, hxj⟩ := mem_iUnion.1 hK
    have hmeet : ((g.disc i).carrier ∩ (g.disc j).carrier).Nonempty :=
      ⟨x, hxi, (g.disc j).rim_subset_carrier hxj⟩
    obtain ⟨q, hqi, hqj⟩ := g.rim_inter_nonempty hconn hmeet
    exact ⟨(g.disc j).rim ∪ (g.disc i).rim,
      (g.disc j).isPreconnected_rim.union q hqj hqi (g.disc i).isPreconnected_rim,
      union_subset (hrimK j) (hrimK i),
      union_subset ((g.disc j).rim_subset_carrier.trans (hcar hmeet))
        ((g.disc i).rim_subset_carrier.trans (hcar hself)), Or.inl hxj, subset_union_right⟩
  · obtain ⟨j, hj, hxA, hxj⟩ := mem_iUnion₂.1 hP
    have hmeet : ((g.disc i).carrier ∩ (g.disc j).carrier).Nonempty := ⟨x, hxi, hxj⟩
    obtain ⟨q, hqi, hqj⟩ := g.rim_inter_nonempty hconn hmeet
    obtain ⟨C, hC, hCsub, hxC, p, hpC, hpr⟩ :=
      g.exists_to_rim hδ (hA j hj) (hspread _ (hA j hj)) j ⟨hxA, hxj⟩
    exact ⟨C ∪ (g.disc j).rim ∪ (g.disc i).rim,
      (hC.union p hpC hpr (g.disc j).isPreconnected_rim).union q (Or.inr hqj) hqi
        (g.disc i).isPreconnected_rim,
      union_subset (union_subset (fun y hy => Or.inr (mem_biUnion hj (hCsub hy))) (hrimK j))
        (hrimK i),
      union_subset (union_subset (fun y hy => hcar hmeet (hCsub hy).2)
        ((g.disc j).rim_subset_carrier.trans (hcar hmeet)))
        ((g.disc i).rim_subset_carrier.trans (hcar hself)),
      Or.inl (Or.inl hxC), subset_union_right⟩

/-- In a small disc all points of pieces are linked to the circle. -/
theorem exists_linked_rim_pieces (hδ : 0 < δ) (hconn : IsSpread (univ : Set X) δ)
    (hKs : IsSpread K δ)
    {B : Set X} (hB : B ∈ 𝒢) (hspread : ∀ G ∈ 𝒢, IsSpread G δ) {A : Fin g.n → Set X}
    {S : Finset (Fin g.n)} (hA : ∀ j ∈ S, A j ∈ 𝒢) (hnet : IsNet (g.pieces B A S)) {W : Disc X}
    (hWs : ∀ x ∈ W.carrier, ∀ y ∈ W.carrier, dist x y < δ / 4)
    (hc : CutsCleanly M (g.pieces B A S) W) {x : X} (hx : x ∈ g.pieces B A S ∩ W.carrier) :
    ∃ p ∈ g.pieces B A S ∩ W.rim, Linked (g.pieces B A S) W x p := by
  by_cases hxB : x ∈ B
  · -- `B` leaves the small disc
    obtain ⟨C, hC, hCB, hxC, y, hyC, hd⟩ := hspread B hB x hxB
    refine hnet.exists_linked_rim hc hx hC (hCB.trans fun z hz => Or.inl (Or.inl hz)) hxC hyC
      fun hy => ?_
    linarith [hWs x hx.2 y (W.openPart_subset_carrier hy)]
  obtain ⟨i, hi⟩ : ∃ i, x ∈ (g.disc i).carrier := by
    rcases hx.1 with (h | h) | h
    · exact absurd h hxB
    · exact (mem_iUnion.1 h).imp fun i hi => (g.disc i).rim_subset_carrier hi
    · obtain ⟨i, -, -, hi⟩ := mem_iUnion₂.1 h
      exact ⟨i, hi⟩
  obtain ⟨C, hC, hCG, -, hxC, hiC⟩ := g.exists_to_rim_pieces hδ hconn hB hspread hA i ⟨hx.1, hi⟩
  obtain ⟨C', hC', hC'K, hiC', y, hyC', hy⟩ := g.exists_circles_exit hδ hconn hKs i hWs
  obtain ⟨q, hq⟩ := (g.disc i).rim_nonempty
  exact hnet.exists_linked_rim hc hx (hC.union q (hiC hq) (hiC' hq) hC')
    (union_subset hCG (hC'K.trans (g.circlesAll_subset_pieces B A S))) (Or.inl hxC) (Or.inr hyC')
    hy

/-- In the large disc around a small one everything in the small one is linked to its circle. -/
theorem linked_to_rim_pieces (hδ : 0 < δ) (hconn : IsSpread (univ : Set X) δ)
    {B : Set X} (hB : B ∈ 𝒢) (hspread : ∀ G ∈ 𝒢, IsSpread G δ) {A : Fin g.n → Set X}
    {S : Finset (Fin g.n)} (hA : ∀ j ∈ S, A j ∈ 𝒢) {i : Fin g.n} {W : Disc X}
    (hcont : ∀ j, ((g.disc i).carrier ∩ (g.disc j).carrier).Nonempty →
      (g.disc j).carrier ⊆ W.openPart) {q x : X} (hq : q ∈ (g.disc i).rim)
    (hx : x ∈ g.pieces B A S ∩ (g.disc i).carrier) : Linked (g.pieces B A S) W q x := by
  obtain ⟨C, hC, hCG, hCW, hxC, hiC⟩ := g.exists_to_rim_pieces hδ hconn hB hspread hA i hx
  refine hC.subset_connectedComponentIn (hiC hq) (subset_inter hCG fun y hy => ?_) hxC
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (hCW hy)
  exact W.openPart_subset_carrier (hcont j hj hyj)

/-- A large disc around a small one, generic for two given nets. -/
theorem exists_big (hM : M.Finite) {G G' : Set X} (hG : IsNet G) (hG' : IsNet G')
    (i : Fin g.n) :
    ∃ W : Disc X, (M ∩ W.carrier ⊆ {W.centrePt} ∧ M ∩ W.carrier ⊆ M ∩ K) ∧ CutsCleanly M G W ∧ CutsCleanly M G' W ∧
      (∀ x ∈ W.carrier, ∀ y ∈ W.carrier, dist x y < δ / 4) ∧
      ∀ j, ((g.disc i).carrier ∩ (g.disc j).carrier).Nonempty →
        (g.disc j).carrier ⊆ W.openPart := by
  set K := ⋃ j ∈ {j | ((g.disc i).carrier ∩ (g.disc j).carrier).Nonempty}, (g.disc j).carrier
  have hK : IsCompact K :=
    (Set.toFinite _).isCompact_biUnion fun j _ => (g.disc j).isCompact_carrier
  obtain ⟨a, ha0, haR, ha⟩ := (g.big i).exists_shrink_covering hK
    (iUnion₂_subset fun j hj => g.big_contains i j hj)
  obtain ⟨r, hr, hle, hra, hc, hc'⟩ := hG.exists_radius_pair hG' hM (g.big i) ha0 haR le_rfl
  have hsub : M ∩ ((g.big i).shrink r hr hle).carrier ⊆ {(g.big i).centrePt} := fun x hx =>
    g.big_marks i ⟨hx.1, Disc.carrier_shrink_subset _ _ _ hx.2⟩
  refine ⟨(g.big i).shrink r hr hle,
    ⟨hsub, fun x hx => ⟨hx.1, (mem_singleton_iff.1 (hsub hx)).symm ▸ g.big_centre_mem i⟩⟩,
    hc, hc', fun x hx y hy => ?_,
    fun j hj => (subset_biUnion_of_mem (u := fun j => (g.disc j).carrier) hj).trans
      (ha r hr hle hra.1)⟩
  exact g.big_small i x (Disc.carrier_shrink_subset _ _ _ hx) y
      (Disc.carrier_shrink_subset _ _ _ hy)

/-- **Adding a piece is a move.** -/
theorem related_pieces_insert (hM : M.Finite) (hMK : M ∩ K ⊆ (𝓡∂ 2).boundary X) (hδ : 0 < δ)
    (hconn : IsSpread (univ : Set X) δ) (hKs : IsSpread K δ)
    {B : Set X} (hB : B ∈ 𝒢) (hspread : ∀ G ∈ 𝒢, IsSpread G δ) {A : Fin g.n → Set X}
    {S : Finset (Fin g.n)} {i : Fin g.n} (hA : ∀ j ∈ insert i S, A j ∈ 𝒢)
    (hsame : ∀ j ∈ insert i S, ∀ l ∈ insert i S,
      ((g.disc j).carrier ∩ (g.disc l).carrier).Nonempty → A j = A l)
    (hBA : ∀ j ∈ insert i S, B ⊆ A j) (hMS : M ⊆ g.pieces B A S) :
    Related M (g.pieces B A S) (g.pieces B A (insert i S)) := by
  classical
  have hA' : ∀ j ∈ S, A j ∈ 𝒢 := fun j hj => hA j (Finset.mem_insert_of_mem hj)
  have hn : IsNet (g.pieces B A S) := g.isNet_pieces hB hA'
    (fun j hj l hl => hsame j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl))
    fun j hj => hBA j (Finset.mem_insert_of_mem hj)
  have hn' : IsNet (g.pieces B A (insert i S)) := g.isNet_pieces hB hA hsame hBA
  have hsucc : g.pieces B A (insert i S) = g.pieces B A S ∪ A i ∩ (g.disc i).carrier := by
    rw [pieces, pieces, Finset.set_biUnion_insert, union_comm (A i ∩ _), union_assoc _ (⋃ _, _)]
  obtain ⟨W, ⟨hWM, hWK⟩, hc, hc', hWs, hcont⟩ := g.exists_big hM hn hn' i
  obtain ⟨q, hq⟩ := (g.disc i).rim_nonempty
  have hiW : (g.disc i).carrier ⊆ W.openPart :=
    hcont i ⟨q, (g.disc i).rim_subset_carrier hq, (g.disc i).rim_subset_carrier hq⟩
  have hcl : IsClosed (A i ∩ (g.disc i).carrier) := by
    have h := (g.nets _ (hA i (Finset.mem_insert_self i S)) ∅).isClosed
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] at h
    exact h.inter (g.disc i).isClosed_carrier
  refine Relation.EqvGen.rel _ _ ⟨W, hsucc ▸ IsMove.of_union hn (hsucc ▸ hn')
    (inter_subset_right.trans hiW) hcl hWM hMS hc
    (fun x hx => g.exists_linked_rim_pieces hδ hconn hKs hB hspread hA' hn hWs hc hx)
    (fun x hx => hsucc ▸ g.exists_linked_rim_pieces hδ hconn hKs hB hspread hA hn' hWs hc'
      (hsucc.symm ▸ hx)) fun x hx y hy => ?_, hWK.trans hMK⟩
  exact (g.linked_to_rim_pieces hδ hconn hB hspread hA' hcont hq ⟨hx.1, hx.2.2⟩).symm.trans
    (g.linked_to_rim_pieces hδ hconn hB hspread hA' hcont hq ⟨hy.1, hy.2.2⟩)

end

end DefectTQFT.Net.FineCover
