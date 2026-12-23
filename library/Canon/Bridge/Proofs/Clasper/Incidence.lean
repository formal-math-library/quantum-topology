/-
Components, admissibility and A-degree of a graph clasper read on the graph of its incidences.
-/
import Canon.Clasper.AEquivalence
import Canon.Lemmas.Clasper.EdgeIncidence
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Clasper.PieceComponents
import Canon.Other.Proofs.FiniteType.Clasper.Basic

/-!
# Graph claspers of the two parts of the library with the same incidences

In a Hausdorff manifold the components of the surface of a graph clasper with an atlas of star
charts are the components of the graph of the incidences.  So admissibility and the A-degree
depend on the incidences only, and agree for a clasper of `Clasper.GraphClasper` and one of
`Canon.GraphClasper` whose constituents correspond with kinds and incidences.

## Main results

* `Clasper.IsAtlas.connectedComponentIn_eq`: the components of the surface.
* `Clasper.GraphClasper.isAdmissible_iff_reachable`, `Clasper.GraphClasper.aDegree_eq_reachable`:
  admissibility and A-degree on the graph of the incidences.
* `Clasper.GraphClasper.isAdmissible_iff_other`, `Clasper.GraphClasper.aDegree_eq_other`: the
  comparison of the two parts of the library.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}
  {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The point `(0, 1)` lies in every standard piece. -/
theorem zero_one_mem_stdPiece (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    ((0 : ℝ), (1 : ℂ)) ∈ stdPiece c := by
  rcases c with l | d | v
  · exact zero_one_mem_stdAnnulus
  · exact zero_one_mem_stdDisc
  · exact zero_one_mem_stdDisc

/-- A standard star is connected. -/
theorem isPreconnected_stdStar (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    IsPreconnected (stdStar c) := by
  have hpiece : IsPreconnected (stdPiece c) := by
    rcases c with l | d | v
    · exact isPreconnected_stdAnnulus
    · exact convex_stdDisc.isPreconnected
    · exact convex_stdDisc.isPreconnected
  refine isPreconnected_of_forall ((0 : ℝ), (1 : ℂ)) fun y hy => ?_
  rcases hy with hy | hy
  · exact ⟨stdPiece c, subset_union_left, zero_one_mem_stdPiece c, hy, hpiece⟩
  · obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    refine ⟨stdPiece c ∪ slotRot (endSlot x.1) '' stdBand,
      union_subset_union_right _ (subset_iUnion_of_subset x subset_rfl),
      Or.inl (zero_one_mem_stdPiece c), Or.inr hx, ?_⟩
    refine hpiece.union (slotRot (endSlot x.1) ((0 : ℝ), (2 : ℂ))) ?_
      (mem_image_of_mem _ two_mem_stdBand)
      (convex_stdBand.isPreconnected.image _ (contDiff_slotRot _).continuous.continuousOn)
    have := slotRot_two_mem_stdPiece x.1
    rwa [x.2] at this

/-- The midpoint of the chord at which a band leaves lies in the overlap of the charts, and its
partner on the band. -/
theorem two_mem_stdOverlap_and_stdFlip_mem (b : Bool) :
    ((0 : ℝ), (2 : ℂ)) ∈ stdOverlap ∧ stdFlip b ((0 : ℝ), (2 : ℂ)) ∈ stdBand := by
  refine ⟨⟨by simp, by norm_num, by norm_num, by norm_num⟩, ?_⟩
  cases b <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [stdFlip] <;> norm_num

namespace IsAtlas

/-- The stars of two incident constituents share a point. -/
theorem exists_mem_inter_of_adj (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} (hadj : (incidenceGraph ends).Adj c c') :
    (χ c '' stdStar c ∩ χ c' '' stdStar c').Nonempty := by
  obtain ⟨hne, x, y, rfl, rfl, hxy⟩ := hadj
  obtain ⟨hov, hfl⟩ := two_mem_stdOverlap_and_stdFlip_mem (twist (ends x).1)
  have hp : slotRot (endSlot x) ((0 : ℝ), (2 : ℂ)) ∈ stdStar (endConstituent x) :=
    Or.inr (mem_iUnion.2 ⟨⟨x, rfl⟩, mem_image_of_mem _ two_mem_stdBand⟩)
  have hp' : slotRot (endSlot y) (stdFlip (twist (ends x).1) ((0 : ℝ), (2 : ℂ))) ∈
      stdStar (endConstituent y) :=
    Or.inr (mem_iUnion.2 ⟨⟨y, rfl⟩, mem_image_of_mem _ hfl⟩)
  refine ⟨_, mem_image_of_mem _ hp, _, hp', ?_⟩
  exact ((h.2.2.2.2.2.2.1 _ _ _ _ (stdStar_subset_chartDomain _ hp)
    (stdStar_subset_chartDomain _ hp')).2
      (Or.inr ⟨x, y, fun e => hne (congrArg endConstituent e), hxy, rfl, rfl, _, hov, rfl,
        rfl⟩)).symm

/-- Constituents whose stars share a point are incident or equal. -/
theorem reachable_of_mem_inter (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {p p' : ℝ × ℂ} (hp : p ∈ stdStar c) (hp' : p' ∈ stdStar c')
    (hpp : χ c p = χ c' p') : (incidenceGraph ends).Reachable c c' := by
  by_cases hcc : c = c'
  · exact hcc ▸ SimpleGraph.Reachable.refl c
  · rcases (h.2.2.2.2.2.2.1 c c' p p' (stdStar_subset_chartDomain c hp)
      (stdStar_subset_chartDomain c' hp')).1 hpp with ⟨heq, -⟩ | ⟨x, y, -, hxy, hx, hy, -⟩
    · exact absurd heq hcc
    · exact SimpleGraph.Adj.reachable (show (incidenceGraph ends).Adj c c' from
        ⟨hcc, x, y, hx, hy, hxy⟩)

/-- The component of the surface through a point of the star of `c` consists of the stars of the
constituents that can be reached from `c` along edges. -/
theorem connectedComponentIn_eq [T2Space M] (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) {p : ℝ × ℂ} (hp : p ∈ stdStar c) :
    connectedComponentIn
        ((⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e) (χ c p) =
      ⋃ c' ∈ {c' | (incidenceGraph ends).Reachable c c'}, χ c' '' stdStar c' := by
  rw [← h.iUnion_image_stdStar]
  set A : Set (Fin nl ⊕ Fin nd ⊕ Fin nn) := {c' | (incidenceGraph ends).Reachable c c'}
  set S := ⋃ c', χ c' '' stdStar c'
  have hcont : ∀ c', ContinuousOn (χ c') (stdStar c') := fun c' =>
    (h.1 c').continuousOn.mono (stdStar_subset_chartDomain c')
  have hclosed : ∀ B : Set (Fin nl ⊕ Fin nd ⊕ Fin nn), IsClosed (⋃ c' ∈ B, χ c' '' stdStar c') :=
    fun B => (Set.toFinite B).isClosed_biUnion fun c' _ =>
      ((isCompact_stdStar c').image_of_continuousOn (hcont c')).isClosed
  have hstar : ∀ c', IsPreconnected (χ c' '' stdStar c') := fun c' =>
    (isPreconnected_stdStar c').image _ (hcont c')
  have hsub : ∀ c', χ c' '' stdStar c' ⊆ S := fun c' => subset_iUnion
      (fun c' => χ c' '' stdStar c') c'
  apply Subset.antisymm
  · intro z hz
    have hcov : connectedComponentIn S (χ c p) ⊆
        (⋃ c' ∈ A, χ c' '' stdStar c') ∪ ⋃ c' ∈ Aᶜ, χ c' '' stdStar c' := by
      intro y hy
      obtain ⟨c', hc'⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
      by_cases hcA : c' ∈ A
      · exact Or.inl (mem_iUnion₂.2 ⟨c', hcA, hc'⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨c', hcA, hc'⟩)
    rcases hcov hz with hzA | hzA
    · exact hzA
    · exfalso
      obtain ⟨y, -, hyX, hyY⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
        _ _ (hclosed A) (hclosed Aᶜ) hcov
        ⟨χ c p, mem_connectedComponentIn (hsub c (mem_image_of_mem _ hp)),
          mem_iUnion₂.2 ⟨c, SimpleGraph.Reachable.refl c, mem_image_of_mem _ hp⟩⟩ ⟨z, hz, hzA⟩
      obtain ⟨d, hd, q, hq, rfl⟩ := mem_iUnion₂.1 hyX
      obtain ⟨d', hd', q', hq', hqq⟩ := mem_iUnion₂.1 hyY
      exact hd' (SimpleGraph.Reachable.trans hd (h.reachable_of_mem_inter hq hq' hqq.symm))
  · refine iUnion₂_subset fun c' hc' => ?_
    rw [mem_ofPred_eq, SimpleGraph.reachable_iff_reflTransGen] at hc'
    induction hc' with
    | refl => exact (hstar c).subset_connectedComponentIn (mem_image_of_mem _ hp) (hsub c)
    | tail _ hadj ih =>
      obtain ⟨y, hy, hy'⟩ := h.exists_mem_inter_of_adj hadj
      rw [_root_.connectedComponentIn_eq (ih hy)]
      exact (hstar _).subset_connectedComponentIn hy' (hsub _)

/-- A constituent lies in the component of a point of the star of `c` exactly when it can be
reached from `c` along edges. -/
theorem constituent_subset_connectedComponentIn_iff [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (c c' : Fin nl ⊕ Fin nd ⊕ Fin nn) {p : ℝ × ℂ} (hp : p ∈ stdStar c) :
    Sum.elim leaf (Sum.elim diskLeaf node) c' ⊆ connectedComponentIn
        ((⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e) (χ c p) ↔
      (incidenceGraph ends).Reachable c c' := by
  rw [h.connectedComponentIn_eq c hp, h.constituent_eq]
  refine ⟨fun hsub => ?_, fun hr => ?_⟩
  · obtain ⟨d, hd, q, hq, hqq⟩ := mem_iUnion₂.1 (hsub
        (mem_image_of_mem _ (zero_one_mem_stdPiece c')))
    exact SimpleGraph.Reachable.trans hd
      (h.reachable_of_mem_inter hq (Or.inl (zero_one_mem_stdPiece c')) hqq)
  · exact (image_mono subset_union_left).trans
      (subset_biUnion_of_mem (u := fun c' => χ c' '' stdStar c') hr)

end IsAtlas

namespace GraphClasper

variable [T2Space M] (G : GraphClasper o γ)
  {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
    Fin G.numEdges × Bool}
  {twist : Fin G.numEdges → Bool}
  {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}

/-- A graph clasper is admissible exactly when a disk-leaf can be reached from every
constituent. -/
theorem isAdmissible_iff_reachable
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) :
    G.IsAdmissible ↔ ∀ c, ∃ d, (incidenceGraph ends).Reachable c (Sum.inr (Sum.inl d)) := by
  refine ⟨fun hG c => ?_, fun hG y hy => ?_⟩
  · have hp : ((0 : ℝ), (1 : ℂ)) ∈ stdStar c := Or.inl (zero_one_mem_stdPiece c)
    obtain ⟨d, hd⟩ := hG (χ c (0, 1))
      (h.iUnion_image_stdStar.subset (mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩))
    exact ⟨d, (h.constituent_subset_connectedComponentIn_iff c (Sum.inr (Sum.inl d)) hp).1 hd⟩
  · rw [carrier, ← h.iUnion_image_stdStar] at hy
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨d, hd⟩ := hG c
    exact ⟨d, (h.constituent_subset_connectedComponentIn_iff c (Sum.inr (Sum.inl d)) hp).2 hd⟩

/-- The count of the component of a point in the star of `c`: the constituents other than leaves
that can be reached from `c`. -/
theorem componentADegree_eq_reachable
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (c : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) {p : ℝ × ℂ}
    (hp : p ∈ stdStar c) :
    componentADegree G.carrier G.diskLeaf G.node (χ c p) =
      Nat.card {c' // (incidenceGraph ends).Reachable c c' ∧ c'.isRight} := by
  classical
  have h1 : ∀ d, G.diskLeaf d ⊆ connectedComponentIn G.carrier (χ c p) ↔
      (incidenceGraph ends).Reachable c (Sum.inr (Sum.inl d)) := fun d =>
    h.constituent_subset_connectedComponentIn_iff c (Sum.inr (Sum.inl d)) hp
  have h2 : ∀ v, G.node v ⊆ connectedComponentIn G.carrier (χ c p) ↔
      (incidenceGraph ends).Reachable c (Sum.inr (Sum.inr v)) := fun v =>
    h.constituent_subset_connectedComponentIn_iff c (Sum.inr (Sum.inr v)) hp
  simp only [componentADegree, h1, h2, ← Nat.card_coe_set_eq, ← Nat.card_sum]
  refine Nat.card_congr (Equiv.ofBijective (Sum.elim
    (fun d => ⟨Sum.inr (Sum.inl d.1), d.2, rfl⟩)
    fun v => ⟨Sum.inr (Sum.inr v.1), v.2, rfl⟩) ⟨?_, ?_⟩)
  · rintro (⟨d, hd⟩ | ⟨v, hv⟩) (⟨d', hd'⟩ | ⟨v', hv'⟩) heq <;> simp at heq <;> simp [heq]
  · rintro ⟨l | d | v, hr, hR⟩
    · simp at hR
    · exact ⟨Sum.inl ⟨d, hr⟩, rfl⟩
    · exact ⟨Sum.inr ⟨v, hr⟩, rfl⟩

/-- The A-degree of a graph clasper on the graph of its incidences. -/
theorem aDegree_eq_reachable (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) :
    G.aDegree = ⨅ c, Nat.card {c' // (incidenceGraph ends).Reachable c c' ∧ c'.isRight} := by
  unfold aDegree minComponentADegree
  refine congrArg sInf (Set.ext fun m => ⟨?_, ?_⟩)
  · rintro ⟨y, hy, rfl⟩
    rw [carrier, ← h.iUnion_image_stdStar] at hy
    obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hy
    exact ⟨c, (G.componentADegree_eq_reachable h c hp).symm⟩
  · rintro ⟨c, rfl⟩
    have hp : ((0 : ℝ), (1 : ℂ)) ∈ stdStar c := Or.inl (zero_one_mem_stdPiece c)
    exact ⟨χ c (0, 1), h.iUnion_image_stdStar.subset (mem_iUnion.2 ⟨c, mem_image_of_mem _ hp⟩),
      G.componentADegree_eq_reachable h c hp⟩

section Compare

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {o' : Canon.ManifoldOrientation J N} (P : Canon.GraphClasper o')
  {e : Fin P.numConstituents ≃ Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes}

omit [T2Space M] in
/-- Corresponding constituents lie in one component together. -/
theorem inSameComponent_iff_reachable
    (hadj : ∀ v w, v ≠ w → (P.Adjacent v w ↔
      ∃ x y, endConstituent x = e v ∧ endConstituent y = e w ∧ (ends x).1 = (ends y).1))
    (v w : Fin P.numConstituents) :
    P.InSameComponent v w ↔ (incidenceGraph ends).Reachable (e v) (e w) := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  refine ⟨fun hvw => ?_, fun hvw => ?_⟩
  · induction hvw with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      by_cases hne : b = c
      · exact hne ▸ ih
      · exact ih.tail ⟨e.injective.ne hne, (hadj b c hne).1 hbc⟩
  · suffices H : ∀ d, Relation.ReflTransGen (incidenceGraph ends).Adj (e v) d →
        P.InSameComponent v (e.symm d) by simpa using H _ hvw
    intro d hd
    induction hd with
    | refl => rw [e.symm_apply_apply]; exact .refl
    | @tail b c _ hbc ih =>
      refine ih.tail ((hadj _ _ (e.symm.injective.ne hbc.1)).2 ?_)
      simpa using hbc.2

/-- Admissibility agrees for claspers of the two parts of the library with the same kinds and incidences. -/
theorem isAdmissible_iff_other (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (hd : ∀ v, P.kind v = .diskLeaf ↔ ∃ d, e v = Sum.inr (Sum.inl d))
    (hadj : ∀ v w, v ≠ w → (P.Adjacent v w ↔
      ∃ x y, endConstituent x = e v ∧ endConstituent y = e w ∧ (ends x).1 = (ends y).1)) :
    G.IsAdmissible ↔ P.IsAdmissible := by
  rw [G.isAdmissible_iff_reachable h]
  refine ⟨fun hG v => ?_, fun hP c => ?_⟩
  · obtain ⟨d, hd'⟩ := hG (e v)
    refine ⟨e.symm (Sum.inr (Sum.inl d)), (G.inSameComponent_iff_reachable P hadj _ _).2 ?_,
      (hd _).2 ⟨d, e.apply_symm_apply _⟩⟩
    rwa [e.apply_symm_apply]
  · obtain ⟨w, hw, hwk⟩ := hP (e.symm c)
    obtain ⟨d, hd'⟩ := (hd w).1 hwk
    refine ⟨d, ?_⟩
    have := (G.inSameComponent_iff_reachable P hadj _ _).1 hw
    rwa [e.apply_symm_apply, hd'] at this

/-- The A-degree agrees for claspers of the two parts of the library with the same kinds and incidences. -/
theorem aDegree_eq_other (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (hl : ∀ v, P.kind v = .leaf ↔ ∃ l, e v = Sum.inl l)
    (hadj : ∀ v w, v ≠ w → (P.Adjacent v w ↔
      ∃ x y, endConstituent x = e v ∧ endConstituent y = e w ∧ (ends x).1 = (ends y).1)) :
    G.aDegree = P.aDegree := by
  rw [G.aDegree_eq_reachable h, Canon.GraphClasper.aDegree,
    ← e.surjective.iInf_comp]
  refine iInf_congr fun v => Nat.card_congr (e.subtypeEquiv fun w => ?_).symm
  rw [G.inSameComponent_iff_reachable P hadj v w, and_congr_right_iff]
  refine fun _ => ?_
  rw [ne_eq, hl w]
  cases e w <;> simp

end Compare

end GraphClasper

end Clasper
