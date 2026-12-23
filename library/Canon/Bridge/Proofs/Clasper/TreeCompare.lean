/-
Tree claspers, strictness, degree and simplicity in the two chart models.
-/
import Canon.Bridge.Proofs.Clasper.TreeIncidence
import Canon.Clasper.CMove
import Canon.Lemmas.Clasper.TreeCount
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.YGraphClasper

/-!
# Tree claspers with the same incidences

For claspers of the two parts of the library with the same constituents, kinds and incidences, being a tree
clasper, being strict and the degree agree.  A clasper whose disk-leaves are crossed on the axes
of their charts is simple.

## Main results

* `Clasper.GraphClasper.isTree_iff_other`, `Clasper.GraphClasper.isStrict_iff_other`,
  `Clasper.GraphClasper.degree_eq_other`: the comparisons.
* `Clasper.GraphClasper.isSimple_of_axis`: crossings on the axes.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

namespace GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} (G : GraphClasper o γ)
  {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
    Fin G.numEdges × Bool}
  {twist : Fin G.numEdges → Bool}
  {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {o' : Canon.ManifoldOrientation J N} (P : Canon.GraphClasper o')
  {e : Fin P.numConstituents ≃ Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes}

omit [T2Space M] in
/-- Corresponding claspers are connected together. -/
theorem isConnected_other_iff
    (hadj : ∀ v w, v ≠ w → (P.Adjacent v w ↔
      ∃ x y, endConstituent x = e v ∧ endConstituent y = e w ∧ (ends x).1 = (ends y).1)) :
    P.IsConnected ↔ (incidenceGraph ends).Connected := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : Nonempty (Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :=
      ⟨e ⟨0, h.1⟩⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨v, rfl⟩ := e.surjective a
    obtain ⟨w, rfl⟩ := e.surjective b
    exact (G.inSameComponent_iff_reachable P hadj v w).1 (h.2 v w)
  · obtain ⟨c⟩ := h.nonempty
    exact ⟨(e.symm c).pos, fun v w => (G.inSameComponent_iff_reachable P hadj v w).2 (h _ _)⟩

/-- Corresponding claspers are tree claspers together. -/
theorem isTree_iff_other (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (hadj : ∀ v w, v ≠ w → (P.Adjacent v w ↔
      ∃ x y, endConstituent x = e v ∧ endConstituent y = e w ∧ (ends x).1 = (ends y).1))
    (hedges : G.numEdges = P.numEdges) : G.IsTree ↔ P.IsTree := by
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  rw [Canon.GraphClasper.IsTree, G.isConnected_other_iff P hadj]
  refine ⟨fun hG => ⟨h.connected_incidenceGraph hG.1, ?_⟩, fun hP =>
    isTree_of_incidence h hP.1 ?_⟩
  · have := hG.numEdges_add_one
    omega
  · have := hP.2
    omega

/-- Corresponding claspers are strict together. -/
theorem isStrict_iff_other (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (hl : ∀ v, P.kind v = .leaf ↔ ∃ l, e v = Sum.inl l)
    (hd : ∀ v, P.kind v = .diskLeaf ↔ ∃ d, e v = Sum.inr (Sum.inl d))
    (hadj : ∀ v w, v ≠ w → (P.Adjacent v w ↔
      ∃ x y, endConstituent x = e v ∧ endConstituent y = e w ∧ (ends x).1 = (ends y).1)) :
    G.IsStrict ↔ P.IsStrict := by
  rw [IsStrict, Canon.GraphClasper.IsStrict, G.isAdmissible_iff_other P h hd hadj]
  refine and_congr_right fun _ => ⟨fun h0 v hv => ?_, fun h0 => ?_⟩
  · obtain ⟨l, -⟩ := (hl v).1 hv
    exact (h0 ▸ l).elim0
  · by_contra hne
    let l : Fin G.numLeaves := ⟨0, Nat.pos_of_ne_zero hne⟩
    exact h0 (e.symm (Sum.inl l)) ((hl _).2 ⟨l, e.apply_symm_apply _⟩)

omit [T2Space M] in
/-- Corresponding tree claspers have one degree. -/
theorem degree_eq_other (hl : ∀ v, P.kind v = .leaf ↔ ∃ l, e v = Sum.inl l)
    (hd : ∀ v, P.kind v = .diskLeaf ↔ ∃ d, e v = Sum.inr (Sum.inl d)) (hP : P.IsConnected) :
    G.degree = P.treeDegree := by
  rw [P.treeDegree_eq hP, degree, Canon.GraphClasper.numNodes]
  have hn : ∀ v, P.kind v = .node ↔ ∃ n, e v = Sum.inr (Sum.inr n) := fun v => by
    have h1 := hl v
    have h2 := hd v
    rcases he : e v with l | d | n <;> cases hk : P.kind v <;> simp_all
  refine congrArg (· + 1) ?_
  rw [← Nat.card_fin G.numNodes]
  refine Nat.card_congr (Equiv.ofBijective
    (fun n => ⟨e.symm (Sum.inr (Sum.inr n)), (hn _).2 ⟨n, e.apply_symm_apply _⟩⟩)
    ⟨fun a b hab => ?_, fun v => ?_⟩)
  · simpa using e.symm.injective (congrArg Subtype.val hab)
  · obtain ⟨n, hn'⟩ := (hn v.1).1 v.2
    exact ⟨n, Subtype.ext (by simp [← hn'])⟩

omit [T2Space M] in
/-- A clasper whose disk-leaves are crossed on the axes of their charts is simple. -/
theorem isSimple_of_axis (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (hax : ∀ d, ∀ p ∈ diskLeafDomain, χ (Sum.inr (Sum.inl d)) p ∈ γ ↔ p.2 = 0) : G.IsSimple := by
  intro d
  have h0 : ((0 : ℝ), (0 : ℂ)) ∈ stdDisc := ⟨rfl, by simp; norm_num, fun k => by simp⟩
  have hdom : stdDisc ⊆ diskLeafDomain := fun p hp =>
    Or.inl ⟨by rw [hp.1]; simp, lt_of_le_of_lt hp.2.1 (by norm_num)⟩
  refine ⟨χ (Sum.inr (Sum.inl d)) (0, 0), ?_⟩
  rw [h.2.2.2.1 d]
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_image_of_mem _ h0,
    (hax d _ (hdom h0)).2 rfl⟩)
  rintro _ ⟨⟨p, hp, rfl⟩, hpγ⟩
  rw [show p = ((0 : ℝ), (0 : ℂ)) from Prod.ext hp.1 ((hax d p (hdom hp)).1 hpγ)]
  rfl

end GraphClasper

end Clasper
