/-
The components of curves in the disc and of surfaces in the cylinder.
-/
import Canon.Lemmas.BarNatan.Underlying.Extension
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Value
import Canon.Lemmas.SingularHomology.CompactDeformation

/-!
# Components of curves and surfaces

A smooth curve in the disc and a smooth surface in the cylinder have finitely many components, the
components are smooth again, and their homology is of finite type: continued beyond the boundary
they are manifolds that deform into a compact part.

## Main results

* `BarNatan.Underlying.eulerCharacteristic_biUnion`: disjoint unions of compact sets.
* `BarNatan.Underlying.isClosed_sUnion_of_subset_pieces`: unions of components are open and closed.
* `BarNatan.Underlying.exists_isHomologyFinite_of_isNeatCurve`,
  `BarNatan.Underlying.exists_isHomologyFinite_of_isNeatSurface`: finiteness of the homology.
-/

open Set Metric Topology Module AlgebraicTopology FurtherNotions
open scoped ContDiff

noncomputable section

namespace BarNatan.Underlying

open CylinderCobordism

/-! ### Components of a set -/

section Pieces

variable {E : Type*} [TopologicalSpace E] {F : Set E} {A : Set (Set E)}

/-- Two components with a common point are equal. -/
theorem eq_of_mem_pieces {P Q : Set E} (hP : P ∈ pieces F) (hQ : Q ∈ pieces F) {x : E}
    (hx : x ∈ P) (hx' : x ∈ Q) : P = Q := by
  obtain ⟨y, -, rfl⟩ := hP
  obtain ⟨z, -, rfl⟩ := hQ
  rw [connectedComponentIn_eq hx, connectedComponentIn_eq hx']

/-- Unions of components of a compact set are closed, and so is the rest. -/
theorem isClosed_sUnion_of_subset_pieces [T2Space E] (hF : IsCompact F) [LocallyConnectedSpace F]
    (h : A ⊆ pieces F) : IsClosed (⋃₀ A) ∧ IsClosed (F \ ⋃₀ A) := by
  have key : ∀ B ⊆ pieces F, IsClosed (⋃₀ B) := fun B hB => sUnion_eq_biUnion ▸
    ((finite_pieces hF).subset hB).isClosed_biUnion fun P hP =>
      isClosed_of_mem_pieces hF.isClosed (hB hP)
  refine ⟨key _ h, ?_⟩
  have h1 : F \ ⋃₀ A = ⋃₀ (pieces F \ A) := by
    refine Subset.antisymm (fun x hx => ⟨_, ⟨⟨x, hx.1, rfl⟩, fun h' => hx.2 ?_⟩,
      mem_connectedComponentIn hx.1⟩) ?_
    · exact ⟨_, h', mem_connectedComponentIn hx.1⟩
    · rintro x ⟨P, ⟨hP, hP'⟩, hx⟩
      refine ⟨subset_of_mem_pieces hP hx, ?_⟩
      rintro ⟨Q, hQ, hxQ⟩
      exact hP' (eq_of_mem_pieces hP (h hQ) hx hxQ ▸ hQ)
  rw [h1]
  exact key _ sdiff_subset

/-- The components of a union of components. -/
theorem pieces_sUnion (h : A ⊆ pieces F) : pieces (⋃₀ A) = A := by
  have key : ∀ P ∈ A, ∀ x ∈ P, connectedComponentIn (⋃₀ A) x = P := fun P hP x hx => by
    obtain ⟨y, -, rfl⟩ := h hP
    refine Subset.antisymm ?_ (isPreconnected_connectedComponentIn.subset_connectedComponentIn hx
      (subset_sUnion_of_mem hP))
    rw [connectedComponentIn_eq hx]
    exact connectedComponentIn_mono x (sUnion_subset fun Q hQ => subset_of_mem_pieces (h hQ))
  ext P
  constructor
  · rintro ⟨x, ⟨Q, hQ, hx⟩, rfl⟩
    exact key Q hQ x hx ▸ hQ
  · intro hP
    obtain ⟨x, hx⟩ := nonempty_of_mem_pieces (h hP)
    exact ⟨x, ⟨P, hP, hx⟩, key P hP x hx⟩

/-- The components of a finite union of disjoint closed sets. -/
theorem pieces_iUnion {ι : Type*} [Finite ι] {F : ι → Set E} (hF : ∀ i, IsClosed (F i))
    (hd : Pairwise fun i j => Disjoint (F i) (F j)) : pieces (⋃ i, F i) = ⋃ i, pieces (F i) := by
  unfold pieces
  rw [image_iUnion]
  refine iUnion_congr fun i => image_congr fun x hx => ?_
  have h : ⋃ j, F j = F i ∪ ⋃ j ∈ {j | j ≠ i}, F j := by
    ext y
    simp only [mem_iUnion, mem_union, mem_ofPred_eq, exists_prop]
    refine ⟨fun ⟨j, hj⟩ => ?_, ?_⟩
    · rcases eq_or_ne j i with rfl | h
      exacts [Or.inl hj, Or.inr ⟨j, h, hj⟩]
    · rintro (h | ⟨j, -, h⟩)
      exacts [⟨i, h⟩, ⟨j, h⟩]
  rw [h]
  exact connectedComponentIn_union_left (hF i) ((toFinite _).isClosed_biUnion fun j _ => hF j)
    (disjoint_iUnion₂_right.2 fun j hj => hd (Ne.symm hj)) hx

end Pieces

/-- **Finite disjoint unions of compact sets** with homology of finite type have homology of finite
type, and the Euler characteristics add up. -/
theorem eulerCharacteristic_biUnion {E : Type} [TopologicalSpace E] [T2Space E] {ι : Type*}
    {s : Finset ι} {K : ι → Set E} (hK : ∀ i ∈ s, IsCompact (K i))
    (hd : (s : Set ι).PairwiseDisjoint K) (hN : ∀ i ∈ s, ∃ N, IsHomologyFinite (K i) N) :
    (∃ N, IsHomologyFinite ↥(⋃ i ∈ s, K i) N) ∧
      eulerCharacteristic ↥(⋃ i ∈ s, K i) = ∑ i ∈ s, eulerCharacteristic (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset ι), K i) := ⟨fun x => by simpa using x.2⟩
    exact ⟨⟨0, isHomologyFinite_of_isEmpty⟩, by simp [eulerCharacteristic_of_isEmpty]⟩
  | insert a s ha ih =>
    obtain ⟨⟨N, hN'⟩, hχ⟩ := ih (fun i hi => hK i (Finset.mem_insert_of_mem hi))
      (hd.subset (by simp)) fun i hi => hN i (Finset.mem_insert_of_mem hi)
    obtain ⟨M, hM⟩ := hN a (Finset.mem_insert_self a s)
    have := isCompact_iff_compactSpace.1 (hK a (Finset.mem_insert_self a s))
    have := isCompact_iff_compactSpace.1
      (s.isCompact_biUnion fun i hi => hK i (Finset.mem_insert_of_mem hi))
    have hs := (hM.mono (le_max_left M N)).sum (hN'.mono (le_max_right M N))
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← hχ, ← hs.2]
    let f : K a ⊕ ↥(⋃ i ∈ s, K i) → ↥(K a ∪ ⋃ i ∈ s, K i) :=
      Sum.elim (inclusion subset_union_left) (inclusion subset_union_right)
    have hf : Continuous f := (continuous_inclusion _).sumElim (continuous_inclusion _)
    have hb : Function.Bijective f := by
      refine ⟨(inclusion_injective _).sumElim (inclusion_injective _) fun x y h => ?_, ?_⟩
      · obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 y.2
        exact disjoint_left.1 (hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          fun h' => ha (h' ▸ hi)) x.2 (Subtype.ext_iff.1 h ▸ hy)
      · rintro ⟨x, hx | hx⟩
        · exact ⟨.inl ⟨x, hx⟩, rfl⟩
        · exact ⟨.inr ⟨x, hx⟩, rfl⟩
    let e := hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb)
    exact ⟨⟨_, hs.1.of_homeomorph e⟩, (eulerCharacteristic_eq_of_homeomorph e).symm⟩

/-! ### Curves and surfaces -/

/-- A closed hypersurface is locally connected. -/
theorem locallyConnectedSpace_of_isHypersurface {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (hE : finrank ℝ E = n + 1) {S : Set E}
    (hS : IsHypersurface S) (hc : IsClosed S) : LocallyConnectedSpace S := by
  obtain ⟨G, hG⟩ := hS.exists_isSubmersiveLevelSet hc
  let _ := hG.chartedSpace (n := n) (by rw [hE, finrank_self])
  exact ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) S

/-- A compact set whose preimage under a collapsing map is a hypersurface has homology of finite
type. -/
theorem IsCollapse.exists_isHomologyFinite {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace F] [T2Space F] {f : E → F} {K : Set E}
    (h : IsCollapse f K) {n : ℕ} (hE : finrank ℝ E = n + 1) {P : Set F} (hP : IsCompact P)
    (hPf : P ⊆ range f) (hS : IsHypersurface (f ⁻¹' P)) : ∃ N, IsHomologyFinite P N := by
  obtain ⟨e, -⟩ := h.exists_homotopyEquiv hPf
  obtain ⟨G, hG⟩ := hS.exists_isSubmersiveLevelSet (hP.isClosed.preimage h.continuous)
  let _ := hG.chartedSpace (n := n) (by rw [hE, finrank_self])
  have := isCompact_iff_compactSpace.1 hP
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_homotopic (n := n)
    (isCompact_range e.invFun.continuous) e.left_inv.symm fun x => mem_range_self (e.toFun x)
  exact ⟨N, hN.of_homotopyEquiv e.symm⟩

section Curve

variable {S K : Set ℂ}

/-- An open and closed part of a smooth curve is a smooth curve. -/
theorem isNeatCurve_of_isClosed_sdiff (hS : IsNeatCurve S) (hK : K ⊆ S) (hc : IsClosed (S \ K)) :
    IsNeatCurve K := fun p hp => by
  obtain ⟨U, g, hU, hpU, hg, hv, h⟩ := hS p (hK hp)
  refine ⟨U \ (S \ K), g, hU.sdiff hc, ⟨hpU, fun h' => h'.2 hp⟩, hg, fun q hq => hv q hq.1, ?_⟩
  ext q
  have hq := Set.ext_iff.1 h q
  constructor
  · rintro ⟨hqK, hqU⟩
    exact ⟨hqU, (hq.1 ⟨hK hqK, hqU.1⟩).2⟩
  · rintro ⟨hqU, h'⟩
    exact ⟨by_contra fun hqK => hqU.2 ⟨(hq.2 ⟨hqU.1, h'⟩).1, hqK⟩, hqU⟩

/-- A smooth curve in the disc is locally connected. -/
theorem locallyConnectedSpace_of_isNeatCurve (hS : IsNeatCurve S) (hc : IsClosed S)
    (hb : S ⊆ closedBall 0 1) : LocallyConnectedSpace S := by
  have := locallyConnectedSpace_of_isHypersurface (n := 1) (by simp)
    (isHypersurface_preimage_shrink hS) (hc.preimage contDiff_shrink.continuous)
  exact isCollapse_shrink.locallyConnectedSpace (range_shrink ▸ hb)

/-- The homology of a smooth curve in the disc is of finite type. -/
theorem exists_isHomologyFinite_of_isNeatCurve (hS : IsNeatCurve S) (hc : IsCompact S)
    (hb : S ⊆ closedBall 0 1) : ∃ N, IsHomologyFinite S N :=
  isCollapse_shrink.exists_isHomologyFinite (n := 1) (by simp) hc (range_shrink ▸ hb)
    (isHypersurface_preimage_shrink hS)

end Curve

section Surface

variable {C P : Set (ℂ × ℝ)}

/-- An open and closed part of a smooth surface is a smooth surface. -/
theorem isNeatSurface_of_isClosed_sdiff (hC : IsNeatSurface C) (hP : P ⊆ C)
    (hc : IsClosed (C \ P)) : IsNeatSurface P := fun p hp => by
  obtain ⟨U, g, hU, hpU, hg, hv, h⟩ := hC p (hP hp)
  refine ⟨U \ (C \ P), g, hU.sdiff hc, ⟨hpU, fun h' => h'.2 hp⟩, hg, fun q hq => hv q hq.1, ?_⟩
  ext q
  have hq := Set.ext_iff.1 h q
  constructor
  · rintro ⟨hqP, hqU⟩
    exact ⟨hqU, (hq.1 ⟨hP hqP, hqU.1⟩).2⟩
  · rintro ⟨hqU, h'⟩
    exact ⟨by_contra fun hqP => hqU.2 ⟨(hq.2 ⟨hqU.1, h'⟩).1, hqP⟩, hqU⟩

/-- A smooth surface in the cylinder is locally connected. -/
theorem locallyConnectedSpace_of_isNeatSurface (hC : IsNeatSurface C) (hc : IsClosed C)
    (hb : C ⊆ solidCylinder) : LocallyConnectedSpace C := by
  have := locallyConnectedSpace_of_isHypersurface (n := 2) (by simp)
    (isHypersurface_preimage_shrinkSpace hC) (hc.preimage contDiff_shrinkSpace.continuous)
  exact isCollapse_shrinkSpace.locallyConnectedSpace (range_shrinkSpace ▸ hb)

/-- The homology of a smooth surface in the cylinder is of finite type. -/
theorem exists_isHomologyFinite_of_isNeatSurface (hC : IsNeatSurface C) (hc : IsCompact C)
    (hb : C ⊆ solidCylinder) : ∃ N, IsHomologyFinite C N :=
  isCollapse_shrinkSpace.exists_isHomologyFinite (n := 2) (by simp) hc (range_shrinkSpace ▸ hb)
    (isHypersurface_preimage_shrinkSpace hC)

end Surface

end BarNatan.Underlying

end
