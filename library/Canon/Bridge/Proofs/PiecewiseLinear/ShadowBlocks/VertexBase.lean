/-
The base of the block of a vertex as a copy of the link of the vertex.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.Sides

/-!
# Bases of vertex blocks

Leaving out the vertex `v` from each chain carries the base of the dual cell of `v` in a derived
subdivision onto the link of `v` there, linearly on chains.  The meet of the cell with the cell of
another vertex `w` goes onto the dual cell of `w` in the link.

## Main results

* `HandleCalculus.isPiecewiseAffineBijOn_eraseMap_link`: the bases.
* `HandleCalculus.image_eraseMap_dualCell`: the meets.
* `HandleCalculus.eraseMap_sum_smul`: the values.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c}
  {v w : E}

omit [FiniteDimensional ℝ E] in
/-- Centres of the faces of a link are centres for the link. -/
theorem isCentreMap_link {T : SimplicialComplex ℝ E} (hc₁ : IsCentreMap T c₁) (s : Finset E) :
    IsCentreMap (T.link s) c₁ :=
  fun r hr ↦ hc₁ r hr.1

omit [FiniteDimensional ℝ E] in
/-- Chains in a link are those chains of the complex whose faces lie in the link. -/
theorem chainSet_link {T : SimplicialComplex ℝ E} {s : Finset E} {S : Set (Finset E)} :
    chainSet (T.link s) c₁ S = chainSet T c₁ ((T.link s).faces ∩ S) :=
  chainSet_subcomplex fun _ h ↦ h.1

omit [FiniteDimensional ℝ E] in
/-- The link is the chain set of its faces. -/
theorem space_link_eq_chainSet {T : SimplicialComplex ℝ E} (hc₁ : IsCentreMap T c₁)
    (s : Finset E) : (T.link s).space = chainSet T c₁ (T.link s).faces := by
  rw [chainSet_eq_biUnion hc₁ fun r hr q hq hne ↦ (T.link s).down_closed hr hq hne]
  exact Subset.antisymm (iUnion₂_subset fun r hr ↦ subset_biUnion_of_mem
      (u := fun r : Finset E ↦ convexHull ℝ (r : Set E))
      (show r ∈ {r ∈ T.faces | r ∈ (T.link s).faces} from ⟨hr.1, hr⟩))
    (iUnion₂_subset fun r hr ↦ (T.link s).convexHull_subset_space hr.2)

variable (hK : K.faces.Finite) (hv : ({v} : Finset E) ∈ K.faces)
  (hc₁ : IsCentreMap (derived K c hc) c₁)

include hv in
/-- The map leaving out a vertex, on the chains through it. -/
theorem eraseMap_sum_smul {C : Finset (Finset E)} (hC : IsFaceChain (derived K c hc) C)
    {l : Finset E → ℝ} (hl : ∀ r ∈ C, 0 ≤ l r) (hl1 : ∑ r ∈ C, l r = 1) :
    eraseMap {v} hc₁ (∑ r ∈ C, l r • c₁ r) = ∑ r ∈ C, l r • c₁ (r.erase v) := by
  refine (vertexMap_sum_smul hc₁ (h := fun r ↦ r) (by rwa [Finset.image_id']) hl hl1 _).trans ?_
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [hc₁.injOn.leftInvOn_invFunOn (hC.1 r hr), hc.apply_singleton hv]

include hK hv in
/-- Leaving out the vertex carries the chains through it onto those of a set of faces of the
link. -/
theorem isPiecewiseAffineBijOn_eraseMap_of_link {S : Set (Finset E)} :
    IsPiecewiseAffineBijOn (eraseMap {v} hc₁)
      (chainSet (derived K c hc) c₁
        {r | v ∈ r ∧ r.erase v ∈ ((derived K c hc).link {v}).faces ∩ S})
      (chainSet (derived K c hc) c₁ (((derived K c hc).link {v}).faces ∩ S)) := by
  have h := isPiecewiseAffineBijOn_eraseMap (σ := {v}) hK hc₁
    (R := ((derived K c hc).link {v}).faces ∩ S)
    (fun r hr ↦ ((derived K c hc).link {v}).nonempty_of_mem_faces hr.1)
    fun r hr _ ↦ by
      rw [hc.apply_singleton hv]
      exact ⟨Finset.disjoint_singleton_left.1 hr.1.2.1, Finset.insert_eq v r ▸ hr.1.2.2⟩
  rwa [hc.apply_singleton hv] at h

omit [FiniteDimensional ℝ E] in
/-- The faces properly through the vertex are those leaving a face of the link. -/
theorem erase_mem_link_iff {r : Finset E} (hr : r ∈ (derived K c hc).faces) :
    v ∈ r ∧ r.erase v ∈ ((derived K c hc).link {v}).faces ↔ {v} ⊂ r := by
  constructor
  · rintro ⟨hvr, he⟩
    refine (Finset.singleton_subset_iff.2 hvr).ssubset_of_ne ?_
    rintro rfl
    simpa using ((derived K c hc).link {v}).nonempty_of_mem_faces he
  · intro h
    have hvr := Finset.singleton_subset_iff.1 h.subset
    refine ⟨hvr, (derived K c hc).down_closed hr (Finset.erase_subset v r) ?_,
      Finset.disjoint_singleton_left.2 (Finset.notMem_erase v r), ?_⟩
    · obtain ⟨z, hz, hzv⟩ := Finset.exists_of_ssubset h
      exact ⟨z, Finset.mem_erase.2 ⟨by simpa using hzv, hz⟩⟩
    · rw [← Finset.insert_eq, Finset.insert_erase hvr]
      exact hr

include hK hv in
/-- **The base of a vertex block is a copy of the link.** -/
theorem isPiecewiseAffineBijOn_eraseMap_link :
    IsPiecewiseAffineBijOn (eraseMap {v} hc₁) (upperLink (derived K c hc) c₁ hc₁ {v}).space
      ((derived K c hc).link {v}).space := by
  have h := isPiecewiseAffineBijOn_eraseMap_of_link hK hv hc₁ (S := univ)
  rw [inter_univ, ← space_link_eq_chainSet hc₁] at h
  rwa [space_upperLink hc₁,
    chainSet_congr (S := {r | ({v} : Finset E) ⊂ r})
      (S' := {r | v ∈ r ∧ r.erase v ∈ ((derived K c hc).link {v}).faces})
      fun r hr ↦ (erase_mem_link_iff hr).symm]

omit [FiniteDimensional ℝ E] in
/-- The meet with the cell of another vertex lies in the base. -/
theorem dualCell_pair_subset_upperLink (hwv : w ≠ v) :
    dualCell (derived K c hc) c₁ {v, w} ⊆ (upperLink (derived K c hc) c₁ hc₁ {v}).space := by
  rw [dualCell_eq_chainSet, space_upperLink hc₁]
  exact chainSet_mono fun r hr ↦ (Finset.singleton_subset_iff.2 (hr (by simp))).ssubset_of_ne
    fun he ↦ hwv (by simpa [← he] using hr (show w ∈ ({v, w} : Finset E) by simp))

include hK hv in
/-- **The meets with the cells of other vertices go onto the dual cells of the link.** -/
theorem image_eraseMap_dualCell (hwv : w ≠ v) :
    eraseMap {v} hc₁ '' dualCell (derived K c hc) c₁ {v, w} =
      dualCell ((derived K c hc).link {v}) c₁ {w} := by
  rw [dualCell_eq_chainSet, dualCell_eq_chainSet, chainSet_link,
    ← (isPiecewiseAffineBijOn_eraseMap_of_link hK hv hc₁ (S := {r | {w} ⊆ r})).bijOn.image_eq,
    chainSet_congr (S := {r | {v, w} ⊆ r}) fun r hr ↦ ?_]
  simp only [mem_ofPred_eq, mem_inter_iff, Finset.insert_subset_iff,
    Finset.singleton_subset_iff]
  constructor
  · rintro ⟨hvr, hwr⟩
    exact ⟨hvr, ((erase_mem_link_iff hr).2 ((Finset.singleton_subset_iff.2 hvr).ssubset_of_ne
      fun he ↦ hwv (by simpa [← he] using hwr))).2, Finset.mem_erase.2 ⟨hwv, hwr⟩⟩
  · rintro ⟨hvr, -, hwr⟩
    exact ⟨hvr, Finset.mem_of_mem_erase hwr⟩

end HandleCalculus
