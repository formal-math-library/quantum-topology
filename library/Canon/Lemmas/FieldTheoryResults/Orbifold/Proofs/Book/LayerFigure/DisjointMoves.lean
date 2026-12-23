/-
Moves near finitely many points made one.
-/
import Canon.Lemmas.Topology.DisjointlySupportedHomeomorph
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Moves near finitely many points

When every neighbourhood of each of finitely many points holds the support of a move with some
property, one homeomorphism makes all these moves with disjoint supports, and is homotopic to the
identity by maps fixed off them and on a set that all the moves fix.

## Main results

* `FieldTheoryResults.Orbifold.exists_disjointMoves`: the homeomorphism.
-/

open Set Filter Function Topology
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- **Moves with disjoint supports.**  Near each point `p i` there are moves with the property
`Move i` supported in any neighbourhood and fixing `B`; one homeomorphism agrees with such moves on
disjoint open sets around their supports and is the identity on `B` and off the supports. -/
theorem exists_disjointMoves {ι : Type*} [Finite ι] {p : ι → M} (hp : Injective p) {U : ι → Set M}
    (hU : ∀ i, U i ∈ 𝓝 (p i)) {B : Set M} {Move : ι → Set M → (M ≃ₜ M) → Prop}
    (hmove : ∀ i V, V ∈ 𝓝 (p i) → ∃ (Θ : M ≃ₜ M) (C : Set M)
      (G : (ContinuousMap.id M).Homotopy (Θ : C(M, M))),
      IsCompact C ∧ C ⊆ V ∧ (∀ t y, y ∉ C ∨ y ∈ B → G (t, y) = y) ∧ Move i C Θ) :
    ∃ (Θ : ι → M ≃ₜ M) (C V : ι → Set M) (k : M ≃ₜ M)
      (G : (ContinuousMap.id M).Homotopy (k : C(M, M))),
      (∀ i, IsCompact (C i)) ∧ (∀ i, C i ⊆ V i) ∧ (∀ i, IsOpen (V i)) ∧
      (∀ i, p i ∈ V i) ∧ (∀ i, V i ⊆ U i) ∧ Pairwise (Disjoint on V) ∧
      (∀ i, ∀ y ∉ C i, Θ i y = y) ∧ (∀ i, Move i (C i) (Θ i)) ∧
      (∀ i, ∀ y ∈ V i, k y = Θ i y) ∧ (∀ y, (∀ i, y ∉ C i) → k y = y) ∧
      ∀ t y, ((∀ i, y ∉ C i) ∨ y ∈ B) → G (t, y) = y := by
  classical
  obtain ⟨W, hW, hWd⟩ := (finite_range p).t2_separation
  set V : ι → Set M := fun i => interior (U i) ∩ W (p i)
  have hV : ∀ i, IsOpen (V i) := fun i => isOpen_interior.inter (hW (p i)).2
  have hpV : ∀ i, p i ∈ V i := fun i => ⟨mem_interior_iff_mem_nhds.2 (hU i), (hW (p i)).1⟩
  have hVd : Pairwise (Disjoint on V) := fun i j h =>
    (hWd (mem_range_self i) (mem_range_self j) (hp.ne h)).mono inter_subset_right inter_subset_right
  choose Θ C G hC hCV hG hM using fun i => hmove i (V i) ((hV i).mem_nhds (hpV i))
  have hΘ : ∀ i, ∀ y ∉ C i, Θ i y = y := fun i y hy =>
    ((G i).apply_one y).symm.trans (hG i 1 y (.inl hy))
  have hCd : Pairwise (Disjoint on C) := fun i j h => (hVd h).mono (hCV i) (hCV j)
  have hfin : LocallyFinite C := locallyFinite_of_finite C
  obtain ⟨k, hkin, hkout⟩ :=
    Homeomorph.exists_eq_of_disjoint_supports Θ (fun i => (hC i).isClosed) hfin hCd hΘ
  let g : I × M → M := fun z => if h : ∃ i, z.2 ∈ C i then G h.choose z else z.2
  have hg : ∀ i (z : I × M), (∀ j, j ≠ i → z.2 ∉ C j) → g z = G i z := fun i z h => by
    by_cases hex : ∃ j, z.2 ∈ C j
    · obtain rfl : hex.choose = i := by_contra fun hne => h _ hne hex.choose_spec
      exact dif_pos hex
    · simp only [g, dif_neg hex]
      exact (hG i z.1 z.2 (.inl fun hi => hex ⟨i, hi⟩)).symm
  have hgout : ∀ z : I × M, (∀ i, z.2 ∉ C i) → g z = z.2 := fun z h => by simp [g, h]
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun z => by
    have hev := (continuous_snd.tendsto z).eventually
      (hfin.iInter_compl_mem_nhds (fun i => (hC i).isClosed) z.2)
    by_cases h : ∃ i, z.2 ∈ C i
    · obtain ⟨i, hi⟩ := h
      refine (G i).continuous.continuousAt.congr ?_
      filter_upwards [hev] with w hw
      refine (hg i w fun j hj => ?_).symm
      exact mem_iInter₂.1 hw j (fun hj' => disjoint_left.1 (hCd hj) hj' hi)
    · refine continuousAt_snd.congr ?_
      filter_upwards [hev] with w hw
      exact (hgout w fun j hj => mem_iInter₂.1 hw j (fun hj' => h ⟨j, hj'⟩) hj).symm
  refine ⟨Θ, C, V, k, ⟨⟨g, hgc⟩, fun y => ?_, fun y => ?_⟩, hC, hCV, hV, hpV,
    fun i => inter_subset_left.trans interior_subset, hVd, hΘ, hM, fun i y hy => ?_, hkout,
    fun t y hy => ?_⟩
  · show g (0, y) = y
    by_cases h : ∃ i, y ∈ C i
    · obtain ⟨i, hi⟩ := h
      rw [hg i (0, y) fun j hj hj' => disjoint_left.1 (hCd hj) hj' hi, (G i).apply_zero]
      rfl
    · exact hgout (0, y) fun i hi => h ⟨i, hi⟩
  · show g (1, y) = k y
    by_cases h : ∃ i, y ∈ C i
    · obtain ⟨i, hi⟩ := h
      have hsep : ∀ j, j ≠ i → y ∉ C j := fun j hj hj' => disjoint_left.1 (hCd hj) hj' hi
      rw [hg i (1, y) hsep, (G i).apply_one, hkin i y hsep]
      rfl
    · rw [hgout (1, y) fun i hi => h ⟨i, hi⟩, hkout y fun i hi => h ⟨i, hi⟩]
  · exact hkin i y fun j hj hj' => disjoint_left.1 (hVd hj) (hCV j hj') hy
  · show g (t, y) = y
    by_cases h : ∃ i, y ∈ C i
    · obtain ⟨i, hi⟩ := h
      rw [hg i (t, y) fun j hj hj' => disjoint_left.1 (hCd hj) hj' hi]
      exact hG i t y (.inr (hy.resolve_left fun h => h i hi))
    · exact hgout (t, y) fun i hi => h ⟨i, hi⟩

end FieldTheoryResults.Orbifold
