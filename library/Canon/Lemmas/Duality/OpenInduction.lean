import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Induction over the open subsets of a space with charts in a normed space

Statements on all open subsets of a manifold are often proved by a Mayer–Vietoris induction: first
for convex open subsets of charts, then for finite unions, then for all open sets by a passage to
the limit.  This file isolates the point-set part of that scheme.

* `Set.induction_sUnion_of_inter_mem`: a property of open sets that holds on a family stable under
  binary intersections, passes to a union `U ∪ V` when it holds for `U`, `V` and `U ∩ V`, and passes
  to directed unions, holds for every union of members of the family.
* `IsOpen.induction_of_charts`: for a space `M` covered by the sources of a family of charts with
  values in a real normed space, such a property holds for all open subsets of `M` as soon as it
  holds for the open subsets of the source of a chart of the family which the chart maps onto a
  convex set.
-/

open Set

/-- **Mayer–Vietoris induction on a family of open sets.**  Let `B` be a family of open sets that is
stable under binary intersections.  A property `P` of sets that holds for the empty set and for the
members of `B`, that holds for `U ∪ V` whenever `U` and `V` are open and it holds for `U`, `V` and
`U ∩ V`, and that passes to unions of non-empty directed families of open sets, holds for every
union of members of `B`. -/
theorem Set.induction_sUnion_of_inter_mem {X : Type*} [TopologicalSpace X] {P : Set X → Prop}
    {B : Set (Set X)} (hBopen : ∀ U ∈ B, IsOpen U) (hBinter : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B)
    (hempty : P ∅) (hbase : ∀ U ∈ B, P U)
    (hunion : ∀ U V : Set X, IsOpen U → IsOpen V → P U → P V → P (U ∩ V) → P (U ∪ V))
    (hdir : ∀ S : Set (Set X), S.Nonempty → DirectedOn (· ⊆ ·) S → (∀ U ∈ S, IsOpen U) →
      (∀ U ∈ S, P U) → P (⋃₀ S))
    {T : Set (Set X)} (hT : T ⊆ B) : P (⋃₀ T) := by
  classical
  -- finite unions, by induction on the number of members
  have hfin : ∀ (k : ℕ) (F : Finset (Set X)), F.card ≤ k → (F : Set (Set X)) ⊆ B →
      P (⋃₀ (F : Set (Set X))) := by
    intro k
    induction k with
    | zero =>
      intro F hF _
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hF)]
      simpa using hempty
    | succ k ih =>
      intro F hF hFB
      rcases F.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · simpa using hempty
      have hFa : F = insert a (F.erase a) := (Finset.insert_erase ha).symm
      have hcard : (F.erase a).card ≤ k := by
        rw [Finset.card_erase_of_mem ha]
        exact Nat.sub_le_iff_le_add.2 hF
      have hsub : ((F.erase a : Finset (Set X)) : Set (Set X)) ⊆ B := fun U hU =>
        hFB (Finset.mem_of_mem_erase hU)
      have hopen : IsOpen (⋃₀ ((F.erase a : Finset (Set X)) : Set (Set X))) :=
        isOpen_sUnion fun U hU => hBopen U (hsub hU)
      have hinter : a ∩ ⋃₀ ((F.erase a : Finset (Set X)) : Set (Set X)) =
          ⋃₀ (((F.erase a).image (a ∩ ·) : Finset (Set X)) : Set (Set X)) := by
        ext x
        simp only [mem_inter_iff, mem_sUnion, Finset.mem_coe, Finset.mem_image]
        constructor
        · rintro ⟨hxa, U, hU, hxU⟩
          exact ⟨a ∩ U, ⟨U, hU, rfl⟩, hxa, hxU⟩
        · rintro ⟨_, ⟨U, hU, rfl⟩, hxa, hxU⟩
          exact ⟨hxa, U, hU, hxU⟩
      rw [hFa, Finset.coe_insert, sUnion_insert]
      refine hunion _ _ (hBopen a (hFB ha)) hopen (hbase a (hFB ha)) (ih _ hcard hsub) ?_
      rw [hinter]
      refine ih _ (Finset.card_image_le.trans hcard) fun V hV => ?_
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hV)
      exact hBinter a (hFB ha) U (hsub hU)
  -- arbitrary unions are directed unions of finite ones
  let S : Set (Set X) :=
    {V | ∃ F : Finset (Set X), (F : Set (Set X)) ⊆ T ∧ V = ⋃₀ (F : Set (Set X))}
  have hST : ⋃₀ S = ⋃₀ T := by
    refine subset_antisymm (sUnion_subset ?_) (sUnion_subset fun U hU => ?_)
    · rintro _ ⟨F, hF, rfl⟩
      exact sUnion_subset_sUnion hF
    · refine subset_sUnion_of_mem ⟨{U}, by simpa using hU, by simp⟩
  rw [← hST]
  refine hdir S ⟨∅, ∅, by simp, by simp⟩ ?_ ?_ ?_
  · rintro _ ⟨F, hF, rfl⟩ _ ⟨F', hF', rfl⟩
    refine ⟨_, ⟨F ∪ F', by simpa using ⟨hF, hF'⟩, rfl⟩, ?_, ?_⟩
    · exact sUnion_subset_sUnion (by simp)
    · exact sUnion_subset_sUnion (by simp)
  · rintro _ ⟨F, hF, rfl⟩
    exact isOpen_sUnion fun U hU => hBopen U (hT (hF hU))
  · rintro _ ⟨F, hF, rfl⟩
    exact hfin F.card F le_rfl (hF.trans hT)

/-- **Induction over the open subsets of a space with charts in a normed space.**  Let the sources
of a family `𝒜` of charts of `M` with values in a real normed space cover `M`, and let `P` be a
property of subsets of `M` such that

* `P ∅` holds, and `P U` holds for every open subset `U` of the source of a chart `e ∈ 𝒜` which
  `e` maps onto a convex set;
* `P (U ∪ V)` holds whenever `U` and `V` are open and `P U`, `P V`, `P (U ∩ V)` hold;
* `P (⋃₀ S)` holds for every non-empty family `S` of open sets, directed by inclusion, with `P U`
  for all `U ∈ S`.

Then `P U` holds for every open subset `U` of `M`. -/
theorem IsOpen.induction_of_charts {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {𝒜 : Set (OpenPartialHomeomorph M E)}
    (h𝒜 : ∀ x : M, ∃ e ∈ 𝒜, x ∈ e.source) {P : Set M → Prop} (hempty : P ∅)
    (hbase : ∀ e ∈ 𝒜, ∀ U : Set M, IsOpen U → U ⊆ e.source → Convex ℝ (e '' U) → P U)
    (hunion : ∀ U V : Set M, IsOpen U → IsOpen V → P U → P V → P (U ∩ V) → P (U ∪ V))
    (hdir : ∀ S : Set (Set M), S.Nonempty → DirectedOn (· ⊆ ·) S → (∀ U ∈ S, IsOpen U) →
      (∀ U ∈ S, P U) → P (⋃₀ S))
    {U : Set M} (hU : IsOpen U) : P U := by
  -- open subsets of the source of a chart
  have hchart : ∀ e ∈ 𝒜, ∀ W : Set M, IsOpen W → W ⊆ e.source → P W := by
    intro e he W hW hWe
    let B : Set (Set M) := {C | IsOpen C ∧ C ⊆ W ∧ Convex ℝ (e '' C)}
    have hcover : ⋃₀ B = W := by
      refine subset_antisymm (sUnion_subset fun C hC => hC.2.1) fun x hx => ?_
      have hopen : IsOpen (e '' W) := e.isOpen_image_of_subset_source hW hWe
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (e x) (mem_image_of_mem e hx)
      refine ⟨W ∩ e ⁻¹' Metric.ball (e x) r,
        ⟨(e.continuousOn.mono hWe).isOpen_inter_preimage hW Metric.isOpen_ball,
          inter_subset_left, ?_⟩, hx, Metric.mem_ball_self hr⟩
      have himage : e '' (W ∩ e ⁻¹' Metric.ball (e x) r) = Metric.ball (e x) r := by
        refine subset_antisymm ?_ fun y hy => ?_
        · rintro _ ⟨w, ⟨-, hw⟩, rfl⟩
          exact hw
        · obtain ⟨w, hw, rfl⟩ := hball hy
          exact ⟨w, ⟨hw, hy⟩, rfl⟩
      rw [himage]
      exact convex_ball _ _
    rw [← hcover]
    refine Set.induction_sUnion_of_inter_mem (B := B) (fun C hC => hC.1) ?_ hempty
      (fun C hC => hbase e he C hC.1 (hC.2.1.trans hWe) hC.2.2) hunion hdir subset_rfl
    rintro C ⟨hCo, hCW, hCc⟩ C' ⟨hCo', hCW', hCc'⟩
    refine ⟨hCo.inter hCo', inter_subset_left.trans hCW, ?_⟩
    rw [image_inter_on fun x hx y hy hxy => e.injOn (hWe (hCW' hx)) (hWe (hCW hy)) hxy]
    exact hCc.inter hCc'
  -- all open sets
  let B : Set (Set M) := {W | IsOpen W ∧ W ⊆ U ∧ ∃ e ∈ 𝒜, W ⊆ e.source}
  have hcover : ⋃₀ B = U := by
    refine subset_antisymm (sUnion_subset fun W hW => hW.2.1) fun x hx => ?_
    obtain ⟨e, he, hxe⟩ := h𝒜 x
    exact ⟨e.source ∩ U, ⟨e.open_source.inter hU, inter_subset_right, e, he, inter_subset_left⟩,
      hxe, hx⟩
  rw [← hcover]
  refine Set.induction_sUnion_of_inter_mem (B := B) (fun W hW => hW.1) ?_ hempty
    (fun W hW => ?_) hunion hdir subset_rfl
  · rintro W ⟨hWo, hWU, e, he, hWe⟩ W' ⟨hWo', -, -⟩
    exact ⟨hWo.inter hWo', inter_subset_left.trans hWU, e, he, inter_subset_left.trans hWe⟩
  · obtain ⟨hWo, -, e, he, hWe⟩ := hW
    exact hchart e he W hWo hWe
