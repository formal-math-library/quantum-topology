/-
Decorated manifolds look like books near their strata of codimension at most two.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.BookSides
import Canon.Lemmas.DefectTQFT.SmoothBord.LocalProducts

/-!
# Decorated manifolds as books

The neighbourhoods that adjacency maps allow are books near the points of codimension at most two.
So are decorated closed manifolds, and decorated bordisms, whose ends are those of the products of
books with the half line.

## Main results

* `DefectTQFT.isBookAt_of_mem_models`
* `DefectTQFT.DecoratedClosed.isBookAt`, `DefectTQFT.DecoratedBord.isBookAt`
-/

open Set Filter Topology OrientedStratified OrientedStratified.Stratification CutOpen SignedModel

noncomputable section

universe u v

namespace DefectTQFT

variable {n : ℕ}

/-- The models have at most one point in the first step. -/
theorem skeleton_zero_subset_of_mem_models {L : Fin (n + 1) → Type v}
    {F : (adjacencyLevel n).Maps L} {T : Decorated fullSpace L (Euc n)}
    (hT : T ∈ (adjacencyLevel n).models F) : T.skeleton 0 ⊆ {0} := by
  cases n with
  | zero => exact fun x _ => Subsingleton.elim x 0
  | succ n =>
    rcases hT with ⟨T', hT', rfl⟩ | ⟨a, ε, S, hS, rfl⟩
    · exact fun x hx => hx.elim
    · exact fun x hx => hx

/-- A compact modelled manifold has finitely many points in the first step. -/
theorem finite_skeleton_zero {L : Fin (n + 1) → Type v} {F : (adjacencyLevel n).Maps L} {X : Type}
    [TopologicalSpace X] [CompactSpace X] {S : Decorated fullSpace L X}
    (hS : ∀ x, S.IsModelledAt ((adjacencyLevel n).models F) x) : (S.skeleton 0).Finite := by
  rw [← univ_inter (S.skeleton 0)]
  refine isCompact_univ.induction_on (p := fun A => (A ∩ S.skeleton 0).Finite) (by simp)
    (fun A B hAB hB => hB.subset (inter_subset_inter_left _ hAB))
    (fun A B hA hB => by rw [union_inter_distrib_right]; exact hA.union hB) fun x _ => ?_
  obtain ⟨T, hT, f, hf, hx, h⟩ := hS x
  rw [nhdsWithin_univ]
  refine ⟨range f, hf.isOpen_range.mem_nhds hx, (finite_singleton (f 0)).subset ?_⟩
  rintro _ ⟨⟨y, rfl⟩, hy⟩
  exact congrArg f (skeleton_zero_subset_of_mem_models hT (((h y).1.2.1.self_of_nhds 0).1 hy))

/-- The models are books near the points of codimension at most two. -/
theorem isBookAt_of_mem_models {L : Fin (n + 1) → Type v} {F : (adjacencyLevel n).Maps L}
    {T : Decorated fullSpace L (Euc n)} (hT : T ∈ (adjacencyLevel n).models F) {x : Euc n}
    (hx : ∀ i, x ∈ T.skeleton i → n ≤ i + 2) : IsBookAt ∅ T.skeleton n x := by
  induction n with
  | zero =>
    have h (i : ℕ) : T.skeleton i = univ :=
      eq_univ_of_univ_subset (T.skeleton_top.superset.trans (T.monotone i.zero_le))
    rw [← Subsingleton.elim 0 x]
    exact .inner .point .id (fun _ => id) fun i y => iff_of_true (h i ▸ trivial) trivial
  | succ n ih =>
    rcases hT with ⟨T', hT', rfl⟩ | ⟨a, ε, S, hS, rfl⟩
    · obtain ⟨⟨x, t⟩, rfl⟩ := (eucProdHomeomorph n).symm.surjective x
      have hG (j : ℕ) (p : Euc n × (univ : Set ℝ)) : (eucProdHomeomorph n).symm p ∈
          T'.lineCylinder.skeleton j ↔ p ∈ prodSkeleton T'.skeleton univ j :=
        iff_of_eq (congrArg (· ∈ prodSkeleton T'.skeleton univ j)
          ((eucProdHomeomorph n).apply_symm_apply p))
      refine ((ih hT' fun i hi => ?_).prodLine t).map (eucProdHomeomorph n).symm.isOpenEmbedding
        (fun _ => Iff.rfl) hG
      have := hx (i + 1) ((hG _ _).2 hi)
      omega
    · rcases eq_or_ne x 0 with rfl | h0
      · have hn := hx 0 rfl
        obtain hn : n = 0 ∨ n = 1 := by omega
        rcases hn with rfl | rfl
        · have h : S.1.skeleton = fun _ => univ := funext fun i =>
            eq_univ_of_univ_subset (S.1.skeleton_top.superset.trans (S.1.monotone i.zero_le))
          exact .inner .wall .id (fun _ => id)
            fun i y => iff_of_eq (congrArg (y ∈ coneSkeleton · i) h)
        · have h : S.1.skeleton = fun i => {p | i = 0 → p ∈ S.1.skeleton 0} := funext fun i => by
            ext p
            refine ⟨fun hp hi => hi ▸ hp, fun hp => ?_⟩
            rcases i.eq_zero_or_pos with rfl | hi
            · exact hp rfl
            · exact S.1.monotone hi (S.1.skeleton_top.superset trivial)
          exact .inner (.pages (finite_skeleton_zero S.2.2.2.2)) .id (fun _ => id)
            fun i y => iff_of_eq (congrArg (y ∈ coneSkeleton · i) h)
      · obtain ⟨T', hT', f, hf, ⟨y, hy⟩, h⟩ := S.2.2.2.2 (direction x h0)
        have hG (j : ℕ) (p : UnitSphere n × (univ : Set ℝ)) : Real.exp p.2.1 • (p.1 : Euc (n + 1)) ∈
            (S.1.cone a ε).skeleton j ↔ p ∈ prodSkeleton S.1.skeleton univ j := by
          cases j with
          | zero => exact iff_of_false (exp_smul_ne_zero _ _) id
          | succ j =>
            refine ⟨fun h => ?_, fun h _ => ?_⟩
            · have := h (exp_smul_ne_zero _ _)
              rwa [direction_exp_smul] at this
            · rwa [direction_exp_smul]
        have hx' : Real.exp (Real.log ‖x‖) • (f y : Euc (n + 1)) = x := by
          rw [hy]
          simp [direction, smul_smul, Real.exp_log (norm_pos_iff.2 h0), h0]
        rw [← hx'] at hx ⊢
        have hf' (j z) := (h z).1.2.1.self_of_nhds j
        refine (((ih hT' fun i hi => ?_).map hf (E' := ∅) (fun _ => Iff.rfl) hf').prodLine
          ⟨_, trivial⟩).map isOpenEmbedding_exp_smul (fun _ => Iff.rfl) hG
        have := hx (i + 1) ((hG _ (f y, ⟨_, trivial⟩)).2 ((hf' i y).2 hi))
        omega

variable {L : Fin (n + 2) → Type u} {F : (adjacencyLevel.{u} (n + 1)).Maps L}

/-- A decorated closed manifold is a book near the points of codimension at most two. -/
theorem DecoratedClosed.isBookAt (M : DecoratedClosed F) {x : M.carrier}
    (hx : ∀ i, x ∈ M.strat.skeleton i → n ≤ i + 2) : IsBookAt ∅ M.strat.skeleton n x := by
  obtain ⟨_, ⟨T, hT, rfl⟩, f, hf, ⟨y, rfl⟩, h⟩ := M.isLabelledAt x
  have hG (j z) := (h z).1.2.1.self_of_nhds j
  exact (isBookAt_of_mem_models hT fun i hi => hx i ((hG i y).2 hi)).map hf (fun _ => Iff.rfl) hG

theorem compl_interior_prodHalf {X : Type} [TopologicalSpace X] (S : Stratification fullSpace n X) :
    S.prodHalf.interiorᶜ = bottom X :=
  Set.ext fun p => (not_congr (mem_interior_prodHalf_iff S p)).trans
    (not_lt.trans ⟨fun h => le_antisymm h p.2.2, le_of_eq⟩)

/-- A decorated bordism is a book, or at its ends the product of a book with the half line, near the
points of codimension at most two. -/
theorem DecoratedBord.isBookAt {M N : DecoratedClosed F} (B : DecoratedBord M N) {x : B.carrier}
    (hx : ∀ i, x ∈ B.strat.skeleton i → n + 1 ≤ i + 2) :
    IsBookAt B.strat.interiorᶜ B.strat.skeleton (n + 1) x := by
  by_cases hi : x ∈ B.strat.interior
  · obtain ⟨_, ⟨T, hT, rfl⟩, f, hf, ⟨y, rfl⟩, h⟩ := B.isLabelledAt x hi
    have hG (j z) := (h z).1.2.1.self_of_nhds j
    refine (isBookAt_of_mem_models hT fun i hi => hx i ((hG i y).2 hi)).map hf
      (fun z => iff_of_false ?_ id) hG
    exact not_not.2 ((mem_interior_iff_of_isOrientedIsoAt (h z).1).2 (mem_interior_toHalf _ z))
  · rcases B.boundary_eq.subset hi with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have hG (j p) := (B.inCollar.isOrientedIsoAt p).2.1.self_of_nhds j
      refine (M.isBookAt fun i hi => ?_).prodHalf.map B.inCollar.isOpenEmbedding (fun p => ?_) hG
      · have := hx (i + 1) ((hG _ _).2 hi)
        omega
      · rw [← compl_interior_prodHalf M.strat]
        exact not_congr (mem_interior_iff_of_isOrientedIsoAt (B.inCollar.isOrientedIsoAt p))
    · have hG (j p) := (B.outCollar.isOrientedIsoAt p).2.1.self_of_nhds j
      refine (N.isBookAt fun i hi => ?_).prodHalf.map B.outCollar.isOpenEmbedding (fun p => ?_) hG
      · have := hx (i + 1) ((hG _ _).2 hi)
        omega
      · rw [← compl_interior_prodHalf N.strat, ← interior_rev N.strat.prodHalf]
        exact not_congr (mem_interior_iff_of_isOrientedIsoAt (B.outCollar.isOrientedIsoAt p))

end DefectTQFT
