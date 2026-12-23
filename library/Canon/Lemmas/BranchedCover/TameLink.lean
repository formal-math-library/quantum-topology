/-
Tame links of the 3-sphere are locally flat and do not disconnect the sphere.
-/
import Canon.Lemmas.BranchedCover.Meridian
import Canon.Lemmas.Checks.Knot.CyclicCovers
import Canon.Lemmas.Knot.SolidTorusOpen

/-!
# The complement of a tame link

Let `K i` be finitely many disjoint tame knots of the 3-sphere.  Every point of their union `L` has
arbitrarily small open neighbourhoods that stay connected when `L` is removed.  So the complement of
`L` is connected and dense.  If `L` is a link, the identity of the sphere is a branched covering
over `L`.

## Main results

* `TameLink.exists_isConnected_diff`: the neighbourhoods.
* `TameLink.isConnected_compl`, `TameLink.dense_compl`: the complement.
* `TameLink.isBranchedCoveringOverLink_id`: the identity as a branched covering.
* `TameLink.surjective`: a branched covering over a tame link is onto, unless it is empty.
-/

open Set Topology Metric

namespace TameLink

variable {n : ℕ} {K : Fin n → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- A punctured disc is connected. -/
theorem isConnected_puncturedDisc {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    IsConnected {w : closedBall (0 : ℂ) 1 | (w : ℂ) ≠ 0 ∧ ‖(w : ℂ)‖ < δ} := by
  have h1 : Subtype.val '' {w : closedBall (0 : ℂ) 1 | (w : ℂ) ≠ 0 ∧ ‖(w : ℂ)‖ < δ} =
      (fun q : ℝ × Circle => (q.1 : ℂ) * q.2) '' (Ioo 0 δ ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hwδ⟩, rfl⟩
      refine ⟨(‖(w : ℂ)‖, Circle.exp (w : ℂ).arg), ⟨⟨norm_pos_iff.2 hw, hwδ⟩, mem_univ _⟩, ?_⟩
      simp [Circle.coe_exp]
    · rintro ⟨⟨r, u⟩, ⟨hr, -⟩, rfl⟩
      have hn : ‖(r : ℂ) * u‖ = r := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact ⟨⟨_, mem_closedBall_zero_iff.2 (hn.trans_le (hr.2.le.trans hδ1))⟩,
        ⟨norm_pos_iff.1 (hn.symm ▸ hr.1), hn.trans_lt hr.2⟩, rfl⟩
  have h2 := ((isConnected_Ioo hδ).prod (isConnected_univ (α := Circle))).image
    (fun q : ℝ × Circle => (q.1 : ℂ) * q.2) (by fun_prop)
  rw [← h1] at h2
  exact ⟨h2.nonempty.of_image, IsInducing.subtypeVal.isPreconnected_image.1 h2.isPreconnected⟩

/-- Every point of a tame link has arbitrarily small open neighbourhoods that stay connected when
the link is removed. -/
theorem exists_isConnected_diff (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (ht : ∀ i, Knot.IsTame (K i)) {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ ⋃ i, K i) {V : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hV : V ∈ 𝓝 x) :
    ∃ U ⊆ V, IsOpen U ∧ x ∈ U ∧ IsConnected (U \ ⋃ i, K i) := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  -- a neighbourhood that meets no other component
  set F := ⋃ j : {j // j ≠ i}, K j with hF
  have hFc : IsClosed F := isClosed_iUnion_of_finite fun j =>
    Checks.CyclicCovers.isClosed_of_isTame (ht j)
  have hxF : x ∉ F := fun h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hd j.2) hj hi
  have hW : V ∩ Fᶜ ∈ 𝓝 x := Filter.inter_mem hV (hFc.isOpen_compl.mem_nhds hxF)
  obtain ⟨ν, hν, hνK, -⟩ := ht i
  rw [← hνK] at hi
  obtain ⟨⟨z, w⟩, hw, rfl⟩ := hi
  obtain rfl : w = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hw
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 (hν.continuous.continuousAt hW)
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 hB
  have : LocallyConnectedSpace Circle :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  obtain ⟨A', hA'A, hA'o, hzA', hA'c⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
    this z A hA
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  let O : Set (Circle × closedBall (0 : ℂ) 1) := A' ×ˢ {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < δ}
  have hO : IsOpen O := hA'o.prod (isOpen_lt (by fun_prop) continuous_const)
  have hOW : ν '' O ⊆ V ∩ Fᶜ := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    refine hAB ⟨hA'A ha, hεB ?_⟩
    rw [mem_ball, Subtype.dist_eq, dist_zero_right]
    exact lt_of_lt_of_le hb (min_le_left _ _)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine ⟨ν '' O, hOW.trans inter_subset_left,
    hν.isInducing.isOpen_image_of_subset_interior_range hO ?_,
    ⟨_, ⟨hzA', by simpa using hδ⟩, rfl⟩, ?_⟩
  · refine (image_mono fun p hp => ?_).trans ((Knot.isOpen_image_openSolidTorus_of_chartedSpace
      hν.continuous hν.injective).subset_interior_iff.2 (image_subset_range _ _))
    exact lt_of_lt_of_le (show ‖(p.2 : ℂ)‖ < δ from hp.2) (min_le_right _ _)
  · have hdiff : ν '' O \ ⋃ i, K i =
        ν '' (A' ×ˢ {w : closedBall (0 : ℂ) 1 | (w : ℂ) ≠ 0 ∧ ‖(w : ℂ)‖ < δ}) := by
      ext y
      constructor
      · rintro ⟨⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩, hy⟩
        refine ⟨_, ⟨ha, fun h0 => hy (mem_iUnion.2 ⟨i, ?_⟩), hb⟩, rfl⟩
        rw [← hνK]
        exact ⟨_, h0, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, h0, hb⟩, rfl⟩
        refine ⟨⟨_, ⟨ha, hb⟩, rfl⟩, fun hy => ?_⟩
        obtain ⟨j, hj⟩ := mem_iUnion.1 hy
        rcases eq_or_ne j i with rfl | hji
        · rw [← hνK] at hj
          obtain ⟨q, hq, hqe⟩ := hj
          exact h0 (hν.injective hqe ▸ hq)
        · exact (hOW ⟨_, ⟨ha, hb⟩, rfl⟩).2 (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
    rw [hdiff]
    exact (hA'c.prod (isConnected_puncturedDisc hδ (min_le_right _ _))).image _
      hν.continuous.continuousOn

/-- A tame link is closed. -/
theorem isClosed_iUnion (ht : ∀ i, Knot.IsTame (K i)) : IsClosed (⋃ i, K i) :=
  isClosed_iUnion_of_finite fun i => Checks.CyclicCovers.isClosed_of_isTame (ht i)

/-- The complement of a tame link is dense. -/
theorem dense_compl (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (ht : ∀ i, Knot.IsTame (K i)) : Dense (⋃ i, K i)ᶜ := fun x => by
  by_cases hx : x ∈ ⋃ i, K i
  · refine mem_closure_iff_nhds.2 fun V hV => ?_
    obtain ⟨U, hUV, -, -, hU⟩ := exists_isConnected_diff hd ht hx hV
    exact hU.nonempty.mono (inter_subset_inter_left _ hUV)
  · exact subset_closure hx

/-- The complement of a tame link is connected. -/
theorem isConnected_compl (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (ht : ∀ i, Knot.IsTame (K i)) : IsConnected (⋃ i, K i)ᶜ := by
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨Sphere3.isConnected_univ_sphere.isPreconnected⟩
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Sphere3.isConnected_univ_sphere.nonempty.to_subtype.map Subtype.val
  refine ⟨(dense_compl hd ht).nonempty,
    isPreconnected_compl_of_forall_exists_isPreconnected_diff (isClosed_iUnion ht)
      fun x hx V hV => ?_⟩
  obtain ⟨U, hUV, hUo, hxU, hU⟩ := exists_isConnected_diff hd ht hx hV
  exact ⟨U, hUV, hUo, hxU, hU.nonempty, hU.isPreconnected⟩

/-- A closed map that is a covering off a set with connected dense complement is onto, unless it
misses the complement. -/
theorem surjective_of_isCoveringMapOn {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
    {p : M → S} {L : Set S} (hp : IsClosedMap p) (hc : IsCoveringMapOn p Lᶜ)
    (hL : IsPreconnected Lᶜ) (hd : Dense Lᶜ) (hne : (p ⁻¹' Lᶜ).Nonempty) :
    Function.Surjective p := by
  have hi : ∀ x, p x ∉ L → p x ∈ interior (range p) := fun x hx => by
    rw [mem_interior_iff_mem_nhds, ← hc.isLocalHomeomorphOn.map_nhds_eq hx]
    exact Filter.range_mem_map
  obtain ⟨x, hx⟩ := hne
  have h : Lᶜ ⊆ interior (range p) :=
    hL.subset_left_of_subset_union isOpen_interior hp.isClosed_range.isOpen_compl
      (disjoint_left.2 fun y hy hy' => hy' (interior_subset hy))
      (fun y hy => or_iff_not_imp_right.2 fun hy' => by
        obtain ⟨z, rfl⟩ := not_not.1 hy'
        exact hi z hy) ⟨_, hx, hi x hx⟩
  exact range_eq_univ.1 (univ_subset_iff.1 (hd.closure_eq.symm.trans_subset
    (closure_minimal (h.trans interior_subset) hp.isClosed_range)))

/-- A branched covering over a tame link is onto, unless it is empty. -/
theorem surjective {M : Type*} [TopologicalSpace M] [Nonempty M]
    {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hd : Pairwise fun i j => Disjoint (K i) (K j)) (ht : ∀ i, Knot.IsTame (K i))
    (h : IsBranchedCoveringOverLink (⋃ i, K i) p) : Function.Surjective p :=
  have := h.compactSpace
  surjective_of_isCoveringMapOn h.continuous.isClosedMap h.isCoveringMapOn
    (isConnected_compl hd ht).isPreconnected (dense_compl hd ht) h.dense_preimage_compl.nonempty

/-- The identity of the 3-sphere is a branched covering over every link. -/
theorem isBranchedCoveringOverLink_id (hd : Pairwise fun i j => Disjoint (K i) (K j))
    (ht : ∀ i, Knot.IsTame (K i)) (hL : IsClassicalLink (⋃ i, K i)) :
    IsBranchedCoveringOverLink (⋃ i, K i)
      (id : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  have := Sphere3.locallyConnectedSpace_sphere
  BranchedCover.isBranchedCoveringOverLink_of_finite hL continuous_id Function.surjective_id
    finite_singleton (fun y _ => isEvenlyCovered_id y)
    fun x hx => ⟨fun V => ⟨fun hV => by
      obtain ⟨U, hUV, hUo, hxU, hU⟩ := exists_isConnected_diff hd ht hx hV
      exact ⟨U, ⟨hUo, hxU, hU⟩, hUV⟩,
      fun ⟨U, ⟨hUo, hxU, _⟩, hUV⟩ => Filter.mem_of_superset (hUo.mem_nhds hxU) hUV⟩⟩

end TameLink
