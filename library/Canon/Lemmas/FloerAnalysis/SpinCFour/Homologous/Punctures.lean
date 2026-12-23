/-
Maps without zeros off finitely many points are joined to one off a one-manifold.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.BoundaryArc
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.InteriorArc
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.NoPunctures
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.OneManifoldUnion

/-!
# Punctures on a one-manifold

Let a map from an oriented four-manifold to the quaternions be without zeros off finitely many
interior points of an open set `O`, and `1` off a compact part of `O`.  Then it is joined to `1` off
a compact one-manifold in `O` through these points: an arc in every component of `O` that meets
them, and a one-manifold for the map without zeros which is left.

## Main result

* `FloerAnalysis.exists_joinedOff_one_of_punctures`
-/

open Set
open scoped Quaternion Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- The part of a map in one of two disjoint open sets that contain the places where it is not
`1`. -/
private theorem mulIndicator_part {X : Type*} [TopologicalSpace X] [T2Space X] {U V K : Set X}
    {w : X → ℍ[ℝ]} {P Q : Finset X} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    (hK : IsCompact K) (hKUV : K ⊆ U ∪ V) (hw : ContinuousOn w (P : Set X)ᶜ)
    (h0 : ∀ x ∉ P, w x ≠ 0) (h1 : ∀ x ∉ K, w x = 1) (hQ : ∀ x ∈ P, x ∈ U → x ∈ Q) :
    ContinuousOn (U.mulIndicator w) (Q : Set X)ᶜ ∧ (∀ x ∉ Q, U.mulIndicator w x ≠ 0) ∧
      IsCompact (K \ V) ∧ K \ V ⊆ U ∧ ∀ x ∉ K \ V, U.mulIndicator w x = 1 := by
  refine ⟨fun x hx => ContinuousAt.continuousWithinAt ?_, fun x hx => ?_, hK.diff hV,
    fun x hx => (hKUV hx.1).resolve_right hx.2, fun x hx => ?_⟩
  · by_cases hxU : x ∈ U
    · refine (hw.continuousAt (P.finite_toSet.isClosed.isOpen_compl.mem_nhds
        fun h => hx (hQ x h hxU))).congr ?_
      filter_upwards [hU.mem_nhds hxU] with y hy
      exact (mulIndicator_of_mem hy w).symm
    · refine (continuousAt_const (y := (1 : ℍ[ℝ]))).congr ?_
      by_cases hxV : x ∈ V
      · filter_upwards [hV.mem_nhds hxV] with y hy
        exact (mulIndicator_of_notMem (disjoint_right.1 hUV hy) w).symm
      · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => (hKUV h).elim hxU hxV] with y hy
        by_cases hyU : y ∈ U
        · rw [mulIndicator_of_mem hyU, h1 y hy]
        · rw [mulIndicator_of_notMem hyU]
  · by_cases hxU : x ∈ U
    · rw [mulIndicator_of_mem hxU]
      exact h0 x fun h => hx (hQ x h hxU)
    · rw [mulIndicator_of_notMem hxU]
      exact one_ne_zero
  · by_cases hxU : x ∈ U
    · rw [mulIndicator_of_mem hxU]
      exact h1 x fun h => hx ⟨h, disjoint_left.1 hUV hxU⟩
    · exact mulIndicator_of_notMem hxU w

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

/-- **Punctures on arcs**: off disjoint arcs through them, a map without other zeros is joined to
one without any. -/
theorem exists_arcs (oX : Manifold.Orientation (𝓡∂ 4) X) {P : Finset X} {O : Set X} (hO : IsOpen O)
    (hPO : ↑P ⊆ O) (hPi : ∀ p ∈ P, (𝓡∂ 4).IsInteriorPoint p) {w : X → ℍ[ℝ]}
    (hw : ContinuousOn w (P : Set X)ᶜ) (h0 : ∀ x ∉ P, w x ≠ 0) {K : Set X} (hK : IsCompact K)
    (hKO : K ⊆ O) (h1 : ∀ x ∉ K, w x = 1) :
    ∃ A ⊆ O, IsEmbeddedOneManifold A ∧ ↑P ⊆ A ∧ ∃ w', Continuous w' ∧ (∀ x, w' x ≠ 0) ∧
      JoinedOff O A w w' := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 4) X
  induction P using Finset.strongInduction generalizing O w K with
  | H P ih =>
  rcases P.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact ⟨∅, empty_subset O, ⟨0, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, .of_subsingleton _, (range_eq_empty _).symm⟩, by simp, w,
      by simpa using hw, by simpa using h0, .refl (by simpa using hw) (by simpa using h0)⟩
  -- the component of a point, and the rest
  let U := connectedComponentIn O p
  let V := O \ U
  have hU : IsOpen U := hO.connectedComponentIn
  have hUO : U ⊆ O := connectedComponentIn_subset O p
  have hpU : p ∈ U := mem_connectedComponentIn (hPO hp)
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun x hx =>
    Filter.mem_of_superset (hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx.1))
      fun y hy => ⟨connectedComponentIn_subset O x hy, fun h => hx.2 <| by
        rw [show U = connectedComponentIn O x from
          (connectedComponentIn_eq h).trans (connectedComponentIn_eq hy).symm]
        exact mem_connectedComponentIn hx.1⟩
  have hUV : Disjoint U V := disjoint_sdiff_right
  have hK' : K ⊆ U ∪ V := hKO.trans (union_sdiff_cancel hUO).ge
  obtain ⟨a1, a2, a3, a4, a5⟩ := mulIndicator_part (Q := P.filter (· ∈ U)) hU hV hUV hK hK' hw h0 h1
    fun x hx hxU => Finset.mem_filter.2 ⟨hx, hxU⟩
  obtain ⟨b1, b2, b3, b4, b5⟩ := mulIndicator_part (Q := P.filter (· ∉ U)) hV hU hUV.symm hK
    (hK'.trans (union_comm _ _).le) hw h0 h1 fun x hx hxV => Finset.mem_filter.2 ⟨hx, hxV.2⟩
  obtain ⟨A, hAU, hA, hPA, u, hu, hu0, h⟩ : ∃ A ⊆ U, IsEmbeddedOneManifold A ∧
      ↑(P.filter (· ∈ U)) ⊆ A ∧ ∃ u, Continuous u ∧ (∀ x, u x ≠ 0) ∧
        JoinedOff U A (U.mulIndicator w) u := by
    have hPU : ↑(P.filter (· ∈ U)) ⊆ U := fun x hx => (Finset.mem_filter.1 hx).2
    by_cases hb : ∃ b ∈ U, (𝓡∂ 4).IsBoundaryPoint b
    · obtain ⟨b, hbU, hb⟩ := hb
      exact exists_arc_of_boundary hU isPreconnected_connectedComponentIn hbU hb hPU
        (fun x hx => hPi x (Finset.mem_filter.1 hx).1) a1 a2
    · exact exists_arc_of_interior oX hU isPreconnected_connectedComponentIn
        (fun x hx => ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint x).resolve_right
          fun h => hb ⟨x, hx, h⟩) ⟨p, Finset.mem_filter.2 ⟨hp, hpU⟩⟩ hPU a1 a2 a3 a4 a5
  obtain ⟨A', hAV, hA', hPA', u', hu', hu0', h'⟩ := ih (P.filter (· ∉ U))
    (Finset.filter_ssubset.2 ⟨p, hp, not_not.2 hpU⟩) hV
    (fun x hx => ⟨hPO (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩)
    (fun x hx => hPi x (Finset.mem_filter.1 hx).1) b1 b2 b3 b4 b5
  have hUVw : U.mulIndicator w * V.mulIndicator w = w :=
    (mulIndicator_union_of_disjoint hUV w).symm.trans
      (mulIndicator_eq_self.2 fun x hx => hK' (by_contra fun h => hx (h1 x h)))
  refine ⟨A ∪ A', union_subset (hAU.trans hUO) (hAV.trans sdiff_subset),
    hA.union hA' (hUV.mono hAU hAV), fun x hx => ?_, u * u', hu.mul hu',
    fun x => mul_ne_zero (hu0 x) (hu0' x), ?_⟩
  · by_cases hxU : x ∈ U
    · exact .inl (hPA (Finset.mem_filter.2 ⟨hx, hxU⟩))
    · exact .inr (hPA' (Finset.mem_filter.2 ⟨hx, hxU⟩))
  · exact hUVw ▸ (h.mono hUO subset_union_left).mul (h'.mono sdiff_subset subset_union_right)

/-- **Punctures on a one-manifold**: off a one-manifold through them, a map without other zeros is
joined to `1`. -/
theorem exists_joinedOff_one_of_punctures (oX : Manifold.Orientation (𝓡∂ 4) X) {O : Set X}
    (hO : IsOpen O) {P : Finset X} (hPO : ↑P ⊆ O) (hPi : ∀ p ∈ P, (𝓡∂ 4).IsInteriorPoint p)
    {w : X → ℍ[ℝ]} (hw : ContinuousOn w (P : Set X)ᶜ) (h0 : ∀ x ∉ P, w x ≠ 0) {K : Set X}
    (hK : IsCompact K) (hKO : K ⊆ O) (h1 : ∀ x ∉ K, w x = 1) :
    ∃ C ⊆ O, IsEmbeddedOneManifold C ∧ ↑P ⊆ C ∧ JoinedOff O C w 1 := by
  obtain ⟨A, hAO, hA, hPA, w', hw', h0', h⟩ := exists_arcs oX hO hPO hPi hw h0 hK hKO h1
  obtain ⟨K', H, hK', hKO', hH, h2⟩ := id h
  obtain ⟨C, hCO, hC, hAC, h3⟩ := exists_joinedOff_one oX hO hA hw' h0'
    ((hK.union hK').union hA.isCompact) (union_subset (union_subset hKO hKO') hAO) fun x hx => by
      simp only [mem_union, not_or] at hx
      obtain ⟨-, h4, h5⟩ := h2 x hx.2
      exact h4.symm.trans (((h5 1 (by simp)).2 hx.1.2).trans (h1 x hx.1.1))
  exact ⟨A ∪ C, union_subset hAO hCO, hA.union hC hAC, hPA.trans subset_union_left,
    (h.mono subset_rfl subset_union_left).trans (h3.mono subset_rfl subset_union_right)⟩

end FloerAnalysis
