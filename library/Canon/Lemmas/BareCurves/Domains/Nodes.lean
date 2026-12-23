/-
Surfaces with changed coordinates and glued points.
-/
import Canon.Lemmas.BareCurves.Domains.Small
import Canon.Lemmas.StableMappingClass.Moduli.Covers.GenericExistence

/-!
# Gluing points of a surface

The components of a compact Riemann surface are joined by gluing finitely many pairs of points.  The
glued surfaces with changed coordinates converge to it when the change becomes small.

## Main results

* `BareCurves.exists_connected_gluing`: pairs of points that join the components.
* `BareCurves.CoordinateChange.isCurveLimit`: the convergence.
-/

open Filter Metric Set StableMappingClass.Moduli Topology
open scoped ContDiff Manifold

noncomputable section

namespace BareCurves

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- **The components are joined** by gluing finitely many pairs of points off a given finite set. -/
theorem exists_connected_gluing [CompactSpace X] [Nonempty X] (A : Finset X) :
    ∃ (κ : Type) (_ : Fintype κ) (b : κ × Bool → X), Function.Injective b ∧ (∀ q, b q ∉ A) ∧
      ConnectedSpace (Quot fun x y => ∃ k, (b (k, false), b (k, true)) = (x, y)) := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ X
  have : Finite (ConnectedComponents X) := finite_of_compact_of_discrete
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {K : ConnectedComponents X // K ≠ x₀}
  obtain ⟨P, hPA, hP⟩ := exists_finset_ncard_component A (n + 1)
  have h1 (x : X) : (P.filter (· ∈ connectedComponent x)).card =
      ((P : Set X) ∩ connectedComponent x).ncard := by
    rw [← ncard_coe_finset, Finset.coe_filter]
    rfl
  -- the points on the first component
  obtain ⟨a⟩ : Nonempty (Fin n ↪ (P.filter (· ∈ connectedComponent x₀) : Finset X)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin, Fintype.card_coe, h1]
      exact (Nat.le_succ n).trans (hP x₀))
  -- one point on each other component
  have h2 (j : Fin n) : ∃ y ∈ P, ConnectedComponents.mk y = (e.symm j).1 := by
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (e.symm j).1
    obtain ⟨y, hy⟩ := (nonempty_of_ncard_ne_zero
      ((Nat.succ_pos n).trans_le (hP x)).ne')
    exact ⟨y, hy.1, (ConnectedComponents.coe_eq_coe'.2 hy.2).trans hx⟩
  choose b hb hb' using h2
  have ha (j : Fin n) : (a j : X) ∈ P ∧ (a j : X) ∈ connectedComponent x₀ :=
    Finset.mem_filter.1 (a j).2
  have h3 (i j : Fin n) : (a i : X) ≠ b j := fun h => (e.symm j).2 <| by
    rw [← hb' j, ← h]
    exact ConnectedComponents.coe_eq_coe'.2 (ha i).2
  refine ⟨Fin n, inferInstance, fun q => if q.2 then b q.1 else a q.1, ?_, fun q => ?_, ?_⟩
  · rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h <;>
      simp only [Bool.false_eq_true, if_false, if_true] at h
    · rw [a.injective (Subtype.ext h)]
    · exact (h3 i j h).elim
    · exact (h3 j i h.symm).elim
    · have h4 := congrArg ConnectedComponents.mk h
      rw [hb', hb'] at h4
      rw [e.symm.injective (Subtype.ext h4)]
  · rcases q with ⟨j, _ | _⟩
    · exact Finset.disjoint_left.1 hPA (ha j).1
    · exact Finset.disjoint_left.1 hPA (hb j)
  · set r := fun x y : X => ∃ k : Fin n, ((a k : X), b k) = (x, y)
    have hr (x : X) : IsPreconnected (Quot.mk r '' connectedComponent x) :=
      isPreconnected_connectedComponent.image _ continuous_quot_mk.continuousOn
    have h4 (x : X) : IsPreconnected
        (Quot.mk r '' connectedComponent x₀ ∪ Quot.mk r '' connectedComponent x) := by
      by_cases hx : (x : ConnectedComponents X) = x₀
      · rw [ConnectedComponents.coe_eq_coe.1 hx, union_self]
        exact hr x₀
      · set j := e ⟨x, hx⟩
        have h5 : ConnectedComponents.mk (b j) = x := by rw [hb', e.symm_apply_apply]
        exact (hr x₀).union _ (mem_image_of_mem _ (ha j).2)
          ⟨b j, ConnectedComponents.coe_eq_coe'.1 h5, (Quot.sound ⟨j, rfl⟩).symm⟩ (hr x)
    have h5 := isPreconnected_iUnion (s := fun x : X => _) ⟨Quot.mk r x₀, mem_iInter.2 fun x =>
      Or.inl (mem_image_of_mem _ mem_connectedComponent)⟩ h4
    have h6 : (⋃ x, Quot.mk r '' connectedComponent x₀ ∪ Quot.mk r '' connectedComponent x) =
        univ := eq_univ_of_forall fun z => by
      obtain ⟨x, rfl⟩ := Quot.exists_rep z
      exact mem_iUnion.2 ⟨x, Or.inr (mem_image_of_mem _ mem_connectedComponent)⟩
    have : PreconnectedSpace (Quot r) := ⟨h6 ▸ h5⟩
    have h7 : ConnectedSpace (Quot r) := ⟨⟨Quot.mk r x₀⟩⟩
    exact h7

/-- A small closed disc. -/
theorem exists_closedDisc [T2Space X] (x : X) {V : Set X} (hV : V ∈ 𝓝 x) :
    ∃ D R : Set X, IsClosed D ∧ IsPreconnected D ∧ x ∈ D ∧ D ⊆ V ∧ ¬ IsOpen D ∧ IsCompact R ∧
      R.Nonempty ∧ R ⊆ D \ {x} ∧ frontier D ⊆ R := by
  set φ := chartAt ℂ x
  have hx := mem_chart_source ℂ x
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (φ.open_target.mem_nhds
    (φ.map_source hx)) ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds
      (by rwa [φ.left_inv hx])))
  have ht : closedBall (φ x) r ⊆ φ.target := fun w hw => (hrV hw).1
  have hD : IsClosed (φ.symm '' closedBall (φ x) r) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (φ.continuousOn_symm.mono ht)).isClosed
  refine ⟨φ.symm '' closedBall (φ x) r, φ.symm '' sphere (φ x) r, hD,
    (convex_closedBall _ _).isPreconnected.image _ (φ.continuousOn_symm.mono ht),
    ⟨φ x, mem_closedBall_self hr.le, φ.left_inv hx⟩, image_subset_iff.2 fun w hw => (hrV hw).2,
    fun ho => ?_, (isCompact_sphere _ _).image_of_continuousOn
      (φ.continuousOn_symm.mono (sphere_subset_closedBall.trans ht)),
    (NormedSpace.sphere_nonempty.2 hr.le).image _, ?_, ?_⟩
  · have h1 := φ.isOpen_image_of_subset_source ho (by
      rintro _ ⟨w, hw, rfl⟩
      exact φ.map_target (ht hw))
    rw [image_image, image_congr fun w hw => φ.right_inv (ht hw), image_id'] at h1
    have h2 := IsClopen.eq_univ ⟨isClosed_closedBall, h1⟩ ⟨φ x, mem_closedBall_self hr.le⟩
    exact (NormedSpace.unbounded_univ ℝ ℂ) (h2 ▸ isBounded_closedBall)
  · rintro _ ⟨w, hw, rfl⟩
    refine ⟨mem_image_of_mem _ (sphere_subset_closedBall hw), fun h => ?_⟩
    have h1 : w = φ x := by rw [← φ.right_inv (ht (sphere_subset_closedBall hw)), h]
    exact ne_of_mem_sphere hw hr.ne' h1
  · rw [hD.frontier_eq]
    rintro _ ⟨⟨w, hw, rfl⟩, hw'⟩
    refine ⟨w, (mem_closedBall.1 hw).eq_or_lt.resolve_right fun h => hw' ?_, rfl⟩
    exact mem_interior.2 ⟨_, image_mono ball_subset_closedBall, φ.isOpen_image_symm_of_subset_target
      isOpen_ball (ball_subset_closedBall.trans ht), mem_image_of_mem _ h⟩

/-- Small closed discs round two glued points are a linked piece. -/
theorem exists_isLinkedPiece [T2Space X] {κ : Type*} [Finite κ] {b : κ × Bool → X}
    (hb : Function.Injective b) (k : κ) {V₀ V₁ : Set X} (h₀ : V₀ ∈ 𝓝 (b (k, false)))
    (h₁ : V₁ ∈ 𝓝 (b (k, true))) :
    ∃ R₀ R₁ N : Set X, IsCompact R₀ ∧ IsCompact R₁ ∧ R₀.Nonempty ∧ R₁.Nonempty ∧
      R₀ ⊆ V₀ \ range b ∧ R₁ ⊆ V₁ \ range b ∧ N ⊆ V₀ ∪ V₁ ∧ ∀ E, Disjoint N E →
        IsLinkedPiece (fun k => (b (k, false), b (k, true))) R₀ R₁ E N := by
  obtain ⟨U, hU, hdis⟩ := (finite_range b).t2_separation
  have hne : b (k, false) ≠ b (k, true) := hb.ne (by simp)
  obtain ⟨D₀, R₀, hD₀, hc₀, hx₀, hV₀, ho₀, hR₀, hn₀, hs₀, hf₀⟩ := exists_closedDisc _
    (inter_mem h₀ ((hU (b (k, false))).2.mem_nhds (hU _).1))
  obtain ⟨D₁, R₁, hD₁, hc₁, hx₁, hV₁, ho₁, hR₁, hn₁, hs₁, hf₁⟩ := exists_closedDisc _
    (inter_mem h₁ ((hU (b (k, true))).2.mem_nhds (hU _).1))
  have h2 {q q' : κ × Bool} (h : b q' ∈ U (b q)) : q' = q := by
    by_contra hq
    exact Set.disjoint_left.1 (hdis (mem_range_self q') (mem_range_self q) (hb.ne hq)) (hU _).1 h
  have h3 : Disjoint D₀ D₁ :=
    (hdis (mem_range_self _) (mem_range_self _) hne).mono (fun y hy => (hV₀ hy).2)
      fun y hy => (hV₁ hy).2
  have hoff {D R : Set X} {q : κ × Bool} {V : Set X} (hV : D ⊆ V ∩ U (b q))
      (hs : R ⊆ D \ {b q}) : R ⊆ V \ range b := by
    refine fun y hy => ⟨(hV (hs hy).1).1, ?_⟩
    rintro ⟨q', rfl⟩
    exact (hs hy).2 (congrArg b (h2 (hV (hs hy).1).2))
  have hmem (q : κ × Bool) (hq : b q ∈ D₀ ∪ D₁) : q.1 = k :=
    hq.elim (fun h => congrArg Prod.fst (h2 (hV₀ h).2)) fun h => congrArg Prod.fst (h2 (hV₁ h).2)
  refine ⟨R₀, R₁, D₀ ∪ D₁, hR₀, hR₁, hn₀, hn₁, hoff hV₀ hs₀, hoff hV₁ hs₁, union_subset_union
    (fun y hy => (hV₀ hy).1) fun y hy => (hV₁ hy).1, fun E hE => ⟨hD₀.union hD₁, fun k' => ?_,
    fun A hA hAc hAc' hAk => ?_, ?_, ?_, fun y hy => Or.inl (hs₀ hy).1,
    fun y hy => Or.inr (hs₁ hy).1, hE⟩⟩
  · constructor <;> intro h <;> obtain rfl : k' = k := hmem _ h
    exacts [Or.inr hx₁, Or.inl hx₀]
  · have h4 {D : Set X} (hD : IsPreconnected D) (hDN : D ⊆ D₀ ∪ D₁) :
        D ⊆ A ∨ D ⊆ (D₀ ∪ D₁) \ A := by
      refine isPreconnected_iff_subset_of_disjoint_closed.1 hD _ _ hAc hAc' (fun y hy => ?_) ?_
      · by_cases hyA : y ∈ A
        exacts [Or.inl hyA, Or.inr ⟨hDN hy, hyA⟩]
      · rw [inter_sdiff_self, inter_empty]
    rcases h4 hc₀ subset_union_left, h4 hc₁ subset_union_right with ⟨h5 | h5, h6 | h6⟩
    · exact Or.inr (hA.antisymm (union_subset h5 h6))
    · exact ((h6 hx₁).2 ((hAk k).1 (h5 hx₀))).elim
    · exact ((h5 hx₀).2 ((hAk k).2 (h6 hx₁))).elim
    · exact Or.inl (eq_empty_of_forall_notMem fun y hy => (hA hy).elim (fun h => (h5 h).2 hy)
        fun h => (h6 h).2 hy)
  · by_contra h4
    have h5 := isClopen_iff_frontier_eq_empty.2 (not_nonempty_iff_eq_empty.1 h4)
    refine ho₀ ?_
    rw [← union_sdiff_cancel_right (Set.disjoint_iff.1 h3)]
    exact h5.isOpen.sdiff hD₁
  · exact (frontier_union_subset _ _).trans (union_subset_union
      (inter_subset_left.trans hf₀) (inter_subset_right.trans hf₁))

/-- **The glued surfaces with changed coordinates converge** to the given one. -/
theorem CoordinateChange.isCurveLimit [IsManifold 𝓘(ℂ) ω X] [T2Space X] {κ : Type*} [Finite κ]
    {b : κ × Bool → X} (hb : Function.Injective b)
    (hc : ConnectedSpace (Quot fun x y => ∃ k, (b (k, false), b (k, true)) = (x, y))) :
    IsCurveLimit (small X) (fun k => (b (k, false), b (k, true)))
      (fun c k => (c.toSurface (b (k, false)), c.toSurface (b (k, true)))) (fun c => c.toSurface)
      (range b) where
  finite_special := finite_range b
  node_mem k := ⟨mem_range_self _, mem_range_self _⟩
  exists_coordinates x _ := by
    obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 ((chartAt ℂ x).open_target.mem_nhds
      (mem_chart_target ℂ x))
    exact ⟨_, r, _, mem_chart_source ℂ x, isCoordinateLimit x hr h⟩
  eventually_injOn K _ hK := Eventually.of_forall fun c => ⟨c.toSurface.injective.injOn,
    fun k => ⟨fun ⟨y, hy, h⟩ => Set.disjoint_left.1 hK hy ⟨_, h.symm⟩,
      fun ⟨y, hy, h⟩ => Set.disjoint_left.1 hK hy ⟨_, h.symm⟩⟩⟩
  eventually_connected := Eventually.of_forall fun c => hc
  exists_neck k V₀ h₀ V₁ h₁ := by
    obtain ⟨R₀, R₁, N, hR₀, hR₁, hn₀, hn₁, hs₀, hs₁, hN, h⟩ := exists_isLinkedPiece hb k h₀ h₁
    refine ⟨R₀, R₁, hR₀, hR₁, hn₀, hn₁, hs₀, hs₁, fun K _ _ hK₀ hK₁ => Eventually.of_forall
      fun c => ⟨N, ?_⟩⟩
    have h2 (A : Set X) : c.toSurface '' A = A := image_id A
    rw [h2, h2, h2]
    exact h K ((disjoint_union_right.2 ⟨hK₀, hK₁⟩).symm.mono_left hN)

end BareCurves

end
