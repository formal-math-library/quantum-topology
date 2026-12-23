/-
Straightening a map of surfaces component by component.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Decomposition
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.BoundaryImage
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.ComponentMap
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.StraightLifts
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.Straightened

/-!
# Straightening component by component

A map by walks of surfaces takes a component into one component, and one that is a bijection on
the boundaries matches the components when each has boundary.  The straightened maps of the
components glue, as the components are disjoint, and walks lift through them.

## Main results

* `LowDimensionalTopology.Tower.exists_straightened_components`: the straightened map.
-/

open Set Function Canon Canon.TriangleSurface Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

section Saturated

variable {α β : Type*} [DecidableEq β] {R D : Finset (Finset β)} {a b c : β}

/-- A face that meets a saturated set is one of the set. -/
theorem triangleFill_of_saturated (hD : IsSaturated R D) (h : triangleFill R a b c)
    (hx : a ∈ TriangleSurface.vertices D ∨ b ∈ TriangleSurface.vertices D ∨
      c ∈ TriangleSurface.vertices D) :
    triangleFill D a b c ∧ a ∈ TriangleSurface.vertices D ∧ b ∈ TriangleSurface.vertices D ∧
      c ∈ TriangleSurface.vertices D := by
  obtain ⟨t, ht, ha, hb, hc⟩ := h
  have htD : t ∈ D := by
    rcases hx with hx | hx | hx
    exacts [hD.2 t ht a ha hx, hD.2 t ht b hb hx, hD.2 t ht c hc hx]
  exact ⟨⟨t, htD, ha, hb, hc⟩, TriangleSurface.mem_vertices.2 ⟨t, htD, ha⟩,
    TriangleSurface.mem_vertices.2 ⟨t, htD, hb⟩, TriangleSurface.mem_vertices.2 ⟨t, htD, hc⟩⟩

/-- A walk that starts in a saturated set stays in it. -/
theorem walk_of_saturated (hD : IsSaturated R D) : ∀ {w : List β} {a : β},
    w.IsChain (fun x y => triangleFill R x x y) → w.head? = some a →
    a ∈ TriangleSurface.vertices D →
    (∀ x ∈ w, x ∈ TriangleSurface.vertices D) ∧ w.IsChain fun x y => triangleFill D x x y
  | [], _, _, h, _ => by simp at h
  | [x], a, _, h, ha => by
    obtain rfl : x = a := by simpa using h
    exact ⟨by simpa using ha, List.isChain_singleton _⟩
  | x :: y :: w, a, hc, h, ha => by
    obtain rfl : x = a := by simpa using h
    obtain ⟨hxy, hw⟩ := List.isChain_cons_cons.1 hc
    obtain ⟨hxy', -, -, hy⟩ := triangleFill_of_saturated hD hxy (.inl ha)
    obtain ⟨hall, hch⟩ := walk_of_saturated hD hw (List.head?_cons ..) hy
    exact ⟨by simpa [ha] using hall, List.isChain_cons_cons.2 ⟨hxy', hch⟩⟩

/-- Moves of a walk in a saturated set are moves in the set. -/
theorem moves_of_saturated (hD : IsSaturated R D) {n : ℕ} {w w' : List β}
    (h : MovesWithin (triangleFill R) n w w') (hw : ∀ x ∈ w, x ∈ TriangleSurface.vertices D) :
    MovesWithin (triangleFill D) n w w' := by
  induction h with
  | refl => exact .refl _ _
  | head hs _ ih =>
    rcases hs with hs | hs
    · cases hs with
      | face u v a b c hf =>
        exact .head (.inl (.face u v a b c
            (triangleFill_of_saturated hD hf (.inl (hw a (by simp)))).1))
          (ih fun x hx => hw x (by simp at hx ⊢; tauto))
      | repeated u v a =>
        exact .head (.inl (.repeated u v a)) (ih fun x hx => hw x (by simp at hx ⊢; tauto))
    · cases hs with
      | face u v a b c hf =>
        obtain ⟨hf', -, hb, -⟩ := triangleFill_of_saturated hD hf (.inl (hw a (by simp)))
        refine .head (.inr (.face u v a b c hf')) (ih fun x hx => ?_)
        by_cases hxb : x = b
        · exact hxb ▸ hb
        · exact hw x (by simp [hxb] at hx ⊢; tauto)
      | repeated u v a =>
        exact .head (.inr (.repeated u v a)) (ih fun x hx => hw x (by simp at hx ⊢; tauto))

variable [DecidableEq α] {T C : Finset (Finset α)} {L A : ℕ} {f : α → β} {π : α → α → List β}

/-- A map by walks takes a connected set to one component. -/
theorem map_mem_saturated (hπ : IsWalkMap (triangleFill T) (triangleFill R) L A f π)
    (hCT : C ⊆ T) (hC : TriangleSurface.IsConnected C) (hD : IsSaturated R D) {x y : α}
    (hx : x ∈ TriangleSurface.vertices C) (hfx : f x ∈ TriangleSurface.vertices D)
    (hy : y ∈ TriangleSurface.vertices C) : f y ∈ TriangleSurface.vertices D := by
  refine vertex_induction hC (P := fun v => f v ∈ TriangleSurface.vertices D) ?_ hx hfx hy
  intro e he p hp q hq hfp
  obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
  obtain ⟨hch, -⟩ := hπ.walk p q ⟨t, hCT ht, het hp, het hp, het hq⟩
  exact (walk_of_saturated hD hch (hπ.ends p q).1 hfp).1 _
    (List.mem_of_getLast? (hπ.ends p q).2)

/-- A map by walks of a part of the source into a part of the target. -/
theorem isWalkMap_saturated (hπ : IsWalkMap (triangleFill T) (triangleFill R) L A f π)
    (hCT : C ⊆ T) (hD : IsSaturated R D)
    (hf : ∀ x ∈ TriangleSurface.vertices C, f x ∈ TriangleSurface.vertices D) :
    IsWalkMap (triangleFill C) (triangleFill D) L A f π := by
  have hin : ∀ p q r, triangleFill C p q r → triangleFill T p q r :=
    fun p q r ⟨t, ht, h⟩ => ⟨t, hCT ht, h⟩
  have hw : ∀ p q, triangleFill C p p q →
      (∀ x ∈ π p q, x ∈ TriangleSurface.vertices D) ∧
        (π p q).IsChain fun x y => triangleFill D x x y := fun p q h =>
    walk_of_saturated hD (hπ.walk p q (hin _ _ _ h)).1 (hπ.ends p q).1
      (hf p (TriangleSurface.mem_vertices.2 (h.imp fun t ht => ⟨ht.1, ht.2.1⟩)))
  refine ⟨hπ.self, hπ.ends, fun p q h => ⟨(hw p q h).2, (hπ.walk p q (hin _ _ _ h)).2⟩,
    fun p q r h => moves_of_saturated hD (hπ.face p q r (hin _ _ _ h)) fun x hx => ?_⟩
  obtain ⟨t, ht, hp, hq, hr⟩ := h
  rcases List.mem_append.1 hx with hx | hx
  exacts [(hw p q ⟨t, ht, hp, hp, hq⟩).1 x hx,
    (hw q r ⟨t, ht, hq, hq, hr⟩).1 x (List.mem_of_mem_tail hx)]

omit [DecidableEq α] in
/-- A boundary edge that meets a saturated set is one of its boundary edges. -/
theorem mem_boundary_saturated (hD : IsSaturated R D) {e : Finset β} {x : β}
    (he : e ∈ TriangleSurface.boundary R) (hx : x ∈ e) (hxD : x ∈ TriangleSurface.vertices D) :
    e ∈ TriangleSurface.boundary D := by
  obtain ⟨hc, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
  exact hD.mem_boundary_iff.2
    ⟨he, TriangleSurface.mem_edges.2 ⟨hc, t, hD.2 t ht x (het hx) hxD, het⟩⟩

end Saturated

section Hulls

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V]
  {T : Finset (Finset V)} {s t : Finset V} {z : V}

/-- Triangles whose hulls meet have one component. -/
theorem component_eq_of_mem_hulls (hT : IsSurface T) (hTP : HasUniqueWeights T) (hs : s ∈ T)
    (ht : t ∈ T) (hzs : z ∈ convexHull ℝ (s : Set V)) (hzt : z ∈ convexHull ℝ (t : Set V)) :
    component T s = component T t := by
  obtain ⟨v, hv⟩ : (s ∩ t).Nonempty := Finset.coe_nonempty.1
    (convexHull_nonempty_iff.1 ⟨z, hTP.mem_inter hs ht subset_rfl subset_rfl hzs hzt⟩)
  exact component_eq_of_mem_vertices hT
    (TriangleSurface.mem_vertices.2 ⟨s, mem_component.2 ⟨hs, .refl⟩, (Finset.mem_inter.1 hv).1⟩)
    (TriangleSurface.mem_vertices.2 ⟨t, mem_component.2 ⟨ht, .refl⟩, (Finset.mem_inter.1 hv).2⟩)

/-- A component has boundary when its part of the surface meets that of the boundary. -/
theorem boundary_component_nonempty (hT : IsSurface T) (hTP : HasUniqueWeights T)
    (hmeet : ∀ z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V),
      (connectedComponentIn (⋃ t ∈ T, convexHull ℝ (t : Set V)) z ∩
        ⋃ e ∈ TriangleSurface.boundary T, convexHull ℝ (e : Set V)).Nonempty)
    (hs : s ∈ T) : (TriangleSurface.boundary (component T s)).Nonempty := by
  obtain ⟨v, hv⟩ : s.Nonempty := Finset.card_pos.1 (by rw [hT.card_eq s hs]; norm_num)
  set S := ⋃ t ∈ T, convexHull ℝ (t : Set V) with hS
  have hvS : v ∈ S := mem_iUnion₂.2 ⟨s, hs, subset_convexHull ℝ _ hv⟩
  obtain ⟨q, hq, hqb⟩ := hmeet v hvS
  obtain ⟨e, he, hqe⟩ := mem_iUnion₂.1 hqb
  obtain ⟨-, u, hu, heu⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
  have hclosed : ∀ P : Finset (Finset V), IsClosed (⋃ t ∈ P, convexHull ℝ (t : Set V)) := fun P =>
    isClosed_biUnion_finset fun t _ => (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have key : ∀ {r x}, r ∈ T → x ∈ convexHull ℝ (r : Set V) →
      x ∈ (⋃ t ∈ component T s, convexHull ℝ (t : Set V)) → r ∈ component T s := by
    intro r x hr hxr hx
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 hx
    rw [← component_eq_of_mem ht,
      ← component_eq_of_mem_hulls hT hTP hr (mem_component.1 ht).1 hxr hxt]
    exact mem_component.2 ⟨hr, .refl⟩
  have hsplit : connectedComponentIn S v ⊆ ⋃ t ∈ component T s, convexHull ℝ (t : Set V) := by
    have hcov : connectedComponentIn S v ⊆ (⋃ t ∈ component T s, convexHull ℝ (t : Set V)) ∪
        ⋃ t ∈ T.filter (· ∉ component T s), convexHull ℝ (t : Set V) := fun x hx => by
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 (connectedComponentIn_subset _ _ hx)
      by_cases hrs : r ∈ component T s
      exacts [.inl (mem_iUnion₂.2 ⟨r, hrs, hxr⟩),
        .inr (mem_iUnion₂.2 ⟨r, Finset.mem_filter.2 ⟨hr, hrs⟩, hxr⟩)]
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
      (hclosed _) (hclosed _) hcov ?_).resolve_right fun hright => ?_
    · refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 hx.2.2
      exact (Finset.mem_filter.1 hr).2 (key (Finset.mem_filter.1 hr).1 hxr hx.2.1)
    · obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 (hright (mem_connectedComponentIn hvS))
      exact (Finset.mem_filter.1 hr).2 (key (Finset.mem_filter.1 hr).1 hxr
        (mem_iUnion₂.2 ⟨s, mem_component.2 ⟨hs, .refl⟩, subset_convexHull ℝ _ hv⟩))
  obtain ⟨x, hx⟩ : e.Nonempty :=
    Finset.card_pos.1 (by rw [(TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1]; norm_num)
  exact ⟨e, mem_boundary_saturated (hT.isSaturated_component s) he hx
    (TriangleSurface.mem_vertices.2
      ⟨u, key hu (convexHull_mono (Finset.coe_subset.2 heu) hqe) (hsplit hq), heu hx⟩)⟩

end Hulls

/-- **Straightening component by component.** -/
theorem exists_straightened_components {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [DecidableEq V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [DecidableEq W] {T : Finset (Finset V)} {R : Finset (Finset W)}
    {h f : V → W} {π : V → V → List W} {L A n : ℕ}
    (hd : Module.finrank ℝ V ≤ n ∧ Module.finrank ℝ W ≤ n)
    (hT : IsSurface T) (hTP : HasUniqueWeights T) (hR : IsSurface R) (hRP : HasUniqueWeights R)
    (hTc : ∀ z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V),
      (connectedComponentIn (⋃ t ∈ T, convexHull ℝ (t : Set V)) z ∩
        ⋃ e ∈ TriangleSurface.boundary T, convexHull ℝ (e : Set V)).Nonempty)
    (hRc : ∀ z ∈ ⋃ r ∈ R, convexHull ℝ (r : Set W),
      (connectedComponentIn (⋃ r ∈ R, convexHull ℝ (r : Set W)) z ∩
        ⋃ e ∈ TriangleSurface.boundary R, convexHull ℝ (e : Set W)).Nonempty)
    (hbij : BijOn h (TriangleSurface.vertices (TriangleSurface.boundary T))
      (TriangleSurface.vertices (TriangleSurface.boundary R)))
    (hedge : ∀ x ∈ TriangleSurface.vertices (TriangleSurface.boundary T),
      ∀ y ∈ TriangleSurface.vertices (TriangleSurface.boundary T),
        ({x, y} : Finset V) ∈ TriangleSurface.boundary T ↔
          ({h x, h y} : Finset W) ∈ TriangleSurface.boundary R)
    (hπ : IsWalkMap (triangleFill T) (triangleFill R) L A f π)
    (hf : ∀ x ∈ TriangleSurface.vertices (TriangleSurface.boundary T), f x = h x)
    (hπb : ∀ e ∈ TriangleSurface.boundary T, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → π x y = [h x, h y])
    (hnull : ∀ (w : List V) (a : V), w.head? = some a → w.getLast? = some a →
      triangleFill T a a a → w.IsChain (fun x y => triangleFill T x x y) →
      (∃ m, MovesWithin (triangleFill R) m (walkImage f π w) [f a]) →
      ∃ m, MovesWithin (triangleFill T) m w [a]) :
    ∃ (G : V → W) (T₂ : Finset (Finset V)) (a : V → V) (b : V → W) (τ : V → List W),
      HasPiecesOn (T.card * iteratedExp 64 (T.card + R.card + L + n + 10)) G
        (⋃ t ∈ T, convexHull ℝ (t : Set V)) ∧
      ContinuousOn G (⋃ t ∈ T, convexHull ℝ (t : Set V)) ∧
      BijOn G (⋃ t ∈ T, convexHull ℝ (t : Set V)) (⋃ r ∈ R, convexHull ℝ (r : Set W)) ∧
      EqOn G (linearExtend (TriangleSurface.boundary T) h)
        (⋃ e ∈ TriangleSurface.boundary T, convexHull ℝ (e : Set V)) ∧
      T₂.card ≤ T.card * iteratedExp 64 (T.card + R.card + L + n + 10) ∧
      (∀ s ∈ T₂, AffineIndependent ℝ ((↑) : s → V)) ∧
      (∀ s ∈ T₂, ∀ u ∈ T₂, convexHull ℝ (s : Set V) ∩ convexHull ℝ (u : Set V) ⊆
        convexHull ℝ ((s : Set V) ∩ u)) ∧
      (⋃ s ∈ T₂, convexHull ℝ (s : Set V)) = ⋃ t ∈ T, convexHull ℝ (t : Set V) ∧
      (∀ s ∈ T₂, ∃ t ∈ T, ∃ r ∈ R, convexHull ℝ (s : Set V) ⊆ convexHull ℝ (t : Set V) ∧
        G '' convexHull ℝ (s : Set V) ⊆ convexHull ℝ (r : Set W) ∧
        ∃ F : V →ᵃ[ℝ] W, EqOn G F (convexHull ℝ (s : Set V))) ∧
      (∀ z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V), ∃ t ∈ T, ∃ u, IsWeight t u ∧
        ∑ x ∈ t, u x • x = z ∧ 0 < u (a z)) ∧
      (∀ z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V), ∃ r ∈ R, ∃ v, IsWeight r v ∧
        ∑ x ∈ r, v x • x = G z ∧ 0 < v (b z)) ∧
      (∀ z ∈ ⋃ t ∈ T, convexHull ℝ (t : Set V), IsTrack (triangleFill R)
        (iteratedExp 64 (T.card + R.card + L + n + 10)) (τ z) (b z) (f (a z))) ∧
      (∀ z ∈ ⋃ e ∈ TriangleSurface.boundary T, convexHull ℝ (e : Set V),
        b z = h (a z) ∧ τ z = [h (a z)]) ∧
      (∀ s ∈ T₂, ∀ z ∈ convexHull ℝ (s : Set V), ∀ z' ∈ convexHull ℝ (s : Set V),
        (∃ t ∈ T, a z ∈ t ∧ a z' ∈ t) ∧ (∃ r ∈ R, b z ∈ r ∧ b z' ∈ r) ∧
        ∃ m, MovesWithin (triangleFill R) m
          (τ z ++ (π (a z) (a z') ++ ((τ z').reverse ++ [b z]))) [b z]) ∧
      (∀ x ∈ TriangleSurface.vertices T, ∀ y ∈ TriangleSurface.vertices T, ∀ w : List W,
        w.head? = some (f x) → w.getLast? = some (f y) →
        w.IsChain (fun p q => triangleFill R p p q) →
        ∃ v : List V, v.head? = some x ∧ v.getLast? = some y ∧
          v.IsChain (fun p q => triangleFill T p p q) ∧
          ∃ m, MovesWithin (triangleFill R) m (walkImage f π v) w) ∧
      ∀ r ∈ TriangleSurface.vertices R, ∃ x ∈ TriangleSurface.vertices T, ∃ w : List W,
        w.head? = some (f x) ∧ w.getLast? = some r ∧
        w.IsChain (fun p q => triangleFill R p p q) := by
  classical
  -- the components of the source and their boundary
  set Cs := T.image (component T) with hCs
  have hsat : ∀ C ∈ Cs, IsSaturated T C := fun C hC => by
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hC
    exact hT.isSaturated_component t
  have hconn : ∀ C ∈ Cs, TriangleSurface.IsConnected C := fun C hC => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hC
    exact isConnected_component ht
  have hbne : ∀ C ∈ Cs, (TriangleSurface.boundary C).Nonempty := fun C hC => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hC
    exact boundary_component_nonempty hT hTP hTc ht
  -- vertices of the boundary go to vertices of the boundary
  have hbv : ∀ {C}, C ∈ Cs → ∀ {x}, x ∈ TriangleSurface.vertices (TriangleSurface.boundary C) →
      x ∈ TriangleSurface.vertices (TriangleSurface.boundary T) ∧
        x ∈ TriangleSurface.vertices C := fun {C} hC x hx => by
    obtain ⟨e, he, hxe⟩ := TriangleSurface.mem_vertices.1 hx
    obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
    exact ⟨TriangleSurface.mem_vertices.2 ⟨e, ((hsat C hC).mem_boundary_iff.1 he).1, hxe⟩,
      TriangleSurface.mem_vertices.2 ⟨t, ht, het hxe⟩⟩
  have hvR : ∀ {y}, y ∈ TriangleSurface.vertices (TriangleSurface.boundary R) →
      ∃ r ∈ R, y ∈ r := fun {y} hy => by
    obtain ⟨e, he, hye⟩ := TriangleSurface.mem_vertices.1 hy
    obtain ⟨-, r, hr, her⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
    exact ⟨r, hr, her hye⟩
  -- the component of the target over one of the source
  have himage : ∀ C ∈ Cs, ∃ r ∈ R, ∀ x ∈ TriangleSurface.vertices C,
      f x ∈ TriangleSurface.vertices (component R r) := fun C hC => by
    obtain ⟨e, he⟩ := hbne C hC
    obtain ⟨x, hx⟩ : e.Nonempty := Finset.card_pos.1
      (by rw [(TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1]; norm_num)
    obtain ⟨hxb, hxC⟩ := hbv hC (TriangleSurface.mem_vertices.2 ⟨e, he, hx⟩)
    obtain ⟨r, hr, hxr⟩ := hvR (hbij.mapsTo hxb)
    exact ⟨r, hr, fun y hy => map_mem_saturated hπ (hsat C hC).1 (hconn C hC)
      (hR.isSaturated_component r) hxC
      (TriangleSurface.mem_vertices.2 ⟨r, mem_component.2 ⟨hr, .refl⟩, hf x hxb ▸ hxr⟩) hy⟩
  choose! r₀ hr₀ hmap using himage
  let D : Finset (Finset V) → Finset (Finset W) := fun C => component R (r₀ C)
  have hsatR : ∀ C, IsSaturated R (D C) := fun C => hR.isSaturated_component _
  have hwalk : ∀ C ∈ Cs, IsWalkMap (triangleFill C) (triangleFill (D C)) L A f π := fun C hC =>
    isWalkMap_saturated hπ (hsat C hC).1 (hsatR C) (hmap C hC)
  -- the boundaries of a component and of the one under it
  have hbd : ∀ C ∈ Cs, ∀ e ∈ TriangleSurface.boundary C, ∀ x ∈ e, ∀ y ∈ e, x ≠ y →
      π x y = [f x, f y] ∧
        ({f x, f y} : Finset W) ∈ TriangleSurface.boundary (D C) :=
    fun C hC e he x hx y hy hne => by
    have heT := ((hsat C hC).mem_boundary_iff.1 he).1
    obtain ⟨hxb, hxC⟩ := hbv hC (TriangleSurface.mem_vertices.2 ⟨e, he, hx⟩)
    obtain ⟨hyb, -⟩ := hbv hC (TriangleSurface.mem_vertices.2 ⟨e, he, hy⟩)
    obtain rfl : ({x, y} : Finset V) = e := Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hx, hy]) (by
        rw [(TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1, Finset.card_pair hne])
    refine ⟨by rw [hπb _ heT x hx y hy hne, hf x hxb, hf y hyb], ?_⟩
    exact mem_boundary_saturated (hsatR C)
      (by rw [hf x hxb, hf y hyb]; exact (hedge x hxb y hyb).1 heT) (Finset.mem_insert_self _ _)
      (hmap C hC x hxC)
  have hcover : ∀ C ∈ Cs, ∀ e' ∈ TriangleSurface.boundary (D C),
      ∃ e ∈ TriangleSurface.boundary C, e.image f = e' := fun C hC =>
    exists_boundary_preimage ((hsat C hC).isSurface hT) (hbne C hC) ((hsatR C).isSurface hR)
      (isConnected_component (hr₀ C hC)) (hwalk C hC)
      (fun x hx y hy hxy => hbij.injOn (hbv hC hx).1 (hbv hC hy).1
        (by rw [← hf x (hbv hC hx).1, ← hf y (hbv hC hy).1, hxy]))
      (hbd C hC)
  have hCmem : ∀ {C}, C ∈ Cs → ∀ {t}, t ∈ C → component T t = C := fun {C} hC t ht => by
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hC
    exact component_eq_of_mem ht
  have hDne : ∀ C ∈ Cs, (TriangleSurface.boundary (D C)).Nonempty := fun C hC => by
    obtain ⟨e, he⟩ := hbne C hC
    obtain ⟨x, y, hne, rfl⟩ := Finset.card_eq_two.1
      (TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1
    exact ⟨_, (hbd C hC _ he x (by simp) y (by simp) hne).2⟩
  have hDinj : ∀ C ∈ Cs, ∀ C' ∈ Cs, D C = D C' → C = C' := fun C hC C' hC' hDD => by
    obtain ⟨e', he'⟩ := hDne C hC
    obtain ⟨e, he, rfl⟩ := hcover C hC e' he'
    obtain ⟨e₂, he₂, hee⟩ := hcover C' hC' _ (hDD ▸ he')
    obtain ⟨x, hx⟩ : e.Nonempty := Finset.card_pos.1
      (by rw [(TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1]; norm_num)
    obtain ⟨x', hx', hxx⟩ := Finset.mem_image.1 (hee.symm ▸ Finset.mem_image_of_mem f hx)
    obtain ⟨hxb, hxC⟩ := hbv hC (TriangleSurface.mem_vertices.2 ⟨e, he, hx⟩)
    obtain ⟨hxb', hxC'⟩ := hbv hC' (TriangleSurface.mem_vertices.2 ⟨e₂, he₂, hx'⟩)
    obtain rfl := hbij.injOn hxb' hxb (by rw [← hf x' hxb', ← hf x hxb, hxx])
    obtain ⟨t, ht, htx⟩ := TriangleSurface.mem_vertices.1 hxC
    exact (hCmem hC ht).symm.trans
      (hCmem hC' ((hsat C' hC').2 t ((hsat C hC).1 ht) x' htx hxC'))
  have hDsurj : ∀ r ∈ R, ∃ C ∈ Cs, r ∈ D C := fun r hr => by
    obtain ⟨e', he'⟩ := boundary_component_nonempty hR hRP hRc hr
    obtain ⟨p, q, -, rfl⟩ := Finset.card_eq_two.1
      (TriangleSurface.mem_edges.1 (boundary_subset_edges he')).1
    obtain ⟨x, hxb, rfl⟩ := hbij.surjOn (TriangleSurface.mem_vertices.2
      ⟨_, ((hR.isSaturated_component r).mem_boundary_iff.1 he').1, Finset.mem_insert_self p {q}⟩)
    obtain ⟨e, he, hxe⟩ := TriangleSurface.mem_vertices.1 hxb
    obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
    have hC := Finset.mem_image_of_mem (component T) ht
    obtain ⟨-, r', hr', her'⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he')
    refine ⟨component T t, hC, ?_⟩
    have h₁ : h x ∈ TriangleSurface.vertices (D (component T t)) := hf x hxb ▸ hmap _ hC x
      (TriangleSurface.mem_vertices.2 ⟨t, mem_component.2 ⟨ht, .refl⟩, het hxe⟩)
    rw [show D (component T t) = component R r from component_eq_of_mem_vertices hR h₁
      (TriangleSurface.mem_vertices.2 ⟨r', hr', her' (Finset.mem_insert_self _ _)⟩)]
    exact mem_component.2 ⟨hr, .refl⟩
  -- each component straightened
  have hbijC : ∀ C ∈ Cs, BijOn h (TriangleSurface.vertices (TriangleSurface.boundary C))
      (TriangleSurface.vertices (TriangleSurface.boundary (D C))) := fun C hC => by
    refine ⟨fun x hx => ?_, hbij.injOn.mono fun x hx => (hbv hC hx).1, fun y hy => ?_⟩
    · obtain ⟨e, he, hxe⟩ := TriangleSurface.mem_vertices.1 hx
      obtain ⟨p, q, hne, rfl⟩ := Finset.card_eq_two.1
        (TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1
      rw [Finset.mem_coe, ← hf x (hbv hC hx).1]
      exact TriangleSurface.mem_vertices.2
        ⟨_, (hbd C hC _ he p (by simp) q (by simp) hne).2, by
          rcases Finset.mem_insert.1 hxe with rfl | h'
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.1 h']
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · obtain ⟨e', he', hye⟩ := TriangleSurface.mem_vertices.1 (Finset.mem_coe.1 hy)
      obtain ⟨e, he, rfl⟩ := hcover C hC e' he'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hye
      have hxC := TriangleSurface.mem_vertices.2 ⟨e, he, hx⟩
      exact ⟨x, hxC, (hf x (hbv hC hxC).1).symm⟩
  have hedgeC : ∀ C ∈ Cs, ∀ x ∈ TriangleSurface.vertices (TriangleSurface.boundary C),
      ∀ y ∈ TriangleSurface.vertices (TriangleSurface.boundary C),
      ({x, y} : Finset V) ∈ TriangleSurface.boundary C ↔
        ({h x, h y} : Finset W) ∈ TriangleSurface.boundary (D C) := fun C hC => by
    intro x hx y hy
    refine ⟨fun he => ?_, fun he => ?_⟩
    · obtain ⟨hc, -⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
      have hne : x ≠ y := by rintro rfl; simp at hc
      rw [← hf x (hbv hC hx).1, ← hf y (hbv hC hy).1]
      exact (hbd C hC _ he x (by simp) y (by simp) hne).2
    · exact mem_boundary_saturated (hsat C hC)
        ((hedge x (hbv hC hx).1 y (hbv hC hy).1).2 ((hsatR C).mem_boundary_iff.1 he).1)
        (Finset.mem_insert_self _ _) (hbv hC hx).2
  have hnullC : ∀ C ∈ Cs, ∀ (w : List V) (x : V), w.head? = some x → w.getLast? = some x →
      triangleFill C x x x → w.IsChain (fun x y => triangleFill C x x y) →
      (∃ m, MovesWithin (triangleFill (D C)) m (walkImage f π w) [f x]) →
      ∃ m, MovesWithin (triangleFill C) m w [x] := fun C hC => by
    rintro w x hw₀ hw₁ hx hch ⟨k, hk⟩
    obtain ⟨t, ht, hxt, -, -⟩ := hx
    obtain ⟨m, hm⟩ := hnull w x hw₀ hw₁ ⟨t, (hsat C hC).1 ht, hxt, hxt, hxt⟩
      (hch.imp fun p q ⟨u, hu, hp⟩ => ⟨u, (hsat C hC).1 hu, hp⟩)
      ⟨k, hk.imp fun p q o ⟨u, hu, hp⟩ => ⟨u, (hsatR C).1 hu, hp⟩⟩
    exact ⟨m, moves_of_saturated (hsat C hC) hm (walk_of_saturated (hsat C hC)
      (hch.imp fun p q ⟨u, hu, hp⟩ => ⟨u, (hsat C hC).1 hu, hp⟩) hw₀
      (TriangleSurface.mem_vertices.2 ⟨t, ht, hxt⟩)).1⟩
  have hpiece := fun C (hC : C ∈ Cs) => exists_straightened_surface (T := C)
    (R := D C) (L := L) (A := A) hd
    ((hsat C hC).isSurface hT) (hconn C hC) (hbne C hC)
    (hTP.of_faces fun t ht => ⟨t, (hsat C hC).1 ht, subset_rfl⟩)
    ((hsatR C).isSurface hR) (isConnected_component (hr₀ C hC)) (hDne C hC)
    (hRP.of_faces fun t ht => ⟨t, (hsatR C).1 ht, subset_rfl⟩)
    (hbijC C hC) (hedgeC C hC) (hwalk C hC) (fun x hx => hf x (hbv hC hx).1)
    (fun e he x hx y hy hne => hπb e ((hsat C hC).mem_boundary_iff.1 he).1 x hx y hy hne)
    (hnullC C hC)
  choose! G₀ T₀ a₀ b₀ τ₀ hp using hpiece
  -- the component of a point
  let cOf : V → Finset (Finset V) := fun z =>
    if hz : ∃ t, t ∈ T ∧ z ∈ convexHull ℝ (t : Set V) then component T hz.choose else ∅
  have hcOf : ∀ {C}, C ∈ Cs → ∀ {z}, z ∈ (⋃ t ∈ C, convexHull ℝ (t : Set V)) → cOf z = C :=
    fun {C} hC z hz => by
      obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz
      have hz' : ∃ t, t ∈ T ∧ z ∈ convexHull ℝ (t : Set V) := ⟨t, (hsat C hC).1 ht, hzt⟩
      rw [show cOf z = component T hz'.choose from dif_pos hz',
        component_eq_of_mem_hulls hT hTP hz'.choose_spec.1 ((hsat C hC).1 ht) hz'.choose_spec.2 hzt,
        hCmem hC ht]
  have hSmem : ∀ {z}, z ∈ (⋃ t ∈ T, convexHull ℝ (t : Set V)) →
      ∃ C ∈ Cs, z ∈ ⋃ t ∈ C, convexHull ℝ (t : Set V) := fun {z} hz => by
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 hz
    exact ⟨component T t, Finset.mem_image_of_mem _ ht,
      mem_iUnion₂.2 ⟨t, mem_component.2 ⟨ht, .refl⟩, hzt⟩⟩
  have hsubC : ∀ {C}, C ∈ Cs →
      (⋃ t ∈ C, convexHull ℝ (t : Set V)) ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set V) :=
    fun {C} hC => biUnion_subset_biUnion_left fun t ht => (hsat C hC).1 ht
  have hSeq : (⋃ t ∈ T, convexHull ℝ (t : Set V)) =
      ⋃ C ∈ Cs, ⋃ t ∈ C, convexHull ℝ (t : Set V) :=
    Subset.antisymm (fun z hz => mem_iUnion₂.2 (by simpa using hSmem hz))
      (iUnion₂_subset fun C hC => hsubC hC)
  set N := iteratedExp 64 (T.card + R.card + L + n + 10) with hN
  have hle : ∀ {C}, C ∈ Cs → iteratedExp 64 (C.card + (D C).card + L + n + 10) ≤ N :=
    fun {C} hC => iteratedExp_mono_right 64 (by
      have := Finset.card_le_card (hsat C hC).1
      have := Finset.card_le_card (hsatR C).1
      omega)
  have hcardCs : Cs.card ≤ T.card := Finset.card_image_le
  let G : V → W := fun z => G₀ (cOf z) z
  let a : V → V := fun z => a₀ (cOf z) z
  let b : V → W := fun z => b₀ (cOf z) z
  let τ : V → List W := fun z => τ₀ (cOf z) z
  have hGeq : ∀ {C}, C ∈ Cs → EqOn G (G₀ C) (⋃ t ∈ C, convexHull ℝ (t : Set V)) :=
    fun {C} hC z hz => by simp only [G, hcOf hC hz]
  have hfillR : ∀ C, ∀ p q r, triangleFill (D C) p q r → triangleFill R p q r :=
    fun C p q r ⟨u, hu, h'⟩ => ⟨u, (hsatR C).1 hu, h'⟩
  have hGc : ContinuousOn G (⋃ t ∈ T, convexHull ℝ (t : Set V)) := by
    rw [hSeq, ← Finset.set_biUnion_coe, biUnion_eq_iUnion]
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun C => isClosed_biUnion_finset fun t _ =>
        (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed)
      fun C => (hp C C.2).2.1.congr (hGeq C.2)
  have hGb : BijOn G (⋃ t ∈ T, convexHull ℝ (t : Set V)) (⋃ r ∈ R, convexHull ℝ (r : Set W)) := by
    refine ⟨fun z hz => ?_, fun z hz z' hz' hzz => ?_, fun w hw => ?_⟩
    · obtain ⟨C, hC, hzC⟩ := hSmem hz
      rw [hGeq hC hzC]
      exact biUnion_subset_biUnion_left (fun r hr => (hsatR C).1 hr)
        ((hp C hC).2.2.1.mapsTo hzC)
    · obtain ⟨C, hC, hzC⟩ := hSmem hz
      obtain ⟨C', hC', hzC'⟩ := hSmem hz'
      rw [hGeq hC hzC, hGeq hC' hzC'] at hzz
      obtain ⟨r, hr, hzr⟩ := mem_iUnion₂.1 ((hp C hC).2.2.1.mapsTo hzC)
      obtain ⟨r', hr', hzr'⟩ := mem_iUnion₂.1 ((hp C' hC').2.2.1.mapsTo hzC')
      obtain rfl : C = C' := hDinj C hC C' hC' (by
        have h₁ := component_eq_of_mem_hulls hR hRP ((hsatR C).1 hr) ((hsatR C').1 hr') hzr
          (hzz ▸ hzr')
        rwa [component_eq_of_mem hr, component_eq_of_mem hr'] at h₁)
      exact (hp C hC).2.2.1.injOn hzC hzC' hzz
    · obtain ⟨r, hr, hwr⟩ := mem_iUnion₂.1 hw
      obtain ⟨C, hC, hrC⟩ := hDsurj r hr
      obtain ⟨z, hz, rfl⟩ := (hp C hC).2.2.1.surjOn (mem_iUnion₂.2 ⟨r, hrC, hwr⟩)
      exact ⟨z, hsubC hC hz, hGeq hC hz⟩
  have hT₂ : ∀ {s}, s ∈ Cs.biUnion T₀ → ∃ C ∈ Cs, s ∈ T₀ C ∧
      convexHull ℝ (s : Set V) ⊆ ⋃ t ∈ C, convexHull ℝ (t : Set V) := fun {s} hs => by
    obtain ⟨C, hC, hsC⟩ := Finset.mem_biUnion.1 hs
    obtain ⟨-, -, -, -, -, -, -, -, hun, -⟩ := hp C hC
    exact ⟨C, hC, hsC, hun ▸
      subset_biUnion_of_mem (u := fun s : Finset V => convexHull ℝ (s : Set V))
      hsC⟩
  refine ⟨G, Cs.biUnion T₀, a, b, τ, ?_, hGc, hGb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [hSeq]
    refine (HasPiecesOn.biUnion (K := N) Cs.finite_toSet fun C hC =>
      (((hp C hC).1.congr fun z hz => (hGeq hC hz).symm).mono (hle hC))).mono ?_
    rw [Set.ncard_coe_finset]
    exact Nat.mul_le_mul_right _ hcardCs
  · intro z hz
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
    obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
    have hC : component T t ∈ Cs := Finset.mem_image_of_mem _ ht
    have htC : t ∈ component T t := mem_component.2 ⟨ht, .refl⟩
    have heC : e ∈ TriangleSurface.boundary (component T t) :=
      (hsat _ hC).mem_boundary_iff.2 ⟨he, TriangleSurface.mem_edges.2
        ⟨(TriangleSurface.mem_edges.1 (boundary_subset_edges he)).1, t, htC, het⟩⟩
    obtain ⟨-, -, -, -, hGe, -⟩ := hp _ hC
    rw [hGeq hC (mem_iUnion₂.2 ⟨t, htC, convexHull_mono (Finset.coe_subset.2 het) hze⟩),
      hGe (mem_iUnion₂.2 ⟨e, heC, hze⟩)]
    obtain ⟨u, hu, rfl⟩ := mem_convexHull_iff_exists_weight.1 hze
    rw [linearExtend_sum (hasUniqueWeights_boundary (hTP.of_faces fun t' ht' =>
        ⟨t', (hsat _ hC).1 ht', subset_rfl⟩)) heC hu,
      linearExtend_sum (hasUniqueWeights_boundary hTP) he hu]
  · refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ N fun C hC => ?_).trans
      (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ hcardCs))
    exact (hp C hC).2.2.2.2.2.1.trans (hle hC)
  · intro s hs
    obtain ⟨C, hC, hsC, -⟩ := hT₂ hs
    exact (hp C hC).2.2.2.2.2.2.1 s hsC
  · intro s hs u hu
    obtain ⟨C, hC, hsC, hsS⟩ := hT₂ hs
    obtain ⟨C', hC', huC, huS⟩ := hT₂ hu
    intro z hz
    obtain rfl : C = C' := (hcOf hC (hsS hz.1)).symm.trans (hcOf hC' (huS hz.2))
    exact (hp C hC).2.2.2.2.2.2.2.1 s hsC u huC hz
  · refine Subset.antisymm (iUnion₂_subset fun s hs => ?_) fun z hz => ?_
    · obtain ⟨C, hC, -, hsS⟩ := hT₂ hs
      exact hsS.trans (hsubC hC)
    · obtain ⟨C, hC, hzC⟩ := hSmem hz
      obtain ⟨-, -, -, -, -, -, -, -, hun, -⟩ := hp C hC
      obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (hun.symm ▸ hzC)
      exact mem_iUnion₂.2 ⟨s, Finset.mem_biUnion.2 ⟨C, hC, hs⟩, hzs⟩
  · intro s hs
    obtain ⟨C, hC, hsC, hsS⟩ := hT₂ hs
    obtain ⟨-, -, -, -, -, -, -, -, -, hsub, -⟩ := hp C hC
    obtain ⟨t, ht, r, hr, hst, hsr, F, hF⟩ := hsub s hsC
    exact ⟨t, (hsat C hC).1 ht, r, (hsatR C).1 hr, hst,
      ((hGeq hC).mono hsS).image_eq.trans_subset hsr, F, ((hGeq hC).mono hsS).trans hF⟩
  · intro z hz
    obtain ⟨C, hC, hzC⟩ := hSmem hz
    obtain ⟨-, -, -, -, -, -, -, -, -, -, ha, -⟩ := hp C hC
    obtain ⟨t, ht, hu⟩ := ha z hzC
    exact ⟨t, (hsat C hC).1 ht, by simpa only [a, hcOf hC hzC] using hu⟩
  · intro z hz
    obtain ⟨C, hC, hzC⟩ := hSmem hz
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hb, -⟩ := hp C hC
    obtain ⟨r, hr, hv⟩ := hb z hzC
    exact ⟨r, (hsatR C).1 hr, by simpa only [G, b, hcOf hC hzC] using hv⟩
  · intro z hz
    obtain ⟨C, hC, hzC⟩ := hSmem hz
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hτ, -⟩ := hp C hC
    simp only [a, b, τ, hcOf hC hzC]
    exact ⟨(hτ z hzC).head, (hτ z hzC).last,
      (hτ z hzC).chain.imp fun p q h' => ⟨hfillR C _ _ _ h'.1, hfillR C _ _ _ h'.2⟩,
      (hτ z hzC).length_le.trans (hle hC)⟩
  · intro z hz
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
    obtain ⟨hc, t, ht, het⟩ := TriangleSurface.mem_edges.1 (boundary_subset_edges he)
    have hC : component T t ∈ Cs := Finset.mem_image_of_mem _ ht
    have htC : t ∈ component T t := mem_component.2 ⟨ht, .refl⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hτb, -⟩ := hp _ hC
    simp only [a, b, τ, hcOf hC (mem_iUnion₂.2 ⟨t, htC,
      convexHull_mono (Finset.coe_subset.2 het) hze⟩)]
    exact hτb z (mem_iUnion₂.2 ⟨e, (hsat _ hC).mem_boundary_iff.2
      ⟨he, TriangleSurface.mem_edges.2 ⟨hc, t, htC, het⟩⟩, hze⟩)
  · intro s hs z hz z' hz'
    obtain ⟨C, hC, hsC, hsS⟩ := hT₂ hs
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hsq⟩ := hp C hC
    obtain ⟨⟨t, ht, h₁⟩, ⟨r, hr, h₂⟩, k, hk⟩ := hsq s hsC z hz z' hz'
    simp only [a, b, τ, hcOf hC (hsS hz), hcOf hC (hsS hz')]
    exact ⟨⟨t, (hsat C hC).1 ht, h₁⟩, ⟨r, (hsatR C).1 hr, h₂⟩, k, hk.imp (hfillR C)⟩
  · intro x hx y hy w hw₀ hw₁ hch
    obtain ⟨t, ht, hxt⟩ := TriangleSurface.mem_vertices.1 hx
    obtain ⟨t', ht', hyt⟩ := TriangleSurface.mem_vertices.1 hy
    have hC : component T t ∈ Cs := Finset.mem_image_of_mem _ ht
    have hC' : component T t' ∈ Cs := Finset.mem_image_of_mem _ ht'
    have hxC := TriangleSurface.mem_vertices.2
      ⟨t, (mem_component (S := T)).2 ⟨ht, .refl⟩, hxt⟩
    have hyC := TriangleSurface.mem_vertices.2
      ⟨t', (mem_component (S := T)).2 ⟨ht', .refl⟩, hyt⟩
    obtain ⟨hall, hchD⟩ := walk_of_saturated (hsatR _) hch hw₀ (hmap _ hC x hxC)
    have hCC := hDinj _ hC _ hC' (component_eq_of_mem_vertices hR
      (hall _ (List.mem_of_getLast? hw₁)) (hmap _ hC' y hyC))
    obtain ⟨-, hGc', hGb', -, -, -, -, -, hun, -, ha, hb, hτ, -, hsq⟩ := hp _ hC
    obtain ⟨hlift, -⟩ := exists_lift_of_straightened (hconn _ hC)
      (hTP.of_faces fun t ht => ⟨t, (hsat _ hC).1 ht, subset_rfl⟩)
      (hRP.of_faces fun t ht => ⟨t, (hsatR _).1 ht, subset_rfl⟩)
      (hwalk _ hC) hGc' hGb' hun ha hb hτ hsq
    obtain ⟨v, hv₀, hv₁, hv₂, k, hk⟩ := hlift x hxC y (hCC ▸ hyC) w hw₀ hw₁ hchD
    exact ⟨v, hv₀, hv₁, hv₂.imp fun p q ⟨u, hu, h'⟩ => ⟨u, (hsat _ hC).1 hu, h'⟩, k,
      hk.imp (hfillR _)⟩
  · intro r hr
    obtain ⟨r', hr', hrr⟩ := TriangleSurface.mem_vertices.1 hr
    obtain ⟨C, hC, hrC⟩ := hDsurj r' hr'
    obtain ⟨-, hGc', hGb', -, -, -, -, -, hun, -, ha, hb, hτ, -, hsq⟩ := hp C hC
    obtain ⟨-, hreach⟩ := exists_lift_of_straightened (hconn C hC)
      (hTP.of_faces fun t ht => ⟨t, (hsat C hC).1 ht, subset_rfl⟩)
      (hRP.of_faces fun t ht => ⟨t, (hsatR C).1 ht, subset_rfl⟩)
      (hwalk C hC) hGc' hGb' hun ha hb hτ hsq
    obtain ⟨x, hx, w, hw₀, hw₁, hw₂⟩ :=
      hreach r (TriangleSurface.mem_vertices.2 ⟨r', hrC, hrr⟩)
    exact ⟨x, vertices_mono (hsat C hC).1 hx, w, hw₀, hw₁,
      hw₂.imp fun p q h' => hfillR C _ _ _ h'⟩

end LowDimensionalTopology.Tower
