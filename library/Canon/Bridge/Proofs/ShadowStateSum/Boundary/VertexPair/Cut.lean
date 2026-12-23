/-
The two halves of the level set at a vertex, seen on its faces.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Corner
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Two halves at a vertex

Two full subcomplexes that halve the star of a vertex cut the fibres of the faces there into
cells: balls, discs and arcs, each bounded by its meet with the other half and with the pieces of
other faces.

## Main definitions

* `Canon.ShadowRow.IsVertexCut`: the hypotheses at one vertex.

## Main results

* `Canon.ShadowRow.IsVertexCut.exists_ballMap`, `exists_discMap`: the cells as balls and discs;
* `Canon.ShadowRow.IsVertexCut.abs_angle_eq_one_iff`: an angle ends in the other half;
* `Canon.ShadowRow.IsVertexCut.isCompact_cornerPiece`: corners are compact;
* `Canon.ShadowRow.IsVertexCut.exists_free_point`: a point of the plane off the other pieces.
-/

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- A vertex `v` of the polyhedron whose star is halved by `A`. -/
structure IsVertexCut (K : SimplicialComplex ℝ E) (X : Set E) (v : E) (A : Bool → Set E) : Prop
    extends IsHalvedAt K X A v where
  /-- The point is a vertex of the polyhedron. -/
  mem : {v} ∈ (restrict K X).faces

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- A cell of the cube norm is one of the euclidean norm. -/
theorem exists_euclideanCell (n : ℕ) [NeZero n] :
    ∃ g : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ),
      g '' closedBall 0 1 = closedBall 0 1 ∧ g '' sphere 0 1 = sphere 0 1 := by
  let L := (EuclideanSpace.equiv (Fin n) ℝ)
  set T : EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ) := L.toHomeomorph
  set C := T ⁻¹' closedBall 0 1
  have hb : Bornology.IsBounded C := by
    have hC : C = T.symm '' closedBall 0 1 := by rw [Homeomorph.image_symm]
    rw [hC]
    exact ((isCompact_closedBall _ _).image T.symm.continuous).isBounded
  have hconv : Convex ℝ C := (convex_closedBall _ _).linear_preimage L.toLinearEquiv.toLinearMap
  have hne : (interior C).Nonempty := ⟨T.symm 0, by
    rw [← T.preimage_interior, mem_preimage, T.apply_symm_apply]
    exact ball_subset_interior_closedBall (mem_ball_self one_pos)⟩
  obtain ⟨h, -, hcl, hfr⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hb
  rw [(isClosed_closedBall.preimage T.continuous).closure_eq] at hcl
  refine ⟨h.symm.trans T, ?_, ?_⟩
  · show (T ∘ h.symm) '' closedBall 0 1 = _
    rw [image_comp, ← hcl, ← image_comp h.symm, h.symm_comp_self, image_id, T.image_preimage]
  · show (T ∘ h.symm) '' sphere 0 1 = _
    rw [image_comp, ← hfr, ← image_comp h.symm, h.symm_comp_self, image_id, ← T.preimage_frontier,
      frontier_closedBall _ one_ne_zero, T.image_preimage]

namespace IsVertexCut

variable {K : SimplicialComplex ℝ E} {X : Set E} {v : E} {A : Bool → Set E}
  (h : IsVertexCut K X v A) {s t e : Finset E} {x : E}
include h

theorem vertex_mem : v ∈ X := h.mem.2 (Finset.mem_singleton_self v)

theorem finite : K.faces.Finite := h.manifold.1

theorem fibrePoint_iff (b : Bool) (s : Finset E) (hs : s ∈ (restrict K X).faces) (hv : v ∈ s)
    (x : E) (hx : x ∈ levelPiece K X s) : fibrePoint K s x ∈ A b ↔ x ∈ A b :=
  fibrePoint_mem_iff (h.full b) hs.2 ⟨v, hv⟩ hx

theorem convexHull_subset {t : Finset E} (ht : t ∈ K.faces) (hvt : v ∈ t) :
    ∃ b, convexHull ℝ (t : Set E) ⊆ A b :=
  (h.cover t ht hvt).elim (fun hs => ⟨true, fun _ hy => (h.full true).subset
      (mem_biUnion (x := t) ⟨ht, hs⟩ hy)⟩)
    fun hs => ⟨false, fun _ hy => (h.full false).subset (mem_biUnion (x := t) ⟨ht, hs⟩ hy)⟩

theorem isClosed_side (b : Bool) : IsClosed (A b) := by
  rw [← h.full b]
  exact ((h.finite.subset fun _ hs => hs.1).isCompact_biUnion fun t _ =>
    t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed

theorem mem_side_or (hv : v ∈ s) (hx : x ∈ levelPiece K X s) : ∃ b, x ∈ A b := by
  obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx.1.1
  obtain ⟨b, hb⟩ := h.convexHull_subset ht (subset_carrier_of_mem_levelPiece ht hxt hx hv)
  exact ⟨b, hb hxt⟩

theorem cornerPiece_mem_side_or (hx : x ∈ cornerPiece K X v) : ∃ b, x ∈ A b := by
  rcases hx.2 with hx | ⟨e, he, hx⟩
  exacts [h.mem_side_or (Finset.mem_singleton_self v) hx, h.mem_side_or he.2.1 hx]

theorem finite_facesAt (n : ℕ) : (facesAt K X v n).Finite := h.finite.subset fun _ hs => hs.1.1

variable [FiniteDimensional ℝ E]

theorem isCompact_cornerPiece : IsCompact (cornerPiece K X v) := by
  have hle : ∀ u, IsClosed {x | x ∈ K.space ∧ bary K u x ≤ bary K v x} := fun u => by
    have := isClosed_setOf_mem h.finite
      ((continuousOn_bary h.finite u).sub (continuousOn_bary h.finite v)) (isClosed_Iic (a := (0 : ℝ)))
    simpa [Set.preimage, sub_nonpos, Set.inter_def] using this
  have he : cornerPiece K X v = (levelPiece K X {v} ∪ ⋃ e ∈ facesAt K X v 2, levelPiece K X e) ∩
      ⋂ u ∈ X, {x | x ∈ K.space ∧ bary K u x ≤ bary K v x} := by
    ext x
    simp only [cornerPiece, mem_inter_iff, mem_union, mem_iUnion, mem_iInter, mem_ofPred_eq,
      exists_prop]
    exact ⟨fun ⟨a, b⟩ => ⟨b, fun u hu => ⟨b.elim (fun b => b.1.1) fun ⟨_, _, b⟩ => b.1.1, a u hu⟩⟩,
      fun ⟨b, a⟩ => ⟨fun u hu => (a u hu).2, b⟩⟩
  rw [he]
  exact ((isCompact_levelPiece h.finite _).union
    ((h.finite_facesAt 2).isCompact_biUnion fun e _ => isCompact_levelPiece h.finite e)).inter_right
    (isClosed_biInter fun u _ => hle u)

/-- The half of the piece of the vertex is a ball. -/
theorem exists_ballMap (b : Bool) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → E, ContinuousOn φ (closedBall 0 1) ∧
      BijOn φ (closedBall 0 1) (levelPiece K X {v} ∩ A b) ∧
      φ '' sphere 0 1 = levelPiece K X {v} ∩ A b ∩
        (A (!b) ∪ {x | ∃ t ∈ (restrict K X).faces, t ≠ {v} ∧ x ∈ levelPiece K X t}) := by
  obtain ⟨φ, hc, hb, hs⟩ :=
    exists_halfFibre_ball (b := b) h.toIsHalvedAt h.mem (Finset.mem_singleton_self v) (n := 3) rfl
  obtain ⟨g, hg, hgs⟩ := exists_euclideanCell 3
  rw [levelFibre_singleton] at hb hs
  have hgb : BijOn g (closedBall 0 1) (closedBall 0 1) := hg ▸ g.injective.injOn.bijOn_image
  exact ⟨φ ∘ g, hc.comp g.continuous.continuousOn hgb.mapsTo, hb.comp hgb,
    by rw [image_comp, hgs, hs]⟩

omit [FiniteDimensional ℝ E] in
theorem other_piece_iff_of_edge (he : e ∈ facesAt K X v 2) (hx : x ∈ levelFibre K X e) :
    (∃ t ∈ (restrict K X).faces, t ≠ e ∧ x ∈ levelPiece K X t) ↔
      ∃ t ∈ facesAt K X v 3, x ∈ levelPiece K X t := by
  refine ⟨fun ⟨t, ht, hne, hxt⟩ => ⟨t, ⟨ht, ?_, ?_⟩, hxt⟩, fun ⟨t, ht, hxt⟩ => ⟨t, ht.1, ?_, hxt⟩⟩
  · exact subset_of_mem_levelFibre he.1 h.card_le ⟨hx, hxt⟩ he.2.1
  · have hsub := subset_of_mem_levelFibre he.1 h.card_le ⟨hx, hxt⟩
    have h1 := Finset.card_lt_card (hsub.ssubset_of_ne hne.symm)
    have h2 := h.card_le t ht
    rw [he.2.2] at h1
    omega
  · rintro rfl
    exact absurd (he.2.2.symm.trans ht.2.2) (by omega)

/-- The half of the fibre of an edge is a disc, bounded in the other half and in the pieces of the
triangles. -/
theorem exists_discMap (he : e ∈ facesAt K X v 2) (b : Bool) :
    ∃ φ : ℂ → E, ContinuousOn φ (closedBall 0 1) ∧
      BijOn φ (closedBall 0 1) (levelFibre K X e ∩ A b) ∧
      φ '' sphere 0 1 = levelFibre K X e ∩ A b ∩
        (A (!b) ∪ ⋃ t ∈ facesAt K X v 3, levelPiece K X t) := by
  obtain ⟨φ, hc, hb, hs⟩ := exists_halfFibre_ball (b := b) h.toIsHalvedAt he.1 he.2.1 (n := 2) (by rw [he.2.2])
  obtain ⟨g, hg, hgs⟩ := exists_euclideanCell 2
  let R := Complex.orthonormalBasisOneI.repr
  have hgb : BijOn g (closedBall 0 1) (closedBall 0 1) := hg ▸ g.injective.injOn.bijOn_image
  have hR : BijOn R (closedBall 0 1) (closedBall 0 1) := by
    have := R.injective.injOn.bijOn_image (s := closedBall (0 : ℂ) 1)
    rwa [R.image_closedBall, map_zero] at this
  refine ⟨φ ∘ g ∘ R, hc.comp (g.continuous.comp R.continuous).continuousOn (hgb.comp hR).mapsTo,
    hb.comp (hgb.comp hR), ?_⟩
  rw [image_comp, image_comp, R.image_sphere, map_zero, hgs, hs]
  ext x
  simp only [mem_inter_iff, mem_union, mem_ofPred_eq, mem_iUnion, exists_prop]
  exact and_congr_right fun hx => or_congr_right (h.other_piece_iff_of_edge he hx.1)

/-- An angle on the half of the fibre of a triangle reaches its ends just in the other half. -/
theorem abs_angle_eq_one_iff (ht : t ∈ facesAt K X v 3) {b : Bool} {θ : E → ℝ}
    (hθc : ContinuousOn θ (levelFibre K X t ∩ A b))
    (hθ : BijOn θ (levelFibre K X t ∩ A b) (Icc (-1) 1)) (hx : x ∈ levelFibre K X t ∩ A b) :
    (θ x = -1 ∨ θ x = 1) ↔ x ∈ A (!b) := by
  obtain ⟨φ, hc, hb, hs⟩ := exists_halfFibre_ball (b := b) h.toIsHalvedAt ht.1 ht.2.1 (n := 1) (by rw [ht.2.2])
  have hother : ∀ y ∈ levelFibre K X t, ¬ ∃ t' ∈ (restrict K X).faces, t' ≠ t ∧
      y ∈ levelPiece K X t' := by
    rintro y hy ⟨t', ht', hne, hy'⟩
    have hsub := subset_of_mem_levelFibre ht.1 h.card_le ⟨hy, hy'⟩
    have h1 := Finset.card_lt_card (hsub.ssubset_of_ne hne.symm)
    have h2 := h.card_le t' ht'
    rw [ht.2.2] at h1
    omega
  let u : ℝ → Fin 1 → ℝ := fun a _ => a
  have hnu : ∀ a, ‖u a‖ = |a| := fun a => by simp [u, pi_norm_const]
  have hu : MapsTo u (Icc (-1) 1) (closedBall 0 1) := fun a ha =>
    mem_closedBall_zero_iff.2 (by rw [hnu]; exact abs_le.2 ha)
  let f : ℝ → ℝ := θ ∘ φ ∘ u
  have hfc : ContinuousOn f (Icc (-1) 1) := hθc.comp (hc.comp (by fun_prop) hu) (hb.mapsTo.comp hu)
  have hfi : InjOn f (Icc (-1) 1) := hθ.injOn.comp (hb.injOn.comp
    (fun a _ c _ e => congrFun e 0) hu) (hb.mapsTo.comp hu)
  have hfm : MapsTo f (Icc (-1) 1) (Icc (-1) 1) := hθ.mapsTo.comp (hb.mapsTo.comp hu)
  obtain ⟨y, hy, rfl⟩ := hb.surjOn hx
  obtain ⟨a, rfl⟩ : ∃ a, u a = y := ⟨y 0, funext fun i => congrArg y (Subsingleton.elim 0 i)⟩
  rw [mem_closedBall_zero_iff, hnu, abs_le] at hy
  have hsph : φ (u a) ∈ A (!b) ↔ a = -1 ∨ a = 1 := by
    rw [or_comm, ← abs_eq (zero_le_one (α := ℝ)), ← hnu, ← mem_sphere_zero_iff_norm]
    refine ⟨fun hA => ?_, fun hu' => ?_⟩
    · obtain ⟨z, hz, e⟩ := hs.superset ⟨hx, .inl hA⟩
      rwa [← hb.injOn (sphere_subset_closedBall hz) (hu hy) e]
    · exact (hs.subset (mem_image_of_mem φ hu')).2.resolve_right (hother _ hx.1)
  rw [hsph]
  have h1 : (-1 : ℝ) ∈ Icc (-1) 1 := by norm_num
  have h2 : (1 : ℝ) ∈ Icc (-1) 1 := by norm_num
  have hends : ∀ c ∈ ({-1, 1} : Set ℝ), ∃ d ∈ Icc (-1 : ℝ) 1, f d = c := fun c hc => by
    obtain ⟨z, hz, e⟩ := hθ.surjOn (show c ∈ Icc (-1 : ℝ) 1 by
      rcases hc with rfl | rfl <;> norm_num)
    obtain ⟨w, hw, rfl⟩ := hb.surjOn hz
    obtain ⟨d, rfl⟩ : ∃ d, u d = w := ⟨w 0, funext fun i => congrArg w (Subsingleton.elim 0 i)⟩
    rw [mem_closedBall_zero_iff, hnu, abs_le] at hw
    exact ⟨d, hw, e⟩
  obtain ⟨p, hp, hfp⟩ := hends (-1) (.inl rfl)
  obtain ⟨q, hq, hfq⟩ := hends 1 (.inr rfl)
  show (f a = -1 ∨ f a = 1) ↔ _
  rcases hfc.strictMonoOn_of_injOn_Icc' (by norm_num) hfi with hm | hm
  · have e1 : f (-1) = -1 :=
      le_antisymm ((hm.monotoneOn h1 hp hp.1).trans hfp.le) (hfm h1).1
    have e2 : f 1 = 1 := le_antisymm (hfm h2).2 (hfq.ge.trans (hm.monotoneOn hq h2 hq.2))
    exact ⟨fun h => h.imp (fun h => hfi hy h1 (h.trans e1.symm))
      fun h => hfi hy h2 (h.trans e2.symm),
      by rintro (rfl | rfl); exacts [.inl e1, .inr e2]⟩
  · have e1 : f (-1) = 1 := le_antisymm (hfm h1).2 (hfq.ge.trans (hm.antitoneOn h1 hq hq.1))
    have e2 : f 1 = -1 := le_antisymm ((hm.antitoneOn hp h2 hp.2).trans hfp.le) (hfm h2).1
    exact ⟨fun h => h.symm.imp (fun h => hfi hy h1 (h.trans e1.symm))
      fun h => hfi hy h2 (h.trans e2.symm),
      by rintro (rfl | rfl); exacts [.inr e1, .inl e2]⟩

/-- In the common part some point of the piece of the vertex is in no other piece. -/
theorem exists_free_point :
    ∃ x ∈ levelPiece K X {v}, (∀ b, x ∈ A b) ∧
      ∀ u ∈ X, u ≠ v → bary K u x = 0 := by
  classical
  have hbd := fun {t : Finset E} (ht : v ∈ t) => mem_boundary_restrict_iff (b := true) h.manifold
    h.notMem_boundary h.half h.middle h.cover ht
  have hH : ({v} : Finset E) ∈ (restrict K (A true ∩ A false)).faces := ⟨h.mem.1, fun u hu =>
    h.mem_middle {v} h.mem.1 (Finset.mem_singleton_self v) u hu (h.mem.2 hu)⟩
  obtain ⟨-, r, hr, hvr, hrc, w, hw, huniq⟩ := (hbd (Finset.mem_singleton_self v)).2 hH
  have hrH := (hbd (Finset.singleton_subset_iff.1 hvr)).1
    ⟨hr, r, hr, subset_rfl, hrc, w, hw, huniq⟩
  obtain ⟨p, hp, hpX⟩ : ∃ p ∈ r, p ∉ X := by
    by_contra! hall
    have := h.card_le r ⟨hrH.1, fun u hu => hall u hu⟩
    omega
  have hpv : p ≠ v := fun e => hpX (e ▸ h.vertex_mem)
  have hsub : ({v, p} : Finset E) ⊆ r := by simpa [Finset.insert_subset_iff, hp] using hvr
  have hK : ({v, p} : Finset E) ∈ K.faces := K.down_closed hrH.1 hsub (by simp)
  set x : E := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • p
  have hxh : x ∈ convexHull ℝ (({v, p} : Finset E) : Set E) :=
    (convex_convexHull ℝ _) (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (by norm_num) (by norm_num) (by norm_num)
  have hb : ∀ u, bary K u x = if u ∈ ({v, p} : Finset E) then 1 / 2 else 0 := fun u => by
    have := bary_eq (v := u) hK (w := fun _ => (1 / 2 : ℝ)) (fun _ _ => by norm_num)
      (by rw [Finset.sum_pair hpv.symm]; norm_num)
    rw [Finset.sum_pair hpv.symm] at this
    convert this
  have hzero : ∀ u ∈ X, u ≠ v → bary K u x = 0 := fun u huX hu => by
    rw [hb, if_neg]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hu, fun e => hpX (e ▸ huX)⟩
  refine ⟨x, ⟨⟨K.convexHull_subset_space hK hxh, ?_⟩, fun u hu => ?_, fun u huX hu => ?_⟩,
    fun b => ?_, hzero⟩
  · rw [weightIn_eq_sum_of (V := {v}) (K.convexHull_subset_space hK hxh)
      (by simpa using h.vertex_mem) fun u huX hu => hzero u huX (by simpa using hu),
      Finset.sum_singleton, hb, if_pos (by simp)]
  · rw [Finset.mem_singleton.1 hu, hb, if_pos (by simp)]
    norm_num
  · rw [hzero u huX (by simpa using hu)]
    norm_num
  · refine (h.full b).subset (mem_biUnion (x := ({v, p} : Finset E)) ⟨hK, fun u hu => ?_⟩ hxh)
    have := hrH.2 (hsub hu)
    cases b
    exacts [this.2, this.1]

end IsVertexCut

end Canon.ShadowRow

end
