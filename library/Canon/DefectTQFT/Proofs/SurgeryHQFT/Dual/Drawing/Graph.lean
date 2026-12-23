/-
Ribbons and coupons in a bordism as a drawn graph with ends.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Diagram
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Skein.WideStrip

/-!
# Ribbons and coupons in a bordism drawn in the cube

Every family of ribbons and coupons in a bordism is a ribbon graph of decorated cobordisms: the
diagram of a reading, embedded by the inverse of the reading on the interior points, has the same
figure and the same points.

## Main definitions

* `DefectTQFT.BordismRibbons.Reading.cobordismGraph`: the graph of a reading.

## Main results

* `DefectTQFT.BordismRibbons.exists_cobordismGraph`
-/

open Set Function Filter CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.BordismRibbons

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {T : BordismRibbons S S' W}

namespace Reading

variable (F : T.Reading)

/-- The interior points of the domain of the reading. -/
def innerDom : Set W.carrier :=
  F.dom ∩ (𝓡∂ (2 + 1)).interior W.carrier

theorem isOpen_innerDom : IsOpen F.innerDom :=
  F.isOpen_dom.inter ((𝓡∂ (2 + 1)).isOpen_interior (by simp : (∞ : WithTop ℕ∞) ≠ 0))

/-- Their image in space. -/
def spaceNhd : Set (ℝ × ℝ × ℝ) :=
  F.map '' F.innerDom

theorem isLocalDiffeomorphAt_map {x : W.carrier} (hx : x ∈ F.innerDom) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F.map x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx.2
    (eventually_of_mem (F.isOpen_dom.mem_nhds hx.1) fun _ hy => F.contMDiffAt_map hy)
    (F.bijective _ hx.1)

theorem isOpen_spaceNhd : IsOpen F.spaceNhd :=
  Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt F.isOpen_innerDom fun _ hx =>
    F.isLocalDiffeomorphAt_map hx

/-- The inverse of the reading on the interior points. -/
def inverse (h : F.spaceNhd.Nonempty) : ℝ × ℝ × ℝ → W.carrier :=
  @invFunOn _ _ ⟨h.choose_spec.choose⟩ F.map F.innerDom

theorem inverse_map (h : F.spaceNhd.Nonempty) {x : W.carrier} (hx : x ∈ F.innerDom) :
    F.inverse h (F.map x) = x :=
  haveI : Nonempty W.carrier := ⟨x⟩
  (F.injOn.mono inter_subset_left).leftInvOn_invFunOn hx

theorem contMDiffAt_inverse (h : F.spaceNhd.Nonempty) {x : W.carrier} (hx : x ∈ F.innerDom) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (F.inverse h) (F.map x) := by
  have hf := F.isLocalDiffeomorphAt_map hx
  have hc : ContinuousAt hf.localInverse (F.map x) := hf.localInverse_contMDiffAt.continuousAt
  have hx' : hf.localInverse (F.map x) = x := hf.localInverse_left_inv hf.localInverse_mem_target
  refine hf.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hf.localInverse.open_source.mem_nhds hf.localInverse_mem_source,
    hc.preimage_mem_nhds (by rw [hx']; exact F.isOpen_innerDom.mem_nhds hx)] with y hy1 hy2
  have h2 : F.map (hf.localInverse y) = y := hf.localInverse_right_inv hy1
  calc F.inverse h y = F.inverse h (F.map (hf.localInverse y)) := by rw [h2]
    _ = hf.localInverse y := F.inverse_map h hy2

theorem mfderiv_inverse (h : F.spaceNhd.Nonempty) {x : W.carrier} (hx : x ∈ F.innerDom)
    (v : EuclideanSpace ℝ (Fin (2 + 1))) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F.inverse h) (F.map x) (F.push x v) = v := by
  have he : F.inverse h ∘ F.map =ᶠ[𝓝 x] id :=
    eventually_of_mem (F.isOpen_innerDom.mem_nhds hx) fun y hy => F.inverse_map h hy
  have h1 := mfderiv_comp x ((F.contMDiffAt_inverse h hx).mdifferentiableAt (by simp))
    (F.mdifferentiableAt_map hx.1)
  rw [he.mfderiv_eq, mfderiv_id] at h1
  exact (DFunLike.congr_fun h1 v).symm

theorem preservesAt_inverse (h : F.spaceNhd.Nonempty) {x : W.carrier} (hx : x ∈ F.innerDom) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation (F.inverse h) (F.map x) :=
  Manifold.Orientation.PreservesAt.of_comp_right (F.preserves _ hx.1 hx.2)
    (Manifold.Orientation.preservesAt_of_eventuallyEq_id _
      (eventually_of_mem (F.isOpen_innerDom.mem_nhds hx) fun y hy => F.inverse_map h hy))
    ((F.contMDiffAt_inverse h hx).mdifferentiableAt (by simp)) (F.mdifferentiableAt_map hx.1)

/-- A point of a core read in the open cube is an interior point. -/
theorem strand_mem_innerDom {r : Fin T.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hc : F.map (T.strand r s) ∈ openCube) : T.strand r s ∈ F.innerDom := by
  refine ⟨F.strand_mem_dom r hs, by_contra fun hint => ?_⟩
  obtain ⟨e, he, rfl⟩ : ∃ e, T.graph.IsFree (r, e) ∧ s = level e := by
    by_contra hne
    exact hint (T.strand_interior r s hs fun e he hse => hne ⟨e, he, hse⟩)
  obtain ⟨_ | _, p, hp, -, -, hst, -⟩ := T.free_end (r, e) he
  · rw [show T.strand r (level e) = W.inEnd p.pt from hst, F.map_inEnd ⟨p, hp⟩] at hc
    exact lt_irrefl _ hc.2.1
  · rw [show T.strand r (level e) = W.outEnd p.pt from hst, F.map_outEnd ⟨p, hp⟩] at hc
    exact lt_irrefl _ hc.2.2

theorem plaque_mem_innerDom (c : Fin T.graph.coupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    T.plaque c q ∈ F.innerDom :=
  ⟨F.plaque_mem_dom c hq, T.plaque_interior c q hq⟩

theorem strand_half_mem_innerDom (r : Fin T.graph.ribbons) :
    T.strand r (1 / 2) ∈ F.innerDom := by
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨F.strand_mem_dom r hh, T.strand_interior r _ hh fun e _ => by
    cases e <;> simp [level]⟩

/-- The drawn part lies over interior points. -/
theorem exists_of_mem_support {x : ℝ × ℝ × ℝ} (hx : x ∈ F.diagram.support ∩ openCube) :
    ∃ y ∈ T.points, y ∈ F.innerDom ∧ F.map y = x := by
  rcases hx.1 with h | h
  · obtain ⟨r, s, hs, hsx⟩ := mem_iUnion.1 h
    have h' : F.map (T.strand r s) = x := (F.curve_eq r hs).symm.trans hsx
    exact ⟨_, T.strand_mem_points r hs, F.strand_mem_innerDom hs (h'.symm ▸ hx.2), h'⟩
  · obtain ⟨c, q, hq, hqx⟩ := mem_iUnion.1 h
    exact ⟨_, T.plaque_mem_points c hq, F.plaque_mem_innerDom c hq,
      (F.square_eq c hq).symm.trans hqx⟩

theorem collar_mem_innerDom_bottom (p : S.marks) {q : ℝ × ℝ} (hq : q ∈ F.bottomSet p) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) F.width) :
    W.inCollar (Manifold.halfLineMk u, F.bottomMap p q) ∈ F.innerDom := by
  refine ⟨(F.bottom_product p q hq u (Ioo_subset_Ico_self hu)).1, ?_⟩
  rw [ModelWithCorners.interior, mem_ofPred_eq,
    ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  rcases W.boundary_eq.le hb with ⟨z, hz, e⟩ | ⟨z, -, e⟩
  · have h := congrArg (fun w => w.1.1 0) (W.injective_inCollar e)
    simp [show z.1.1 0 = 0 from hz, Manifold.halfLineMk, max_eq_left hu.1.le] at h
    linarith [hu.1]
  · exact disjoint_left.1 W.disjoint_range (mem_range_self _) ⟨z, e⟩

theorem collar_mem_innerDom_top (p : S'.marks) {q : ℝ × ℝ} (hq : q ∈ F.topSet p) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) F.width) :
    W.outCollar (Manifold.halfLineMk u, F.topMap p q) ∈ F.innerDom := by
  refine ⟨(F.top_product p q hq u (Ioo_subset_Ico_self hu)).1, ?_⟩
  rw [ModelWithCorners.interior, mem_ofPred_eq,
    ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro hb
  rcases W.boundary_eq.le hb with ⟨z, -, e⟩ | ⟨z, hz, e⟩
  · exact disjoint_left.1 W.disjoint_range ⟨z, e⟩ (mem_range_self _)
  · have h := congrArg (fun w => w.1.1 0) (W.injective_outCollar e)
    simp [show z.1.1 0 = 0 from hz, Manifold.halfLineMk, max_eq_left hu.1.le] at h
    linarith [hu.1]

theorem exists_isProductEnd_bottom (p : S.marks) :
    ∃ h, IsProductEnd W.inCollar F.spaceNhd (F.inverse h) false
      (F.bottom p, F.bottomVec p, p.1.colour, p.1.positive) p.1 := by
  obtain ⟨hU, hm, -, hpt, -⟩ := F.bottomMap_spec p
  have hh : F.width / 2 ∈ Ioo (0 : ℝ) F.width := ⟨half_pos F.width_pos, half_lt_self F.width_pos⟩
  have h : F.spaceNhd.Nonempty :=
    ⟨_, mem_image_of_mem F.map (F.collar_mem_innerDom_bottom p hm hh)⟩
  refine ⟨h, rfl, rfl, F.bottomMap p, fun u => F.scale * u, F.bottomSet p, F.width, hU, hm,
    F.width_pos, by fun_prop, fun u hu => ⟨mul_pos F.scale_pos hu.1,
      (mul_lt_mul_of_pos_left hu.2 F.scale_pos).trans F.scale_width⟩, ?_, hpt,
    F.mfderiv_bottomVec p, fun q hq u hu => ?_⟩
  · exact Tendsto.mono_left (Continuous.tendsto' (by fun_prop) 0 _ (by simp [level]))
      nhdsWithin_le_nhds
  · have hin := F.collar_mem_innerDom_bottom p hq hu
    have hval := (F.bottom_product p q hq u (Ioo_subset_Ico_self hu)).2
    exact ⟨hval ▸ mem_image_of_mem F.map hin, by rw [← hval]; exact F.inverse_map h hin⟩

theorem exists_isProductEnd_top (p : S'.marks) :
    ∃ h, IsProductEnd W.outCollar F.spaceNhd (F.inverse h) true
      (F.top p, F.topVec p, p.1.colour, p.1.positive) p.1 := by
  obtain ⟨hU, hm, -, hpt, -⟩ := F.topMap_spec p
  have hh : F.width / 2 ∈ Ioo (0 : ℝ) F.width := ⟨half_pos F.width_pos, half_lt_self F.width_pos⟩
  have h : F.spaceNhd.Nonempty :=
    ⟨_, mem_image_of_mem F.map (F.collar_mem_innerDom_top p hm hh)⟩
  refine ⟨h, rfl, rfl, F.topMap p, fun u => 1 - F.scale * u, F.topSet p, F.width, hU, hm,
    F.width_pos, by fun_prop, fun u hu => ⟨by
      linarith [(mul_lt_mul_of_pos_left hu.2 F.scale_pos).trans F.scale_width],
      by linarith [mul_pos F.scale_pos hu.1]⟩, ?_, hpt,
    F.mfderiv_topVec p, fun q hq u hu => ?_⟩
  · exact Tendsto.mono_left (Continuous.tendsto' (by fun_prop) 0 _ (by simp [level]))
      nhdsWithin_le_nhds
  · have hin := F.collar_mem_innerDom_top p hq hu
    have hval := (F.top_product p q hq u (Ioo_subset_Ico_self hu)).2
    exact ⟨hval ▸ mem_image_of_mem F.map hin, by rw [← hval]; exact F.inverse_map h hin⟩

/-- **The graph of the reading.** -/
def cobordismGraph : CobordismGraph (S := S) (S' := S') W where
  bottom := F.bottomBoundary
  top := F.topBoundary
  diagram := F.diagram
  nhd := F.spaceNhd
  chart := F.inverse
  isOpen_nhd := F.isOpen_spaceNhd
  support_subset_nhd x hx := by
    obtain ⟨y, -, hy, rfl⟩ := F.exists_of_mem_support hx
    exact mem_image_of_mem _ hy
  contMDiffOn_chart h := by
    rintro _ ⟨x, hx, rfl⟩
    exact (F.contMDiffAt_inverse h hx).contMDiffWithinAt
  injOn_chart h := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [F.inverse_map h hx, F.inverse_map h hy] at e
    rw [e]
  preservesAt_chart h := by
    rintro _ ⟨x, hx, rfl⟩
    exact F.preservesAt_inverse h hx
  bottom_end := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, p.2, F.exists_isProductEnd_bottom p⟩
  marks_bottom p hp := ⟨_, mem_range_self ⟨p, hp⟩, F.exists_isProductEnd_bottom ⟨p, hp⟩⟩
  top_end := by
    rintro _ ⟨p, rfl⟩
    exact ⟨_, p.2, F.exists_isProductEnd_top p⟩
  marks_top p hp := ⟨_, mem_range_self ⟨p, hp⟩, F.exists_isProductEnd_top ⟨p, hp⟩⟩

/-- The graph has the same points. -/
theorem support_cobordismGraph : F.cobordismGraph.support = T.points := by
  apply Subset.antisymm
  · rintro z ((hz | ⟨_, ⟨m, hm, rfl⟩, rfl⟩) | ⟨_, ⟨m, hm, rfl⟩, rfl⟩)
    · obtain ⟨h, x, hx, rfl⟩ := mem_iUnion.1 hz
      obtain ⟨y, hy, hyd, rfl⟩ := F.exists_of_mem_support hx
      show F.inverse h (F.map y) ∈ T.points
      rw [F.inverse_map h hyd]
      exact hy
    · obtain ⟨b, -, -, -, hst, -⟩ := T.exists_end_bottom hm
      exact hst ▸ T.strand_mem_points _ (level_mem _)
    · obtain ⟨b, -, -, -, hst, -⟩ := T.exists_end_top hm
      exact hst ▸ T.strand_mem_points _ (level_mem _)
  · have key : ∀ y ∈ F.innerDom, F.map y ∈ F.diagram.support ∩ openCube →
        y ∈ F.cobordismGraph.support := fun y hy hm => by
      have h : F.spaceNhd.Nonempty := ⟨_, mem_image_of_mem F.map hy⟩
      exact Or.inl (Or.inl (mem_iUnion.2 ⟨h, F.map y, hm, F.inverse_map h hy⟩))
    rintro y (hy | hy)
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hy
      by_cases hfree : ∃ e, T.graph.IsFree (r, e) ∧ s = level e
      · obtain ⟨e, he, rfl⟩ := hfree
        obtain ⟨_ | _, p, hp, -, -, hst, -⟩ := T.free_end (r, e) he
        · exact Or.inl (Or.inr ⟨_, ⟨p, hp, rfl⟩, hst.symm⟩)
        · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, hst.symm⟩
      · have hint := T.strand_interior r s hs fun e he hse => hfree ⟨e, he, hse⟩
        exact key _ ⟨F.strand_mem_dom r hs, hint⟩
          ⟨Or.inl (mem_iUnion.2 ⟨r, s, hs, F.curve_eq r hs⟩),
            F.mem_openCube _ (T.strand_mem_points r hs) hint⟩
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hy
      exact key _ (F.plaque_mem_innerDom c hq)
        ⟨Or.inr (mem_iUnion.2 ⟨c, q, hq, F.square_eq c hq⟩),
          F.mem_openCube _ (T.plaque_mem_points c hq) (T.plaque_interior c q hq)⟩

/-- A point of the figure of the diagram in the open cube, carried back. -/
theorem image_strandFigure (h : F.spaceNhd.Nonempty) {r : Fin T.graph.ribbons} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hx : T.strand r s ∈ F.innerDom) (a b c : ℝ) :
    (⟨F.inverse h (F.curve r s),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F.inverse h) (F.curve r s)
        ((a * outward (T.graph.dir r)) • deriv (F.curve r) s),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F.inverse h) (F.curve r s)
        (b • F.normal r s + c • deriv (F.curve r) s), T.colouring.ribbon r⟩ :
      Σ x : W.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
    ⟨T.strand r s,
      ((a * outward (T.graph.dir r)) •
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (T.strand r) (Icc 0 1) s (1 : ℝ),
      b • T.framing r s +
        c • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (T.strand r) (Icc 0 1) s (1 : ℝ),
      T.colouring.ribbon r)⟩ := by
  set L : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F.inverse h) (F.map (T.strand r s))
  have hL : ∀ v, L (F.push (T.strand r s) v) = v := F.mfderiv_inverse h hx
  rw [F.deriv_curve r hs, F.normal_eq r hs, F.curve_eq r hs]
  refine Sigma.ext (F.inverse_map h hx) (heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl)))
  · exact (L.map_smul _ _).trans (congrArg (_ • ·) (hL _))
  · exact (L.map_add _ _).trans (congrArg₂ (· + ·) ((L.map_smul _ _).trans
      (congrArg (_ • ·) (hL _))) ((L.map_smul _ _).trans (congrArg (_ • ·) (hL _))))

/-- The graph has the same figure. -/
theorem figure_cobordismGraph : F.cobordismGraph.figure = T.figure := by
  by_cases h : F.spaceNhd.Nonempty
  · have hplaque : ∀ c, F.inverse h ∘ unitSquare.domRestrict (F.square c) =
        unitSquare.domRestrict (T.plaque c) := fun c => funext fun q => by
      show F.inverse h (F.square c q.1) = T.plaque c q.1
      rw [F.square_eq c q.2, F.inverse_map h (F.plaque_mem_innerDom c q.2)]
    rw [show F.cobordismGraph.figure = _ from iSup_pos h]
    refine Prod.ext (Subset.antisymm ?_ ?_) (Subset.antisymm ?_ ?_)
    · rintro _ ⟨z, ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, hcube⟩, rfl⟩
      have hcube' : F.curve r s ∈ openCube := hcube
      rw [F.curve_eq r hs] at hcube'
      have hx := F.strand_mem_innerDom hs hcube'
      exact ⟨r, s, hs, a, ha, b, hb, c, hx.2, F.image_strandFigure h hs hx a b c⟩
    · rintro _ ⟨r, s, hs, a, ha, b, hb, c, hint, rfl⟩
      refine ⟨(F.curve r s, _, _, _), ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩,
        F.image_strandFigure h hs ⟨F.strand_mem_dom r hs, hint⟩ a b c⟩
      show F.curve r s ∈ openCube
      rw [F.curve_eq r hs]
      exact F.mem_openCube _ (T.strand_mem_points r hs) hint
    · rintro w ⟨_, ⟨c, rfl⟩, hw, hsame⟩
      exact ⟨c, hw, hplaque c ▸ hsame⟩
    · rintro w ⟨c, hw, hsame⟩
      exact ⟨_, ⟨c, rfl⟩, hw, (hplaque c).symm ▸ hsame⟩
  · rw [show F.cobordismGraph.figure = _ from iSup_neg h]
    refine Prod.ext (Eq.symm (eq_empty_iff_forall_notMem.2 ?_))
      (Eq.symm (eq_empty_iff_forall_notMem.2 ?_))
    · rintro _ ⟨r, -⟩
      exact h ⟨_, mem_image_of_mem F.map (F.strand_half_mem_innerDom r)⟩
    · rintro _ ⟨c, -⟩
      exact h ⟨_, mem_image_of_mem F.map
        (F.plaque_mem_innerDom c (q := (0, 0)) ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)⟩

end Reading

/-- **Ribbons and coupons in a bordism are drawn in the cube**: some ribbon graph of decorated
cobordisms has their figure and their points. -/
theorem exists_cobordismGraph (T : BordismRibbons S S' W) :
    ∃ G : CobordismGraph (S := S) (S' := S') W, G.figure = T.figure ∧ G.support = T.points := by
  obtain ⟨F⟩ := T.exists_reading
  exact ⟨F.cobordismGraph, F.figure_cobordismGraph, F.support_cobordismGraph⟩

end DefectTQFT.BordismRibbons

end
