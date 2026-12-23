/-
The half twist of a pair of pants at two boundary circles of a surface.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.HalfTwistChart
import Canon.Lemmas.AdditionalLemmas.Lego.HalfTwistPaths
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Gluing
import Canon.Lemmas.Manifold.InteriorConnected
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartCriterion

/-!
# Half twists which exchange two boundary circles

The chart of a pair of pants is open where it meets the boundary of the surface.  So if both holes
lie over boundary circles, then the half twist of the pair of pants is a homeomorphism of the
surface.  It carries the marking to one from which a braiding leads back.

## Main results

* `AdditionalLemmas.Lego.image_mem_nhds`: charts are open at the boundary.
* `AdditionalLemmas.Lego.exists_halfTwist`: the half twist.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Surface Surface.Planar
open BordismPresentation BordismPresentation.Markings BordismPresentation.GenusZero

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X} {V : Set S} {φ : ℂ → S} {z w : ℂ}

/-- The curves of a marking cover a closed set off the boundary. -/
theorem compl_curves_mem_nhds (M : Marking X) {x : S} (hx : x ∈ I.boundary S) :
    (⋃₀ M.curves)ᶜ ∈ 𝓝 x := by
  have := X.t2Space
  have h : IsClosed (⋃₀ M.curves) := by
    rw [sUnion_eq_biUnion]
    refine M.finite_curves.isClosed_biUnion fun c hc => ?_
    obtain ⟨γ, hγ, rfl⟩ := M.isSimpleClosedCurve c hc
    exact (isCompact_range hγ.continuous).isClosed
  exact h.isOpen_compl.mem_nhds fun ⟨c, hc, hxc⟩ =>
    disjoint_left.1 (M.disjoint_boundary c hc) hxc hx

/-- Points of the closed pair of pants over the interior but not over curves. -/
theorem mem_open_of_apply (hφ : IsPieceChart X M.curves V 2 pantsHoles φ)
    (hz : z ∈ holedDisc 2 pantsHoles) (hi : φ z ∉ I.boundary S) (hc : φ z ∉ ⋃₀ M.curves) :
    z ∈ openHoledDisc 2 pantsHoles := by
  refine (mem_pants_iff.1 hz).resolve_right fun ⟨C, hC, hzC⟩ => ?_
  rcases (hφ.2.2.2.2.1 C hC).2 with h | ⟨y, -, hy⟩
  · exact hc ⟨_, h, mem_image_of_mem φ hzC⟩
  · exact hi (connectedComponentIn_subset _ _ (hy ▸ mem_image_of_mem φ hzC))

/-- The closed pair of pants is the closure of the open one. -/
theorem mem_closure_open (hz : z ∈ holedDisc 2 pantsHoles) :
    z ∈ closure (openHoledDisc 2 pantsHoles) := by
  rcases mem_pants_iff.1 hz with h | ⟨C, hC, hzC⟩
  · exact subset_closure h
  · exact (FurtherTheorems.MaximalMarkings.circle_spec (by norm_num)
      (by simp [pantsHoles]; norm_num) (by
        simp [pantsHoles, Set.pairwise_insert, dist_eq_norm]
        norm_num) hC hzC).2.2

variable [FiniteDimensional ℝ E]

/-- **Charts are open at the boundary** of the surface. -/
theorem image_mem_nhds (hφ : IsPieceChart X M.curves V 2 pantsHoles φ)
    (hz : z ∈ holedDisc 2 pantsHoles) (hb : φ z ∈ I.boundary S) {U : Set ℂ} (hU : U ∈ 𝓝 z) :
    φ '' (holedDisc 2 pantsHoles ∩ U) ∈ 𝓝 (φ z) := by
  have := X.t2Space
  have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
  -- a circle about the point which does not meet its fibre
  have hcirc : (circles 2 pantsHoles).Finite := (pantsHoles.finite_toSet.image _).insert _
  have hfin : ({w ∈ holedDisc 2 pantsHoles | φ w = φ z} \ {z}).Finite := by
    refine Finite.subset (hcirc.biUnion fun C hC =>
      (?_ : (C ∩ φ ⁻¹' {φ z}).Subsingleton).finite) fun w hw => ?_
    · exact fun u hu v hv => (hφ.2.2.2.2.1 C hC).1 hu.1 hv.1 (hu.2.trans hv.2.symm)
    · obtain ⟨C, hC, hwC⟩ := (mem_pants_iff.1 hw.1.1).resolve_left fun h =>
        (mem_region.1 (subset_region hφ.2.2.1 (mem_image_of_mem _ h))).1 (hw.1.2 ▸ hb)
      exact mem_biUnion hC ⟨hwC, hw.1.2⟩
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hU
    (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  have hcl : ∀ A, IsClosed A → IsClosed (φ '' (holedDisc 2 pantsHoles ∩ A)) := fun A hA =>
    ((isCompact_closedPants.inter_right hA).image_of_continuousOn
      (hφ.1.mono inter_subset_left)).isClosed
  have hzr : φ z ∉ φ '' (holedDisc 2 pantsHoles ∩ sphere z r) := by
    rintro ⟨w, ⟨hw, hwr⟩, e⟩
    refine (hrU (sphere_subset_closedBall hwr)).2 ⟨⟨hw, e⟩, ?_⟩
    rintro rfl
    exact hr.ne' (by simpa using hwr.symm)
  obtain ⟨N, hN, hNs, hpre⟩ := Manifold.exists_nhds_isPreconnected_inter_interior I (φ z)
    (inter_mem (compl_curves_mem_nhds M hb) ((hcl _ isClosed_sphere).isOpen_compl.mem_nhds hzr))
  -- the interior near the boundary point is in the pair of pants
  have hsub : N ∩ I.interior S ⊆ φ '' (openHoledDisc 2 pantsHoles ∩ ball z r) := by
    refine hpre.subset_left_of_subset_union (isOpen_image_planeMap I X.finrank_eq_two
      ((isOpen_openHoledDisc 2 _).inter isOpen_ball)
      (hφ.1.mono (inter_subset_left.trans (openHoledDisc_subset 2 _)))
      (hφ.2.1.mono inter_subset_left)) (hcl (closedBall z r) isClosed_closedBall).isOpen_compl
      (disjoint_compl_right.mono_left (image_mono (inter_subset_inter (openHoledDisc_subset 2 _)
        ball_subset_closedBall))) ?_ ?_
    · rintro x ⟨hx, hxi⟩
      by_cases h : x ∈ φ '' (holedDisc 2 pantsHoles ∩ closedBall z r)
      · obtain ⟨w, ⟨hw, hwr⟩, rfl⟩ := h
        refine Or.inl ⟨w, ⟨mem_open_of_apply hφ hw (disjoint_left.1
          (I.disjoint_interior_boundary (M := S)) hxi) (hNs hx).1, ?_⟩, rfl⟩
        exact (mem_closedBall.1 hwr).lt_of_ne fun h => (hNs hx).2 ⟨w, ⟨hw, h⟩, rfl⟩
      · exact Or.inr h
    · have := mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_open hz)
      obtain ⟨w, hw, hwr, hwN⟩ := (eventually_mem_nhdsWithin.and
        ((eventually_nhdsWithin_of_eventually_nhds (ball_mem_nhds z hr)).and
          (((hφ.1 z hz).mono (openHoledDisc_subset 2 _)).eventually hN))).exists
      refine ⟨φ w, ⟨hwN, ?_⟩, w, ⟨hw, hwr⟩, rfl⟩
      exact isInteriorPoint_of_notMem_boundary
        (mem_region.1 (subset_region hφ.2.2.1 (mem_image_of_mem _ hw))).1
  refine mem_of_superset (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hN)) ?_
  refine ((I.dense_interior (M := S)).open_subset_closure_inter isOpen_interior).trans
    ((closure_minimal ?_ (hcl (closedBall z r) isClosed_closedBall)).trans
      (image_mono (inter_subset_inter_right _ fun w hw => (hrU hw).1)))
  exact ((inter_subset_inter_left _ interior_subset).trans hsub).trans
    (image_mono (inter_subset_inter (openHoledDisc_subset 2 _) ball_subset_closedBall))

/-- Charts are injective at the boundary of the surface. -/
theorem eq_of_apply_mem_boundary (hφ : IsPieceChart X M.curves V 2 pantsHoles φ)
    (hz : z ∈ holedDisc 2 pantsHoles) (hw : w ∈ holedDisc 2 pantsHoles) (e : φ z = φ w)
    (hb : φ z ∈ I.boundary S) : z = w := by
  by_contra hne
  obtain ⟨U, W, hU, hW, hzU, hwW, hd⟩ := t2_separation hne
  obtain ⟨x, ⟨⟨⟨u, hu, rfl⟩, v, hv, huv⟩, hc⟩, hi⟩ := mem_closure_iff_nhds.1
    ((I.dense_interior (M := S)) (φ z)) _ (inter_mem (inter_mem
      (image_mem_nhds hφ hz hb (hU.mem_nhds hzU))
      (e ▸ image_mem_nhds hφ hw (e ▸ hb) (hW.mem_nhds hwW))) (compl_curves_mem_nhds M hb))
  have hi' := disjoint_left.1 (I.disjoint_interior_boundary (M := S)) hi
  have := hφ.2.1 (mem_open_of_apply hφ hv.1 (huv ▸ hi') (huv ▸ hc))
    (mem_open_of_apply hφ hu.1 hi' hc) huv
  exact disjoint_left.1 hd hu.2 (this ▸ hv.2)

/-- If the holes lie over the boundary, then the closed chart is injective. -/
theorem injOn_of_holes (hφ : IsPieceChart X M.curves V 2 pantsHoles φ)
    (hb : ∀ z, IsHole z → φ z ∈ I.boundary S) : InjOn φ (holedDisc 2 pantsHoles) := by
  intro z hz w hw e
  by_cases h : φ z ∈ I.boundary S
  · exact eq_of_apply_mem_boundary hφ hz hw e h
  have key : ∀ {z w}, z ∈ openHoledDisc 2 pantsHoles → ‖w‖ = 2 → φ z ≠ φ w := fun {z w} hz hw e =>
    apply_notMem_region hφ outer_mem_circles (mem_sphere_zero_iff_norm.2 hw)
      (e ▸ subset_region hφ.2.2.1 (mem_image_of_mem _ hz))
  rcases open_or_outer_or_hole hz with h₁ | h₁ | h₁ <;>
    rcases open_or_outer_or_hole hw with h₂ | h₂ | h₂
  · exact hφ.2.1 h₁ h₂ e
  · exact absurd e (key h₁ h₂)
  · exact absurd (e ▸ hb w h₂) h
  · exact absurd e.symm (key h₂ h₁)
  · exact (hφ.2.2.2.2.1 _ outer_mem_circles).1 (mem_sphere_zero_iff_norm.2 h₁)
      (mem_sphere_zero_iff_norm.2 h₂) e
  · exact absurd (e ▸ hb w h₂) h
  all_goals exact absurd (hb z h₁) h

/-- The half twist of the closed pair of pants is onto. -/
theorem exists_halfTwist_eq (hz : z ∈ holedDisc 2 pantsHoles) :
    ∃ w ∈ holedDisc 2 pantsHoles, halfTwist w = z := by
  rcases open_or_outer_or_hole hz with h | h | h | h
  · obtain ⟨w, hw, e⟩ := halfTwist_image_open.symm.subset h
    exact ⟨w, openHoledDisc_subset 2 _ hw, e⟩
  · exact ⟨z, hz, halfTwist_outer h.ge⟩
  · have h' : ‖z - 2 + 1‖ = 1 / 2 := by rwa [show z - 2 + 1 = z - 1 by ring]
    exact ⟨z - 2, circle_subset left_mem_circles (by rwa [mem_sphere_iff_norm, sub_neg_eq_add]),
      (halfTwist_left h'.le).trans (sub_add_cancel z 2)⟩
  · have h' : ‖z + 2 - 1‖ = 1 / 2 := by rwa [show z + 2 - 1 = z + 1 by ring]
    exact ⟨z + 2, circle_subset right_mem_circles (mem_sphere_iff_norm.2 h'),
      (halfTwist_right h'.le).trans (add_sub_cancel_right z 2)⟩

/-- **The half twist** of a pair of pants whose holes lie over the boundary of the surface. -/
theorem exists_halfTwist {g n : ℕ} (hS : IsOfType S g n 0) (hφ : M.IsStandardChart φ)
    (hb : ∀ z, IsHole z → φ z ∈ I.boundary S) :
    ∃ t : S ≃ₜ S, (∀ z ∈ holedDisc 2 pantsHoles, t (φ z) = φ (halfTwist z)) ∧
      (∀ x ∉ φ '' holedDisc 2 pantsHoles, t x = x) ∧
      PreservesInside X.orientation X.orientation t ∧ t '' X.markedPoints = X.markedPoints ∧
      ∀ N : Marking X, Marking.IsImage t M N → N.IsBraidingMove M := by
  have := X.t2Space
  have := X.compactSpace
  have hinj := injOn_of_holes hφ.1 hb
  -- the pair of pants with its holes is open
  let K : Set ℂ := {z ∈ holedDisc 2 pantsHoles | ‖z‖ < 2}
  have hO : IsOpen (φ '' K) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, ⟨hz, hz2⟩, rfl⟩
    have hU : {z : ℂ | ‖z‖ < 2} ∈ 𝓝 z := (isOpen_lt continuous_norm continuous_const).mem_nhds hz2
    rcases open_or_outer_or_hole hz with h | h | h
    · refine mem_of_superset ((isOpen_image_planeMap I X.finrank_eq_two (isOpen_openHoledDisc 2 _)
        (hφ.1.1.mono (openHoledDisc_subset 2 _)) hφ.1.2.1).mem_nhds (mem_image_of_mem _ h))
        (image_mono fun w hw => ⟨openHoledDisc_subset 2 _ hw, (mem_openHoledDisc_pants.1 hw).1⟩)
    · exact absurd h hz2.ne
    · exact image_mem_nhds hφ.1 hz (hb z h) hU
  have hK : ∀ {z}, z ∈ holedDisc 2 pantsHoles → φ z ∉ φ '' K → ‖z‖ = 2 := fun {z} hz h =>
    (mem_closedPants.1 hz).1.eq_of_not_lt fun h' => h ⟨z, ⟨hz, h'⟩, rfl⟩
  have hfix : ∀ {z}, ‖halfTwist z‖ = 2 → halfTwist z = z := fun {z} h =>
    halfTwistHomeo.injective (halfTwist_outer h.ge)
  -- the homeomorphism
  have : CompactSpace (holedDisc 2 pantsHoles) := isCompact_iff_compactSpace.1 isCompact_closedPants
  have : CompactSpace ↥(φ '' K)ᶜ := isCompact_iff_compactSpace.1 hO.isClosed_compl.isCompact
  have hc : Continuous fun z : holedDisc 2 pantsHoles => φ z :=
    continuousOn_iff_continuous_domRestrict.1 hφ.1.1
  have hm : ∀ z : holedDisc 2 pantsHoles, halfTwist z ∈ holedDisc 2 pantsHoles := fun z =>
    PantsPaths.halfTwist_mem z.2
  obtain ⟨t, ht⟩ := Jordan.exists_homeomorph_of_fibers (T' := S)
    (isCompact_univ (X := holedDisc 2 pantsHoles ⊕ ↥(φ '' K)ᶜ))
    (hc.sumElim continuous_subtype_val).continuousOn
    ((hc.comp ((halfTwistHomeo.continuous.comp continuous_subtype_val).subtype_mk hm)).sumElim
      continuous_subtype_val).continuousOn
    (by
      refine eq_univ_of_forall fun x => ?_
      by_cases h : x ∈ φ '' K
      · obtain ⟨z, hz, rfl⟩ := h
        exact ⟨.inl ⟨z, hz.1⟩, mem_univ _, rfl⟩
      · exact ⟨.inr ⟨x, h⟩, mem_univ _, rfl⟩)
    (by
      refine eq_univ_of_forall fun x => ?_
      by_cases h : x ∈ φ '' K
      · obtain ⟨z, hz, rfl⟩ := h
        obtain ⟨w, hw, rfl⟩ := exists_halfTwist_eq hz.1
        exact ⟨.inl ⟨w, hw⟩, mem_univ _, rfl⟩
      · exact ⟨.inr ⟨x, h⟩, mem_univ _, rfl⟩)
    (by
      have key : ∀ (z : holedDisc 2 pantsHoles) (x : ↥(φ '' K)ᶜ), φ z = x ↔ φ (halfTwist z) = x :=
        fun z x => by
          constructor <;> intro h
          · rw [halfTwist_outer (hK z.2 (h ▸ x.2)).ge, h]
          · rwa [hfix (hK (hm z) (h ▸ x.2))] at h
      rintro (z | x) - (w | y) -
      · exact (hinj.eq_iff z.2 w.2).trans (halfTwistHomeo.injective.eq_iff.symm.trans
          (hinj.eq_iff (hm z) (hm w)).symm)
      · exact key z y
      · exact eq_comm.trans ((key w x).trans eq_comm)
      · rfl)
  have ht₁ : ∀ z ∈ holedDisc 2 pantsHoles, t (φ z) = φ (halfTwist z) := fun z hz =>
    ht (.inl ⟨z, hz⟩) (mem_univ _)
  have ht₂ : ∀ x ∉ φ '' K, t x = x := fun x hx => ht (.inr ⟨x, hx⟩) (mem_univ _)
  have hψ := ArbitrarySeams.isPieceChart_comp_halfTwist hφ.1
  refine ⟨t, ht₁, fun x hx => ht₂ x fun h => hx (image_mono (fun z hz => hz.1) h), ?_, ?_, ?_⟩
  · -- orientation
    have h0 : (0 : ℂ) ∈ openHoledDisc 2 pantsHoles := by
      simp [openHoledDisc, pantsHoles]
      norm_num
    have hcon : IsPreconnected (I.boundary S)ᶜ := by
      rw [ModelWithCorners.compl_boundary]
      exact (isConnected_interior X hS).isPreconnected
    refine (preservesInside_or_neg X.finrank_eq_two X.finrank_eq_two X.orientation X.orientation
      t.continuous t.injective.injOn hcon).resolve_right fun h => ?_
    obtain ⟨f, u, W, hW, hu, hf, hfi, hfu, h₁, h₂⟩ := h (φ 0)
      (mem_region.1 (subset_region hφ.1.2.2.1 (mem_image_of_mem φ h0))).1
    refine not_preservesOrientationAt_neg (hφ.1.2.2.2.1 0 h0) ((preservesOrientationAt_comp_iff
      X.finrank_eq_two hW hf hfi hu h₁ h₂ (isOpen_openHoledDisc 2 _)
      (hφ.1.1.mono (openHoledDisc_subset 2 _)) hφ.1.2.1 h0 hfu).1
        ((hψ.2.2.2.1 0 h0).congr ?_))
    filter_upwards [(isOpen_openHoledDisc 2 pantsHoles).mem_nhds h0] with w hw
    exact (ht₁ w (openHoledDisc_subset 2 _ hw)).symm
  · -- marked points
    obtain ⟨γ, -, -, -, -, -, hγ⟩ := exists_marked_circles X hS
    refine eq_of_subset_of_ncard_le (image_subset_iff.2 fun p hp => ?_)
      (ncard_image_of_injective _ t.injective).ge (hγ ▸ finite_range _)
    by_cases h : p ∈ φ '' holedDisc 2 pantsHoles
    · obtain ⟨z, hz, rfl⟩ := h
      have hpb := X.markedPoints_subset hp
      obtain ⟨C, hC, hzC⟩ := (mem_pants_iff.1 hz).resolve_left fun h =>
        (mem_region.1 (subset_region hφ.1.2.2.1 (mem_image_of_mem _ h))).1 hpb
      obtain ⟨v, hv, hvC⟩ := exists_vertex hC
      have e := FurtherTheory.DistinguishedCircle.eq_vertex_of_mem hφ.1 hC hv hvC (Or.inr hp)
        (mem_image_of_mem φ hzC)
      have hb' := (apply_mem_boundary_iff X X t).2 hpb
      rw [e, ht₁ v (circle_subset hC hvC)] at hb'
      rw [mem_preimage, e, ht₁ v (circle_subset hC hvC)]
      refine (hψ.2.2.2.2.2 hv).resolve_left fun h => ?_
      obtain ⟨c, hc, hpc⟩ := M.points_subset h
      exact disjoint_left.1 (M.disjoint_boundary c hc) hpc hb'
    · rwa [mem_preimage, ht₂ p fun h' => h (image_mono (fun z hz => hz.1) h')]
  · -- the image of the marking
    intro N hN
    have hin : ∀ y ∈ φ '' K, y ∉ I.boundary S → y ∉ ⋃₀ M.curves →
        y ∈ φ '' openHoledDisc 2 pantsHoles := by
      rintro _ ⟨z, hz, rfl⟩ h h'
      exact mem_image_of_mem φ (mem_open_of_apply hφ.1 hz.1 h h')
    have hoff : ∀ x ∈ ⋃₀ M.curves, t x = x := by
      refine fun x hx => ht₂ x ?_
      rintro ⟨z, ⟨hz, hz2⟩, rfl⟩
      obtain ⟨c, hc, hxc⟩ := hx
      rcases open_or_outer_or_hole hz with h | h | h
      · exact (mem_region.1 (subset_region hφ.1.2.2.1 (mem_image_of_mem _ h))).2 c hc hxc
      · exact hz2.ne h
      · exact disjoint_left.1 (M.disjoint_boundary c hc) hxc (hb z h)
    refine ⟨φ, hφ, ?_, ?_, ?_⟩
    · rw [hN.1]
      exact (image_congr fun c hc => (image_congr fun x hx => hoff x ⟨c, hc, hx⟩).trans
        (image_id' c)).trans (image_id' _)
    · rw [hN.2.1]
      exact (image_congr fun x hx => hoff x (M.points_subset hx)).trans (image_id' _)
    · rw [hN.2.2]
      conv_lhs => rw [← sdiff_union_of_subset (fun A hA => hA.1 :
        seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles) ⊆ M.seams), image_union]
      congr 1
      · refine (image_congr fun A hA => (image_congr fun x hx => ht₂ x fun hxO => ?_).trans
          (image_id' A)).trans (image_id' _)
        obtain ⟨P, ⟨hP, hne⟩, -⟩ := existsUnique_pants_of_seam M hA.1
        obtain ⟨y, hyO, hyA, hyP⟩ := mem_closure_iff_nhds.1 ((seam_pants hP ⟨hA.1, hne⟩).2 hx) _
          (hO.mem_nhds hxO)
        obtain ⟨h₁, h₂⟩ := mem_region.1 (subset_region hP hyP)
        exact hA.2 ⟨hA.1, y, hyA, hin y hyO h₁ fun ⟨c, hc, hyc⟩ => h₂ c hc hyc⟩
      · rw [hφ.2, image_image]
        refine image_congr fun s hs => ?_
        rw [image_image, image_image]
        exact image_congr fun z hz => ht₁ z (mem_closedPants.2 (standardSeam_subset hs hz))

end AdditionalLemmas.Lego
