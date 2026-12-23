/-
Standard markings of a torus with one hole differ by a homeomorphism.
-/
import Canon.Lemmas.BordismPresentation.Markings.Lego.PieceCases
import Canon.Lemmas.BordismPresentation.Markings.SmallSurfaces
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Gluing
import Canon.Lemmas.Manifold.Orientation.BoundaryFixed

/-!
# Standard markings of a torus with one hole

A standard marking of a torus with one hole has one pair of pants, whose closed chart covers the
torus, with the outer circle over the boundary and the holes matched by the mirror.  Two such charts
differ by a homeomorphism of the torus.  After a change of the parameters of the outer circle it
fixes the boundary, so it preserves orientation, and it carries one marking to the other.

## Main results

* `AdditionalLemmas.Lego.exists_homeoGroup_isImage`: the homeomorphism.
* `AdditionalLemmas.Lego.exists_homeoGroup_eqOn`: the same for two given charts.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Surface Surface.Planar
open BordismPresentation BordismPresentation.Markings BordismPresentation.GenusZero

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N : Marking X}

/-- **Closing a chart.**  A standard chart of a marking of a torus with one hole, with both holes
over one curve, agrees on the seams with one which closes the pair of pants up to the surface. -/
theorem exists_gluing_of_oneHoled [FiniteDimensional ℝ E] (hS : IsOfType S 1 1 0)
    {φ₀ : ℂ → S} (hφ₀ : M.IsStandardChart φ₀) {c : Set S} (hc : c ∈ M.curves)
    (hh : ∀ a ∈ pantsHoles, φ₀ '' holeCircle a = c) :
    ∃ φ : ℂ → S, M.IsStandardChart φ ∧
      IsGluing X M.curves (M.points ∪ X.markedPoints) id (fun _ : Unit => φ) ∧
        φ '' sphere 0 2 = I.boundary S ∧ ∀ s ∈ standardSeams, EqOn φ φ₀ s := by
  have := X.t2Space
  have hint := isConnected_interior X hS
  have hU := isAdapted_interior hint M
  have hT : IsOfType ↥(I.interior S) 1 0 1 := hS.interior I X.finrank_eq_two
  obtain ⟨c', s, t, hin, h, -, heq⟩ := exists_areOpposite_of_oneHoled hU hT
  obtain rfl : c = c' := hin.subset ⟨hc, curve_subset_interior M hc⟩
  have hcurves : M.curves = {c} :=
    hin ▸ Subset.antisymm (fun d hd => ⟨hd, curve_subset_interior M hd⟩) fun d hd => hd.1
  obtain ⟨φ, hφ, hopen, hcirc, hseam, hmir, hright⟩ := exists_mirrorChart hφ₀ hφ₀ (Or.inl rfl) hc
    (hh 1 (by simp [pantsHoles])) (hh (-1) (by simp [pantsHoles]))
  have hr : φ '' holeCircle 1 = c :=
    (hcirc _ right_mem_circles).trans (hh 1 (by simp [pantsHoles]))
  have hl : φ '' holeCircle (-1) = c :=
    (hcirc _ left_mem_circles).trans (hh (-1) (by simp [pantsHoles]))
  -- the open pair of pants is all that is left
  have hregion : region I M.curves ⊆ s.1.1 := fun x hx => by
    obtain ⟨hb, hxc⟩ := mem_region.1 hx
    have hx' : x ∈ I.interior S := by rwa [← ModelWithCorners.compl_boundary]
    exact (heq.subset hx').resolve_right (hxc c hc)
  have hP : φ '' openHoledDisc 2 pantsHoles = s.1.1 :=
    (eq_or_disjoint s.1.2 hφ.1.2.2.1).resolve_right fun hd => by
      obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hφ.1.2.2.1).nonempty
      exact disjoint_left.1 hd hy (hregion (subset_region hφ.1.2.2.1 hy))
  have huniv : φ '' holedDisc 2 pantsHoles = univ := by
    have hclosed : IsClosed (φ '' holedDisc 2 pantsHoles) :=
      (isCompact_closedPants.image_of_continuousOn hφ.1.1).isClosed
    have h1 : region I M.curves ⊆ φ '' holedDisc 2 pantsHoles :=
      hregion.trans (hP.symm.subset.trans (image_mono (openHoledDisc_subset 2 _)))
    have h2 : I.interior S ⊆ φ '' holedDisc 2 pantsHoles := fun x hx => by
      refine closure_minimal h1 hclosed (mem_closure_region M ?_)
      rwa [← mem_compl_iff, ModelWithCorners.compl_boundary]
    exact univ_subset_iff.1 ((ModelWithCorners.dense_interior (I := I) (M := S)).closure_eq ▸
      closure_minimal h2 hclosed)
  have hhole : ∀ {z : ℂ}, IsHole z → φ z ∈ c := fun {z} hz => by
    rcases hz with hz | hz
    · exact hr ▸ mem_image_of_mem φ (mem_sphere_iff_norm.2 hz)
    · exact hl ▸ mem_image_of_mem φ (mem_sphere_iff_norm.2 (by rwa [sub_neg_eq_add]))
  have hcb : ∀ {x}, x ∈ c → x ∉ I.boundary S := fun hx =>
    disjoint_left.1 (M.disjoint_boundary c hc) hx
  have hout : φ '' sphere 0 2 = I.boundary S := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · -- the outer circle is not over the curve
      have hnc : φ '' sphere 0 2 ≠ c := fun e => by
        obtain ⟨C, hC, hCc⟩ := (exists_circle_over M.pairwise_disjoint (isOpen_of_isAdapted hU)
          (disjoint_left.2 fun x hx => notMem_boundary_of_isAdapted hU hx) hT heq h.mem
          (M.isSimpleClosedCurve c h.mem).isConnected.nonempty (h.left ▸ sideCurve_subset_closure s)
          hφ.1 hP).1
        rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
        exacts [hCc e, hCc hl, hCc hr]
      rcases (hφ.1.2.2.2.2.1 _ outer_mem_circles).2 with h' | ⟨y, -, hy⟩
      · exact absurd (by rwa [hcurves] at h') hnc
      · exact hy.subset.trans (connectedComponentIn_subset _ _)
    · obtain ⟨z, hz, rfl⟩ := huniv.symm.subset (mem_univ x)
      rcases open_or_outer_or_hole hz with h₁ | h₁ | h₁
      · exact absurd hx (mem_region.1 (subset_region hφ.1.2.2.1 (mem_image_of_mem φ h₁))).1
      · exact mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 h₁)
      · exact absurd hx (hcb (hhole h₁))
  refine ⟨φ, hφ, ⟨fun _ => hφ.1, Subsingleton.pairwise, fun x => ⟨(), ?_⟩,
    fun _ z hz => hout.subset (mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 hz)),
    fun _ _ _ _ _ _ _ => rfl, fun _ z hz => hcb (hhole hz), fun _ _ _ _ _ _ _ => rfl,
    fun _ z hz => ?_⟩, hout, hseam⟩
  · exact huniv.symm.subset (mem_univ x)
  · have key : ∀ {z : ℂ}, ‖z - 1‖ = 1 / 2 → φ (mirror z) = φ z := fun {z} h => by
      have := (hmir (z - 1) h).trans (hright (z - 1) h).symm
      rwa [add_sub_cancel] at this
    rcases hz with h | h
    · exact key h
    · have := key ((norm_mirror z).1.trans h)
      rwa [FusionWitness.mirror_mirror, eq_comm] at this

section HalfPlane

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {X : ESurface (𝓡∂ 2) S} {M N : Marking X}

/-- **Standard charts of a torus with one hole.**  Two standard charts with both holes over a curve
differ, along the seams, by a homeomorphism of the surface which fixes the boundary, preserves
orientation and carries one marking to the other. -/
theorem exists_homeoGroup_eqOn (hS : IsOfType S 1 1 0) {φ₀ ψ₀ : ℂ → S} {c d : Set S}
    (hφ₀ : M.IsStandardChart φ₀) (hψ₀ : N.IsStandardChart ψ₀) (hc : c ∈ M.curves)
    (hd : d ∈ N.curves) (hφ₀c : ∀ a ∈ pantsHoles, φ₀ '' holeCircle a = c)
    (hψ₀d : ∀ a ∈ pantsHoles, ψ₀ '' holeCircle a = d) :
    ∃ h : homeoGroup X.orientation (∅ : Set S), Marking.IsImage (h : S ≃ₜ S) M N ∧
      ∀ s ∈ standardSeams, ∀ z ∈ s, (h : S ≃ₜ S) (φ₀ z) = ψ₀ z := by
  have := X.t2Space
  have := X.compactSpace
  obtain ⟨φ, hφ, hφc, hφo, hφs⟩ := exists_gluing_of_oneHoled hS hφ₀ hc hφ₀c
  obtain ⟨ψ, hψ, hψc, hψo, hψs⟩ := exists_gluing_of_oneHoled hS hψ₀ hd hψ₀d
  have hC := outer_mem_circles
  have hsub := circle_subset hC
  have ho : outerPoint ∈ sphere (0 : ℂ) 2 := by simp [outerPoint]
  have hp0 : circlePoint 0 2 0 = outerPoint := by
    rw [circlePoint_zero, outerPoint]
    push_cast
    ring
  obtain ⟨L, hL⟩ := exists_circleLift_compare (f := ψ) (g := φ) (a := (0 : ℂ)) (b := (0 : ℂ))
    two_pos two_pos (hψ.1.1.mono hsub) (hψ.1.2.2.2.2.1 _ hC).1 (hφ.1.1.mono hsub)
    (hφ.1.2.2.2.2.1 _ hC).1 (hφo.trans hψo.symm).subset (by
      rw [hp0]
      exact (FurtherTheory.DistinguishedCircle.eq_vertex_of_mem hφ.1 hC (by
        simp [PantsModel.vertices_eq]) ho (Or.inr (outerPoint_mem hψ (hψo.subset
          (mem_image_of_mem ψ ho)))) (hφo.symm.subset (hψo.subset (mem_image_of_mem ψ ho)))))
  obtain ⟨R, hRo, hRK, hRO, hRC, hRs, hR0, hRl, hRr⟩ :=
    exists_pants_reparam L CircleLift.refl CircleLift.refl
  have hhole : ∀ z, IsHole z → R z = z := by
    rintro z (h | h)
    · obtain ⟨x, rfl⟩ := (range_circlePoint 1 (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.subset
        (mem_sphere_iff_norm.2 h)
      exact hRr x
    · obtain ⟨x, rfl⟩ := (range_circlePoint (-1) (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm.subset
        (mem_sphere_iff_norm.2 (by rwa [sub_neg_eq_add]))
      exact hRl x
  -- the boundary is fixed
  have hfix : ∀ {T : ℂ ≃ₜ ℂ} {h : S ≃ₜ S}, (∀ z ∈ holedDisc 2 pantsHoles, h (φ z) = ψ (T z)) →
      (∀ x, ψ (T (circlePoint 0 2 x)) = φ (circlePoint 0 2 x)) →
      ∀ x ∈ (𝓡∂ 2).boundary S, h x = x := by
    intro T h hh hT x hx
    obtain ⟨z, hz, rfl⟩ := hφo.symm.subset hx
    rw [hh z (hsub hz)]
    obtain ⟨a, rfl⟩ := (range_circlePoint (0 : ℂ) two_pos.le).symm.subset hz
    exact hT a
  have hopen : ∀ {T : ℂ ≃ₜ ℂ} {h : S ≃ₜ S}, (∀ z ∈ holedDisc 2 pantsHoles, h (φ z) = ψ (T z)) →
      ∀ z ∈ openHoledDisc 2 pantsHoles, ψ ∘ T =ᶠ[𝓝 z] h ∘ φ := fun hh z hz => by
    filter_upwards [(isOpen_openHoledDisc 2 pantsHoles).mem_nhds hz] with w hw
    exact (hh w (openHoledDisc_subset 2 _ hw)).symm
  rcases hL with hL | hL
  · obtain ⟨h, hh⟩ := hφc.exists_homeomorph hψc hRK (Or.inl hhole)
    have ho : X.orientation.HomeomorphPreserves X.orientation h :=
      (hφc.preservesInside fun _ z hz => ((hψ.1.2.2.2.1 _ ((hRO z).2 hz)).comp_right
        (hRo z)).congr (hopen (hh ()) z hz)).homeomorphPreserves
    refine ⟨⟨h, ho, hfix (hh ()) fun x => by rw [hR0, hL], image_empty _⟩, (isImage_of_charts
      (fun _ => hφ) (fun _ => isStandardChart_comp_reparam hψ hRo hRK hRO hRC hRs) hφc.exists_eq
      hh).1, fun s hs z hz => ?_⟩
    rw [← hφs s hs hz, ← hψs s hs hz, hh () z (mem_closedPants.2 (standardSeam_subset hs hz)),
      hRs s hs z hz]
  · -- the other direction would reverse the orientation, although it fixes the boundary
    exfalso
    have hm : ∀ z, mirror z ∈ holedDisc 2 pantsHoles ↔ z ∈ holedDisc 2 pantsHoles := fun z =>
      ⟨fun h => FusionWitness.mirror_mirror z ▸
        MirrorWitness.mirror_mem_holedDisc MirrorWitness.mirror_mem_pantsHoles h,
        MirrorWitness.mirror_mem_holedDisc MirrorWitness.mirror_mem_pantsHoles⟩
    obtain ⟨h, hh⟩ := hφc.exists_homeomorph hψc (T := R.trans FusionWitness.mirrorHomeo)
      (fun z => (hm _).trans (hRK z)) (Or.inr fun z hz => congrArg mirror (hhole z hz))
    refine Manifold.Orientation.not_homeomorphPreserves_neg_of_fix_boundary le_rfl X.orientation h
      (hfix (hh ()) fun x => ?_) ⟨_, hφo.subset (mem_image_of_mem φ ho)⟩
      (hφc.preservesInside fun _ z hz => ?_).homeomorphPreserves
    · show ψ (mirror (R (circlePoint 0 2 x))) = _
      rw [hR0, mirror_circlePoint, hL, show mirror 0 = 0 by simp [mirror]]
    · refine (PreservesOrientationAt.comp_right (g := R) (φ := ψ ∘ mirror) ?_ (hRo z)).congr
        (hopen (hh ()) z hz)
      exact MirrorWitness.preservesOrientationAt_mirror (hψ.1.2.2.2.1 _
        (FusionWitness.mirror_mem_openHoledDisc_pants.2 ((hRO z).2 hz)))

/-- **Standard markings of a torus with one hole.**  Any two of them differ by a homeomorphism which
fixes the boundary and preserves orientation. -/
theorem exists_homeoGroup_isImage (hS : IsOfType S 1 1 0) (hM : M.IsStandard) (hN : N.IsStandard) :
    ∃ h : homeoGroup X.orientation (∅ : Set S), Marking.IsImage (h : S ≃ₜ S) M N := by
  have key : ∀ {M : Marking X}, M.IsStandard → ∃ (c : Set S) (φ : ℂ → S), c ∈ M.curves ∧
      M.IsStandardChart φ ∧ ∀ a ∈ pantsHoles, φ '' holeCircle a = c := fun {M} hM => by
    obtain ⟨c, φ, hin, hφ, -, hh⟩ := exists_isStandardChart_of_oneHoled
      (isAdapted_interior (isConnected_interior X hS) M)
      (hS.interior (𝓡∂ 2) X.finrank_eq_two) hM
    exact ⟨c, φ, (hin.symm.subset (mem_singleton c)).1, hφ, hh⟩
  obtain ⟨c, φ, hc, hφ, hφc⟩ := key hM
  obtain ⟨d, ψ, hd, hψ, hψd⟩ := key hN
  exact (exists_homeoGroup_eqOn hS hφ hψ hc hd hφc hψd).imp fun h hh => hh.1

end HalfPlane

end AdditionalLemmas.Lego
