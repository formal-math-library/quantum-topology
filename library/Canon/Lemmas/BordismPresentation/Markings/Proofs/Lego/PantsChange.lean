/-
Two charts of one pair of pants differ by a homeomorphism of the model with two holes.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.CircleExtension
import Canon.Lemmas.BordismPresentation.GenusZero.PantsReparam
import Canon.Lemmas.BordismPresentation.GenusZero.Planar.Piece
import Canon.Lemmas.BordismPresentation.GenusZero.PlaneCircle
import Canon.Lemmas.BordismPresentation.Markings.Nonstandard
import Canon.Lemmas.BordismPresentation.Markings.PiecePush
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.PantsConj
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Topology.ClosedLift

/-!
# The change of charts of a pair of pants

Two charts of one pair of pants differ by a homeomorphism of the closed model, although two
circles may lie over one curve.  After a symmetry of order three it keeps the outer circle, and
after a change of the parameters of the circles which fixes the standard seams it translates the
holes and fixes the outer circle.  So the standard seams of one chart are those of the other read
through a homeomorphism of the model with two holes.

## Main results

* `BordismPresentation.Markings.exists_chartChange`
* `BordismPresentation.Markings.exists_modelHomeo_eqOn`
* `BordismPresentation.Markings.exists_modelHomeo_seams`
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter
open Surface hiding holeCentre
open Surface.Planar BordismPresentation.GenusZero

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {D : Set (Set S)} {V : Set S} {φ ψ : ℂ → S}

/-- **The change of charts.**  Two charts of one pair of pants differ by a homeomorphism of the
closed standard pair of pants. -/
theorem exists_chartChange (hφ : IsPieceChart X D V 2 pantsHoles φ)
    (hψ : IsPieceChart X D V 2 pantsHoles ψ)
    (he : φ '' openHoledDisc 2 pantsHoles = ψ '' openHoledDisc 2 pantsHoles) :
    ∃ g g' : ℂ → ℂ, ContinuousOn g (holedDisc 2 pantsHoles) ∧
      ContinuousOn g' (holedDisc 2 pantsHoles) ∧
      MapsTo g (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) ∧
      MapsTo g' (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) ∧
      LeftInvOn g' g (holedDisc 2 pantsHoles) ∧ RightInvOn g' g (holedDisc 2 pantsHoles) ∧
      EqOn (φ ∘ g) ψ (holedDisc 2 pantsHoles) ∧
      ∀ z ∈ holedDisc 2 pantsHoles,
        g z ∈ openHoledDisc 2 pantsHoles ↔ z ∈ openHoledDisc 2 pantsHoles := by
  have := X.t2Space
  have : CompactSpace PantsModel.Pants := PantsModel.eSurface.compactSpace
  set X₀ : Set PantsModel.Pants := Subtype.val ⁻¹' openHoledDisc 2 pantsHoles with hX₀
  have hmem : ∀ p : PantsModel.Pants, (p : ℂ) ∈ holedDisc 2 pantsHoles := fun p =>
    PantsModel.carrier_eq.subset p.2
  have key : ∀ {χ : ℂ → S}, IsPieceChart X D V 2 pantsHoles χ →
      Continuous (fun p : PantsModel.Pants => χ p) ∧
      IsClosedMap (fun p : PantsModel.Pants => χ p) ∧
      (∀ x, ((fun p : PantsModel.Pants => χ p) ⁻¹' {x}).Finite) ∧
      InjOn (fun p : PantsModel.Pants => χ p) X₀ ∧
      (fun p : PantsModel.Pants => χ p) ⁻¹' ((fun p : PantsModel.Pants => χ p) '' X₀) = X₀ ∧
      (fun p : PantsModel.Pants => χ p) '' X₀ = χ '' openHoledDisc 2 pantsHoles := by
    intro χ hχ
    have hc : Continuous fun p : PantsModel.Pants => χ p :=
      hχ.1.comp_continuous continuous_subtype_val hmem
    have himg : (fun p : PantsModel.Pants => χ p) '' X₀ = χ '' openHoledDisc 2 pantsHoles := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact mem_image_of_mem χ hp
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨⟨z, PantsModel.carrier_eq.symm.subset (openHoledDisc_subset 2 _ hz)⟩, hz, rfl⟩
    refine ⟨hc, hc.isClosedMap, fun x => ?_,
      fun a ha b hb h => Subtype.ext (hχ.2.1 ha hb h), ?_, himg⟩
    · refine Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
      have hfin : (insert (openHoledDisc 2 pantsHoles) (circles 2 pantsHoles)).Finite :=
        (((pantsHoles.finite_toSet).image _).insert _).insert _
      refine (hfin.biUnion (t := fun A => A ∩ χ ⁻¹' {x}) fun A hA => ?_).subset ?_
      · refine Set.Subsingleton.finite fun a ha b hb => ?_
        rcases hA with rfl | hA
        · exact hχ.2.1 ha.1 hb.1 (Eq.trans ha.2 hb.2.symm)
        · exact (hχ.2.2.2.2.1 A hA).1 ha.1 hb.1 (Eq.trans ha.2 hb.2.symm)
      · rintro _ ⟨p, hp, rfl⟩
        rcases mem_pants_iff.1 (hmem p) with h | ⟨C, hC, h⟩
        · exact mem_biUnion (mem_insert _ _) ⟨h, hp⟩
        · exact mem_biUnion (mem_insert_of_mem _ hC) ⟨h, hp⟩
    · refine Subset.antisymm (fun p hp => ?_) (subset_preimage_image _ _)
      rw [himg] at hp
      exact mem_open_of_apply_mem hχ (hmem p) hp
  obtain ⟨hπc, hπcl, hπfin, hπinj, hπsat, hπimg⟩ := key hφ
  obtain ⟨hψc, hψcl, hψfin, hψinj, hψsat, hψimg⟩ := key hψ
  have hX₀' : ((𝓡∂ 2).boundary PantsModel.Pants)ᶜ = X₀ := by
    rw [hX₀, PantsModel.pants.boundary_eq, ← PantsModel.inner_eq]
    ext p
    simp
  obtain ⟨G, hG⟩ := IsClosedMap.exists_homeomorph_lift hπcl hπc hπfin hψcl hψc hψfin
    (by
      rw [← hX₀', ModelWithCorners.compl_boundary]
      exact ModelWithCorners.dense_interior (I := 𝓡∂ 2) (M := PantsModel.Pants))
    hπinj hπsat hψinj hψsat (by rw [hπimg, hψimg, he]) (fun p N hN => by
      obtain ⟨B, hB, hpB, hBN, hpre⟩ :=
        Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := 2) p hN
      exact ⟨B, hB.mem_nhds hpB, hBN, by rwa [← hX₀', ModelWithCorners.compl_boundary]⟩)
  have hlift : ∀ z ∈ holedDisc 2 pantsHoles, ((PantsModel.lift z : PantsModel.Pants) : ℂ) = z :=
    fun z hz => PantsModel.val_lift (PantsModel.carrier_eq.symm.subset hz)
  have hcon : ∀ e : PantsModel.Pants ≃ₜ PantsModel.Pants,
      ContinuousOn (fun z => (e (PantsModel.lift z) : ℂ)) (holedDisc 2 pantsHoles) := fun e =>
    (continuous_subtype_val.comp e.continuous).comp_continuousOn
      (PantsModel.carrier_eq ▸ PantsModel.continuousOn_lift)
  refine ⟨fun z => (G (PantsModel.lift z) : ℂ), fun z => (G.symm (PantsModel.lift z) : ℂ),
    hcon G, hcon G.symm, fun z _ => hmem _, fun z _ => hmem _, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · simp only [PantsModel.lift_val, Homeomorph.symm_apply_apply, hlift z hz]
  · simp only [PantsModel.lift_val, Homeomorph.apply_symm_apply, hlift z hz]
  · exact (hG _).trans (congrArg ψ (hlift z hz))
  · refine ⟨fun h => mem_open_of_apply_mem hψ hz ?_, fun h => mem_open_of_apply_mem hφ (hmem _) ?_⟩
    · rw [← congrArg ψ (hlift z hz), ← hG, ← he]
      exact mem_image_of_mem φ h
    · rw [hG, hlift z hz, he]
      exact mem_image_of_mem ψ h

/-- A homeomorphism of the closed pair of pants keeping the open one carries circles to
circles. -/
theorem exists_image_circle {g g' : ℂ → ℂ} (hc : ContinuousOn g (holedDisc 2 pantsHoles))
    (hc' : ContinuousOn g' (holedDisc 2 pantsHoles))
    (hm : MapsTo g (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles))
    (hm' : MapsTo g' (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles))
    (hl : LeftInvOn g' g (holedDisc 2 pantsHoles)) (hr : RightInvOn g' g (holedDisc 2 pantsHoles))
    (ho : ∀ z ∈ holedDisc 2 pantsHoles,
      g z ∈ openHoledDisc 2 pantsHoles ↔ z ∈ openHoledDisc 2 pantsHoles)
    {C : Set ℂ} (hC : C ∈ circles 2 pantsHoles) :
    g '' C ∈ circles 2 pantsHoles := by
  have hsub : ∀ {C}, C ∈ circles 2 pantsHoles → C ⊆ holedDisc 2 pantsHoles := fun hC z hz =>
    mem_pants_iff.2 (Or.inr ⟨_, hC, hz⟩)
  have hpre : ∀ {C}, C ∈ circles 2 pantsHoles → IsPreconnected C ∧ C.Nonempty := fun {C} hC => by
    obtain ⟨c, r, hr, rfl⟩ : ∃ (c : ℂ) (r : ℝ), 0 < r ∧ C = sphere c r := by
      rcases mem_pantsCircles.1 hC with h | h | h
      exacts [⟨_, _, two_pos, h⟩, ⟨_, _, one_half_pos, h⟩, ⟨_, _, one_half_pos, h⟩]
    exact ⟨isPreconnected_sphere (by simp [Complex.rank_real_complex]) c r,
      NormedSpace.sphere_nonempty.2 hr.le⟩
  have hone : ∀ {h : ℂ → ℂ}, ContinuousOn h (holedDisc 2 pantsHoles) →
      MapsTo h (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) →
      (∀ z ∈ holedDisc 2 pantsHoles,
        h z ∈ openHoledDisc 2 pantsHoles → z ∈ openHoledDisc 2 pantsHoles) →
      ∀ {C}, C ∈ circles 2 pantsHoles → ∃ C' ∈ circles 2 pantsHoles, h '' C ⊆ C' := by
    intro h hhc hhm hho C hC
    obtain ⟨hCp, z₀, hz₀⟩ := hpre hC
    have hbd : ∀ z ∈ C, ∃ C' ∈ circles 2 pantsHoles, h z ∈ C' := fun z hz =>
      (mem_pants_iff.1 (hhm (hsub hC hz))).resolve_left fun ho' =>
        notMem_open_of_mem_circle hC hz (hho z (hsub hC hz) ho')
    obtain ⟨A, hA, hA₀⟩ := hbd z₀ hz₀
    refine ⟨A, hA, ?_⟩
    have hfin : (circles 2 pantsHoles \ {A}).Finite :=
      (((pantsHoles.finite_toSet).image _).insert _).subset sdiff_subset
    have hclosed : ∀ {B}, B ∈ circles 2 pantsHoles → IsClosed B := fun {B} hB => by
      rcases mem_pantsCircles.1 hB with rfl | rfl | rfl <;> exact isClosed_sphere
    have hdis : A ∩ ⋃₀ (circles 2 pantsHoles \ {A}) = ∅ :=
      eq_empty_iff_forall_notMem.2 fun y ⟨hy, B, hB, hyB⟩ =>
        hB.2 (eq_of_mem_pantsCircles hB.1 hA hyB hy)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
        (hCp.image h (hhc.mono (hsub hC))) A (⋃₀ (circles 2 pantsHoles \ {A})) (hclosed hA)
        (by rw [sUnion_eq_biUnion]; exact hfin.isClosed_biUnion fun B hB => hclosed hB.1)
        (by
          rintro _ ⟨z, hz, rfl⟩
          obtain ⟨B, hB, hzB⟩ := hbd z hz
          by_cases hBA : B = A
          exacts [Or.inl (hBA ▸ hzB), Or.inr ⟨B, ⟨hB, hBA⟩, hzB⟩])
        (by rw [hdis, inter_empty]) with h' | h'
    · exact h'
    · exact absurd ⟨hA₀, h' (mem_image_of_mem h hz₀)⟩
        (eq_empty_iff_forall_notMem.1 hdis _)
  have ho' : ∀ z ∈ holedDisc 2 pantsHoles,
      g' z ∈ openHoledDisc 2 pantsHoles → z ∈ openHoledDisc 2 pantsHoles := fun z hz h => by
    have := (ho _ (hm' hz)).2 h
    rwa [hr hz] at this
  obtain ⟨A, hA, hgA⟩ := hone hc hm (fun z hz => (ho z hz).1) hC
  obtain ⟨B, hB, hgB⟩ := hone hc' hm' ho' hA
  obtain ⟨z, hz⟩ := (hpre hC).2
  have hBC : B = C := eq_of_mem_pantsCircles hB hC
    (hl (hsub hC hz) ▸ hgB (mem_image_of_mem g' (hgA (mem_image_of_mem g hz)))) hz
  have hsurj : A ⊆ g '' C := fun y hy =>
    ⟨g' y, hBC ▸ hgB (mem_image_of_mem g' hy), hr (hsub hA hy)⟩
  exact (hgA.antisymm hsurj).symm ▸ hA

/-- The symmetries of order three bring the outer circle to every circle. -/
theorem exists_standardChart_symmetry {M : Marking X} {χ : ℂ → S} (hχ : M.IsStandardChart χ)
    {C : Set ℂ} (hC : C ∈ circles 2 pantsHoles) :
    ∃ σ : ℂ → ℂ, M.IsStandardChart (χ ∘ σ) ∧
      BijOn σ (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) ∧
      BijOn σ (openHoledDisc 2 pantsHoles) (openHoledDisc 2 pantsHoles) ∧
      ContinuousOn σ (holedDisc 2 pantsHoles) ∧ σ '' sphere 0 2 = C := by
  obtain ⟨ρ, hc, hb, hbo, ho, h0, h1, h2, v0, v1, v2, hs⟩ := exists_pantsRotation
  have hCρ : ∀ C' ∈ circles 2 pantsHoles, ρ '' C' ∈ circles 2 pantsHoles := fun C' hC' => by
    rcases mem_pantsCircles.1 hC' with rfl | rfl | rfl
    · exact h0 ▸ mem_pantsCircles.2 (Or.inr (Or.inr rfl))
    · exact h2 ▸ mem_pantsCircles.2 (Or.inl rfl)
    · exact h1 ▸ mem_pantsCircles.2 (Or.inr (Or.inl rfl))
  have hvρ : MapsTo ρ (vertices 2 pantsHoles) (vertices 2 pantsHoles) := by
    rw [PantsModel.vertices_eq]
    rintro z (rfl | rfl | rfl) <;> simp [v0, v1, v2]
  have hρ : ∀ {χ : ℂ → S}, M.IsStandardChart χ → M.IsStandardChart (χ ∘ ρ) :=
    fun hχ => isStandardChart_comp_symmetry hχ hc hb hbo ho hCρ hvρ hs
  rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
  · exact ⟨id, hχ, bijOn_id _, bijOn_id _, continuousOn_id, image_id _⟩
  · exact ⟨ρ ∘ ρ, hρ (hρ hχ), hb.comp hb, hbo.comp hbo, hc.comp hc hb.mapsTo,
      by rw [image_comp, h0, h1]⟩
  · exact ⟨ρ, hρ hχ, hb, hbo, hc, h0⟩

/-- The radial node map carries the circles of the pair of pants to those of the model. -/
theorem image_radialMap_sphere :
    radialMap '' sphere 0 2 = sphere 0 (nodeRadius 2) ∧
      ∀ i < 2, radialMap '' sphere (holeCentre 2 i) (1 / 2) = sphere (holeCentre 2 i) (1 / 2) := by
  refine ⟨?_, fun i hi => (image_congr fun z hz => (radialMap_near_hole
    (norm_holeCentre_two hi)).1 (by rw [mem_sphere_iff_norm.1 hz]; norm_num)).trans (image_id' _)⟩
  ext w
  obtain ⟨z, rfl⟩ := radialMap.surjective w
  obtain ⟨hlt, heq, hgt⟩ := norm_radialMap_cases z
  rw [radialMap.injective.mem_set_image, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
    nodeRadius_two]
  rcases lt_trichotomy ‖z‖ 2 with h | h | h
  · exact iff_of_false h.ne (hlt h).ne
  · exact iff_of_true h (heq h)
  · exact iff_of_false h.ne' (hgt h).ne'

/-- A homeomorphism of the closed pair of pants which permutes the circles extends over the
plane. -/
theorem exists_pants_extension (π : Equiv.Perm (Fin 2)) {h h' : ℂ → ℂ}
    (hc : ContinuousOn h (holedDisc 2 pantsHoles)) (hc' : ContinuousOn h' (holedDisc 2 pantsHoles))
    (hm : MapsTo h (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles))
    (hm' : MapsTo h' (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles))
    (hl : LeftInvOn h' h (holedDisc 2 pantsHoles)) (hr : RightInvOn h' h (holedDisc 2 pantsHoles))
    (ho : h '' sphere 0 2 = sphere 0 2)
    (hi : ∀ i : Fin 2, h '' sphere (holeCentre 2 i) (1 / 2) = sphere (holeCentre 2 (π i)) (1 / 2)) :
    ∃ G : ℂ ≃ₜ ℂ, EqOn (pantsConj G) h (holedDisc 2 pantsHoles) ∧
      ((∀ z, ‖z‖ = 2 → h z = z) →
        (∀ i : Fin 2, ∀ z, ‖z - holeCentre 2 i‖ = 1 / 2 →
          h z = z + (holeCentre 2 (π i) - holeCentre 2 i)) → IsModelHomeo 2 G) := by
  have hmem : MapsTo radialMap.symm (modelDisc 2) (holedDisc 2 pantsHoles) := fun z hz =>
    (radialMap_mem_iff _).1.1 (by rwa [radialMap.apply_symm_apply])
  have hmap : MapsTo radialMap (holedDisc 2 pantsHoles) (modelDisc 2) := fun z hz =>
    (radialMap_mem_iff _).1.2 hz
  obtain ⟨hμ0, hμi⟩ := image_radialMap_sphere
  have hμ0' : radialMap.symm '' sphere 0 (nodeRadius 2) = sphere 0 2 := by
    rw [← hμ0, image_image]
    simp
  have hμi' : ∀ i < 2,
      radialMap.symm '' sphere (holeCentre 2 i) (1 / 2) = sphere (holeCentre 2 i) (1 / 2) :=
    fun i hi => by
      conv_lhs => rw [← hμi i hi]
      rw [image_image]
      simp
  obtain ⟨G, hG, hG₀, hGi⟩ := exists_modelExtension (k := 2)
    (h := radialMap ∘ h ∘ radialMap.symm) (h' := radialMap ∘ h' ∘ radialMap.symm) le_rfl π
    (radialMap.continuous.comp_continuousOn (hc.comp radialMap.symm.continuous.continuousOn hmem))
    (radialMap.continuous.comp_continuousOn (hc'.comp radialMap.symm.continuous.continuousOn hmem))
    (hmap.comp (hm.comp hmem)) (hmap.comp (hm'.comp hmem))
    (fun z hz => by simp [hl (hmem hz)]) (fun z hz => by simp [hr (hmem hz)])
    (by rw [image_comp, image_comp, hμ0', ho, hμ0])
    (fun i => by rw [image_comp, image_comp, hμi' i i.2, hi i, hμi _ (π i).2])
  refine ⟨G, fun z hz => ?_, fun h0 ht => ⟨fun z hz => hG₀ (fun w hw => ?_) z hz,
    π, fun i z hz => hGi i (fun w hw => ?_) z hz⟩⟩
  · rw [pantsConj_apply, hG _ (hmap hz)]
    simp
  · have hw' : ‖radialMap.symm w‖ = 2 := mem_sphere_zero_iff_norm.1
      (hμ0'.subset (mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hw)))
    simp [h0 _ hw']
  · have e : radialMap w = w :=
      (radialMap_near_hole (norm_holeCentre_two i.2)).1 (by linarith)
    simp only [Function.comp_apply]
    rw [radialMap.symm_apply_eq.2 e.symm, ht i w hw]
    refine (radialMap_near_hole (norm_holeCentre_two (π i).2)).1 ?_
    rw [show w + (holeCentre 2 (π i) - holeCentre 2 i) - holeCentre 2 (π i) =
      w - holeCentre 2 i by ring]
    linarith

variable {M : Marking X} {χ : ℂ → S}

/-- The lowest point is the only vertex on its circle. -/
theorem eq_circlePoint_of_mem {c : ℂ} {r : ℝ}
    (hr : (c = 0 ∧ r = 2) ∨ ((c = -1 ∨ c = 1) ∧ r = 1 / 2)) {v : ℂ}
    (hv : v ∈ vertices 2 pantsHoles) (h : v ∈ sphere c r) : v = circlePoint c r 0 := by
  have h2 : ‖v - c‖ ^ 2 = r ^ 2 := by rw [mem_sphere_iff_norm.1 h]
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  rw [PantsModel.vertices_eq] at hv
  rw [circlePoint_zero]
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;> rcases hv with rfl | rfl | rfl <;>
    first
      | (simp only [outerPoint, leftPoint, rightPoint]; push_cast; ring1)
      | (simp [outerPoint, leftPoint, rightPoint] at h2; norm_num at h2)

/-- **Homeomorphisms of the closed pair of pants.**  One which keeps the outer circle, the lowest
points of the circles and the orientation agrees, below the holes and in a sector at the lowest point
of the outer circle, with a homeomorphism of the model with two holes. -/
theorem exists_modelHomeo_eqOn {g g' : ℂ → ℂ} (hc : ContinuousOn g (holedDisc 2 pantsHoles))
    (hc' : ContinuousOn g' (holedDisc 2 pantsHoles))
    (hm : MapsTo g (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles))
    (hm' : MapsTo g' (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles))
    (hl : LeftInvOn g' g (holedDisc 2 pantsHoles)) (hr : RightInvOn g' g (holedDisc 2 pantsHoles))
    (ho : ∀ z ∈ holedDisc 2 pantsHoles,
      g z ∈ openHoledDisc 2 pantsHoles ↔ z ∈ openHoledDisc 2 pantsHoles)
    (hg0 : g '' sphere 0 2 = sphere 0 2)
    (hv : MapsTo g (vertices 2 pantsHoles) (vertices 2 pantsHoles))
    (hor : ∃ z ∈ openHoledDisc 2 pantsHoles, IsOrientationPreservingAt g z) :
    ∃ G : ℂ ≃ₜ ℂ, IsModelHomeo 2 G ∧ ∀ z ∈ holedDisc 2 pantsHoles, z.im ≤ -(1 / 2) →
      (9 / 5 ≤ ‖z‖ → ‖z‖ ^ 2 / 2 ≤ -z.im) → g z = pantsConj G z := by
  have hout : sphere (0 : ℂ) 2 ∈ circles 2 pantsHoles := mem_pantsCircles.2 (Or.inl rfl)
  have hsub : ∀ {C}, C ∈ circles 2 pantsHoles → C ⊆ holedDisc 2 pantsHoles := fun hC z hz =>
    mem_pants_iff.2 (Or.inr ⟨_, hC, hz⟩)
  have hcirc := fun {C} (hC : C ∈ circles 2 pantsHoles) =>
    exists_image_circle hc hc' hm hm' hl hr ho hC
  -- the holes are permuted
  have hhole : ∀ i : Fin 2, ∃ j : Fin 2,
      g '' sphere (holeCentre 2 i) (1 / 2) = sphere (holeCentre 2 j) (1 / 2) := by
    intro i
    have hi : sphere (holeCentre 2 i) (1 / 2) ∈ circles 2 pantsHoles :=
      mem_insert_of_mem _ (mem_image_of_mem _
        (holeCentres_two ▸ mem_holeCentres.2 ⟨i, i.2, rfl⟩))
    rcases (hcirc hi) with h | ⟨c, hc', h⟩
    · exfalso
      have := (hl.injOn.image_eq_image_iff (hsub hi) (hsub hout)).1 (h.trans hg0.symm)
      have hm' : holeCentre 2 i - Complex.I / 2 ∈ sphere (0 : ℂ) 2 :=
        this.subset (by simp)
      have h1 := norm_sub_le (holeCentre 2 i) (Complex.I / 2)
      rw [mem_sphere_zero_iff_norm.1 hm', norm_holeCentre_two i.2] at h1
      norm_num at h1
    · obtain ⟨j, rfl⟩ := exists_fin_holeCentre (by simpa [pantsHoles] using hc')
      exact ⟨j, h.symm⟩
  choose f hf using hhole
  have hcentre : ∀ i j : Fin 2,
      sphere (holeCentre 2 i) (1 / 2) = sphere (holeCentre 2 j) (1 / 2) → i = j := by
    intro i j h
    by_contra hne
    have hmem : holeCentre 2 i - Complex.I / 2 ∈ sphere (holeCentre 2 j) (1 / 2) :=
      h.subset (by simp)
    have h1 := norm_sub_le_norm_sub_add_norm_sub (holeCentre 2 i)
      (holeCentre 2 i - Complex.I / 2) (holeCentre 2 j)
    rw [mem_sphere_iff_norm.1 hmem, sub_sub_cancel] at h1
    norm_num at h1
    linarith [two_le_norm_holeCentre_sub (k := 2) (Fin.val_ne_of_ne hne)]
  have hfinj : Function.Injective f := fun i j hij => hcentre i j <| by
    have hmem : ∀ i : Fin 2, sphere (holeCentre 2 i) (1 / 2) ⊆ holedDisc 2 pantsHoles := fun i =>
      hsub (mem_insert_of_mem _ (mem_image_of_mem _
        (holeCentres_two ▸ mem_holeCentres.2 ⟨i, i.2, rfl⟩)))
    exact (hl.injOn.image_eq_image_iff (hmem i) (hmem j)).1
      ((hf i).trans (hij ▸ (hf j).symm))
  set π := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
  -- orientation
  obtain ⟨G₀, hG₀, -⟩ := exists_pants_extension π hc hc' hm hm' hl hr hg0 hf
  have hor' : ∀ z, IsOrientationPreservingAt (pantsConj G₀) z := by
    obtain ⟨z₀, hz₀, h0⟩ := hor
    have h1 : IsOrientationPreservingAt (pantsConj G₀) z₀ := by
      refine h0.congr ?_
      filter_upwards [(isOpen_openHoledDisc 2 _).mem_nhds hz₀] with w hw
      exact (hG₀ (openHoledDisc_subset 2 _ hw)).symm
    exact fun z => LocalDegree.isOrientationPreservingAt_of_isPreconnected
      (by rw [Complex.finrank_real_complex]) isOpen_univ (pantsConj G₀).continuous.continuousOn
      (pantsConj G₀).injective.injOn isPreconnected_univ Subset.rfl (mem_univ z₀) (mem_univ z) h1
  -- the lifts on the circles
  have hlift : ∀ {c c' : ℂ} {r : ℝ}, 0 < r → sphere c r ∈ circles 2 pantsHoles →
      ((c = 0 ∧ r = 2) ∨ ((c = -1 ∨ c = 1) ∧ r = 1 / 2)) →
      ((c' = 0 ∧ r = 2) ∨ ((c' = -1 ∨ c' = 1) ∧ r = 1 / 2)) →
      g '' sphere c r = sphere c' r →
      ∃ L : CircleLift, ∀ a, g (circlePoint c r (L.toFun a)) = circlePoint c' r a := by
    intro c c' r hr0 hCm hcr hcr' hgC
    have hmem : ∀ a, circlePoint c r a ∈ sphere c r := fun a =>
      (range_circlePoint c hr0.le).subset (mem_range_self _)
    have him : pantsConj G₀ '' sphere c r = sphere c' r :=
      (image_congr fun z hz => hG₀ (hsub hCm hz)).trans hgC
    have hv' : circlePoint c r 0 ∈ vertices 2 pantsHoles := by
      rw [circlePoint_zero, PantsModel.vertices_eq]
      rcases hcr with ⟨rfl, rfl⟩ | ⟨rfl | rfl, rfl⟩ <;>
        simp [outerPoint, leftPoint, rightPoint] <;> ring_nf <;> tauto
    have hv0 : g (circlePoint c r 0) = circlePoint c' r 0 := by
      have hgm : g (circlePoint c r 0) ∈ sphere c' r := hgC.subset (mem_image_of_mem g (hmem 0))
      exact eq_circlePoint_of_mem hcr' (hv hv') hgm
    obtain ⟨L, hL⟩ := exists_circleLift_of_homeomorph (pantsConj G₀).symm
      (isOrientationPreservingAt_symm hor') (a := c') (b := c) hr0 hr0
      (by rw [← him, ← image_comp]; simp)
      (by rw [(pantsConj G₀).symm_apply_eq, hG₀ (hsub hCm (hmem 0)), hv0])
    exact ⟨L, fun a => by
      rw [← hG₀ (hsub hCm (hmem _)), ← hL a, (pantsConj G₀).apply_symm_apply]⟩
  have hdata : ∀ i : Fin 2, holeCentre 2 i = -1 ∨ holeCentre 2 i = 1 := fun i => by
    fin_cases i <;> norm_num [holeCentre]
  obtain ⟨L₀, hL₀⟩ := hlift two_pos hout (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hg0
  obtain ⟨Ll, hLl⟩ := hlift (c := holeCentre 2 (0 : Fin 2)) one_half_pos
    (mem_insert_of_mem _ (mem_image_of_mem _ (holeCentres_two ▸ mem_holeCentres.2
      ⟨0, by norm_num, rfl⟩))) (Or.inr ⟨hdata 0, rfl⟩) (Or.inr ⟨hdata (f 0), rfl⟩) (hf 0)
  obtain ⟨Lr, hLr⟩ := hlift (c := holeCentre 2 (1 : Fin 2)) one_half_pos
    (mem_insert_of_mem _ (mem_image_of_mem _ (holeCentres_two ▸ mem_holeCentres.2
      ⟨1, by norm_num, rfl⟩))) (Or.inr ⟨hdata 1, rfl⟩) (Or.inr ⟨hdata (f 1), rfl⟩) (hf 1)
  obtain ⟨R, -, hRd, -, -, hRS, hR₀, hRl, hRr⟩ := exists_pants_reparam_of_im_le L₀ Ll Lr
  have hRd' : ∀ z ∈ holedDisc 2 pantsHoles, R.symm z ∈ holedDisc 2 pantsHoles := fun z hz => by
    rwa [← hRd, R.apply_symm_apply]
  have htr₀ : ∀ a, g (R (circlePoint 0 2 a)) = circlePoint 0 2 a := fun a => by rw [hR₀, hL₀]
  have htr : ∀ (i : Fin 2) a, g (R (circlePoint (holeCentre 2 i) (1 / 2) a)) =
      circlePoint (holeCentre 2 (π i)) (1 / 2) a := by
    have e0 : holeCentre 2 ((0 : Fin 2) : ℕ) = -1 := by norm_num [holeCentre]
    have e1 : holeCentre 2 ((1 : Fin 2) : ℕ) = 1 := by norm_num [holeCentre]
    simp only [Fin.forall_fin_two]
    refine ⟨fun a => ?_, fun a => ?_⟩
    · have := hLl a
      rw [e0] at this ⊢
      rw [hRl, this]
      rfl
    · have := hLr a
      rw [e1] at this ⊢
      rw [hRr, this]
      rfl
  have hsph : ∀ {c c' : ℂ} {s : ℝ}, 0 ≤ s →
      (∀ a, g (R (circlePoint c s a)) = circlePoint c' s a) →
      (g ∘ R) '' sphere c s = sphere c' s := fun {c c' s} hs he => by
    rw [← range_circlePoint c hs, ← range_circlePoint c' hs, ← range_comp]
    exact congrArg range (funext he)
  obtain ⟨G, hG, hGm⟩ := exists_pants_extension π (h := g ∘ R) (h' := R.symm ∘ g')
    (hc.comp R.continuous.continuousOn fun z hz => (hRd z).2 hz)
    (R.symm.continuous.comp_continuousOn hc')
    (fun z hz => hm ((hRd z).2 hz)) (fun z hz => hRd' _ (hm' hz))
    (fun z hz => by simp [hl ((hRd z).2 hz)]) (fun z hz => by simp [hr hz])
    (hsph two_pos.le htr₀) (fun i => hsph one_half_pos.le (htr i))
  refine ⟨G, hGm (fun z hz => ?_) (fun i z hz => ?_), fun z hz him hsec => ?_⟩
  · obtain ⟨a, rfl⟩ := (range_circlePoint (0 : ℂ) two_pos.le).symm.subset
      (mem_sphere_zero_iff_norm.2 hz)
    exact htr₀ a
  · obtain ⟨a, rfl⟩ := (range_circlePoint (holeCentre 2 i) one_half_pos.le).symm.subset
      (mem_sphere_iff_norm.2 hz)
    refine (htr i a).trans ?_
    simp only [circlePoint]
    ring
  · rw [hG hz, Function.comp_apply, hRS z him hsec]

/-- **The standard seams of two charts.**  The standard seams of a chart of a pair of pants with
standard seams are, in a standard chart of it, those read through a homeomorphism of the model
with two holes. -/
theorem exists_modelHomeo_seams [FiniteDimensional ℝ E] (hχ : M.IsStandardChart χ)
    (hψ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles ψ)
    (he : χ '' openHoledDisc 2 pantsHoles = ψ '' openHoledDisc 2 pantsHoles) :
    ∃ χ' : ℂ → S, M.IsStandardChart χ' ∧
      χ' '' openHoledDisc 2 pantsHoles = χ '' openHoledDisc 2 pantsHoles ∧
      ∃ G : ℂ ≃ₜ ℂ, IsModelHomeo 2 G ∧
        ∀ s ∈ standardSeams, ψ '' s = (χ' ∘ pantsConj G) '' s := by
  obtain ⟨g₀, g₀', hc₀, hc₀', hm₀, hm₀', hl₀, hr₀, heq₀, ho₀⟩ := exists_chartChange hχ.1 hψ he
  have hout : sphere (0 : ℂ) 2 ∈ circles 2 pantsHoles := mem_pantsCircles.2 (Or.inl rfl)
  have hC := exists_image_circle hc₀ hc₀' hm₀ hm₀' hl₀ hr₀ ho₀ hout
  obtain ⟨σ, hσ, hσb, hσo, hσc, hσ0⟩ := exists_standardChart_symmetry hχ hC
  set χ' := χ ∘ σ with hχ'
  have he' : χ' '' openHoledDisc 2 pantsHoles = χ '' openHoledDisc 2 pantsHoles := by
    rw [hχ', image_comp, hσo.image_eq]
  refine ⟨χ', hσ, he', ?_⟩
  obtain ⟨g, g', hc, hc', hm, hm', hl, hr, heq, ho⟩ :=
    exists_chartChange hσ.1 hψ (he'.trans he)
  have hsub : ∀ {C}, C ∈ circles 2 pantsHoles → C ⊆ holedDisc 2 pantsHoles := fun hC z hz =>
    mem_pants_iff.2 (Or.inr ⟨_, hC, hz⟩)
  -- the outer circle
  have hσg : EqOn (σ ∘ g) g₀ (holedDisc 2 pantsHoles) := by
    refine EqOn.of_subset_closure (s := openHoledDisc 2 pantsHoles) (fun z hz => ?_)
      (hσc.comp hc hm) hc₀ (openHoledDisc_subset 2 _) closure_pants.ge
    have hzK := openHoledDisc_subset 2 _ hz
    exact hχ.1.2.1 (hσo.mapsTo ((ho z hzK).2 hz)) ((ho₀ z hzK).2 hz)
      ((heq hzK).trans (heq₀ hzK).symm)
  have hg0 : g '' sphere 0 2 = sphere 0 2 := by
    refine (hσb.injOn.image_eq_image_iff
      (hsub (exists_image_circle hc hc' hm hm' hl hr ho hout)) (hsub hout)).1 ?_
    rw [← image_comp, (hσg.mono (hsub hout)).image_eq, hσ0]
  -- the lowest points and the orientation
  have hv : MapsTo g (vertices 2 pantsHoles) (vertices 2 pantsHoles) := fun v hv => by
    have hvK := PantsModel.vertices_subset hv
    have hv' : v ∈ holedDisc 2 pantsHoles := PantsModel.carrier_eq ▸ hvK.1
    refine eq_vertex_of_mem hσ.1 (hm hv')
      (fun h => hvK.2 (PantsModel.inner_eq ▸ (ho v hv').1 h)) ?_
    rw [show χ' (g v) = ψ v from heq hv']
    exact hψ.2.2.2.2.2 hv
  have hor : ∃ z ∈ openHoledDisc 2 pantsHoles, IsOrientationPreservingAt g z := by
    have h0 : (0 : ℂ) ∈ openHoledDisc 2 pantsHoles := by
      simp [openHoledDisc, pantsHoles]
      norm_num
    refine ⟨0, h0, (preservesOrientationAt_comp_iff
      (hσ.1.2.2.2.1 _ ((ho _ (openHoledDisc_subset 2 _ h0)).2 h0))
      (isOpen_openHoledDisc 2 pantsHoles) (hc.mono (openHoledDisc_subset 2 _))
      (hl.injOn.mono (openHoledDisc_subset 2 _)) h0).1 ((hψ.2.2.2.1 0 h0).congr ?_)⟩
    filter_upwards [(isOpen_openHoledDisc 2 _).mem_nhds h0] with w hw
    exact (heq (openHoledDisc_subset 2 _ hw)).symm
  obtain ⟨G, hG, hGs⟩ := exists_modelHomeo_eqOn hc hc' hm hm' hl hr ho hg0 hv hor
  refine ⟨G, hG, fun s hs => image_congr fun z hz => ?_⟩
  have hzK : z ∈ holedDisc 2 pantsHoles := PantsModel.carrier_eq.subset
    ((PantsModel.seams_subset isPantsSeams_standardSeams hs).1 hz)
  obtain ⟨him, hsec⟩ := im_le_of_mem_standardSeams hs hz
  rw [Function.comp_apply, ← hGs z hzK him hsec]
  exact (heq hzK).symm

end BordismPresentation.Markings
