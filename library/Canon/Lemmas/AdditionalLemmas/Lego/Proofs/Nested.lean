/-
Models of nested pieces.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Push

/-!
# Models of nested pieces

A model of a piece depends on the marking through the curves and points next to the piece only.  A
model of a piece inside a larger piece factors through every model of the larger one.

## Main results

* `AdditionalLemmas.Lego.isInnerModel_of_near`, `AdditionalLemmas.Lego.push_base`: changes of the marking.
* `AdditionalLemmas.Lego.exists_nested`, `AdditionalLemmas.Lego.push_push`: nested pieces.
-/

open scoped Manifold ContDiff Topology
open Set Surface BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]
  {X : ESurface I S} {Z : ESurface I' Y} {M N : Marking X} {U V W : Set S} {π : Y → S}
  {R : Marking Z}

/-! ### Changes of the marking -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The model goes into the closure of the piece. -/
theorem apply_mem_closure (hπ : IsInnerModel Z M U π) (y : Y) : π y ∈ closure U := by
  have hd : Dense (I'.boundary Y)ᶜ := by
    rw [ModelWithCorners.compl_boundary]
    exact ModelWithCorners.dense_interior (I := I') (M := Y)
  rw [← hπ.image_eq]
  exact image_closure_subset_closure_image hπ.model.continuous ⟨y, hd y, rfl⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A model of a piece is one for every marking with the same curves and points next to the
piece. -/
theorem isInnerModel_of_near (hπ : IsInnerModel Z M U π) (hU : N.IsAdapted U)
    (hc : ∀ c ∈ outer M U, c ⊆ closure U → c ∈ N.curves)
    (hp : ∀ p ∈ M.points, p ∈ closure U → p ∉ U → p ∈ N.points) : IsInnerModel Z N U π := by
  refine ⟨⟨hπ.model.continuous, hπ.model.injOn, ?_, hπ.model.preserves, hπ.model.finite_circles,
    hπ.model.isSimpleClosedCurve, hπ.model.injOn_circle, fun d hd => ?_, fun m hm => ?_⟩,
    hπ.image_eq⟩
  · rw [hπ.image_eq]
    exact isCutComponent_outer hU
  · refine (hπ.model.image_circle d hd).imp_left fun h => ⟨hc _ h ?_, h.2⟩
    rintro _ ⟨y, -, rfl⟩
    exact apply_mem_closure hπ y
  · exact (hπ.model.mapsTo hm).imp_left fun h => hp _ h (apply_mem_closure hπ m) fun hmU =>
      hπ.preimage_eq.subset hmU (Z.markedPoints_subset hm)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A model of a piece is one for every marking which agrees with the given one outside. -/
theorem isInnerModel_of_agreeOutside (hπ : IsInnerModel Z M U π)
    (h : Marking.AgreeOutside U M N) : IsInnerModel Z N U π :=
  isInnerModel_of_near hπ h.2.1 (fun _ hc _ => (h.2.2.1.subset hc).1)
    fun _ hp _ hpU => (h.2.2.2.1.subset ⟨hp, hpU⟩).1

/-- Markings which agree outside the piece carry the same markings of the model to the same
markings. -/
theorem push_base (hπ : IsInnerModel Z M U π) (hπ' : IsInnerModel Z N U π)
    (h : Marking.AgreeOutside U M N) (R : Marking Z) : hπ'.push R = hπ.push R := by
  refine Marking.ext ?_ ?_ ?_
  · exact congrArg (· ∪ (fun c => π '' c) '' R.curves) h.2.2.1.symm
  · exact congrArg (· ∪ π '' R.points) h.2.2.2.1.symm
  · exact congrArg (· ∪ (fun A => π '' A) '' R.seams) h.2.2.2.2.symm

/-- The carried marking agrees with the given one outside the piece. -/
theorem agreeOutside_self_push (hπ : IsInnerModel Z M U π) (R : Marking Z) :
    Marking.AgreeOutside U M (hπ.push R) := by
  have hin : ∀ c ∈ R.curves, π '' c ⊆ U := fun c hc => image_subset_iff.2 fun y hy =>
    hπ.mapsTo_interior (IsInnerModel.curve_subset R hc hy)
  refine ⟨hπ.isAdapted, ⟨outer M U, subset_union_left, hπ.isCutComponent⟩, ?_, ?_, ?_⟩
  · ext c
    constructor
    · exact fun hc => ⟨Or.inl hc, hc.2⟩
    · rintro ⟨hc | ⟨c, hc, rfl⟩, hcU⟩
      exacts [hc, absurd (hin c hc) hcU]
  · ext p
    constructor
    · exact fun hp => ⟨Or.inl hp, hp.2⟩
    · rintro ⟨hp | ⟨y, hy, rfl⟩, hpU⟩
      · exact hp
      · obtain ⟨c, hc, hyc⟩ := R.points_subset hy
        exact absurd (hin c hc (mem_image_of_mem π hyc)) hpU
  · ext A
    constructor
    · exact fun hA => ⟨Or.inl hA, fun h => hA.2 ⟨hA.1, h.2⟩⟩
    · rintro ⟨hA | ⟨B, hB, rfl⟩, hAU⟩
      · exact hA
      · obtain ⟨y, hyB, hy⟩ := R.seam_meets B hB
        exact absurd ⟨Or.inr ⟨B, hB, rfl⟩, π y, mem_image_of_mem π hyB,
          hπ.mapsTo_interior (mem_region.1 (show y ∈ region I' R.curves from hy)).1⟩ hAU

/-! ### Nested pieces -/

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- **Lifts.**  A continuous map which sends a dense set, connected near every point, into the piece
comes from a map to the model. -/
theorem exists_lift_of_dense (hπ : IsInnerModel Z M U π) {T : Type*} [TopologicalSpace T]
    {ψ : T → S} (hψ : Continuous ψ) {T₀ : Set T} (hd : Dense T₀)
    (hconn : ∀ z : T, ∀ O ∈ 𝓝 z, ∃ B ∈ 𝓝 z, B ⊆ O ∧ IsPreconnected (B ∩ T₀))
    (hmaps : MapsTo ψ T₀ U) : ∃ G : T → Y, Continuous G ∧ ∀ z, π (G z) = ψ z := by
  have := X.t2Space
  have := Z.t2Space
  have := Z.compactSpace
  exact hπ.model.continuous.isClosedMap.exists_continuous_lift hπ.model.finite_fibre
    hπ.model.injOn hπ.model.preimage_image hψ hd hconn fun z hz =>
      hπ.image_eq.symm.subset (hmaps hz)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A simple closed curve in the boundary of a model is a boundary circle. -/
theorem isBoundaryCircle_of_subset (hπ : IsInnerModel Z M U π) {c : Set Y}
    (hc : IsSimpleClosedCurve c) (h : c ⊆ I'.boundary Y) : IsBoundaryCircle I' c := by
  have := Z.t2Space
  obtain ⟨y, hy⟩ := hc.isConnected.nonempty
  exact ⟨y, h hy, Surface.Annulus.eq_of_subset (hπ.model.isSimpleClosedCurve _ ⟨y, h hy, rfl⟩) hc
    (hc.isConnected.isPreconnected.subset_connectedComponentIn hy h)⟩

variable {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace (EuclideanHalfSpace 2) Y']
  [IsManifold (𝓡∂ 2) ∞ Y'] {Z' : ESurface (𝓡∂ 2) Y'} {π' : Y' → S}

/-- **Nested models.**  A model of a smaller piece factors through a model of the larger one. -/
theorem exists_nested (hW : IsInnerModel Z M W π) (hV : IsInnerModel Z' (hW.push R) V π')
    (hVW : V ⊆ W) : ∃ ρ : Y' → Y, IsInnerModel Z' R (π ⁻¹' V) ρ ∧ ∀ y, π (ρ y) = π' y := by
  have := X.t2Space
  have := Z.t2Space
  obtain ⟨ρ, hρ, hπρ⟩ := exists_lift_of_dense hW hV.model.continuous
    (T₀ := ((𝓡∂ 2).boundary Y')ᶜ) (by
      rw [ModelWithCorners.compl_boundary]
      exact ModelWithCorners.dense_interior (I := 𝓡∂ 2) (M := Y'))
    (fun p O hO => by
      obtain ⟨B, hB, hpB, hBO, hpre⟩ :=
        Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := 2) p hO
      exact ⟨B, hB.mem_nhds hpB, hBO, by rwa [ModelWithCorners.compl_boundary]⟩)
    fun y hy => hVW (hV.mapsTo_interior hy)
  have hag := agreeOutside_self_push hW R
  have hbd : IsClosed (I'.boundary Y) :=
    ModelWithCorners.isClosed_boundary (I := I') (M := Y) (n := ∞) (by simp)
  have hint : ∀ y ∉ (𝓡∂ 2).boundary Y', ρ y ∉ I'.boundary Y := fun y hy =>
    hW.preimage_eq.subset (show π (ρ y) ∈ W from hπρ y ▸ hVW (hV.mapsTo_interior hy))
  have himg : ρ '' ((𝓡∂ 2).boundary Y')ᶜ = π ⁻¹' V := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      show π (ρ y) ∈ V
      exact hπρ y ▸ hV.mapsTo_interior hy
    · intro hz
      obtain ⟨y, hy, e⟩ := hV.image_eq.symm.subset (show π z ∈ V from hz)
      exact ⟨y, hy, hW.eq_of_apply_eq (hint y hy) ((hπρ y).trans e)⟩
  have hVint : π ⁻¹' V ⊆ (I'.boundary Y)ᶜ := fun z hz => hW.preimage_eq.subset (hVW hz)
  -- a curve inside the larger piece is inside the smaller one above as below
  have hsub : ∀ c ∈ R.curves, (π '' c ⊆ V ↔ c ⊆ π ⁻¹' V) := fun c _ => image_subset_iff
  refine ⟨ρ, ⟨⟨hρ, fun a ha b hb e => hV.model.injOn ha hb ?_, ?_, fun y hy => ?_,
    hV.model.finite_circles, hV.model.isSimpleClosedCurve, fun d hd a ha b hb e =>
      hV.model.injOn_circle d hd ha hb ?_, fun d hd => ?_, fun m hm => ?_⟩, himg⟩, hπρ⟩
  · rw [← hπρ, ← hπρ, e]
  · rw [himg]
    have hin : π ⁻¹' V ⊆ region I' (outer R (π ⁻¹' V)) := fun z hz => mem_region.2 ⟨hVint hz,
      fun c hc hzc => disjoint_left.1 (hV.disjoint_outer (c := π '' c) ⟨Or.inr ⟨c, hc.1, rfl⟩,
        fun h => hc.2 ((hsub c hc.1).1 h)⟩) (mem_image_of_mem π hzc) hz⟩
    have hconn := isConnected_of_isCutComponent hV.isCutComponent
    obtain ⟨x, hx⟩ := hconn.nonempty
    obtain ⟨z, -, rfl⟩ := hW.image_eq.symm.subset (hVW hx)
    refine ⟨z, hin hx, Subset.antisymm ((hW.isPreconnected_preimage hconn.isPreconnected
      hVW).subset_connectedComponentIn hx hin) fun w hw => ?_⟩
    refine subset_of_isPreconnected hV.isCutComponent (isPreconnected_connectedComponentIn.image π
      hW.model.continuous.continuousOn) ?_ ⟨π z, mem_image_of_mem π (mem_connectedComponentIn
        (hin hx)), hx⟩ (mem_image_of_mem π hw)
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hvb, hvc⟩ := mem_region.1 (connectedComponentIn_subset _ _ hv)
    have hvW := hW.mapsTo_interior hvb
    refine mem_region.2 ⟨notMem_boundary_of_isAdapted hW.isAdapted hvW, ?_⟩
    rintro _ ⟨hc | ⟨c, hc, rfl⟩, hcV⟩ hvc'
    · exact disjoint_left.1 (hW.disjoint_outer hc) hvc' hvW
    · exact hvc c ⟨hc, fun h => hcV ((hsub c hc).2 h)⟩
        ((hW.apply_mem_image_iff (IsInnerModel.curve_subset R hc)).1 hvc')
  · obtain ⟨f, u, N, hN, hu, hfc, hfi, rfl, hZ, hX⟩ := hV.model.preserves y hy
    refine ⟨f, u, N, hN, hu, hfc, hfi, rfl, hZ, ?_⟩
    have hbd' : IsClosed ((𝓡∂ 2).boundary Y') :=
      ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := Y') (n := ∞) (by simp)
    refine (hW.model.preserves_comp_iff (φ := ρ ∘ f) (W := N ∩ f ⁻¹' ((𝓡∂ 2).boundary Y')ᶜ)
      (hfc.isOpen_inter_preimage hN hbd'.isOpen_compl)
      (hρ.comp_continuousOn (hfc.mono inter_subset_left)) (fun a ha b hb e => ?_) ⟨hu, hy⟩
      (hint _ hy)).1 ?_
    · refine hfi ha.1 hb.1 (hV.model.injOn ha.2 hb.2 ?_)
      rw [← hπρ, ← hπρ]
      exact congrArg π e
    · rwa [← Function.comp_assoc, show π ∘ ρ = π' from funext hπρ]
  · rw [← hπρ, ← hπρ, e]
  · have himgd : π '' (ρ '' d) = π' '' d := by
      rw [image_image]
      exact image_congr fun y _ => hπρ y
    -- a circle over a curve which avoids the larger piece
    have hout : Disjoint (π' '' d) W → IsBoundaryCircle I' (ρ '' d) := fun h => by
      obtain ⟨γ, hγ, hr⟩ := hV.model.isSimpleClosedCurve d hd
      refine isBoundaryCircle_of_subset hW ⟨ρ ∘ γ, ((hρ.comp hγ.continuous).isClosedEmbedding
        fun a b e => hγ.injective (hV.model.injOn_circle d hd (hr ▸ mem_range_self a)
          (hr ▸ mem_range_self b) ?_)).isEmbedding, by rw [range_comp, hr]⟩ ?_
      · rw [← hπρ, ← hπρ]
        exact congrArg π e
      · rintro _ ⟨y, hy, rfl⟩
        by_contra hyb
        exact disjoint_left.1 h (mem_image_of_mem π' hy) (hπρ y ▸ hW.mapsTo_interior hyb)
    rcases hV.model.image_circle d hd with ⟨hc | ⟨c, hc, hcd⟩, hcV⟩ | ⟨x, hx, hxd⟩
    · exact Or.inr (hout (hW.disjoint_outer hc))
    · refine Or.inl ?_
      have hcs := IsInnerModel.curve_subset R hc
      have hcd : π '' c = π' '' d := hcd
      obtain rfl : c = ρ '' d := by
        ext z
        constructor
        · intro hz
          obtain ⟨y, hy, e⟩ := hcd.subset (mem_image_of_mem π hz)
          exact ⟨y, hy, (hW.eq_of_apply_eq (hcs hz) (e.symm.trans (hπρ y).symm)).symm⟩
        · rintro ⟨y, hy, rfl⟩
          refine (hW.apply_mem_image_iff hcs).1 ?_
          rw [hcd, hπρ]
          exact mem_image_of_mem π' hy
      exact ⟨hc, fun h => hcV (hcd ▸ (hsub _ hc).2 h)⟩
    · refine Or.inr (hout (disjoint_left.2 fun z hz hzW => ?_))
      exact notMem_boundary_of_isAdapted hW.isAdapted hzW
        (connectedComponentIn_subset _ _ (hxd.subset hz))
  · have hp : π (ρ m) ∈ (hW.push R).points ∪ X.markedPoints := hπρ m ▸ hV.model.mapsTo hm
    by_cases hb : ρ m ∈ I'.boundary Y
    · exact Or.inr (hW.mem_markedPoints_of_apply hag hb hp)
    · have hmW := hW.mapsTo_interior hb
      rcases hp with (hp | ⟨y, hy, e⟩) | hp
      · exact absurd hmW hp.2
      · exact Or.inl (hW.eq_of_apply_eq hb e.symm ▸ hy)
      · exact absurd (X.markedPoints_subset hp) (notMem_boundary_of_isAdapted hW.isAdapted hmW)

/-- A marking of the smaller model is carried to the surface through the larger model. -/
theorem push_push (hW : IsInnerModel Z M W π) (hV : IsInnerModel Z' (hW.push R) V π')
    (hVW : V ⊆ W) {ρ : Y' → Y} (hρ : IsInnerModel Z' R (π ⁻¹' V) ρ) (e : ∀ y, π (ρ y) = π' y)
    (Q : Marking Z') : hW.push (hρ.push Q) = hV.push Q := by
  have hVint : π ⁻¹' V ⊆ (I'.boundary Y)ᶜ := fun z hz => hW.preimage_eq.subset (hVW hz)
  have hVV : π '' (π ⁻¹' V) = V := image_preimage_eq_of_subset fun x hx => by
    obtain ⟨y, -, rfl⟩ := hW.image_eq.symm.subset (hVW hx)
    exact mem_range_self y
  have hcomp : ∀ A : Set Y', π '' (ρ '' A) = π' '' A := fun A => by
    rw [image_image]
    exact image_congr fun y _ => e y
  refine Marking.ext ?_ ?_ ?_
  · show outer M W ∪ (fun c => π '' c) '' (outer R (π ⁻¹' V) ∪ (fun c => ρ '' c) '' Q.curves) =
      outer (hW.push R) V ∪ (fun c => π' '' c) '' Q.curves
    rw [image_union, image_image, ← union_assoc]
    simp only [hcomp]
    congr 1
    ext c
    constructor
    · rintro (hc | ⟨c, hc, rfl⟩)
      · refine ⟨Or.inl hc, fun h => ?_⟩
        obtain ⟨x, hx⟩ := curve_nonempty M hc.1
        exact disjoint_left.1 (hW.disjoint_outer hc) hx (hVW (h hx))
      · exact ⟨Or.inr ⟨c, hc.1, rfl⟩, fun h => hc.2 (image_subset_iff.1 h)⟩
    · rintro ⟨hc | ⟨c, hc, rfl⟩, hcV⟩
      · exact Or.inl hc
      · exact Or.inr ⟨c, ⟨hc, fun h => hcV (image_subset_iff.2 h)⟩, rfl⟩
  · show M.points \ W ∪ π '' (R.points \ π ⁻¹' V ∪ ρ '' Q.points) =
      (M.points \ W ∪ π '' R.points) \ V ∪ π' '' Q.points
    rw [image_union, hcomp, ← union_assoc, union_sdiff_distrib]
    congr 2
    · exact (sdiff_eq_left.2 (disjoint_left.2 fun x hx hxV => hx.2 (hVW hxV))).symm
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨mem_image_of_mem π hy.1, hy.2⟩
      · rintro ⟨⟨y, hy, rfl⟩, hyV⟩
        exact ⟨y, ⟨hy, hyV⟩, rfl⟩
  · refine (hW.pushSeams_replace hVint R.seams ((fun A => ρ '' A) '' Q.seams)).trans ?_
    rw [hVV, image_image]
    simp only [hcomp]
    rfl

omit [FiniteDimensional ℝ E'] in
/-- Seams are closed. -/
theorem isClosed_seam (R : Marking Z) {A : Set Y} (hA : A ∈ R.seams) : IsClosed A := by
  have := Z.t2Space
  obtain ⟨P, ⟨hP, hne⟩, -⟩ := existsUnique_pants_of_seam R hA
  obtain ⟨φ, T, hφ, hφP, hT, hs⟩ := hP.exists_chart
  obtain ⟨s, hsT, rfl⟩ := hs.subset ⟨hA, hne⟩
  have hsub := PantsModel.carrier_eq ▸ (PantsModel.seams_subset hT hsT).1
  obtain ⟨p, q, hp⟩ : ∃ p q, Planar.IsPantsArc s p q := by
    obtain ⟨A, B, C, hA, hB, hC, -, -, -, rfl⟩ := hT
    rcases hsT with rfl | rfl | rfl
    exacts [⟨_, _, hA⟩, ⟨_, _, hB⟩, ⟨_, _, hC⟩]
  obtain ⟨γ, hγ, rfl, -⟩ := hp
  exact ((isCompact_range hγ.continuous).image_of_continuousOn (hφ.1.mono hsub)).isClosed

/-- Different markings of the model are carried to different markings. -/
theorem push_injective (hπ : IsInnerModel Z M U π) : Function.Injective hπ.push := by
  -- parts of the interior are determined by their images
  have hinj : ∀ {A B : Set Y}, π '' A = π '' B → A ∩ (I'.boundary Y)ᶜ ⊆ B := fun {A B} h y hy => by
    obtain ⟨z, hz, e⟩ := h.subset (mem_image_of_mem π hy.1)
    exact hπ.eq_of_apply_eq hy.2 e.symm ▸ hz
  suffices key : ∀ R R' : Marking Z, hπ.push R = hπ.push R' → R.curves ⊆ R'.curves ∧
      R.points ⊆ R'.points ∧ R.seams ⊆ R'.seams from fun R R' h =>
    Marking.ext ((key _ _ h).1.antisymm (key _ _ h.symm).1)
      ((key _ _ h).2.1.antisymm (key _ _ h.symm).2.1)
      ((key _ _ h).2.2.antisymm (key _ _ h.symm).2.2)
  intro R R' h
  refine ⟨fun c hc => ?_, fun p hp => ?_, fun A hA => ?_⟩
  · have hcs := IsInnerModel.curve_subset R hc
    rcases (congrArg Marking.curves h).subset (Or.inr ⟨c, hc, rfl⟩) with h' | ⟨d, hd, e⟩
    · exact absurd (image_subset_iff.2 fun y hy => hπ.mapsTo_interior (hcs hy)) h'.2
    · have hds := IsInnerModel.curve_subset R' hd
      obtain rfl : d = c := Subset.antisymm
        (by simpa [inter_eq_left.2 hds] using hinj e) (by simpa [inter_eq_left.2 hcs] using hinj e.symm)
      exact hd
  · obtain ⟨c, hc, hpc⟩ := R.points_subset hp
    have hpb := IsInnerModel.curve_subset R hc hpc
    rcases (congrArg Marking.points h).subset (Or.inr ⟨p, hp, rfl⟩) with h' | ⟨q, hq, e⟩
    · exact absurd (hπ.mapsTo_interior hpb) h'.2
    · exact hπ.eq_of_apply_eq hpb e.symm ▸ hq
  · have hcl : ∀ {Q : Marking Z} {B : Set Y}, B ∈ Q.seams →
        B ⊆ closure (B ∩ (I'.boundary Y)ᶜ) := fun {Q B} hB => by
      obtain ⟨P, ⟨hP, hne⟩, -⟩ := existsUnique_pants_of_seam Q hB
      exact (seam_pants hP ⟨hB, hne⟩).2.trans (closure_mono (inter_subset_inter_right _
        fun y hy => (mem_region.1 (subset_region hP hy)).1))
    rcases (congrArg Marking.seams h).subset (Or.inr ⟨A, hA, rfl⟩) with h' | ⟨B, hB, e⟩
    · obtain ⟨y, hyA, hy⟩ := R.seam_meets A hA
      exact absurd ⟨h'.1, π y, mem_image_of_mem π hyA,
        hπ.mapsTo_interior (mem_region.1 (show y ∈ region I' R.curves from hy)).1⟩ h'.2
    · obtain rfl : B = A := Subset.antisymm
        ((hcl hB).trans (closure_minimal (hinj e) (isClosed_seam R hA)))
        ((hcl hA).trans (closure_minimal (hinj e.symm) (isClosed_seam R' hB)))
      exact hB

end AdditionalLemmas.Lego
