/-
The pairs of pants inside a place of elementary moves.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.Planar.Piece
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Cutting
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType
import Canon.Lemmas.Skein.AnnulusStandard

/-!
# The three kinds of places of moves

A piece of type `(0, 3)` is a pair of pants of the marking.  A piece of type `(0, 4)` or `(1, 1)`
has one curve inside and consists of it and the pants beside it: two different ones in the first
case, one in the second.

## Main results

* `BordismPresentation.Markings.isPants_of_isOfType`
* `BordismPresentation.Markings.exists_areOpposite_of_fourHoled`
* `BordismPresentation.Markings.exists_areOpposite_of_oneHoled`
* `BordismPresentation.Markings.exists_isStandardChart_of_oneHoled`: for a standard marking, a
  standard chart with both holes over the curve.
-/

open scoped Manifold ContDiff
open Set Function Metric

noncomputable section

namespace BordismPresentation.Markings

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X} {U : Set S} {c : Set S} {s t : Side M}

/-- A piece of type `(0, 3)` is a pair of pants. -/
theorem isPants_of_isOfType (hU : M.IsAdapted U) (hT : IsOfType ↥U 0 0 3) : IsPants M U := by
  obtain ⟨g, b, hgb, hk⟩ := exists_isOfType hU
  obtain ⟨rfl, rfl⟩ := eq_of_isOfType hgb hT
  exact isPants_of_inner_eq_empty hU ((ncard_eq_zero (finite_inner M U)).1 (by omega))

/-- A piece with one curve inside consists of it and the pants on its two sides, and its genus
says whether these are the same. -/
theorem AreOpposite.piece_spec (h : AreOpposite c s t) (hU : M.IsAdapted U)
    (hc : inner M U = {c}) :
    U = s.1.1 ∪ c ∪ t.1.1 ∧ (s.1 = t.1 → IsOfType ↥U 1 0 1) ∧
      (s.1 ≠ t.1 → IsOfType ↥U 0 0 4) := by
  have hcU : c ⊆ U := (hc.symm.subset rfl).2
  have hsU := pants_subset_of_sideCurve_subset hU (s := s) (h.left.symm ▸ hcU)
  have htU := pants_subset_of_sideCurve_subset hU (s := t) (h.right.symm ▸ hcU)
  obtain ⟨V, hV, hsV⟩ := exists_subpiece U h.mem s.1.2
  obtain ⟨V', hV', htV'⟩ := exists_subpiece U h.mem t.1.2
  obtain ⟨hVa, hVU, hcV⟩ := h.subpiece_spec hU hsV hsU s.1.2 hV
  obtain ⟨hVa', hVU', hcV'⟩ := h.subpiece_spec hU htV' htU t.1.2 hV'
  have h0 : ∀ {W}, W ⊆ U → Disjoint c W → inner M W = ∅ := fun {W} hWU hcW =>
    eq_empty_iff_forall_notMem.2 fun d hd => by
      obtain ⟨y, hy⟩ := (M.isSimpleClosedCurve d hd.1).isConnected.nonempty
      have hdc : d = c := by simpa using hc.subset ⟨hd.1, hd.2.trans hWU⟩
      exact disjoint_left.1 hcW (hdc ▸ hy) (hd.2 hy)
  have hpants : ∀ {W} (_ : M.IsAdapted W) (_ : W ⊆ U) (_ : Disjoint c W) {P : Set S},
      IsPants M P → P ⊆ W → W = P := fun {W} hW hWU hcW {P} hP hPW =>
    ((eq_or_disjoint (isPants_of_inner_eq_empty hW (h0 hWU hcW)) hP).resolve_right fun hd => by
      obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent hP).nonempty
      exact disjoint_left.1 hd hy (hPW hy)).symm
  have hVs : V = s.1.1 := hpants hVa hVU hcV s.1.2 hsV
  have hVt : V' = t.1.1 := hpants hVa' hVU' hcV' t.1.2 htV'
  subst hVs hVt
  obtain ⟨g, b, hgb, hk⟩ := exists_isOfType hU
  rw [hc, ncard_singleton] at hk
  refine ⟨Subset.antisymm (fun x hx => ?_) (union_subset (union_subset hsU hcU) htU),
    fun he => ?_, fun hne => ?_⟩
  · by_cases hxc : x ∈ c
    · exact Or.inl (Or.inr hxc)
    · exact (h.mem_or_mem hU hcU hV Subset.rfl hV' Subset.rfl hx hxc).imp Or.inl id
  · obtain ⟨T, hcard, hT⟩ := exists_isCore_of_inner_eq_empty hVa (h0 hVU hcV)
    obtain ⟨T₀, hT₀, hcore⟩ :=
      h.exists_isCore_of_subset hU hcU hV Subset.rfl (he ▸ Subset.rfl) hT
    have h₁ : T₀.card = 1 := by omega
    simpa [h₁] using hcore.isOfType_piece hU
  · obtain ⟨T, hcard, hT⟩ := exists_isCore_of_inner_eq_empty hVa (h0 hVU hcV)
    obtain ⟨T', hcard', hT'⟩ := exists_isCore_of_inner_eq_empty hVa' (h0 hVU' hcV')
    have hd : Disjoint s.1.1 t.1.1 :=
      (eq_or_disjoint t.1.2 s.1.2).resolve_left fun e => hne (Subtype.ext e)
    obtain ⟨T₀, hT₀, hcore⟩ :=
      h.exists_isCore_of_disjoint hU hcU hV Subset.rfl hV' Subset.rfl hd hT hT'
    have h₁ : T₀.card = 4 := by omega
    simpa [h₁] using hcore.isOfType_piece hU

/-- A piece of type `(0, 4)` is one curve and two different pairs of pants beside it. -/
theorem exists_areOpposite_of_fourHoled (hU : M.IsAdapted U) (hT : IsOfType ↥U 0 0 4) :
    ∃ c s t, inner M U = {c} ∧ AreOpposite (M := M) c s t ∧ s.1 ≠ t.1 ∧
      U = s.1.1 ∪ c ∪ t.1.1 := by
  obtain ⟨g, b, hgb, hk⟩ := exists_isOfType hU
  obtain ⟨rfl, rfl⟩ := eq_of_isOfType hgb hT
  obtain ⟨c, hc⟩ := ncard_eq_one.1 (show (inner M U).ncard = 1 by omega)
  obtain ⟨s, t, h⟩ := exists_areOpposite (hc.symm.subset rfl).1
  obtain ⟨heq, hsame, -⟩ := h.piece_spec hU hc
  exact ⟨c, s, t, hc, h, fun he => absurd (eq_of_isOfType (hsame he) hT).1 one_ne_zero, heq⟩

/-- A piece of type `(1, 1)` is one curve and one pair of pants on both sides of it. -/
theorem exists_areOpposite_of_oneHoled (hU : M.IsAdapted U) (hT : IsOfType ↥U 1 0 1) :
    ∃ c s t, inner M U = {c} ∧ AreOpposite (M := M) c s t ∧ s.1 = t.1 ∧ U = s.1.1 ∪ c := by
  obtain ⟨g, b, hgb, hk⟩ := exists_isOfType hU
  obtain ⟨rfl, rfl⟩ := eq_of_isOfType hgb hT
  obtain ⟨c, hc⟩ := ncard_eq_one.1 (show (inner M U).ncard = 1 by omega)
  obtain ⟨s, t, h⟩ := exists_areOpposite (hc.symm.subset rfl).1
  obtain ⟨heq, -, hdiff⟩ := h.piece_spec hU hc
  have he : s.1 = t.1 := by_contra fun hne =>
    absurd (eq_of_isOfType (hdiff hne) hT).1 zero_ne_one
  refine ⟨c, s, t, hc, h, he, heq.trans ?_⟩
  rw [← he, union_right_comm, union_self]

/-- If a one-holed torus consists of a curve and a piece, then every chart of the piece by the pair
of pants has exactly two circles over the curve: some circle is elsewhere, and no circle over the
curve is alone there. -/
theorem exists_circle_over {D : Set (Set S)} {V : Set S} (hD : D.Pairwise Disjoint)
    (hU : IsOpen U) (hUb : Disjoint U (I.boundary S)) (hT : IsOfType ↥U 1 0 1) {P : Set S}
    (hUeq : U = P ∪ c) (hc : c ∈ D) (hcne : c.Nonempty) (hcP : c ⊆ closure P) {φ : ℂ → S}
    (hφ : IsPieceChart X D V 2 Planar.pantsHoles φ)
    (hφP : φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P) :
    (∃ C ∈ Planar.circles 2 Planar.pantsHoles, φ '' C ≠ c) ∧
      (∃ C ∈ Planar.circles 2 Planar.pantsHoles, φ '' C = c) ∧
      ∀ C ∈ Planar.circles 2 Planar.pantsHoles, φ '' C = c →
        ∃ C' ∈ Planar.circles 2 Planar.pantsHoles, C' ≠ C ∧ φ '' C' = c := by
  have := X.t2Space
  let K := Planar.holedDisc 2 Planar.pantsHoles
  have hK : CompactSpace ↥K := isCompact_iff_compactSpace.1 isCompact_closedPants
  -- a circle is over the curve or misses the piece
  have hcirc : ∀ C ∈ Planar.circles 2 Planar.pantsHoles, ∀ z ∈ C, φ z ∈ U → φ '' C = c := by
    intro C hC z hz hzU
    rcases (hφ.2.2.2.2.1 C hC).2 with hCc | ⟨y, -, hy⟩
    · by_contra hne
      rcases hUeq.subset hzU with h | h
      · exact (mem_region.1 (subset_region (hφP ▸ hφ.2.2.1) h)).2 _ hCc (mem_image_of_mem φ hz)
      · exact disjoint_left.1 (hD hCc hc hne) (mem_image_of_mem φ hz) h
    · exact absurd (connectedComponentIn_subset _ _ (hy ▸ mem_image_of_mem φ hz))
        (disjoint_left.1 hUb hzU)
  have hclK : closure P ⊆ φ '' K := by
    refine closure_minimal (hφP.symm.subset.trans (image_mono (openHoledDisc_subset 2 _))) ?_
    exact (isCompact_closedPants.image_of_continuousOn hφ.1).isClosed
  have hover : ∃ C ∈ Planar.circles 2 Planar.pantsHoles, φ '' C = c := by
    obtain ⟨y, hy⟩ := hcne
    obtain ⟨z, hz, rfl⟩ := hclK (hcP hy)
    rcases GenusZero.mem_pants_iff.1 hz with hz' | ⟨C, hC, hzC⟩
    · exact absurd hy ((mem_region.1 (subset_region (hφP ▸ hφ.2.2.1)
        (hφP ▸ mem_image_of_mem φ hz'))).2 c hc)
    · exact ⟨C, hC, hcirc C hC z hzC (hUeq ▸ Or.inr hy)⟩
  refine ⟨?_, hover, fun C hC hCc => ?_⟩
  · by_contra! hall
    have himg : φ '' K = U := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨z, hz, rfl⟩
        rw [hUeq]
        rcases GenusZero.mem_pants_iff.1 hz with hz' | ⟨C, hC, hzC⟩
        · exact Or.inl (hφP ▸ mem_image_of_mem φ hz')
        · exact Or.inr (hall C hC ▸ mem_image_of_mem φ hzC)
      · rcases hUeq.subset hx with h | h
        · exact hclK (subset_closure h)
        · exact hclK (hcP h)
    have : CompactSpace ↥U :=
      isCompact_iff_compactSpace.1 (himg ▸ isCompact_closedPants.image_of_continuousOn hφ.1)
    exact one_ne_zero hT.eq_zero_of_compactSpace
  · -- a circle alone over the curve would be a boundary circle of the piece
    by_contra! halone
    have hz_iff : ∀ z ∈ K, φ z ∈ U → z ∈ Planar.openHoledDisc 2 Planar.pantsHoles ∨ z ∈ C := by
      intro z hz hzU
      rcases GenusZero.mem_pants_iff.1 hz with hz' | ⟨C', hC', hzC'⟩
      · exact Or.inl hz'
      · by_cases he : C' = C
        · exact Or.inr (he ▸ hzC')
        · exact absurd (hcirc C' hC' z hzC' hzU) (halone C' hC' he)
    have hoff : ∀ z ∈ Planar.openHoledDisc 2 Planar.pantsHoles, φ z ∉ c := fun z hz =>
      (mem_region.1 (subset_region (hφP ▸ hφ.2.2.1) (hφP ▸ mem_image_of_mem φ hz))).2 c hc
    let f : ↥K → S := K.domRestrict φ
    have hfc : Continuous f := continuousOn_iff_continuous_domRestrict.1 hφ.1
    have hg : Topology.IsClosedEmbedding (U.restrictPreimage f) := by
      refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        hfc.restrictPreimage ?_ (hfc.isClosedMap.restrictPreimage U)
      rintro ⟨⟨a, ha⟩, haU⟩ ⟨⟨b, hb⟩, hbU⟩ e
      have e' : φ a = φ b := congrArg Subtype.val e
      have hab : a = b := by
        rcases hz_iff a ha haU with ha' | ha' <;> rcases hz_iff b hb hbU with hb' | hb'
        · exact hφ.2.1 ha' hb' e'
        · exact absurd (hCc ▸ mem_image_of_mem φ hb') (e' ▸ hoff a ha')
        · exact absurd (hCc ▸ mem_image_of_mem φ ha') (e'.symm ▸ hoff b hb')
        · exact (hφ.2.2.2.2.1 C hC).1 ha' hb' e'
      subst hab
      rfl
    have hsurj : Surjective (U.restrictPreimage f) := by
      rintro ⟨x, hx⟩
      obtain ⟨z, hz, rfl⟩ := hclK ((hUeq.subset hx).elim (fun h => subset_closure h) fun h => hcP h)
      exact ⟨⟨⟨z, hz⟩, hx⟩, rfl⟩
    obtain ⟨z, hz⟩ : C.Nonempty := by
      rcases GenusZero.mem_pantsCircles.1 hC with rfl | rfl | rfl <;>
        exact NormedSpace.sphere_nonempty.2 (by norm_num)
    have hzK : z ∈ K := GenusZero.mem_pants_iff.2 (Or.inr ⟨C, hC, hz⟩)
    have hzU : φ z ∈ U := hUeq ▸ Or.inr (hCc ▸ mem_image_of_mem φ hz)
    have hzo : z ∉ Planar.openHoledDisc 2 Planar.pantsHoles := fun h =>
      hoff z h (hCc ▸ mem_image_of_mem φ hz)
    refine hzo ((isPlanarAt_pants_iff
      (⟨z, PantsModel.carrier_eq.symm ▸ hzK⟩ : PantsModel.Pants)).1 ?_)
    rw [← isPlanarAt_homeomorph_iff (Homeomorph.setCongr PantsModel.carrier_eq)]
    show IsPlanarAt (⟨z, hzK⟩ : ↥K)
    rw [show (⟨z, hzK⟩ : ↥K) = Subtype.val (⟨⟨z, hzK⟩, hzU⟩ : f ⁻¹' U) from rfl,
      isPlanarAt_iff_of_isOpenEmbedding
        (hU.preimage hfc).isOpenEmbedding_subtypeVal,
      ← isPlanarAt_homeomorph_iff (hg.isEmbedding.toHomeomorphOfSurjective hsurj)]
    exact (isPlanarAt_iff_of_isOpenEmbedding hU.isOpenEmbedding_subtypeVal).1
      (isPlanarAt_of_notMem_boundary X (disjoint_left.1 hUb hzU))

/-- Two circles of the pair of pants over a curve are those of the holes, unless the outer one is over
it. -/
theorem image_holeCircle_eq {Y : Type*} {c : Set Y} {φ : ℂ → Y}
    (h : (∃ C ∈ Planar.circles 2 Planar.pantsHoles, φ '' C = c) ∧
      ∀ C ∈ Planar.circles 2 Planar.pantsHoles, φ '' C = c →
        ∃ C' ∈ Planar.circles 2 Planar.pantsHoles, C' ≠ C ∧ φ '' C' = c)
    (hout : φ '' sphere 0 2 ≠ c) {a : ℂ} (ha : a ∈ Planar.pantsHoles) :
    φ '' Planar.holeCircle a = c := by
  obtain ⟨⟨D, hD, hDc⟩, htwo⟩ := h
  obtain ⟨D', hD', hne, hD'c⟩ := htwo D hD hDc
  have hboth : ∀ B ∈ Planar.circles 2 Planar.pantsHoles, B ≠ sphere 0 2 → φ '' B = c := by
    intro B hB hB0
    have hD0 : D ≠ sphere 0 2 := fun e => hout (e ▸ hDc)
    have hD'0 : D' ≠ sphere 0 2 := fun e => hout (e ▸ hD'c)
    rcases GenusZero.mem_pantsCircles.1 hB with rfl | rfl | rfl <;>
      rcases GenusZero.mem_pantsCircles.1 hD with rfl | rfl | rfl <;>
      rcases GenusZero.mem_pantsCircles.1 hD' with rfl | rfl | rfl <;>
      first
        | exact absurd rfl hB0
        | exact absurd rfl hD0
        | exact absurd rfl hD'0
        | exact absurd rfl hne
        | assumption
  refine hboth _ (mem_insert_of_mem _ ⟨a, ha, rfl⟩) fun e => ?_
  have h2 := congrArg (fun B : Set ℂ => a + (1 / 2 : ℂ) ∈ B) e
  simp [Planar.holeCircle, Planar.pantsHoles] at h2 ha
  rcases ha with rfl | rfl <;> norm_num at h2

/-- In a piece of type `(1, 1)` of a standard marking some standard chart has both holes over the
curve. -/
theorem exists_isStandardChart_of_oneHoled (hU : M.IsAdapted U)
    (hT : IsOfType ↥U 1 0 1) (hM : M.IsStandard) :
    ∃ c φ, inner M U = {c} ∧ M.IsStandardChart φ ∧
      φ '' Planar.openHoledDisc 2 Planar.pantsHoles ⊆ U ∧
      ∀ a ∈ Planar.pantsHoles, φ '' Planar.holeCircle a = c := by
  obtain ⟨c, s, t, hc, h, -, heq⟩ := exists_areOpposite_of_oneHoled hU hT
  obtain ⟨y, hy⟩ := (isConnected_of_isCutComponent s.1.2).nonempty
  obtain ⟨φ₀, hφ₀, hy₀⟩ := hM y (subset_region s.1.2 hy)
  have hP : φ₀ '' Planar.openHoledDisc 2 Planar.pantsHoles = s.1.1 :=
    (eq_connectedComponentIn_of_mem hφ₀.1.2.2.1 hy₀).trans
      (eq_connectedComponentIn_of_mem s.1.2 hy).symm
  have hcP : c ⊆ closure s.1.1 := h.left ▸ sideCurve_subset_closure s
  have key := fun {φ : ℂ → S} (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2
      Planar.pantsHoles φ) hφP => exists_circle_over M.pairwise_disjoint (isOpen_of_isAdapted hU)
        (disjoint_left.2 fun x hx => notMem_boundary_of_isAdapted hU hx) hT heq h.mem
        (M.isSimpleClosedCurve c h.mem).isConnected.nonempty hcP hφ hφP
  obtain ⟨C, hC, hCc⟩ := (key hφ₀.1 hP).1
  obtain ⟨φ, hφ, hφP, hout⟩ := GenusZero.exists_standardChart_outer hφ₀ hC
  rw [hP] at hφP
  exact ⟨c, φ, hc, hφ, hφP.trans_subset (heq ▸ subset_union_left), fun a ha =>
    image_holeCircle_eq (key hφ.1 hφP).2 (hout.symm ▸ hCc) ha⟩

end BordismPresentation.Markings
