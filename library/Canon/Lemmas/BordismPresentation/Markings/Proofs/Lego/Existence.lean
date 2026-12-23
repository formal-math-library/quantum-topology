/-
Standard markings exist on every surface of negative Euler characteristic.
-/
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Exists
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CompletionPieces
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CutPants
import Canon.Lemmas.BordismPresentation.Markings.SmallSurfaces
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Surface.InteriorType

/-!
# Existence of standard markings

A surface of type `(g, n, 0)` with `2 g + n ≥ 3` is cut into pairs of pants.  With a point
chosen on each curve the pairs of pants have charts which send their lowest points to these and
to the marked points, and the images of the standard seams complete a standard marking.

## Main results

* `BordismPresentation.Markings.exists_isStandard`
-/

noncomputable section

open Set Topology Metric Function Surface
open scoped Manifold ContDiff

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

omit [IsManifold I ∞ S] in
/-- Disjoint circles which fill the boundary are the boundary circles. -/
theorem isBoundaryCircle_of_cover [T2Space S] {m : ℕ} {δ : Fin m → Circle → S}
    (hδ : ∀ i, Continuous (δ i)) (hd : Pairwise fun i j => Disjoint (range (δ i)) (range (δ j)))
    (hcov : I.boundary S = ⋃ i, range (δ i)) (i : Fin m) :
    IsBoundaryCircle I (range (δ i)) := by
  have hm : δ i 1 ∈ I.boundary S := hcov ▸ mem_iUnion.2 ⟨i, mem_range_self 1⟩
  refine ⟨δ i 1, hm, Subset.antisymm ((isPreconnected_range (hδ i)).subset_connectedComponentIn
    (mem_range_self 1) fun x hx => hcov ▸ mem_iUnion.2 ⟨i, hx⟩) fun x hx => ?_⟩
  by_contra hxi
  have hcl : ∀ j, IsClosed (range (δ j)) := fun j => (isCompact_range (hδ j)).isClosed
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := I.boundary S) (x := δ i 1)) (range (δ i))
    (⋃ j ∈ ({i}ᶜ : Set (Fin m)), range (δ j)) (hcl i)
    ((Set.toFinite _).isClosed_biUnion fun j _ => hcl j)
    (fun z hz => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.subset (connectedComponentIn_subset _ _ hz))
      by_cases h : j = i
      exacts [Or.inl (h ▸ hj), Or.inr (mem_biUnion h hj)])
    ⟨δ i 1, mem_connectedComponentIn hm, mem_range_self 1⟩
    ⟨x, hx, by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.subset (connectedComponentIn_subset _ _ hx))
      exact mem_biUnion (fun h : j = i => hxi (h ▸ hj)) hj⟩
  obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy'
  exact disjoint_left.1 (hd hj) hyj hy

/-- **Existence of standard markings.**  A surface of type `(g, n, 0)` of negative Euler
characteristic has a standard marking. -/
theorem exists_isStandard (X : ESurface I S) {g n : ℕ} (hS : IsOfType S g n 0)
    (hgn : 2 < 2 * g + n) : ∃ M : Marking X, M.IsStandard := by
  classical
  have := X.t2Space
  have := X.compactSpace
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ X.finrank_eq_two
  -- the surface is its own model
  obtain ⟨D, P₀, -, -, -, -, ⟨e⟩⟩ := id hS
  let K := ↥((⋃ j, D j '' ball 0 1) ∪ (P₀ : Set (standard g)))ᶜ
  have : CompactSpace K := e.compactSpace
  have hK : IsOfType K g n 0 := hS.of_homeomorph e
  obtain ⟨δ, hδ, hδi, hδb, hδd, hδall⟩ := exists_boundary_circles hK
  have hpl : ∀ x : K, IsPlanarAt x ↔ e.symm x ∉ I.boundary S := fun x => by
    rw [boundary_eq_setOf_not_isPlanarAt I X.finrank_eq_two, mem_ofPred_eq, not_not,
      isPlanarAt_homeomorph_iff]
  have hint : region I (∅ : Set (Set S)) = I.interior S := by
    simp [region, ModelWithCorners.compl_boundary]
  have himg : e.symm '' {x | IsPlanarAt x} = region I (∅ : Set (Set S)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_region.2 ⟨(hpl x).1 hx, fun _ h => h.elim⟩
    · intro hy
      exact ⟨e y, (hpl _).2 (by rw [e.symm_apply_apply]; exact (mem_region.1 hy).1),
        e.symm_apply_apply y⟩
  have hsd : Pairwise fun i j =>
      Disjoint (range (e.symm ∘ δ i)) (range (e.symm ∘ δ j)) := fun i j hij => by
    simp only [range_comp]
    exact (disjoint_image_iff e.symm.injective).2 (hδd hij)
  have hcov : I.boundary S = ⋃ i, range (e.symm ∘ δ i) := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, z, hz⟩ := hδall (e y) fun h => (hpl _).1 h (by rwa [e.symm_apply_apply])
      exact mem_iUnion.2 ⟨i, z, by rw [comp_apply, ← hz, e.symm_apply_apply]⟩
    · simp only [mem_iUnion, mem_range, comp_apply]
      rintro ⟨i, z, rfl⟩
      exact not_not.1 fun h => hδb i z ((hpl _).2 h)
  let T : CutModel I (∅ : Set (Set S)) (region I (∅ : Set (Set S))) K :=
    { genus := g
      holes := n
      rim := δ
      toFun := e.symm
      isOfType := hK
      continuous_rim := hδ
      injective_rim := hδi
      disjoint_rim := hδd
      not_isPlanarAt_rim := hδb
      exists_rim := hδall
      continuous := e.symm.continuous
      injOn := e.symm.injective.injOn
      image_eq := himg
      range_eq := by
        rw [e.symm.surjective.range_eq, hint, (I.dense_interior (M := S)).closure_eq]
      injective_side := fun i => e.symm.injective.comp (hδi i)
      side_mem := fun i => Or.inr (isBoundaryCircle_of_cover
        (fun j => e.symm.continuous.comp (hδ j)) hsd hcov i)
      isOpen_union := fun i j hij h =>
        (disjoint_left.1 (hsd hij) (mem_range_self 1) (h.subset (mem_range_self 1))).elim }
  obtain ⟨P⟩ := nonempty_pantsCutting hK hgn
  have hW : IsCutComponent I (∅ : Set (Set S)) (region I (∅ : Set (Set S))) := by
    rw [hint]
    exact isCutComponent_interior (isConnected_iff_connectedSpace.2
      (hS.interior (I := I) X.finrank_eq_two).connectedSpace)
  have hWo : IsOpen (region I (∅ : Set (Set S))) :=
    isOpen_region_of_finite finite_empty fun _ h => h.elim
  -- the curves, one point on each, and the pieces
  set C := (fun d => T.toFun '' d) '' P.curves with hC
  have hCd : C.Pairwise Disjoint := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hne
    exact (disjoint_image_iff e.symm.injective).2
      (P.pairwise_disjoint hc hd fun h => hne (h ▸ rfl))
  have hCb : ∀ c ∈ C, Disjoint c (I.boundary S) := by
    rintro _ ⟨c, hc, rfl⟩
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (hpl x).1 (P.isPlanarAt c hc x hx)
  have hCc : ∀ c ∈ C, IsSimpleClosedCurve c := by
    rintro _ ⟨c, hc, rfl⟩
    exact T.isSimpleClosedCurve_image (P.isSimpleClosedCurve c hc) (P.isPlanarAt c hc)
  have hne : ∀ c : C, ∃ p, p ∈ (c : Set S) := fun c => (hCc c c.2).isConnected.nonempty
  choose p hp using hne
  have hpts : range p ⊆ ⋃₀ C := by
    rintro _ ⟨c, rfl⟩
    exact ⟨c, c.2, hp c⟩
  set V := range p ∪ X.markedPoints with hV
  have hVmeet : ∀ d, d ∈ C ∨ IsBoundaryCircle I d → (d ∩ V).Nonempty := by
    rintro d (hd | ⟨x, hx, rfl⟩)
    · exact ⟨p ⟨d, hd⟩, hp ⟨d, hd⟩, Or.inl (mem_range_self _)⟩
    · obtain ⟨q, ⟨hq, hqx⟩, -⟩ := X.existsUnique_markedPoint x hx
      exact ⟨q, hqx, Or.inr hq⟩
  have hVout : ∀ x ∈ V, x ∉ region I C := by
    rintro x (hx | hx) h
    · obtain ⟨c, hc, hxc⟩ := hpts hx
      exact (mem_region.1 h).2 c hc hxc
    · exact (mem_region.1 h).1 (X.markedPoints_subset hx)
  have hQ : region I C = ⋃₀ (T.pantsImage '' P.maps) := by
    ext y
    constructor
    · intro hy
      obtain ⟨ψ, hψ, hyψ⟩ := T.exists_pantsImage P
        (mem_region.2 ⟨(mem_region.1 hy).1, fun _ h => h.elim⟩) fun h => by
          obtain ⟨d, hd, hyd⟩ := mem_iUnion₂.1 h
          exact (mem_region.1 hy).2 _ (mem_image_of_mem _ hd) hyd
      exact ⟨_, mem_image_of_mem _ hψ, hyψ⟩
    · rintro ⟨_, ⟨ψ, hψ, rfl⟩, hy⟩
      obtain ⟨h1, h2⟩ := T.pantsImage_subset P hψ hy
      refine mem_region.2 ⟨(mem_region.1 h1).1, ?_⟩
      rintro _ ⟨d, hd, rfl⟩ hyd
      exact h2 (mem_biUnion hd hyd)
  have hpieces : ∀ ψ ∈ P.maps, IsCutComponent I C (T.pantsImage ψ) := by
    intro ψ hψ
    refine isCutComponent_of_cover ?_ ?_ ?_ hQ (mem_image_of_mem _ hψ)
    · rintro _ ⟨χ, hχ, rfl⟩
      exact T.isOpen_pantsImage P hχ hW hWo
    · rintro _ ⟨χ, hχ, rfl⟩
      exact T.isConnected_pantsImage P hχ
    · rintro _ ⟨χ, hχ, rfl⟩ _ ⟨χ', hχ', rfl⟩ hne
      exact disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h =>
        hne (congrArg T.pantsImage (T.eq_of_pantsImage P hχ hχ' h)))
  choose φ hφ hφP using fun ψ (hψ : ψ ∈ P.maps) => T.exists_pieceChart P hψ X hW hWo
    (empty_subset C) (fun d hd => mem_image_of_mem _ hd) (hpieces ψ hψ) hVmeet
  -- the seams
  set G : Set (Set S) := ⋃ (ψ) (h : ψ ∈ P.maps), (fun s => φ ψ h '' s) '' Planar.standardSeams
  have hseam : ∀ ψ (h : ψ ∈ P.maps), seamsIn G (T.pantsImage ψ) =
      (fun s => φ ψ h '' s) '' Planar.standardSeams := by
    intro ψ h
    refine Subset.antisymm ?_ ?_
    · rintro A ⟨hA, x, hxA, hxP⟩
      obtain ⟨χ, hχ, s, hs, rfl⟩ := mem_iUnion₂.1 hA
      suffices he : χ = ψ by
        subst he
        exact mem_image_of_mem _ hs
      rcases (chart_seam (hφ χ hχ) (hφP χ hχ) Planar.isPantsSeams_standardSeams hs).1 hxA with
        hxQ | hxV
      · exact T.eq_of_pantsImage P hχ h ⟨x, hxQ, hxP⟩
      · exact absurd (subset_region (hpieces ψ h) hxP) (hVout x hxV)
    · rintro A ⟨s, hs, rfl⟩
      exact ⟨mem_iUnion₂.2 ⟨ψ, h, mem_image_of_mem _ hs⟩,
        (chart_seam (hφ ψ h) (hφP ψ h) Planar.isPantsSeams_standardSeams hs).2.2⟩
  have hchart : ∀ x ∈ region I C, ∃ (ψ : ℂ → K) (h : ψ ∈ P.maps),
      x ∈ φ ψ h '' Planar.openHoledDisc 2 Planar.pantsHoles := by
    intro x hx
    obtain ⟨_, ⟨ψ, hψ, rfl⟩, hxψ⟩ := hQ.subset hx
    exact ⟨ψ, hψ, (hφP ψ hψ).symm ▸ hxψ⟩
  refine ⟨{
    curves := C
    points := range p
    seams := G
    finite_curves := P.finite_curves.image _
    isSimpleClosedCurve := hCc
    pairwise_disjoint := hCd
    disjoint_boundary := hCb
    points_subset := hpts
    existsUnique_point := fun c hc => ⟨p ⟨c, hc⟩, ⟨mem_range_self _, hp ⟨c, hc⟩⟩, ?_⟩
    exists_pants := fun x hx => ?_
    seam_meets := fun A hA => ?_ }, fun x hx => ?_⟩
  · rintro _ ⟨⟨d, rfl⟩, hd⟩
    exact congrArg p (Subtype.ext (hCd.eq d.2 hc (not_disjoint_iff.2 ⟨_, hp d, hd⟩)))
  · obtain ⟨ψ, h, hxψ⟩ := hchart x hx
    exact ⟨φ ψ h, _, hφ ψ h, hxψ, Planar.isPantsSeams_standardSeams,
      by rw [hφP ψ h]; exact hseam ψ h⟩
  · obtain ⟨ψ, h, s, hs, rfl⟩ := mem_iUnion₂.1 hA
    obtain ⟨y, hy, hyP⟩ :=
      (chart_seam (hφ ψ h) (hφP ψ h) Planar.isPantsSeams_standardSeams hs).2.2
    exact ⟨y, hy, subset_region (hpieces ψ h) hyP⟩
  · obtain ⟨ψ, h, hxψ⟩ := hchart x hx
    exact ⟨φ ψ h, ⟨hφ ψ h, by rw [hφP ψ h]; exact hseam ψ h⟩, hxψ⟩

end BordismPresentation.Markings
