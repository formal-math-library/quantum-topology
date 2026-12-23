/-
The image of a marking under a homeomorphism of a surface fixing the boundary.
-/
import Canon.Surface.Marking
import Canon.Surface.Homeotopy
import Canon.Lemmas.Surface.PreservesOrientation

/-!
# Images of markings

An orientation-preserving homeomorphism of an e-surface that fixes the boundary pointwise carries
charts of pairs of pants to charts, so markings to markings and standard ones to standard ones.
No move and no graph enters here.

## Main results

* `BordismPresentation.imageMarking h M`: the image marking, with
  `BordismPresentation.isImage_imageMarking`.
* `BordismPresentation.isStandard_imageMarking`: standard markings go to standard ones.
-/

open scoped Manifold ContDiff Topology
open Metric Set Module Surface

noncomputable section

namespace BordismPresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- An orientation-preserving homeomorphism may be put after an orientation-preserving map of
the plane whose value is an interior point, on a surface with or without boundary. -/
theorem PreservesOrientationAt.comp_homeomorph_interior {S' : Type*} [TopologicalSpace S']
    [ChartedSpace H S'] [IsManifold I ∞ S'] {o : Manifold.Orientation I S}
    {o' : Manifold.Orientation I S'} {φ : ℂ → S} {z : ℂ} {h : S ≃ₜ S'}
    (hφ : PreservesOrientationAt o φ z) (hc : ContinuousAt φ z) (hz : I.IsInteriorPoint (φ z))
    (hh : o.HomeomorphPreserves o' h) : PreservesOrientationAt o' (h ∘ φ) z := by
  obtain ⟨A₀, hA₀, hd⟩ := hφ
  obtain ⟨A, U, G, hA, hU, hG, hv⟩ :=
    Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.1 hh (φ z) hz
  refine ⟨A₀.trans A, ?_, ?_⟩
  · refine Eq.trans ?_ hA
    rw [← hA₀]
    exact Manifold.Orientation.PreservesAt.reindex_map_trans A₀ A
      (Complex.finrank_real_complex.symm.trans A₀.finrank_eq) A.finrank_eq
      (Complex.finrank_real_complex.symm.trans (A₀.trans A).finrank_eq) Complex.orientation
  · set p : E := extChartAt I (φ z) (φ z)
    set q : E := extChartAt I (h (φ z)) (h (φ z)) with hq
    let A₁ : ℂ ≃ₗ[ℝ] E := A₀
    let A₂ : E ≃ₗ[ℝ] E := A
    let C : E →L[ℝ] ℂ := LinearMap.toContinuousLinearMap ((A₁.trans A₂).symm : E →ₗ[ℝ] ℂ)
    let k : ℂ → ℂ := fun u =>
      C (extChartAt I (h (φ z)) (h ((extChartAt I (φ z)).symm (A₁ u))))
    change IsOrientationPreservingAt (fun w => C (extChartAt I (h (φ z)) (h (φ w)))) z
    have hA₁ : Continuous A₁ := A₁.toContinuousLinearEquiv.continuous
    have hgz : A₁ (A₁.symm p) = p := A₁.apply_symm_apply p
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (hA₁.continuousAt.preimage_mem_nhds (x := A₁.symm p) (by rwa [hgz]))
    have hH : ContinuousOn (fun x : ℝ × ℂ => C (G (A₁ x.2, x.1) - q))
        (Icc (0 : ℝ) 1 ×ˢ ball (A₁.symm p) δ) :=
      C.continuous.comp_continuousOn ((hG.comp
        ((hA₁.comp continuous_snd).prodMk continuous_fst).continuousOn
          fun x hx => ⟨hball hx.2, hx.1⟩).sub continuousOn_const)
    have hk0 : ∀ u ∈ ball (A₁.symm p) δ, k u = C (G (A₁ u, 0)) := fun u hu => by
      rw [(hv _ (hball hu)).1]
    have hkp : k (A₁.symm p) = C q := by
      simp only [k, hgz, p, (extChartAt I (φ z)).left_inv (mem_extChartAt_source (φ z)), hq]
    have hkc : ContinuousAt k (A₁.symm p) := by
      have h1 : ContinuousOn (fun u : ℂ => C (G (A₁ u, 0) - q) + C q) (ball (A₁.symm p) δ) :=
        (hH.comp (continuous_const.prodMk continuous_id).continuousOn
          fun u hu => ⟨left_mem_Icc.2 zero_le_one, hu⟩).add continuousOn_const
      refine (h1.continuousAt (ball_mem_nhds _ hδ)).congr ?_
      filter_upwards [ball_mem_nhds _ hδ] with u hu
      rw [hk0 u hu, ← map_add, sub_add_cancel]
    have hk : IsOrientationPreservingAt k (A₁.symm p) := by
      refine isOrientationPreservingAt_of_homotopy hkc hδ
        (fun t u => C (G (A₁ u, t) - q)) (hH.mono (prod_mono Subset.rfl sdiff_subset))
        (fun u hu => by rw [hk0 u hu.1, hkp, map_sub]) (fun u hu => ?_)
        fun t ht u hu h0 => hu.2 ?_
      · have e : G (A₁ u, 1) - q = A₂ (A₁ u - p) := (hv _ (hball hu.1)).2.1
        rw [e]
        refine (A₁.trans A₂).injective ?_
        refine ((A₁.trans A₂).apply_symm_apply _).trans ?_
        simp [hgz]
      · have e : G (A₁ u, t) = q := sub_eq_zero.1 ((A₁.trans A₂).symm.map_eq_zero_iff.1 h0)
        exact A₁.injective (((hv _ (hball hu.1)).2.2 t ht).1 e |>.trans hgz.symm)
    refine (IsOrientationPreservingAt.comp
      (g := fun w => A₁.symm (extChartAt I (φ z) (φ w))) hk hd).congr ?_
    filter_upwards [hc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (φ z))] with w hw
    simp only [Function.comp_apply, k, A₁.apply_symm_apply,
      (extChartAt I (φ z)).left_inv hw]

variable {X : ESurface I S}

/-- A member of the homeomorphism group of the surface fixes every boundary point. -/
theorem apply_of_mem_boundary (h : homeoGroup X.orientation (∅ : Set S)) {x : S}
    (hx : x ∈ I.boundary S) : (h : S ≃ₜ S) x = x :=
  h.2.2.1 x hx

/-- A member of the homeomorphism group carries a part of the boundary to itself. -/
theorem image_eq_of_subset_boundary (h : homeoGroup X.orientation (∅ : Set S)) {A : Set S}
    (hA : A ⊆ I.boundary S) : (h : S ≃ₜ S) '' A = A := by
  conv_rhs => rw [← image_id A]
  exact image_congr fun x hx => apply_of_mem_boundary h (hA hx)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A boundary circle lies in the boundary. -/
theorem subset_boundary_of_isBoundaryCircle {d : Set S} (hd : IsBoundaryCircle I d) :
    d ⊆ I.boundary S := by
  obtain ⟨x, -, rfl⟩ := hd
  exact connectedComponentIn_subset _ _

/-- The part of the surface off the boundary and the image curves is the image of the part off
the boundary and the curves. -/
theorem image_compl_cut (h : homeoGroup X.orientation (∅ : Set S)) (D : Set (Set S)) :
    (h : S ≃ₜ S) '' (I.boundary S ∪ ⋃₀ D)ᶜ =
      (I.boundary S ∪ ⋃₀ ((fun c => (h : S ≃ₜ S) '' c) '' D))ᶜ := by
  rw [(h : S ≃ₜ S).image_compl, image_union, image_eq_of_subset_boundary h Subset.rfl,
    image_sUnion]

/-- Images of pieces are pieces of the image curves. -/
theorem isCutComponent_image (h : homeoGroup X.orientation (∅ : Set S)) {D : Set (Set S)}
    {U : Set S} (hU : IsCutComponent I D U) :
    IsCutComponent I ((fun c => (h : S ≃ₜ S) '' c) '' D) ((h : S ≃ₜ S) '' U) := by
  obtain ⟨x, hx, rfl⟩ := hU
  exact ⟨(h : S ≃ₜ S) x, image_compl_cut h D ▸ mem_image_of_mem _ hx,
    by rw [(h : S ≃ₜ S).image_connectedComponentIn hx, image_compl_cut h D]⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A point of a piece is an interior point. -/
theorem isInteriorPoint_of_isCutComponent {D : Set (Set S)} {U : Set S}
    (hU : IsCutComponent I D U) {y : S} (hy : y ∈ U) : I.IsInteriorPoint y := by
  obtain ⟨x, -, rfl⟩ := hU
  have h1 : y ∉ I.boundary S := fun hb => connectedComponentIn_subset _ _ hy (Or.inl hb)
  by_contra hb
  exact h1 ((I.isBoundaryPoint_iff_not_isInteriorPoint _).2 hb)

omit [FiniteDimensional ℝ E] in
/-- The open holed disc is open. -/
theorem isOpen_openHoledDisc (R : ℝ) (a : Finset ℂ) : IsOpen (Planar.openHoledDisc R a) :=
  isOpen_ball.sdiff (isClosed_biUnion_finset fun _ _ => isClosed_closedBall)

omit [FiniteDimensional ℝ E] in
/-- The open holed disc lies in the closed one. -/
theorem openHoledDisc_subset (R : ℝ) (a : Finset ℂ) :
    Planar.openHoledDisc R a ⊆ Planar.holedDisc R a := by
  refine fun z hz => ⟨ball_subset_closedBall hz.1, fun hz' => hz.2 ?_⟩
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz'
  exact mem_iUnion₂.2 ⟨w, hw, ball_subset_closedBall hzw⟩

/-- A chart of a piece followed by a homeomorphism fixing the boundary is a chart of the image
piece. -/
theorem isPieceChart_comp (h : homeoGroup X.orientation (∅ : Set S)) {D : Set (Set S)}
    {V : Set S} {R : ℝ} {a : Finset ℂ} {φ : ℂ → S} (hφ : IsPieceChart X D V R a φ) :
    IsPieceChart X ((fun c => (h : S ≃ₜ S) '' c) '' D) ((h : S ≃ₜ S) '' V) R a
      ((h : S ≃ₜ S) ∘ φ) := by
  obtain ⟨hc, hi, hcomp, ho, hcirc, hv⟩ := hφ
  refine ⟨(h : S ≃ₜ S).continuous.comp_continuousOn hc,
    (h : S ≃ₜ S).injective.comp_injOn hi, ?_, fun z hz => ?_, fun C hC => ?_,
    fun z hz => mem_image_of_mem _ (hv hz)⟩
  · rw [image_comp]
    exact isCutComponent_image h hcomp
  · refine PreservesOrientationAt.comp_homeomorph_interior (ho z hz) ?_
      (isInteriorPoint_of_isCutComponent hcomp (mem_image_of_mem _ hz)) h.2.1
    exact hc.continuousAt (Filter.mem_of_superset ((isOpen_openHoledDisc R a).mem_nhds hz)
      (openHoledDisc_subset R a))
  · obtain ⟨hCi, hCD⟩ := hcirc C hC
    refine ⟨(h : S ≃ₜ S).injective.comp_injOn hCi, ?_⟩
    rw [image_comp]
    rcases hCD with hCD | hCD
    · exact Or.inl (mem_image_of_mem _ hCD)
    · right
      rwa [image_eq_of_subset_boundary h (subset_boundary_of_isBoundaryCircle hCD)]

omit [FiniteDimensional ℝ E] in
/-- The image seams meeting an image set are the images of the seams meeting the set. -/
theorem seamsIn_image (h : S ≃ₜ S) (G : Set (Set S)) (U : Set S) :
    seamsIn ((fun A => h '' A) '' G) (h '' U) = (fun A => h '' A) '' seamsIn G U := by
  ext A
  constructor
  · rintro ⟨⟨B, hB, rfl⟩, hne⟩
    rw [← image_inter h.injective, image_nonempty] at hne
    exact ⟨B, ⟨hB, hne⟩, rfl⟩
  · rintro ⟨B, ⟨hB, hne⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hB, ?_⟩
    rw [← image_inter h.injective, image_nonempty]
    exact hne

/-- The marked points are fixed, so images of distinguished points are distinguished points. -/
theorem image_points_union (h : homeoGroup X.orientation (∅ : Set S)) (P : Set S) :
    (h : S ≃ₜ S) '' (P ∪ X.markedPoints) = (h : S ≃ₜ S) '' P ∪ X.markedPoints := by
  rw [image_union, image_eq_of_subset_boundary h X.markedPoints_subset]

/-- The image of a marking under a homeomorphism fixing the boundary. -/
def imageMarking (h : homeoGroup X.orientation (∅ : Set S)) (M : Marking X) : Marking X where
  curves := (fun c => (h : S ≃ₜ S) '' c) '' M.curves
  points := (h : S ≃ₜ S) '' M.points
  seams := (fun A => (h : S ≃ₜ S) '' A) '' M.seams
  finite_curves := M.finite_curves.image _
  isSimpleClosedCurve := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨γ, hγ, hr⟩ := M.isSimpleClosedCurve c hc
    exact ⟨(h : S ≃ₜ S) ∘ γ, (h : S ≃ₜ S).isEmbedding.comp hγ, by rw [range_comp, hr]⟩
  pairwise_disjoint := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ hne
    exact (disjoint_image_iff (h : S ≃ₜ S).injective).2
      (M.pairwise_disjoint hc hc' fun e => hne (by rw [e]))
  disjoint_boundary := by
    rintro _ ⟨c, hc, rfl⟩
    rw [← image_eq_of_subset_boundary h (Subset.rfl : I.boundary S ⊆ _)]
    exact (disjoint_image_iff (h : S ≃ₜ S).injective).2 (M.disjoint_boundary c hc)
  points_subset := by
    rw [← image_sUnion]
    exact image_mono M.points_subset
  existsUnique_point := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨p, ⟨hp, hpc⟩, hu⟩ := M.existsUnique_point c hc
    refine ⟨(h : S ≃ₜ S) p, ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hpc⟩, ?_⟩
    rintro _ ⟨⟨q, hq, rfl⟩, hqc⟩
    exact congrArg _ (hu q ⟨hq, (h : S ≃ₜ S).injective.mem_set_image.1 hqc⟩)
  exists_pants := by
    intro x hx
    rw [← image_compl_cut] at hx
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨φ, T, hφ, hxφ, hT, hs⟩ := M.exists_pants x hx
    refine ⟨(h : S ≃ₜ S) ∘ φ, T, image_points_union h M.points ▸ isPieceChart_comp h hφ, ?_, hT,
      ?_⟩
    · rw [image_comp]
      exact mem_image_of_mem _ hxφ
    · rw [image_comp, seamsIn_image, hs, image_image]
      simp only [image_comp]
  seam_meets := by
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨y, hyA, hy⟩ := M.seam_meets A hA
    exact ⟨(h : S ≃ₜ S) y, mem_image_of_mem _ hyA, image_compl_cut h _ ▸ mem_image_of_mem _ hy⟩

/-- The image marking is the image in the sense of markings. -/
theorem isImage_imageMarking (h : homeoGroup X.orientation (∅ : Set S)) (M : Marking X) :
    Marking.IsImage (h : S ≃ₜ S) M (imageMarking h M) :=
  ⟨rfl, rfl, rfl⟩

/-- A marking which is the image under a homeomorphism is the image marking. -/
theorem eq_imageMarking (h : homeoGroup X.orientation (∅ : Set S)) {M M' : Marking X}
    (hM : Marking.IsImage (h : S ≃ₜ S) M M') : M' = imageMarking h M :=
  Marking.ext hM.1 hM.2.1 hM.2.2

/-- The identity fixes every marking. -/
theorem imageMarking_one (M : Marking X) :
    imageMarking (1 : homeoGroup X.orientation (∅ : Set S)) M = M :=
  (eq_imageMarking 1 (Marking.isImage_one M)).symm

/-- Images compose. -/
theorem imageMarking_mul (h k : homeoGroup X.orientation (∅ : Set S)) (M : Marking X) :
    imageMarking (k * h) M = imageMarking k (imageMarking h M) :=
  (eq_imageMarking (k * h)
    ((isImage_imageMarking h M).trans (isImage_imageMarking k (imageMarking h M)))).symm

/-- A standard chart goes to a standard chart. -/
theorem isStandardChart_comp (h : homeoGroup X.orientation (∅ : Set S)) {M : Marking X}
    {φ : ℂ → S} (hφ : M.IsStandardChart φ) :
    (imageMarking h M).IsStandardChart ((h : S ≃ₜ S) ∘ φ) := by
  refine ⟨image_points_union h M.points ▸ isPieceChart_comp h hφ.1, ?_⟩
  show seamsIn ((fun A => (h : S ≃ₜ S) '' A) '' M.seams) _ = _
  rw [image_comp, seamsIn_image, hφ.2, image_image]
  simp only [image_comp]

/-- The image of a standard marking is standard. -/
theorem isStandard_imageMarking (h : homeoGroup X.orientation (∅ : Set S)) {M : Marking X}
    (hM : M.IsStandard) : (imageMarking h M).IsStandard := by
  intro x hx
  change x ∈ (I.boundary S ∪ ⋃₀ ((fun c => (h : S ≃ₜ S) '' c) '' M.curves))ᶜ at hx
  rw [← image_compl_cut] at hx
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨φ, hφ, hxφ⟩ := hM x hx
  exact ⟨(h : S ≃ₜ S) ∘ φ, isStandardChart_comp h hφ, image_comp _ _ _ ▸ mem_image_of_mem _ hxφ⟩

end BordismPresentation
