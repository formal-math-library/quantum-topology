/-
The pairs of pants into which a piece is cut, with charts taking the lowest points where wanted.
-/
import Canon.Lemmas.BordismPresentation.Markings.Complete.PantsChart
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Cutting
import Canon.Lemmas.BordismPresentation.Markings.Proofs.CutModel
import Canon.Lemmas.Surface.PantsType

/-!
# The pairs of pants in a piece

Let a piece be the image of a compact surface which is cut into pairs of pants.  The images of
these are pieces of type `(0, 0, 3)` bordered by sides, so they have charts which send the lowest
points to given points of the curves and boundary circles beside them.

## Main results

* `BordismPresentation.Markings.CutModel.exists_pieceChart`
-/

noncomputable section

open Set Topology Metric Function Surface
open scoped Manifold ContDiff

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {K : Type}
  [TopologicalSpace K] {C : Set (Set S)} {W : Set S}

namespace CutModel

variable (T : CutModel I C W K)

/-- The boundary circles go outside the piece. -/
theorem apply_notMem (hW : IsCutComponent I C W) {x : K} (hx : ¬ IsPlanarAt x) :
    T.toFun x ∉ W := fun hxW => by
  obtain ⟨e, z, rfl⟩ := T.exists_rim x hx
  have hm : T.toFun (T.rim e z) ∈ range (T.toFun ∘ T.rim e) := mem_range_self z
  have hr := mem_region.1 (subset_region hW hxW)
  rcases T.side_mem e with h | ⟨y, -, h⟩
  · exact hr.2 _ h hm
  · exact hr.1 (connectedComponentIn_subset _ _ (h ▸ hm))

/-- An open set of planar points has open image. -/
theorem isOpen_image [CompactSpace K] [T2Space S] (hW : IsCutComponent I C W) (hWo : IsOpen W)
    {A : Set K} (hA : IsOpen A) (hAp : ∀ x ∈ A, IsPlanarAt x) : IsOpen (T.toFun '' A) := by
  have h : T.toFun '' A = W ∩ (T.toFun '' Aᶜ)ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨T.image_eq.subset (mem_image_of_mem _ (hAp x hx)), ?_⟩
      rintro ⟨x', hx', h⟩
      by_cases hp : IsPlanarAt x'
      · exact hx' (T.injOn hp (hAp x hx) h ▸ hx)
      · exact T.apply_notMem hW hp (h ▸ T.image_eq.subset (mem_image_of_mem _ (hAp x hx)))
    · rintro ⟨hy, hy'⟩
      obtain ⟨x, -, rfl⟩ := T.image_eq.symm.subset hy
      exact mem_image_of_mem _ (not_not.1 fun hx => hy' (mem_image_of_mem _ hx))
  rw [h]
  exact hWo.inter (hA.isClosed_compl.isCompact.image T.continuous).isClosed.isOpen_compl

/-- The image of a circle of planar points is a curve. -/
theorem isSimpleClosedCurve_image [T2Space S] {d : Set K} (hd : IsSimpleClosedCurve d)
    (hdp : ∀ x ∈ d, IsPlanarAt x) : IsSimpleClosedCurve (T.toFun '' d) := by
  obtain ⟨γ, hγ, rfl⟩ := hd
  refine ⟨T.toFun ∘ γ, ((T.continuous.comp hγ.continuous).isClosedEmbedding fun z w h =>
    hγ.injective (T.injOn (hdp _ (mem_range_self z)) (hdp _ (mem_range_self w)) h)).isEmbedding,
    range_comp _ _⟩

variable (P : PantsCutting K) {ψ : ℂ → K} (hψ : ψ ∈ P.maps)

/-- The image of the interior of a pair of pants of a cutting. -/
def pantsImage (ψ : ℂ → K) : Set S :=
  (T.toFun ∘ ψ) '' Planar.openHoledDisc 2 Planar.pantsHoles

include hψ in
/-- The image of a pair of pants is in the piece, off the images of the curves. -/
theorem pantsImage_subset :
    T.pantsImage ψ ⊆ W ∩ (⋃ d ∈ P.curves, T.toFun '' d)ᶜ := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hp, hn⟩ := P.image_subset ψ hψ (mem_image_of_mem ψ hz)
  refine ⟨T.image_eq.subset (mem_image_of_mem _ hp), fun h => ?_⟩
  simp only [mem_iUnion, mem_image] at h
  obtain ⟨d, hd, x, hx, he⟩ := h
  exact hn ⟨d, hd, T.injOn (P.isPlanarAt d hd x hx) hp he ▸ hx⟩

include hψ in
/-- The image of a pair of pants is open. -/
theorem isOpen_pantsImage [CompactSpace K] [T2Space S] (hW : IsCutComponent I C W)
    (hWo : IsOpen W) : IsOpen (T.pantsImage ψ) := by
  rw [pantsImage, image_comp]
  exact T.isOpen_image hW hWo (P.isOpen_image ψ hψ) fun x hx => (P.image_subset ψ hψ hx).1

include hψ in
/-- A point of a circle of a pair of pants is not in its interior's image. -/
theorem apply_circle_notMem (hW : IsCutComponent I C W) {D : Set ℂ}
    (hD : D ∈ Planar.circles 2 Planar.pantsHoles) {z : ℂ} (hz : z ∈ D) :
    T.toFun (ψ z) ∉ T.pantsImage ψ := fun h => by
  obtain ⟨h1, h2⟩ := T.pantsImage_subset P hψ h
  rcases P.circle ψ hψ D hD with hc | hc
  · exact h2 (mem_biUnion hc (mem_image_of_mem _ (mem_image_of_mem ψ hz)))
  · exact T.apply_notMem hW (hc _ (mem_image_of_mem ψ hz)) h1

include hψ in
/-- The images of two pairs of pants which meet are of one. -/
theorem eq_of_pantsImage {ψ' : ℂ → K} (hψ' : ψ' ∈ P.maps)
    (h : (T.pantsImage ψ ∩ T.pantsImage ψ').Nonempty) : ψ = ψ' := by
  obtain ⟨_, ⟨z, hz, rfl⟩, w, hw, he⟩ := h
  refine P.eq_of_inter_nonempty ψ hψ ψ' hψ' ⟨ψ z, mem_image_of_mem ψ hz, ?_⟩
  rw [T.injOn (P.image_subset ψ hψ (mem_image_of_mem ψ hz)).1
    (P.image_subset ψ' hψ' (mem_image_of_mem ψ' hw)).1 he.symm]
  exact mem_image_of_mem ψ' hw

/-- The images of the pairs of pants fill the piece off the images of the curves. -/
theorem exists_pantsImage {y : S} (hy : y ∈ W) (hy' : y ∉ ⋃ d ∈ P.curves, T.toFun '' d) :
    ∃ ψ ∈ P.maps, y ∈ T.pantsImage ψ := by
  obtain ⟨x, hx, rfl⟩ := T.image_eq.symm.subset hy
  obtain ⟨ψ, hψ, hz⟩ := P.cover x hx fun ⟨d, hd, hxd⟩ =>
    hy' (mem_biUnion hd (mem_image_of_mem _ hxd))
  exact ⟨ψ, hψ, by rw [pantsImage, image_comp]; exact mem_image_of_mem _ hz⟩

include hψ in
/-- The image of a pair of pants is connected. -/
theorem isConnected_pantsImage : IsConnected (T.pantsImage ψ) := by
  have h : IsConnected (Planar.openHoledDisc 2 Planar.pantsHoles) := by
    rw [← PantsModel.inner_eq]
    refine ⟨⟨0, ?_⟩, PantsModel.isPreconnected_inner⟩
    rw [PantsModel.inner_eq, Planar.mem_openHoledDisc_pants]
    norm_num
  exact h.image _ (T.continuous.comp_continuousOn
    ((P.continuousOn ψ hψ).mono (openHoledDisc_subset 2 _)))

include hψ in
/-- The interior of a pair of pants has injective image. -/
theorem injOn_pants : InjOn (T.toFun ∘ ψ) (Planar.openHoledDisc 2 Planar.pantsHoles) :=
  fun _ hz _ hw h => P.injOn ψ hψ hz hw (T.injOn
    (P.image_subset ψ hψ (mem_image_of_mem ψ hz)).1
    (P.image_subset ψ hψ (mem_image_of_mem ψ hw)).1 h)

include hψ in
/-- The image of a pair of pants has type `(0, 0, 3)`. -/
theorem isOfType_pantsImage [CompactSpace K] [T2Space S] (hW : IsCutComponent I C W)
    (hWo : IsOpen W) : IsOfType (T.pantsImage ψ) 0 0 3 := by
  set O := Planar.openHoledDisc 2 Planar.pantsHoles with hOdef
  have hO : IsOpen O := by rw [hOdef, ← PantsModel.inner_eq]; exact PantsModel.pants.isOpen_inner
  have hsub : O ⊆ Planar.holedDisc 2 Planar.pantsHoles := openHoledDisc_subset 2 _
  have hK : IsCompact (Planar.holedDisc 2 Planar.pantsHoles) :=
    (isCompact_closedBall (0 : ℂ) 2).diff (isOpen_biUnion fun _ _ => isOpen_ball)
  have hc : ContinuousOn (T.toFun ∘ ψ) (Planar.holedDisc 2 Planar.pantsHoles) :=
    T.continuous.comp_continuousOn (P.continuousOn ψ hψ)
  have hopen : ∀ B : Set ℂ, IsOpen B → B ⊆ O → IsOpen ((T.toFun ∘ ψ) '' B) := by
    intro B hB hBO
    have he : (T.toFun ∘ ψ) '' B = T.pantsImage ψ \
        (T.toFun ∘ ψ) '' (Planar.holedDisc 2 Planar.pantsHoles \ B) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨mem_image_of_mem _ (hBO hz), ?_⟩
        rintro ⟨w, ⟨hw, hwB⟩, h⟩
        by_cases hwO : w ∈ O
        · exact hwB (T.injOn_pants P hψ hwO (hBO hz) h ▸ hz)
        · obtain ⟨k, hk⟩ := exists_side_of_notMem_openPants hw hwO
          refine T.apply_circle_notMem P hψ hW (circles_eq_range_sideModel.symm ▸ mem_range_self k)
            hk ?_
          show (T.toFun ∘ ψ) w ∈ _
          rw [h]
          exact mem_image_of_mem _ (hBO hz)
      · rintro ⟨⟨z, hz, rfl⟩, hy⟩
        exact mem_image_of_mem _ (not_not.1 fun h => hy (mem_image_of_mem _ ⟨hsub hz, h⟩))
    rw [he]
    exact (T.isOpen_pantsImage P hψ hW hWo).sdiff
      ((hK.diff hB).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
  let f : O → S := fun z => T.toFun (ψ z)
  have hf : IsOpenEmbedding f := IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hc.mono hsub).domRestrict
    (fun z w h => Subtype.ext (T.injOn_pants P hψ z.2 w.2 h)) fun B hB => by
      have := hopen _ (hO.isOpenMap_subtype_val B hB) (Subtype.coe_image_subset _ _)
      rwa [← image_comp] at this
  have hr : range f = T.pantsImage ψ := by
    rw [pantsImage, ← hOdef, image_eq_range]
    rfl
  have hval : IsEmbedding fun x : (PantsModel.lift '' PantsModel.pants.inner : Set _) =>
      ((x : PantsModel.Pants) : ℂ) := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hrange : range (fun x : (PantsModel.lift '' PantsModel.pants.inner : Set _) =>
      ((x : PantsModel.Pants) : ℂ)) = O := by
    ext z
    constructor
    · rintro ⟨⟨_, w, hw, rfl⟩, rfl⟩
      show (PantsModel.lift w : ℂ) ∈ O
      rw [PantsModel.val_lift (PantsModel.pants.inner_subset_carrier hw)]
      rw [hOdef, ← PantsModel.inner_eq]
      exact hw
    · intro hz
      have hz' : z ∈ PantsModel.pants.inner := PantsModel.inner_eq ▸ hz
      exact ⟨⟨_, mem_image_of_mem _ hz'⟩,
        PantsModel.val_lift (PantsModel.pants.inner_subset_carrier hz')⟩
  exact PantsModel.isOfType_pantsInterior.of_homeomorph
    (((hval.toHomeomorph.trans (Homeomorph.setCongr hrange)).trans
      hf.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hr))

variable [IsManifold I ∞ S] [FiniteDimensional ℝ E] [CompactSpace K] [T2Space K]

include hψ in
/-- A pair of pants in the piece has a chart which takes the lowest points into a given set that
meets every curve and boundary circle. -/
theorem exists_pieceChart (X : ESurface I S) (hW : IsCutComponent I C W) (hWo : IsOpen W)
    {C' : Set (Set S)} (hC : C ⊆ C') (hP : ∀ d ∈ P.curves, T.toFun '' d ∈ C')
    (hW' : IsCutComponent I C' (T.pantsImage ψ)) {V : Set S}
    (hV : ∀ d, d ∈ C' ∨ IsBoundaryCircle I d → (d ∩ V).Nonempty) :
    ∃ φ : ℂ → S, IsPieceChart X C' V 2 Planar.pantsHoles φ ∧
      φ '' Planar.openHoledDisc 2 Planar.pantsHoles = T.pantsImage ψ := by
  have := X.t2Space
  set O := Planar.openHoledDisc 2 Planar.pantsHoles with hOdef
  have hcb : ∀ k : Fin 3, (fun z : Circle => sideModel k z) '' univ =
      sideModel k '' sphere 0 1 := fun k => by
    ext x
    exact ⟨fun ⟨z, _, e⟩ => ⟨z, mem_sphere_zero_iff_norm.2 (Circle.norm_coe z), e⟩,
      fun ⟨w, hw, e⟩ => ⟨⟨w, by simpa [Submonoid.unitSphere] using hw⟩, mem_univ _, e⟩⟩
  have hcirc : ∀ k : Fin 3, sideModel k '' sphere 0 1 ∈ Planar.circles 2 Planar.pantsHoles :=
    fun k => circles_eq_range_sideModel.symm ▸ mem_range_self k
  have hon : ∀ (k : Fin 3) (z : Circle), sideModel k z ∈ sideModel k '' sphere 0 1 := fun k z =>
    mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 (Circle.norm_coe z))
  -- the circles at the ends
  have hend : ∀ k : Fin 3, InjOn (T.toFun ∘ ψ) (sideModel k '' sphere 0 1) ∧
      ((T.toFun ∘ ψ) '' (sideModel k '' sphere 0 1) ∈ C' ∨
        IsBoundaryCircle I ((T.toFun ∘ ψ) '' (sideModel k '' sphere 0 1))) := by
    intro k
    set D := sideModel k '' sphere 0 1 with hDdef
    rcases P.circle ψ hψ D (hcirc k) with hc | hc
    · exact ⟨fun z hz w hw h => P.injOn_circle ψ hψ D (hcirc k) hz hw (T.injOn
        (P.isPlanarAt _ hc _ (mem_image_of_mem ψ hz))
        (P.isPlanarAt _ hc _ (mem_image_of_mem ψ hw)) h),
        Or.inl (by rw [image_comp]; exact hP _ hc)⟩
    have hδc : Continuous fun z : Circle => ψ (sideModel k z) :=
      (P.continuousOn ψ hψ).comp_continuous
        ((continuousOn_sideModel k).comp_continuous continuous_subtype_val fun z =>
          Circle.coe_ne_zero z) fun z => PantsModel.carrier_eq ▸ sideModel_mem k z
    have hδi : Injective fun z : Circle => ψ (sideModel k z) := fun z w h =>
      Subtype.ext (injective_sideModel k
        (P.injOn_circle ψ hψ D (hcirc k) (hon k z) (hon k w) h))
    obtain ⟨e, he⟩ := exists_range_eq_of_subset_iUnion T.continuous_rim T.injective_rim
      T.disjoint_rim hδc hδi (by
        rintro _ ⟨z, rfl⟩
        obtain ⟨e, w, hw⟩ := T.exists_rim _ (hc _ (mem_image_of_mem ψ (hon k z)))
        exact mem_iUnion.2 ⟨e, w, hw.symm⟩)
    have hDe : ψ '' D = range (T.rim e) := by
      rw [← he, hDdef, ← hcb, ← image_comp, image_univ]
      rfl
    refine ⟨fun z hz w hw h => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hDe.subset (mem_image_of_mem ψ hz)
      obtain ⟨b, hb⟩ := hDe.subset (mem_image_of_mem ψ hw)
      refine P.injOn_circle ψ hψ D (hcirc k) hz hw ?_
      rw [← ha, ← hb, T.injective_side e
        (show T.toFun (T.rim e a) = T.toFun (T.rim e b) by rw [ha, hb]; exact h)]
    · rw [image_comp, hDe, ← range_comp]
      exact (T.side_mem e).imp_left fun h => hC h
  have hbase : ∀ k : Fin 3, ∃ a : Circle, T.toFun (ψ (sideModel k a)) ∈ V := fun k => by
    obtain ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hxV⟩ := hV _ (hend k).2
    exact ⟨⟨w, by simpa [Submonoid.unitSphere] using hw⟩, hxV⟩
  choose a ha using hbase
  -- the sides
  let w : Fin 3 → Circle × ℝ → ℂ := fun k q => ((1 + q.2 / 5 : ℝ) : ℂ) * (q.1 * a k : Circle)
  have hw : ∀ k (q : Circle × ℝ), 0 ≤ q.2 → ‖w k q‖ = 1 + q.2 / 5 := fun k q hq => by
    simp only [w, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one]
    rw [Real.norm_of_nonneg (by linarith)]
  have hband : ∀ k (q : Circle × ℝ), q.2 ∈ Icc (0 : ℝ) 1 → w k q ∈ closedBand := fun k q hq =>
    ⟨by rw [hw k q hq.1]; linarith [hq.1], by rw [hw k q hq.1]; linarith [hq.2]⟩
  have hwO : ∀ k (q : Circle × ℝ), q.2 ∈ Ioc (0 : ℝ) 1 → sideModel k (w k q) ∈ O := fun k q hq =>
    sideModel_mem_openPants k (by rw [hw k q hq.1.le]; linarith [hq.1])
      (by rw [hw k q hq.1.le]; linarith [hq.2])
  have hw0 : ∀ k (z : Circle), w k (z, 0) = (z * a k : Circle) := fun k z => by simp [w]
  have hwi : ∀ k (p q : Circle × ℝ), 0 ≤ p.2 → 0 ≤ q.2 → w k p = w k q → p = q := by
    intro k p q hp hq h
    have h1 : p.2 = q.2 := by
      have := congrArg norm h
      rw [hw k p hp, hw k q hq] at this
      linarith
    refine Prod.ext ?_ h1
    simp only [w, h1] at h
    exact mul_right_cancel (Subtype.ext (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (by linarith : (1 : ℝ) + q.2 / 5 ≠ 0)) h))
  let c : Fin 3 → Circle × ℝ → S := fun k q => T.toFun (ψ (sideModel k (w k q)))
  have hc : ∀ k, ContinuousOn (c k) (univ ×ˢ Icc 0 1) := fun k => by
    refine T.continuous.comp_continuousOn ((P.continuousOn ψ hψ).comp ?_ fun q hq =>
      sideModel_mem_closedPants k (hband k q hq.2))
    exact (continuousOn_sideModel k).comp (Continuous.continuousOn (by fun_prop))
      fun q hq => ne_zero_of_mem_closedBand (hband k q hq.2)
  have himg : ∀ k, c k '' (univ ×ˢ {(0 : ℝ)}) = (T.toFun ∘ ψ) '' (sideModel k '' sphere 0 1) := by
    intro k
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩
      exact ⟨_, hon k (z * a k), by simp only [c, hw0, comp_apply]⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨u, rfl⟩ : ∃ u : Circle, (u : ℂ) = v :=
        ⟨⟨v, by simpa [Submonoid.unitSphere] using hv⟩, rfl⟩
      refine ⟨(u * (a k)⁻¹, 0), ⟨mem_univ _, rfl⟩, ?_⟩
      simp only [c, hw0, inv_mul_cancel_right, comp_apply]
  have hpos : ∀ k (q : Circle × ℝ), q.2 ∈ Ioc (0 : ℝ) 1 → c k q ∈ T.pantsImage ψ := fun k q hq =>
    mem_image_of_mem (T.toFun ∘ ψ) (hwO k q hq)
  refine exists_pieceChart_of_sides X hW' (T.isOfType_pantsImage P hψ hW hWo) hc ?_
    (fun k q hq => hpos k q hq.2) ?_ (fun k => by rw [himg]; exact (hend k).2)
    (fun k => by simp only [c, hw0, one_mul]; exact ha k) fun δ hδ => ?_
  · intro k p hp q hq h
    rcases hp.2.1.lt_or_eq with h0 | h0 <;> rcases hq.2.1.lt_or_eq with h0' | h0'
    · exact hwi k p q hp.2.1 hq.2.1 (injective_sideModel k (T.injOn_pants P hψ
        (hwO k p ⟨h0, hp.2.2⟩) (hwO k q ⟨h0', hq.2.2⟩) h))
    · obtain ⟨z, t⟩ := q
      obtain rfl : 0 = t := h0'
      refine (T.apply_circle_notMem P hψ hW (hcirc k) (hon k (z * a k)) ?_).elim
      rw [← hw0]
      show c k (z, 0) ∈ _
      rw [← h]
      exact hpos k p ⟨h0, hp.2.2⟩
    · obtain ⟨z, t⟩ := p
      obtain rfl : 0 = t := h0
      refine (T.apply_circle_notMem P hψ hW (hcirc k) (hon k (z * a k)) ?_).elim
      rw [← hw0]
      show c k (z, 0) ∈ _
      rw [h]
      exact hpos k q ⟨h0', hq.2.2⟩
    · obtain ⟨z, t⟩ := p
      obtain rfl : 0 = t := h0
      obtain ⟨z', t'⟩ := q
      obtain rfl : 0 = t' := h0'
      simp only [c, hw0] at h
      exact hwi k _ _ le_rfl le_rfl (injective_sideModel k (by
        rw [hw0, hw0]
        exact (hend k).1 (hon k _) (hon k _) h))
  · intro k l hkl
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    exact hkl (eq_of_sideModel_eq (hband k p ⟨hp.2.1.le, hp.2.2⟩)
      (hband l q ⟨hq.2.1.le, hq.2.2⟩)
      (T.injOn_pants P hψ (hwO k p hp.2) (hwO l q hq.2) h.symm))
  · set ρ := 1 + δ / 5 with hρ
    let A : Set ℂ := {z | ‖z‖ ≤ 2 / ρ ∧ ρ / 2 ≤ ‖z + 1‖ ∧ ρ / 2 ≤ ‖z - 1‖}
    have hρ1 : 1 < ρ := by rw [hρ]; linarith [hδ.1]
    have hAO : A ⊆ O := fun z hz => by
      rw [hOdef, Planar.mem_openHoledDisc_pants]
      exact ⟨hz.1.trans_lt (by rw [div_lt_iff₀ (by linarith)]; linarith),
        lt_of_lt_of_le (by linarith) hz.2.1, lt_of_lt_of_le (by linarith) hz.2.2⟩
    have hAc : IsCompact A := (isCompact_closedBall (0 : ℂ) (2 / ρ)).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter
        ((isClosed_le continuous_const (by fun_prop : Continuous fun z : ℂ => ‖z + 1‖)).inter
          (isClosed_le continuous_const (by fun_prop : Continuous fun z : ℂ => ‖z - 1‖))))
      fun z hz => mem_closedBall_zero_iff.2 hz.1
    -- off the thin strips lies exactly the compact part
    have hA : ∀ z ∈ O, z ∉ A ↔ ∃ (k : Fin 3) (q : Circle × ℝ), q.2 ∈ Ioo 0 δ ∧
        sideModel k (w k q) = z := by
      intro z hz
      rw [hOdef, Planar.mem_openHoledDisc_pants] at hz
      constructor
      · intro hzA
        have key : ∀ (k : Fin 3) (v : ℂ), sideModel k v = z → 1 < ‖v‖ → ‖v‖ < ρ →
            ∃ (k : Fin 3) (q : Circle × ℝ), q.2 ∈ Ioo 0 δ ∧ sideModel k (w k q) = z := by
          intro k v hv h1 h2
          have hv0 : v ≠ 0 := fun e => by simp [e] at h1; linarith
          obtain ⟨u, hu⟩ : ∃ u : Circle, (u : ℂ) = v / ‖v‖ :=
            ⟨⟨v / ‖v‖, by simp [Submonoid.unitSphere, hv0]⟩, rfl⟩
          refine ⟨k, (u * (a k)⁻¹, 5 * (‖v‖ - 1)),
            ⟨by simp only; linarith, by simp only; linarith⟩, ?_⟩
          have he : w k (u * (a k)⁻¹, 5 * (‖v‖ - 1)) = v := by
            simp only [w, inv_mul_cancel_right, hu]
            rw [show 1 + 5 * (‖v‖ - 1) / 5 = ‖v‖ by ring,
              mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv0))]
          rw [he, hv]
        simp only [A, mem_ofPred_eq, not_and_or, not_le] at hzA
        rcases hzA with h | h | h
        · have hz0 : z ≠ 0 := fun e => by
            rw [e, norm_zero] at h
            exact absurd h (not_lt.2 (by positivity))
          refine key 0 (2 / z) (by simp [sideModel]) ?_ ?_ <;> rw [norm_div] <;>
            simp only [Complex.norm_ofNat]
          · rw [one_lt_div (norm_pos_iff.2 hz0)]
            exact hz.1
          · rw [div_lt_iff₀ (norm_pos_iff.2 hz0)]
            rw [div_lt_iff₀ (by linarith)] at h
            linarith
        · refine key 1 (2 * (z + 1)) (by simp [sideModel]) ?_ ?_ <;>
            rw [norm_mul, Complex.norm_ofNat] <;> linarith [hz.2.1]
        · refine key 2 (2 * (z - 1)) (by simp [sideModel]) ?_ ?_ <;>
            rw [norm_mul, Complex.norm_ofNat] <;> linarith [hz.2.2]
      · rintro ⟨k, q, hq, rfl⟩ hzA
        have hq' : ‖w k q‖ < ρ := by rw [hw k q hq.1.le, hρ]; linarith [hq.2]
        have hpos' : 0 < ‖w k q‖ := by rw [hw k q hq.1.le]; linarith [hq.1]
        fin_cases k
        · have h := hzA.1
          simp only [Fin.zero_eta] at h hq' hpos'
          rw [norm_sideModel_zero, div_le_div_iff₀ hpos' (by linarith)] at h
          linarith
        · have h := hzA.2.1
          simp only [Fin.mk_one] at h hq'
          rw [norm_sideModel_one] at h
          linarith
        · have h := hzA.2.2
          simp only [Fin.reduceFinMk] at h hq'
          rw [norm_sideModel_two] at h
          linarith
    have he : T.pantsImage ψ \ ⋃ k, c k '' (univ ×ˢ Ioo 0 δ) = (T.toFun ∘ ψ) '' A := by
      ext x
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hx⟩
        refine mem_image_of_mem _ (by_contra fun hzA => hx ?_)
        obtain ⟨k, q, hq, rfl⟩ := (hA z hz).1 hzA
        exact mem_iUnion.2 ⟨k, q, ⟨mem_univ _, hq⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        refine ⟨mem_image_of_mem _ (hAO hz), fun hx => ?_⟩
        obtain ⟨k, q, ⟨-, hq⟩, he⟩ := mem_iUnion.1 hx
        refine (hA z (hAO hz)).2 ⟨k, q, hq, T.injOn_pants P hψ
          (hwO k q ⟨hq.1, hq.2.le.trans hδ.2⟩) (hAO hz) he⟩ hz
    rw [he]
    exact hAc.image_of_continuousOn (T.continuous.comp_continuousOn
      ((P.continuousOn ψ hψ).mono (hAO.trans (openHoledDisc_subset 2 _))))

end CutModel

end BordismPresentation.Markings
