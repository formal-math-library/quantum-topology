/-
The sides of the pairs of pants of a marking.
-/
import Canon.Lemmas.BordismPresentation.Markings.Components
import Canon.Lemmas.BordismPresentation.Markings.PieceType.SideModel
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.Surface.CurveComplementComponents

/-!
# The sides of the pairs of pants

A side of a marking is a pair of pants with one of the three circles of the standard pair of
pants.  In a chosen chart it is a map of the annulus `1 ≤ |w| ≤ 61/50` which is injective, sends
the unit circle onto a curve or a boundary circle and the rest into the pair of pants.  Near a
point of a curve there are at most two pairs of pants.

## Main definitions

* `BordismPresentation.Markings.IsPants.chart`, `BordismPresentation.Markings.Side`,
  `BordismPresentation.Markings.sideMap`, `BordismPresentation.Markings.sideCurve`

## Main results

* `BordismPresentation.Markings.eq_of_sideMap_eq`
* `BordismPresentation.Markings.exists_sideCurve_of_mem_closure`
* `BordismPresentation.Markings.exists_nhds_two_pants`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace BordismPresentation.Markings

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X}

/-- A point off the boundary is planar. -/
theorem isPlanarAt_of_notMem_boundary (X : ESurface I S) {x : S} (hx : x ∉ I.boundary S) :
    IsPlanarAt x :=
  isPlanarAt_of_isInteriorPoint I X.finrank_eq_two
    ((I.isInteriorPoint_iff_not_isBoundaryPoint x).2 hx)

/-- A point of a pair of pants is planar. -/
theorem IsPants.isPlanarAt {P : Set S} (hP : IsPants M P) {x : S} (hx : x ∈ P) : IsPlanarAt x :=
  isPlanarAt_of_notMem_boundary X (mem_region.1 (subset_region hP hx)).1

/-- A chosen chart of a pair of pants. -/
def IsPants.chart {P : Set S} (hP : IsPants M P) : ℂ → S :=
  hP.exists_chart.choose

/-- The chosen chart is a chart. -/
theorem IsPants.isPieceChart_chart {P : Set S} (hP : IsPants M P) :
    IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 Planar.pantsHoles hP.chart :=
  hP.exists_chart.choose_spec.choose_spec.1

/-- The chosen chart covers the pair of pants. -/
theorem IsPants.image_chart {P : Set S} (hP : IsPants M P) :
    hP.chart '' Planar.openHoledDisc 2 Planar.pantsHoles = P :=
  hP.exists_chart.choose_spec.choose_spec.2.1

/-- The closed standard pair of pants is compact. -/
theorem isCompact_closedPants : IsCompact (Planar.holedDisc 2 Planar.pantsHoles) := by
  have h : Planar.holedDisc 2 Planar.pantsHoles =
      {z : ℂ | ‖z‖ ≤ 2} ∩ ({z | 1 / 2 ≤ ‖z + 1‖} ∩ {z | 1 / 2 ≤ ‖z - 1‖}) :=
    Set.ext fun _ => mem_closedPants
  rw [h]
  refine IsCompact.inter_right ?_ ((isClosed_le continuous_const
    ((continuous_id.add continuous_const).norm)).inter
      (isClosed_le continuous_const ((continuous_id.sub continuous_const).norm)))
  simpa [closedBall, dist_zero_right] using isCompact_closedBall (0 : ℂ) 2

/-- A side of a marking: a pair of pants and one of its three circles. -/
abbrev Side (M : Marking X) : Type _ := {P : Set S // IsPants M P} × Fin 3

/-- The map of a side, on the annulus outside the unit circle. -/
def sideMap (s : Side M) (w : ℂ) : S :=
  s.1.2.chart (sideModel s.2 w)

/-- The curve or boundary circle of a side. -/
def sideCurve (s : Side M) : Set S :=
  sideMap s '' sphere 0 1

variable (s t : Side M)

/-- The map of a side is continuous on the closed annulus. -/
theorem continuousOn_sideMap : ContinuousOn (sideMap s) closedBand :=
  s.1.2.isPieceChart_chart.1.comp
    ((continuousOn_sideModel s.2).mono fun _ hw => ne_zero_of_mem_closedBand hw)
    fun _ hw => sideModel_mem_closedPants s.2 hw

/-- Outside the unit circle the map of a side lands in the pair of pants. -/
theorem sideMap_mem {w : ℂ} (h₁ : 1 < ‖w‖) (h₂ : ‖w‖ ≤ 61 / 50) : sideMap s w ∈ s.1.1 :=
  (Set.ext_iff.1 s.1.2.image_chart _).1
    (mem_image_of_mem _ (sideModel_mem_openPants s.2 h₁ h₂))

/-- A point of a side in the band is in the pair of pants. -/
theorem image_band_subset : sideMap s '' band ⊆ s.1.1 := by
  rintro _ ⟨w, hw, rfl⟩
  exact sideMap_mem s hw.1 (hw.2.le.trans (by norm_num))

/-- The map of a side preserves orientation outside the unit circle. -/
theorem preservesOrientationAt_sideMap {w : ℂ} (h₁ : 1 < ‖w‖) (h₂ : ‖w‖ ≤ 61 / 50) :
    PreservesOrientationAt X.orientation (sideMap s) w :=
  (s.1.2.isPieceChart_chart.2.2.2.1 _ (sideModel_mem_openPants s.2 h₁ h₂)).comp_right
    (isOrientationPreservingAt_sideModel s.2 (norm_pos_iff.1 (one_pos.trans h₁)))

/-- The image of a circle of the standard pair of pants. -/
theorem image_sideModel_mem_circles (k : Fin 3) :
    sideModel k '' sphere 0 1 ∈ Planar.circles 2 Planar.pantsHoles :=
  circles_eq_range_sideModel ▸ mem_range_self k

/-- The circle of a side is a curve or a boundary circle. -/
theorem sideCurve_mem : sideCurve s ∈ M.curves ∨ IsBoundaryCircle I (sideCurve s) := by
  have h := (s.1.2.isPieceChart_chart.2.2.2.2.1 _ (image_sideModel_mem_circles s.2)).2
  rwa [image_image] at h

/-- The circle of a side misses all pairs of pants. -/
theorem disjoint_sideCurve_region : Disjoint (sideCurve s) (region I M.curves) := by
  refine disjoint_left.2 fun x hx hr => ?_
  rcases sideCurve_mem s with h | ⟨y, -, h⟩
  · exact (mem_region.1 hr).2 _ h hx
  · exact (mem_region.1 hr).1 (connectedComponentIn_subset _ _ (h ▸ hx))

/-- A point of the unit circle goes to the circle of the side. -/
theorem sideMap_mem_sideCurve {w : ℂ} (hw : ‖w‖ = 1) : sideMap s w ∈ sideCurve s :=
  mem_image_of_mem _ (by simpa using hw)

/-- The map of a side is injective on the closed annulus. -/
theorem injOn_sideMap : InjOn (sideMap s) closedBand := by
  intro v hv w hw h
  refine injective_sideModel s.2 ?_
  have hC := (s.1.2.isPieceChart_chart.2.2.2.2.1 _ (image_sideModel_mem_circles s.2)).1
  have hP := subset_region s.1.2
  rcases hv.1.eq_or_lt with hv' | hv' <;> rcases hw.1.eq_or_lt with hw' | hw'
  · exact hC (mem_image_of_mem _ (by simpa using hv'.symm))
      (mem_image_of_mem _ (by simpa using hw'.symm)) h
  · exact absurd (h ▸ hP (sideMap_mem s hw' hw.2))
      (disjoint_left.1 (disjoint_sideCurve_region s) (sideMap_mem_sideCurve s hv'.symm))
  · exact absurd (h.symm ▸ hP (sideMap_mem s hv' hv.2))
      (disjoint_left.1 (disjoint_sideCurve_region s) (sideMap_mem_sideCurve s hw'.symm))
  · exact s.1.2.isPieceChart_chart.2.1 (sideModel_mem_openPants s.2 hv' hv.2)
      (sideModel_mem_openPants s.2 hw' hw.2) h

variable {s t}

/-- A point of a side outside the unit circle determines the side and the point. -/
theorem eq_of_sideMap_eq {v w : ℂ} (hv : v ∈ closedBand) (hw : w ∈ closedBand) (hv' : 1 < ‖v‖)
    (h : sideMap s v = sideMap t w) : s = t ∧ v = w := by
  have hP := subset_region s.1.2 (sideMap_mem s hv' hv.2)
  have hw' : 1 < ‖w‖ := hw.1.lt_of_ne fun e =>
    disjoint_left.1 (disjoint_sideCurve_region t) (sideMap_mem_sideCurve t e.symm) (h ▸ hP)
  have hst : s.1 = t.1 := Subtype.ext <| ((eq_or_disjoint s.1.2 t.1.2).resolve_right fun hd =>
    disjoint_left.1 hd (sideMap_mem t hw' hw.2) (h ▸ sideMap_mem s hv' hv.2)).symm
  obtain ⟨P, k⟩ := s
  obtain ⟨Q, l⟩ := t
  obtain rfl : P = Q := hst
  have hm := P.2.isPieceChart_chart.2.1 (sideModel_mem_openPants k hv' hv.2)
    (sideModel_mem_openPants l hw' hw.2) h
  obtain rfl := eq_of_sideModel_eq hv hw hm
  exact ⟨rfl, injective_sideModel k hm⟩

/-- The image of the closed standard pair of pants is compact. -/
theorem IsPants.isCompact_image {P : Set S} (hP : IsPants M P) :
    IsCompact (hP.chart '' Planar.holedDisc 2 Planar.pantsHoles) :=
  isCompact_closedPants.image_of_continuousOn hP.isPieceChart_chart.1

/-- The closure of a pair of pants lies in the image of the closed standard one. -/
theorem IsPants.closure_subset {P : Set S} (hP : IsPants M P) :
    closure P ⊆ hP.chart '' Planar.holedDisc 2 Planar.pantsHoles := by
  have := X.t2Space
  exact closure_minimal (hP.image_chart.symm.subset.trans (image_mono (openHoledDisc_subset 2 _)))
    hP.isCompact_image.isClosed

/-- A point of the image of the closed standard pair of pants off the pair of pants lies on
the circle of one of its sides. -/
theorem exists_sideCurve_of_mem_image {P : Set S} (hP : IsPants M P) {x : S}
    (hx : x ∈ hP.chart '' Planar.holedDisc 2 Planar.pantsHoles) (hx' : x ∉ P) :
    ∃ k, x ∈ sideCurve ((⟨P, hP⟩, k) : Side M) := by
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨k, v, hv, rfl⟩ := exists_side_of_notMem_openPants hz
    fun h => hx' ((Set.ext_iff.1 hP.image_chart _).1 (mem_image_of_mem _ h))
  exact ⟨k, mem_image_of_mem _ hv⟩

/-- A limit point of a pair of pants outside it lies on the circle of one of its sides. -/
theorem exists_sideCurve_of_mem_closure {P : Set S} (hP : IsPants M P) {x : S}
    (hx : x ∈ closure P) (hx' : x ∉ P) : ∃ k, x ∈ sideCurve ((⟨P, hP⟩, k) : Side M) :=
  exists_sideCurve_of_mem_image hP (hP.closure_subset hx) hx'

/-- The points with norms in `[1, 6/5]` are limits of the band. -/
theorem mem_closure_band {w : ℂ} (h₁ : 1 ≤ ‖w‖) (h₂ : ‖w‖ ≤ 6 / 5) : w ∈ closure band := by
  let f : ℝ → ℂ := fun r => (r : ℂ) * Jordan.dir w
  have hcl : ‖w‖ ∈ closure (Ioo (1 : ℝ) (6 / 5)) := by
    rw [closure_Ioo (by norm_num)]
    exact ⟨h₁, h₂⟩
  have hmem : f ‖w‖ ∈ closure band := by
    refine closure_mono ?_ (image_closure_subset_closure_image (f := f) (by fun_prop)
      (mem_image_of_mem f hcl))
    rintro _ ⟨r, hr, rfl⟩
    simp only [band, mem_ofPred_eq, f, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (le_trans zero_le_one hr.1.le)]
    exact hr
  rwa [show f ‖w‖ = w from Jordan.norm_mul_dir (norm_pos_iff.1 (one_pos.trans_le h₁))] at hmem

/-- The points with norms in `[1, 6/5]` give limits of the band of each side. -/
theorem sideMap_mem_closure_band (s : Side M) {w : ℂ} (h₁ : 1 ≤ ‖w‖) (h₂ : ‖w‖ ≤ 6 / 5) :
    sideMap s w ∈ closure (sideMap s '' band) :=
  ((continuousOn_sideMap s w ⟨h₁, h₂.trans (by norm_num)⟩).mono
    band_subset_closedBand).mem_closure_image (mem_closure_band h₁ h₂)

/-- The circle of a side lies in the closure of its pair of pants. -/
theorem sideCurve_subset_closure (s : Side M) : sideCurve s ⊆ closure s.1.1 := by
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hw
  exact closure_mono (image_band_subset s)
    (sideMap_mem_closure_band s hw.ge (hw.le.trans (by norm_num)))

/-- A curve which meets the circle of a side is that circle. -/
theorem sideCurve_eq_of_mem {c : Set S} (hc : c ∈ M.curves) {x : S} (hx : x ∈ sideCurve s)
    (hxc : x ∈ c) : sideCurve s = c := by
  rcases sideCurve_mem s with h | ⟨y, -, h⟩
  · by_contra hne
    exact disjoint_left.1 (M.pairwise_disjoint h hc hne) hx hxc
  · exact absurd (connectedComponentIn_subset _ _ (h ▸ hx))
      (disjoint_left.1 (M.disjoint_boundary c hc) hxc)

/-- Near a point of a curve there are at most two pairs of pants. -/
theorem exists_nhds_two_pants {c : Set S} (hc : c ∈ M.curves) {y : S} (hy : y ∈ c) :
    ∃ W ∈ 𝓝 y, ∃ P P', IsPants M P ∧ IsPants M P' ∧ W \ c ⊆ P ∪ P' := by
  have := X.t2Space
  set O : Set S := region I (M.curves \ {c}) with hO
  have hOo : IsOpen O := isOpen_region M sdiff_subset
  have hcO : c ⊆ O := fun x hx => mem_region.2
    ⟨disjoint_left.1 (M.disjoint_boundary c hc) hx,
      fun d hd => disjoint_left.1 (M.pairwise_disjoint hc hd.1 fun e => hd.2 e.symm) hx⟩
  have hchart : ∀ x : O, ∃ e : OpenPartialHomeomorph O ℂ, x ∈ e.source := fun x => by
    obtain ⟨e, he⟩ := (isPlanarAt_subtype_iff hOo).1
      (isPlanarAt_of_notMem_boundary X (mem_region.1 x.2).1)
    exact ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.symm.toOpenPartialHomeomorph,
      by simp [he]⟩
  obtain ⟨γ, hγ, rfl⟩ := M.isSimpleClosedCurve c hc
  have hγO : IsSimpleClosedCurve (range fun z => (⟨γ z, hcO (mem_range_self z)⟩ : O)) :=
    ⟨_, hγ.codRestrict O fun z => hcO (mem_range_self z), rfl⟩
  obtain ⟨z₀, rfl⟩ := hy
  obtain ⟨W, D, hW, hyW, hD, hDc, hWD, -⟩ := hγO.exists_sides hchart (mem_range_self z₀)
  have hoff : ∀ b, Subtype.val '' D b ⊆ region I M.curves := by
    rintro b _ ⟨x, hx, rfl⟩
    refine mem_region.2 ⟨(mem_region.1 x.2).1, fun d hd hxd => ?_⟩
    by_cases hdc : d = range γ
    · subst hdc
      obtain ⟨z, hz⟩ := hxd
      exact hDc b hx ⟨z, Subtype.ext hz⟩
    · exact (mem_region.1 x.2).2 d ⟨hd, hdc⟩ hxd
  have hP : ∀ b, ∃ P, IsPants M P ∧ Subtype.val '' D b ⊆ P := fun b => by
    obtain ⟨x, hx⟩ := (hD b).isConnected.nonempty
    obtain ⟨P, hP, hxP⟩ := exists_isPants_mem M (hoff b (mem_image_of_mem _ hx))
    exact ⟨P, hP, subset_of_isPreconnected hP
      ((hD b).isConnected.isPreconnected.image _ continuous_subtype_val.continuousOn)
      (hoff b) ⟨x, mem_image_of_mem _ hx, hxP⟩⟩
  choose P hP hDP using hP
  refine ⟨Subtype.val '' W, (hOo.isOpenMap_subtype_val _ hW).mem_nhds
    ⟨_, hyW, rfl⟩, P true, P false, hP _, hP _, ?_⟩
  rintro _ ⟨⟨x, hx, rfl⟩, hxc⟩
  rcases hWD ⟨hx, fun ⟨z, hz⟩ => hxc ⟨z, congrArg Subtype.val hz⟩⟩ with h | h
  · exact Or.inl (hDP _ (mem_image_of_mem _ h))
  · exact Or.inr (hDP _ (mem_image_of_mem _ h))

end BordismPresentation.Markings
