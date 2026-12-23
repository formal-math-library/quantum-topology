/-
A torus with one hole inside a marked surface, and the twists about its two curves.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Gluing
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Push
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusMirror
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusMoves

/-!
# Tori with one hole inside a surface

Let both holes of a chart of a pair of pants lie over one curve and be matched by the mirror.  Then
the chart closes up to a model of a piece by the torus with one hole.  So the left-handed twists
about this curve and about the seam between the holes act on paths as in the torus with one hole.

## Main results

* `AdditionalLemmas.Lego.exists_isInnerModel_torus`: the model.
* `AdditionalLemmas.Lego.exists_chartTwists`: the two twists.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Topology Surface Surface.Planar
open BordismPresentation BordismPresentation.Markings BordismPresentation.OneHoledTorus
open StableMappingClass (mapClass mapClass_trans mapClass_symm)
open Path.Homotopic.Quotient (mk trans_assoc symm_trans_eq symm_symm_eq)

noncomputable section

namespace AdditionalLemmas.Lego

open PantsPaths hiding arc seam

section Fibres

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {D : Set (Set S)} {V c : Set S} {φ : ℂ → S}

/-- The fibres of a chart whose holes are matched by the mirror. -/
theorem apply_eq_iff_mirror (hφ : IsPieceChart X D V 2 pantsHoles φ) (hh : ∀ z, IsHole z → φ z ∈ c)
    (ho : ∀ z, ‖z‖ = 2 → φ z ∉ c) (hm : ∀ z, IsHole z → φ (Planar.mirror z) = φ z) {z w : ℂ}
    (hz : z ∈ holedDisc 2 pantsHoles) (hw : w ∈ holedDisc 2 pantsHoles) :
    φ z = φ w ↔ z = w ∨ IsHole z ∧ w = Planar.mirror z := by
  have hopen : ∀ {z}, z ∈ openHoledDisc 2 pantsHoles → φ z ∈ region I D := fun {z} h =>
    subset_region hφ.2.2.1 (mem_image_of_mem _ h)
  have hhole : ∀ {z}, IsHole z → φ z ∉ region I D := fun {z} h => by
    obtain ⟨C, hC, hzC⟩ := h.exists_circle
    exact apply_notMem_region hφ hC hzC
  have hout : ∀ {z}, ‖z‖ = 2 → φ z ∉ region I D := fun {z} h =>
    apply_notMem_region hφ outer_mem_circles (mem_sphere_zero_iff_norm.2 h)
  constructor
  swap
  · rintro (rfl | ⟨h, rfl⟩)
    exacts [rfl, (hm z h).symm]
  intro e
  rcases open_or_outer_or_hole hz with h₁ | h₁ | h₁ <;>
    rcases open_or_outer_or_hole hw with h₂ | h₂ | h₂
  · exact Or.inl (hφ.2.1 h₁ h₂ e)
  · exact absurd (e ▸ hopen h₁) (hout h₂)
  · exact absurd (e ▸ hopen h₁) (hhole h₂)
  · exact absurd (e ▸ hopen h₂) (hout h₁)
  · exact Or.inl ((hφ.2.2.2.2.1 _ outer_mem_circles).1 (mem_sphere_zero_iff_norm.2 h₁)
      (mem_sphere_zero_iff_norm.2 h₂) e)
  · exact absurd (e ▸ hh w h₂) (ho z h₁)
  · exact absurd (e ▸ hopen h₂) (hhole h₁)
  · exact absurd (e ▸ hh z h₁) (ho w h₂)
  · have hr : ∀ {z w}, ‖z - 1‖ = 1 / 2 → ‖w - 1‖ = 1 / 2 → φ z = φ w → z = w := fun hz hw e =>
      (hφ.2.2.2.2.1 _ right_mem_circles).1 (mem_sphere_iff_norm.2 hz) (mem_sphere_iff_norm.2 hw) e
    have hl : ∀ {z w}, ‖z + 1‖ = 1 / 2 → ‖w + 1‖ = 1 / 2 → φ z = φ w → z = w := fun hz hw e =>
      (hφ.2.2.2.2.1 _ left_mem_circles).1 (mem_sphere_iff_norm.2 (by rwa [sub_neg_eq_add]))
        (mem_sphere_iff_norm.2 (by rwa [sub_neg_eq_add])) e
    rcases id h₁ with a | a <;> rcases id h₂ with b | b
    · exact Or.inl (hr a b e)
    · exact Or.inr ⟨h₁, hl b ((norm_mirror z).2.trans a) (e.symm.trans (hm z h₁).symm)⟩
    · exact Or.inr ⟨h₁, hr b ((norm_mirror z).1.trans a) (e.symm.trans (hm z h₁).symm)⟩
    · exact Or.inl (hl a b e)

end Fibres

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X} {c : Set S} {φ : ℂ → S}

/-- The points of the holes of a chart with both holes over one curve. -/
theorem IsHole.apply_mem {Y : Type*} {c : Set Y} {φ : ℂ → Y}
    (hh : ∀ a ∈ pantsHoles, φ '' holeCircle a = c) {z : ℂ} (hz : IsHole z) : φ z ∈ c := by
  rcases hz with h | h
  · exact (hh 1 (by simp [pantsHoles])).subset (mem_image_of_mem φ (mem_sphere_iff_norm.2 h))
  · exact (hh (-1) (by simp [pantsHoles])).subset
      (mem_image_of_mem φ (mem_sphere_iff_norm.2 (by rwa [sub_neg_eq_add])))

/-- The chart of the torus with one hole is onto. -/
theorem surjective_chartMap : Surjective chartMap := fun x => by
  by_cases hb : x ∈ (𝓡∂ 2).boundary Body
  · obtain ⟨z, hz, rfl⟩ := image_chart_outer.symm.subset hb
    exact ⟨⟨z, outer_subset hz⟩, rfl⟩
  by_cases hc : x ∈ curve
  · obtain ⟨z, hz, rfl⟩ := (chart_hole (Or.inl rfl)).2.symm.subset hc
    exact ⟨⟨z, hole_subset (Or.inl rfl) hz⟩, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := image_chart_open.symm.subset (show x ∈ _ by
      rw [sUnion_singleton]
      exact fun h => h.elim hb hc)
    exact ⟨⟨z, openHoledDisc_subset hz⟩, rfl⟩

/-- The chart of the torus with one hole is matched by the mirror. -/
theorem chart_mirror_of_isHole {z : ℂ} (hz : IsHole z) : chart (Planar.mirror z) = chart z := by
  obtain ⟨C, hC, hzC⟩ := hz.exists_circle
  refine chart_mirror (circle_subset hC hzC) ((chart_fst_eq_iff (circle_subset hC hzC)).1 ?_)
  exact hz.apply_mem chart_holes

/-- **The torus with one hole** inside a surface: a chart of a pair of pants with both holes over
one curve closes up to a model. -/
theorem exists_isInnerModel_torus
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ) (hc : c ∈ M.curves)
    (hh : ∀ a ∈ pantsHoles, φ '' holeCircle a = c) (ho : ∀ z, ‖z‖ = 2 → φ z ∉ c)
    (hm : ∀ z, IsHole z → φ (Planar.mirror z) = φ z) :
    ∃ F : C(Body, S), (∀ z ∈ closedPants, F (chart z) = φ z) ∧
      IsInnerModel eSurface M (φ '' openHoledDisc 2 pantsHoles ∪ c) F := by
  have := X.t2Space
  have : CompactSpace closedPants := isCompact_iff_compactSpace.1 isCompact_closedPants
  have hout : ∀ z, ‖z‖ = 2 → chart z ∉ curve := fun z hz h =>
    disjoint_left.1 disjoint_curve h
      (image_chart_outer.subset (mem_image_of_mem chart (mem_sphere_zero_iff_norm.2 hz)))
  have hfib : ∀ z w : closedPants, chartMap z = chartMap w ↔ φ z = φ w := fun z w =>
    (apply_eq_iff_mirror isStandardChart_chart.1 (fun z => IsHole.apply_mem chart_holes) hout
      (fun z => chart_mirror_of_isHole) z.2 w.2).trans
        (apply_eq_iff_mirror hφ (fun z => IsHole.apply_mem hh) ho hm z.2 w.2).symm
  -- the map
  let Φ : C(closedPants, S) := ⟨fun z => φ z, hφ.1.comp_continuous continuous_subtype_val
    Subtype.prop⟩
  have hq : IsQuotientMap chartMap :=
    chartMap.continuous.isClosedMap.isQuotientMap chartMap.continuous surjective_chartMap
  let F : C(Body, S) := hq.lift Φ fun z w h => (hfib z w).1 h
  have hF : ∀ z : closedPants, F (chartMap z) = φ z := fun z =>
    DFunLike.congr_fun (hq.lift_comp Φ fun z w h => (hfib z w).1 h) z
  have hFi : Injective F := fun x y h => by
    obtain ⟨z, rfl⟩ := surjective_chartMap x
    obtain ⟨w, rfl⟩ := surjective_chartMap y
    rw [hF, hF] at h
    exact (hfib z w).2 h
  have hF' : ∀ z ∈ closedPants, F (chart z) = φ z := fun z hz => hF ⟨z, hz⟩
  have himg : ∀ {A : Set ℂ}, A ⊆ closedPants → F '' (chart '' A) = φ '' A := fun {A} hA => by
    rw [image_image]
    exact image_congr fun z hz => hF' z (hA hz)
  refine ⟨F, hF', ?_⟩
  set U := φ '' openHoledDisc 2 pantsHoles ∪ c with hU
  -- the interior and the boundary
  have hbi : ((𝓡∂ 2).boundary Body)ᶜ = chart '' openHoledDisc 2 pantsHoles ∪ curve := by
    rw [image_chart_open, sUnion_singleton]
    ext x
    by_cases hx : x ∈ curve
    · have := disjoint_left.1 disjoint_curve hx
      simp [hx, this]
    · simp [hx]
  have hcc : F '' curve = c := by
    rw [← chart_holes 1 (by simp [pantsHoles]),
      himg (A := holeCircle 1) (circle_subset right_mem_circles), hh 1 (by simp [pantsHoles])]
  have hUi : F '' ((𝓡∂ 2).boundary Body)ᶜ = U := by
    rw [hbi, image_union, himg openHoledDisc_subset, hcc]
  have hFo : F '' (𝓡∂ 2).boundary Body = φ '' sphere 0 2 := by
    rw [← image_chart_outer, himg outer_subset]
  have hpt : outerPoint ∈ sphere (0 : ℂ) 2 := by simp [outerPoint]
  have hdisj : Disjoint (φ '' sphere 0 2) U := by
    rw [← hFo, ← hUi]
    exact (disjoint_image_iff hFi).2 disjoint_compl_right
  have hmem : φ '' sphere 0 2 ∈ outer M U ∨ IsBoundaryCircle I (φ '' sphere 0 2) :=
    (hφ.2.2.2.2.1 _ outer_mem_circles).2.imp_left fun h => ⟨h, fun hs =>
      disjoint_left.1 hdisj (mem_image_of_mem φ hpt) (hs (mem_image_of_mem φ hpt))⟩
  have hconn : IsConnected ((𝓡∂ 2).boundary Body)ᶜ := by
    rw [ModelWithCorners.compl_boundary]
    exact isConnected_interior eSurface isOfType_body
  have hopen := isOpen_openHoledDisc 2 pantsHoles
  -- orientation
  have hpres : PreservesInside eSurface.orientation X.orientation F := by
    refine (preservesInside_or_neg X.finrank_eq_two eSurface.finrank_eq_two X.orientation
      eSurface.orientation F.continuous hFi.injOn hconn.isPreconnected).resolve_right fun h => ?_
    have h0 : (0 : ℂ) ∈ openHoledDisc 2 pantsHoles := mem_openHoledDisc_iff.2 (by norm_num [weight])
    obtain ⟨f, u, W, hW, hu, hf, hfi, hfu, h₁, h₂⟩ :=
      h (chart 0) (hbi.symm.subset (Or.inl (mem_image_of_mem _ h0)))
    refine not_preservesOrientationAt_neg (isStandardChart_chart.1.2.2.2.1 0 h0)
      ((Markings.preservesOrientationAt_comp_iff eSurface.finrank_eq_two hW hf hfi hu h₁ h₂ hopen
        (continuousOn_chart.mono openHoledDisc_subset) injOn_chart h0 hfu).1
          ((hφ.2.2.2.1 0 h0).congr ?_))
    filter_upwards [hopen.mem_nhds h0] with w hw
    exact (hF' w (openHoledDisc_subset hw)).symm
  -- the piece
  have hUo : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := hUi.symm.subset hx
    obtain ⟨f, u, W, hW, hu, hf, hfi, rfl, -, -⟩ := hpres y hy
    have hbd : IsClosed ((𝓡∂ 2).boundary Body) :=
      ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := Body) (n := ∞) (by simp)
    refine Filter.mem_of_superset ((isOpen_image_planeMap I X.finrank_eq_two
      (hf.isOpen_inter_preimage hW hbd.isOpen_compl)
      (F.continuous.comp_continuousOn (hf.mono inter_subset_left))
      (hFi.comp_injOn (hfi.mono inter_subset_left))).mem_nhds ⟨u, ⟨hu, hy⟩, rfl⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hUi.subset (mem_image_of_mem F hw.2)
  have hreg : U ⊆ region I (outer M U) := by
    rintro x (hx | hx)
    · exact region_anti (fun d hd => hd.1) (subset_region hφ.2.2.1 hx)
    · refine mem_region.2 ⟨disjoint_left.1 (M.disjoint_boundary c hc) hx, fun d hd hxd => hd.2 ?_⟩
      obtain rfl : d = c := by_contra fun hne =>
        disjoint_left.1 (M.pairwise_disjoint hd.1 hc hne) hxd hx
      exact subset_union_right
  have hcut : IsCutComponent I (outer M U) U := by
    have hUc : IsConnected U := hUi ▸ hconn.image F F.continuous.continuousOn
    obtain ⟨x, hx⟩ := hUc.nonempty
    refine ⟨x, hreg hx, Subset.antisymm (hUc.isPreconnected.subset_connectedComponentIn hx hreg)
      (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUo
        ⟨x, mem_connectedComponentIn (hreg hx), hx⟩ fun y hy => ?_)⟩
    obtain ⟨b, rfl⟩ := closure_minimal (hUi ▸ image_subset_range F _)
      (isCompact_range F.continuous).isClosed hy.1
    refine hUi.subset (mem_image_of_mem F fun hb => ?_)
    have hb' := hFo.subset (mem_image_of_mem F hb)
    have hr := mem_region.1 (connectedComponentIn_subset _ _ hy.2)
    rcases hmem with h | ⟨y, -, h⟩
    · exact hr.2 _ h hb'
    · exact hr.1 (connectedComponentIn_subset _ _ (h ▸ hb'))
  -- the boundary circle
  have hcirc : ∀ d, IsBoundaryCircle (𝓡∂ 2) d → d = chart '' sphere 0 2 := fun d hd =>
    (isBoundaryCircle_iff.1 hd).trans image_chart_outer.symm
  refine ⟨⟨F.continuous, hFi.injOn, hUi.symm ▸ hcut, hpres, ?_, fun d hd => ?_,
    fun d hd => hFi.injOn, fun d hd => ?_, ?_⟩, hUi⟩
  · exact (finite_singleton _).subset fun d hd => hcirc d hd
  · obtain ⟨γ, hγ, hr⟩ := isSimpleClosedCurve_sphere (0 : ℂ) two_pos
    rw [hcirc d hd]
    have hm : ∀ u, γ u ∈ sphere (0 : ℂ) 2 := fun u => hr.subset (mem_range_self u)
    refine ⟨chart ∘ γ, (Continuous.isClosedEmbedding ((continuousOn_chart.mono
      outer_subset).comp_continuous hγ.continuous hm) fun u v h =>
        hγ.injective (injOn_chart_outer (hm u) (hm v) h)).isEmbedding, ?_⟩
    rw [range_comp, hr]
  · rw [hcirc d hd, himg outer_subset]
    exact hmem
  · rintro _ rfl
    rw [hF' _ (outer_subset hpt)]
    exact hφ.2.2.2.2.2 (by simp [PantsModel.vertices_eq])

end Model

section Twists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [T2Space S] {X : ESurface I S} {M : Marking X} {c : Set S} {φ : ℂ → S}

/-- The image of the image of a class under maps which commute with a third one. -/
theorem mapClass_comm {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {F : C(Y, Z)}
    {f : C(Y, Y)} {g : C(Z, Z)} (h : ∀ y, g (F y) = F (f y)) {x y : Y} {x' y' : Z} (hx : F x = x')
    (hy : F y = y') (hfx : f x = x) (hfy : f y = y) (hgx : g x' = x') (hgy : g y' = y')
    (P : Path.Homotopic.Quotient x y) :
    mapClass g hgx hgy (mapClass F hx hy P) = mapClass F hx hy (mapClass f hfx hfy P) := by
  subst hx hy
  induction P using Path.Homotopic.Quotient.ind with
  | _ p => exact congrArg mk (Path.ext (funext fun t => h (p t)))

/-- The loop around the right hole of the chart. -/
theorem rightTail_chartMap : rightTail chartMap = curveClass.symm := by
  have h : curveClass.symm = rightArc.symm.trans (coreClass.symm.trans rightArc) := by
    rw [curveClass_eq]
    simp only [symm_trans_eq, symm_symm_eq, trans_assoc]
  rw [h, ← mapClass_rightLoop, rightArc, ← mapClass_symm, ← mapClass_trans, ← mapClass_trans]
  rfl

/-- The path through the right hole of the chart. -/
theorem crossing_chartMap :
    crossing chartMap chartMap (chartMap_right.trans chartMap_left.symm) = seamClass := by
  have key : ∀ {x : Body} (hr : chartMap right = x) (hl : chartMap left = x),
      crossing chartMap chartMap (hr.trans hl.symm) =
        (mapClass chartMap hr chartMap_outer (mk rightOuter)).symm.trans
          (mapClass chartMap hl chartMap_outer (mk leftOuter)) := fun hr hl => by
    subst hl
    rfl
  rw [seamClass_eq]
  exact key _ _

/-- The seam lies inside the surface. -/
theorem disjoint_seam : Disjoint seam ((𝓡∂ 2).boundary Body) :=
  disjoint_left.2 fun x hx hb => by
    rw [boundary_eq] at hb
    have h := (abs_le.1 (abs_circle_re_le (toTorus x).1)).2
    rw [coe_toTorus_fst] at h
    have e : (x : ℂ × ℂ).2.re = 0 := by rw [show (x : ℂ × ℂ).2 = Complex.I from hx]; simp
    have h0 : 39 - 13 * (x : ℂ × ℂ).1.re - 38 * (x : ℂ × ℂ).2.re = 0 := hb
    rw [e] at h0
    linarith

/-- **The twists about the curve and the closed seam.**  Left-handed twists about the curve under
the holes of a chart and about the seam between them, supported in the closed chart, change the path
through the right hole by the loop around it, or this loop by the path. -/
theorem exists_chartTwists
    (hφ : IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ) (hc : c ∈ M.curves)
    (hh : ∀ a ∈ pantsHoles, φ '' holeCircle a = c) (ho : ∀ z, ‖z‖ = 2 → φ z ∉ c)
    (hm : ∀ z, IsHole z → φ (Planar.mirror z) = φ z) {Φ : C(closedPants, S)}
    (hΦ : ∀ z : closedPants, Φ z = φ z) (h : Φ right = Φ left) :
    ∃ A B : homeoGroup X.orientation (∅ : Set S),
      IsLeftDehnTwist X.orientation c (HomeoMod.mk A) ∧
      IsLeftDehnTwist X.orientation (φ '' longitude) (HomeoMod.mk B) ∧
      (∀ x ∉ φ '' openHoledDisc 2 pantsHoles ∪ c, (A : S ≃ₜ S) x = x ∧ (B : S ≃ₜ S) x = x) ∧
      ∃ (hA : (A : S ≃ₜ S) (Φ outer) = Φ outer) (hB : (B : S ≃ₜ S) (Φ outer) = Φ outer),
        mapClass ((A : S ≃ₜ S) : C(S, S)) hA hA (crossing Φ Φ h) =
          (rightTail Φ).symm.trans (crossing Φ Φ h) ∧
        mapClass ((A : S ≃ₜ S) : C(S, S)) hA hA (rightTail Φ) = rightTail Φ ∧
        mapClass ((B : S ≃ₜ S) : C(S, S)) hB hB (crossing Φ Φ h) = crossing Φ Φ h ∧
        mapClass ((B : S ≃ₜ S) : C(S, S)) hB hB (rightTail Φ) =
          (rightTail Φ).trans (crossing Φ Φ h) := by
  obtain ⟨F, hF, hπ⟩ := exists_isInnerModel_torus hφ hc hh ho hm
  obtain ⟨a, b, ha, hb, -⟩ := exists_leftTwists
  obtain ⟨A, a₀, hA, ha₀, hAa, hA'⟩ := exists_twist_extend (X := X) hπ disjoint_curve ha
  obtain ⟨B, b₀, hB, hb₀, hBb, hB'⟩ := exists_twist_extend (X := X) hπ disjoint_seam hb
  have hFΦ : ∀ z, F (chartMap z) = Φ z := fun z => (hF z z.2).trans (hΦ z).symm
  have hcc : F '' curve = c := by
    rw [← chart_holes 1 (by simp [pantsHoles]), image_image, ← hh 1 (by simp [pantsHoles])]
    exact image_congr fun z hz => hF z (circle_subset right_mem_circles hz)
  have hsl : F '' seam = φ '' longitude := by
    rw [← image_longitude isStandardChart_chart chart_holes, image_image]
    exact image_congr fun z hz => hF z (PantsPaths.mem_closedPants.2
      (GenusZero.standardSeam_subset (by simp [standardSeams, longitude]) hz))
  have e : F (chart outerPoint) = Φ outer := hFΦ outer
  have hcr : crossing Φ Φ h = mapClass F e e seamClass := by
    rw [← crossing_chartMap]
    exact (mapClass_crossing F hFΦ hFΦ _ h).symm
  have htl : rightTail Φ = mapClass F e e curveClass.symm := by
    rw [← rightTail_chartMap]
    exact (mapClass_map F hFΦ _ _ _ _ _ _ _).symm
  have hAo : (A : S ≃ₜ S) (Φ outer) = Φ outer := by
    rw [← e, hAa]
    exact congrArg F apply_outer
  have hBo : (B : S ≃ₜ S) (Φ outer) = Φ outer := by
    rw [← e, hBb]
    exact congrArg F apply_outer
  refine ⟨A, B, hcc ▸ hA, hsl ▸ hB, fun x hx => ⟨hA' x hx, hB' x hx⟩, hAo, hBo, ?_⟩
  have hA1 : ∀ P : Path.Homotopic.Quotient (chart outerPoint) (chart outerPoint),
      mapClass ((A : S ≃ₜ S) : C(S, S)) hAo hAo (mapClass F e e P) =
        mapClass F e e (loopAction a P) := fun P => by
    rw [← loopAction_eq_of_mk_eq ha₀, loopAction_apply]
    exact mapClass_comm (fun y => hAa y) _ _ _ _ _ _ P
  have hB1 : ∀ P : Path.Homotopic.Quotient (chart outerPoint) (chart outerPoint),
      mapClass ((B : S ≃ₜ S) : C(S, S)) hBo hBo (mapClass F e e P) =
        mapClass F e e (loopAction b P) := fun P => by
    rw [← loopAction_eq_of_mk_eq hb₀, loopAction_apply]
    exact mapClass_comm (fun y => hBb y) _ _ _ _ _ _ P
  obtain ⟨a1, a2⟩ := loopAction_curve ha
  obtain ⟨b1, b2⟩ := loopAction_seam hb
  have hinv : curveClass.symm = (curveClass⁻¹ : FundamentalGroup Body _) := rfl
  rw [hcr, htl, hA1, hA1, hB1, hB1, ← mapClass_symm, ← mapClass_trans, ← mapClass_trans]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [a2, FundamentalGroup.mul_def, symm_symm_eq]
  · rw [hinv, map_inv, a1]
  · rw [b1]
  · rw [hinv, map_inv, b2, mul_inv_rev, inv_inv, FundamentalGroup.mul_def]

end Twists

end AdditionalLemmas.Lego
