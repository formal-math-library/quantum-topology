/-
One pair of pants of a standard marking of a parametrised surface of genus zero, read in the plane.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ModelBoundary
import Canon.Lemmas.BordismPresentation.GenusZero.Param
import Canon.Lemmas.BordismPresentation.GenusZero.PlanarTransport
import Canon.Lemmas.BordismPresentation.GenusZero.Pullback
import Canon.Lemmas.BordismPresentation.GenusZero.Planar.PantsEmbedding
import Canon.Lemmas.Jordan.Mesh

/-!
# The piece inside a curve

Pull the curves of a standard marking back along a parametrisation.  Just inside each of them,
and inside the outer circle, lies a pair of pants of the marking; a standard chart of it, with
the outer circle over the given curve, is the parametrisation after a homeomorphism of the plane.

## Main results

* `BordismPresentation.GenusZero.exists_standardChart_outer`: any circle of a standard chart may
  be made the outer one.
* `BordismPresentation.GenusZero.exists_pieceHomeo`: the piece inside a curve.
* `BordismPresentation.GenusZero.exists_isPieceMap`: the same as a `IsPieceMap`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter Module Jordan Surface

noncomputable section

namespace BordismPresentation.GenusZero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {k : ℕ} {Φ₀ : ℂ → S} {M : Marking X}

omit [FiniteDimensional ℝ E] in
/-- A parametrisation read backwards. -/
theorem IsParam.exists_inverse [T2Space S] (hΦ : IsParam X k Φ₀) :
    ∃ g : S → ℂ, Continuous g ∧ Function.Injective g ∧
      (∀ x, g x ∈ modelDisc k ∧ Φ₀ (g x) = x) ∧ (∀ z ∈ modelDisc k, g (Φ₀ z) = z) ∧
        ∀ A, pullSet k Φ₀ A = g '' A := by
  obtain ⟨e, he⟩ := hΦ.exists_homeomorph
  let g : S → ℂ := fun x => e.symm x
  have hright : ∀ x, g x ∈ modelDisc k ∧ Φ₀ (g x) = x := fun x =>
    ⟨(e.symm x).2, (he _).symm.trans (e.apply_symm_apply x)⟩
  have hleft : ∀ z ∈ modelDisc k, g (Φ₀ z) = z := fun z hz =>
    congrArg Subtype.val ((congrArg e.symm (he ⟨z, hz⟩).symm).trans (e.symm_apply_apply _))
  refine ⟨g, continuous_subtype_val.comp e.symm.continuous, fun x y e => ?_, hright,
    hleft, fun A => Set.ext fun z => ⟨fun hz => ⟨Φ₀ z, hz.2, hleft z hz.1⟩, ?_⟩⟩
  · rw [← (hright x).2, ← (hright y).2, e]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(hright x).1, mem_preimage.2 ((hright x).2.symm ▸ hx)⟩

omit [FiniteDimensional ℝ E] in
/-- A standard chart followed by a symmetry of the standard pair of pants is a standard chart. -/
theorem isStandardChart_comp_symmetry {φ : ℂ → S} (hφ : M.IsStandardChart φ) {ρ : ℂ → ℂ}
    (hc : ContinuousOn ρ (Planar.holedDisc 2 Planar.pantsHoles))
    (hb : BijOn ρ (Planar.holedDisc 2 Planar.pantsHoles) (Planar.holedDisc 2 Planar.pantsHoles))
    (hbo : BijOn ρ (Planar.openHoledDisc 2 Planar.pantsHoles)
      (Planar.openHoledDisc 2 Planar.pantsHoles))
    (ho : ∀ z ∈ Planar.openHoledDisc 2 Planar.pantsHoles, IsOrientationPreservingAt ρ z)
    (hC : ∀ C ∈ Planar.circles 2 Planar.pantsHoles,
      ρ '' C ∈ Planar.circles 2 Planar.pantsHoles)
    (hv : MapsTo ρ (Planar.vertices 2 Planar.pantsHoles) (Planar.vertices 2 Planar.pantsHoles))
    (hs : (fun s => ρ '' s) '' Planar.standardSeams = Planar.standardSeams) :
    M.IsStandardChart (φ ∘ ρ) := by
  obtain ⟨⟨hφc, hφi, hφU, hφo, hφC, hφv⟩, hseams⟩ := hφ
  refine ⟨⟨hφc.comp hc hb.mapsTo, hφi.comp hbo.injOn hbo.mapsTo, ?_,
    fun z hz => (hφo _ (hbo.mapsTo hz)).comp_right (ho z hz), fun C hCm => ⟨?_, ?_⟩,
    hφv.comp hv⟩, ?_⟩
  · rw [image_comp, hbo.image_eq]
    exact hφU
  · exact (hφC _ (hC C hCm)).1.comp
      (hb.injOn.mono fun z hz => mem_pants_iff.2 (Or.inr ⟨C, hCm, hz⟩)) (mapsTo_image ρ C)
  · rw [image_comp]
    exact (hφC _ (hC C hCm)).2
  · rw [image_comp φ ρ, hbo.image_eq, hseams]
    conv_lhs => rw [← hs, image_image]
    simp only [image_comp]

omit [FiniteDimensional ℝ E] in
/-- Any circle of a standard chart may be made the outer circle. -/
theorem exists_standardChart_outer {φ : ℂ → S} (hφ : M.IsStandardChart φ) {C : Set ℂ}
    (hC : C ∈ Planar.circles 2 Planar.pantsHoles) :
    ∃ φ' : ℂ → S, M.IsStandardChart φ' ∧
      φ' '' Planar.openHoledDisc 2 Planar.pantsHoles =
        φ '' Planar.openHoledDisc 2 Planar.pantsHoles ∧ φ' '' sphere 0 2 = φ '' C := by
  obtain ⟨ρ, hc, hb, hbo, ho, h0, h1, h2, v0, v1, v2, hs⟩ := exists_pantsRotation
  have hCρ : ∀ D ∈ Planar.circles 2 Planar.pantsHoles,
      ρ '' D ∈ Planar.circles 2 Planar.pantsHoles := fun D hD => by
    rcases mem_pantsCircles.1 hD with rfl | rfl | rfl
    · exact h0 ▸ mem_pantsCircles.2 (Or.inr (Or.inr rfl))
    · exact h2 ▸ mem_pantsCircles.2 (Or.inl rfl)
    · exact h1 ▸ mem_pantsCircles.2 (Or.inr (Or.inl rfl))
  have hvρ : MapsTo ρ (Planar.vertices 2 Planar.pantsHoles)
      (Planar.vertices 2 Planar.pantsHoles) := by
    rw [PantsModel.vertices_eq]
    rintro z (rfl | rfl | rfl) <;> simp [v0, v1, v2]
  have hρ : ∀ {ψ : ℂ → S}, M.IsStandardChart ψ → M.IsStandardChart (ψ ∘ ρ) :=
    fun hψ => isStandardChart_comp_symmetry hψ hc hb hbo ho hCρ hvρ hs
  rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
  · exact ⟨φ, hφ, rfl, rfl⟩
  · refine ⟨φ ∘ ρ ∘ ρ, hρ (hρ hφ), ?_, ?_⟩
    · rw [image_comp, image_comp, hbo.image_eq, hbo.image_eq]
    · rw [image_comp, image_comp, h0, h1]
  · exact ⟨φ ∘ ρ, hρ hφ, by rw [image_comp, hbo.image_eq], by rw [image_comp, h0]⟩

omit [FiniteDimensional ℝ E] in
/-- A boundary circle of a parametrised surface is the image of a circle of the model. -/
theorem IsParam.exists_circle_of_isBoundaryCircle [T2Space S] (hΦ : IsParam X k Φ₀)
    (hk : 2 ≤ k) {d : Set S} (hd : IsBoundaryCircle I d) :
    ∃ C ∈ modelCircles k, d = Φ₀ '' C := by
  obtain ⟨x, hx, rfl⟩ := hd
  obtain ⟨w, ⟨C, hC, hwC⟩, rfl⟩ : x ∈ Φ₀ '' ⋃₀ modelCircles k := hΦ.boundary_eq ▸ hx
  obtain ⟨y, hy, hye⟩ := hΦ.isBoundaryCircle hk hC
  exact ⟨C, hC, (connectedComponentIn_eq (hye ▸ mem_image_of_mem Φ₀ hwC)).symm.trans hye.symm⟩

/-- The circles of the model and the pulled back curves of a marking. -/
abbrev allCurves (Φ₀ : ℂ → S) (k : ℕ) (M : Marking X) : Set (Set ℂ) :=
  pullSet k Φ₀ '' M.curves ∪ modelCircles k

omit [FiniteDimensional ℝ E] in
/-- The curves which may lie inside another are among all curves. -/
theorem innerCurves_subset :
    pullSet k Φ₀ '' M.curves ∪ holeCircles k ⊆ allCurves Φ₀ k M :=
  union_subset_union_right _ fun _ ⟨_, hi, e⟩ => e ▸ holeCircle_mem_modelCircles hi

omit [FiniteDimensional ℝ E] in
/-- Every curve in the plane is a Jordan curve in the closed outer disc. -/
theorem isJordanCurve_allCurves [T2Space S] (hΦ : IsParam X k Φ₀) (hk : 2 ≤ k) {L : Set ℂ}
    (hL : L ∈ allCurves Φ₀ k M) : IsJordanCurve L ∧ L ⊆ modelDisc k := by
  rcases hL with ⟨c, hc, rfl⟩ | hL
  · obtain ⟨g, hgc, hgi, -, -, hg⟩ := hΦ.exists_inverse
    obtain ⟨γ, hγ, hγr⟩ := M.isSimpleClosedCurve c hc
    refine ⟨?_, inter_subset_left⟩
    rw [hg]
    exact ⟨g ∘ γ, hgc.comp hγ.continuous, hgi.comp hγ.injective, by rw [range_comp, hγr]⟩
  · refine ⟨?_, circle_subset_modelDisc hk hL⟩
    rcases mem_modelCircles.1 hL with rfl | ⟨i, -, rfl⟩
    · exact isJordanCurve_sphere (nodeRadius_pos (by omega))
    · exact GenusTwo.isJordanCurve_sphere_center _ (by norm_num)

omit [FiniteDimensional ℝ E] in
/-- Different curves in the plane are disjoint. -/
theorem pairwiseDisjoint_allCurves (hΦ : IsParam X k Φ₀) (hk : 2 ≤ k) :
    (allCurves Φ₀ k M).PairwiseDisjoint id := by
  have hmix : ∀ c ∈ M.curves, ∀ C ∈ modelCircles k, Disjoint (pullSet k Φ₀ c) C :=
    fun c hc C hC => disjoint_left.2 fun z hz hzC =>
      disjoint_left.1 (modelDisc_eq k hk).2 (pullSet_curve_subset hΦ hk hc hz) ⟨C, hC, hzC⟩
  rintro L (⟨c, hc, rfl⟩ | hL) L' (⟨c', hc', rfl⟩ | hL') hne
  · have hcc : c ≠ c' := fun e => hne (e ▸ rfl)
    exact disjoint_left.2 fun z hz hz' =>
      disjoint_left.1 (M.pairwise_disjoint hc hc' hcc) hz.2 hz'.2
  · exact hmix c hc _ hL'
  · exact (hmix c' hc' _ hL).symm
  · exact disjoint_modelCircles hk hL hL' hne

omit [FiniteDimensional ℝ E] in
/-- A standard chart of a piece, read in the plane. -/
theorem isStandardChart_pull [T2Space S] (hΦ : IsParam X k Φ₀) (hk : 2 ≤ k) {g : S → ℂ}
    (hgc : Continuous g) (hright : ∀ x, g x ∈ modelDisc k ∧ Φ₀ (g x) = x)
    (hleft : ∀ z ∈ modelDisc k, g (Φ₀ z) = z) (hg : ∀ A, pullSet k Φ₀ A = g '' A)
    {φ : ℂ → S} (hφ : M.IsStandardChart φ) :
    ContinuousOn (g ∘ φ) (Planar.holedDisc 2 Planar.pantsHoles) ∧
      InjOn (g ∘ φ) (Planar.holedDisc 2 Planar.pantsHoles) ∧
      (∀ C ∈ Planar.circles 2 Planar.pantsHoles, (g ∘ φ) '' C ∈ allCurves Φ₀ k M) ∧
      IsPreconnected ((g ∘ φ) '' Planar.openHoledDisc 2 Planar.pantsHoles) ∧
      (∀ L ∈ allCurves Φ₀ k M,
        Disjoint ((g ∘ φ) '' Planar.openHoledDisc 2 Planar.pantsHoles) L) := by
  obtain ⟨⟨hc, hinj, hU, -, hC, -⟩, -⟩ := hφ
  have hgi : Function.Injective g := fun x y e => by rw [← (hright x).2, ← (hright y).2, e]
  have hcf : ContinuousOn (g ∘ φ) (Planar.holedDisc 2 Planar.pantsHoles) :=
    hgc.comp_continuousOn hc
  have hoff : ∀ y ∈ φ '' Planar.openHoledDisc 2 Planar.pantsHoles,
      y ∉ I.boundary S ∪ ⋃₀ M.curves := by
    obtain ⟨x, -, e⟩ := hU
    rw [e]
    exact fun y hy => connectedComponentIn_subset _ _ hy
  have hdisj : ∀ L ∈ allCurves Φ₀ k M,
      Disjoint ((g ∘ φ) '' Planar.openHoledDisc 2 Planar.pantsHoles) L := by
    intro L hL
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzL
    have h := hoff _ (mem_image_of_mem φ hz)
    rcases hL with ⟨c, hc', rfl⟩ | hL
    · exact h (Or.inr ⟨c, hc', (hright (φ z)).2 ▸ hzL.2⟩)
    · refine h (Or.inl ?_)
      rw [← (hright (φ z)).2, hΦ.boundary_eq]
      exact mem_image_of_mem _ ⟨L, hL, hzL⟩
  have hCm : ∀ C ∈ Planar.circles 2 Planar.pantsHoles, (g ∘ φ) '' C ∈ allCurves Φ₀ k M := by
    intro C hCC
    rw [image_comp]
    rcases (hC C hCC).2 with h | h
    · exact Or.inl ⟨_, h, hg _⟩
    · obtain ⟨D, hD, e⟩ := hΦ.exists_circle_of_isBoundaryCircle hk h
      refine Or.inr ?_
      rw [e, image_image]
      rw [image_congr fun z hz => hleft z (circle_subset_modelDisc hk hD hz), image_id']
      exact hD
  exact ⟨hcf, injOn_pants hcf (hgi.comp_injOn hinj) (pairwiseDisjoint_allCurves hΦ hk)
    (fun L hL => (isJordanCurve_allCurves hΦ hk hL).1) hdisj
    (fun C hCC => ⟨hgi.comp_injOn (hC C hCC).1, hCm C hCC⟩), hCm,
    (PantsModel.inner_eq ▸ PantsModel.isPreconnected_inner).image _
      (hcf.mono (openHoledDisc_subset _ _)), hdisj⟩

/-- **The piece inside a curve.**  Let `J` be the outer circle of the model or a pulled back curve
of a standard marking.  A homeomorphism `H` of the plane, preserving orientation, carries the
outer circle of the standard pants onto `J` so that `Φ₀ ∘ H` is a standard chart of the piece
just inside `J`; every curve or seam inside `J` is one of this piece or lies in one of the two
cells which it leaves. -/
theorem exists_pieceHomeo [T2Space S] (hΦ : IsParam X k Φ₀) (hk : 2 ≤ k) (hM : M.IsStandard)
    {J : Set ℂ} (hJ : J = sphere 0 (nodeRadius k) ∨ J ∈ pullSet k Φ₀ '' M.curves) :
    ∃ T : ℂ ≃ₜ ℂ, (∀ z, IsOrientationPreservingAt T z) ∧ T '' sphere 0 2 = J ∧
      inside J = T '' ball 0 2 ∧
      T '' sphere (-1) (1 / 2) ∈ pullSet k Φ₀ '' M.curves ∪ holeCircles k ∧
      T '' sphere 1 (1 / 2) ∈ pullSet k Φ₀ '' M.curves ∪ holeCircles k ∧
      T '' Planar.holedDisc 2 Planar.pantsHoles ⊆ modelDisc k ∧
      M.IsStandardChart (Φ₀ ∘ T) ∧
      (∀ L ∈ pullSet k Φ₀ '' M.curves ∪ holeCircles k, L ⊆ T '' ball 0 2 →
        L = T '' sphere (-1) (1 / 2) ∨ L = T '' sphere 1 (1 / 2) ∨
          L ⊆ T '' ball (-1) (1 / 2) ∨ L ⊆ T '' ball 1 (1 / 2)) ∧
      ∀ A ∈ M.seams, (pullSet k Φ₀ A ∩ T '' ball 0 2).Nonempty →
        A ∈ (fun s => (Φ₀ ∘ T) '' s) '' Planar.standardSeams ∨
          pullSet k Φ₀ A ⊆ T '' closedBall (-1) (1 / 2) ∨
          pullSet k Φ₀ A ⊆ T '' closedBall 1 (1 / 2) := by
  obtain ⟨g, hgc, hgi, hright, hleft, hg⟩ := hΦ.exists_inverse
  have hR := nodeRadius_pos (m := k) (by omega)
  have hJall : J ∈ allCurves Φ₀ k M := hJ.symm.imp id fun e => mem_modelCircles.2 (Or.inl e)
  obtain ⟨hJc, hJsub⟩ := isJordanCurve_allCurves hΦ hk hJall
  have hdisjC := pairwiseDisjoint_allCurves (M := M) hΦ hk
  -- the inside of a curve lies in the open outer disc
  have hball : inside J ⊆ ball 0 (nodeRadius k) := by
    rw [← interior_closedBall (0 : ℂ) hR.ne']
    refine interior_maximal (fun y hy => by_contra fun h => ?_) hJc.isOpen_inside
    exact disjoint_left.1 (disjoint_inside_outside J) hy
      (compl_closedBall_subset_outside (fun z hz => (hJsub hz).1) h)
  -- a point of the cut model next to `J`, inside it
  obtain ⟨x, hx⟩ := hJc.nonempty
  have hholes : x ∉ ⋃ i ∈ Finset.range k, closedBall (holeCentre k i) (1 / 2) := by
    intro h
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 h
    rcases hJ with rfl | ⟨c, hc, rfl⟩
    · have := norm_holeCentre_add_lt hk (Finset.mem_range.1 hi)
      have := mem_closedBall_iff_norm.1 hxi
      linarith [norm_le_norm_sub_add x (holeCentre k i), mem_sphere_zero_iff_norm.1 hx]
    · exact (pullSet_curve_subset hΦ hk hc hx).2
        (mem_iUnion₂.2 ⟨_, mem_holeCentres.2 ⟨i, Finset.mem_range.1 hi, rfl⟩, hxi⟩)
  have hfin : (allCurves Φ₀ k M).Finite :=
    (M.finite_curves.image _).union (((Finset.finite_toSet _).image _).insert _)
  have hnear : ∀ᶠ y in 𝓝 x, y ∉ (⋃ i ∈ Finset.range k, closedBall (holeCentre k i) (1 / 2)) ∧
      ∀ L ∈ allCurves Φ₀ k M, y ∈ L → L = J := by
    have h1 : ∀ᶠ y in 𝓝 x, y ∉ ⋃ i ∈ Finset.range k, closedBall (holeCentre k i) (1 / 2) :=
      (isClosed_biUnion_finset fun _ _ => isClosed_closedBall).isOpen_compl.mem_nhds hholes
    refine h1.and ((eventually_all_finite hfin).2 fun L hL => ?_)
    by_cases hLJ : L = J
    · exact Eventually.of_forall fun _ _ => hLJ
    · have hc := (isJordanCurve_allCurves hΦ hk hL).1.isCompact.isClosed
      filter_upwards [hc.isOpen_compl.mem_nhds fun h =>
        disjoint_left.1 (hdisjC hL hJall hLJ) h hx] with y hy h
      exact absurd h hy
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  obtain ⟨y, hyB, hyJ⟩ := mem_closure_iff_nhds.1
    (show x ∈ closure (inside J) by rw [hJc.closure_inside]; exact Or.inr hx) _
    (ball_mem_nhds x hε)
  obtain ⟨hyh, hyL⟩ := hnear y hyB
  have hyM : y ∈ modelRegion k := by
    refine ⟨hball hyJ, fun h => hyh ?_⟩
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 h
    obtain ⟨i, hi, rfl⟩ := mem_holeCentres.1 hc
    exact mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, hyc⟩
  have hyD : y ∈ modelDisc k := openHoledDisc_subset _ _ hyM
  obtain ⟨φ, hφ, hyφ⟩ := hM (Φ₀ y) (by
    rintro (h | ⟨c, hc, h⟩)
    · exact (hΦ.apply_mem_boundary_iff hk hyD).1 h hyM
    · exact hyJ.1 (hyL _ (Or.inl ⟨c, hc, rfl⟩) ⟨hyD, h⟩ ▸ ⟨hyD, h⟩))
  -- `J` is one of the three circles of this piece
  obtain ⟨hfc, hfi, hfC, hfW, hfd⟩ := isStandardChart_pull hΦ hk hgc hright hleft hg hφ
  have hyW : y ∈ (g ∘ φ) '' Planar.openHoledDisc 2 Planar.pantsHoles := by
    rw [image_comp]
    exact ⟨Φ₀ y, hyφ, hleft y hyD⟩
  obtain ⟨C₀, hC₀, hC₀J⟩ : ∃ C ∈ Planar.circles 2 Planar.pantsHoles, (g ∘ φ) '' C = J := by
    by_contra hno
    simp only [not_exists, not_and] at hno
    set G := (g ∘ φ) '' Planar.openHoledDisc 2 Planar.pantsHoles with hG
    have hGo : IsOpen G := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl
      (isOpen_openHoledDisc _ _) (hfc.mono (openHoledDisc_subset _ _))
      (hfi.mono (openHoledDisc_subset _ _))
    have hcl : closure G ⊆ (g ∘ φ) '' Planar.holedDisc 2 Planar.pantsHoles :=
      closure_minimal (image_mono (openHoledDisc_subset _ _))
        ((isCompact_holedDisc _ _).image_of_continuousOn hfc).isClosed
    have hsub : ball x ε ⊆ G := by
      refine (isPreconnected_ball (x := x) (r := ε)).subset_left_of_subset_union hGo
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure)
        (fun v hv => ?_) ⟨y, hyB, hyW⟩
      by_cases hvG : v ∈ closure G
      · obtain ⟨z, hz, rfl⟩ := hcl hvG
        rcases mem_pants_iff.1 hz with h | ⟨C, hC, hzC⟩
        · exact Or.inl (mem_image_of_mem _ h)
        · exact absurd ((hnear _ hv).2 _ (hfC C hC) (mem_image_of_mem _ hzC)) (hno C hC)
      · exact Or.inr hvG
    exact disjoint_left.1 (hfd J hJall) (hsub (mem_ball_self hε)) hx
  -- make it the outer one and extend to the plane
  obtain ⟨ψ, hψ, hψW, hψ0⟩ := exists_standardChart_outer hφ hC₀
  obtain ⟨hfc', hfi', hfC', hfW', hfd'⟩ := isStandardChart_pull hΦ hk hgc hright hleft hg hψ
  have h0J : (g ∘ ψ) '' sphere 0 2 = J := by rw [image_comp, hψ0, ← image_comp, hC₀J]
  have hins : (g ∘ ψ) '' Planar.openHoledDisc 2 Planar.pantsHoles ⊆
      inside ((g ∘ ψ) '' sphere 0 2) := by
    rw [h0J]
    refine subset_inside_of_isPreconnected hfW' (hfd' J hJall) ?_ hyJ
    rwa [image_comp, hψW, ← image_comp]
  obtain ⟨T, hT⟩ := exists_homeomorph_extend hfc' hfi' hins
  have hsph : ∀ C ∈ Planar.circles 2 Planar.pantsHoles, T '' C = (g ∘ ψ) '' C := fun C hC =>
    image_congr fun z hz => hT (mem_pants_iff.2 (Or.inr ⟨C, hC, hz⟩))
  have hm0 := mem_pantsCircles.2 (Or.inl (rfl : sphere (0 : ℂ) 2 = sphere 0 2))
  have hml := mem_pantsCircles.2 (Or.inr (Or.inl (rfl : sphere (-1 : ℂ) (1 / 2) = sphere _ _)))
  have hmr := mem_pantsCircles.2 (Or.inr (Or.inr (rfl : sphere (1 : ℂ) (1 / 2) = sphere _ _)))
  have hT0 : T '' sphere 0 2 = J := (hsph _ hm0).trans h0J
  have hTin : inside J = T '' ball 0 2 := by
    rw [← hT0, inside_image, inside_sphere two_pos]
  have hTW : T '' Planar.openHoledDisc 2 Planar.pantsHoles =
      (g ∘ ψ) '' Planar.openHoledDisc 2 Planar.pantsHoles :=
    image_congr fun z hz => hT (openHoledDisc_subset _ _ hz)
  have hΦT : EqOn (Φ₀ ∘ T) ψ (Planar.holedDisc 2 Planar.pantsHoles) := fun z hz => by
    rw [Function.comp_apply, hT hz]
    exact (hright _).2
  have hchart : M.IsStandardChart (Φ₀ ∘ T) := by
    obtain ⟨⟨hc, hi, hU, ho, hC, hv⟩, hs⟩ := hψ
    have hW : EqOn (Φ₀ ∘ T) ψ (Planar.openHoledDisc 2 Planar.pantsHoles) :=
      hΦT.mono (openHoledDisc_subset _ _)
    refine ⟨⟨hc.congr hΦT, hi.congr hW.symm, hW.image_eq ▸ hU, fun z hz => ?_, fun C hCm => ?_,
      fun z hz => ?_⟩, ?_⟩
    · exact (ho z hz).congr
        (Filter.eventually_of_mem ((isOpen_openHoledDisc _ _).mem_nhds hz) fun w hw => (hW hw).symm)
    · have hCeq : EqOn (Φ₀ ∘ T) ψ C := hΦT.mono fun z hz => mem_pants_iff.2 (Or.inr ⟨C, hCm, hz⟩)
      exact ⟨(hC C hCm).1.congr hCeq.symm, hCeq.image_eq ▸ (hC C hCm).2⟩
    · rw [hΦT (PantsModel.carrier_eq ▸ (PantsModel.vertices_subset hz).1)]
      exact hv hz
    · rw [hW.image_eq, hs]
      exact image_congr fun s hs' => (hΦT.mono
        ((PantsModel.seams_subset Planar.isPantsSeams_standardSeams hs').1.trans
          PantsModel.carrier_eq.subset)).image_eq.symm
  have hinner : ∀ C ∈ Planar.circles 2 Planar.pantsHoles, Disjoint (T '' C) J →
      T '' C ∈ pullSet k Φ₀ '' M.curves ∪ holeCircles k := by
    intro C hC hd
    rw [hsph C hC] at hd ⊢
    rcases hfC' C hC with h | h
    · exact Or.inl h
    · rcases mem_modelCircles.1 h with e | ⟨i, hi, e⟩
      · exfalso
        obtain ⟨z, hz⟩ := (isJordanCurve_allCurves hΦ hk (hfC' C hC)).1.nonempty
        have hzc : z ∈ closure (inside J) := by
          obtain ⟨w, hw, rfl⟩ := hz
          have hwP : w ∈ Planar.holedDisc 2 Planar.pantsHoles :=
            mem_pants_iff.2 (Or.inr ⟨C, hC, hw⟩)
          exact closure_mono (h0J ▸ hins) (((hfc' w hwP).mono
            (openHoledDisc_subset _ _)).mem_closure_image (closure_pants ▸ hwP))
        rw [hJc.closure_inside] at hzc
        rcases hzc with h' | h'
        · exact (mem_ball_zero_iff.1 (hball h')).ne (mem_sphere_zero_iff_norm.1 (e ▸ hz))
        · exact disjoint_left.1 hd hz h'
      · exact Or.inr ⟨i, hi, e.symm⟩
  have hJdis : ∀ C ∈ Planar.circles 2 Planar.pantsHoles, C ≠ sphere 0 2 → Disjoint (T '' C) J :=
    fun C hC hne => hT0 ▸ (disjoint_image_iff T.injective).2
      (disjoint_left.2 fun z hz hz' => hne (eq_of_mem_pantsCircles hC hm0 hz hz'))
  have hnel : sphere (-1 : ℂ) (1 / 2) ≠ sphere 0 2 := fun e => by
    have : (-1 + (1 / 2 : ℝ) : ℂ) ∈ sphere (0 : ℂ) 2 := e ▸ by norm_num
    norm_num at this
  have hner : sphere (1 : ℂ) (1 / 2) ≠ sphere 0 2 := fun e => by
    have : (1 + (1 / 2 : ℝ) : ℂ) ∈ sphere (0 : ℂ) 2 := e ▸ by norm_num
    norm_num at this
  -- everything inside `J` off this piece is in one of the two cells
  have hsplit : ∀ G : Set ℂ, IsPreconnected G → G ⊆ T '' ball 0 2 →
      Disjoint G (T '' Planar.holedDisc 2 Planar.pantsHoles) →
      G ⊆ T '' ball (-1) (1 / 2) ∨ G ⊆ T '' ball 1 (1 / 2) := by
    intro G hG hGJ hGW
    have hcov : T '' ball 0 2 ⊆
        (T '' ball (-1) (1 / 2) ∪ T '' ball 1 (1 / 2)) ∪
          T '' Planar.holedDisc 2 Planar.pantsHoles := by
      rintro _ ⟨z, hz, rfl⟩
      by_cases h : z ∈ Planar.holedDisc 2 Planar.pantsHoles
      · exact Or.inr (mem_image_of_mem _ h)
      · obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1
          (not_not.1 fun h' => h ⟨ball_subset_closedBall hz, h'⟩)
        simp only [Planar.pantsHoles, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        exacts [Or.inl (Or.inl (mem_image_of_mem _ hzc)), Or.inl (Or.inr (mem_image_of_mem _ hzc))]
    refine hG.subset_or_subset (T.isOpenMap _ isOpen_ball) (T.isOpenMap _ isOpen_ball)
      ((disjoint_image_iff T.injective).2 (ball_disjoint_ball ?_))
      fun v hv => (hcov (hGJ hv)).resolve_right (disjoint_left.1 hGW hv)
    norm_num [dist_eq_norm]
  have hPmem : ∀ v ∈ T '' Planar.holedDisc 2 Planar.pantsHoles,
      v ∈ T '' Planar.openHoledDisc 2 Planar.pantsHoles ∨
        ∃ C ∈ Planar.circles 2 Planar.pantsHoles, v ∈ T '' C := by
    rintro _ ⟨z, hz, rfl⟩
    exact (mem_pants_iff.1 hz).imp (mem_image_of_mem _) fun ⟨C, hC, h⟩ =>
      ⟨C, hC, mem_image_of_mem _ h⟩
  refine ⟨T, fun z => ?_, hT0, hTin, hinner _ hml (hJdis _ hml hnel),
    hinner _ hmr (hJdis _ hmr hner), ?_, hchart, fun L hL hLJ => ?_, fun A hA hAJ => ?_⟩
  · obtain ⟨z₀, hz₀⟩ : (Planar.openHoledDisc 2 Planar.pantsHoles).Nonempty :=
      let ⟨_, h⟩ := hyW; let ⟨h', _⟩ := h; ⟨_, h'⟩
    refine LocalDegree.isOrientationPreservingAt_of_isPreconnected
      (by rw [Complex.finrank_real_complex]) isOpen_univ T.continuous.continuousOn
      T.injective.injOn isPreconnected_univ Subset.rfl (mem_univ z₀) (mem_univ z) ?_
    have hTz : T z₀ ∈ modelRegion k := by
      by_contra hn
      have hmem : T z₀ ∈ modelDisc k := hT (openHoledDisc_subset _ _ hz₀) ▸ (hright _).1
      obtain ⟨D, hD, hzD⟩ : T z₀ ∈ ⋃₀ modelCircles k :=
        ((modelDisc_eq k hk).1 ▸ hmem).resolve_left hn
      exact disjoint_left.1 (hfd' D (Or.inr hD)) (hTW ▸ mem_image_of_mem T hz₀) hzD
    exact (preservesOrientationAt_comp_iff (hΦ.preserves _ hTz) isOpen_univ
      T.continuous.continuousOn T.injective.injOn (mem_univ z₀)).1 (hchart.1.2.2.2.1 z₀ hz₀)
  · rintro _ ⟨z, hz, rfl⟩
    exact hT hz ▸ (hright _).1
  · have hLall := innerCurves_subset hL
    by_cases h1 : ∃ C ∈ Planar.circles 2 Planar.pantsHoles, (L ∩ T '' C).Nonempty
    · obtain ⟨C, hC, v, hvL, hvC⟩ := h1
      have e : L = T '' C :=
        hdisjC.elim_set hLall (hsph C hC ▸ hfC' C hC) v hvL hvC
      rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
      · exfalso
        obtain ⟨w, hw⟩ := (isJordanCurve_allCurves hΦ hk hLall).1.nonempty
        have := hLJ hw
        rw [← hTin] at this
        exact this.1 (hT0 ▸ e ▸ hw)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · refine Or.inr (Or.inr (hsplit L ?_ hLJ (disjoint_left.2 fun v hvL hv => ?_)))
      · obtain ⟨γ, hγ, -, rfl⟩ := (isJordanCurve_allCurves hΦ hk hLall).1
        exact isPreconnected_range hγ
      · rcases hPmem v hv with h | ⟨C, hC, h⟩
        · exact disjoint_left.1 (hfd' L hLall) (hTW ▸ h) hvL
        · exact h1 ⟨C, hC, v, hvL, h⟩
  · obtain ⟨a, haA, haU⟩ := M.seam_meets A hA
    obtain ⟨χ, hχ, haχ⟩ := hM a haU
    have hAin : A ∈ seamsIn M.seams (χ '' Planar.openHoledDisc 2 Planar.pantsHoles) :=
      ⟨hA, a, haA, haχ⟩
    rw [hχ.2] at hAin
    obtain ⟨s, hs, rfl⟩ := hAin
    have hsub := PantsModel.seams_subset Planar.isPantsSeams_standardSeams hs
    by_cases hin : (g '' (χ '' s) ∩ T '' Planar.openHoledDisc 2 Planar.pantsHoles).Nonempty
    · left
      obtain ⟨v, ⟨b, hb, rfl⟩, z, hz, e⟩ := hin
      have hbz : b = (Φ₀ ∘ T) z := by rw [Function.comp_apply, e, (hright b).2]
      rw [← hchart.2]
      exact ⟨hA, b, hb, z, hz, hbz.symm⟩
    · right
      obtain ⟨hχc, hχi, hχC, hχW, hχd⟩ := isStandardChart_pull hΦ hk hgc hright hleft hg hχ
      set G := (g ∘ χ) '' Planar.openHoledDisc 2 Planar.pantsHoles with hG
      have hclG : g '' (χ '' s) ⊆ closure G := by
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        have huP : u ∈ Planar.holedDisc 2 Planar.pantsHoles := PantsModel.carrier_eq ▸ hsub.1 hu
        exact ((hχc u huP).mono (openHoledDisc_subset _ _)).mem_closure_image
          (closure_pants ▸ huP)
      have hGd : Disjoint G (T '' Planar.holedDisc 2 Planar.pantsHoles) := by
        refine disjoint_left.2 fun v hv hv' => ?_
        rcases hPmem v hv' with ⟨z, hz, e⟩ | ⟨C, hC, h⟩
        · -- then the two pieces coincide and the seam meets this one
          obtain ⟨u, hu, rfl⟩ := hv
          have hp : (Φ₀ ∘ T) z = χ u := by
            rw [Function.comp_apply, e]; exact (hright _).2
          obtain ⟨p, -, hp1⟩ := hχ.1.2.2.1
          obtain ⟨q, -, hq1⟩ := hchart.1.2.2.1
          have hUU : χ '' Planar.openHoledDisc 2 Planar.pantsHoles =
              (Φ₀ ∘ T) '' Planar.openHoledDisc 2 Planar.pantsHoles := by
            rw [hp1, hq1]
            refine (connectedComponentIn_eq (y := χ u) ?_).trans
              (connectedComponentIn_eq ?_).symm
            · exact hp1 ▸ mem_image_of_mem χ hu
            · exact hq1 ▸ hp ▸ mem_image_of_mem (Φ₀ ∘ T) hz
          obtain ⟨w, hw, e'⟩ := hUU ▸ haχ
          refine hin ⟨g a, mem_image_of_mem g haA, w, hw, ?_⟩
          rw [← e', Function.comp_apply, hleft]
          exact hT (openHoledDisc_subset _ _ hw) ▸ (hright _).1
        · exact disjoint_left.1 (hχd _ (hsph C hC ▸ hfC' C hC)) hv h
      have hGJ : G ⊆ T '' ball 0 2 := by
        rw [← hTin]
        obtain ⟨v, hvA, hvJ⟩ := hAJ
        rw [hg] at hvA
        rw [← hTin] at hvJ
        obtain ⟨w, hwG, hw⟩ := mem_closure_iff_nhds.1 (hclG hvA) _
          (hJc.isOpen_inside.mem_nhds hvJ)
        exact subset_inside_of_isPreconnected hχW (hχd J hJall) hw hwG
      rw [hg]
      rcases hsplit G hχW hGJ hGd with h | h
      · left
        refine hclG.trans ((closure_mono h).trans ?_)
        rw [← T.image_closure, closure_ball _ (by norm_num)]
      · right
        refine hclG.trans ((closure_mono h).trans ?_)
        rw [← T.image_closure, closure_ball _ (by norm_num)]

/-- **The piece inside a curve as a piece map.** -/
theorem exists_isPieceMap [T2Space S] (hΦ : IsParam X k Φ₀) (hk : 2 ≤ k) (hM : M.IsStandard)
    {J : Set ℂ} (hJ : J ∈ nodeCurves k Φ₀ M) : ∃ T : ℂ ≃ₜ ℂ, IsPieceMap k Φ₀ M J T := by
  obtain ⟨T, ho, h0, hin, hl, hr, hsub, hchart, hL, hA⟩ := exists_pieceHomeo hΦ hk hM hJ
  have hJall : J ∈ allCurves Φ₀ k M :=
    hJ.symm.imp id fun e => mem_modelCircles.2 (Or.inl e)
  have hTs : ∀ A ∈ Planar.standardSeams, T '' A ⊆ modelDisc k := fun A hA =>
    (image_mono ((PantsModel.seams_subset Planar.isPantsSeams_standardSeams hA).1.trans
      PantsModel.carrier_eq.subset)).trans hsub
  have hseam : ∀ A ∈ Planar.standardSeams, pullSet k Φ₀ ((Φ₀ ∘ T) '' A) = T '' A := fun A hA => by
    rw [image_comp, pullSet_image hΦ (hTs A hA)]
  have hcirc : ∀ {v : ℂ}, v ∈ T '' closedBall 0 2 → v ∉ J → v ∈ T '' ball 0 2 := by
    rintro _ ⟨z, hz, rfl⟩ hv
    refine mem_image_of_mem _ (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne ?_))
    exact fun e => hv (h0 ▸ mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 e))
  refine ⟨T, ho, h0, fun c hc => ?_, fun z hz => ?_, fun A hA' => ?_, fun K hK hKJ => ?_,
    fun A hA' hAJ => ?_⟩
  · simp only [Planar.pantsHoles, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    exacts [hl.imp (fun h => Or.inr h) id, hr.imp (fun h => Or.inr h) id]
  · exact ⟨hsub (mem_image_of_mem _
      (PantsModel.carrier_eq.subset (PantsModel.vertices_subset hz).1)), hchart.1.2.2.2.2.2 hz⟩
  · exact ⟨(Φ₀ ∘ T) '' A, (hchart.2.symm.subset ⟨A, hA', rfl⟩).1, hseam A hA'⟩
  · by_cases hKJ' : K = J
    · exact Or.inl hKJ'
    have hKall : K ∈ allCurves Φ₀ k M := hK.elim
      (fun h => h.symm.imp id fun e => mem_modelCircles.2 (Or.inl e))
      fun h => innerCurves_subset (Or.inr h)
    have hKball : K ⊆ T '' ball 0 2 := fun v hv => hcirc (hKJ hv) fun h =>
      disjoint_left.1 (pairwiseDisjoint_allCurves hΦ hk hKall hJall hKJ') hv h
    refine Or.inr ?_
    rcases hK with (e | hK) | hK
    · exfalso
      obtain ⟨v, hv⟩ := (isJordanCurve_allCurves hΦ hk hKall).1.nonempty
      have hvR : ‖v‖ = nodeRadius k := mem_sphere_zero_iff_norm.1 (e ▸ hv)
      have h1 : inside J ⊆ closedBall 0 (nodeRadius k) := fun y hy => by_contra fun h =>
        disjoint_left.1 (disjoint_inside_outside J) hy (compl_closedBall_subset_outside
          (fun z hz => ((isJordanCurve_allCurves hΦ hk hJall).2 hz).1) h)
      have h2 := interior_maximal h1 (isJordanCurve_allCurves hΦ hk hJall).1.isOpen_inside
      rw [interior_closedBall _ (nodeRadius_pos (by omega)).ne'] at h2
      exact (mem_ball_zero_iff.1 (h2 (hin ▸ hKball hv))).ne hvR
    all_goals
      rcases hL K (by first | exact Or.inl hK | exact Or.inr hK) hKball with e | e | e | e
      · exact ⟨-1, by simp [Planar.pantsHoles], e ▸ image_mono sphere_subset_closedBall⟩
      · exact ⟨1, by simp [Planar.pantsHoles], e ▸ image_mono sphere_subset_closedBall⟩
      · exact ⟨-1, by simp [Planar.pantsHoles], e.trans (image_mono ball_subset_closedBall)⟩
      · exact ⟨1, by simp [Planar.pantsHoles], e.trans (image_mono ball_subset_closedBall)⟩
  · obtain ⟨A', hA', rfl⟩ := hA'
    obtain ⟨a, haA, haU⟩ := M.seam_meets A' hA'
    obtain ⟨v, hv, rfl⟩ := (image_pullSet hΦ A').symm.subset haA
    have hvJ : v ∉ J := by
      rcases hJall with ⟨c, hc, rfl⟩ | hC
      · exact fun h => haU (Or.inr ⟨c, hc, h.2⟩)
      · exact fun h => haU (Or.inl ((hΦ.boundary_eq).symm ▸ mem_image_of_mem _ ⟨J, hC, h⟩))
    rcases hA A' hA' ⟨v, hv, hcirc (hAJ hv) hvJ⟩ with ⟨s, hs, rfl⟩ | h | h
    · exact Or.inl ⟨s, hs, hseam s hs⟩
    · exact Or.inr ⟨-1, by simp [Planar.pantsHoles], h⟩
    · exact Or.inr ⟨1, by simp [Planar.pantsHoles], h⟩

end BordismPresentation.GenusZero
