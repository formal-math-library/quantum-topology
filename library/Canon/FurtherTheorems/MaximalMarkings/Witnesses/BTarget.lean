/-
The target of a B-move.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Rigid
import Canon.FurtherTheorems.MaximalMarkings.Witnesses.DrawnStars
import Canon.FurtherTheorems.MaximalMarkings.Witnesses.WideTwist

/-!
# The target of a B-move

Two charts which draw the same marking below a row of holes, and its distinguished edge from the
outer circle, differ by an isotopy of the surface and a homeomorphism near the circles.  The half
twist may be chosen so that it keeps the lower half near the circles.  So the half twists in both
charts lead to isotopic markings.

## Main results

* `FurtherTheorems.MaximalMarkings.equiv_of_halfTwist`: the half twists in two charts.
* `FurtherTheorems.MaximalMarkings.IsBMove.equiv`: a B-move is determined by its trinion.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {M N : Marking X} {φ : ℂ → S} {U : Set S}

/-- A homeomorphism which moves only points of a piece changes the marking only there. -/
theorem agreeOutside_image_self [FiniteDimensional ℝ E] (hU : IsCutComponent I M.curves U)
    {k : homeoGroup X.orientation (∅ : Set S)} (hk : ∀ x ∉ U, (k : S ≃ₜ S) x = x) :
    (k : S ≃ₜ S) '' U = U ∧ Marking.AgreeOutside U M (image k M) ∧
      IsCutComponent I (image k M).curves U := by
  have hfix {B : Set S} (hB : ¬ (B ∩ U).Nonempty) : (k : S ≃ₜ S) '' B = B :=
    (image_congr fun x hx => hk x fun h => hB ⟨x, hx, h⟩).trans (image_id' B)
  have hkU : (k : S ≃ₜ S) '' U = U := by
    rw [← compl_inj_iff, ← (k : S ≃ₜ S).image_compl]
    exact hfix fun h => h.some_mem.1 h.some_mem.2
  have hoff (F : Set (Set S)) : (fun B => (k : S ≃ₜ S) '' B) '' F \
      seamsIn ((fun B => (k : S ≃ₜ S) '' B) '' F) U = F \ seamsIn F U := by
    nth_rw 1 [← hkU]
    rw [seamsIn_image, ← image_sdiff (k : S ≃ₜ S).injective.image_injective]
    exact (image_congr fun B hB => hfix fun h => hB.2 ⟨hB.1, h⟩).trans (image_id' _)
  have hcU {c : Set S} (hc : c ∈ M.curves) : ¬ (c ∩ U).Nonempty := fun ⟨x, hx, hxU⟩ =>
    (mem_region.1 (subset_region hU hxU)).2 c hc hx
  have hc : (image k M).curves = M.curves :=
    (curves_image k M).trans ((image_congr fun c hc => hfix (hcU hc)).trans (image_id _))
  have hp : (image k M).points = M.points := (points_image k M).trans (hfix fun ⟨x, hx, hxU⟩ =>
    let ⟨c, hc, hxc⟩ := M.points_subset hx
    hcU hc ⟨x, hxc, hxU⟩)
  exact ⟨hkU, ⟨⟨_, Subset.rfl, hU⟩, ⟨_, hc.superset, hU⟩, by rw [hc], by rw [hp],
    by rw [edges_image, hoff], by rw [distinguished_image, hoff]⟩, hc ▸ hU⟩

/-- In a chart the half twist may be replaced by the one which translates collars, up to isotopy. -/
theorem IsDrawnBelow.exists_wide {D : Set (Set ℂ)} (h : IsDrawnBelow M 2 pantsHoles ∅ D φ) :
    ∃ (N : Marking X) (χ : ℂ → S), M ≈ N ∧
      Marking.AgreeOutside (φ '' openHoledDisc 2 pantsHoles) M N ∧
      IsDrawnBelow N 2 pantsHoles ∅ D χ ∧
      χ '' openHoledDisc 2 pantsHoles = φ '' openHoledDisc 2 pantsHoles ∧
      ∀ z ∈ holedDisc 2 pantsHoles, χ (wideTwist (11 / 20) (19 / 10) z) = φ (halfTwist z) := by
  have := X.t2Space
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [X.finrank_eq_two]; norm_num)
  have hφ := h.isPieceChart
  obtain ⟨k, hk, hfix, hkφ⟩ := exists_pushHomeo_of_isOpen
    ((isCutSystem M).isOpen_piece Subset.rfl hφ.2.2.1) hφ isotopicThrough_wideTwist
  obtain ⟨hkU, hag, -⟩ := agreeOutside_image_self hφ.2.2.1 hfix
  refine ⟨image k M, (k : S ≃ₜ S) ∘ φ, equiv_image_of_isIsotopy hk, hag, isDrawnBelow_image k h,
    by rw [image_comp, hkU], fun z hz => ?_⟩
  exact (hkφ _ (wideTwist_mem_holedDisc_iff.2 hz)).trans
    (congrArg (φ ∘ halfTwistHomeo) ((wideTwist _ _).symm_apply_apply z))

/-- The half twist permutes the lowest points. -/
theorem halfTwist_mem_vertices :
    MapsTo halfTwist (vertices 2 pantsHoles) (vertices 2 pantsHoles) := by
  rw [PantsModel.vertices_eq]
  rintro _ (rfl | rfl | rfl)
  exacts [.inl halfTwist_outerPoint, .inr (.inr halfTwist_leftPoint),
    .inr (.inl halfTwist_rightPoint)]

/-- Only lowest points go to lowest points. -/
theorem mem_vertices_of_wideTwist {z : ℂ}
    (hz : wideTwist (11 / 20) (19 / 10) z ∈ vertices 2 pantsHoles) : z ∈ vertices 2 pantsHoles := by
  have hzo : z ∉ openHoledDisc 2 pantsHoles := fun h => (vertex_bounds isRowDisc_pants.mem
    isRowDisc_pants.half_lt hz).2.2 (wideTwist_mem_iff.2 h)
  rw [wideTwist_eq_halfTwist (by norm_num) le_rfl (by norm_num) (by norm_num) hzo] at hz
  have hi := halfTwistHomeo.injective
  rw [PantsModel.vertices_eq] at hz ⊢
  rcases hz with h | h | h
  · exact .inl (hi (h.trans halfTwist_outerPoint.symm))
  · exact .inr (.inr (hi (h.trans halfTwist_rightPoint.symm)))
  · exact .inr (.inl (hi (h.trans halfTwist_leftPoint.symm)))

/-- **The half twists in two charts of one piece** lead to isotopic markings. -/
theorem equiv_of_halfTwist {M₁ M₂ : Marking X} {φ₁ φ₂ : ℂ → S}
    (hN₁ : IsDrawnBelow N 2 pantsHoles ∅ {s | -(2 : ℝ) * Complex.I ∈ s} (φ₁ ∘ halfTwist))
    (hN₂ : IsDrawnBelow N 2 pantsHoles ∅ {s | -(2 : ℝ) * Complex.I ∈ s} (φ₂ ∘ halfTwist))
    (h₁ : IsDrawnBelow M₁ 2 pantsHoles ∅ {s | -(2 : ℝ) * Complex.I ∈ s} φ₁)
    (h₂ : IsDrawnBelow M₂ 2 pantsHoles ∅ {s | -(2 : ℝ) * Complex.I ∈ s} φ₂)
    (hU : φ₁ '' openHoledDisc 2 pantsHoles = φ₂ '' openHoledDisc 2 pantsHoles)
    (hag₁ : Marking.AgreeOutside (φ₁ '' openHoledDisc 2 pantsHoles) N M₁)
    (hag₂ : Marking.AgreeOutside (φ₁ '' openHoledDisc 2 pantsHoles) N M₂) : M₁ ≈ M₂ := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by rw [X.finrank_eq_two]; norm_num)
  have hR := isRowDisc_pants
  have hW {φ : ℂ → S} : (φ ∘ halfTwist) '' openHoledDisc 2 pantsHoles =
      φ '' openHoledDisc 2 pantsHoles := by rw [image_comp, halfTwist_image_open]
  obtain ⟨M₁', χ₁, hM₁, hag₁', hχ₁, hU₁, hw₁⟩ := h₁.exists_wide
  obtain ⟨M₂', χ₂, hM₂, hag₂', hχ₂, hU₂, hw₂⟩ := h₂.exists_wide
  -- the distinguished edge is drawn from the outer circle in both charts
  obtain ⟨A, hA⟩ := exists_seamsIn_distinguished_eq hR hN₁.isPieceChart
  have hA := hA.superset rfl
  have hroot {φ : ℂ → S} (h : IsDrawnBelow N 2 pantsHoles ∅ {s | -(2 : ℝ) * Complex.I ∈ s} φ)
      (hA : A ∈ seamsIn N.distinguished (φ '' openHoledDisc 2 pantsHoles)) :
      IsRoot 2 pantsHoles φ A := by
    obtain ⟨s, hs, hsc, hsA, hd⟩ := h.2.2.2.2 A ⟨N.distinguished_subset hA.1, hA.2⟩
    exact ⟨s, hs, hsc, hd.1 hA.1, hsA⟩
  -- a star of the first marking
  have hL := hR.isLowerStar (v := -Complex.I) (by simp) (by norm_num)
  obtain ⟨K, hK, hagK, hKχ, he, hd⟩ := hL.exists_equiv hχ₁
  set T := wideTwist (11 / 20) (19 / 10)
  set B : Set ℂ := {z | T z ∈ ⋃ v ∈ vertices 2 pantsHoles, segment ℝ (-Complex.I) v} ∩
    {z | (T z).im = z.im}
  have hBc : IsClosed B := by
    have hfin : (vertices 2 pantsHoles).Finite := (pantsHoles.finite_toSet.image _).insert _
    exact ((hfin.isClosed_biUnion fun v hv => (hL.isArc v hv).isClosed).preimage T.continuous).inter
      (isClosed_eq (Complex.continuous_im.comp T.continuous) Complex.continuous_im)
  have hBl : B ⊆ lowerHalf 2 pantsHoles := by
    rintro z ⟨hz, hzi⟩
    obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 hz
    have := hL.subset_lowerHalf hR hv hzv
    exact ⟨wideTwist_mem_holedDisc_iff.1 this.1, hzi.symm.trans_le this.2⟩
  have hBv : B \ openHoledDisc 2 pantsHoles ⊆ vertices 2 pantsHoles := by
    rintro z ⟨⟨hz, -⟩, hzo⟩
    obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 hz
    exact mem_vertices_of_wideTwist (by_contra fun h => hzo (wideTwist_mem_iff.1
      (hL.subset v hv ⟨hzv, fun e => h (e ▸ hv)⟩).1))
  obtain ⟨g, τ, hg, hgo, hgφ, hτo, hτv, hτ⟩ := hN₁.isLowerChart.exists_isIsotopy hN₂.isLowerChart
    (by rw [hW, hW, hU]) (N.distinguished_subset hA.1) (hroot hN₁ hA)
    (hroot hN₂ (by rwa [hW, ← hU, ← hW])) (isCompact_pantsCore.isClosed.union hBc)
    (fun z hz => hz.1.elim (fun h => (hz.2 (pantsCore_subset h)).elim) fun h => hBv ⟨h, hz.2⟩)
    ((isOpen_lt Complex.continuous_im continuous_const).sdiff isCompact_pantsCore.isClosed)
    fun v hv =>
      have := vertex_bounds hR.mem hR.half_lt hv
      ⟨show v.im < 0 by linarith [this.1], fun h => this.2.2 (pantsCore_subset h)⟩
  have hτC (z : ℂ) (hz : z ∈ pantsCore) : τ z = z :=
    (hτ z (.inl hz)).resolve_right fun h => h.1.2 hz
  have hτB : MapsTo τ B (lowerHalf 2 pantsHoles) := fun z hz => by
    rcases hτ z (.inr hz) with e | ⟨-, h⟩
    · exact e.symm ▸ hBl hz
    · exact ⟨(hτo z).1.2 (hBl hz).1, le_of_lt (show (τ z).im < 0 from h.1)⟩
  rw [hW, ← hU₁] at hgo
  -- the homeomorphism near the circles keeps the star in the lower half
  let σ : ℂ ≃ₜ ℂ := T.symm.trans (τ.trans T)
  have hT (z : ℂ) : T (T.symm z) = z := T.apply_symm_apply z
  have hσ {v z : ℂ} (hv : v ∈ vertices 2 pantsHoles) (hz : z ∈ segment ℝ (-Complex.I) v) :
      τ (T.symm z) ∈ holedDisc 2 pantsHoles ∧ (σ z).im ≤ 0 := by
    by_cases h : T.symm z ∈ pantsCore
    · have e : σ z = z := (congrArg T (hτC _ h)).trans (hT z)
      rw [hτC _ h, e]
      exact ⟨openHoledDisc_subset _ _ (pantsCore_subset h), (hL.subset_lowerHalf hR hv hz).2⟩
    · have := hτB (show T.symm z ∈ B from
        ⟨mem_iUnion₂.2 ⟨v, hv, (hT z).symm ▸ hz⟩, im_wideTwist h⟩)
      have h' : τ (T.symm z) ∉ pantsCore := fun h' => h (τ.injective (hτC _ h') ▸ h')
      exact ⟨this.1, (im_wideTwist h').trans_le this.2⟩
  have hσv {v : ℂ} (hv : v ∈ vertices 2 pantsHoles) : σ v = v :=
    (congrArg T (hτv _ (mem_vertices_of_wideTwist ((hT v).symm ▸ hv)))).trans (hT v)
  have hgχ {v z : ℂ} (hv : v ∈ vertices 2 pantsHoles) (hz : z ∈ segment ℝ (-Complex.I) v) :
      (g : S ≃ₜ S) (χ₁ z) = χ₂ (σ z) := by
    have hy : T.symm z ∈ holedDisc 2 pantsHoles := wideTwist_mem_holedDisc_iff.1
      ((hT z).symm ▸ (hL.subset_lowerHalf hR hv hz).1)
    have h₁ := hw₁ _ hy
    rw [hT z] at h₁
    rw [h₁]
    exact (hgφ _ hy).trans (hw₂ _ (hσ hv hz).1).symm
  have himg {v : ℂ} (hv : v ∈ vertices 2 pantsHoles) :
      (g : S ≃ₜ S) '' (χ₁ '' segment ℝ (-Complex.I) v) = χ₂ '' (σ '' segment ℝ (-Complex.I) v) := by
    rw [← image_comp, ← image_comp]
    exact image_congr fun z hz => hgχ hv hz
  -- so the isotopic marking is drawn in the second chart
  have hU₁₂ : χ₂ '' openHoledDisc 2 pantsHoles = χ₁ '' openHoledDisc 2 pantsHoles :=
    hU₂.trans (hU.symm.trans hU₁.symm)
  obtain ⟨hgU, hag, hP⟩ := agreeOutside_image_self hKχ.isPieceChart.2.2.1 hgo
  have hL' : IsLowerStar 2 pantsHoles (fun v => σ '' segment ℝ (-Complex.I) v)
      (σ (-Complex.I)) := by
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv w hw hvw => ?_⟩
    · have := (hL.isArc v hv).image σ.continuous.continuousOn σ.injective.injOn
      rwa [hσv hv] at this
    · rintro _ ⟨⟨z, hz, rfl⟩, hne⟩
      have hzo := (hL.subset v hv ⟨hz, fun e => hne (by rw [e]; exact hσv hv)⟩).1
      refine ⟨mem_open_of_apply_mem hχ₂.isPieceChart
        (wideTwist_mem_holedDisc_iff.2 (hσ hv hz).1) ?_, (hσ hv hz).2⟩
      rw [hU₁₂, ← hgU]
      exact ⟨χ₁ z, mem_image_of_mem χ₁ hzo, hgχ hv hz⟩
    · rw [← image_inter σ.injective, hL.inter_eq v hv w hw hvw, image_singleton]
  have hag' : Marking.AgreeOutside (χ₂ '' openHoledDisc 2 pantsHoles) (image g K) M₂' := by
    rw [← hU₁] at hag₁ hag₁' hag₂
    rw [← hU₂, hU₁₂] at hag₂'
    rw [hU₁₂]
    exact agreeOutside_trans (agreeOutside_symm (agreeOutside_trans hag₁ (agreeOutside_trans hag₁'
      (agreeOutside_trans hagK hag)))) (agreeOutside_trans hag₂ hag₂')
  obtain ⟨hc, hp⟩ := curves_points_eq hag' (hU₁₂ ▸ hP) hχ₂.isPieceChart.2.2.1
  have hPχ := hL'.isDrawnBelow (M := image g K) hR (hc ▸ hp ▸ hχ₂.isPieceChart) (by
    rw [hU₁₂, edges_image, ← hgU, seamsIn_image, he, image_image]
    exact image_congr fun v hv => himg hv) (by
    rw [hU₁₂, distinguished_image, ← hgU, seamsIn_image, hd, image_singleton]
    exact congrArg singleton (himg (mem_insert _ _)))
  exact Setoid.trans hM₁ (Setoid.trans hK (Setoid.trans (equiv_image_of_isIsotopy hg)
    (Setoid.trans (hPχ.equiv hχ₂ hag') (Setoid.symm hM₂))))

/-- A half twist changes the edges of the piece. -/
theorem seamsIn_ne_of_halfTwist {D D' : Set (Set ℂ)}
    (hN : IsDrawnBelow N 2 pantsHoles ∅ D (φ ∘ halfTwist))
    (hM : IsDrawnBelow M 2 pantsHoles ∅ D' φ) :
    seamsIn N.edges (φ '' openHoledDisc 2 pantsHoles) ≠
      seamsIn M.edges (φ '' openHoledDisc 2 pantsHoles) := fun he => by
  have hR := isRowDisc_pants
  obtain ⟨L, p, hL, hLe⟩ := hN.isLowerChart.exists_isLowerStar
  obtain ⟨L', p', hL', hLe'⟩ := hM.isLowerChart.exists_isLowerStar
  have key : ∀ v ∈ vertices 2 pantsHoles, halfTwist '' L v = L' (halfTwist v) := fun v hv => by
    have hv' := halfTwist_mem_vertices hv
    have hLv := hLe.superset (mem_image_of_mem _ hv)
    rw [image_comp, halfTwist_image_open, he] at hLv
    obtain ⟨w, hw, e⟩ := hLe'.subset hLv
    have e' : halfTwist '' L v = L' w := by
      refine hL'.eq_of_image_eq hR (isCutSystem M) hM.isPieceChart hw ?_
        ((hL.isArc v hv).isConnected.isPreconnected.image _ halfTwistHomeo.continuous.continuousOn)
        ((image_comp φ halfTwist _).symm.trans e.symm)
      rintro _ ⟨z, hz, rfl⟩
      by_cases hzv : z = v
      · exact vertices_subset_holedDisc hR.mem hR.half_lt (hzv ▸ hv')
      · exact openHoledDisc_subset _ _ (halfTwist_mem_iff.2 (hL.subset v hv ⟨hz, hzv⟩).1)
    have : halfTwist v ∈ L' w := e' ▸ mem_image_of_mem _ (hL.isArc v hv).right_mem
    rw [e', by_contra fun hne =>
      (vertex_bounds hR.mem hR.half_lt hv').2.2 (hL'.subset w hw ⟨this, hne⟩).1]
  have := hL.eq_of_image (ρ := halfTwist) hR hL' halfTwistHomeo.injective.injOn
    (isOrientationPreservingAt_halfTwist p) halfTwist_mem_vertices key (mem_insert _ _)
    (by simpa [outerPoint] using halfTwist_outerPoint)
    (show leftPoint ∈ vertices 2 pantsHoles by simp [PantsModel.vertices_eq])
  rw [halfTwist_leftPoint] at this
  have := congrArg Complex.re this
  norm_num [leftPoint, rightPoint] at this

/-- **A B-move is determined by its trinion**: up to isotopy it leads from one marking to one other
only. -/
theorem IsBMove.equiv {M₁ M₂ : Marking X} (h₁ : IsBMove N M₁) (h₂ : IsBMove N M₂)
    (hU : IsCutComponent I N.curves U) (hag₁ : Marking.AgreeOutside U N M₁)
    (hag₂ : Marking.AgreeOutside U N M₂) : M₁ ≈ M₂ := by
  have := X.t2Space
  have key {M : Marking X} (h : IsBMove N M) (hag : Marking.AgreeOutside U N M) :
      ∃ φ : ℂ → S, φ '' openHoledDisc 2 pantsHoles = U ∧
        IsDrawnBelow N 2 pantsHoles ∅ {s | -(2 : ℝ) * Complex.I ∈ s} (φ ∘ halfTwist) ∧
        IsDrawnBelow M 2 pantsHoles ∅ {s | -(2 : ℝ) * Complex.I ∈ s} φ := by
    obtain ⟨φ, -, hN, hM⟩ := h
    refine ⟨φ, by_contra fun hne => seamsIn_ne_of_halfTwist hN hM ?_, by simpa using hN,
      by simpa using hM⟩
    have hW := hN.isPieceChart.2.2.1
    rw [image_comp, halfTwist_image_open] at hW
    have hd := (eq_or_disjoint hU hW).resolve_left hne
    have hUo := (isCutSystem N).isOpen_piece Subset.rfl hU
    have hsub {M N : Marking X} (hW : IsCutComponent I M.curves (φ '' openHoledDisc 2 pantsHoles))
        (h : M.edges \ seamsIn M.edges U = N.edges \ seamsIn N.edges U) :
        seamsIn M.edges (φ '' openHoledDisc 2 pantsHoles) ⊆
          seamsIn N.edges (φ '' openHoledDisc 2 pantsHoles) := fun A hA =>
      ⟨(h.subset ⟨hA.1, fun hAU => not_disjoint_iff_nonempty_inter.2 hAU.2
        (disjoint_of_mem_seamsIn_of_subset Subset.rfl hW hUo hd hA)⟩).1, hA.2⟩
    exact (hsub hW hag.2.2.2.2.1).antisymm (hsub hM.isPieceChart.2.2.1 hag.2.2.2.2.1.symm)
  obtain ⟨φ₁, rfl, hN₁, hM₁⟩ := key h₁ hag₁
  obtain ⟨φ₂, hφ, hN₂, hM₂⟩ := key h₂ hag₂
  exact equiv_of_halfTwist hN₁ hN₂ hM₁ hM₂ hφ.symm hag₁ hag₂

end FurtherTheorems.MaximalMarkings
