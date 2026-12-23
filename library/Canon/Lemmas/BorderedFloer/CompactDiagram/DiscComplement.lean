/-
The surface of a bordered diagram outside a round disc about the puncture.
-/
import Canon.Lemmas.BorderedFloer.CompactDiagram.CutSurface
import Canon.Lemmas.BorderedFloer.Gluing.ArcBody
import Canon.Lemmas.BorderedFloer.Gluing.PieceEmbedding
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.ClosedTypes.Boundary

/-!
# The complement of a disc about the puncture

When the open disc of radius `r` about the puncture is taken out of the surface of a bordered
diagram, a surface with one boundary circle is left.

## Main definitions and results

* `BorderedFloer.IsDiscComplement`: a surface with boundary is what is left.
* `BorderedFloer.exists_isDiscComplement`: there is one.
* `BorderedFloer.IsDiscComplement.isOfType`: its type.
* `BorderedFloer.IsDiscComplement.isConnected_compl_preimage`: a set that is a cone in the chart
  does not separate it if it does not separate the surface.
-/

open Function Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The map `Φ` identifies a surface with boundary with what is left of the surface of `H` when the
open disc of radius `r` about the puncture is taken out. -/
structure IsDiscComplement {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    (r : ℝ) (Φ : S → H.Surface) : Prop where
  isEmbedding : IsEmbedding Φ
  range_eq : range Φ = (H.endChart.symm '' ball 0 r)ᶜ
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ Φ
  bijective_mfderiv : ∀ x, Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ x)
  isBoundaryPoint_iff : ∀ x, (𝓡∂ 2).IsBoundaryPoint x ↔ Φ x ∈ H.endChart.symm '' sphere 0 r
  lift : ∀ {E' H' Y : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Y] [ChartedSpace H' Y] {f : Y → S}
    {s : Set Y} {y : Y}, ContMDiffWithinAt J 𝓘(ℝ, ℂ) ∞ (Φ ∘ f) s y →
      ContMDiffWithinAt J (𝓡∂ 2) ∞ f s y

variable {H} in
/-- A point lies in the part of the chart over `A` exactly when its coordinate lies in `A`. -/
theorem mem_image_endChart_symm_iff {A : Set ℂ} (hA : A ⊆ ball 0 1) {x : H.Surface} :
    x ∈ H.endChart.symm '' A ↔ x ∈ H.endChart.source ∧ H.endChart x ∈ A := by
  rw [H.endChart.symm_image_eq_source_inter_preimage (H.endChart_spec.2.2.1 ▸ hA)]
  rfl

/-- The squared radius in the chart, up to a constant, is smooth and regular off the puncture. -/
theorem normSq_endChart_regular (c : ℝ) {x : H.Surface} (hx : x ∈ H.endChart.source)
    (h0 : H.endChart x ≠ 0) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun y => ‖H.endChart y‖ ^ 2 - c) x ≠ 0 := by
  obtain ⟨h1, h2⟩ := Gluing.contMDiffOn_endChart H
  have hsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun y => ‖H.endChart y‖ ^ 2 - c) x :=
    ((contDiff_norm_sq ℝ).sub contDiff_const).contMDiff.contMDiffAt.comp x
      (h1.contMDiffAt (H.endChart.open_source.mem_nhds hx))
  intro h
  have ht := H.endChart.map_source hx
  have h3 := mfderiv_comp_apply (H.endChart x)
    ((H.endChart.left_inv hx).symm ▸ hsm.mdifferentiableAt (by simp))
    ((h2.contMDiffAt (H.endChart.open_target.mem_nhds ht)).mdifferentiableAt (by simp))
    (H.endChart x)
  have h4 : (fun y => ‖H.endChart y‖ ^ 2 - c) ∘ H.endChart.symm =ᶠ[𝓝 (H.endChart x)]
      fun z => ‖z‖ ^ 2 - c := by
    filter_upwards [H.endChart.open_target.mem_nhds ht] with z hz
    rw [comp_apply, H.endChart.right_inv hz]
  rw [h4.mfderiv_eq, mfderiv_eq_fderiv, fderiv_sub_const, fderiv_norm_sq_apply,
    H.endChart.left_inv hx, h] at h3
  have h5 : (2 • innerSL ℝ (H.endChart x)) (H.endChart x) = 0 := h3
  exact h0 (by simpa using h5)

/-- **The complement of the disc.** -/
theorem exists_isDiscComplement {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
      (_ : IsManifold (𝓡∂ 2) ∞ S) (Φ : S → H.Surface), IsDiscComplement H r Φ := by
  have hb : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr.2.le
  have hcb : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr.2
  have hK : ∀ x, x ∉ H.endChart.symm '' closedBall 0 r → (H.endChart.symm '' ball 0 r)ᶜ ∈ 𝓝 x :=
    fun x hx => Filter.mem_of_superset
      (((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (H.endChart.continuousOn_symm.mono
        (hcb.trans H.endChart_spec.2.2.1.ge))).isClosed.isOpen_compl.mem_nhds hx)
      (compl_subset_compl.2 (image_mono ball_subset_closedBall))
  have hsph : ∀ x ∉ H.endChart.symm '' ball 0 r, x ∉ H.endChart.symm '' sphere 0 r →
      x ∉ H.endChart.symm '' closedBall 0 r := fun x h1 h2 h3 => by
    rw [← ball_union_sphere, image_union] at h3
    exact h3.elim h1 h2
  obtain ⟨S, _, _, _, Φ, hΦ, hran, hsm, hbij, hbd, hlift⟩ :=
    exists_cutSurface (K := (H.endChart.symm '' ball 0 r)ᶜ) fun x hx => by
      by_cases h : x ∈ H.endChart.symm '' sphere 0 r
      · obtain ⟨hs, hn⟩ := (mem_image_endChart_symm_iff (sphere_subset_closedBall.trans hcb)).1 h
        rw [mem_sphere_zero_iff_norm] at hn
        refine .inr ⟨fun y => ‖H.endChart y‖ ^ 2 - r ^ 2, H.endChart.source,
          H.endChart.open_source.mem_nhds hs, ?_, sub_eq_zero.2 (congrArg (· ^ 2) hn),
          normSq_endChart_regular H _ hs (norm_pos_iff.1 (hn ▸ hr.1)), fun y hy => ?_⟩
        · exact ((contDiff_norm_sq ℝ).contMDiff.comp_contMDiffOn
            (Gluing.contMDiffOn_endChart H).1).sub contMDiffOn_const
        · rw [mem_compl_iff, mem_image_endChart_symm_iff hb, sub_nonneg,
            sq_le_sq₀ hr.1.le (norm_nonneg _)]
          simp [hy]
      · exact .inl (hK x (hsph x hx h))
  refine ⟨S, inferInstance, inferInstance, inferInstance, Φ, hΦ, hran, hsm, hbij, fun x => ?_,
    hlift⟩
  have hx : Φ x ∉ H.endChart.symm '' ball 0 r := hran.le (mem_range_self x)
  rw [hbd]
  refine ⟨fun h => by_contra fun h' => h (hK _ (hsph _ hx h')), fun h h' => ?_⟩
  obtain ⟨z, hz, hzx⟩ := h
  have h1 := (H.endChart.continuousAt_symm (Gluing.mem_endChart_target H
    ((mem_sphere_zero_iff_norm.1 hz).trans_lt hr.2))).preimage_mem_nhds (hzx.symm ▸ h')
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 (closure_ball (0 : ℂ) hr.1.ne' ▸
    sphere_subset_closedBall hz) _ h1
  exact hw (mem_image_of_mem _ hw')

/-- The open disc of radius `r` about the puncture is the unit disc of an embedded plane. -/
theorem exists_plane_disc {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ d : EuclideanSpace ℝ (Fin 2) → H.Surface, IsOpenEmbedding d ∧
      d '' ball 0 1 = H.endChart.symm '' ball 0 r := by
  have h1 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  set c : ℝ := r / √(1 - r ^ 2) with hc
  have hc0 : 0 < c := div_pos hr.1 (Real.sqrt_pos.2 h1)
  have hc2 : c ^ 2 * (1 - r ^ 2) = r ^ 2 := by
    rw [hc, div_pow, Real.sq_sqrt h1.le, div_mul_cancel₀ _ h1.ne']
  let L := Complex.orthonormalBasisOneI.repr
  let g : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) ℂ :=
    (L.symm.toHomeomorph.trans (Homeomorph.smulOfNeZero c hc0.ne')).toOpenPartialHomeomorph.trans
      OpenPartialHomeomorph.univUnitBall
  have hgs : g.source = univ := by simp [g, OpenPartialHomeomorph.univUnitBall]
  have hgt : g.target = ball 0 1 := by simp [g, OpenPartialHomeomorph.univUnitBall]
  have hn : ∀ v, ‖g v‖ ^ 2 * (1 + c ^ 2 * ‖v‖ ^ 2) = c ^ 2 * ‖v‖ ^ 2 := fun v => by
    have h2 : (0 : ℝ) < 1 + ‖c • L.symm v‖ ^ 2 := by positivity
    have h3 : ‖c • L.symm v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc0, LinearIsometryEquiv.norm_map, mul_pow]
    show ‖OpenPartialHomeomorph.univUnitBall (c • L.symm v)‖ ^ 2 * _ = _
    rw [OpenPartialHomeomorph.univUnitBall_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt h2.le, h3]
    rw [h3] at h2
    field_simp
  have hlt : ∀ v, ‖g v‖ < r ↔ ‖v‖ < 1 := fun v => by
    rw [← sq_lt_sq₀ (norm_nonneg _) hr.1.le, ← sq_lt_one_iff₀ (norm_nonneg v)]
    have h2 : 0 < 1 + c ^ 2 * ‖v‖ ^ 2 := by positivity
    have h3 := hn v
    have hc' : 0 < c ^ 2 := by positivity
    constructor
    · intro h
      have h4 := h3.symm.trans_lt (mul_lt_mul_of_pos_right h h2)
      have h5 : r ^ 2 * ‖v‖ ^ 2 < r ^ 2 * 1 := by
        nlinarith
      exact lt_of_mul_lt_mul_left h5 (sq_nonneg r)
    · intro h
      refine lt_of_mul_lt_mul_right ?_ h2.le
      rw [h3]
      nlinarith [mul_lt_mul_of_pos_left h (show 0 < r ^ 2 by nlinarith [hr.1])]
  let P := g.trans H.endChart.symm
  have hP : P.source = univ := by
    rw [OpenPartialHomeomorph.trans_source, hgs, univ_inter, eq_univ_iff_forall]
    exact fun v => Gluing.mem_endChart_target H
      (mem_ball_zero_iff.1 (hgt ▸ g.map_source (hgs ▸ mem_univ v)))
  refine ⟨P, P.isOpenEmbedding hP, ?_⟩
  show (H.endChart.symm ∘ g) '' _ = _
  rw [image_comp]
  congr 1
  ext z
  refine ⟨?_, fun hz => ⟨g.symm z, ?_, ?_⟩⟩
  · rintro ⟨v, hv, rfl⟩
    exact mem_ball_zero_iff.2 ((hlt v).2 (mem_ball_zero_iff.1 hv))
  all_goals have h4 := g.right_inv (hgt ▸ ball_subset_ball hr.2.le hz)
  · rw [mem_ball_zero_iff, ← hlt, h4]
    exact mem_ball_zero_iff.1 hz
  · exact h4

namespace IsDiscComplement

variable {H} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {r : ℝ}
  {Φ : S → H.Surface}

/-- What is left has the genus of the diagram and one boundary circle. -/
theorem isOfType (h : IsDiscComplement H r Φ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    _root_.Surface.IsOfType S (k + H.alphaCount) 1 0 := by
  obtain ⟨d, hd, hdr⟩ := exists_plane_disc H hr
  have hS : _root_.Surface.IsOfType H.Surface (k + H.alphaCount) 0 0 := by
    obtain ⟨Ψ⟩ := H.genus_spec
    exact (Manifold3.isOfType_frontier_handlebody _).of_homeomorph Ψ.symm
  exact (hS.compl_image_ball hd fun v => hS.isPlanarAt_of_closed _).of_homeomorph
    ((Homeomorph.setCongr (by rw [hdr, h.range_eq])).trans h.isEmbedding.toHomeomorph.symm)

/-- A closed set which in the chart is a cone over its centre, the puncture, does not separate what
is left if it does not separate the surface. -/
theorem isConnected_compl_preimage (h : IsDiscComplement H r Φ) (hr : r ∈ Ioo (0 : ℝ) 1)
    {C : Set H.Surface} (hp : H.puncture ∈ C) (hC : IsConnected Cᶜ)
    (hcone : ∀ (z : ℂ) (t : ℝ), z ≠ 0 → 1 ≤ t → t * ‖z‖ < 1 →
      (H.endChart.symm (t • z) ∈ C ↔ H.endChart.symm z ∈ C)) :
    IsConnected (Φ ⁻¹' C)ᶜ := by
  classical
  -- the disc is pushed outwards from the puncture
  let m : ℂ → ℝ := fun z => max 1 (r / ‖z‖)
  let f : H.Surface → H.Surface := fun x =>
    if x ∈ H.endChart.source then H.endChart.symm (m (H.endChart x) • H.endChart x) else x
  have hm : ∀ z : ℂ, z ≠ 0 → m z * ‖z‖ = max ‖z‖ r := fun z hz => by
    rw [max_mul_of_nonneg _ _ (norm_nonneg z), one_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]
  have hm1 : ∀ z, 1 ≤ m z := fun z => le_max_left _ _
  have hn : ∀ z : ℂ, z ≠ 0 → ‖m z • z‖ = max ‖z‖ r := fun z hz => by
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (hm1 z)), hm z hz]
  have h0 : ∀ x ∈ H.endChart.source, x ≠ H.puncture → H.endChart x ≠ 0 := fun x hx hxp h0 =>
    hxp (H.endChart.injOn hx H.endChart_spec.1 (h0.trans H.endChart_spec.2.1.symm))
  have hlt : ∀ x ∈ H.endChart.source, ‖H.endChart x‖ < 1 := fun x hx =>
    mem_ball_zero_iff.1 (H.endChart_spec.2.2.1 ▸ H.endChart.map_source hx)
  have hf : ∀ x, x ∉ H.endChart.symm '' ball 0 r → f x = x := fun x hx => by
    by_cases hs : x ∈ H.endChart.source
    · rw [mem_image_endChart_symm_iff (ball_subset_ball hr.2.le), mem_ball_zero_iff, not_and,
        not_lt] at hx
      have h1 : m (H.endChart x) = 1 :=
        max_eq_left ((div_le_one (hr.1.trans_le (hx hs))).2 (hx hs))
      rw [show f x = _ from if_pos hs, h1, one_smul, H.endChart.left_inv hs]
    · exact if_neg hs
  have hfr : ∀ x ≠ H.puncture, f x ∉ H.endChart.symm '' ball 0 r ∧ (f x ∈ C ↔ x ∈ C) :=
    fun x hx => by
      by_cases hs : x ∈ H.endChart.source
      · have hz := h0 x hs hx
        have h1 := hlt x hs
        rw [show f x = _ from if_pos hs, hcone _ _ hz (hm1 _) ((hm _ hz).trans_lt (max_lt h1 hr.2)),
          H.endChart.left_inv hs]
        refine ⟨?_, Iff.rfl⟩
        rintro ⟨w, hw, he⟩
        rw [mem_ball_zero_iff] at hw
        rw [H.endChart.symm.injOn (Gluing.mem_endChart_target H (hw.trans hr.2))
          (Gluing.mem_endChart_target H ((hn _ hz).trans_lt (max_lt h1 hr.2))) he, hn _ hz] at hw
        exact absurd (le_max_right _ _) (not_le.2 hw)
      · rw [show f x = x from if_neg hs, mem_image_endChart_symm_iff (ball_subset_ball hr.2.le)]
        exact ⟨fun h => hs h.1, Iff.rfl⟩
  have hcont : ContinuousOn f Cᶜ := fun x hx => by
    have hxp : x ≠ H.puncture := fun e => hx (e ▸ hp)
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hs : x ∈ H.endChart.source
    · have hz := h0 x hs hxp
      have h1 : ContinuousAt (fun z => m z • z) (H.endChart x) :=
        ((continuousAt_const.max (continuousAt_const.div continuous_norm.continuousAt
          (norm_ne_zero_iff.2 hz))).smul continuousAt_id)
      have h2 : ContinuousAt (fun y => H.endChart.symm (m (H.endChart y) • H.endChart y)) x :=
        ContinuousAt.comp (g := H.endChart.symm) (f := fun y => m (H.endChart y) • H.endChart y)
          (H.endChart.continuousAt_symm (Gluing.mem_endChart_target H
            ((hn _ hz).trans_lt (max_lt (hlt x hs) hr.2)))) (h1.comp (H.endChart.continuousAt hs))
      exact h2.congr (Filter.eventuallyEq_of_mem (H.endChart.open_source.mem_nhds hs)
        fun y hy => (if_pos hy).symm)
    · have h1 : IsClosed (H.endChart.symm '' closedBall 0 r) :=
        ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (H.endChart.continuousOn_symm.mono
          ((closedBall_subset_ball hr.2).trans H.endChart_spec.2.2.1.ge))).isClosed
      refine continuousAt_id.congr (Filter.eventuallyEq_of_mem (h1.isOpen_compl.mem_nhds ?_)
        fun y hy => (hf y fun h => hy (image_mono ball_subset_closedBall h)).symm)
      rw [mem_compl_iff, mem_image_endChart_symm_iff (closedBall_subset_ball hr.2)]
      exact fun h => hs h.1
  have himg : f '' Cᶜ = Φ '' (Φ ⁻¹' C)ᶜ := by
    rw [← preimage_compl, image_preimage_eq_inter_range, h.range_eq]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨h1, h2⟩ := hfr x fun e => hx (e ▸ hp)
      exact ⟨fun h => hx (h2.1 h), h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨y, h1, hf y h2⟩
  have h2 := hC.image f hcont
  rw [himg] at h2
  exact ⟨h2.nonempty.of_image, h.isEmbedding.isInducing.isPreconnected_image.1 h2.isPreconnected⟩

end IsDiscComplement

end BorderedFloer
