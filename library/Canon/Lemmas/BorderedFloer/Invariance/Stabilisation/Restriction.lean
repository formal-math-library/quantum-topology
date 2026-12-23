/-
A curve of a stabilised diagram is a curve of the old one with the constant strip.
-/
import Canon.Lemmas.BorderedFloer.DomainCorners
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Extension
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Equicontinuity

/-!
# Restricting curves of a stabilisation

A curve of the stabilised diagram avoids the region of the basepoint, so each point of its source
goes to the old part or to the new circles.  The points of the second kind go to the new crossing,
as the projection to the surface would be open near another one, and their height is a bijection
onto the closed strip.  So the others form a curve of the old diagram.

## Main results

* `BorderedFloer.BaseStabilisation.eq_crossing`: the values on the new circles.
* `BorderedFloer.BaseStabilisation.existsUnique_crossing`: the constant strip.
* `BorderedFloer.BaseStabilisation.isCurve_restrict`: the restricted curve.
* `BorderedFloer.BaseStabilisation.image_restrict`: the image of the curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

/-- An open subset of a Riemann surface with boundary is one. -/
theorem BorderedRiemannSurface.of_opens {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X]
    (U : TopologicalSpace.Opens X) : BorderedRiemannSurface U where
  toIsManifold := inferInstance
  toT2Space := inferInstance
  isHolomorphicInside c hc c' hc' := by
    rcases isEmpty_or_nonempty U with hU | hU
    · intro z hz
      exact (hU.false (c.symm (EuclideanHalfSpace.ofComplex z))).elim
    obtain ⟨a, rfl⟩ := TopologicalSpace.Opens.chart_eq hU hc
    obtain ⟨a', rfl⟩ := TopologicalSpace.Opens.chart_eq hU hc'
    set f := chartAt (EuclideanHalfSpace 2) (a : X)
    set f' := chartAt (EuclideanHalfSpace 2) (a' : X)
    have h := BorderedRiemannSurface.isHolomorphicInside f (chart_mem_atlas _ _) f'
      (chart_mem_atlas _ _)
    refine (h.mono ?_).congr ?_
    · rintro z ⟨hz, hzt, hzs⟩
      refine ⟨hz, f.subtypeRestr_target_subset hU hzt, ?_⟩
      have h1 := f.subtypeRestr_symm_apply hU hzt
      rw [OpenPartialHomeomorph.subtypeRestr_source] at hzs
      show f.symm (EuclideanHalfSpace.ofComplex z) ∈ f'.source
      rw [← h1]
      exact hzs
    · rintro z ⟨hz, hzt, -⟩
      simp only [Function.comp_apply, OpenPartialHomeomorph.subtypeRestr_coe, Set.domRestrict_apply]
      rw [← f.subtypeRestr_symm_apply hU hzt]
      rfl

namespace BorderedFloer.BaseStabilisation

open AnalyticBorderedDiagram

variable {k : ℕ} {Z : PointedMatchedCircle k} {H H' : AnalyticBorderedDiagram Z}
  (e : BaseStabilisation H H')

/-- The derivative of the identification undoes that of its inverse. -/
theorem mfderiv_map_symm {b : H'.Surface} (hb : b ∈ e.map.target) (w : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map (e.map.symm b) : ℂ →L[ℝ] ℂ)
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map.symm b : ℂ →L[ℝ] ℂ) w) = w := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map.symm b :=
    (e.smooth_symm.contMDiffAt (e.map.open_target.mem_nhds hb)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map (e.map.symm b) :=
    (e.smooth.contMDiffAt (e.map.open_source.mem_nhds (e.map.map_target hb))).mdifferentiableAt
      (by simp)
  have h := (mfderiv_comp b h2 h1).symm.trans (Filter.EventuallyEq.mfderiv_eq (f₁ := id)
    ((e.map.open_target.eventually_mem hb).mono fun c hc => (e.map.right_inv hc).symm) ).symm
  have h' := congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) b →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) b =>
    L w) h
  refine h'.trans ?_
  rw [mfderiv_id]
  rfl

variable {J : H.StructureFamily} {J' : H'.StructureFamily} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X}
  {u : X → H'.Surface} {v : X → ℂ}

/-- The part of the source over the new circles. -/
def overNew (u : X → H'.Surface) : Set X := u ⁻¹' e.newCurves

/-- The part of the source over the old surface. -/
def overOld (u : X → H'.Surface) : Set X := u ⁻¹' (e.map '' H.baseRegionᶜ)

variable (h : H'.IsEmbeddedCurve J' (e.generatorEquiv x) (e.generatorEquiv y) ρs Pm Pp E u v)
include h

/-- The two parts cover the source. -/
theorem mem_overOld_or_overNew (q : X) : q ∈ e.overOld u ∨ q ∈ e.overNew u :=
  e.notMem_baseRegion_iff.1 (h.avoids q)

/-- The two parts are complements. -/
theorem overOld_eq_compl : e.overOld u = (e.overNew u)ᶜ :=
  Subset.antisymm (fun _ hq hn => disjoint_left.1 e.disjoint_image_newCurves hq hn)
    fun q hq => (e.mem_overOld_or_overNew h q).resolve_right hq

/-- Both parts are open and closed. -/
theorem isClopen_overOld : IsClopen (e.overOld u) := by
  refine ⟨e.isClosed_image_compl.preimage h.continuous.1, ?_⟩
  rw [e.overOld_eq_compl h]
  exact (e.isClosed_newCurves.preimage h.continuous.1).isOpen_compl

/-- Both parts are open and closed. -/
theorem isClopen_overNew : IsClopen (e.overNew u) := by
  rw [← compl_compl (e.overNew u), ← e.overOld_eq_compl h]
  exact (e.isClopen_overOld h).compl

/-- No puncture at east infinity is over the new circles. -/
theorem notMem_of_mem_overNew {q : X} (hq : q ∈ e.overNew u) : q ∉ E := fun hE => by
  have h' : u q ∈ e.newCurves := hq
  rw [(h.eq_puncture_iff q).2 hE, ← e.map_puncture] at h'
  exact e.map_notMem_newCurves (e.source_endChart H.endChart_spec.1) h'

/-- The part over the old surface, as an open set. -/
def oldOpens : TopologicalSpace.Opens X := ⟨e.overOld u, (e.isClopen_overOld h).isOpen⟩

variable (hJ : IsAlmostComplexPath 𝓘(ℝ, ℂ) J') (hpos : DomainCount.IsPositive J')
include hJ hpos

/-- **Over the new circles a curve sees only the new crossing.** -/
theorem eq_crossing {q : X} (hq : q ∈ e.overNew u) : u q = e.crossing := by
  have := h.source.2
  have : T2Space H'.Surface := RiemannSurface.toT2Space
  have hopen := (e.isClopen_overNew h).isOpen
  have hin : ∀ r ∈ e.overNew u, r ∈ (𝓡∂ 2).interior X → u r = e.crossing := by
    intro r hr hri
    by_contra hne
    have hx : u r ∉ (e.generatorEquiv x).1 := fun hx => hne (e.eq_crossing_of_mem hx hr)
    obtain ⟨s, -, ⟨-, -, hmap⟩, hs⟩ :=
      ((BorderedRiemannSurface.frequently_mem_interior r).and_eventually
      ((DomainCount.eventually_isSimple (Strips.isSimpleCurve_of_isCurve h) hJ hpos hri hx).and
        (eventually_nhdsWithin_of_eventually_nhds (hopen.eventually_mem hr)))).exists
    have hn : e.newCurves ∈ 𝓝 (u s) := by
      rw [← hmap]
      exact mem_map.2 (hopen.mem_nhds hs)
    have hsub : e.newCurves ⊆ H'.alphaSet ∪ H'.betaSet :=
      fun b hb => e.curves_eq.symm.subset (Or.inr hb)
    have hint : u s ∈ interior (H'.alphaSet ∪ H'.betaSet) :=
      mem_interior_iff_mem_nhds.2 (mem_of_superset hn hsub)
    rw [Strips.interior_curves_eq_empty] at hint
    exact hint
  refine closure_minimal (s := e.overNew u ∩ (𝓡∂ 2).interior X)
    (fun r hr => hin r hr.1 hr.2) (isClosed_singleton.preimage h.continuous.1) ?_
  rw [mem_closure_iff_frequently]
  exact (((BorderedRiemannSurface.frequently_mem_interior q).filter_mono
    nhdsWithin_le_nhds).and_eventually (hopen.eventually_mem hq)).mono fun r hr => ⟨hr.2, hr.1⟩

/-- **The constant strip.** Each point of the closed strip is the height of exactly one point over
the new circles. -/
theorem existsUnique_crossing {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    ∃! q, q ∉ Pm ∪ Pp ∧ v q = w ∧ q ∈ e.overNew u := by
  have := h.source.2
  have := h.source.1
  have hopen := (e.isClopen_overNew h).isOpen
  have hnoE : ∀ q ∈ e.overNew u, q ∉ Pm ∪ Pp → q ∉ Pm ∪ Pp ∪ E := fun q hq hp h' =>
    h'.elim hp (e.notMem_of_mem_overNew h hq)
  refine existsUnique_of_exists_of_unique ?_ fun q q' ⟨hq, hqv, hqn⟩ ⟨hq', hqv', hqn'⟩ =>
    h.embedded (hnoE q hqn hq) (hnoE q' hqn' hq') (Prod.ext
      ((e.eq_crossing h hJ hpos hqn).trans (e.eq_crossing h hJ hpos hqn').symm)
      (hqv.trans hqv'.symm))
  rcases hw.1.eq_or_lt with h0 | h0
  · obtain ⟨q, ⟨hq, hqv, hqu⟩, -⟩ := (h.monotone w.im).1 (e.betaEquiv none)
    exact ⟨q, hq, hqv.trans (Complex.ext (by simp [← h0]) (by simp)), Or.inr hqu⟩
  rcases hw.2.eq_or_lt with h1 | h1
  · obtain ⟨q, ⟨hq, hqv, hqu⟩, -⟩ := (h.monotone w.im).2.1 (e.alphaEquiv none)
    exact ⟨q, hq, hqv.trans (Complex.ext (by simp [h1]) (by simp)), Or.inl hqu⟩
  set S := {z : ℂ | z.re ∈ Ioo (0 : ℝ) 1}
  set A := v '' (e.overNew u ∩ (𝓡∂ 2).interior X)
  have hA : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨q, hq, rfl⟩
    exact h.nhds_le_map_nhds_strip hq.2 (image_mem_map
      ((hopen.inter BorderedRiemannSurface.isOpen_interior).mem_nhds hq))
  have hAS : A ⊆ S := by
    rintro _ ⟨q, hq, rfl⟩
    exact h.re_mem_Ioo hq.2
  have hne : (S ∩ A).Nonempty := by
    obtain ⟨q, -, hqc⟩ := h.asymptotic.1.2.symm.subset
      (e.crossing_mem_generator (e.generatorEquiv x))
    obtain ⟨r, hri, hr⟩ := ((BorderedRiemannSurface.frequently_mem_interior q).and_eventually
      (eventually_nhdsWithin_of_eventually_nhds (hopen.eventually_mem (show q ∈ e.overNew u by
        show u q ∈ e.newCurves
        rw [hqc]
        exact e.crossing_mem_newCurves)))).exists
    exact ⟨v r, hAS ⟨r, ⟨hr, hri⟩, rfl⟩, r, ⟨hr, hri⟩, rfl⟩
  have hclosed : closure A ∩ S ⊆ A := by
    rintro z ⟨hz, hzS⟩
    set K := {q | q ∈ e.overNew u ∧ q ∉ Pm ∪ Pp ∧ (v q).im ∈ Icc (z.im - 1) (z.im + 1)}
    have hK : IsClosed K := by
      refine isClosed_iff_frequently.2 fun q hq => ?_
      have hqn : q ∈ e.overNew u := (e.isClopen_overNew h).isClosed.mem_of_frequently_of_tendsto
        (hq.mono fun r hr => hr.1) tendsto_id
      have hP : q ∉ Pm ∪ Pp := by
        rintro (hP | hP)
        · have hw : ∀ᶠ r in 𝓝[≠] q, (v r).im < z.im - 1 :=
            (h.tendsto.1 q hP).eventually (eventually_lt_atBot _)
          obtain ⟨r, hr, hlt⟩ := ((hq.and_eventually (eventually_nhdsWithin_iff.1 hw))).exists
          exact (hlt fun e' => hr.2.1 (Or.inl ((mem_singleton_iff.1 e').symm ▸ hP))).not_ge
            hr.2.2.1
        · have hw : ∀ᶠ r in 𝓝[≠] q, z.im + 1 < (v r).im :=
            (h.tendsto.2 q hP).eventually (eventually_gt_atTop _)
          obtain ⟨r, hr, hlt⟩ := ((hq.and_eventually (eventually_nhdsWithin_iff.1 hw))).exists
          exact (hlt fun e' => hr.2.1 (Or.inr ((mem_singleton_iff.1 e').symm ▸ hP))).not_ge
            hr.2.2.2
      have hcw : ContinuousWithinAt (fun r => (v r).im) (Pm ∪ Pp)ᶜ q :=
        (Complex.continuous_im.continuousAt.comp_continuousWithinAt (h.continuous.2 q hP))
      refine ⟨hqn, hP, isClosed_Icc.mem_of_frequently_of_tendsto
        (frequently_nhdsWithin_iff.2 (hq.mono fun r hr => ⟨hr.2.2, hr.2.1⟩)) hcw.tendsto⟩
    have hKc : IsCompact (v '' K) :=
      hK.isCompact.image_of_continuousOn (h.continuous.2.mono fun q hq => hq.2.1)
    have hzK : z ∈ v '' K := by
      refine hKc.isClosed.closure_subset (mem_closure_iff.2 fun O hO hzO => ?_)
      obtain ⟨_, ⟨hsO, hsI⟩, q, hq, rfl⟩ := mem_closure_iff.1 hz
        (O ∩ Complex.im ⁻¹' Ioo (z.im - 1) (z.im + 1))
        (hO.inter (isOpen_Ioo.preimage Complex.continuous_im)) ⟨hzO, by simp⟩
      exact ⟨v q, hsO, q, ⟨hq.1, fun h' => h.notMem_of_mem_interior hq.2 (Or.inl h'),
        Ioo_subset_Icc_self hsI⟩, rfl⟩
    obtain ⟨q, ⟨hqn, hqp, -⟩, rfl⟩ := hzK
    exact ⟨q, ⟨hqn, (h.mem_interior_iff (hnoE q hqn hqp)).2 hzS⟩, rfl⟩
  have hS : IsPreconnected S :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage Complex.reLm).isPreconnected
  obtain ⟨q, ⟨hqn, hqi⟩, hqv⟩ := hS.subset_of_closure_inter_subset hA hne hclosed
    (show w ∈ S from ⟨h0, h1⟩)
  exact ⟨q, fun h' => h.notMem_of_mem_interior hqi (Or.inl h'), hqv, hqn⟩

omit hJ hpos

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] h in
/-- A point over the old surface is carried back. -/
theorem mem_target_of_overOld {q : X} (hq : q ∈ e.overOld u) :
    u q ∈ e.map.target ∧ e.map.symm (u q) ∉ H.baseRegion := by
  obtain ⟨a, ha, hae⟩ := hq
  rw [← hae, e.map.left_inv (e.mem_source ha)]
  exact ⟨e.map.map_source (e.mem_source ha), ha⟩

/-- The punctures that lie on one side. -/
theorem mem_overOld_of_ne_crossing {q : X} (hq : q ∈ Pm ∪ Pp) (hne : u q ≠ e.crossing) :
    q ∈ e.overOld u := by
  refine (e.mem_overOld_or_overNew h q).resolve_right fun hn => hne ?_
  rcases hq with hq | hq
  · exact e.eq_crossing_of_mem (h.asymptotic.1.2 ▸ mem_image_of_mem u hq) hn
  · exact e.eq_crossing_of_mem (h.asymptotic.2.2 ▸ mem_image_of_mem u hq) hn

include hJ hpos

/-- The fibre over a point of the open strip loses one point. -/
theorem ncard_fibre_overOld {w : ℂ} (hw : w.re ∈ Ioo (0 : ℝ) 1)
    (hg : {q | q ∉ Pm ∪ Pp ∧ v q = w}.ncard = H'.genus) :
    {q : e.oldOpens h | (q : X) ∉ Pm ∪ Pp ∧ v q = w}.ncard = H.genus := by
  set F := {q | q ∉ Pm ∪ Pp ∧ v q = w}
  have hF : F.Finite := finite_of_ncard_pos (by rw [hg, e.genus_eq]; omega)
  obtain ⟨q₀, ⟨h1, h2, h3⟩, hu⟩ := e.existsUnique_crossing h hJ hpos (Ioo_subset_Icc_self hw)
  have himg : Subtype.val '' {q : e.oldOpens h | (q : X) ∉ Pm ∪ Pp ∧ v q = w} =
      F \ {q₀} := by
    ext q
    constructor
    · rintro ⟨⟨r, hr⟩, hr', rfl⟩
      refine ⟨hr', fun h' => (e.overOld_eq_compl h).subset hr ?_⟩
      rw [show r = q₀ from h']
      exact h3
    · rintro ⟨⟨hq, hqv⟩, hne⟩
      refine ⟨⟨q, (e.mem_overOld_or_overNew h q).resolve_right fun hn => hne ?_⟩, ⟨hq, hqv⟩, rfl⟩
      exact hu q ⟨hq, hqv, hn⟩
  rw [← ncard_image_of_injective _ Subtype.val_injective, himg,
    ncard_sdiff_singleton_of_mem (show q₀ ∈ F from ⟨h1, h2⟩), hg, e.genus_eq]
  omega

omit h hJ hpos in
/-- A chord is carried back. -/
theorem hasChord_restrict {U₀ : TopologicalSpace.Opens X} {q : U₀}
    {c : Fin (4 * k) × Fin (4 * k)} (hc : H'.HasChord u q c) :
    H.HasChord (fun r : U₀ => e.map.symm (u r)) q c := by
  obtain ⟨hlt, U, hU, θ, hθc, hθ, hends⟩ := hc
  refine ⟨hlt, Subtype.val ⁻¹' U, continuous_subtype_val.continuousAt.preimage_mem_nhds hU,
    θ ∘ Subtype.val, ?_, ?_, ?_⟩
  · exact hθc.comp continuous_subtype_val.continuousOn
      fun r hr => ⟨hr.1, fun h' => hr.2 (Subtype.ext h')⟩
  · intro r hr
    obtain ⟨h1, h2, h3⟩ := hθ r ⟨hr.1, fun h' => hr.2 (Subtype.ext h')⟩
    obtain ⟨a, ha, hae⟩ := e.chart_image.symm ▸ h1
    have hsym : e.map.symm (u r) = a := by rw [← hae, e.map.left_inv (e.source_endChart ha)]
    simp only [hsym, Function.comp_apply]
    rw [← hae, e.chart_eq a ha] at h2
    exact ⟨ha, h2, e.angle_eq ▸ h3⟩
  · intro U' hU' a ha
    rw [← e.angle_eq]
    obtain ⟨r, ⟨⟨⟨hrU', hrU⟩, hrb⟩, hrq⟩, hra⟩ := hends (Subtype.val '' U')
      (U₀.2.isOpenMap_subtype_val.image_mem_nhds hU') a ha
    obtain ⟨s, hs, rfl⟩ := hrU'
    refine ⟨s, ⟨⟨⟨hs, hrU⟩, ?_⟩, fun h' => hrq (congrArg Subtype.val h')⟩, hra⟩
    rw [ModelWithCorners.boundary_open]
    exact hrb

/-- **The restricted curve.** -/
theorem isCurve_restrict (hJJ : StructuresAgreeOn e.map H.baseRegionᶜ J J') :
    H.IsEmbeddedCurve J x y ρs (Subtype.val ⁻¹' Pm : Set (e.oldOpens h))
      (Subtype.val ⁻¹' Pp) (Subtype.val ⁻¹' E) (fun q => e.map.symm (u q)) (fun q => v q) := by
  set U₀ := e.oldOpens h
  have := h.source.2
  have := h.source.1
  have hub : ∀ q : U₀, u q ∈ e.map.target ∧ e.map.symm (u q) ∉ H.baseRegion := fun q =>
    e.mem_target_of_overOld q.2
  have hsrc : ∀ q : U₀, e.map.symm (u q) ∈ e.map.source := fun q =>
    e.map.map_target (hub q).1
  have hmem : ∀ {q : X}, q ∈ e.overOld u → ∀ {s : Set H.Surface}, s ⊆ e.map.source →
      (e.map.symm (u q) ∈ s ↔ u q ∈ e.map '' s) := fun hq s hs => by
    obtain ⟨hqt, -⟩ := e.mem_target_of_overOld hq
    conv_rhs => rw [← e.map.right_inv hqt]
    exact (e.map_mem_image_iff hs (e.map.map_target hqt)).symm
  have hinj : ∀ q r : U₀, e.map.symm (u q) = e.map.symm (u r) → u q = u r := fun q r hqr =>
    e.map.symm.injOn (hub q).1 (hub r).1 hqr
  have hends : ∀ (P : Set X) (g : H.Generator), P ⊆ Pm ∪ Pp →
      u '' P = (e.generatorEquiv g).1 →
      (fun q : U₀ => e.map.symm (u q)) '' (Subtype.val ⁻¹' P) = g.1 := by
    intro P g hP himg
    conv_rhs => rw [← e.generatorEquiv.symm_apply_apply g]
    show _ = e.map.symm '' ((e.generatorEquiv g).1 \ {e.crossing})
    rw [← himg]
    ext a
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact mem_image_of_mem _ ⟨mem_image_of_mem u hq, fun h' =>
        (e.overOld_eq_compl h).subset q.2
          (show u q ∈ e.newCurves from (mem_singleton_iff.1 h').symm ▸ e.crossing_mem_newCurves)⟩
    · rintro ⟨_, ⟨⟨q, hq, rfl⟩, hne⟩, rfl⟩
      exact ⟨⟨q, e.mem_overOld_of_ne_crossing h (hP hq) hne⟩, hq, rfl⟩
  refine
    { source := ⟨?_, BorderedRiemannSurface.of_opens U₀⟩
      punctures := ⟨?_, ?_, ?_, ?_⟩
      continuous := ⟨?_, ?_⟩
      holomorphic := ?_
      strip := fun q hq => h.strip q hq
      boundary := ?_
      eq_puncture_iff := ?_
      tendsto := ⟨?_, ?_⟩
      asymptotic := ⟨⟨?_, hends Pm x subset_union_left h.asymptotic.1.2⟩, ?_,
        hends Pp y subset_union_right h.asymptotic.2.2⟩
      branchedCover := ⟨?_, ?_⟩
      monotone := ?_
      avoids := fun q => (hub q).2
      embedded := ?_
      nonempty_chords := h.nonempty_chords
      chords := ?_ }
  · exact isCompact_iff_compactSpace.1 (e.isClopen_overOld h).isClosed.isCompact
  · exact (h.punctures.1.preimage (f := Subtype.val) Subtype.val_injective.injOn : _)
  · intro q hq
    rw [ModelWithCorners.boundary_open]
    exact h.punctures.2.1 hq
  · exact h.punctures.2.2.1.preimage _
  · exact h.punctures.2.2.2.preimage _
  · exact e.map.continuousOn_symm.comp_continuous (h.continuous.1.comp continuous_subtype_val)
      fun q => (hub q).1
  · exact h.continuous.2.comp continuous_subtype_val.continuousOn fun q hq => hq
  · intro c hc s U W
    rcases isEmpty_or_nonempty U₀ with hU | hU
    · exact (hU.false (c.symm (EuclideanHalfSpace.ofComplex 0))).elim
    obtain ⟨a, rfl⟩ := TopologicalSpace.Opens.chart_eq hU hc
    set f := chartAt (EuclideanHalfSpace 2) (a : X)
    obtain ⟨hsm, hW, heq⟩ := h.holomorphic f (chart_mem_atlas _ _)
    have hsub : s ⊆ {z : ℂ | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ f.target} :=
      fun z hz => ⟨hz.1, f.subtypeRestr_target_subset hU hz.2⟩
    have hso : IsOpen s := (isOpen_lt continuous_const Complex.continuous_im).inter
      ((f.subtypeRestr hU).open_target.preimage EuclideanHalfSpace.continuous_ofComplex)
    set G := u ∘ f.symm ∘ EuclideanHalfSpace.ofComplex
    set V := v ∘ f.symm ∘ EuclideanHalfSpace.ofComplex
    have hval : ∀ z ∈ s, ((f.subtypeRestr hU).symm (EuclideanHalfSpace.ofComplex z) : X) =
        f.symm (EuclideanHalfSpace.ofComplex z) := fun z hz =>
      f.subtypeRestr_symm_apply hU hz.2
    have hGt : ∀ z ∈ s, G z ∈ e.map.target ∧ e.map.symm (G z) ∉ H.baseRegion := fun z hz => by
      have h' := e.mem_target_of_overOld (Subtype.coe_prop
        ((f.subtypeRestr hU).symm (EuclideanHalfSpace.ofComplex z)))
      rwa [hval z hz] at h'
    have hUG : EqOn U (e.map.symm ∘ G) s := fun z hz =>
      congrArg (fun q => e.map.symm (u q)) (hval z hz)
    have hWV : EqOn W V s := fun z hz => congrArg v (hval z hz)
    refine ⟨(e.smooth_symm.comp (hsm.mono hsub) fun z hz => (hGt z hz).1).congr hUG,
      (hW.mono hsub).congr hWV, fun z hz => ?_⟩
    obtain ⟨h1, h2⟩ := heq z (hsub hz)
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G z :=
      ((hsm.mono hsub).contMDiffAt (hso.mem_nhds hz)).mdifferentiableAt (by simp)
    have hde : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map.symm (G z) :=
      (e.smooth_symm.contMDiffAt (e.map.open_target.mem_nhds (hGt z hz).1)).mdifferentiableAt
        (by simp)
    have hUz : U z = e.map.symm (G z) := hUG hz
    have hU : ∀ w : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z w : ℂ) =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.map.symm (G z) : ℂ →L[ℝ] ℂ)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) G z w) := fun w => by
      rw [(eventuallyEq_of_mem (hso.mem_nhds hz) hUG).mfderiv_eq, mfderiv_comp z hde hd]
      rfl
    have hre : (V z).re ∈ Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self (h.re_mem_Ioo
        (BorderedRiemannSurface.insideParam_mem_interior (chart_mem_atlas _ _) (hsub hz)))
    constructor
    · refine e.injective_mfderiv (e.map.map_target (hGt z hz).1) ?_
      rw [hU Complex.I]
      refine (e.mfderiv_map_symm (hGt z hz).1 _).trans ?_
      have key : ∀ (b : H.Surface) (_ : b = e.map.symm (G z)) (w : ℂ),
          (J (W z).re b w : ℂ) = J (V z).re (e.map.symm (G z)) w := by
        rintro b rfl w
        rw [hWV hz]
      have key' : ∀ (b : H'.Surface) (_ : b = G z) (w : ℂ),
          (J' (V z).re b w : ℂ) = J' (V z).re (G z) w := by
        rintro b rfl w
        rfl
      refine h1.trans ?_
      refine ((congrArg (fun w : ℂ => (J' (V z).re (G z) w : ℂ))
        (e.mfderiv_map_symm (hGt z hz).1 _).symm).trans
          (key' _ (e.map.right_inv (hGt z hz).1) _).symm).trans ?_
      refine (hJJ _ hre _ (hGt z hz).2 _).symm.trans (congrArg _ ?_)
      rw [hU 1]
      exact (key _ hUz _).symm
    · refine h2.imp (fun hne => ?_) fun hne => ?_
      · intro h0
        refine hne ((e.mfderiv_map_symm (hGt z hz).1 _).symm.trans
          ((congrArg _ ((hU 1).symm.trans h0)).trans (map_zero _)))
      · rwa [(eventuallyEq_of_mem (hso.mem_nhds hz) hWV).deriv_eq]
  · rintro q ⟨hb, hp⟩
    rw [ModelWithCorners.boundary_open] at hb
    have hb' := h.boundary q ⟨hb, hp⟩
    rw [← e.map.right_inv (hub q).1, e.map_mem_alphaSet_iff (hsrc q),
      e.map_mem_betaSet_iff (hsrc q)] at hb'
    exact hb'
  · intro q
    refine ⟨fun h' => (h.eq_puncture_iff q).1 ?_, fun h' => ?_⟩
    · rw [← e.map.right_inv (hub q).1, h', e.map_puncture]
    · rw [(h.eq_puncture_iff q).2 h', ← e.map_puncture,
        e.map.left_inv (e.source_endChart H.endChart_spec.1)]
  · intro q hq
    refine (h.tendsto.1 q hq).comp (tendsto_nhdsWithin_iff.2
      ⟨continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with r hr using fun h' => hr (Subtype.ext h')
  · intro q hq
    refine (h.tendsto.2 q hq).comp (tendsto_nhdsWithin_iff.2
      ⟨continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with r hr using fun h' => hr (Subtype.ext h')
  · intro q hq r hr hqr
    exact Subtype.ext (h.asymptotic.1.1 hq hr (hinj q r hqr))
  · intro q hq r hr hqr
    exact Subtype.ext (h.asymptotic.2.1 hq hr (hinj q r hqr))
  · intro q
    obtain ⟨p, hpc, hp⟩ := h.branchedCover.1 q
    have hsub : connectedComponent (q : X) ⊆ e.overOld u :=
      (e.isClopen_overOld h).connectedComponent_subset q.2
    refine ⟨⟨p, hsub hpc⟩, ?_, hp⟩
    have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponent (q : X) : Set U₀) := by
      refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
      convert isPreconnected_connectedComponent (x := (q : X))
      exact Subset.antisymm (image_preimage_subset _ _) fun r hr => ⟨⟨r, hsub hr⟩, hr, rfl⟩
    exact hpre.subset_connectedComponent mem_connectedComponent hpc
  · obtain ⟨B, hB, hcount⟩ := h.branchedCover.2
    exact ⟨B, hB, fun w hw hwB => e.ncard_fibre_overOld h hJ hpos hw (hcount w hw hwB)⟩
  · intro t
    obtain ⟨hb, ha, harc⟩ := h.monotone t
    have key : ∀ (p : ℂ) (s : Set H.Surface), s ⊆ e.map.source →
        (∃! q, q ∉ Pm ∪ Pp ∧ v q = p ∧ u q ∈ e.map '' s) →
        ∃! q : U₀, q ∉ (Subtype.val ⁻¹' Pm ∪ Subtype.val ⁻¹' Pp : Set U₀) ∧ v q = p ∧
          e.map.symm (u q) ∈ s := by
      rintro p s hs ⟨q, ⟨h1, h2, h3⟩, huq⟩
      have hq : q ∈ e.overOld u := by
        refine (e.mem_overOld_or_overNew h q).resolve_right fun hn => ?_
        obtain ⟨a, ha, hae⟩ := h3
        exact e.map_notMem_newCurves (hs ha) (hae ▸ hn)
      refine ⟨⟨q, hq⟩, ⟨h1, h2, (hmem hq hs).2 h3⟩, fun r hr => Subtype.ext (huq r
        ⟨hr.1, hr.2.1, (hmem r.2 hs).1 hr.2.2⟩)⟩
    refine ⟨fun j => ?_, fun i => ?_, fun i => ?_⟩
    · refine key _ _ (fun a ha => e.mem_source_of_mem (Or.inr (mem_iUnion.2 ⟨j, ha⟩))) ?_
      rw [e.beta_image]
      exact hb _
    · refine key _ _ (fun a ha =>
        e.mem_source_of_mem (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, ha⟩))))) ?_
      rw [e.alpha_image]
      exact ha _
    · have hs : range (H.arc i) ⊆ e.map.source := fun a ha =>
        e.mem_source_of_mem (Or.inl (Or.inr (mem_iUnion.2 ⟨i, ha⟩)))
      intro q hq r hr
      exact Subtype.ext (harc i ⟨hq.1, hq.2.1, e.arc_image i ▸ (hmem q.2 hs).1 hq.2.2⟩
        ⟨hr.1, hr.2.1, e.arc_image i ▸ (hmem r.2 hs).1 hr.2.2⟩)
  · intro q hq r hr hqr
    exact Subtype.ext (h.embedded hq hr (Prod.ext (hinj q r (congrArg Prod.fst hqr :))
      (congrArg Prod.snd hqr :)))
  · obtain ⟨t, lab, ht, hlab, hq⟩ := h.chords
    have hE : ∀ q ∈ E, q ∈ e.overOld u := fun q hq =>
      (e.mem_overOld_or_overNew h q).resolve_right fun hn => e.notMem_of_mem_overNew h hn hq
    let ι : (Subtype.val ⁻¹' E : Set U₀) ≃ E :=
      { toFun := fun q => ⟨q.1.1, q.2⟩
        invFun := fun q => ⟨⟨q.1, hE q.1 q.2⟩, q.2⟩
        left_inv := fun q => rfl
        right_inv := fun q => rfl }
    refine ⟨t, lab ∘ ι, ht, hlab.comp ι.bijective.bijOn_univ, fun q => ⟨(hq (ι q)).1, ?_⟩⟩
    exact e.hasChord_restrict (hq (ι q)).2

/-- **The image of the curve.** -/
theorem image_restrict :
    (fun q => (u q, v q)) '' (Pm ∪ Pp ∪ E)ᶜ =
      (fun w : H.Surface × ℂ => (e.map w.1, w.2)) ''
          ((fun q : e.oldOpens h => (e.map.symm (u q), v q)) ''
            (Subtype.val ⁻¹' Pm ∪ Subtype.val ⁻¹' Pp ∪ Subtype.val ⁻¹' E)ᶜ) ∪
        {e.crossing} ×ˢ {w : ℂ | w.re ∈ Icc (0 : ℝ) 1} := by
  ext ⟨a, w⟩
  constructor
  · rintro ⟨q, hq, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    rcases e.mem_overOld_or_overNew h q with hqo | hqn
    · exact Or.inl ⟨_, ⟨⟨q, hqo⟩, hq, rfl⟩,
        Prod.ext (e.map.right_inv (e.mem_target_of_overOld hqo).1) rfl⟩
    · exact Or.inr ⟨e.eq_crossing h hJ hpos hqn, h.strip q fun h' => hq (Or.inl h')⟩
  · rintro (⟨_, ⟨q, hq, rfl⟩, he⟩ | ⟨ha, hw⟩)
    · refine ⟨q, hq, ?_⟩
      rw [← he]
      exact Prod.ext (e.map.right_inv (e.mem_target_of_overOld q.2).1).symm rfl
    · obtain ⟨q, ⟨hq, hqv, hqn⟩, -⟩ := e.existsUnique_crossing h hJ hpos hw
      exact ⟨q, fun h' => h'.elim hq (e.notMem_of_mem_overNew h hqn),
        Prod.ext ((e.eq_crossing h hJ hpos hqn).trans (mem_singleton_iff.1 ha).symm) hqv⟩

end BorderedFloer.BaseStabilisation
