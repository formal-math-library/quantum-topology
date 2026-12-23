/-
Coordinates of a double in which an almost holomorphic embedding is holomorphic.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BareMap
import Canon.Lemmas.BareCurves.Domains.HolomorphicFunctions
import Canon.Lemmas.BareCurves.Domains.RealFunctions
import Canon.Lemmas.BareCurves.DoubleFunctions
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicUpTo
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Extension

/-!
# Almost holomorphic embeddings of surfaces with boundary

An embedding of a part of a surface with boundary that changes the complex structure a little is
holomorphic for a small change of coordinates of the double: a real function on the double of the
target, composed with the embedding, determines the change.

## Main results

* `BareCurves.Double.exists_coordinateChange`
-/

open BorderedRiemannSurface (toComplex_chart_im_pos)
open EuclideanHalfSpace Filter MeasurableRiemann Set StableMappingClass.Moduli Topology
open TopologicalSpace (Opens)
open scoped ComplexConjugate ContDiff Manifold

noncomputable section

namespace BareCurves.Double

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

theorem extend_lower_of_mem_interior (b : S → ℂ) {s : S} (hs : s ∈ (𝓡∂ 2).interior S) :
    extend b (lower s) = conj (b s) :=
  extend_lower fun h => absurd h (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hs)

variable [BorderedRiemannSurface S]

/-- The extension of an almost holomorphic function is almost holomorphic. -/
theorem isAlmostHolomorphicOn_extend {k : ℝ} {V : Set S} (hV : IsOpen V)
    (hVi : V ⊆ (𝓡∂ 2).interior S) {b : S → ℂ} (hb : ∀ s ∈ V,
      let e := chartAt (EuclideanHalfSpace 2) s
      let g : ℂ → ℂ := b ∘ e.symm ∘ ofComplex
      ContDiffAt ℝ 1 g (toComplex (e s)) ∧
        ‖wirtingerBar g (toComplex (e s))‖ ≤ k * ‖wirtinger g (toComplex (e s))‖) :
    IsAlmostHolomorphicOn k (fold ⁻¹' V) (extend b) := by
  have key (x : Double S) (hx : x ∈ fold ⁻¹' V) :
      ContDiffAt ℝ 1 (extend b ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ∧
        ‖wirtingerBar (extend b ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)‖ ≤
          k * ‖wirtinger (extend b ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)‖ := by
    obtain ⟨s, hs, h⟩ := exists_of_fold_mem hx
    set e := chartAt (EuclideanHalfSpace 2) s
    set g : ℂ → ℂ := b ∘ e.symm ∘ ofComplex
    have he : e ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ _
    have hse : s ∈ e.source := mem_chart_source _ s
    have hpos : 0 < (toComplex (e s)).im := toComplex_chart_im_pos he hse (hVi hs)
    obtain ⟨hg, hgk⟩ := hb s hs
    have hnear : ∀ᶠ w in 𝓝 (toComplex (e s)), 0 < w.im ∧ e.symm (ofComplex w) ∈ V := by
      refine Eventually.and ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos) ?_
      have h1 : ContinuousAt (fun w => e.symm (ofComplex w)) (toComplex (e s)) :=
        ContinuousAt.comp (by
          rw [ofComplex_toComplex]
          exact e.continuousAt_symm (e.map_source hse)) continuous_ofComplex.continuousAt
      exact h1.preimage_mem_nhds (hV.mem_nhds (by rwa [ofComplex_toComplex, e.left_inv hse]))
    rcases h with rfl | rfl
    · have h1 : chartAt ℂ (upper s) (upper s) = toComplex (e s) := coord_upper e s
      have h2 : extend b ∘ (chartAt ℂ (upper s)).symm =ᶠ[𝓝 (toComplex (e s))] g := by
        filter_upwards [hnear] with w hw
        show extend b (point e w) = _
        rw [point_of_nonneg e hw.1.le, extend_upper, up_of_nonneg hw.1.le]
        rfl
      obtain ⟨h3, h4⟩ := wirtinger_congr h2
      rw [h1, h3, h4]
      exact ⟨hg.congr_of_eventuallyEq h2, hgk⟩
    · have h1 : chartAt ℂ (lower s) (lower s) = conj (toComplex (e s)) := coord_lower he hse
      have h2 : extend b ∘ (chartAt ℂ (lower s)).symm =ᶠ[𝓝 (conj (toComplex (e s)))]
          fun w => conj (g (conj w)) := by
        have h5 : Tendsto (fun w : ℂ => conj w) (𝓝 (conj (toComplex (e s))))
            (𝓝 (toComplex (e s))) := by
          simpa using Complex.continuous_conj.tendsto (conj (toComplex (e s)))
        filter_upwards [h5.eventually hnear] with w hw
        have h6 : up w = ofComplex (conj w) := by rw [← up_conj, up_of_nonneg hw.1.le]
        show extend b (point e w) = _
        rw [point, if_neg (by simpa using hw.1), h6, extend_lower_of_mem_interior b (hVi hw.2)]
        rfl
      obtain ⟨h3, h4⟩ := wirtinger_congr h2
      have h5 : ContDiffAt ℝ 1 g (conj (conj (toComplex (e s)))) := by rwa [Complex.conj_conj]
      obtain ⟨h6, h7⟩ := Kleinian.Deformation.wirtinger_conj_conj (h5.differentiableAt one_ne_zero)
      rw [h1, h3, h4, h6, h7, RCLike.norm_conj, RCLike.norm_conj, Complex.conj_conj]
      exact ⟨(Complex.conjCLE.contDiff.contDiffAt.comp _ (h5.comp _
        Complex.conjCLE.contDiff.contDiffAt)).congr_of_eventuallyEq h2, hgk⟩
  exact ⟨hV.preimage continuous_fold, fun x hx => (key x hx).1, fun x hx => (key x hx).2⟩

variable {T : Type*} [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T] {ψ : S → T} {O : Opens S} {δ : ℝ}

/-- A holomorphic function after an almost holomorphic map. -/
theorem norm_wirtingerBar_comp_le (h : SkeinCount.IsHolomorphicUpTo δ fun p : O => ψ p)
    {F : Double T → ℂ} {s : S} (hs : s ∈ O) (hi : s ∈ (𝓡∂ 2).interior S)
    (hF : ∀ᶠ x in 𝓝 (upper (ψ s)), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F x) :
    let e := chartAt (EuclideanHalfSpace 2) s
    let g : ℂ → ℂ := (fun s => F (upper (ψ s))) ∘ e.symm ∘ ofComplex
    ContDiffAt ℝ 1 g (toComplex (e s)) ∧
      ‖wirtingerBar g (toComplex (e s))‖ ≤ δ * ‖wirtinger g (toComplex (e s))‖ := by
  intro e g
  have hne : Nonempty O := ⟨⟨s, hs⟩⟩
  set e₀ := chartAt (EuclideanHalfSpace 2) (⟨s, hs⟩ : O)
  set e' := chartAt (EuclideanHalfSpace 2) (ψ s)
  have he : e ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ _
  have hse : s ∈ e.source := mem_chart_source _ s
  have hpos : 0 < (toComplex (e s)).im := toComplex_chart_im_pos he hse hi
  have hse₀ : (⟨s, hs⟩ : O) ∈ e₀.source := mem_chart_source _ _
  have hes : ofComplex (toComplex (e s)) = e₀ ⟨s, hs⟩ := ofComplex_toComplex _
  set g₀ : ℂ → ℂ := toComplex ∘ (e' ∘ (fun p : O => ψ p) ∘ e₀.symm) ∘ ofComplex
  have hmem : ofComplex (toComplex (e s)) ∈ e₀.target ∩ e₀.symm ⁻¹' ((fun p : O => ψ p) ⁻¹'
      e'.source) := by
    rw [hes]
    refine ⟨e₀.map_source hse₀, ?_⟩
    rw [mem_preimage, e₀.left_inv hse₀]
    exact mem_chart_source _ (ψ s)
  obtain ⟨h1, h2⟩ := h.2 e₀ (chart_mem_atlas _ _) e' (chart_mem_atlas _ _) _ hpos hmem
  set c := chartAt ℂ (upper (ψ s))
  have hc : c (upper (ψ s)) = g₀ (toComplex (e s)) := by
    show coord e' (upper (ψ s)) = toComplex (e' (ψ (e₀.symm (ofComplex (toComplex (e s))))))
    rw [coord_upper, hes, e₀.left_inv hse₀]
  have hu : AnalyticAt ℂ (F ∘ c.symm) (g₀ (toComplex (e s))) :=
    hc ▸ analyticAt_chart (mem_chart_source ℂ _) hF
  have heq : g =ᶠ[𝓝 (toComplex (e s))] (F ∘ c.symm) ∘ g₀ := by
    filter_upwards [(SkeinCount.isOpen_chartDomain h.1 e₀ e').mem_nhds ⟨hpos, hmem⟩] with w hw
    have h3 : ((e₀.symm (ofComplex w) : O) : S) = e.symm (ofComplex w) :=
      e.subtypeRestr_symm_apply hne hw.2.1
    show F (upper (ψ (e.symm (ofComplex w)))) = F (point e' (toComplex (e' (ψ (e₀.symm
      (ofComplex w))))))
    rw [point_of_nonneg e' (e' _).2, up_toComplex, e'.left_inv hw.2.2]
    exact congrArg (fun s => F (upper (ψ s))) h3.symm
  refine ⟨((hu.contDiffAt.restrict_scalars ℝ).comp _ (h1.of_le (by simp))
    ).congr_of_eventuallyEq heq, ?_⟩
  obtain ⟨h3, h4⟩ := wirtinger_congr heq
  obtain ⟨h5, h6⟩ := wirtinger_comp (hu.differentiableAt.restrictScalars ℝ)
    (h1.differentiableAt (by simp))
  obtain ⟨-, h7⟩ := wirtinger_of_differentiableAt hu.differentiableAt
  have h8 : ‖wirtingerBar g₀ (toComplex (e s))‖ ≤ δ * ‖wirtinger g₀ (toComplex (e s))‖ := by
    rw [wirtinger, wirtingerBar, norm_div, norm_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 (norm_nonneg _)
  rw [h3, h4, h5, h6, h7, zero_mul, zero_mul, add_zero, add_zero, norm_mul, norm_mul,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left h8 (norm_nonneg _)

/-- The first copy of an open set of interior points is open. -/
theorem isOpen_image_upper {V : Set S} (hV : IsOpen V) (hVi : V ⊆ (𝓡∂ 2).interior S) :
    IsOpen (upper '' V) := by
  have h : upper '' V = fold ⁻¹' V ∩ (range lower)ᶜ := by
    ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨hs, ?_⟩
      rintro ⟨t, ht⟩
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hVi hs)
        (upper_eq_lower_iff.1 ht.symm).2
    · rintro ⟨hx, hx'⟩
      obtain ⟨s, hs, rfl | rfl⟩ := exists_of_fold_mem hx
      exacts [⟨s, hs, rfl⟩, (hx' ⟨s, rfl⟩).elim]
  rw [h]
  exact (hV.preimage continuous_fold).inter isClosedEmbedding_lower.isClosed_range.isOpen_compl

/-- **Almost holomorphic embeddings** are holomorphic for a small change of coordinates. -/
theorem exists_coordinateChange [CompactSpace T] (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (hψ : IsOpenEmbedding fun p : O => ψ p) (h : SkeinCount.IsHolomorphicUpTo δ fun p : O => ψ p) :
    ∃ c : CoordinateChange (Double S), (∀ x, IsNormalisedQC δ (c.map x)) ∧ c.IsReal swap ∧
      ∀ s ∈ O, s ∈ (𝓡∂ 2).interior S → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
        (fun y : c.Surface => upper (ψ (fold (c.toSurface.symm y)))) (c.toSurface (upper s)) := by
  obtain ⟨E, F, -, -, hEτ, hFτ, -, hF, -⟩ :=
    (isRealStructure_swap (S := T)).exists_generic_function ∅
  have hEo : IsOpen (E : Set (Double T))ᶜ := E.finite_toSet.isClosed.isOpen_compl
  have hFe {x : Double T} (hx : x ∉ E) : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y :=
    eventually_of_mem (hEo.mem_nhds hx) fun y hy => (hF y hy).1
  have hi : IsOpen ((𝓡∂ 2).interior S) := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  have hψc : ContinuousOn ψ O := continuousOn_iff_continuous_domRestrict.2 hψ.continuous
  set b : S → ℂ := fun s => F (upper (ψ s))
  set V : Set S := (𝓡∂ 2).interior S ∩ (O ∩ ψ ⁻¹' (upper ⁻¹' (E : Set (Double T))ᶜ))
  have hV : IsOpen V := hi.inter (hψc.isOpen_inter_preimage O.isOpen
    (hEo.preimage isClosedEmbedding_upper.continuous))
  have ha := isAlmostHolomorphicOn_extend (k := δ) (b := b) hV inter_subset_left fun s hs =>
    norm_wirtingerBar_comp_le h hs.2.1 hs.1 (hFe hs.2.2)
  obtain ⟨c, hc, hcτ, hcV⟩ := BareCurves.exists_coordinateChange isRealStructure_swap h₀ h₁ ha
    (fun x => by rw [mem_preimage, fold_swap, mem_preimage]) fun x hx => by
      obtain ⟨s, hs, rfl | rfl⟩ := exists_of_fold_mem hx
      · rw [swap_upper, extend_lower_of_mem_interior b hs.1, extend_upper]
      · rw [swap_lower, extend_lower_of_mem_interior b hs.1, extend_upper, Complex.conj_conj]
  refine ⟨c, hc, hcτ, fun s hs hsi => ?_⟩
  -- the embedding on the first copy
  set Ψ : c.Surface → Double T := fun y => upper (ψ (fold (c.toSurface.symm y)))
  set G : Set c.Surface := c.toSurface.symm ⁻¹' (upper '' ((𝓡∂ 2).interior S ∩ O))
  have hG : IsOpen G := (isOpen_image_upper (hi.inter O.isOpen) inter_subset_left).preimage
    c.toSurface.symm.continuous
  have hsG : c.toSurface (upper s) ∈ G := ⟨s, ⟨hsi, hs⟩, (c.toSurface.symm_apply_apply _).symm⟩
  have hGO {y : c.Surface} (hy : y ∈ G) : fold (c.toSurface.symm y) ∈ (𝓡∂ 2).interior S ∩ O := by
    obtain ⟨t, ht, h⟩ := hy
    rwa [← h]
  have hΨ : ContinuousOn Ψ G := isClosedEmbedding_upper.continuous.comp_continuousOn
    (hψc.comp (continuous_fold.comp c.toSurface.symm.continuous).continuousOn
      fun y hy => (hGO hy).2)
  have hΨi : InjOn Ψ G := by
    rintro y ⟨t, ht, h⟩ y' ⟨t', ht', h'⟩ hy
    have h1 : ψ t = ψ t' := by
      have h2 := isClosedEmbedding_upper.injective hy
      rwa [← h, ← h'] at h2
    have h2 := hψ.injective (a₁ := ⟨t, ht.2⟩) (a₂ := ⟨t', ht'.2⟩) h1
    exact c.toSurface.symm.injective (h.symm.trans ((congrArg (fun p : O => upper (p : S)) h2).trans
      h'))
  have hd {y : c.Surface} (hy : y ∈ G) (hyE : Ψ y ∉ E) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Ψ y := by
    have h1 := isLocalDiffeomorphAt_of_order_sub_eq_one (hFe hyE) (hF _ hyE).2
    have h2 := hcV (c.toSurface.symm y) ⟨(hGO hy).1, (hGO hy).2, hyE⟩
    rw [c.toSurface.apply_symm_apply] at h2
    have h3 {y : c.Surface} (hy : y ∈ G) : (extend b ∘ c.toSurface.symm) y = F (Ψ y) := by
      obtain ⟨t, ht, h⟩ := hy
      show extend b (c.toSurface.symm y) = F (upper (ψ (fold (c.toSurface.symm y))))
      rw [← h]
      exact extend_upper b t
    refine (MDifferentiableAt.comp_of_eq y (h1.localInverse_contMDiffAt.mdifferentiableAt (by simp))
      h2 (h3 hy)).congr_of_eventuallyEq ?_
    filter_upwards [hG.mem_nhds hy, (hΨ.continuousAt (hG.mem_nhds hy)).eventually
      h1.localInverse_eventuallyEq_left] with y' hy' h4
    rw [Function.comp_apply, h3 hy']
    exact h4.symm
  have hfin : (G ∩ Ψ ⁻¹' E).Finite := Finite.of_finite_image (E.finite_toSet.subset
    (image_subset_iff.2 inter_subset_right)) (hΨi.mono inter_subset_left)
  refine mdifferentiableAt_of_eventually (hΨ.continuousAt (hG.mem_nhds hsG)) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hG.mem_nhds hsG),
    mem_nhdsWithin_of_mem_nhds ((hfin.subset (sdiff_subset (t := {c.toSurface (upper s)}))
      ).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with y hy hyG hyE
  exact hd hyG fun h => hyE ⟨⟨hyG, h⟩, hy⟩

end BareCurves.Double

end
