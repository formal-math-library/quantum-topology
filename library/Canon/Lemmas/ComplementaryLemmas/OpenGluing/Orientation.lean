/-
Holomorphic isomorphisms keep the orientation of the boundary.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.PieceMap
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.RiemannMap

/-!
# Orientation of the boundary

An isomorphism of pieces of Riemann surfaces that is holomorphic inside keeps the orientation of the
boundary circles.  The reason is that the mean of the logarithm of the absolute value of a function
on an annulus changes with the radius like the winding number of the function.

## Main results

* `isIncreasing_of_annulus`: a function on an annulus.
* `isIncreasing_of_pieceMap`: an isomorphism of pieces.
-/

open Complex Filter Function MeasureTheory Set Topology
open scoped Manifold

noncomputable section

namespace ComplementaryLemmas.GluingStage

/-- The nearest point with real part in `[a, 0]`. -/
def clamp (a : ℝ) (z : ℂ) : ℂ := (max a (min z.re 0) : ℝ) + z.im * I

theorem continuous_clamp (a : ℝ) : Continuous (clamp a) := by
  unfold clamp
  fun_prop

theorem clamp_of_mem {a : ℝ} {z : ℂ} (h : z.re ∈ Icc a 0) : clamp a z = z := by
  rw [clamp, min_eq_left h.2, max_eq_right h.1, re_add_im]

theorem re_clamp_mem {a : ℝ} (ha : a ≤ 0) (z : ℂ) : (clamp a z).re ∈ Icc a 0 := by
  simp [clamp, ha]

/-- A continuous logarithm along a function with a period changes by a constant in each period. -/
theorem exists_add_period {L : ℂ → ℂ} (hL : Continuous L)
    (h : ∀ z, exp (L (z + 2 * Real.pi * I)) = exp (L z)) :
    ∃ n : ℤ, ∀ z, L (z + 2 * Real.pi * I) = L z + n * (2 * Real.pi * I) := by
  choose n hn using fun z => exp_eq_exp_iff_exists_int.1 (h z)
  have hc : Continuous n := by
    refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
    have : ((↑) : ℤ → ℝ) ∘ n = fun z => (L (z + 2 * Real.pi * I) - L z).im / (2 * Real.pi) := by
      ext z
      rw [hn z, add_sub_cancel_left]
      simp [Real.pi_ne_zero]
    rw [this]
    fun_prop
  exact ⟨n 0, fun z => PreconnectedSpace.constant inferInstance hc (x := z) (y := 0) ▸ hn z⟩

/-- **A holomorphic function keeps the orientation of the boundary**: a function on an annulus with
outer circle the unit circle, without zeros, that maps the unit circle to itself and the inner
circle into its interior. -/
theorem isIncreasing_of_annulus {ψ : Circle ≃ₜ Circle} {r : ℝ} (hr : r ∈ Ioo 0 1) {g : ℂ → ℂ}
    (hc : ContinuousOn g {u | ‖u‖ ∈ Icc r 1}) (hd : DifferentiableOn ℂ g {u | ‖u‖ ∈ Ioo r 1})
    (h0 : ∀ u : ℂ, ‖u‖ ∈ Icc r 1 → g u ≠ 0) (h1 : ∀ u : ℂ, ‖u‖ = r → ‖g u‖ < 1)
    (hψ : ∀ ζ : Circle, g ζ = ψ ζ) : IsIncreasing ψ := by
  obtain ⟨a, rfl⟩ : ∃ a, Real.exp a = r := ⟨_, Real.exp_log hr.1⟩
  have ha : a < 0 := Real.exp_lt_one_iff.1 hr.2
  have hmem : ∀ z, ‖exp (clamp a z)‖ ∈ Icc (Real.exp a) 1 := fun z => by
    have := re_clamp_mem ha.le z
    rw [norm_exp]
    exact ⟨Real.exp_le_exp.2 this.1, Real.exp_le_one_iff.2 this.2⟩
  have hG : Continuous fun z => g (exp (clamp a z)) :=
    hc.comp_continuous (continuous_exp.comp (continuous_clamp a)) hmem
  obtain ⟨L, hL, hexp⟩ := StatementNotions.OpenModuli.exists_continuous_exp_eq hG
    fun z => h0 _ (hmem z)
  obtain ⟨n, hn⟩ := exists_add_period hL fun z => by
    have : clamp a (z + 2 * Real.pi * I) = clamp a z + 2 * Real.pi * I := by
      simp [clamp, add_mul, add_assoc]
    rw [hexp, hexp, this, exp_add, exp_two_pi_mul_I, mul_one]
  have hre : ∀ z, Real.exp (L z).re = ‖g (exp (clamp a z))‖ := fun z => by
    rw [← norm_exp, hexp]
  have hre0 : ∀ t : ℝ, (L (t * I)).re = 0 := fun t => by
    have h2 : clamp a (t * I) = t * I := clamp_of_mem (by simp [ha.le])
    have h3 := hre (t * I)
    rw [h2, ← Circle.coe_exp, hψ, Circle.norm_coe] at h3
    exact Real.exp_eq_one_iff _ |>.1 h3
  have hrea : ∀ t : ℝ, (L (a + t * I)).re < 0 := fun t => by
    have h2 : clamp a (a + t * I) = a + t * I := clamp_of_mem (by simp [ha.le])
    have h3 := hre (a + t * I)
    rw [h2] at h3
    refine Real.exp_lt_one_iff.1 (h3.trans_lt (h1 _ ?_))
    rw [norm_exp]
    simp
  -- the logarithm increases along the unit circle
  have hn0 : 0 < n := by
    have hdiff : DifferentiableOn ℂ L (Ioo (min a 0) (max a 0) ×ℂ univ) := by
      rintro z ⟨hz, -⟩
      rw [min_eq_left ha.le, max_eq_right ha.le] at hz
      have hopen : IsOpen {u : ℂ | ‖u‖ ∈ Ioo (Real.exp a) 1} := isOpen_Ioo.preimage continuous_norm
      have hz' : ‖exp z‖ ∈ Ioo (Real.exp a) 1 := by
        rw [norm_exp]
        exact ⟨Real.exp_lt_exp.2 hz.1, Real.exp_lt_one_iff.2 hz.2⟩
      refine (Port.differentiableAt_of_exp_eq (f := g ∘ exp) hL.continuousAt ?_
        ((hd.differentiableAt (hopen.mem_nhds hz')).comp z
          differentiableAt_exp)).differentiableWithinAt
      filter_upwards [(isOpen_Ioo.preimage continuous_re).mem_nhds hz] with w hw
      rw [hexp, clamp_of_mem (Ioo_subset_Icc_self hw)]
      rfl
    have key := integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn L a
      (2 * Real.pi * I) hL.continuousOn
      (by simpa using hdiff.mono (reProdIm_subset_iff.2 (prod_mono le_rfl (subset_univ _))))
    have hz : (2 * Real.pi * I : ℂ).re = 0 := by simp
    have hz' : (2 * Real.pi * I : ℂ).im = 2 * Real.pi := by simp
    rw [hz, hz', ofReal_re, ofReal_im, ← intervalIntegral.integral_sub
      (by exact (hL.comp (by fun_prop)).intervalIntegrable _ _)
      (by exact (hL.comp (by fun_prop)).intervalIntegrable _ _)] at key
    have h2 : ∀ x : ℝ, L (x + (0 : ℝ) * I) - L (x + (2 * Real.pi : ℝ) * I) =
        -(n * (2 * Real.pi * I)) := fun x => by
      rw [ofReal_zero, zero_mul, add_zero, ofReal_mul, ofReal_ofNat, hn, sub_add_cancel_left]
    simp only [h2, intervalIntegral.integral_const] at key
    have h3 : ∀ f : ℝ → ℂ, Continuous f → (∫ y in 0..2 * Real.pi, f y).re =
        ∫ y in 0..2 * Real.pi, (f y).re := fun f hf =>
      (reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)).symm
    have h4 : (∫ y : ℝ in 0..2 * Real.pi, L (y * I)).re = 0 := by
      rw [h3 _ (by fun_prop)]
      simp [hre0]
    have h5 : (∫ y : ℝ in 0..2 * Real.pi, L (a + y * I)).re < 0 := by
      rw [h3 _ (by fun_prop)]
      have := intervalIntegral.intervalIntegral_pos_of_pos_on
        (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t _ => neg_pos.2 (hrea t))
        Real.two_pi_pos
      simpa using this
    have h6 := congrArg im key
    simp only [ofReal_zero, zero_add, sub_im, add_im, smul_eq_mul, I_mul_im, h4, zero_im] at h6
    simp at h6
    by_contra hn0
    have : (n : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hn0
    have := mul_nonneg_of_nonpos_of_nonpos ha.le
      (mul_nonpos_of_nonpos_of_nonneg this Real.two_pi_pos.le)
    linarith
  -- the angle
  let f : ℝ → ℝ := fun t => (L (t * I)).im
  have hf : Continuous f := by fun_prop
  have hfψ : ∀ t, ψ (Circle.exp t) = Circle.exp (f t) := fun t => by
    refine Circle.ext ?_
    have h2 : clamp a (t * I) = t * I := clamp_of_mem (by simp [ha.le])
    have h3 : L (t * I) = f t * I := Complex.ext (by simp [hre0]) (by simp [f])
    rw [← hψ, Circle.coe_exp, Circle.coe_exp, ← h3, hexp, h2]
  have hper : ∀ (m : ℤ) t, f (t + m * (2 * Real.pi)) = f t + m * (2 * Real.pi) * n := by
    have h2 : Periodic (fun t => f t - t * n) (2 * Real.pi) := fun t => by
      have h3 := congrArg im (hn (t * I))
      rw [← add_mul, add_im, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_add] at h3
      simp only [f, h3]
      simp
      ring
    intro m t
    have h3 : f (t + m * (2 * Real.pi)) - (t + m * (2 * Real.pi)) * n = f t - t * n :=
      h2.int_mul m t
    linear_combination h3
  have hinj : Injective f := fun t t' h => by
    have h2 : Circle.exp t = Circle.exp t' := ψ.injective (by rw [hfψ, hfψ, h])
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h2
    rw [hper] at h
    have h3 : m = 0 := by simpa [hn0.ne', Real.pi_ne_zero] using h
    rw [h3, Int.cast_zero, zero_mul, add_zero]
  refine ⟨f, (hf.strictMono_of_inj hinj).resolve_right fun h => ?_, hf, hfψ⟩
  have h2 := hper 1 0
  have h3 := h Real.two_pi_pos
  have h4 : 0 < 2 * Real.pi * n := mul_pos Real.two_pi_pos (Int.cast_pos.2 hn0)
  rw [Int.cast_one, one_mul, zero_add] at h2
  linarith

section

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {m n : ℕ}

/-- A boundary circle has a collar in the surface. -/
theorem exists_collar (c : BoundaryCoordinates X m) (i : Fin m) : ∃ R > 1,
    Metric.closedBall 0 R ⊆ (c.coord i).target ∧
      ∀ w : ℂ, ‖w‖ ∈ Icc 1 R → (c.coord i).symm w ∈ piece c i := by
  have hcl : IsClosed (⋃ j ∈ {j | j ≠ i}, disc c j) :=
    (toFinite _).isClosed_biUnion fun j _ => (isCompact_disc c j).isClosed
  have hopen := (c.coord i).symm.isOpen_inter_preimage hcl.isOpen_compl
  have hsub : Metric.closedBall 0 1 ⊆ (c.coord i).symm.source ∩
      (c.coord i).symm ⁻¹' (⋃ j ∈ {j | j ≠ i}, disc c j)ᶜ := fun w hw => by
    refine ⟨c.closedBall_subset i hw, fun h => ?_⟩
    obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (c.pairwise_disjoint hj) h (mem_image_of_mem _ hw)
  obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hopen hsub
  rw [cthickening_closedBall hδ.le zero_le_one] at h
  refine ⟨δ + 1, by linarith, fun w hw => (h hw).1, fun w hw => ⟨?_, fun j => ?_⟩⟩
  · have hw' : w ∈ Metric.closedBall (0 : ℂ) (δ + 1) := mem_closedBall_zero_iff.2 hw.2
    have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (δ + 1) :=
      Metric.mem_closedBall_self (by linarith)
    have h2 := ((convex_closedBall (0 : ℂ) (δ + 1)).isPreconnected.image _
      ((c.coord i).continuousOn_symm.mono fun w hw => (h hw).1)).subset_connectedComponent
        (mem_image_of_mem _ h0) (mem_image_of_mem _ hw')
    rwa [← c.coord_point i, (c.coord i).left_inv (c.point_mem i)] at h2
  · rintro ⟨v, hv, hvw⟩
    have hw' := h (mem_closedBall_zero_iff.2 hw.2)
    by_cases hj : j = i
    · subst hj
      have := (c.coord j).symm.injOn (c.closedBall_subset j (Metric.ball_subset_closedBall hv))
        hw'.1 hvw
      exact (mem_ball_zero_iff.1 hv).not_ge (this ▸ hw.1)
    · exact hw'.2 (mem_iUnion₂.2 ⟨j, hj, v, Metric.ball_subset_closedBall hv, hvw⟩)

variable {c : BoundaryCoordinates X m} {c' : BoundaryCoordinates Y n} {i : Fin m} {i' : Fin n}
  {Φ : X → Y} {Ψ : Y → X} {ψ : Circle ≃ₜ Circle}

/-- **A holomorphic isomorphism of pieces keeps the orientation of the boundary circles.** -/
theorem isIncreasing_of_pieceMap (f : PieceMap True (piece c i) (piece c' i') Φ Ψ)
    (hb : ∀ ζ, Φ (c.boundaryParam i ζ) = c'.boundaryParam i' (ψ ζ)) : IsIncreasing ψ := by
  obtain ⟨R, hR, hsub, hmem⟩ := exists_collar c i
  let F : ℂ → Y := fun w => Φ ((c.coord i).symm w)
  have hF : ContinuousOn F {w | ‖w‖ ∈ Icc 1 R} := f.continuousOn.comp
    ((c.coord i).continuousOn_symm.mono fun w hw => hsub (mem_closedBall_zero_iff.2 hw.2)) hmem
  -- close to the boundary circle the map can be read in the other coordinate
  obtain ⟨R', hR', hR'', hsource⟩ : ∃ R' > 1, R' ≤ R ∧ ∀ w : ℂ, ‖w‖ ∈ Icc 1 R' →
      F w ∈ (c'.coord i').source := by
    have hK : IsCompact {w : ℂ | ‖w‖ ∈ Icc 1 R} :=
      (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
        fun w hw => mem_closedBall_zero_iff.2 hw.2
    have hA := (hK.of_isClosed_subset (hF.preimage_isClosed_of_isClosed hK.isClosed
      (c'.coord i').open_source.isClosed_compl) inter_subset_left).image continuous_norm
    have h1 : (1 : ℝ) ∉ norm '' ({w : ℂ | ‖w‖ ∈ Icc 1 R} ∩ F ⁻¹' (c'.coord i').sourceᶜ) := by
      rintro ⟨w, ⟨-, hw⟩, h1⟩
      obtain ⟨ζ, rfl⟩ : ∃ ζ : Circle, (ζ : ℂ)⁻¹ = w :=
        ⟨⟨w⁻¹, mem_sphere_zero_iff_norm.2 (by rw [norm_inv, h1, inv_one])⟩, inv_inv w⟩
      have h2 : F (ζ : ℂ)⁻¹ = (c'.coord i').symm (ψ ζ : ℂ)⁻¹ := hb ζ
      exact hw (h2 ▸ (c'.coord i').map_target (c'.closedBall_subset i' (inv_mem_closedBall _)))
    obtain ⟨u, hu, hu'⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
      (mem_nhdsWithin_of_mem_nhds (hA.isClosed.isOpen_compl.mem_nhds h1))
    refine ⟨min R u, lt_min hR hu, min_le_left _ _, fun w hw => by_contra fun h => ?_⟩
    exact hu' ⟨hw.1, hw.2.trans (min_le_right _ _)⟩
      ⟨w, ⟨⟨hw.1, hw.2.trans (min_le_left _ _)⟩, h⟩, rfl⟩
  have hF' : ∀ w : ℂ, ‖w‖ ∈ Icc 1 R' → 1 ≤ ‖c'.coord i' (F w)‖ ∧
      (‖c'.coord i' (F w)‖ = 1 → ‖w‖ = 1) := fun w hw => by
    have hw' : w ∈ (c.coord i).target := hsub (mem_closedBall_zero_iff.2 (hw.2.trans hR''))
    have hp := hmem w ⟨hw.1, hw.2.trans hR''⟩
    have hs : F w ∈ c'.surface := (f.bijOn.mapsTo hp).2
    have hl := (c'.coord i').left_inv (hsource w hw)
    refine ⟨not_lt.1 fun h => hs i' ⟨_, mem_ball_zero_iff.2 h, hl⟩, fun h => ?_⟩
    obtain ⟨η, hη⟩ := exists_boundaryParam_eq c' i' ⟨_, mem_closedBall_zero_iff.2 h.le, hl⟩ hs
    obtain ⟨ζ, rfl⟩ := ψ.surjective η
    rw [← hb] at hη
    have h2 := f.bijOn.injOn ⟨disc_subset_connectedComponent c i (boundaryParam_mem_disc c i ζ),
      boundaryParam_mem_surface c i ζ⟩ hp hη
    rw [← (c.coord i).symm.injOn (c.closedBall_subset i (inv_mem_closedBall ζ)) hw' h2, norm_inv,
      Circle.norm_coe, inv_one]
  have hne : ∀ w : ℂ, ‖w‖ ∈ Icc 1 R' → c'.coord i' (F w) ≠ 0 := fun w hw h => by
    have := (hF' w hw).1
    rw [h, norm_zero] at this
    exact zero_lt_one.not_ge this
  have hR0 := zero_lt_one.trans hR'
  have hinv : ∀ u : ℂ, ‖u‖ ∈ Icc R'⁻¹ 1 → ‖u⁻¹‖ ∈ Icc 1 R' := fun u hu => by
    have h1 := (inv_pos.2 hR0).trans_le hu.1
    rw [norm_inv]
    exact ⟨(one_le_inv₀ h1).2 hu.2, (inv_le_comm₀ hR0 h1).1 hu.1⟩
  have hinv' : ∀ u : ℂ, ‖u‖ ∈ Ioo R'⁻¹ 1 → ‖u⁻¹‖ ∈ Ioo 1 R' := fun u hu => by
    have h1 := (inv_pos.2 hR0).trans hu.1
    rw [norm_inv]
    exact ⟨(one_lt_inv₀ h1).2 hu.2, (inv_lt_comm₀ hR0 h1).1 hu.1⟩
  have hE : DifferentiableOn ℂ (fun w => c'.coord i' (F w)) {w | ‖w‖ ∈ Ioo 1 R'} := by
    have hsub' : {w : ℂ | ‖w‖ ∈ Ioo 1 R'} ⊆ (c.coord i).target := fun w hw =>
      hsub (mem_closedBall_zero_iff.2 (hw.2.le.trans hR''))
    have hint : MapsTo (c.coord i).symm {w : ℂ | ‖w‖ ∈ Ioo 1 R'} (interior (piece c i)) :=
      mapsTo_iff_image_subset.2 <| interior_maximal
        (image_subset_iff.2 fun w hw => hmem w ⟨hw.1.le, hw.2.le.trans hR''⟩)
        ((c.coord i).symm.isOpen_image_of_subset_source (isOpen_Ioo.preimage continuous_norm) hsub')
    exact mdifferentiableOn_iff_differentiableOn.1 <|
      ((contMDiffOn_of_mem_maximalAtlas (c'.coord_mem i')).mdifferentiableOn (by simp)).comp
        ((f.mdifferentiableOn trivial).comp (((contMDiffOn_symm_of_mem_maximalAtlas
          (c.coord_mem i)).mdifferentiableOn (by simp)).mono hsub') hint)
        fun w hw => hsource w (Ioo_subset_Icc_self hw)
  have hEc : ContinuousOn (fun w => c'.coord i' (F w)) {w | ‖w‖ ∈ Icc 1 R'} :=
    (c'.coord i').continuousOn.comp (hF.mono fun w hw => ⟨hw.1, hw.2.trans hR''⟩) hsource
  have hu0 : ∀ u : ℂ, ‖u‖ ∈ Icc R'⁻¹ 1 → u ≠ 0 := fun u hu h => by
    rw [h, norm_zero] at hu
    exact (inv_pos.2 hR0).not_ge hu.1
  refine isIncreasing_of_annulus (r := R'⁻¹) (g := fun u => (c'.coord i' (F u⁻¹))⁻¹)
    ⟨inv_pos.2 hR0, inv_lt_one_of_one_lt₀ hR'⟩ ?_ ?_ (fun u hu => inv_ne_zero (hne _ (hinv u hu)))
    (fun u hu => ?_) fun ζ => ?_
  · exact (hEc.comp (continuousOn_id.inv₀ hu0) hinv).inv₀ fun u hu => hne _ (hinv u hu)
  · exact (hE.comp (differentiableOn_id.inv fun u hu => hu0 u (Ioo_subset_Icc_self hu)) hinv').inv
      fun u hu => hne _ (hinv u (Ioo_subset_Icc_self hu))
  · have h1 := hF' u⁻¹ (hinv u ⟨hu.ge, hu.trans_le (inv_lt_one_of_one_lt₀ hR').le⟩)
    rw [norm_inv]
    refine inv_lt_one_of_one_lt₀ (h1.1.lt_of_ne fun h => hR'.ne' ?_)
    have := h1.2 h.symm
    rwa [norm_inv, hu, inv_inv] at this
  · have h2 : F (ζ : ℂ)⁻¹ = (c'.coord i').symm (ψ ζ : ℂ)⁻¹ := hb ζ
    rw [h2, (c'.coord i').right_inv (c'.closedBall_subset i' (inv_mem_closedBall _)), inv_inv]

end

end ComplementaryLemmas.GluingStage
