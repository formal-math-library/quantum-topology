/-
The change between two chart families along a triangle.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.RegularTransport.Transition
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedIntertwiner
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChart

/-!
# The change between two chart families along a triangle

The change `τ` between two chart families along a triangle depends only on the abscissa of the
end coordinate deep in each of the three ends and fixes zero there.  So along a section that tends
to zero at the ends its fibre derivative `G`, the fibre derivative of `G` and the derivative of
`G` along the strip multiplied by the scale of the punctured strip are bounded.

## Main results

* `FloerAnalysis.IsTriangleChart.isChartFamily`: a family of inverse charts.
* `FloerAnalysis.transition_static`: the change is static in the ends.
* `FloerAnalysis.exists_bound_end`: bounds on a function that is static in an end.
* `FloerAnalysis.exists_bound_fibreField`: the bounds along a section.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric ContinuousLinearMap HeegaardFloer

noncomputable section

namespace FloerAnalysis

variable {d : ℕ}

section Static

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {O : Set ((ℝ × ℝ) × E)} {H : (ℝ × ℝ) × E → F}

/-- The derivatives of a function on an open set whose first variable may be moved along a curve
`c` over an abscissa `θ` are bounded near the zero section, along the strip after multiplication
by the scale. -/
theorem exists_bound_end {S : Finset ℝ} [FiniteDimensional ℝ E] (hO : IsOpen O)
    (hH : ContDiffOn ℝ ∞ H O)
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) {θ : ℝ × ℝ → ℝ} {c : ℝ → ℝ × ℝ}
    (hc : ∀ σ ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ c σ) (hc0 : ∀ σ ∈ Icc (0 : ℝ) 1, (c σ, (0 : E)) ∈ O)
    {K : ℝ} (hθ : ∀ x ∈ D, DifferentiableAt ℝ θ x ∧ θ x ∈ Icc (0 : ℝ) 1 ∧
      Punctured.scale S x * ‖fderiv ℝ θ x‖ ≤ K)
    (heq : ∀ q ∈ O, q.1 ∈ D → H q = H (c (θ q.1), q.2)) :
    ∃ r > 0, ∃ C : ℝ, ∀ x ∈ D, ∀ v : E, ‖v‖ ≤ r → (x, v) ∈ O →
      ‖H (x, v)‖ ≤ C ∧ ‖(fderiv ℝ H (x, v)).comp (inr ℝ (ℝ × ℝ) E)‖ ≤ C ∧
        Punctured.scale S x * ‖(fderiv ℝ H (x, v)).comp (inl ℝ (ℝ × ℝ) E)‖ ≤ C := by
  have hcc : ContinuousOn c (Icc 0 1) := fun σ hσ => (hc σ hσ).continuousAt.continuousWithinAt
  set A := c '' Icc 0 1
  have hA : IsCompact A := isCompact_Icc.image_of_continuousOn hcc
  have hA0 : A ×ˢ ({0} : Set E) ⊆ O := by
    rintro ⟨p, v⟩ ⟨⟨σ, hσ, rfl⟩, hv⟩
    obtain rfl : v = 0 := hv
    exact hc0 σ hσ
  obtain ⟨A', B, -, hB, hA', hB0, hAB⟩ := generalized_tube_lemma hA isCompact_singleton hO hA0
  obtain ⟨r, hr, hrB⟩ :=
    nhds_basis_closedBall.mem_iff.1 (hB.mem_nhds (hB0 (mem_singleton (0 : E))))
  have hsub : A ×ˢ closedBall (0 : E) r ⊆ O := (prod_mono hA' hrB).trans hAB
  have hdH : ContinuousOn (fderiv ℝ H) O := hH.continuousOn_fderiv_of_isOpen hO (by simp)
  obtain ⟨C₀, hC₀⟩ := (hA.prod (isCompact_closedBall (0 : E) r)).exists_bound_of_continuousOn
    (hH.continuousOn.mono hsub)
  obtain ⟨C₁, hC₁⟩ := (hA.prod (isCompact_closedBall (0 : E) r)).exists_bound_of_continuousOn
    (hdH.mono hsub)
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fderiv ℝ c)
    fun σ hσ => (((hc σ hσ).fderiv_right (m := 0) (by simp)).continuousAt).continuousWithinAt
  refine ⟨r, hr, max C₀ (max C₁ (C₁ * L * K)), fun x hx v hv hm => ?_⟩
  obtain ⟨hθd, hθI, hθK⟩ := hθ x hx
  have hm' : (c (θ x), v) ∈ A ×ˢ closedBall (0 : E) r :=
    ⟨mem_image_of_mem c hθI, mem_closedBall_zero_iff.2 hv⟩
  have hev : H =ᶠ[𝓝 (x, v)] fun q => H (c (θ q.1), q.2) := by
    filter_upwards [hO.mem_nhds hm, (hD.preimage continuous_fst).mem_nhds (x := (x, v)) hx]
      with q hq hqD using heq q hq hqD
  have hcθ : HasFDerivAt (fun z => c (θ z)) ((fderiv ℝ c (θ x)).comp (fderiv ℝ θ x)) x :=
    ((hc _ hθI).differentiableAt (by simp)).hasFDerivAt.comp x hθd.hasFDerivAt
  have hp : HasFDerivAt (fun q : (ℝ × ℝ) × E => c (θ q.1))
      (((fderiv ℝ c (θ x)).comp (fderiv ℝ θ x)).comp (fst ℝ (ℝ × ℝ) E)) (x, v) :=
    HasFDerivAt.comp (g := fun z => c (θ z)) (f := Prod.fst) (x, v) hcθ hasFDerivAt_fst
  have hf : HasFDerivAt (fun q : (ℝ × ℝ) × E => (c (θ q.1), q.2))
      ((((fderiv ℝ c (θ x)).comp (fderiv ℝ θ x)).comp (fst ℝ (ℝ × ℝ) E)).prod (snd ℝ (ℝ × ℝ) E))
      (x, v) :=
    hp.prodMk hasFDerivAt_snd
  have hd : HasFDerivAt (fun q : (ℝ × ℝ) × E => H (c (θ q.1), q.2)) _ (x, v) :=
    ((hH.contDiffAt (hO.mem_nhds (hsub hm'))).differentiableAt (by simp)).hasFDerivAt.comp
      (f := fun q : (ℝ × ℝ) × E => (c (θ q.1), q.2)) (x, v) hf
  rw [hev.fderiv_eq, hd.fderiv, hev.eq_of_nhds]
  have h₁ := hC₁ _ hm'
  have hC₁' : 0 ≤ C₁ := (norm_nonneg _).trans h₁
  refine ⟨(hC₀ _ hm').trans (le_max_left _ _), ?_, ?_⟩
  · refine le_trans (opNorm_le_bound _ hC₁' fun w => ?_)
      ((le_max_left _ _).trans (le_max_right _ _))
    simpa [Prod.norm_def] using (fderiv ℝ H (c (θ x), v)).le_of_opNorm_le h₁ (0, w)
  · have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL _ hθI)
    have hle : ‖((fderiv ℝ H (c (θ x), v)).comp
        ((((fderiv ℝ c (θ x)).comp (fderiv ℝ θ x)).comp (fst ℝ (ℝ × ℝ) E)).prod
          (snd ℝ (ℝ × ℝ) E))).comp (inl ℝ (ℝ × ℝ) E)‖ ≤ C₁ * L * ‖fderiv ℝ θ x‖ := by
      refine opNorm_le_bound _ (mul_nonneg (mul_nonneg hC₁' hL0) (norm_nonneg _)) fun e => ?_
      have h₂ : ‖fderiv ℝ c (θ x) (fderiv ℝ θ x e)‖ ≤ L * (‖fderiv ℝ θ x‖ * ‖e‖) :=
        ((fderiv ℝ c (θ x)).le_of_opNorm_le (hL _ hθI) _).trans
          (mul_le_mul_of_nonneg_left ((fderiv ℝ θ x).le_opNorm e) hL0)
      refine (((fderiv ℝ H (c (θ x), v)).le_of_opNorm_le h₁
        (fderiv ℝ c (θ x) (fderiv ℝ θ x e), 0)).trans ?_).trans_eq' (by simp)
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((Prod.norm_def _).trans_le (by simpa using h₂)) hC₁'
    refine le_trans ?_ ((le_max_right C₁ _).trans (le_max_right _ _))
    calc Punctured.scale S x * _ ≤ Punctured.scale S x * (C₁ * L * ‖fderiv ℝ θ x‖) :=
          mul_le_mul_of_nonneg_left hle (Punctured.scale_spec S x).1.le
      _ = C₁ * L * (Punctured.scale S x * ‖fderiv ℝ θ x‖) := by ring
      _ ≤ C₁ * L * K := mul_le_mul_of_nonneg_left hθK (mul_nonneg hC₁' hL0)

end Static

/-- The scale times the derivative of the abscissa at a puncture is bounded. -/
theorem scale_mul_norm_fderiv_cornerMap_fst {S : Finset ℝ} {c : ℝ} (hc : c ∈ S) {x : ℝ × ℝ}
    (hx : x ∈ interior strip) :
    DifferentiableAt ℝ (fun p => (holoMap (cornerMap c) p).1) x ∧
      Punctured.scale S x * ‖fderiv ℝ (fun p => (holoMap (cornerMap c) p).1) x‖ ≤ 2 := by
  set κ := cornerDeriv c (Complex.equivRealProdCLM.symm x)
  have h : HasFDerivAt (fun p => (holoMap (cornerMap c) p).1) ((fst ℝ ℝ ℝ).comp (planeMul κ)) x :=
    (hasFDerivAt_holoMap (hasDerivAt_cornerMap (c := c) (mem_interior_strip_iff.1 hx))).fst
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  have hle : ‖(fst ℝ ℝ ℝ).comp (planeMul κ)‖ ≤ 2 * ‖κ‖ := by
    refine opNorm_le_bound _ (by positivity) fun e => ?_
    simp only [comp_apply, planeMul_apply, coe_fst', Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, two_mul, add_mul, mul_comm ‖κ‖]
    exact add_le_add (mul_le_mul (norm_fst_le e) (Complex.abs_re_le_norm κ) (abs_nonneg _)
      (norm_nonneg _)) (mul_le_mul (norm_snd_le e) (Complex.abs_im_le_norm κ) (abs_nonneg _)
      (norm_nonneg _))
  have hu : ‖κ‖ ≤ Punctured.unscale S x := by
    rw [Punctured.unscale, puncturedDensity]
    refine (Real.sqrt_sq (norm_nonneg κ)).symm.trans_le (Real.sqrt_le_sqrt ?_)
    exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
      (f := fun d => ‖cornerDeriv d (Complex.equivRealProdCLM.symm x)‖ ^ 2)
      (fun d _ => sq_nonneg _) hc)
  obtain ⟨h0, -, h1⟩ := Punctured.scale_spec S x
  calc Punctured.scale S x * _ ≤ Punctured.scale S x * (2 * Punctured.unscale S x) :=
        mul_le_mul_of_nonneg_left (hle.trans (by linarith)) h0.le
    _ = 2 := by linear_combination 2 * h1

/-- The case of the puncture of a triangle. -/
theorem scale_mul_norm_fderiv_cornerCoord_fst {x : ℝ × ℝ} (hx : x ∈ interior strip) :
    DifferentiableAt ℝ (fun p => (cornerCoord p).1) x ∧
      Punctured.scale {0} x * ‖fderiv ℝ (fun p => (cornerCoord p).1) x‖ ≤ 2 :=
  scale_mul_norm_fderiv_cornerMap_fst (Finset.mem_singleton_self 0) hx

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {Tα Tβ Tγ : Set X}
  {x y v : X} {Φ Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ' : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V' : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W' : Set ((ℝ × ℝ) × X)} {ρ ρ' R R' T : ℝ}

/-- A chart family along a triangle is a family of inverse charts. -/
theorem IsTriangleChart.isChartFamily (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R) :
    GLUA.IsChartFamily Φ Ψ V W :=
  ⟨h.isOpen_source, h.isOpen_target, h.contMDiffOn, h.isInvertible, h.contMDiffOn_inverse,
    h.left_inv, h.right_inv⟩

/-- Beyond `R` in an end a chart family depends only on the abscissa there. -/
theorem IsTriangleChart.eq_of_endEquiv (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
    (hT : R < T) {p p' : ℝ × ℝ} (hp : p ∈ triangleStrip) (hp' : p' ∈ triangleStrip)
    (he : EndEquiv T p p') {w : Fin d → ℂ} (hw : (p, w) ∈ V) :
    (p', w) ∈ V ∧ Φ (p, w) = Φ (p', w) := by
  obtain ⟨s, t⟩ := p'
  rcases he with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
  · obtain rfl : p.1 = s := h₃
    exact h.static_pos (p, w) t hw (hT.trans_le h₁) (hT.trans_le h₂)
  · obtain rfl : p.1 = s := h₃
    exact h.static_neg (p, w) t hw (h₁.trans_lt (neg_lt_neg hT)) (h₂.trans_lt (neg_lt_neg hT))
  · exact h.static_corner (p, w) _ hw hp hp' (h₁.trans_lt (neg_lt_neg hT))
      (h₂.trans_lt (neg_lt_neg hT)) h₃

variable (h : IsTriangleChart Tα Tβ Tγ x y v Φ Ψ V W ρ R)
  (h' : IsTriangleChart Tα Tβ Tγ x y v Φ' Ψ' V' W' ρ' R')

include h h'

/-- The change is static in the ends. -/
theorem transition_static (hT : R < T) (hT' : R' < T) {p p' : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (hp' : p' ∈ triangleStrip) (he : EndEquiv T p p') {w : Fin d → ℂ}
    (hw : (p, w) ∈ GLUA.transitionDomain Φ V W') :
    (p', w) ∈ GLUA.transitionDomain Φ V W' ∧
      GLUA.transition Φ Ψ' (p', w) = GLUA.transition Φ Ψ' (p, w) := by
  obtain ⟨hV, hΦ⟩ := h.eq_of_endEquiv hT hp hp' he hw.1
  obtain ⟨hV', hΦ'⟩ := h'.eq_of_endEquiv hT' hp hp' he
    (GLUA.apply_transition h'.isChartFamily hw).1
  exact GLUA.transition_eq_of_eq h'.isChartFamily hV hV'
    (hΦ'.symm.trans ((GLUA.apply_transition h'.isChartFamily hw).2.trans hΦ))

/-- The change fixes zero in the ends. -/
theorem transition_zero_of_endEquiv (hT : R < T) (hT' : R' < T) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) (he : EndEquiv T p p) :
    (p, (0 : Fin d → ℂ)) ∈ GLUA.transitionDomain Φ V W' ∧ GLUA.transition Φ Ψ' (p, 0) = 0 := by
  refine GLUA.transition_eq_of_eq h'.isChartFamily (h.zero_mem hp) (h'.zero_mem hp) ?_
  rcases he with ⟨h₁, -⟩ | ⟨h₁, -⟩ | ⟨h₁, -⟩
  · rw [h.zero_pos p (h.zero_mem hp) (hT.trans_le h₁),
      h'.zero_pos p (h'.zero_mem hp) (hT'.trans_le h₁)]
  · rw [h.zero_neg p (h.zero_mem hp) (h₁.trans_lt (neg_lt_neg hT)),
      h'.zero_neg p (h'.zero_mem hp) (h₁.trans_lt (neg_lt_neg hT'))]
  · rw [h.zero_corner p hp (h₁.trans_lt (neg_lt_neg hT)),
      h'.zero_corner p hp (h₁.trans_lt (neg_lt_neg hT'))]

/-- The derivative of the change along the fibre is static in the ends. -/
theorem fibreField_static (hT : R < T) (hT' : R' < T) {p p' : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (hp' : p' ∈ triangleStrip) (he : EndEquiv T p p') {w : Fin d → ℂ}
    (hw : (p, w) ∈ GLUA.transitionDomain Φ V W') :
    (fderiv ℝ (GLUA.transition Φ Ψ') (p, w)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ)) =
      (fderiv ℝ (GLUA.transition Φ Ψ') (p', w)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ)) := by
  have hO := GLUA.isOpen_transitionDomain h.isChartFamily h'.isChartFamily
  have hd : ∀ {q}, (q, w) ∈ GLUA.transitionDomain Φ V W' →
      HasFDerivAt (fun w => GLUA.transition Φ Ψ' (q, w))
        ((fderiv ℝ (GLUA.transition Φ Ψ') (q, w)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))) w :=
    fun {q} hq => (((GLUA.contDiffOn_transition h.isChartFamily h'.isChartFamily).contDiffAt
      (hO.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt.comp w
        (hasFDerivAt_prodMk_right q w)
  have hev : (fun w => GLUA.transition Φ Ψ' (p', w)) =ᶠ[𝓝 w]
      fun w => GLUA.transition Φ Ψ' (p, w) := by
    filter_upwards [(hO.preimage (Continuous.prodMk continuous_const continuous_id)).mem_nhds
      (x := w) hw] with z hz using (transition_static h h' hT hT' hp hp' he hz).2
  exact ((hd hw).congr_of_eventuallyEq hev).unique (hd (transition_static h h' hT hT' hp hp' he
    hw).1)

/-- Along a section that tends to zero at the ends the derivative of the change along the fibre,
its derivative along the fibre and, times the scale, that along the strip are bounded. -/
theorem exists_bound_fibreField {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ContinuousOn ξ triangleStrip)
    (hgraph : ∀ p ∈ triangleStrip, (p, ξ p) ∈ GLUA.transitionDomain Φ V W')
    (hend : ∀ ε > 0, ∃ T : ℝ, ∀ p ∈ triangleStrip,
      (T ≤ |p.2| ∨ (cornerCoord p).2 ≤ -T) → ‖ξ p‖ ≤ ε) :
    ∃ C : ℝ, ∀ p ∈ interior strip,
      let G := fun q => (fderiv ℝ (GLUA.transition Φ Ψ') q).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))
      ‖G (p, ξ p)‖ ≤ C ∧ ‖(fderiv ℝ G (p, ξ p)).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ C ∧
        Punctured.scale {0} p * ‖(fderiv ℝ G (p, ξ p)).comp (inl ℝ (ℝ × ℝ) (Fin d → ℂ))‖ ≤ C := by
  set G := fun q => (fderiv ℝ (GLUA.transition Φ Ψ') q).comp (inr ℝ (ℝ × ℝ) (Fin d → ℂ))
  set O := GLUA.transitionDomain Φ V W'
  have hO : IsOpen O := GLUA.isOpen_transitionDomain h.isChartFamily h'.isChartFamily
  have hG : ContDiffOn ℝ ∞ G O :=
    ((GLUA.contDiffOn_transition h.isChartFamily h'.isChartFamily).fderiv_of_isOpen hO
      le_rfl).clm_comp contDiffOn_const
  have hint : interior strip ⊆ triangleStrip := fun p hp => ⟨interior_subset hp, fun h0 => by
    rw [mem_singleton_iff.1 h0, mem_interior_strip_iff] at hp
    simp [complexStrip] at hp⟩
  set T₁ := max R R' + 1 with hT₁
  have hR : R < T₁ := (le_max_left R R').trans_lt (lt_add_one _)
  have hR' : R' < T₁ := (le_max_right R R').trans_lt (lt_add_one _)
  have hT₁' : 0 < T₁ := by linarith [h.time_nonneg]
  have hvert : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, t ≠ 0 → ((σ, t) : ℝ × ℝ) ∈ triangleStrip :=
    fun σ hσ t ht => ⟨⟨hσ, trivial⟩, fun h0 => ht (congrArg Prod.snd (mem_singleton_iff.1 h0))⟩
  have hhor : ∀ x : ℝ × ℝ, Punctured.scale {0} x * ‖fderiv ℝ Prod.fst x‖ ≤ 1 := fun x =>
    mul_le_one₀ (Punctured.scale_spec _ x).2.1 (norm_nonneg _) (by
      rw [fderiv_fst]
      exact norm_fst_le ℝ ℝ ℝ)
  have hI : ∀ x ∈ interior strip, x.1 ∈ Icc (0 : ℝ) 1 := fun x hx => (interior_subset hx).1
  obtain ⟨r₁, hr₁, C₁, hC₁⟩ := exists_bound_end hO hG (D := interior strip ∩ {x | T₁ < x.2})
    (isOpen_interior.inter (isOpen_lt continuous_const continuous_snd)) (θ := Prod.fst)
    (c := fun σ => (σ, T₁)) (fun σ _ => (contDiff_id.prodMk contDiff_const).contDiffAt)
    (fun σ hσ => (transition_zero_of_endEquiv h h' hR hR' (hvert σ hσ T₁ hT₁'.ne')
      (Or.inl ⟨le_rfl, le_rfl, rfl⟩)).1) (K := 1)
    (fun x hx => ⟨differentiableAt_fst, hI x hx.1, hhor x⟩)
    fun q hq hqD => fibreField_static h h' hR hR' (hint hqD.1) (hvert _ (hI _ hqD.1) _ hT₁'.ne')
      (Or.inl ⟨hqD.2.out.le, le_rfl, rfl⟩) hq
  obtain ⟨r₂, hr₂, C₂, hC₂⟩ := exists_bound_end hO hG (D := interior strip ∩ {x | x.2 < -T₁})
    (isOpen_interior.inter (isOpen_lt continuous_snd continuous_const)) (θ := Prod.fst)
    (c := fun σ => (σ, -T₁)) (fun σ _ => (contDiff_id.prodMk contDiff_const).contDiffAt)
    (fun σ hσ => (transition_zero_of_endEquiv h h' hR hR'
      (hvert σ hσ (-T₁) (neg_ne_zero.2 hT₁'.ne')) (Or.inr (Or.inl ⟨le_rfl, le_rfl, rfl⟩))).1)
    (K := 1) (fun x hx => ⟨differentiableAt_fst, hI x hx.1, hhor x⟩)
    fun q hq hqD => fibreField_static h h' hR hR' (hint hqD.1)
      (hvert _ (hI _ hqD.1) _ (neg_ne_zero.2 hT₁'.ne'))
      (Or.inr (Or.inl ⟨hqD.2.out.le, le_rfl, rfl⟩)) hq
  have hcorner : ∀ σ ∈ Icc (0 : ℝ) 1, _ := fun σ hσ =>
    cornerInv_point (w := (σ, -T₁)) hσ (neg_lt_zero.2 hT₁')
  have hD₃ : IsOpen (interior strip ∩ (fun p => (cornerCoord p).2) ⁻¹' Iio (-T₁)) :=
    (continuous_snd.comp_continuousOn
      (contDiffOn_cornerCoord.continuousOn.mono hint)).isOpen_inter_preimage isOpen_interior
        isOpen_Iio
  obtain ⟨r₃, hr₃, C₃, hC₃⟩ := exists_bound_end hO hG hD₃ (θ := fun p => (cornerCoord p).1)
    (c := fun σ => holoMap (cornerInv 0) (σ, -T₁))
    (fun σ hσ => ContDiffAt.comp (g := holoMap (cornerInv 0)) (f := fun σ : ℝ => (σ, -T₁)) σ
      (hcorner σ hσ).2.2 (contDiff_id.prodMk contDiff_const).contDiffAt)
    (fun σ hσ => (transition_zero_of_endEquiv h h' hR hR' (hcorner σ hσ).1
      (Or.inr (Or.inr ⟨by rw [(hcorner σ hσ).2.1], by rw [(hcorner σ hσ).2.1], rfl⟩))).1)
    (K := 2)
    (fun p hp => ⟨(scale_mul_norm_fderiv_cornerCoord_fst hp.1).1,
      cornerCoord_fst_mem (hint hp.1), (scale_mul_norm_fderiv_cornerCoord_fst hp.1).2⟩)
    fun q hq hqD => by
      have hw := hcorner _ (cornerCoord_fst_mem (hint hqD.1))
      exact fibreField_static h h' hR hR' (hint hqD.1) hw.1
        (Or.inr (Or.inr ⟨hqD.2.out.le, by rw [hw.2.1], by rw [hw.2.1]⟩)) hq
  obtain ⟨T', hT'⟩ := hend (min r₁ (min r₂ r₃)) (lt_min hr₁ (lt_min hr₂ hr₃))
  obtain ⟨δ, hδ, hdeep⟩ := exists_corner_deep (max T₁ T')
  set S := (Icc (0 : ℝ) 1 ×ˢ Icc (-max T₁ T') (max T₁ T')) \ ball 0 δ
  have hSt : S ⊆ triangleStrip := fun p hp => ⟨⟨hp.1.1, trivial⟩, fun h0 => hp.2 (by
    rw [mem_singleton_iff.1 h0]; exact mem_ball_self hδ)⟩
  have hS : IsCompact S := (isCompact_Icc.prod isCompact_Icc).diff isOpen_ball
  have hgc : ContinuousOn (fun p => (p, ξ p)) S := (continuousOn_id.prodMk hξ).mono hSt
  have hgm : MapsTo (fun p => (p, ξ p)) S O := fun p hp => hgraph p (hSt hp)
  obtain ⟨C₄, hC₄⟩ := hS.exists_bound_of_continuousOn (hG.continuousOn.comp hgc hgm)
  obtain ⟨C₅, hC₅⟩ := hS.exists_bound_of_continuousOn
    ((hG.continuousOn_fderiv_of_isOpen hO (by simp)).comp hgc hgm)
  refine ⟨max (max C₁ (max C₂ C₃)) (max C₄ C₅), fun p hp => ?_⟩
  have hpt := hint hp
  have hsmall : (max T₁ T' < |p.2| ∨ (cornerCoord p).2 < -max T₁ T') →
      ‖ξ p‖ ≤ min r₁ (min r₂ r₃) := fun hh => hT' p hpt (hh.imp
    (fun h => (le_max_right _ _).trans h.le) fun h => h.le.trans (neg_le_neg (le_max_right _ _)))
  have hmax : ∀ {a : ℝ} {b : ℝ}, a ≤ b → b ≤ max C₁ (max C₂ C₃) →
      a ≤ max (max C₁ (max C₂ C₃)) (max C₄ C₅) := fun hab hb =>
    hab.trans (hb.trans (le_max_left _ _))
  by_cases hpS : p ∈ S
  · have h₅ : ‖fderiv ℝ G (p, ξ p)‖ ≤ max (max C₁ (max C₂ C₃)) (max C₄ C₅) :=
      (hC₅ p hpS).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨(hC₄ p hpS).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_, ?_⟩
    · exact ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (norm_inr_le_one ℝ (ℝ × ℝ) (Fin d → ℂ)))).trans h₅
    · refine (mul_le_of_le_one_left (opNorm_nonneg _) (Punctured.scale_spec _ p).2.1).trans ?_
      exact ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (norm_inl_le_one ℝ (ℝ × ℝ) (Fin d → ℂ)))).trans h₅
  simp only [S, Set.mem_sdiff, mem_prod, not_and_or, not_not, mem_Icc, not_le] at hpS
  rcases hpS with ((hs | hs) | (hlo | hhi)) | hball
  · exact absurd (hI p hp).1 (not_le.2 hs)
  · exact absurd (hI p hp).2 (not_le.2 hs)
  · have hlo' : max T₁ T' < |p.2| := lt_abs.2 (Or.inr (by linarith))
    obtain ⟨a, b, c⟩ := hC₂ p ⟨hp, show p.2 < -T₁ by linarith [le_max_left T₁ T']⟩ (ξ p)
      ((hsmall (Or.inl hlo')).trans ((min_le_right _ _).trans (min_le_left _ _))) (hgraph p hpt)
    exact ⟨hmax a ((le_max_left _ _).trans (le_max_right _ _)),
      hmax b ((le_max_left _ _).trans (le_max_right _ _)),
      hmax c ((le_max_left _ _).trans (le_max_right _ _))⟩
  · have hhi' : max T₁ T' < |p.2| := hhi.trans_le (le_abs_self _)
    obtain ⟨a, b, c⟩ := hC₁ p ⟨hp, (le_max_left T₁ T').trans_lt hhi⟩ (ξ p)
      ((hsmall (Or.inl hhi')).trans (min_le_left _ _)) (hgraph p hpt)
    exact ⟨hmax a (le_max_left _ _), hmax b (le_max_left _ _), hmax c (le_max_left _ _)⟩
  · have hlt := hdeep p hpt (mem_ball_zero_iff.1 hball)
    obtain ⟨a, b, c⟩ := hC₃ p ⟨hp, hlt.trans_le (neg_le_neg (le_max_left _ _))⟩ (ξ p)
      ((hsmall (Or.inr hlt)).trans ((min_le_right _ _).trans (min_le_right _ _))) (hgraph p hpt)
    exact ⟨hmax a ((le_max_right _ _).trans (le_max_right _ _)),
      hmax b ((le_max_right _ _).trans (le_max_right _ _)),
      hmax c ((le_max_right _ _).trans (le_max_right _ _))⟩

end FloerAnalysis
