/-
The derivatives of the projection at a crossing and of the function of the pair.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.RegularProjection
import Canon.Lemmas.FloerAnalysis.LINK.FreeProjection

/-!
# The derivatives at a crossing

Where the product of the two points is small against `ρ ^ 2` the projection and the product are
together an immersion: in the roots `r`, `s` with `s` small a variation killed by `r s` and
`r + β(‖r‖) s` vanishes.  Where one point is near the centre the projection and its coordinate
are one.

## Main definitions

* `FloerAnalysis.Link.innerValue`: the coordinate of the point near the centre.

## Main results

* `FloerAnalysis.Link.eq_zero_of_fderiv_pairSum_roots`: the statement for quadratics.
* `FloerAnalysis.Link.valueDeriv_pairSum_eq_zero`, `FloerAnalysis.Link.eq_zero_of_pair_deriv`,
  `FloerAnalysis.Link.eq_zero_of_inner_deriv`: the kernels of the derivatives.
-/

open Set Metric Filter Topology SymmetricProductSpace
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open GLUA (mapDeriv valueDeriv)

/-- The derivative of a cut-off of the norm, off zero. -/
theorem norm_fderiv_cutoff_norm_le {β : ℝ → ℝ} (hβ : Differentiable ℝ β) {L : ℝ}
    (hd : ∀ r, |deriv β r| ≤ L) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    |fderiv ℝ (fun z : ℂ => β ‖z‖) z v| ≤ L * ‖v‖ := by
  have hn : DifferentiableAt ℝ (fun z : ℂ => ‖z‖) z :=
    (contDiffAt_norm ℝ hz (n := 1)).differentiableAt (by simp)
  rw [HasFDerivAt.fderiv (f := fun z : ℂ => β ‖z‖)
    ((hβ ‖z‖).hasDerivAt.comp_hasFDerivAt z hn.hasFDerivAt)]
  simp only [smul_apply, smul_eq_mul, abs_mul]
  refine mul_le_mul (hd _) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hd ‖z‖))
  refine ((Real.norm_eq_abs _).symm.le.trans ((fderiv ℝ (fun z : ℂ => ‖z‖) z).le_opNorm v)).trans ?_
  refine mul_le_of_le_one_left (norm_nonneg v) ?_
  simpa using norm_fderiv_le_of_lipschitz ℝ (f := fun z : ℂ => ‖z‖) (x₀ := z) (C := 1)
    lipschitzWith_one_norm

variable {β : ℝ → ℝ} {ρ L : ℝ}

/-- **The two functions of a quadratic.**  Where the product of the roots is small against `ρ ^ 2`
a variation of the coefficients that keeps the product and the sum vanishes. -/
theorem eq_zero_of_fderiv_pairSum_roots (hβ : ContDiff ℝ ∞ β) (hρ : 0 < ρ)
    (h1 : ∀ r ≤ ρ, β r = 1) (hI : ∀ r, β r ∈ Icc (0 : ℝ) 1) (hd : ∀ r, |deriv β r| ≤ L)
    {e₀ : Fin 2 → ℂ} (h : e₀ 1 ^ 2 - 4 * e₀ 0 ≠ 0 ∨ ∀ z ∈ (monicPolynomial e₀).roots, ‖z‖ < ρ)
    (hsmall : (L * ρ + 1) * ‖e₀ 0‖ < ρ ^ 2) {δ : Fin 2 → ℂ} (h0 : δ 0 = 0)
    (hg : fderiv ℝ (fun e => pairSum β (monicPolynomial e).roots) e₀ δ = 0) : δ = 0 := by
  suffices h11 : δ 1 = 0 by
    funext i
    fin_cases i <;> simp [h0, h11]
  by_cases hsm : ∀ z ∈ (monicPolynomial e₀).roots, ‖z‖ < ρ
  · -- both roots are small
    have hev : (fun e => pairSum β (monicPolynomial e).roots) =ᶠ[𝓝 e₀]
        fun e : Fin 2 → ℂ => -e 1 := by
      filter_upwards [(isOpen_setOf_roots_subset (W := ball (0 : ℂ) ρ) isOpen_ball).mem_nhds
        fun z hz => mem_ball_zero_iff.2 (hsm z hz)] with e he
      have hr := roots_of_sq (e := e) (σ := (e 1 ^ 2 - 4 * e 0) ^ (2⁻¹ : ℂ))
        (Complex.cpow_ofNat_inv_pow _ 2)
      rw [hr, pairSum_pair, h1 _ (mem_ball_zero_iff.1 (he _ (hr ▸ by simp))).le,
        h1 _ (mem_ball_zero_iff.1 (he _ (hr ▸ by simp))).le]
      simp only [Complex.ofReal_one]
      ring
    rw [hev.fderiv_eq, show (fun e : Fin 2 → ℂ => -e 1) =
      ⇑(-(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1)) from rfl,
      ContinuousLinearMap.fderiv] at hg
    simpa using hg
  have hd0 := h.resolve_right hsm
  obtain ⟨σ₀, hσ₀, hsq₀⟩ := exists_roots_near hd0
  -- the large root first
  obtain ⟨σ, hσ, hsq, hbig⟩ : ∃ σ : (Fin 2 → ℂ) → ℂ, AnalyticAt ℂ σ e₀ ∧
      (∀ e, σ e ^ 2 = e 1 ^ 2 - 4 * e 0) ∧ ρ ≤ ‖(-e₀ 1 + σ e₀) / 2‖ := by
    by_cases hb : ρ ≤ ‖(-e₀ 1 + σ₀ e₀) / 2‖
    · exact ⟨σ₀, hσ₀, hsq₀, hb⟩
    refine ⟨fun e => -σ₀ e, hσ₀.neg, fun e => by rw [neg_sq, hsq₀], ?_⟩
    by_contra hb'
    push Not at hb hb'
    refine hsm fun z hz => ?_
    rw [roots_of_sq (hsq₀ e₀)] at hz
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hb
    · simpa [sub_eq_add_neg] using hb'
  set r : (Fin 2 → ℂ) → ℂ := fun e => (-e 1 + σ e) / 2 with hrdef
  set s : (Fin 2 → ℂ) → ℂ := fun e => (-e 1 - σ e) / 2 with hsdef
  have hprod : ∀ e, r e * s e = e 0 := fun e => by
    simp only [r, s]
    linear_combination -(hsq e) / 4
  have hr0 : 0 < ‖r e₀‖ := hρ.trans_le hbig
  have hL : 0 ≤ L := (abs_nonneg _).trans (hd 0)
  have hp : ‖r e₀‖ * ‖s e₀‖ = ‖e₀ 0‖ := by rw [← norm_mul, hprod]
  have hs_lt : ‖s e₀‖ < ρ := by
    by_contra hle
    push Not at hle
    have : ρ ^ 2 ≤ ‖e₀ 0‖ := by
      rw [← hp, sq]
      exact mul_le_mul hbig hle hρ.le hr0.le
    nlinarith [norm_nonneg (e₀ 0), mul_nonneg hL hρ.le]
  have he1 : AnalyticAt ℂ (fun e : Fin 2 → ℂ => e 1) e₀ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt e₀
  have hrd : DifferentiableAt ℝ r e₀ :=
    ((he1.neg.add hσ).div_const).differentiableAt.restrictScalars ℝ
  have hsd : DifferentiableAt ℝ s e₀ :=
    ((he1.neg.sub hσ).div_const).differentiableAt.restrictScalars ℝ
  set R := fderiv ℝ r e₀ δ
  set Sd := fderiv ℝ s e₀ δ
  have hb : DifferentiableAt ℝ (fun z : ℂ => β ‖z‖) (r e₀) :=
    ((contDiff_cutoff_norm hβ hρ h1).differentiable (by simp)) _
  set B := fderiv ℝ (fun z : ℂ => β ‖z‖) (r e₀) R
  -- the product
  have hmul : R * s e₀ + r e₀ * Sd = 0 := by
    have h' : HasFDerivAt (fun e => r e * s e)
        (r e₀ • fderiv ℝ s e₀ + s e₀ • fderiv ℝ r e₀) e₀ := hrd.hasFDerivAt.mul hsd.hasFDerivAt
    rw [funext hprod] at h'
    have := (DFunLike.congr_fun (h'.unique
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0).hasFDerivAt) δ).trans h0
    simp only [add_apply, smul_apply, smul_eq_mul] at this
    linear_combination this
  -- the sum
  have hsum : R + B * s e₀ + β ‖r e₀‖ * Sd = 0 := by
    have hev : (fun e => pairSum β (monicPolynomial e).roots) =ᶠ[𝓝 e₀]
        fun e => r e + (β ‖r e‖ : ℂ) * s e := by
      filter_upwards [hsd.continuousAt.norm.eventually_lt_const hs_lt] with e he
      rw [roots_of_sq (hsq e), pairSum_pair]
      show (β ‖s e‖ : ℂ) * r e + _ = _
      rw [h1 _ he.le]
      simp [r, s]
    have hc : HasFDerivAt (fun e => (β ‖r e‖ : ℂ)) (Complex.ofRealCLM.comp
        ((fderiv ℝ (fun z : ℂ => β ‖z‖) (r e₀)).comp (fderiv ℝ r e₀))) e₀ :=
      Complex.ofRealCLM.hasFDerivAt.comp e₀ (hb.hasFDerivAt.comp e₀ hrd.hasFDerivAt)
    rw [hev.fderiv_eq, HasFDerivAt.fderiv (f := fun e => r e + (β ‖r e‖ : ℂ) * s e)
      (hrd.hasFDerivAt.add (hc.mul hsd.hasFDerivAt))] at hg
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at hg
    linear_combination hg
  have hSd : ‖Sd‖ = ‖R‖ * ‖s e₀‖ / ‖r e₀‖ := by
    rw [eq_div_iff hr0.ne', ← norm_mul, ← norm_mul, ← norm_neg]
    congr 1
    linear_combination -hmul
  have hR : R = 0 := by
    by_contra hne
    have hR0 : 0 < ‖R‖ := norm_pos_iff.2 hne
    have hB : ‖(B : ℂ)‖ ≤ L * ‖R‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact norm_fderiv_cutoff_norm_le (hβ.differentiable (by simp)) hd (norm_pos_iff.1 hr0) R
    have hbeta : ‖(β ‖r e₀‖ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hI _).1]
      exact (hI _).2
    have h2 : ‖R‖ ≤ L * ‖R‖ * ‖s e₀‖ + ‖R‖ * ‖s e₀‖ / ‖r e₀‖ := by
      calc ‖R‖ = ‖(B : ℂ) * s e₀ + β ‖r e₀‖ * Sd‖ := by
            rw [← norm_neg]
            congr 1
            linear_combination -hsum
        _ ≤ ‖(B : ℂ)‖ * ‖s e₀‖ + ‖(β ‖r e₀‖ : ℂ)‖ * ‖Sd‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul]
        _ ≤ _ := by
            rw [← hSd]
            gcongr
            exact mul_le_of_le_one_left (norm_nonneg _) hbeta
    have h3 : ‖s e₀‖ ≤ ‖e₀ 0‖ / ρ := by
      rw [le_div_iff₀ hρ, ← hp, mul_comm ‖r e₀‖]
      exact mul_le_mul_of_nonneg_left hbig (norm_nonneg _)
    have h4 : L * ‖R‖ * ‖s e₀‖ + ‖R‖ * ‖s e₀‖ / ‖r e₀‖ ≤
        ‖R‖ * ((L * ρ + 1) * ‖e₀ 0‖ / ρ ^ 2) := by
      calc L * ‖R‖ * ‖s e₀‖ + ‖R‖ * ‖s e₀‖ / ‖r e₀‖
          ≤ L * ‖R‖ * (‖e₀ 0‖ / ρ) + ‖R‖ * (‖e₀ 0‖ / ρ) / ρ := by gcongr
        _ = _ := by field_simp
    have h5 : (L * ρ + 1) * ‖e₀ 0‖ / ρ ^ 2 < 1 := (div_lt_one (by positivity)).2 hsmall
    nlinarith [h2.trans h4]
  have hS : Sd = 0 := by
    rw [← norm_eq_zero, hSd, hR]
    simp
  -- the first coefficient
  have he : HasFDerivAt (fun e => -(r e + s e)) (-(fderiv ℝ r e₀ + fderiv ℝ s e₀)) e₀ :=
    (hrd.hasFDerivAt.add hsd.hasFDerivAt).neg
  rw [show (fun e => -(r e + s e)) = fun e : Fin 2 → ℂ => e 1 from funext fun e => by
    simp only [r, s]; ring] at he
  refine ((DFunLike.congr_fun (he.unique
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1).hasFDerivAt) δ).symm).trans ?_
  show -(R + Sd) = 0
  rw [hR, hS, add_zero, neg_zero]

/-! ### On tuples -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {c : BoundaryCoordinates X 1} {d : ℕ}

variable (c) in
/-- The coordinate of the point inside `‖ζ‖ < 2 ρ` of a tuple with the others outside. -/
def innerValue (ρ : ℝ) (y : SymmetricProductSpace X (d + 1)) : ℂ :=
  c.coord 0 ((Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
    (disjoint_coordOuter_coordDisc c _)).symm y).2

/-- It is smooth. -/
theorem contMDiffOn_innerValue :
    ContMDiffOn 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) ∞ (innerValue (d := d) c ρ) (innerRegion c ρ) := by
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  refine ContMDiffAt.comp y ?_ (contMDiffAt_snd.comp y ((Stab.contMDiffOn_splitChart_symm _ _ _
    (contMDiffOn_coordOuter c (2 * ρ)).1 (contMDiffOn_coordOuter c (2 * ρ)).2).contMDiffAt
      ((OpenPartialHomeomorph.open_target _).mem_nhds hy.1)))
  exact (contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_real (c.coord_mem 0))).contMDiffAt
    ((c.coord 0).open_source.mem_nhds (mem_prod.1 hy.2).2.1)

/-- A map that undoes a map near a point undoes its derivative. -/
theorem eq_zero_of_leftInverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ F H} {M N : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace H N] {f : M → N} {g : N → M} {x : M}
    (hg : MDifferentiableAt I 𝓘(ℝ, E) g (f x)) (hf : MDifferentiableAt 𝓘(ℝ, E) I f x)
    (h : g ∘ f =ᶠ[𝓝 x] id) {v : E}
    (hv : mfderiv 𝓘(ℝ, E) I f x v = 0) : v = 0 := by
  have hc := mfderiv_comp x hg hf
  rw [h.mfderiv_eq, mfderiv_id] at hc
  refine (DFunLike.congr_fun hc v).trans ?_
  show mfderiv I 𝓘(ℝ, E) g (f x) (mfderiv 𝓘(ℝ, E) I f x v) = 0
  exact (congrArg (mfderiv I 𝓘(ℝ, E) g (f x)) hv).trans (map_zero _)

/-- **Where one point is near the centre** the projection and its coordinate are one to one on
tangent vectors. -/
theorem eq_zero_of_inner_deriv (hρ' : 2 * ρ ≤ 1) (h1 : ∀ r ≤ ρ, β r = 1)
    (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) {y : SymmetricProductSpace X (d + 1)}
    (hy : y ∈ innerRegion c ρ) {v : Fin (d + 1) → ℂ}
    (hπ : mapDeriv (e := d) (freeProjection c β ρ) y v = 0)
    (hw : valueDeriv (innerValue c ρ) y v = 0) : v = 0 := by
  set Θ := Stab.splitChart (d := d) (coordOuter c (2 * ρ)) (isOpen_coordDisc c (2 * ρ))
    (disjoint_coordOuter_coordDisc c _)
  obtain ⟨hsm, hsm'⟩ := contMDiffOn_coordOuter c (2 * ρ)
  have hsymm := (Stab.contMDiffOn_splitChart_symm (d := d) _ _ _ hsm hsm').contMDiffAt
    (Θ.open_target.mem_nhds hy.1)
  have hfst : mapDeriv (e := d) (fun z => (Θ.symm z).1) y v = 0 := by
    rw [← hπ]
    refine (DFunLike.congr_fun ?_ v).symm
    refine Filter.EventuallyEq.mfderiv_eq ?_
    filter_upwards [isOpen_innerRegion.mem_nhds hy] with z hz
    exact freeProjection_of_inner hρ' h1 h0 hz
  have hcd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (c.coord 0).symm (c.coord 0 (Θ.symm y).2) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real (c.coord_mem 0))).contMDiffAt
      ((c.coord 0).open_target.mem_nhds ((c.coord 0).map_source (mem_prod.1 hy.2).2.1))
        ).mdifferentiableAt (by simp)
  -- the two coordinates determine the point
  refine eq_zero_of_leftInverse (x := y) (I := (𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
    (f := fun z => ((Θ.symm z).1, innerValue c ρ z))
    (g := fun a => Θ (a.1, (c.coord 0).symm a.2)) ?_ ?_ ?_ ?_
  · refine MDifferentiableAt.comp (g := Θ) _ ?_
      (mdifferentiableAt_fst.prodMk
        (MDifferentiableAt.comp (g := (c.coord 0).symm) (f := Prod.snd) _ hcd mdifferentiableAt_snd))
    have he : ((Θ.symm y).1, (c.coord 0).symm (c.coord 0 (Θ.symm y).2)) = Θ.symm y :=
      Prod.ext rfl ((c.coord 0).left_inv (mem_prod.1 hy.2).2.1)
    show MDifferentiableAt _ _ Θ ((Θ.symm y).1, (c.coord 0).symm (c.coord 0 (Θ.symm y).2))
    rw [he]
    exact ((Stab.contMDiffOn_splitChart _ _ _ hsm hsm').contMDiffAt
      (Θ.open_source.mem_nhds (Θ.map_target hy.1))).mdifferentiableAt (by simp)
  · exact ((contMDiffAt_fst.comp y hsymm).mdifferentiableAt (by simp)).prodMk
      ((contMDiffOn_innerValue.contMDiffAt (isOpen_innerRegion.mem_nhds hy)).mdifferentiableAt
        (by simp))
  · filter_upwards [isOpen_innerRegion.mem_nhds hy] with z hz
    show Θ ((Θ.symm z).1, (c.coord 0).symm (c.coord 0 (Θ.symm z).2)) = z
    rw [(c.coord 0).left_inv (mem_prod.1 hz.2).2.1]
    exact Θ.right_inv hz.1
  · exact (DFunLike.congr_fun (mfderiv_prodMk (f := fun z => (Θ.symm z).1)
      ((contMDiffAt_fst.comp y hsymm).mdifferentiableAt (by simp))
      ((contMDiffOn_innerValue.contMDiffAt (isOpen_innerRegion.mem_nhds hy)).mdifferentiableAt
        (by simp))) v).trans (Prod.ext hfst hw)

/-- In the block a variation killed by the projection keeps the others and the sum. -/
theorem pair_deriv_of_freeProjection (hρ : 0 < ρ) (hρ' : 2 * ρ ≤ 1) (hβ : ContDiff ℝ ∞ β)
    (h1 : ∀ r ≤ ρ, β r = 1) (h0 : ∀ r, 2 * ρ ≤ r → β r = 0) {m : ℕ}
    {y : SymmetricProductSpace X (m + 1 + 1)} (hy : y ∈ pairRegion c β ρ)
    (hZ : ‖pairSum β (discValues c 1 y)‖ < 1) {v : Fin (m + 1 + 1) → ℂ}
    (hπ : mapDeriv (e := m + 1) (freeProjection c β ρ) y v = 0) :
    mapDeriv (e := m) (fun z => ((pairChart c m).symm z).1) y v = 0 ∧
      valueDeriv (fun z => pairSum β (monicPolynomial
        (coefficients (c.coord 0) ((pairChart c m).symm z).2)).roots) y v = 0 ∧
      valueDeriv (fun z => pairSum β (discValues c 1 z)) y v = 0 := by
  set Θ := Stab.splitChart (d := m) (coordOuter c 2) (isOpen_coordDisc c 2)
    (disjoint_coordOuter_coordDisc c _)
  obtain ⟨hsm, hsm'⟩ := contMDiffOn_coordOuter c (2 : ℝ)
  obtain ⟨hT, hn, hZt⟩ := mem_pairRegion_iff.1 hy
  set g := fun z => pairSum β (monicPolynomial
    (coefficients (c.coord 0) ((pairChart c m).symm z).2)).roots with hg
  have hsrc : ∀ a ∈ points ((pairChart c m).symm y).2, a ∈ (c.coord 0).source := fun a ha =>
    (((Stab.mem_blockChart_source _ _ _).1 ((pairChart c m).map_target hT)).2 a ha).1
  have hgs : ContMDiffAt 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, ℂ) ∞ g y :=
    ContMDiffAt.comp (g := fun e => pairSum β (monicPolynomial e).roots) y
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_pairSum_roots hβ hρ h1
        (pair_coefficients hsrc hn))) (contMDiffAt_pairCoefficients hT).2
  rw [← roots_monicPolynomial_coefficients] at hZt
  rw [discValues_eq_roots hT] at hZ
  have hmem : ∀ z ∈ (pairChart c m).target, g z ∈ (c.coord 0).target → ‖g z‖ < 1 →
      (((pairChart c m).symm z).1, (c.coord 0).symm (g z)) ∈ Θ.source := fun z hz hgz hlt =>
    (Stab.mem_splitChart_source _ _ _).2
      ⟨((Stab.mem_blockChart_source _ _ _).1 ((pairChart c m).map_target hz)).1,
        (c.coord 0).map_target hgz, mem_ball_zero_iff.2 (by
          rw [(c.coord 0).right_inv hgz]
          linarith)⟩
  -- the others and the sum are functions of the projection
  have hev : ∀ᶠ z in 𝓝 y, z ∈ (pairChart c m).target ∧ g z ∈ (c.coord 0).target ∧ ‖g z‖ < 1 :=
    (show ∀ᶠ z in 𝓝 y, z ∈ (pairChart c m).target from
      (pairChart c m).open_target.mem_nhds hT).and
      ((hgs.continuousAt.eventually_mem ((c.coord 0).open_target.mem_nhds hZt)).and
        (hgs.continuousAt.norm.eventually_lt_const hZ))
  have hproj : ∀ᶠ z in 𝓝 y, Θ.symm (freeProjection c β ρ z) =
      (((pairChart c m).symm z).1, (c.coord 0).symm (g z)) := by
    filter_upwards [hev] with z hz
    rw [(freeProjection_eq_appendPoint hz.1).1]
    refine Eq.trans (congrArg Θ.symm ?_) (Θ.left_inv (hmem z hz.1 hz.2.1 hz.2.2))
    show appendPoint _ = _
    rw [Stab.splitChart_apply]
    refine congrArg appendPoint (Prod.ext ?_ rfl)
    exact (map_id' _).symm
  have hyT : freeProjection c β ρ y ∈ Θ.target := by
    rw [(freeProjection_eq_appendPoint hT).1]
    have := Θ.map_source (hmem y hT hZt hZ)
    rwa [Stab.splitChart_apply, show SymmetricProductSpace.map (coordOuter c 2)
      ((pairChart c m).symm y).1 = ((pairChart c m).symm y).1 from map_id' _] at this
  have hπs : MDifferentiableAt 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1) → ℂ)
      (freeProjection c β ρ) y :=
    ((contMDiffOn_freeProjection hρ hρ' hβ h1 h0).contMDiffAt
      (((isOpen_pairRegion hβ hρ h1).union isOpen_innerRegion).mem_nhds (Or.inl hy))
      ).mdifferentiableAt (by simp)
  have hΘs := (Stab.contMDiffOn_splitChart_symm (d := m) _ _ _ hsm hsm').contMDiffAt
    (Θ.open_target.mem_nhds hyT)
  constructor
  · -- the others
    have he : (fun z => ((pairChart c m).symm z).1) =ᶠ[𝓝 y]
        (fun w => (Θ.symm w).1) ∘ freeProjection c β ρ :=
      hproj.mono fun z hz => (congrArg Prod.fst hz).symm
    have hc := mfderiv_comp (g := fun w => (Θ.symm w).1) y
      ((contMDiffAt_fst.comp _ hΘs).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)) hπs
    rw [← he.mfderiv_eq] at hc
    exact (DFunLike.congr_fun hc v).trans ((congrArg (mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ)
      𝓘(ℝ, Fin m → ℂ) (fun w => (Θ.symm w).1) (freeProjection c β ρ y)) hπ).trans (map_zero _))
  · have hsrcZ : (Θ.symm (freeProjection c β ρ y)).2 ∈ (c.coord 0).source := by
      rw [hproj.self_of_nhds]
      exact (c.coord 0).map_target hZt
    have hh : MDifferentiableAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ)
        (fun w => c.coord 0 (Θ.symm w).2) (freeProjection c β ρ y) :=
      (ContMDiffAt.comp (g := c.coord 0) (f := fun w => (Θ.symm w).2) (freeProjection c β ρ y)
        ((contMDiffOn_of_mem_maximalAtlas (mem_maximalAtlas_real (c.coord_mem 0))).contMDiffAt
          ((c.coord 0).open_source.mem_nhds hsrcZ))
        (contMDiffAt_snd.comp _ hΘs)).mdifferentiableAt (by simp)
    have he : g =ᶠ[𝓝 y] (fun w => c.coord 0 (Θ.symm w).2) ∘ freeProjection c β ρ := by
      filter_upwards [hproj, hev] with z hz hz'
      show g z = c.coord 0 (Θ.symm (freeProjection c β ρ z)).2
      rw [hz, (c.coord 0).right_inv hz'.2.1]
    have hc := mfderiv_comp y hh hπs
    rw [← he.mfderiv_eq] at hc
    have hgv : valueDeriv g y v = 0 :=
      (DFunLike.congr_fun hc v).trans ((congrArg (mfderiv 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ)
        (fun w => c.coord 0 (Θ.symm w).2) (freeProjection c β ρ y)) hπ).trans (map_zero _))
    have hev' : (fun z => pairSum β (discValues c 1 z)) =ᶠ[𝓝 y] g := by
      filter_upwards [(pairChart c m).open_target.mem_nhds hT] with z hz
      simp only [g, discValues_eq_roots hz]
    exact ⟨hgv, (DFunLike.congr_fun (hev'.mfderiv_eq (I := 𝓘(ℝ, Fin (m + 1 + 1) → ℂ))
      (I' := 𝓘(ℝ, ℂ))) v).trans hgv⟩

/-- **A variation killed by the projection keeps the sum.** -/
theorem valueDeriv_pairSum_eq_zero (hρ : 0 < ρ) (hρ' : 2 * ρ ≤ 1) (hβ : ContDiff ℝ ∞ β)
    (h1 : ∀ r ≤ ρ, β r = 1) (h0 : ∀ r, 2 * ρ ≤ r → β r = 0)
    {y : SymmetricProductSpace X (d + 1)} (hy : y ∈ pairRegion c β ρ)
    (hZ : ‖pairSum β (discValues c 1 y)‖ < 1) {v : Fin (d + 1) → ℂ}
    (hπ : mapDeriv (e := d) (freeProjection c β ρ) y v = 0) :
    valueDeriv (fun z => pairSum β (discValues c 1 z)) y v = 0 := by
  obtain ⟨m, rfl⟩ := exists_succ_of_mem_pairRegion hy
  exact (pair_deriv_of_freeProjection hρ hρ' hβ h1 h0 hy hZ hπ).2.2

/-- **Where two points are in the disc** the projection and the product are one to one on tangent
vectors, the product being small against `ρ ^ 2`. -/
theorem eq_zero_of_pair_deriv (hρ : 0 < ρ) (hρ' : 2 * ρ ≤ 1) (hβ : ContDiff ℝ ∞ β)
    (h1 : ∀ r ≤ ρ, β r = 1) (h0 : ∀ r, 2 * ρ ≤ r → β r = 0)
    (hI : ∀ r, β r ∈ Icc (0 : ℝ) 1) (hd : ∀ r, |deriv β r| ≤ L)
    {y : SymmetricProductSpace X (d + 1)} (hy : y ∈ pairRegion c β ρ)
    (hZ : ‖pairSum β (discValues c 1 y)‖ < 1)
    (hsmall : (L * ρ + 1) * ‖(discValues c 1 y).prod‖ < ρ ^ 2) {v : Fin (d + 1) → ℂ}
    (hπ : mapDeriv (e := d) (freeProjection c β ρ) y v = 0)
    (hp : valueDeriv (fun z => (discValues c 1 z).prod) y v = 0) : v = 0 := by
  obtain ⟨m, rfl⟩ := exists_succ_of_mem_pairRegion hy
  obtain ⟨hA, hg, -⟩ := pair_deriv_of_freeProjection hρ hρ' hβ h1 h0 hy hZ hπ
  obtain ⟨hT, hn, -⟩ := mem_pairRegion_iff.1 hy
  obtain ⟨hAs, hes⟩ := contMDiffAt_pairCoefficients hT
  set e := fun z => coefficients (c.coord 0) ((pairChart c m).symm z).2 with he
  have hed : MDifferentiableAt 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin 2 → ℂ) e y :=
    hes.mdifferentiableAt (by simp)
  have hAd := hAs.mdifferentiableAt (n := ∞) (by simp)
  obtain ⟨-, hx⟩ := (Stab.mem_blockChart_source _ _ _).1 ((pairChart c m).map_target hT)
  have hcond := pair_coefficients (fun a ha => (hx a ha).1) hn
  set δ : Fin 2 → ℂ := valueDeriv e y v with hδ
  have hδ0 : δ 0 = 0 := by
    have hc := mfderiv_comp y ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ)
      0).contMDiff.mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)) hed
    have hev : (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0) ∘ e) =ᶠ[𝓝 y]
        fun z => (discValues c 1 z).prod := by
      filter_upwards [(pairChart c m).open_target.mem_nhds hT] with z hz
      exact ((freeProjection_eq_appendPoint (β := β) (ρ := ρ) hz).2).symm
    rw [hev.mfderiv_eq] at hc
    have := (DFunLike.congr_fun hc v).symm.trans hp
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at this
    exact this
  have hprod : ‖e y 0‖ = ‖(discValues c 1 y).prod‖ := by
    rw [(freeProjection_eq_appendPoint (β := β) (ρ := ρ) hT).2]
  have hδ1 : δ = 0 := by
    refine eq_zero_of_fderiv_pairSum_roots hβ hρ h1 hI hd hcond (hprod ▸ hsmall) hδ0 ?_
    have hc := mfderiv_comp y (contMDiffAt_iff_contDiffAt.2
      (contDiffAt_pairSum_roots hβ hρ h1 hcond) |>.mdifferentiableAt (by simp)) hed
    have := (DFunLike.congr_fun hc v).symm.trans hg
    rw [mfderiv_eq_fderiv] at this
    exact this
  -- the others and the coefficients determine the point
  have hsym : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (chart (c.coord 0)).symm (e y) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ∞)
      (I := 𝓘(ℝ, Fin 2 → ℂ)) (chart_mem_atlas_symmetricProduct (c.coord_mem 0)))).contMDiffAt
        ((chart (c.coord 0)).open_target.mem_nhds ((chart (c.coord 0)).map_source
          fun a ha => (hx a ha).1))).mdifferentiableAt (by simp)
  refine eq_zero_of_leftInverse (x := y) (I := (𝓘(ℝ, Fin m → ℂ)).prod 𝓘(ℝ, Fin 2 → ℂ))
    (f := fun z => (((pairChart c m).symm z).1, e z))
    (g := fun a => pairChart c m (a.1, (chart (c.coord 0)).symm a.2)) ?_ (hAd.prodMk hed) ?_ ?_
  · refine MDifferentiableAt.comp (g := pairChart c m) _ ?_
      (mdifferentiableAt_fst.prodMk (MDifferentiableAt.comp (g := (chart (c.coord 0)).symm)
        (f := Prod.snd) _ hsym mdifferentiableAt_snd))
    have he' : (((pairChart c m).symm y).1, (chart (c.coord 0)).symm (e y)) =
        (pairChart c m).symm y :=
      Prod.ext rfl ((chart (c.coord 0)).left_inv fun a ha => (hx a ha).1)
    show MDifferentiableAt _ _ (pairChart c m)
      (((pairChart c m).symm y).1, (chart (c.coord 0)).symm (e y))
    rw [he']
    exact ((Stab.contMDiffOn_blockChart_real _ _ _).contMDiffAt
      ((pairChart c m).open_source.mem_nhds ((pairChart c m).map_target hT))).mdifferentiableAt
        (by simp)
  · filter_upwards [(pairChart c m).open_target.mem_nhds hT] with z hz
    show pairChart c m (((pairChart c m).symm z).1, (chart (c.coord 0)).symm
      (chart (c.coord 0) ((pairChart c m).symm z).2)) = z
    rw [(chart (c.coord 0)).left_inv fun a ha =>
      (((Stab.mem_blockChart_source _ _ _).1 ((pairChart c m).map_target hz)).2 a ha).1]
    exact (pairChart c m).right_inv hz
  · exact (DFunLike.congr_fun (mfderiv_prodMk hAd hed) v).trans (Prod.ext hA hδ1)

end FloerAnalysis.Link

end
