/-
The index of a point that moves along a line and back along a graph.
-/
import Canon.Lemmas.FloerAnalysis.CLS.MovingPointDisk

/-!
# The index of a lens

A disc of unordered tuples moves one point through a lens between a vertical line and a graph, up
the line and down the graph.  Its velocity is vertical on one side and tangent to the graph on the
other, which with the two corners makes one half turn, so the index is one.

## Main results

* `FloerAnalysis.MovingPoint.im_readDeriv_div_neg`,
  `FloerAnalysis.MovingPoint.continuousAt_readDeriv_div`: the frame of an immersed disc.
* `FloerAnalysis.MovingPoint.hasMaslovIndex_lens`: the index.
-/

open Set Metric Filter Topology Function SymmetricProductSpace HeegaardFloer
open HeegaardFloer.CurveFamily
open Complex (I)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.MovingPoint

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ψ : ℂ → S}
  {O : Set ℂ}

omit [RiemannSurface S] in
/-- The image of `1` is turned clockwise from the image of `i`. -/
theorem im_readDeriv_div_neg (hψ : IsImmersedDisc ψ O) {w : ℂ} (hw : w ∈ O) :
    (readDeriv ψ w 1 / readDeriv ψ w I).im < 0 := by
  set L := readDeriv ψ w
  have hdet : L.det = (L 1).re * (L I).im - (L I).re * (L 1).im := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
  have h0 := hdet ▸ (hasFDerivAt_read hψ hw).2
  have hn : 0 < Complex.normSq (L I) :=
    Complex.normSq_pos.2 (readDeriv_ne_zero hψ hw Complex.I_ne_zero)
  rw [Complex.div_im, ← sub_div]
  exact div_neg_of_neg_of_pos (by linarith) hn

/-- The ratio of the images of `1` and `i` is continuous. -/
theorem continuousAt_readDeriv_div (hψ : IsImmersedDisc ψ O) {w₀ : ℂ} (hw₀ : w₀ ∈ O) :
    ContinuousAt (fun w => readDeriv ψ w 1 / readDeriv ψ w I) w₀ := by
  set φ := chartAt ℂ (ψ w₀)
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas _
  have hnear : ∀ᶠ w in 𝓝 w₀, w ∈ O ∧ ψ w ∈ φ.source :=
    (hψ.isOpen.eventually_mem hw₀).and
      ((hψ.contMDiffOn.contMDiffAt (hψ.isOpen.mem_nhds hw₀)).continuousAt.eventually_mem
        (φ.open_source.mem_nhds (mem_chart_source ℂ _)))
  have hd := (hasFDerivAt_chart_comp hψ hφ hw₀ (mem_chart_source ℂ _)).1.continuousAt_fderiv
    one_ne_zero
  have hne : ∀ {w}, w ∈ O → ψ w ∈ φ.source →
      deriv (φ ∘ (chartAt ℂ (ψ w)).symm) (chartAt ℂ (ψ w) (ψ w)) ≠ 0 := fun {w} _ hs =>
    (SymmetricProductSpace.differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (ψ w)) hφ
      (mem_chart_source ℂ (ψ w)) hs).2
  refine ContinuousAt.congr ?_ (hnear.mono fun w hw => show
    fderiv ℝ (fun z => φ (ψ z)) w 1 / fderiv ℝ (fun z => φ (ψ z)) w I = _ by
      rw [(hasFDerivAt_chart_comp hψ hφ hw.1 hw.2).2, (hasFDerivAt_chart_comp hψ hφ hw.1 hw.2).2,
        mul_div_mul_left _ _ (hne hw.1 hw.2)])
  refine ((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).continuous.continuousAt.comp hd).div
    ((ContinuousLinearMap.apply ℝ ℂ I).continuous.continuousAt.comp hd) ?_
  show fderiv ℝ (fun z => φ (ψ z)) w₀ I ≠ 0
  rw [(hasFDerivAt_chart_comp hψ hφ hw₀ (mem_chart_source ℂ _)).2]
  exact mul_ne_zero (hne hw₀ (mem_chart_source ℂ _)) (readDeriv_ne_zero hψ hw₀ Complex.I_ne_zero)

/-- The square of a complex number has twice its argument as an angle. -/
theorem sq_eq_sq_norm_mul_exp (z : ℂ) :
    z ^ 2 = (‖z‖ ^ 2 : ℝ) * Complex.exp (((2 * z.arg : ℝ) : ℂ) * I) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

omit [RiemannSurface S] in
/-- A graph in the strip `|y| < 1` on a set gives a tangent vector. -/
theorem isTangentVector_graph (hψ : IsImmersedDisc ψ O) {A : Set S} {g : ℝ → ℝ} {w : ℂ} {m : ℝ}
    (hw : w ∈ O) (him : |w.im| < 1) (hre : w.re = g w.im) (hg : HasDerivAt g m w.im)
    (hA : ∀ t : ℝ, |t| < 1 → ψ ⟨g t, t⟩ ∈ A) :
    IsTangentVector A (ψ w) (readDeriv ψ w (m + I)) := by
  set δ := 1 - |w.im|
  have hδ : 0 < δ := sub_pos.2 him
  -- a motion of the height within the strip
  set e : ℝ → ℝ := fun τ => w.im + τ / (1 + (τ / δ) ^ 2) with he
  have he0 : e 0 = w.im := by simp [he]
  have hed : HasDerivAt e 1 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).div
      ((((hasDerivAt_id (0 : ℝ)).div_const δ).pow 2).const_add 1) (by simp)
    exact (h.const_add w.im).congr_deriv (by simp)
  have he1 : ∀ τ, |e τ| < 1 := fun τ => by
    have hq : 0 < 1 + (τ / δ) ^ 2 := by positivity
    have h1 : |τ / (1 + (τ / δ) ^ 2)| < δ := by
      rw [abs_div, abs_of_pos hq, div_lt_iff₀ hq]
      have h2 : (τ / δ) ^ 2 = (|τ| / δ) ^ 2 := by rw [div_pow, div_pow, sq_abs]
      have h3 : |τ| = δ * (|τ| / δ) := by field_simp
      rw [h2]
      nlinarith [sq_nonneg (|τ| / δ - 1), abs_nonneg τ, sq_nonneg (|τ| / δ)]
    exact (abs_add_le _ _).trans_lt (by linarith)
  refine isTangentVector_of_path hψ hw (g := fun τ => (g (e τ) : ℂ) + (e τ : ℂ) * I) ?_
    (fun τ => by simpa only [Complex.mk_eq_add_mul_I] using hA _ (he1 τ)) ?_
  · rw [he0, ← hre, Complex.re_add_im]
  · have h := (hg.comp_of_eq (0 : ℝ) hed he0.symm).ofReal_comp.add (hed.ofReal_comp.mul_const I)
    simpa [Function.comp_def, Pi.add_def] using h

variable [Nonempty S] {d : ℕ} {P : Fin d → S} {k₀ : Fin d} {h : ℂ → ℂ}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **The index of a lens** is one. -/
theorem hasMaslovIndex_lens {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hM : IsMovingPoint ψ O h P k₀ u) (σ : Equiv.Perm (Fin d))
    (hP : ∀ k, k ≠ k₀ → P k ∈ range (a k) ∩ range (b (σ.symm k)))
    {c : ℝ} {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hline : ∀ t : ℝ, |t| < 1 → ψ ⟨c, t⟩ ∈ range (a k₀))
    (hgraph : ∀ t : ℝ, |t| < 1 → ψ ⟨g t, t⟩ ∈ range (b (σ.symm k₀)))
    (him : ∀ z ∈ sphere (0 : ℂ) 1, |(h z).im| < 1)
    (hright : ∀ z ∈ sphere (0 : ℂ) 1, 0 ≤ z.re → (h z).re = c)
    (hleft : ∀ z ∈ sphere (0 : ℂ) 1, z.re ≤ 0 → (h z).re = g (h z).im)
    (hbot : deriv g (h (-I)).im < 0) (htop : 0 < deriv g (h I).im) :
    HasMaslovIndex SymmetricProductSpace.mk (range ∘ a) (range ∘ b)
      (SymmetricProductSpace.mk (update P k₀ (ψ (h (-I)))))
      (SymmetricProductSpace.mk (update P k₀ (ψ (h I)))) u 1 := by
  have hψ := hM.isDisc
  set T : ℝ → ℂ := fun s => h (Complex.exp (s * I)) with hT
  set vb : ℝ → ℂ := fun s => ((deriv g (T s).im : ℝ) : ℂ) + I
  set ρ : ℝ → ℂ := fun s => readDeriv ψ (T s) (vb s) / readDeriv ψ (T s) I with hρ
  have hexp : ∀ s : ℝ, Complex.exp (s * I) ∈ sphere (0 : ℂ) 1 := fun s => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hTO : ∀ s, T s ∈ O := fun s => hM.mapsTo (sphere_subset_closedBall (hexp s))
  have hI0 : ∀ s, readDeriv ψ (T s) I ≠ 0 := fun s =>
    readDeriv_ne_zero hψ (hTO s) Complex.I_ne_zero
  have hρeq : ∀ s, ρ s = ((deriv g (T s).im : ℝ) : ℂ) *
      (readDeriv ψ (T s) 1 / readDeriv ψ (T s) I) + 1 := fun s => by
    have hlin : readDeriv ψ (T s) (vb s) =
        ((deriv g (T s).im : ℝ) : ℂ) * readDeriv ψ (T s) 1 + readDeriv ψ (T s) I := by
      rw [map_add, ← Complex.real_smul, show ((deriv g (T s).im : ℝ) : ℂ) =
        deriv g (T s).im • (1 : ℂ) by simp, map_smul]
    simp only [hρ, hlin]
    rw [add_div, div_self (hI0 s), mul_div_assoc]
  have hρim : ∀ s, (ρ s).im = deriv g (T s).im *
      (readDeriv ψ (T s) 1 / readDeriv ψ (T s) I).im := fun s => by
    rw [hρeq, Complex.add_im, Complex.im_ofReal_mul, Complex.one_im, add_zero]
  have hneg : ∀ s, (readDeriv ψ (T s) 1 / readDeriv ψ (T s) I).im < 0 := fun s =>
    im_readDeriv_div_neg hψ (hTO s)
  have hslit : ∀ s, ρ s ∈ Complex.slitPlane := fun s => by
    rw [Complex.mem_slitPlane_iff]
    by_cases hd : deriv g (T s).im = 0
    · left; simp [hρeq, hd]
    · exact Or.inr (hρim s ▸ mul_ne_zero hd (hneg s).ne)
  have hTc : Continuous T := hM.continuousOn.comp_continuous (by fun_prop)
    fun s => sphere_subset_closedBall (hexp s)
  have hρc : Continuous ρ := by
    rw [show ρ = fun s => _ from funext hρeq]
    refine ((Complex.continuous_ofReal.comp ((hg.continuous_deriv le_rfl).comp
      (Complex.continuous_im.comp hTc))).mul
        (continuous_iff_continuousAt.2 fun s => ?_)).add continuous_const
    exact (continuousAt_readDeriv_div hψ (hTO s)).comp (f := T) hTc.continuousAt
  have hTI : T (π / 2) = h I := by
    simp only [T]; push_cast; rw [Complex.exp_pi_div_two_mul_I]
  have hTI' : T (3 * π / 2) = h (-I) := by
    simp only [T]
    rw [show (3 * π / 2 : ℝ) = π / 2 + π by ring]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I, mul_neg_one]
  have htop' : (ρ (π / 2)).im < 0 :=
    hρim _ ▸ mul_neg_of_pos_of_neg (by rwa [hTI]) (hneg _)
  have hbot' : 0 < (ρ (3 * π / 2)).im :=
    hρim _ ▸ mul_pos_of_neg_of_neg (by rwa [hTI']) (hneg _)
  have hcosa : ∀ s ∈ Icc (-(π / 2)) (π / 2), (T s).re = c := fun s hs =>
    hright _ (hexp s) (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc hs)
  have hcosb : ∀ s ∈ Icc (π / 2) (3 * π / 2), (T s).re = g (T s).im := fun s hs =>
    hleft _ (hexp s) (by
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2]))
  have hrest : ∀ k, ∃ ta tb : ℂ, k ≠ k₀ → ta ≠ 0 ∧ IsTangentVector (range (a k)) (P k) ta ∧
      tb ≠ 0 ∧ IsTangentVector (range (b (σ.symm k))) (P k) tb := fun k => by
    by_cases hk : k = k₀
    · exact ⟨0, 0, fun h => absurd hk h⟩
    obtain ⟨⟨s, hs⟩, r, hr⟩ := hP k hk
    have h1 := isTangentVector_range_real_mul (ha.contMDiff k) s 1
    have h2 := isTangentVector_range_real_mul (hb.contMDiff (σ.symm k)) r 1
    rw [hs] at h1
    rw [hr] at h2
    exact ⟨_, _, fun _ => ⟨by simpa using ha.velocity_ne_zero k s, h1,
      by simpa using hb.velocity_ne_zero (σ.symm k) r, h2⟩⟩
  choose ta tb ht using hrest
  refine hasMaslovIndex hM σ (ta := ta) (tb := tb)
    (fun k hk => ⟨(hP k hk).1, (ht k hk).2.1, (ht k hk).1, (hP k hk).2, (ht k hk).2.2.2,
      (ht k hk).2.2.1⟩)
    (va := fun _ => I) (vb := vb) (α := fun _ => 0) (β := fun s => 2 * (ρ s).arg)
    (fun s hs => ⟨?_, ?_, Complex.I_ne_zero⟩) continuousOn_const (fun s _ => ?_)
    (fun s hs => ⟨?_, ?_, ?_⟩) ?_ (fun s _ => sq_eq_sq_norm_mul_exp _) rfl rfl ?_
  · have := hline _ (him _ (hexp s))
    rwa [← hcosa s hs] at this
  · have := isTangentVector_graph hψ (hTO s) (him _ (hexp s)) (g := fun _ => c) (hcosa s hs)
      (hasDerivAt_const _ _) hline
    simpa using this
  · rw [div_self (hI0 s)]
    simp
  · have := hgraph _ (him _ (hexp s))
    rwa [← hcosb s hs] at this
  · exact isTangentVector_graph hψ (hTO s) (him _ (hexp s)) (hcosb s hs)
      (hg.differentiable one_ne_zero _).hasDerivAt hgraph
  · exact fun h => by simpa [vb] using congrArg Complex.im h
  · exact continuousOn_const.mul fun s _ =>
      ((Complex.continuousAt_arg (hslit s)).comp hρc.continuousAt).continuousWithinAt
  · rw [← hTI, ← hTI']
    simp only [lineAngle]
    rw [if_neg (show ¬ 0 < (readDeriv ψ (T (π / 2)) (vb (π / 2)) /
        readDeriv ψ (T (π / 2)) I).im from htop'.le.not_gt),
      if_pos (show 0 < (readDeriv ψ (T (3 * π / 2)) (vb (3 * π / 2)) /
        readDeriv ψ (T (3 * π / 2)) I).im from hbot'),
      Complex.arg_neg_eq_arg_add_pi_of_im_neg htop']
    push_cast
    ring

end FloerAnalysis.MovingPoint

end
