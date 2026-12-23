/-
The pieces of the coefficients on the punctured strip.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.FloerAnalysis.TR.Superposition
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedCoeff

/-!
# The pieces of the coefficients on the punctured strip

The scaled term of order zero is a bounded combination of finitely many pieces, whose derivatives
in the parameter and the value are, like those of the leading coefficient, bounded uniformly in
the point, and which vanish at the zero section off a compact core.  So they form smooth fibre
families and the superposition theorems apply to them.

## Main definitions

* `FloerAnalysis.Punctured.core C R`: the core.
* `FloerAnalysis.Punctured.zeroPieces`, `FloerAnalysis.Punctured.assemble`: the pieces and their
  combination.

## Main results

* `FloerAnalysis.Punctured.assemble_zeroPieces`: the combination of the pieces.
* `FloerAnalysis.Punctured.uniform_zeroPieces`: their bounds.
* `FloerAnalysis.Punctured.isSmoothFibreFamily_of_bounds`: smooth functions with bounds give
  families.
* `FloerAnalysis.Punctured.exists_fibre_split`: Hadamard's split in the fibre, with bounds.
-/

open MeasureTheory Set Metric Filter HeegaardFloer
open scoped Real ENNReal NNReal ContDiff Topology

noncomputable section

namespace FloerAnalysis.Punctured

variable {d : ℕ} {C : Finset ℝ}

/-- The values of the pieces of the term of order zero: one on the strip, two at each puncture. -/
abbrev PieceValue (d : ℕ) (C : Finset ℝ) : Type :=
  (Fin d → ℂ) × (C → (Fin d → ℂ) × (Fin d → ℂ))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {ρ R : ℝ}
  {a : TR.LeadCoeff d P} {b : TR.ZeroCoeff d P}

/-- The pieces of the term of order zero, cut off to the charts they belong to. -/
def zeroPieces (C : Finset ℝ) (a : TR.LeadCoeff d P) (b : TR.ZeroCoeff d P) (x : ℝ × ℝ)
    (z : P × (Fin d → ℂ)) : PieceValue d C :=
  (mainCut hole C x • b x z, fun c => (punctureCut hole c x • cornerZero a b c x z,
    punctureCut hole c x • a x z (cornerZero a b c x z)))

/-- The combination of the pieces. -/
def assemble (C : Finset ℝ) (x : ℝ × ℝ) : PieceValue d C →L[ℝ] (Fin d → ℂ) :=
  scale C x • ContinuousLinearMap.fst ℝ (Fin d → ℂ) (C → (Fin d → ℂ) × (Fin d → ℂ)) +
    ∑ c : C,
      ((scale C x * (cornerDeriv c (Complex.equivRealProdCLM.symm x)).re) •
          ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ) -
        (scale C x * (cornerDeriv c (Complex.equivRealProdCLM.symm x)).im) •
          ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
        ((ContinuousLinearMap.proj c).comp
          (ContinuousLinearMap.snd ℝ (Fin d → ℂ) (C → (Fin d → ℂ) × (Fin d → ℂ))))

/-- The value of the combination. -/
theorem assemble_apply (x : ℝ × ℝ) (y : PieceValue d C) :
    assemble C x y = scale C x • y.1 +
      ∑ c : C, ((scale C x * (cornerDeriv c (Complex.equivRealProdCLM.symm x)).re) • (y.2 c).1 -
        (scale C x * (cornerDeriv c (Complex.equivRealProdCLM.symm x)).im) • (y.2 c).2) := by
  simp [assemble]

/-- The combination of the pieces is the scaled term of order zero. -/
theorem assemble_zeroPieces (h : IsPuncturedCoeff C U ρ R a b) {x : ℝ × ℝ}
    (hx : x ∈ puncturedStrip C) {z : P × (Fin d → ℂ)} (hz : z ∈ U ×ˢ ball (0 : Fin d → ℂ) ρ) :
    assemble C x (zeroPieces C a b x z) = scaledZero C b x z := by
  have hc : ∀ c : C,
      (scale C x * (cornerDeriv c (Complex.equivRealProdCLM.symm x)).re) •
          (punctureCut hole c x • cornerZero a b c x z) -
        (scale C x * (cornerDeriv c (Complex.equivRealProdCLM.symm x)).im) •
          (punctureCut hole c x • a x z (cornerZero a b c x z)) =
      (scale C x * punctureCut hole c x) • b x z := fun c => by
    rw [← h.cornerFactor_cornerZero c.2 hx hz, cornerFactor_apply]
    module
  rw [assemble_apply, zeroPieces, Finset.sum_congr rfl fun c _ => hc c, ← Finset.sum_smul,
    smul_smul, ← add_smul, scaledZero]
  congr 1
  rw [mainCut, Finset.sum_coe_sort C fun c => scale C x * punctureCut hole c x, ← Finset.mul_sum]
  ring

/-- The combination is bounded. -/
theorem exists_norm_assemble_le (C : Finset ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖(assemble C x : PieceValue d C →L[ℝ] _)‖ ≤ B := by
  refine ⟨1 + ∑ _c : C, 2, by positivity, fun x => ContinuousLinearMap.opNorm_le_bound _
    (by positivity) fun y => ?_⟩
  obtain ⟨hs, hs1, -⟩ := scale_spec C x
  have hκ : ∀ c : C, ‖(scale C x : ℂ) * cornerDeriv c (Complex.equivRealProdCLM.symm x)‖ ≤ 1 := by
    intro c
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, scale,
      inv_mul_le_one₀ (show 0 < unscale C x from
        zero_lt_one.trans_le (Real.one_le_sqrt.2 (one_le_puncturedDensity C x))), unscale]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun d =>
        ‖cornerDeriv d (Complex.equivRealProdCLM.symm x)‖ ^ 2) (fun d _ => sq_nonneg _) c.2))
  rw [assemble_apply, add_mul, Finset.sum_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun c _ => ?_)))
  · rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans (norm_fst_le y)
  · have h2 : ‖y.2 c‖ ≤ ‖y‖ := (norm_le_pi_norm y.2 c).trans (norm_snd_le y)
    have hre := (Complex.abs_re_le_norm _).trans (hκ c)
    have him := (Complex.abs_im_le_norm _).trans (hκ c)
    rw [Complex.re_ofReal_mul] at hre
    rw [Complex.im_ofReal_mul] at him
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, two_mul]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hre).trans ((norm_fst_le _).trans h2))
      ((mul_le_of_le_one_left (norm_nonneg _) him).trans ((norm_snd_le _).trans h2))

/-- The points of the strip with times at most `R` and away from the punctures. -/
def core (C : Finset ℝ) (R : ℝ) : Set (ℝ × ℝ) :=
  (Icc 0 1 ×ˢ Icc (-R) R) ∩
    {x | ∀ c ∈ C, Real.exp (-(2 * π * R)) ≤ cornerSize c (Complex.equivRealProdCLM.symm x)}

/-- The core lies in the strip without the punctures. -/
theorem core_subset : core C R ⊆ puncturedStrip C := fun _ hx =>
  ⟨⟨hx.1.1, trivial⟩, fun c hc => ((Real.exp_pos _).trans_le (hx.2 c hc)).ne'⟩

/-- The core is compact. -/
theorem isCompact_core (C : Finset ℝ) (R : ℝ) : IsCompact (core C R) := by
  refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
  simp only [ofPred_forall]
  exact isClosed_biInter fun c _ => isClosed_le continuous_const (contDiff_cornerSize c).continuous

/-- The core has finite measure. -/
theorem measure_core_lt_top (C : Finset ℝ) (R : ℝ) : puncturedMeasure C (core C R) < ⊤ := by
  obtain ⟨M, -, hM⟩ := exists_density_le C (δ := Real.exp (-(π * R))) (Real.exp_pos _)
  have hK := (isCompact_core C R).measurableSet
  rw [puncturedMeasure, withDensity_apply _ hK]
  refine (setLIntegral_mono (g := fun _ => ENNReal.ofReal M) measurable_const fun x hx =>
    ENNReal.ofReal_le_ofReal (hM x fun c hc => ?_)).trans_lt ?_
  · refine le_trans (le_of_eq ?_) (hx.2 c hc)
    rw [← Real.exp_nat_mul]
    norm_num
    ring_nf
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((Measure.restrict_apply_le _ _).trans_lt (isCompact_core C R).measure_lt_top)

/-- On the closed strip, away from the points where the exponential is one, the coordinate at a
puncture undoes its inverse. -/
theorem cornerMap_cornerInv_closed {c : ℝ} {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1)
    (hne : Complex.exp (-(π * Complex.I * w)) ≠ 1) :
    cornerMap c (cornerInv c w) = w ∧
      cornerSize c (cornerInv c w) = Real.exp (2 * π * w.im) := by
  refine ⟨?_, ?_⟩
  · have h1 : cornerExp c (cornerInv c w) - 1 = Complex.exp (π * Complex.I * (1 - w)) := by
      rw [cornerExp_cornerInv hne, mul_sub, mul_one, sub_eq_add_neg (π * Complex.I : ℂ),
        Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    have him : ((π : ℂ) * Complex.I * (1 - w)).im = π * (1 - w.re) := by simp
    rw [cornerMap, h1, Complex.log_exp (by rw [him]; nlinarith [Real.pi_pos, hw.2])
      (by rw [him]; nlinarith [Real.pi_pos, hw.1])]
    field_simp
    linear_combination (1 - w) * Complex.I_mul_I
  · rw [cornerSize, cornerExp_cornerInv hne, sub_sub_cancel_left, Complex.normSq_neg,
      Complex.normSq_eq_norm_sq, Complex.norm_exp, sq, ← Real.exp_add]
    congr 1
    simp
    ring

/-- Off the core the pieces vanish at the zero section. -/
theorem zeroPieces_eq_zero (h : IsPuncturedCoeff C U ρ R a b) {x : ℝ × ℝ}
    (hx : x ∈ puncturedStrip C) (hxK : x ∉ core C R) {q : P} (hq : q ∈ U) :
    zeroPieces C a b x (q, 0) = 0 := by
  have hb : b x (q, 0) = 0 := by
    by_cases hend : R ≤ |x.2|
    · exact h.end_zero x hx hend q hq
    · have : ∃ c ∈ C, cornerSize c (Complex.equivRealProdCLM.symm x) <
          Real.exp (-(2 * π * R)) := by
        by_contra hne
        simp only [not_exists, not_and, not_lt] at hne
        exact hxK ⟨⟨hx.1.1, abs_le.1 (not_le.1 hend).le⟩, hne⟩
      obtain ⟨c, hc, hlt⟩ := this
      exact h.corner_zero c hc x hx hlt.le q hq
  refine Prod.ext (by simp [zeroPieces, hb]) (funext fun c => ?_)
  simp [zeroPieces, cornerZero, hb]

/-- The strip without the punctures has unique differentials. -/
theorem uniqueDiffOn_puncturedStrip (C : Finset ℝ) : UniqueDiffOn ℝ (puncturedStrip C) := by
  have h : puncturedStrip C = strip ∩ ⋂ c ∈ C,
      {x : ℝ × ℝ | cornerSize c (Complex.equivRealProdCLM.symm x) ≠ 0} := by
    ext x; simp [puncturedStrip]
  rw [h]
  exact ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).inter
    (isOpen_biInter_finset fun c _ => isOpen_ne_fun (contDiff_cornerSize c).continuous
      continuous_const)

/-- Near each of its points the strip without the punctures is convex. -/
theorem exists_convex_nhds {x : ℝ × ℝ} (hx : x ∈ puncturedStrip C) :
    ∃ O : Set (ℝ × ℝ), IsOpen O ∧ x ∈ O ∧ Convex ℝ (puncturedStrip C ∩ O) := by
  have hopen : IsOpen (⋂ c ∈ C,
      {y : ℝ × ℝ | cornerSize c (Complex.equivRealProdCLM.symm y) ≠ 0}) :=
    isOpen_biInter_finset fun c _ => isOpen_ne_fun (contDiff_cornerSize c).continuous
      continuous_const
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hopen x (by simpa using hx.2)
  refine ⟨ball x δ, isOpen_ball, mem_ball_self hδ, ?_⟩
  have h : puncturedStrip C ∩ ball x δ = strip ∩ ball x δ :=
    Subset.antisymm (fun y hy => ⟨hy.1.1, hy.2⟩)
      fun y hy => ⟨⟨hy.1, fun c hc => (mem_iInter₂.1 (hsub hy.2)) c hc⟩, hy.2⟩
  rw [h]
  exact ((convex_Icc 0 1).prod convex_univ).inter (convex_ball _ _)

/-- The pieces are smooth where the coefficients are. -/
theorem contDiffOn_zeroPieces (h : IsPuncturedCoeff C U ρ R a b) :
    ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => zeroPieces C a b q.1 q.2)
      (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ) := by
  have hinv : ∀ c : ℝ, ContDiff ℝ ∞
      fun x : ℝ × ℝ => (cornerDeriv c (Complex.equivRealProdCLM.symm x))⁻¹ := fun c => by
    have he : ContDiff ℂ ∞ fun z : ℂ => cornerExp c z :=
      (contDiff_const.mul (contDiff_id.sub contDiff_const)).cexp
    have h1 : ContDiff ℂ ∞ fun z : ℂ => (1 - cornerExp c z) / cornerExp c z :=
      (contDiff_const.sub he).div he fun z => Complex.exp_ne_zero _
    simp only [cornerDeriv, inv_div]
    exact (h1.restrict_scalars ℝ).comp Complex.equivRealProdCLM.symm.contDiff
  have hfst : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiffOn ℝ ∞
      (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => f q.1) (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ) :=
    fun hf => (hf.comp contDiff_fst).contDiffOn
  have hz : ∀ c : ℝ, ContDiffOn ℝ ∞
      (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => cornerZero a b c q.1 q.2)
      (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ) := fun c => by
    simp only [cornerZero, cornerFactor_apply]
    exact ((hfst (Complex.reCLM.contDiff.comp (hinv c))).smul h.contDiffOn_zero).sub
      ((hfst (Complex.imCLM.contDiff.comp (hinv c))).smul
        (h.contDiffOn_lead.clm_apply h.contDiffOn_zero))
  refine ((hfst (contDiff_mainCut (contDiff_profile _ _) C)).smul h.contDiffOn_zero).prodMk
    (contDiffOn_pi.2 fun c => ?_)
  exact ((hfst (contDiff_punctureCut (contDiff_profile _ _) c)).smul (hz c)).prodMk
    ((hfst (contDiff_punctureCut (contDiff_profile _ _) c)).smul
      (h.contDiffOn_lead.clm_apply (hz c)))

/-- Over an open set of parameters inside a compact one the pieces form a family with bounds. -/
theorem uniform_zeroPieces (h : IsPuncturedCoeff C U ρ R a b) {O K : Set P} (hO : IsOpen O)
    (hOK : O ⊆ K) (hKU : K ⊆ U) (hK : IsCompact K) {r : ℝ} (hr : r < ρ) :
    HasUniformDerivBounds ⊤ (fun x : puncturedStrip C => zeroPieces C a b x)
      (O ×ˢ ball (0 : Fin d → ℂ) r) := by
  have hsec : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {g : ℝ × ℝ → P × (Fin d → ℂ) → G},
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × P × (Fin d → ℂ) => g q.1 q.2)
        (puncturedStrip C ×ˢ U ×ˢ ball 0 ρ) →
      ∀ x ∈ puncturedStrip C, ContDiffOn ℝ ∞ (g x) (U ×ˢ ball 0 ρ) := fun {G} _ _ {g} hg x hx =>
    hg.comp (f := fun z : P × (Fin d → ℂ) => (x, z)) (contDiff_prodMk_right x).contDiffOn
      fun z hz => ⟨hx, hz⟩
  have hz := contDiffOn_zeroPieces h
  have hs : UniqueDiffOn ℝ (O ×ˢ ball (0 : Fin d → ℂ) r) := (hO.prod isOpen_ball).uniqueDiffOn
  have ha := h.bounded_lead.uniform (hsec h.contDiffOn_lead) hO hOK hKU hK hr
  have hm := h.bounded_main.uniform (hsec (g := fun x z => mainCut hole C x • b x z) hz.fst)
    hO hOK hKU hK hr
  have hc : ∀ c : C, HasUniformDerivBounds ⊤
      (fun x : puncturedStrip C => fun z => punctureCut hole c x • cornerZero a b c x z)
      (O ×ˢ ball (0 : Fin d → ℂ) r) := fun c =>
    (h.bounded_corner c c.2).uniform
      (hsec (g := fun x z => punctureCut hole c x • cornerZero a b c x z)
        (contDiffOn_pi.1 hz.snd c).fst) hO hOK hKU hK hr
  exact (hm.prodMk (HasUniformDerivBounds.pi
    (fun c : C => (hc c).prodMk (ha.clm_apply (hc c) hs) hs) hs) hs).congr
    fun x z _ => by simp [zeroPieces]

universe u

variable {V G : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {r : ℝ}

/-- A function smooth on the strip without the punctures times a ball, with derivatives in the
fibre bounded uniformly on smaller balls, gives a smooth fibre family, extended by zero off the
ball. -/
theorem isSmoothFibreFamily_of_bounds {f : ℝ × ℝ → V → G}
    (hf : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × V => f q.1 q.2) (puncturedStrip C ×ˢ ball 0 r))
    (hb : ∀ r' < r, HasUniformDerivBounds ⊤ (fun x : puncturedStrip C => f x) (ball 0 r')) :
    IsSmoothFibreFamily (fun x : puncturedStrip C => (ball (0 : V) r).indicator (f x)) r where
  contDiffOn x := (hf.comp (contDiff_prodMk_right (x : ℝ × ℝ)).contDiffOn
    fun v hv => ⟨x.2, hv⟩).congr fun v hv => indicator_of_mem hv _
  continuousOn k := by
    have hS := uniqueDiffOn_puncturedStrip C
    have hball : UniqueDiffOn ℝ (ball (0 : V) r) := isOpen_ball.uniqueDiffOn
    have hc : ContinuousOn (fun z : puncturedStrip C × V =>
        (iteratedFDerivWithin ℝ k (fun z : (ℝ × ℝ) × V => f z.1 z.2)
          (puncturedStrip C ×ˢ ball 0 r) ((z.1 : ℝ × ℝ), z.2)).compContinuousLinearMap
            fun _ => ContinuousLinearMap.inr ℝ (ℝ × ℝ) V) (univ ×ˢ ball 0 r) :=
      (ContinuousMultilinearMap.compContinuousLinearMapL
        fun _ : Fin k => ContinuousLinearMap.inr ℝ (ℝ × ℝ) V).continuous.comp_continuousOn
        ((hf.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) (hS.prod hball)).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
          fun z hz => ⟨z.1.2, hz.2⟩)
    refine hc.congr fun z hz => ?_
    rw [← iteratedFDerivWithin_of_isOpen k isOpen_ball hz.2,
      iteratedFDerivWithin_congr (fun v hv => indicator_of_mem hv (f z.1)) hz.2 k]
    exact iteratedFDerivWithin_section hS hball hf k z.1.2 hz.2
  bounded k ρ' hρ' := by
    obtain ⟨r', h1, h2⟩ := exists_between hρ'
    obtain ⟨B, hB⟩ := (hb r' h2).2 k le_top
    refine ⟨B, fun x v hv => ?_⟩
    have hv' : v ∈ ball (0 : V) r' := closedBall_subset_ball h1 hv
    rw [← iteratedFDerivWithin_of_isOpen k isOpen_ball hv',
      iteratedFDerivWithin_congr (fun w hw => indicator_of_mem (ball_subset_ball h2.le hw) (f x))
        hv' k]
    exact hB x v hv'

/-- Hadamard's split in the last variable on the strip without the punctures, with the
bounds of the function. -/
theorem exists_fibre_split {Q E G : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {f : ℝ × ℝ → Q × E → G}
    (hf : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Q × E => f q.1 q.2)
      (puncturedStrip C ×ˢ ball 0 r)) :
    ∃ B : ℝ × ℝ → Q × E → E →L[ℝ] G,
      ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × Q × E => B q.1 q.2) (puncturedStrip C ×ˢ ball 0 r) ∧
      (∀ x ∈ puncturedStrip C, ∀ z ∈ ball (0 : Q × E) r,
        f x z = f x (z.1, 0) + B x z z.2) ∧
      ∀ r' < r, HasUniformDerivBounds ⊤ (fun x : puncturedStrip C => f x) (ball 0 r') →
        HasUniformDerivBounds ⊤ (fun x : puncturedStrip C => B x) (ball 0 r') := by
  have hscale : ∀ {r : ℝ}, ∀ z ∈ ball (0 : Q × E) r, ∀ s ∈ Icc (0 : ℝ) 1,
      (z.1, s • z.2) ∈ ball (0 : Q × E) r := fun {r} z hz s hs => by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hz ⊢
    exact ⟨hz.1, lt_of_le_of_lt (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2) hz.2⟩
  set K : Set ((ℝ × ℝ) × Q × E) := puncturedStrip C ×ˢ ball 0 r
  have hKu : UniqueDiffOn ℝ K :=
    (uniqueDiffOn_puncturedStrip C).prod isOpen_ball.uniqueDiffOn
  have hsec : ∀ x ∈ puncturedStrip C, ∀ z ∈ ball (0 : Q × E) r, HasFDerivAt (f x)
      ((fderivWithin ℝ (fun q : (ℝ × ℝ) × Q × E => f q.1 q.2) K (x, z)).comp
        (ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Q × E))) z := fun x hx z hz =>
    ((((hf (x, z) ⟨hx, hz⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt).comp z
      (hasFDerivAt_prodMk_right x z).hasFDerivWithinAt
      fun w hw => ⟨hx, hw⟩).hasFDerivAt (isOpen_ball.mem_nhds hz)
  set B : ℝ × ℝ → Q × E → E →L[ℝ] G := fun x z =>
    ∫ s in (0 : ℝ)..1, (fderiv ℝ (f x) (z.1, s • z.2)).comp (ContinuousLinearMap.inr ℝ Q E)
  set ψ : (ℝ × ℝ) × Q × E → ℝ → E →L[ℝ] G := fun q s =>
    (fderivWithin ℝ (fun q : (ℝ × ℝ) × Q × E => f q.1 q.2) K (q.1, (q.2.1, s • q.2.2))).comp
      ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Q × E)).comp (ContinuousLinearMap.inr ℝ Q E))
  have hBψ : ∀ q ∈ K, B q.1 q.2 = ∫ s in (0 : ℝ)..1, ψ q s := fun q hq =>
    intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      simp only [ψ, (hsec q.1 hq.1 _ (hscale _ hq.2 s hs)).fderiv]
      rfl
  have hψd : ContDiffOn ℝ ∞ (Function.uncurry ψ) (K ×ˢ Icc (0 : ℝ) 1) := by
    have h2 : ContDiff ℝ ∞ fun q : ((ℝ × ℝ) × Q × E) × ℝ =>
        (q.1.1, (q.1.2.1, q.2 • q.1.2.2)) := by fun_prop
    exact ((hf.fderivWithin hKu (by simp)).comp h2.contDiffOn
      fun q hq => ⟨hq.1.1, hscale _ hq.1.2 _ hq.2⟩).clm_comp contDiffOn_const
  refine ⟨B, ?_, fun x hx z hz => ?_, fun r' hr' hb => ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun q hq => ?_
    obtain ⟨O, hO, hqO, hconv⟩ := exists_convex_nhds hq.1
    refine ⟨O ×ˢ univ, hO.prod isOpen_univ, ⟨hqO, trivial⟩, ?_⟩
    rw [show K ∩ O ×ˢ univ = (puncturedStrip C ∩ O) ×ˢ ball (0 : Q × E) r by
      rw [prod_inter_prod, inter_univ]]
    refine (contDiffOn_intervalIntegral_of_convex (hconv.prod (convex_ball _ _))
      (((uniqueDiffOn_puncturedStrip C).inter hO).prod isOpen_ball.uniqueDiffOn)
      (hψd.mono (prod_mono (prod_mono inter_subset_left subset_rfl) subset_rfl))).congr
      fun w hw => hBψ w ⟨hw.1.1, hw.2⟩
  · have hc : ContinuousOn (ψ (x, z)) (Icc (0 : ℝ) 1) :=
      hψd.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun s hs => ⟨⟨hx, hz⟩, hs⟩
    have hint : IntervalIntegrable (ψ (x, z)) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])
    have hder : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => f x (z.1, s • z.2))
        (ψ (x, z) s z.2) (Icc 0 1) s := fun s hs => by
      have h2 : HasDerivAt (fun s : ℝ => (z.1, s • z.2)) ((0 : Q), z.2) s :=
        (hasDerivAt_const s z.1).prodMk (by simpa using (hasDerivAt_id s).smul_const z.2)
      exact ((hsec x hx _ (hscale z hz s hs)).comp_hasDerivAt s h2).hasDerivWithinAt
    have hint' : IntervalIntegrable (fun s => ψ (x, z) s z.2) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le zero_le_one]
        exact hc.clm_apply continuousOn_const)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (fun s hs => (hder s hs).continuousWithinAt)
      (fun s hs => (hder s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)) hint'
    rw [hBψ (x, z) ⟨hx, hz⟩, ContinuousLinearMap.intervalIntegral_apply hint, h]
    simp
  · set L : ℝ → (Q × E) →L[ℝ] Q × E := fun s =>
      (ContinuousLinearMap.fst ℝ Q E).prod (s • ContinuousLinearMap.snd ℝ Q E)
    have hu : UniqueDiffOn ℝ (ball (0 : Q × E) r') := isOpen_ball.uniqueDiffOn
    have hL : ∀ p : puncturedStrip C × Icc (0 : ℝ) 1, ‖L p.2‖ ≤ 1 := fun p =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
        rw [one_mul, Prod.norm_def]
        refine max_le (norm_fst_le w) ?_
        simp only [L, ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_snd']
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg p.2.2.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) p.2.2.2).trans (norm_snd_le w)
    have hin : HasUniformDerivBounds ⊤
        (fun (p : puncturedStrip C × Icc (0 : ℝ) 1) (w : Q × E) => L p.2 w) (ball 0 r') :=
      HasUniformDerivBounds.of_clm_family (L := fun p : puncturedStrip C × Icc (0 : ℝ) 1 => L p.2)
        hL isBounded_ball hu
    have hout : HasUniformDerivBounds ⊤ (fun (p : puncturedStrip C × Icc (0 : ℝ) 1) =>
        fderivWithin ℝ (f p.1) (ball 0 r')) (ball 0 r') :=
      (hb.fderivWithin hu (m := ⊤) le_top).comp_index Prod.fst
    have h1 : HasUniformDerivBounds ⊤ (fun (p : puncturedStrip C × Icc (0 : ℝ) 1) (w : Q × E) =>
        fderivWithin ℝ (f p.1) (ball 0 r') (L p.2 w)) (ball 0 r') :=
      hout.comp hin hu hu fun p w hw => hscale w hw (p.2 : ℝ) p.2.2
    have h2 := h1.clm_comp
      ((ContinuousLinearMap.compL ℝ E (Q × E) G).flip (ContinuousLinearMap.inr ℝ Q E)) hu
    refine (HasUniformDerivBounds.intervalIntegral (φ := fun (x : puncturedStrip C) w => ψ (x, w))
      hu (convex_ball _ _) (fun x => ?_) (h2.congr fun p w hw => ?_)).congr fun x w hw =>
      hBψ (x, w) ⟨x.2, ball_subset_ball hr'.le hw⟩
    · exact hψd.comp (((contDiff_const (c := (x : ℝ × ℝ))).prodMk contDiff_fst).prodMk
        contDiff_snd).contDiffOn fun q hq => ⟨⟨x.2, ball_subset_ball hr'.le hq.1⟩, hq.2⟩
    · have hm := hscale w hw _ p.2.2
      rw [show ψ ((p.1 : ℝ × ℝ), w) p.2 = (fderiv ℝ (f p.1) (w.1, (p.2 : ℝ) • w.2)).comp
          (ContinuousLinearMap.inr ℝ Q E) by
        rw [(hsec p.1 p.1.2 _ (ball_subset_ball hr'.le hm)).fderiv]; rfl]
      simp only [L, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_apply, fderivWithin_of_isOpen isOpen_ball hm]
      rfl

end FloerAnalysis.Punctured
