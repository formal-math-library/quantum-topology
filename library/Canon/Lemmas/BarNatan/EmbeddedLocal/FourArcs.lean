/-
Four arcs in the disc, of which two neighbouring ones are joined by a tube.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.LocalInstance
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Cell

/-!
# Four arcs joined by tubes

The curve `|x y| = 1 / 64` meets the unit disc in four arcs, one in each quadrant.  In the vertical
curtain over them two neighbouring sheets may be joined by a tube.

## Main definitions and results

* `RefinedNotions.EmbeddedLocal.fourArcs`: the four arcs.
* `RefinedNotions.EmbeddedLocal.joinedArcs k`: the surface with a tube between the sheets over the
  quadrants `k` and `k + 1`.
* `RefinedNotions.EmbeddedLocal.isSmoothing_fourArcs`,
  `RefinedNotions.EmbeddedLocal.isCobordism_joinedArcs`: they are a smoothing and a cobordism.
-/

open Set Metric BarNatan.CylinderCobordism BarNatan.EmbeddedCob3 FurtherNotions.AnnularCobordism
open ComparisonTheorems.WehrliEmbedded (interior_solidCylinder DecoratedCobordism)
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- The four arcs `|x y| = 1 / 64` in the closed unit disc. -/
def fourArcs : Set ℂ := {z | ‖z‖ ≤ 1 ∧ (64 * (z.re * z.im)) ^ 2 = 1}

/-- The curtain over the four arcs, in which the sheets over the quadrants `k` and `k + 1` are
joined by a tube, at the middle level, near the half-axis between these quadrants. -/
def joinedArcs (k : ℕ) : Set (ℂ × ℝ) :=
  {q | q ∈ solidCylinder ∧ (64 * (q.1.re * q.1.im)) ^ 2 = 1 - 2 * Real.smoothTransition
    (2 - (8 * ((-Complex.I) ^ k * q.1).im - 2) ^ 2 - (16 * q.2 - 8) ^ 2)}

/-! ### The arcs -/

/-- The differential of the product of the two coordinates. -/
theorem hasFDerivAt_re_mul_im (z : ℂ) : ∃ L : ℂ →L[ℝ] ℝ,
    HasFDerivAt (fun z : ℂ => (64 * (z.re * z.im)) ^ 2 - 1) L z ∧
      ∀ v : ℂ, L v = 2 * 64 ^ 2 * (z.re * z.im) * (z.re * v.im + z.im * v.re) := by
  refine ⟨_, (((Complex.reCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt).const_mul 64).pow
    2).sub_const 1, fun v => ?_⟩
  simp
  ring

theorem isNeatCurve_fourArcs : IsNeatCurve fourArcs := by
  have key : ∀ (p : ℂ) (U : Set ℂ) (v : ℂ → ℂ), p ∈ U → IsOpen U →
      (∀ q ∈ U, IsTangentToDisc q (v q) ∧
        2 * 64 ^ 2 * (q.re * q.im) * (q.re * (v q).im + q.im * (v q).re) ≠ 0) →
      ∃ (U : Set ℂ) (g : ℂ → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
        (∀ q ∈ U, ∃ v, IsTangentToDisc q v ∧ fderiv ℝ g q v ≠ 0) ∧
        fourArcs ∩ U = {q | q ∈ U ∧ q ∈ closedBall (0 : ℂ) 1 ∧ g q = 0} := by
    intro p U v hp hU hv
    refine ⟨U, fun z => (64 * (z.re * z.im)) ^ 2 - 1, hU, hp, ((contDiff_const.mul
      (Complex.reCLM.contDiff.mul Complex.imCLM.contDiff)).pow 2).sub contDiff_const,
      fun q hq => ?_, ?_⟩
    · obtain ⟨L, hL, h⟩ := hasFDerivAt_re_mul_im q
      refine ⟨v q, (hv q hq).1, ?_⟩
      rw [hL.fderiv, h]
      exact (hv q hq).2
    · ext q
      rw [mem_inter_iff, fourArcs, mem_ofPred_eq, ← mem_closedBall_zero_iff, mem_ofPred_eq,
        sub_eq_zero]
      exact and_comm
  intro p hp
  have hp0 : p.re * p.im ≠ 0 := fun h => by simpa [h] using hp.2
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
  by_cases h : p.re ^ 2 = p.im ^ 2
  · have hlt : ‖p‖ < 1 := by
      have h1 : (64 * p.re ^ 2) ^ 2 = 1 := by
        calc (64 * p.re ^ 2) ^ 2 = 64 ^ 2 * (p.re ^ 2 * p.re ^ 2) := by ring
          _ = (64 * (p.re * p.im)) ^ 2 := by
            nth_rw 2 [h]
            ring
          _ = 1 := hp.2
      have h2 := hn p
      rw [← h] at h2
      have h3 : 64 * p.re ^ 2 = 1 := by nlinarith [sq_nonneg p.re]
      nlinarith [norm_nonneg p]
    refine key p {q | ‖q‖ < 1 ∧ q.re * q.im ≠ 0} (fun q => ⟨q.im, q.re⟩) ⟨hlt, hp0⟩
      ((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_ne_fun (Complex.continuous_re.mul Complex.continuous_im) continuous_const))
      fun q hq => ⟨fun e => absurd e hq.1.ne, mul_ne_zero (mul_ne_zero (by norm_num) hq.2) ?_⟩
    have : 0 < q.re ^ 2 := by
      have := left_ne_zero_of_mul hq.2
      positivity
    simp only
    nlinarith [sq_nonneg q.im]
  · refine key p {q | q.re * q.im ≠ 0 ∧ q.re ^ 2 ≠ q.im ^ 2} (fun q => Complex.I * q) ⟨hp0, h⟩
      ((isOpen_ne_fun (Complex.continuous_re.mul Complex.continuous_im) continuous_const).inter
        (isOpen_ne_fun (Complex.continuous_re.pow 2) (Complex.continuous_im.pow 2)))
      fun q hq => ⟨fun _ => by simp; ring, mul_ne_zero (mul_ne_zero (by norm_num) hq.1) ?_⟩
    have : q.re * (Complex.I * q).im + q.im * (Complex.I * q).re = q.re ^ 2 - q.im ^ 2 := by
      simp
      ring
    rw [this]
    exact sub_ne_zero.2 hq.2

/-- **The four arcs are a smoothing.** -/
theorem isSmoothing_fourArcs : IsSmoothing (fourArcs ∩ sphere 0 1) fourArcs := by
  have hsub : fourArcs ⊆ closedBall 0 1 := fun z hz => mem_closedBall_zero_iff.2 hz.1
  refine ⟨?_, (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ hsub, hsub,
    isNeatCurve_fourArcs, rfl⟩
  · have h0 : (Polynomial.X ^ 4 - Polynomial.X ^ 2 + Polynomial.C (1 / 4096) : Polynomial ℝ) ≠ 0 :=
      fun h => by simpa using congrArg (Polynomial.eval 0) h
    have hfin := Polynomial.finite_setOfPred_isRoot h0
    refine ((hfin.prod hfin).preimage (f := fun z : ℂ => (z.re, z.im)) fun z _ w _ h =>
      Complex.ext (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2).subset fun z hz => ?_
    have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq z
      rw [mem_sphere_zero_iff_norm.1 hz.2, Complex.normSq_apply] at this
      linarith
    have h2 : 4096 * (z.re ^ 2 * z.im ^ 2) = 1 := by
      have := hz.1.2
      linarith
    constructor
    · rw [← eq_sub_iff_add_eq'] at h1
      rw [h1] at h2
      simp only [mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      linarith
    · rw [← eq_sub_iff_add_eq] at h1
      rw [h1] at h2
      simp only [mem_ofPred_eq, Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      linarith
  · exact (isClosed_le continuous_norm continuous_const).inter (isClosed_eq (by fun_prop)
      continuous_const)

/-! ### The tube -/

/-- Four sheets over the quadrants, of which the first two are joined by a tube: the surface of the
relation `4Tu`. -/
def joinedSheets : Set (ℂ × ℝ) :=
  {q | (q.1.re * q.1.im) ^ 2 = 1 - 2 * Real.smoothTransition (2 - (q.1.im - 2) ^ 2 - q.2 ^ 2)}

theorem isClosed_joinedSheets : IsClosed joinedSheets :=
  isClosed_eq (by fun_prop) (continuous_const.sub (continuous_const.mul
    (Real.smoothTransition.continuous.comp (by fun_prop))))

/-- The surface is smooth. -/
theorem isSurfaceAt_joinedSheets {q : ℂ × ℝ} (hq : q ∈ joinedSheets) :
    IsSurfaceAt joinedSheets q := by
  have h1 : ∀ q, HasFDerivAt (fun q : ℂ × ℝ => q.1.re) (Complex.reCLM.comp (.fst ℝ ℂ ℝ)) q :=
    fun q => Complex.reCLM.hasFDerivAt.comp q hasFDerivAt_fst
  have h2 : ∀ q, HasFDerivAt (fun q : ℂ × ℝ => q.1.im) (Complex.imCLM.comp (.fst ℝ ℂ ℝ)) q :=
    fun q => Complex.imCLM.hasFDerivAt.comp q hasFDerivAt_fst
  have h3 : ContDiff ℝ ∞ fun q : ℂ × ℝ => 2 - (q.1.im - 2) ^ 2 - q.2 ^ 2 :=
    (contDiff_const.sub (((Complex.imCLM.contDiff.comp contDiff_fst).sub contDiff_const).pow
      2)).sub (contDiff_snd.pow 2)
  have h4 : ContDiff ℝ ∞ fun q : ℂ × ℝ => (q.1.re * q.1.im) ^ 2 := ((Complex.reCLM.contDiff.comp
    contDiff_fst).mul (Complex.imCLM.contDiff.comp contDiff_fst)).pow 2
  have h5 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  refine ⟨univ, fun q => (q.1.re * q.1.im) ^ 2 - (1 - 2 * Real.smoothTransition
    (2 - (q.1.im - 2) ^ 2 - q.2 ^ 2)), isOpen_univ, mem_univ q,
    (h4.sub (contDiff_const.sub (contDiff_const.mul (h5.comp h3)))).contDiffOn,
    fun q _ => sub_eq_zero.symm, fun h => ?_⟩
  have hd := (((h1 q).mul (h2 q)).pow 2).sub ((((h5.differentiable (by simp)
    _).hasDerivAt.comp_hasFDerivAt q (((((h2 q).sub_const 2).pow 2).const_sub 2).sub
      (hasFDerivAt_snd.pow 2))).const_mul 2).const_sub 1)
  have e := hd.fderiv.symm.trans h
  have e1 := congrArg (fun L => L ((1 : ℂ), (0 : ℝ))) e
  have e2 := congrArg (fun L => L (Complex.I, (0 : ℝ))) e
  have e3 := congrArg (fun L => L ((0 : ℂ), (1 : ℝ))) e
  simp at e1 e2 e3
  have h6 : q.1.re * q.1.im = 0 := mul_eq_zero.2 e1
  have h7 : (q.1.re * q.1.im) ^ 2 =
    1 - 2 * Real.smoothTransition (2 - (q.1.im - 2) ^ 2 - q.2 ^ 2) := hq
  have h8 := Real.smoothTransition_eq_half_iff.1 (by rw [h6] at h7; linarith :
    Real.smoothTransition (2 - (q.1.im - 2) ^ 2 - q.2 ^ 2) = 1 / 2)
  rw [h8, Real.smoothTransition_hasDerivAt_half.deriv] at e2 e3
  rw [h6] at e2
  have h9 : q.2 = 0 := e3.resolve_left two_ne_zero
  have h10 : q.1.im - 2 = 0 := by linarith
  rw [h9, h10] at h8
  norm_num at h8

/-- Quarter turns keep the four arcs. -/
theorem sq_re_mul_im_pow_mul (k : ℕ) (z : ℂ) :
    (((-Complex.I) ^ k * z).re * ((-Complex.I) ^ k * z).im) ^ 2 = (z.re * z.im) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ∀ w : ℂ, ((-Complex.I * w).re * (-Complex.I * w).im) ^ 2 = (w.re * w.im) ^ 2 :=
      fun w => by
        simp
        ring
    rw [show (-Complex.I) ^ (k + 1) * z = -Complex.I * ((-Complex.I) ^ k * z) by
      rw [pow_succ', mul_assoc], h, ih]

/-- The surface over the arcs is a copy of the surface of the relation `4Tu`. -/
theorem mem_joinedArcs_iff {k : ℕ} {q : ℂ × ℝ} : q ∈ joinedArcs k ↔ q ∈ solidCylinder ∧
    (8 * ((-Complex.I) ^ k * q.1), 16 * q.2 - 8) ∈ joinedSheets := by
  refine and_congr_right fun _ => ?_
  have h := sq_re_mul_im_pow_mul k q.1
  have h8 : ∀ z : ℂ, (8 * z).re = 8 * z.re ∧ (8 * z).im = 8 * z.im := fun z => by simp
  rw [joinedSheets, mem_ofPred_eq, (h8 _).1, (h8 _).2]
  constructor <;> intro h' <;> nlinarith

/-- Far from the middle of the cylinder there is no tube. -/
theorem mem_joinedArcs_iff_of_notMem {k : ℕ} {q : ℂ × ℝ}
    (hq : q ∉ closedBall (0 : ℂ) (1 / 2) ×ˢ Icc (1 / 4 : ℝ) (3 / 4)) :
    q ∈ joinedArcs k ↔ q ∈ curtain fourArcs := by
  have key : (64 * (q.1.re * q.1.im)) ^ 2 ≤ 1 →
      2 - (8 * ((-Complex.I) ^ k * q.1).im - 2) ^ 2 - (16 * q.2 - 8) ^ 2 ≤ 0 := fun h => by
    by_contra! h'
    refine hq ⟨?_, ?_⟩
    · have hn : ‖q.1‖ ^ 2 = ((-Complex.I) ^ k * q.1).re ^ 2 + ((-Complex.I) ^ k * q.1).im ^ 2 := by
        have h : ‖(-Complex.I) ^ k * q.1‖ = ‖q.1‖ := by simp
        rw [← h, Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
      have h1 := sq_re_mul_im_pow_mul k q.1
      set u := ((-Complex.I) ^ k * q.1).re
      set v := ((-Complex.I) ^ k * q.1).im
      have h2 : 7 / 100 < v := by nlinarith [sq_nonneg (16 * q.2 - 8)]
      have h3 : v < 43 / 100 := by nlinarith [sq_nonneg (16 * q.2 - 8)]
      have h4 : u ^ 2 * v ^ 2 ≤ 1 / 4096 := by nlinarith
      have h5 : u ^ 2 ≤ 1 / 20 := by nlinarith [sq_nonneg u]
      rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg q.1]
    · constructor <;> nlinarith [sq_nonneg (8 * ((-Complex.I) ^ k * q.1).im - 2)]
  constructor
  · rintro ⟨h, h'⟩
    have h1 := Real.smoothTransition.nonneg
      (2 - (8 * ((-Complex.I) ^ k * q.1).im - 2) ^ 2 - (16 * q.2 - 8) ^ 2)
    rw [Real.smoothTransition.zero_of_nonpos (key (by linarith))] at h'
    exact ⟨⟨(mem_solidCylinder'.1 h).1, by linarith⟩, h.2⟩
  · rintro ⟨h, h'⟩
    refine ⟨⟨mem_closedBall_zero_iff.2 h.1, h'⟩, ?_⟩
    rw [Real.smoothTransition.zero_of_nonpos (key h.2.le), h.2]
    norm_num

/-- **The arcs with a tube are a cobordism.** -/
theorem isCobordism_joinedArcs (k : ℕ) :
    IsCobordism (fourArcs ∩ sphere 0 1) fourArcs fourArcs (joinedArcs k) ∧
      IsVertical (joinedArcs k) := by
  have hc : ContDiff ℝ ∞ fun q : ℂ × ℝ => (8 * ((-Complex.I) ^ k * q.1), 16 * q.2 - 8) :=
    (contDiff_const.mul (contDiff_const.mul contDiff_fst)).prodMk
      ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  have hset : joinedArcs k = solidCylinder ∩
      (fun q : ℂ × ℝ => (8 * ((-Complex.I) ^ k * q.1), 16 * q.2 - 8)) ⁻¹' joinedSheets :=
    Set.ext fun q => mem_joinedArcs_iff
  have hsurj : ∀ p, Function.Surjective
      (fderiv ℝ (fun q : ℂ × ℝ => (8 * ((-Complex.I) ^ k * q.1), 16 * q.2 - 8)) p) := fun p v => by
    have h := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul ((-Complex.I) ^ k)).const_mul
      8).prodMk ((hasFDerivAt_snd.const_mul (16 : ℝ)).sub_const 8))
    rw [h.fderiv]
    have h0 : (-Complex.I) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.2 Complex.I_ne_zero)
    refine ⟨(v.1 / (8 * (-Complex.I) ^ k), v.2 / 16), Prod.ext ?_ ?_⟩
    · simp
      field_simp
    · simp
      ring
  have h1 : IsClosed (joinedArcs k) := by
    rw [hset]
    exact (isClosed_closedBall.prod isClosed_Icc).inter
      (isClosed_joinedSheets.preimage hc.continuous)
  have h2 : ∀ p ∈ joinedArcs k, p ∈ interior solidCylinder → IsSurfaceAt (joinedArcs k) p :=
    fun p hp hpi => by
      rw [hset] at hp ⊢
      exact (IsSurfaceAt.preimage (isSurfaceAt_joinedSheets hp.2) isOpen_univ (mem_univ p)
        hc.contDiffOn (hsurj p)).congr isOpen_interior hpi fun q hq =>
          and_iff_right (interior_subset hq)
  obtain ⟨W, hW, -⟩ := DecoratedCobordism.exists_change
    (⟨curtain fourArcs, ∅, isCobordism_curtain isSmoothing_fourArcs, isVertical_curtain _,
      finite_empty, empty_subset _⟩ : DecoratedCobordism _ _ _) h1 h2
    ((isCompact_closedBall (0 : ℂ) (1 / 2)).prod (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 3 / 4)))
    (by
      rw [interior_solidCylinder]
      exact prod_mono (closedBall_subset_ball (by norm_num))
        (Icc_subset_Ioo (by norm_num) (by norm_num)))
    (fun p hp => mem_joinedArcs_iff_of_notMem hp) finite_empty (empty_subset _)
  exact hW ▸ ⟨W.isCobordism, W.isVertical⟩

/-- The four arcs as an object of the category of embedded cobordisms. -/
def fourArcsObj : BarNatan.EmbeddedCob3 (fourArcs ∩ sphere 0 1) :=
  BarNatan.EmbeddedCob3.of fourArcs isSmoothing_fourArcs

/-- The curtain over the four arcs with a tube between the arcs `k` and `k + 1`, as a morphism. -/
def joinedHom (k : ℕ) : fourArcsObj ⟶ fourArcsObj :=
  homMk (joinedArcs k) (isCobordism_joinedArcs k).1 (isCobordism_joinedArcs k).2

/-- A window in the middle of the cylinder that is affine on the ball of radius `4`. -/
theorem exists_isWindow_middle : ∃ e : ℂ × ℝ → ℂ × ℝ, IsWindow (interior solidCylinder) e ∧
    ∀ q ∈ closedBall (0 : ℂ × ℝ) 4, e q = (q.1 / 8, (q.2 + 8) / 16) := by
  obtain ⟨φ, hφ, hφi, hφd, hφR, hφr⟩ :=
    FurtherNotions.exists_embedding_ball (0 : ℂ) (r := 4) (R := 5) (by norm_num) (by norm_num)
  obtain ⟨σ, hσ, hσi, hσd, hσR, hσr⟩ :=
    FurtherNotions.exists_embedding_ball (0 : ℝ) (r := 4) (R := 5) (by norm_num) (by norm_num)
  refine ⟨fun q => (φ q.1 / 8, (σ q.2 + 8) / 16), ⟨((hφ.comp contDiff_fst).div_const 8).prodMk
    (((hσ.comp contDiff_snd).add contDiff_const).div_const 16), fun p q h => ?_, fun q => ?_, ?_⟩,
    fun q hq => ?_⟩
  · have h1 : φ p.1 / 8 = φ q.1 / 8 := congrArg Prod.fst h
    have h2 : (σ p.2 + 8) / 16 = (σ q.2 + 8) / 16 := congrArg Prod.snd h
    exact Prod.ext (hφi (by linear_combination 8 * h1)) (hσi (by linarith))
  · have h1 : HasFDerivAt (fun q : ℂ × ℝ => φ q.1 / 8) _ q := ((hφ.differentiable (by simp)
      q.1).hasFDerivAt.comp q hasFDerivAt_fst).mul_const (8⁻¹ : ℂ)
    have h2 : HasFDerivAt (fun q : ℂ × ℝ => (σ q.2 + 8) / 16) _ q := (((hσ.differentiable (by simp)
      q.2).hasFDerivAt.comp q hasFDerivAt_snd).add_const 8).mul_const (16⁻¹ : ℝ)
    rw [(h1.prodMk h2).fderiv]
    refine ⟨fun v w h => Prod.ext ((hφd q.1).1 ?_) ((hσd q.2).1 ?_), fun v => ?_⟩
    · simpa using congrArg Prod.fst h
    · simpa using congrArg Prod.snd h
    · obtain ⟨a, ha⟩ := (hφd q.1).2 (8 * v.1)
      obtain ⟨b, hb⟩ := (hσd q.2).2 (16 * v.2)
      exact ⟨(a, b), Prod.ext (by simp [ha]) (by simp [hb])⟩
  · rintro _ ⟨q, rfl⟩
    rw [interior_solidCylinder]
    have h1 := mem_ball_zero_iff.1 (hφR (mem_range_self q.1))
    have h2 := mem_ball_zero_iff.1 (hσR (mem_range_self q.2))
    rw [Real.norm_eq_abs, abs_lt] at h2
    refine ⟨mem_ball_zero_iff.2 ?_, ?_, ?_⟩
    · simp only [norm_div, Complex.norm_ofNat]
      linarith
    · simp only
      linarith
    · simp only
      linarith
  · rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff] at hq
    simp only [hφr _ (mem_closedBall_zero_iff.2 hq.1), hσr _ (mem_closedBall_zero_iff.2 hq.2)]

/-- In this window the arcs with tubes are the four surfaces of the relation `4Tu`. -/
theorem exists_joinedArcs_window : ∃ e : ℂ × ℝ → ℂ × ℝ, IsWindow (interior solidCylinder) e ∧
    (∀ k : ℕ, ∀ q ∈ closedBall (0 : ℂ × ℝ) 4, e (Complex.I ^ k * q.1, q.2) ∈ joinedArcs k ↔
      (q.1.re * q.1.im) ^ 2 = 1 - 2 * Real.smoothTransition (2 - (q.1.im - 2) ^ 2 - q.2 ^ 2)) ∧
    ∀ k : ℕ, joinedArcs k \ e '' closedBall 0 4 = joinedArcs 0 \ e '' closedBall 0 4 := by
  obtain ⟨e, he, heq⟩ := exists_isWindow_middle
  refine ⟨e, he, fun k q hq => ?_, fun k => ?_⟩
  · have hq' : (Complex.I ^ k * q.1, q.2) ∈ closedBall (0 : ℂ × ℝ) 4 := by
      rw [mem_closedBall_zero_iff, Prod.norm_def] at hq ⊢
      simpa using hq
    have h : (-Complex.I) ^ k * (Complex.I ^ k * q.1 / 8) = q.1 / 8 := by
      rw [← mul_div_assoc, ← mul_assoc, ← mul_pow]
      simp
    rw [mem_joinedArcs_iff, and_iff_right (interior_subset (he.range_subset (mem_range_self _))),
      heq _ hq', h]
    have h1 : 8 * (q.1 / 8) = q.1 := by ring
    have h2 : 16 * ((q.2 + 8) / 16) - 8 = q.2 := by ring
    rw [h1, h2]
    exact Iff.rfl
  · ext p
    refine and_congr_left fun hp => ?_
    have hp' : p ∉ closedBall (0 : ℂ) (1 / 2) ×ˢ Icc (1 / 4 : ℝ) (3 / 4) := fun h => by
      have h1 := mem_closedBall_zero_iff.1 h.1
      have h2 := h.2
      have hb : (8 * p.1, 16 * p.2 - 8) ∈ closedBall (0 : ℂ × ℝ) 4 := by
        rw [mem_closedBall_zero_iff, Prod.norm_def, sup_le_iff]
        refine ⟨?_, abs_le.2 ⟨?_, ?_⟩⟩
        · rw [norm_mul, Complex.norm_ofNat]
          linarith
        · linarith [h2.1]
        · linarith [h2.2]
      refine hp ⟨_, hb, ?_⟩
      rw [heq _ hb]
      exact Prod.ext (by ring) (by ring)
    rw [mem_joinedArcs_iff_of_notMem hp', mem_joinedArcs_iff_of_notMem hp']

/-! ### Components -/

/-- The surfaces are obtained from one of them by quarter turns. -/
theorem turn_mem_joinedArcs_iff {k : ℕ} {w : ℂ} {t : ℝ} :
    (Complex.I ^ k * w, t) ∈ joinedArcs k ↔ (w, t) ∈ joinedArcs 0 := by
  have h : (-Complex.I) ^ k * (Complex.I ^ k * w) = w := by
    rw [← mul_assoc, ← mul_pow]
    simp
  rw [mem_joinedArcs_iff, mem_joinedArcs_iff, h, pow_zero, one_mul]
  exact and_congr_left fun _ => by simp [mem_solidCylinder]

/-- Quarter turns keep the components. -/
theorem turn_mem_connectedComponentIn (k : ℕ) {p q : ℂ × ℝ}
    (h : q ∈ connectedComponentIn (joinedArcs 0) p) :
    (Complex.I ^ k * q.1, q.2) ∈
      connectedComponentIn (joinedArcs k) (Complex.I ^ k * p.1, p.2) := by
  set f : ℂ × ℝ → ℂ × ℝ := fun q => (Complex.I ^ k * q.1, q.2)
  have hf : ContinuousOn f (joinedArcs 0) := by fun_prop
  have h1 : f '' joinedArcs 0 ⊆ joinedArcs k :=
    image_subset_iff.2 fun q hq => turn_mem_joinedArcs_iff.2 hq
  have h2 := hf.image_connectedComponentIn_subset (connectedComponentIn_nonempty_iff.1 ⟨q, h⟩)
  exact connectedComponentIn_mono (f p) h1 (h2 (mem_image_of_mem f h))

/-- The argument of the cut-off function of the tube. -/
def tubeLevel (y s : ℝ) : ℝ := 2 - (8 * y - 2) ^ 2 - (16 * s - 8) ^ 2

theorem mem_joinedArcs_zero_iff {w : ℂ} {s : ℝ} : (w, s) ∈ joinedArcs 0 ↔ (w, s) ∈ solidCylinder ∧
    (64 * (w.re * w.im)) ^ 2 = 1 - 2 * Real.smoothTransition (tubeLevel w.im s) := by
  simp only [joinedArcs, pow_zero, one_mul, mem_ofPred_eq, tubeLevel]

/-- The point of the surface with the second coordinate `y` at the level `s`, on the side `ε` of the
tube. -/
def tubePoint (ε y s : ℝ) : ℂ × ℝ :=
  (⟨ε * (√(1 - 2 * Real.smoothTransition (tubeLevel y s)) / (64 * y)), y⟩, s)

theorem tubePoint_mem {ε y s : ℝ} (hε : ε ^ 2 = 1) (hy : y ∈ Icc (7 / 100 : ℝ) (43 / 100))
    (hs : s ∈ Icc (0 : ℝ) 1) (h : tubeLevel y s ≤ 1 / 2) : tubePoint ε y s ∈ joinedArcs 0 := by
  have h1 : Real.smoothTransition (tubeLevel y s) ≤ 1 / 2 :=
    Real.smoothTransition_half ▸ Real.smoothTransition.monotone h
  have h2 : √(1 - 2 * Real.smoothTransition (tubeLevel y s)) ^ 2 =
      1 - 2 * Real.smoothTransition (tubeLevel y s) := Real.sq_sqrt (by linarith)
  have h3 := Real.smoothTransition.nonneg (tubeLevel y s)
  have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
  set r := √(1 - 2 * Real.smoothTransition (tubeLevel y s))
  refine mem_joinedArcs_zero_iff.2 ⟨⟨mem_closedBall_zero_iff.2 ?_, hs⟩, ?_⟩
  · rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply]
    simp only
    have h4 : (r / (64 * y)) ^ 2 ≤ 1 / 2 := by
      rw [div_pow, div_le_iff₀ (by positivity), h2]
      nlinarith [hy.1]
    nlinarith [hy.1, hy.2]
  · have h4 : 64 * (ε * (r / (64 * y)) * y) = ε * r := by
      field_simp
    simp only
    rw [h4, mul_pow, hε, one_mul, h2]

/-- The curves of these points are connected. -/
theorem isPreconnected_tubePoint (ε y : ℝ) {a b : ℝ} :
    IsPreconnected (tubePoint ε y '' Icc a b) := by
  refine isPreconnected_Icc.image _ (Continuous.continuousOn ?_)
  have h : Continuous fun s => Real.smoothTransition (tubeLevel y s) :=
    Real.smoothTransition.continuous.comp (by unfold tubeLevel; fun_prop)
  exact ((Complex.equivRealProdCLM.symm.continuous.comp ((continuous_const.mul
    ((continuous_const.sub (continuous_const.mul h)).sqrt.div_const _)).prodMk
      continuous_const))).prodMk continuous_id

/-- Every component of the surface reaches the bottom or the top. -/
theorem exists_mem_connectedComponentIn_joinedArcs {w : ℂ} {t : ℝ} (h : (w, t) ∈ joinedArcs 0) :
    ∃ v : ℂ, ∃ s : ℝ, (s = 0 ∨ s = 1) ∧ (v, s) ∈ connectedComponentIn (joinedArcs 0) (w, t) := by
  obtain ⟨hc, hw⟩ := mem_joinedArcs_zero_iff.1 h
  have ht : t ∈ Icc (0 : ℝ) 1 := hc.2
  -- the end that is nearer to `t`
  obtain ⟨a, b, hab, s, hs, hsab, htab, hsub⟩ : ∃ a b : ℝ, Icc a b ⊆ Icc 0 1 ∧ ∃ s,
      (s = 0 ∨ s = 1) ∧ s ∈ Icc a b ∧ t ∈ Icc a b ∧
        ∀ r ∈ Icc a b, tubeLevel w.im r ≤ tubeLevel w.im t := by
    rcases le_total t (1 / 2) with h | h
    · exact ⟨0, t, Icc_subset_Icc_right ht.2, 0, Or.inl rfl, ⟨le_rfl, ht.1⟩, ⟨ht.1, le_rfl⟩,
        fun r hr => by
          unfold tubeLevel
          nlinarith [hr.1, hr.2]⟩
    · exact ⟨t, 1, Icc_subset_Icc_left ht.1, 1, Or.inr rfl, ⟨ht.2, le_rfl⟩, ⟨le_rfl, ht.2⟩,
        fun r hr => by
          unfold tubeLevel
          nlinarith [hr.1, hr.2]⟩
  rcases le_or_gt (tubeLevel w.im t) 0 with h0 | h0
  · refine ⟨w, s, hs, (isPreconnected_singleton.prod isPreconnected_Icc).subset_connectedComponentIn
      (s := {w} ×ˢ Icc a b) ⟨rfl, htab⟩ ?_ ⟨rfl, hsab⟩⟩
    rintro ⟨v, r⟩ ⟨rfl, hr⟩
    rw [mem_joinedArcs_zero_iff, Real.smoothTransition.zero_of_nonpos ((hsub r hr).trans h0)]
    rw [Real.smoothTransition.zero_of_nonpos h0] at hw
    exact ⟨⟨hc.1, hab hr⟩, hw⟩
  · have hy : w.im ∈ Icc (7 / 100 : ℝ) (43 / 100) := by
      unfold tubeLevel at h0
      constructor <;> nlinarith [sq_nonneg (16 * t - 8)]
    have h1 : tubeLevel w.im t ≤ 1 / 2 := by
      by_contra! h2
      have := Real.half_lt_smoothTransition h2
      nlinarith [sq_nonneg (64 * (w.re * w.im))]
    have hy0 : 0 < w.im := lt_of_lt_of_le (by norm_num) hy.1
    obtain ⟨ε, hε, he⟩ : ∃ ε : ℝ, ε ^ 2 = 1 ∧ tubePoint ε w.im t = (w, t) := by
      have h2 : √(1 - 2 * Real.smoothTransition (tubeLevel w.im t)) / (64 * w.im) = |w.re| := by
        rw [← hw, Real.sqrt_sq_eq_abs, abs_mul, abs_mul, abs_of_pos hy0, abs_of_pos (by norm_num)]
        field_simp
      rcases le_total 0 w.re with h | h
      · exact ⟨1, one_pow 2, Prod.ext (Complex.ext (by
          simp only [tubePoint, h2, one_mul, abs_of_nonneg h]) rfl) rfl⟩
      · exact ⟨-1, by norm_num, Prod.ext (Complex.ext (by
          simp only [tubePoint, h2, abs_of_nonpos h, neg_one_mul, neg_neg]) rfl) rfl⟩
    refine ⟨(tubePoint ε w.im s).1, s, hs, ?_⟩
    rw [← he]
    refine (isPreconnected_tubePoint ε w.im).subset_connectedComponentIn
      (mem_image_of_mem _ htab) ?_ (mem_image_of_mem _ hsab)
    rintro _ ⟨r, hr, rfl⟩
    exact tubePoint_mem hε hy (hab hr) ((hsub r hr).trans h1)

/-- The first two sheets are joined. -/
theorem mem_connectedComponentIn_joinedArcs_zero : ((⟨-(1 / 8), 1 / 8⟩ : ℂ), (0 : ℝ)) ∈
    connectedComponentIn (joinedArcs 0) (⟨1 / 8, 1 / 8⟩, 0) := by
  have h1 : √(1 / 2) ^ 2 = (1 / 2 : ℝ) := Real.sq_sqrt (by norm_num)
  have h2 : 0 ≤ √(1 / 2 : ℝ) := Real.sqrt_nonneg _
  set r : ℝ := (8 - √(1 / 2)) / 16 with hr
  have hy : (1 / 8 : ℝ) ∈ Icc (7 / 100 : ℝ) (43 / 100) := by norm_num
  have hs : ∀ s, tubeLevel (1 / 8) s = 1 - (16 * s - 8) ^ 2 := fun s => by
    unfold tubeLevel
    norm_num
  have hr0 : 0 ≤ r ∧ r ≤ 1 := by
    constructor <;> nlinarith
  have hmem : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ s ∈ Icc 0 r, tubePoint ε (1 / 8) s ∈ joinedArcs 0 :=
    fun ε hε s hs' => tubePoint_mem hε hy ⟨hs'.1, hs'.2.trans hr0.2⟩ (by
      rw [hs]
      have h3 : √(1 / 2) ≤ 8 - 16 * s := by linarith [hs'.2]
      nlinarith)
  have hmid : tubePoint (-1) (1 / 8) r = tubePoint 1 (1 / 8) r := by
    have h3 : tubeLevel (1 / 8) r = 1 / 2 := by
      rw [hs, hr]
      nlinarith
    have h4 : (1 : ℝ) - 2 * (1 / 2) = 0 := by norm_num
    simp only [tubePoint, h3, Real.smoothTransition_half, h4, Real.sqrt_zero, zero_div, mul_zero]
  have hx : Real.smoothTransition (tubeLevel (1 / 8) 0) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by rw [hs]; norm_num)
  have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr0.1⟩
  have h5 : r ∈ Icc 0 r := ⟨hr0.1, le_rfl⟩
  have h3 : ∀ ε : ℝ, tubePoint ε (1 / 8) 0 = (⟨ε * (1 / 8), 1 / 8⟩, 0) := fun ε => by
    simp only [tubePoint, hx]
    norm_num
  have hc := IsPreconnected.union (tubePoint 1 (1 / 8) r) (mem_image_of_mem _ h5)
    (hmid ▸ mem_image_of_mem (tubePoint (-1) (1 / 8)) h5) (isPreconnected_tubePoint 1 (1 / 8))
    (isPreconnected_tubePoint (-1) (1 / 8))
  have h4 := hc.subset_connectedComponentIn (F := joinedArcs 0) (Or.inl (mem_image_of_mem _ h0))
    (union_subset (image_subset_iff.2 fun s hs => hmem 1 (one_pow 2) s hs)
      (image_subset_iff.2 fun s hs => hmem (-1) (by norm_num) s hs))
    (Or.inr (mem_image_of_mem _ h0))
  rwa [h3, h3, one_mul, neg_one_mul] at h4

/-- The surface meets the planes `x = 0` and `y = 0` in the tube only. -/
theorem im_pos_of_mem_joinedArcs {k : ℕ} {q : ℂ × ℝ} (hq : q ∈ joinedArcs k)
    (h0 : q.1.re * q.1.im = 0) : 0 < ((-Complex.I) ^ k * q.1).im := by
  have h1 := Real.smoothTransition_eq_half_iff.1 (by have := hq.2; rw [h0] at this; linarith :
    Real.smoothTransition (2 - (8 * ((-Complex.I) ^ k * q.1).im - 2) ^ 2 - (16 * q.2 - 8) ^ 2) =
      1 / 2)
  nlinarith [sq_nonneg (16 * q.2 - 8)]

/-- The other surfaces do not join the first two sheets. -/
theorem notMem_connectedComponentIn_joinedArcs {k : ℕ} (hk : k = 1 ∨ k = 2 ∨ k = 3) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (h : ((⟨x, y⟩ : ℂ), (0 : ℝ)) ∈ joinedArcs k) :
    ((⟨-x, y⟩ : ℂ), (0 : ℝ)) ∉ connectedComponentIn (joinedArcs k) (⟨x, y⟩, 0) := by
  have hre : Continuous fun q : ℂ × ℝ => q.1.re := Complex.continuous_re.comp continuous_fst
  have him : Continuous fun q : ℂ × ℝ => q.1.im := Complex.continuous_im.comp continuous_fst
  -- two open sets that separate the two points
  obtain ⟨U, V, hU, hV, hxU, hxV, hsub, hUV⟩ : ∃ U V : Set (ℂ × ℝ), IsOpen U ∧ IsOpen V ∧
      ((⟨x, y⟩ : ℂ), (0 : ℝ)) ∈ U ∧ ((⟨-x, y⟩ : ℂ), (0 : ℝ)) ∈ V ∧ joinedArcs k ⊆ U ∪ V ∧
        Disjoint U V := by
    rcases hk with rfl | rfl | rfl
    · refine ⟨{q | 0 < q.1.re}, {q | q.1.re < 0}, isOpen_lt continuous_const hre,
        isOpen_lt hre continuous_const, hx, neg_lt_zero.2 hx, fun q hq => ?_,
        disjoint_left.2 fun q (h : 0 < q.1.re) (h' : q.1.re < 0) => lt_asymm h h'⟩
      rcases lt_trichotomy 0 q.1.re with h | h | h
      · exact Or.inl h
      · have := im_pos_of_mem_joinedArcs hq (by rw [← h, zero_mul])
        simp [← h] at this
      · exact Or.inr h
    · refine ⟨{q | 0 < q.1.re} ∩ {q | 0 < q.1.im}, {q | q.1.re < 0} ∪ {q | q.1.im < 0},
        (isOpen_lt continuous_const hre).inter (isOpen_lt continuous_const him),
        (isOpen_lt hre continuous_const).union (isOpen_lt him continuous_const), ⟨hx, hy⟩,
        Or.inl (neg_lt_zero.2 hx), fun q hq => ?_, disjoint_left.2
          fun q (h : 0 < q.1.re ∧ 0 < q.1.im) (h' : q.1.re < 0 ∨ q.1.im < 0) =>
            h'.elim (lt_asymm h.1) (lt_asymm h.2)⟩
      by_cases h : q.1.re * q.1.im = 0
      · have := im_pos_of_mem_joinedArcs hq h
        exact Or.inr (Or.inr (by simpa [pow_two] using this))
      · rcases lt_or_gt_of_ne (left_ne_zero_of_mul h) with h1 | h1
        · exact Or.inr (Or.inl h1)
        · rcases lt_or_gt_of_ne (right_ne_zero_of_mul h) with h2 | h2
          · exact Or.inr (Or.inr h2)
          · exact Or.inl ⟨h1, h2⟩
    · refine ⟨{q | 0 < q.1.re}, {q | q.1.re < 0}, isOpen_lt continuous_const hre,
        isOpen_lt hre continuous_const, hx, neg_lt_zero.2 hx, fun q hq => ?_,
        disjoint_left.2 fun q (h : 0 < q.1.re) (h' : q.1.re < 0) => lt_asymm h h'⟩
      rcases lt_trichotomy 0 q.1.re with h | h | h
      · exact Or.inl h
      · have := im_pos_of_mem_joinedArcs hq (by rw [← h, zero_mul])
        simp [pow_succ, ← h] at this
      · exact Or.inr h
  intro hmem
  obtain ⟨q, hq, hqU, hqV⟩ := isPreconnected_connectedComponentIn (F := joinedArcs k)
    (x := ((⟨x, y⟩ : ℂ), (0 : ℝ))) U V hU hV ((connectedComponentIn_subset _ _).trans hsub)
    ⟨_, mem_connectedComponentIn h, hxU⟩ ⟨_, hmem, hxV⟩
  exact disjoint_left.1 hUV hqU hqV

end RefinedNotions.EmbeddedLocal
