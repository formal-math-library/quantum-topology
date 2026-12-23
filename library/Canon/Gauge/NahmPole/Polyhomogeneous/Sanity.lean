/-
Tests for polyhomogeneity at the boundary.
-/
import Canon.Gauge.NahmPole.Polyhomogeneous
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Tests for polyhomogeneity

On the half space `y ≥ 0`:

* finite sums of terms `y^γ (log y)^p c(x)` are polyhomogeneous, so `√y`, `√y log y sin x⁰`,
  `cos (log y)` (the exponent `i`) and polynomials in `y` with smooth coefficients are;
* a polyhomogeneous function is conormal of some order, so a function that vanishes to infinite
  order with badly growing `x`-derivatives, and `sin (x⁰ / y)`, are none;
* functions smooth up to `y = 0` are, by the Taylor formula in `y`;
* `1 / log y`, conormal of order zero, is none: it has no expansion;
* a function with a kink in the interior is none, and no function is on the boundary plane alone.
-/

noncomputable section

namespace KapustinWitten.PolyhomogeneousSanity

open Set Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The half space. -/
def half : Set Coord := {z | 0 ≤ z 3}

/-- Its interior. -/
def pos : Set Coord := {z | 0 < z 3}

/-- The interior is open. -/
theorem isOpen_pos : IsOpen pos := isOpen_lt continuous_const (continuous_apply 3)

/-- Functions equal in the interior have equal iterated derivatives there. -/
theorem conormalDeriv_congr {f g : Coord → E} (h : EqOn f g pos) :
    ∀ l, EqOn (conormalDeriv l f) (conormalDeriv l g) pos
  | [] => h
  | μ :: l => fun z hz => by
    show _ • _ = _ • _
    rw [((conormalDeriv_congr h l).eventuallyEq_of_mem (isOpen_pos.mem_nhds hz)).fderiv_eq]

/-- The coefficient of `a` in a term. -/
def kerCos (q : ℂ × ℕ) (y : ℝ) : ℝ :=
  y ^ q.1.re * Real.log y ^ q.2 * Real.cos (q.1.im * Real.log y)

/-- The coefficient of `b` in a term. -/
def kerSin (q : ℂ × ℕ) (y : ℝ) : ℝ :=
  -(y ^ q.1.re * Real.log y ^ q.2 * Real.sin (q.1.im * Real.log y))

/-- A term by its two coefficients. -/
theorem expansionTerm_eq (q : ℂ × ℕ) (c : (Fin 3 → ℝ) → E × E) (z : Coord) :
    expansionTerm q c z =
      kerCos q (z 3) • (c (Fin.init z)).1 + kerSin q (z 3) • (c (Fin.init z)).2 := by
  simp [expansionTerm, kerCos, kerSin, smul_smul, sub_eq_add_neg]

/-- `y` times the derivatives of the two coefficients. -/
theorem hasDerivAt_ker (q : ℂ × ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (kerCos q) ((q.1.re * kerCos q y + q.1.im * kerSin q y +
        q.2 * kerCos (q.1, q.2 - 1) y) / y) y ∧
      HasDerivAt (kerSin q) ((q.1.re * kerSin q y - q.1.im * kerCos q y +
        q.2 * kerSin (q.1, q.2 - 1) y) / y) y := by
  have hr := (Real.hasDerivAt_rpow_const (p := q.1.re) (Or.inl hy.ne'))
  have hl := Real.hasDerivAt_log hy.ne'
  have ha := hl.const_mul q.1.im
  have hp : y ^ (q.1.re - 1) = y ^ q.1.re / y := Real.rpow_sub_one hy.ne' _
  refine ⟨((hr.mul (hl.pow q.2)).mul ha.cos).congr_deriv ?_,
    (((hr.mul (hl.pow q.2)).mul ha.sin).neg).congr_deriv ?_⟩ <;>
    simp only [kerCos, kerSin, Pi.mul_apply, Pi.pow_apply, hp] <;> field_simp <;> ring

/-- The product of an exponent with a coefficient. -/
def mulExponent (γ : ℂ) (v : E × E) : E × E :=
  (γ.re • v.1 - γ.im • v.2, γ.im • v.1 + γ.re • v.2)

/-- The first tangential derivative of a coefficient. -/
def coeffDeriv (a : Fin 3) (c : (Fin 3 → ℝ) → E × E) (x : Fin 3 → ℝ) : E × E :=
  fderiv ℝ c x (Pi.single a 1)

/-- The edge derivative of one term along `∂ₓ` is a term, along `y ∂_y` a sum of two. -/
theorem deriv_term (q : ℂ × ℕ) {c : (Fin 3 → ℝ) → E × E} (hc : Differentiable ℝ c) {z : Coord}
    (hz : 0 < z 3) :
    DifferentiableAt ℝ (expansionTerm q c) z ∧
      (∀ a : Fin 3, fderiv ℝ (expansionTerm q c) z (Pi.single a.castSucc 1) =
        expansionTerm q (coeffDeriv a c) z) ∧
      z 3 • fderiv ℝ (expansionTerm q c) z (Pi.single 3 1) =
        expansionTerm q (fun x => mulExponent q.1 (c x)) z +
          expansionTerm (q.1, q.2 - 1) (fun x => (q.2 : ℝ) • c x) z := by
  obtain ⟨h1, h2⟩ := hasDerivAt_ker q hz
  let J : Coord →L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj a.castSucc
  have hJ : ∀ w, J w = Fin.init w := fun w => rfl
  have hc' : HasFDerivAt (fun w : Coord => c (Fin.init w)) ((fderiv ℝ c (Fin.init z)).comp J) z :=
    (hc (Fin.init z)).hasFDerivAt.comp z J.hasFDerivAt
  have h3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z
  have hF := ((h1.comp_hasFDerivAt z h3).smul hc'.fst).add ((h2.comp_hasFDerivAt z h3).smul hc'.snd)
  have he : expansionTerm q c =
      fun w : Coord => kerCos q (w 3) • (c (Fin.init w)).1 + kerSin q (w 3) • (c (Fin.init w)).2 :=
    funext (expansionTerm_eq q c)
  have hFd := hF.congr_of_eventuallyEq (Eventually.of_forall fun w => congrFun he w)
  refine ⟨hFd.differentiableAt, fun a => ?_, ?_⟩
  · have hJa : J (Pi.single a.castSucc 1) = Pi.single a 1 := by
      funext b; simp [J, Pi.single_apply]
    have h3a : (Pi.single a.castSucc 1 : Coord) 3 = 0 :=
      Pi.single_eq_of_ne (show (3 : Fin 4) ≠ a.castSucc from (Fin.castSucc_lt_last a).ne') _
    rw [hFd.fderiv, expansionTerm_eq]
    simp [hJa, h3a, coeffDeriv]
  · have hJ3 : J (Pi.single 3 1) = 0 := by
      funext b
      exact Pi.single_eq_of_ne (show b.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last b).ne) _
    rw [hFd.fderiv, expansionTerm_eq, expansionTerm_eq]
    simp [hJ3, mulExponent, kerCos, kerSin, smul_smul]
    match_scalars <;> field_simp
    all_goals ring

/-- A function is a finite sum of terms from the given exponents, with smaller powers of `log`
allowed. -/
def IsTermSum (s : Finset (ℂ × ℕ)) (f : Coord → E) : Prop :=
  ∃ (n : ℕ) (q : Fin n → ℂ × ℕ) (c : Fin n → (Fin 3 → ℝ) → E × E),
    (∀ i, ∃ r ∈ s, (q i).1 = r.1 ∧ (q i).2 ≤ r.2) ∧ (∀ i, ContDiff ℝ ∞ (c i)) ∧
      ∀ z ∈ pos, f z = ∑ i, expansionTerm (q i) (c i) z

/-- The edge derivatives of a finite sum of terms are such sums, and it is differentiable. -/
theorem IsTermSum.deriv {s : Finset (ℂ × ℕ)} {f : Coord → E} (h : IsTermSum s f) (μ : Fin 4) :
    (∀ z ∈ pos, DifferentiableAt ℝ f z) ∧
      IsTermSum s fun z => (if μ = 3 then z 3 else 1) • fderiv ℝ f z (Pi.single μ 1) := by
  obtain ⟨n, q, c, hq, hc, hf⟩ := h
  have hev : ∀ z ∈ pos, f =ᶠ[𝓝 z] fun w => ∑ i, expansionTerm (q i) (c i) w := fun z hz =>
    eventually_of_mem (isOpen_pos.mem_nhds hz) hf
  have hd := fun i z (hz : z ∈ pos) => deriv_term (q i) ((hc i).differentiable (by simp)) hz
  refine ⟨fun z hz => (DifferentiableAt.fun_sum fun i _ => (hd i z hz).1).congr_of_eventuallyEq
    (hev z hz), ?_⟩
  have hF : ∀ z ∈ pos, ∀ v, fderiv ℝ f z v =
      ∑ i, fderiv ℝ (expansionTerm (q i) (c i)) z v := fun z hz v => by
    rw [(hev z hz).fderiv_eq, fderiv_fun_sum fun i _ => (hd i z hz).1, _root_.sum_apply]
  induction μ using Fin.lastCases with
  | cast a =>
    refine ⟨n, q, fun i => coeffDeriv a (c i), hq, fun i => ?_, fun z hz => ?_⟩
    · exact ((hc i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    · simp only [if_neg (show a.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last a).ne), one_smul,
        hF z hz]
      exact Finset.sum_congr rfl fun i _ => (hd i z hz).2.1 a
  | last =>
    refine ⟨n + n, Fin.append q fun i => ((q i).1, (q i).2 - 1),
      Fin.append (fun i x => mulExponent (q i).1 (c i x)) fun i x => ((q i).2 : ℝ) • c i x,
      fun i => ?_, fun i => ?_, fun z hz => ?_⟩
    · induction i using Fin.addCases with
      | left i => simpa using hq i
      | right i =>
        obtain ⟨r, hr, h1, h2⟩ := hq i
        refine ⟨r, hr, ?_, ?_⟩ <;> simp only [Fin.append_right]
        exacts [h1, by omega]
    · induction i using Fin.addCases with
      | left i =>
        simp only [Fin.append_left, mulExponent]
        exact (((hc i).fst.const_smul _).sub ((hc i).snd.const_smul _)).prodMk
          (((hc i).fst.const_smul _).add ((hc i).snd.const_smul _))
      | right i => simp only [Fin.append_right]; exact (hc i).const_smul _
    · simp only [if_pos (show Fin.last 3 = (3 : Fin 4) from rfl)]
      rw [hF z hz, Finset.smul_sum, Fin.sum_univ_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Fin.append_left, Fin.append_right]; exact (hd i z hz).2.2

/-- So are all iterated ones. -/
theorem IsTermSum.conormalDeriv {s : Finset (ℂ × ℕ)} {f : Coord → E} (h : IsTermSum s f) :
    ∀ l, IsTermSum s (KapustinWitten.conormalDeriv l f)
  | [] => h
  | μ :: l => ((IsTermSum.conormalDeriv h l).deriv μ).2

/-- A finite sum over a set of exponents is such a sum. -/
theorem isTermSum_sum {s : Finset (ℂ × ℕ)} {c : ℂ × ℕ → (Fin 3 → ℝ) → E × E}
    (hc : ∀ q ∈ s, ContDiff ℝ ∞ (c q)) {f : Coord → E}
    (hf : ∀ z ∈ pos, f z = ∑ q ∈ s, expansionTerm q (c q) z) : IsTermSum s f := by
  refine ⟨s.card, fun i => (s.equivFin.symm i).1, fun i => c (s.equivFin.symm i).1,
    fun i => ⟨_, (s.equivFin.symm i).2, rfl, le_rfl⟩, fun i => hc _ (s.equivFin.symm i).2,
    fun z hz => ?_⟩
  rw [hf z hz, ← Finset.sum_coe_sort]
  exact (Fintype.sum_equiv s.equivFin.symm _ _ fun i => rfl).symm

/-- `y^r (log y)^p` tends to zero at `0` for `r > 0`. -/
theorem tendsto_rpow_mul_log_pow {r : ℝ} (hr : 0 < r) (p : ℕ) :
    Tendsto (fun y : ℝ => y ^ r * Real.log y ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hr' : 0 < r / (p + 1) := div_pos hr (by positivity)
  have h1 : Tendsto (fun y : ℝ => y ^ (r / (p + 1))) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const (0 : ℝ) _ (Or.inr hr'.le)).tendsto
    rw [Real.zero_rpow hr'.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := h1.mul ((tendsto_log_mul_rpow_nhdsGT_zero hr').pow p)
  rw [zero_mul] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [mul_pow, ← Real.rpow_natCast (y ^ (r / (p + 1))) p, ← Real.rpow_mul hy.le]
  calc y ^ (r / (p + 1)) * (Real.log y ^ p * y ^ (r / (p + 1) * p))
      = y ^ (r / (p + 1)) * y ^ (r / (p + 1) * p) * Real.log y ^ p := by ring
    _ = y ^ r * Real.log y ^ p := by
      rw [← Real.rpow_add hy]
      congr 2
      field_simp
      ring

/-- The height tends to zero from above at a boundary point. -/
theorem tendsto_height {z₀ : Coord} (h : z₀ 3 = 0) :
    Tendsto (fun z : Coord => z 3) (𝓝[pos] z₀) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨h ▸ (continuous_apply 3).continuousAt.mono_left nhdsWithin_le_nhds,
    self_mem_nhdsWithin⟩

/-- A finite sum of terms with exponents above `M` is `O(y^M)` at every boundary point. -/
theorem IsTermSum.bound {s : Finset (ℂ × ℕ)} {f : Coord → E} (h : IsTermSum s f) {M : ℝ}
    (hM : ∀ q ∈ s, M < q.1.re) {z₀ : Coord} (h0 : z₀ 3 = 0) :
    ∃ C, ∀ᶠ z in 𝓝[pos] z₀, ‖f z‖ ≤ C * z 3 ^ M := by
  obtain ⟨n, q, c, hq, hc, hf⟩ := h
  let B : Fin n → ℝ := fun i => ‖(c i (Fin.init z₀)).1‖ + ‖(c i (Fin.init z₀)).2‖ + 1
  refine ⟨∑ i, B i, ?_⟩
  have hev : ∀ i, ∀ᶠ z in 𝓝[pos] z₀, ‖expansionTerm (q i) (c i) z‖ ≤ B i * z 3 ^ M := by
    intro i
    obtain ⟨r, hr, h1, -⟩ := hq i
    have hlt : 0 < (q i).1.re - M := by rw [h1]; linarith [hM r hr]
    have ht := (tendsto_rpow_mul_log_pow hlt (q i).2).comp (tendsto_height h0)
    have hsmall : ∀ᶠ z in 𝓝[pos] z₀,
        |z 3 ^ ((q i).1.re - M) * Real.log (z 3) ^ (q i).2| ≤ 1 := by
      filter_upwards [ht (Metric.closedBall_mem_nhds 0 one_pos)] with z hz
      simpa [Real.dist_eq] using hz
    have hcont : Continuous fun z : Coord =>
        ‖(c i (Fin.init z)).1‖ + ‖(c i (Fin.init z)).2‖ := by
      have hi : Continuous fun z : Coord => c i (Fin.init z) :=
        (hc i).continuous.comp (continuous_pi fun a => continuous_apply _)
      exact hi.fst.norm.add hi.snd.norm
    have hbd : ∀ᶠ z in 𝓝[pos] z₀, ‖(c i (Fin.init z)).1‖ + ‖(c i (Fin.init z)).2‖ ≤ B i :=
      nhdsWithin_le_nhds ((hcont.tendsto z₀).eventually
        (eventually_le_nhds (lt_add_one _)))
    filter_upwards [hsmall, hbd, self_mem_nhdsWithin] with z h1 h2 (hy : 0 < z 3)
    have hsplit : z 3 ^ (q i).1.re * Real.log (z 3) ^ (q i).2 =
        z 3 ^ ((q i).1.re - M) * Real.log (z 3) ^ (q i).2 * z 3 ^ M := by
      rw [mul_right_comm, ← Real.rpow_add hy, sub_add_cancel]
    rw [expansionTerm, norm_smul, hsplit, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hy M)]
    calc _ ≤ 1 * z 3 ^ M * (‖(c i (Fin.init z)).1‖ + ‖(c i (Fin.init z)).2‖) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy.le _)) ?_
            (norm_nonneg _) (by positivity)
          refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul]
          · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
          · exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
      _ ≤ B i * z 3 ^ M := by
          rw [one_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  filter_upwards [eventually_all.2 hev, self_mem_nhdsWithin] with z hz (hy : 0 < z 3)
  rw [hf z hy, Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hz i)

/-- The half space is relatively open in itself. -/
theorem half_eq : ∃ U : Set Coord, IsOpen U ∧ half = U ∩ {z | 0 ≤ z 3} :=
  ⟨univ, isOpen_univ, by simp [half]⟩

/-- The interior part of the half space. -/
theorem half_inter_pos : half ∩ {z | 0 < z 3} = pos := by
  ext z; exact ⟨fun h => h.2, fun h => ⟨le_of_lt (show 0 < z 3 from h), h⟩⟩

/-- **Finite expansions are polyhomogeneous.** -/
theorem isPolyhomogeneousOn_sum {s : Finset (ℂ × ℕ)} {c : ℂ × ℕ → (Fin 3 → ℝ) → E × E}
    (hc : ∀ q ∈ s, ContDiff ℝ ∞ (c q)) {f : Coord → E}
    (hf : ∀ z : Coord, 0 < z 3 → f z = ∑ q ∈ s, expansionTerm q (c q) z) :
    IsPolyhomogeneousOn half f := by
  have hsum : IsTermSum s f := isTermSum_sum hc hf
  refine ⟨half_eq, ?_, ↑s, c, fun M => s.finite_toSet.subset fun q hq => hq.1,
    fun q hq => (hc q hq).contDiffOn, fun M l z₀ _ h0 => ?_⟩
  · rw [half_inter_pos]
    refine ContDiffOn.congr (ContDiffOn.sum (s := s) fun q hq => ?_) hf
    have hy : ContDiffOn ℝ ∞ (fun z : Coord => z 3) pos := (contDiff_apply ℝ ℝ 3).contDiffOn
    have hne : ∀ z ∈ pos, z 3 ≠ 0 := fun z hz => (show 0 < z 3 from hz).ne'
    have hL := hy.log hne
    have hi : ContDiff ℝ ∞ fun z : Coord => c q (Fin.init z) :=
      (hc q hq).comp (contDiff_pi.2 fun a => contDiff_apply ℝ ℝ _)
    exact ((hy.rpow_const_of_ne hne).mul (hL.pow q.2)).smul
      (((contDiffOn_const.mul hL).cos.smul hi.fst.contDiffOn).sub
        ((contDiffOn_const.mul hL).sin.smul hi.snd.contDiffOn))
  · rw [half_inter_pos]
    have hset : {q ∈ (↑s : Set (ℂ × ℕ)) | q.1.re ≤ M} =
        ↑(s.filter fun q => q.1.re ≤ M) := by ext q; simp
    have hrest : IsTermSum (s.filter fun q => ¬ q.1.re ≤ M)
        (fun w => f w - ∑ᶠ q ∈ {q ∈ (↑s : Set (ℂ × ℕ)) | q.1.re ≤ M}, expansionTerm q (c q) w) := by
      refine isTermSum_sum (c := c) (fun q hq => hc q (Finset.mem_filter.1 hq).1) fun z hz => ?_
      rw [hset, finsum_mem_coe_finset, hf z hz,
        ← Finset.sum_filter_add_sum_filter_not s (fun q => q.1.re ≤ M), add_sub_cancel_left]
    exact (hrest.conormalDeriv l).bound (fun q hq => not_le.1 (Finset.mem_filter.1 hq).2) h0

/-- `√y` is polyhomogeneous. -/
theorem isPolyhomogeneousOn_sqrt :
    IsPolyhomogeneousOn half fun z => z 3 ^ (1 / 2 : ℝ) :=
  isPolyhomogeneousOn_sum (s := ({(((1 / 2 : ℝ) : ℂ), 0)} : Finset (ℂ × ℕ)))
    (c := fun _ _ => (1, 0))
    (fun _ _ => contDiff_const) fun z _ => by simp [expansionTerm]

/-- `√y log y sin x⁰`, with a power of the logarithm and a varying coefficient, is. -/
theorem isPolyhomogeneousOn_sqrt_log :
    IsPolyhomogeneousOn half fun z => z 3 ^ (1 / 2 : ℝ) * Real.log (z 3) * Real.sin (z 0) :=
  isPolyhomogeneousOn_sum (s := ({(((1 / 2 : ℝ) : ℂ), 1)} : Finset (ℂ × ℕ)))
    (c := fun _ x => (Real.sin (x 0), 0))
    (fun _ _ => (contDiff_apply ℝ ℝ (0 : Fin 3)).sin.prodMk contDiff_const) fun z _ => by
      simp [expansionTerm, Fin.init]

/-- `cos (log y)`, the real part of `y^i`, is. -/
theorem isPolyhomogeneousOn_oscillating :
    IsPolyhomogeneousOn half fun z => Real.cos (Real.log (z 3)) :=
  isPolyhomogeneousOn_sum (s := {(Complex.I, 0)}) (c := fun _ _ => (1, 0))
    (fun _ _ => contDiff_const) fun z _ => by simp [expansionTerm]

/-- Polynomials in `y` with smooth coefficients, which are smooth up to `y = 0`, are, with
non-negative integer exponents and no logarithms. -/
theorem isPolyhomogeneousOn_polynomial {n : ℕ} {b : ℕ → (Fin 3 → ℝ) → E}
    (hb : ∀ k, ContDiff ℝ ∞ (b k)) :
    IsPolyhomogeneousOn half fun z => ∑ k ∈ Finset.range n, z 3 ^ k • b k (Fin.init z) := by
  have hinj : InjOn (fun k : ℕ => ((k : ℂ), (0 : ℕ))) (Finset.range n) := fun a _ b _ h => by
    simpa using h
  refine isPolyhomogeneousOn_sum (s := (Finset.range n).image fun k : ℕ => ((k : ℂ), (0 : ℕ)))
    (c := fun q x => (b ⌊q.1.re⌋₊ x, 0)) (fun q _ => (hb _).prodMk contDiff_const) fun z _ => ?_
  rw [Finset.sum_image hinj]
  simp [expansionTerm]

/-- Smooth functions that vanish at `y = 0` to the order `N`. -/
def IsFlatOfOrder : ℕ → (Coord → E) → Prop
  | 0, h => ContDiff ℝ ∞ h
  | N + 1, h => ContDiff ℝ ∞ h ∧ (∀ z : Coord, z 3 = 0 → h z = 0) ∧
      IsFlatOfOrder N fun z => fderiv ℝ h z (Pi.single 3 1)

/-- They are smooth. -/
theorem IsFlatOfOrder.contDiff : ∀ {N : ℕ} {h : Coord → E}, IsFlatOfOrder N h → ContDiff ℝ ∞ h
  | 0, _, hh => hh
  | _ + 1, _, hh => hh.1

/-- A partial derivative of a smooth function is smooth. -/
theorem contDiff_partial {h : Coord → E} (hh : ContDiff ℝ ∞ h) (v : Coord) :
    ContDiff ℝ ∞ fun z => fderiv ℝ h z v :=
  (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- The order may be lowered by one. -/
theorem IsFlatOfOrder.pred : ∀ {N : ℕ} {h : Coord → E}, IsFlatOfOrder (N + 1) h → IsFlatOfOrder N h
  | 0, _, hh => hh.1
  | _ + 1, _, hh => ⟨hh.1, hh.2.1, hh.2.2.pred⟩

/-- Sums keep the order. -/
theorem IsFlatOfOrder.add : ∀ {N : ℕ} {g h : Coord → E}, IsFlatOfOrder N g → IsFlatOfOrder N h →
    IsFlatOfOrder N fun z => g z + h z
  | 0, _, _, hg, hh => ContDiff.add hg hh
  | N + 1, g, h, ⟨hg, hg0, hg1⟩, ⟨hh, hh0, hh1⟩ => by
    refine ⟨hg.add hh, fun z hz => by simp [hg0 z hz, hh0 z hz], ?_⟩
    convert hg1.add hh1 using 2 with z
    rw [fderiv_fun_add (hg.differentiable (by simp) z) (hh.differentiable (by simp) z)]
    rfl

/-- Both kinds of conormal derivative keep the order. -/
theorem IsFlatOfOrder.step : ∀ {N : ℕ} {h : Coord → E}, IsFlatOfOrder N h → ∀ μ : Fin 4,
    IsFlatOfOrder N fun z => (if μ = 3 then z 3 else 1) • fderiv ℝ h z (Pi.single μ 1)
  | 0, h, hh, μ => by
    show ContDiff ℝ ∞ _
    refine ContDiff.smul ?_ (contDiff_partial hh _)
    split_ifs
    exacts [contDiff_apply ℝ ℝ 3, contDiff_const]
  | N + 1, h, ⟨hh, h0, h1⟩, μ => by
    set D : Coord → E := fun z => fderiv ℝ h z (Pi.single 3 1)
    have hsymm : ∀ z, fderiv ℝ (fun w => fderiv ℝ h w (Pi.single μ 1)) z (Pi.single 3 1) =
        fderiv ℝ D z (Pi.single μ 1) := fun z => by
      have hd : DifferentiableAt ℝ (fderiv ℝ h) z :=
        (hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z
      simp only [D]
      rw [fderiv_clm_apply hd (differentiableAt_const _),
        fderiv_clm_apply hd (differentiableAt_const _)]
      simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add]
      exact ((ContDiff.contDiffAt (x := z) hh).isSymmSndFDerivAt
        (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)) _ _
    by_cases hμ : μ = 3
    · subst hμ
      refine ⟨(IsFlatOfOrder.step (N := 0) hh 3), fun z hz => by simp [hz], ?_⟩
      convert h1.add (h1.step 3) using 2 with z
      have h3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z
      simp only [if_true]
      rw [(h3.fun_smul ((contDiff_partial hh _).differentiable (by simp) z).hasFDerivAt).fderiv]
      simp [D, add_comm]
    · refine ⟨(IsFlatOfOrder.step (N := 0) hh μ), fun z hz => ?_, ?_⟩
      · have hline : HasDerivAt (fun t : ℝ => z + t • (Pi.single μ 1 : Coord))
          (Pi.single μ 1) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ 1 : Coord)).const_add z
        have hd := (hh.differentiable (by simp) z).hasFDerivAt
        have hc := hd.comp_hasDerivAt_of_eq 0 hline (by simp)
        have hzero : (h ∘ fun t : ℝ => z + t • (Pi.single μ 1 : Coord)) = fun _ => 0 :=
          funext fun t => h0 _ (by simp [hz, Ne.symm hμ])
        rw [hzero] at hc
        simp [hμ, hc.unique (hasDerivAt_const 0 (0 : E))]
      · convert h1.step μ using 2 with z
        simp only [hμ, if_false, one_smul]
        exact hsymm z

/-- Near a boundary point a function flat of order `N` is `O(y^N)`. -/
theorem IsFlatOfOrder.bound : ∀ {N : ℕ} {h : Coord → E}, IsFlatOfOrder N h → ∀ z₀ : Coord,
    z₀ 3 = 0 → ∃ C δ, 0 < δ ∧ ∀ z : Coord, dist z z₀ < δ → 0 ≤ z 3 → ‖h z‖ ≤ C * z 3 ^ N
  | 0, h, hh, z₀, _ => by
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1
      ((hh.continuous.norm.tendsto z₀).eventually (eventually_le_nhds (lt_add_one _)))
    exact ⟨‖h z₀‖ + 1, δ, hδ, fun z hz _ => by simpa using hb hz⟩
  | N + 1, h, ⟨hh, h0, h1⟩, z₀, hz₀ => by
    obtain ⟨C, δ, hδ, hb⟩ := h1.bound z₀ hz₀
    refine ⟨max C 0, δ, hδ, fun z hz hy => ?_⟩
    have hderiv : ∀ t ∈ Icc (0 : ℝ) (z 3), HasDerivWithinAt (fun t => h (Function.update z 3 t))
        (fderiv ℝ h (Function.update z 3 t) (Pi.single 3 1)) (Icc (0 : ℝ) (z 3)) t := fun t _ =>
      ((hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_update z 3 t)).hasDerivWithinAt
    have hbound : ∀ t ∈ Ico (0 : ℝ) (z 3),
        ‖fderiv ℝ h (Function.update z 3 t) (Pi.single 3 1)‖ ≤ max C 0 * z 3 ^ N := fun t ht => by
      have hdist : dist (Function.update z 3 t) z₀ < δ := by
        refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).2 fun μ => ?_) hz
        refine le_trans ?_ (dist_le_pi_dist z z₀ μ)
        by_cases hμ : μ = 3
        · subst hμ
          simp [hz₀, abs_of_nonneg ht.1, abs_of_nonneg hy, ht.2.le]
        · simp [hμ]
      refine (hb _ hdist (by simpa using ht.1)).trans ?_
      simp only [Function.update_self]
      exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ ht.1 ht.2.le N) (pow_nonneg ht.1 N)
        (le_max_right _ _)
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (z 3) ⟨hy, le_rfl⟩
    rw [h0 (Function.update z 3 0) (by simp), sub_zero, Function.update_eq_self] at hmvt
    refine hmvt.trans_eq ?_
    ring

/-- The Taylor polynomial in `y` of order `N` of a smooth function. -/
def normalTaylor : ℕ → (Coord → E) → Coord → E
  | N, f, z => ∑ k ∈ Finset.range N, ((z 3) ^ k / k.factorial) •
      ((fun (g : Coord → E) w => fderiv ℝ g w (Pi.single 3 1))^[k] f) (Function.update z 3 0)

/-- Its error is flat of order `N`. -/
theorem isFlatOfOrder_sub_normalTaylor : ∀ (N : ℕ) {f : Coord → E}, ContDiff ℝ ∞ f →
    IsFlatOfOrder N fun z => f z - normalTaylor N f z := by
  have hsm : ∀ (k : ℕ) {f : Coord → E}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ ((fun (g : Coord → E) w => fderiv ℝ g w (Pi.single 3 1))^[k] f) := by
    intro k
    induction k with
    | zero => exact fun h => h
    | succ k ih =>
      intro f hf
      rw [Function.iterate_succ_apply]
      exact ih (contDiff_partial hf _)
  have hbase : ContDiff ℝ ∞ fun z : Coord => Function.update z 3 (0 : ℝ) := by
    refine contDiff_pi.2 fun μ => ?_
    by_cases hμ : μ = 3
    · subst hμ; simpa using contDiff_const
    · simpa [hμ] using contDiff_apply ℝ ℝ μ
  have hcd : ∀ (N : ℕ) {f : Coord → E}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun z => f z - normalTaylor N f z := fun N f hf =>
    hf.sub (ContDiff.sum fun k _ => (((contDiff_apply ℝ ℝ 3).pow k).div_const _).smul
      ((hsm k hf).comp hbase))
  intro N
  induction N with
  | zero => intro f hf; exact hcd 0 hf
  | succ N ih =>
    intro f hf
    refine ⟨hcd (N + 1) hf, fun z hz => ?_, ?_⟩
    · have hup : Function.update z 3 0 = z := by rw [← hz, Function.update_eq_self]
      simp [normalTaylor, Finset.sum_range_succ', hz, hup]
    · convert ih (contDiff_partial hf (Pi.single 3 1)) using 2 with z
      have hterm : ∀ k : ℕ, HasFDerivAt
          (fun w : Coord => (w 3 ^ k / k.factorial) •
            ((fun (g : Coord → E) w => fderiv ℝ g w (Pi.single 3 1))^[k] f) (Function.update w 3 0))
          (fderiv ℝ (fun w : Coord => (w 3 ^ k / k.factorial) •
            ((fun (g : Coord → E) w => fderiv ℝ g w (Pi.single 3 1))^[k] f) (Function.update w 3 0))
            z) z := fun k => ((((contDiff_apply ℝ ℝ 3).pow k).div_const _).smul
          ((hsm k hf).comp hbase)).differentiable (by simp) z |>.hasFDerivAt
      have hT := HasFDerivAt.fun_sum (u := Finset.range (N + 1)) fun k _ => hterm k
      simp only [normalTaylor]
      rw [((hf.differentiable (by simp) z).hasFDerivAt.fun_sub hT).fderiv]
      simp only [sub_apply, Finset.sum_range_succ']
      have hk : ∀ k : ℕ, ∀ c : ℝ, fderiv ℝ (fun w : Coord => (w 3 ^ k / c) •
          ((fun (g : Coord → E) w => fderiv ℝ g w (Pi.single 3 1))^[k] f) (Function.update w 3 0)) z
            (Pi.single 3 1) = (k * z 3 ^ (k - 1) / c) •
          ((fun (g : Coord → E) w => fderiv ℝ g w (Pi.single 3 1))^[k] f)
            (Function.update z 3 0) := by
        intro k c
        have hG := (((hsm k hf).comp hbase).differentiable (by simp) z).hasFDerivAt
        have h3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z
        have hline : HasDerivAt (fun t : ℝ => Function.update z 3 t) (Pi.single 3 1) (z 3) :=
          hasDerivAt_update z 3 (z 3)
        have hfull := (((hasDerivAt_pow k (z 3)).div_const c).comp_hasFDerivAt z h3).fun_smul hG
        have hzero : fderiv ℝ (((fun (g : Coord → E) w => fderiv ℝ g w (Pi.single 3 1))^[k] f) ∘
            fun w : Coord => Function.update w 3 0) z (Pi.single 3 1) = 0 := by
          have h2 := hG.comp_hasDerivAt_of_eq (z 3) hline (Function.update_eq_self 3 z).symm
          refine h2.unique ?_
          simpa [Function.comp_def] using hasDerivAt_const (z 3) _
        simp only [Function.comp_def] at hfull hzero
        rw [show (fderiv ℝ _ z) = _ from hfull.fderiv]
        simp [hzero]
      rw [add_apply, _root_.sum_apply]
      simp only [hk, Nat.cast_zero, zero_mul, zero_div, zero_smul, add_zero, Nat.add_sub_cancel]
      refine congrArg₂ _ rfl (Finset.sum_congr rfl fun k _ => ?_)
      rw [Function.iterate_succ_apply, Nat.factorial_succ]
      congr 1
      push_cast
      field_simp

/-- **Functions smooth up to `y = 0` are polyhomogeneous**, with the non-negative integers as
exponents and no logarithms. -/
theorem isPolyhomogeneousOn_smooth {f : Coord → E} (hf : ContDiff ℝ ∞ f) :
    IsPolyhomogeneousOn half f := by
  set D : ℕ → Coord → E := fun k => (fun (g : Coord → E) w => fderiv ℝ g w (Pi.single 3 1))^[k] f
  have hD : ∀ k, ContDiff ℝ ∞ (D k) := by
    intro k
    induction k with
    | zero => exact hf
    | succ k ih => simp only [D, Function.iterate_succ_apply']; exact contDiff_partial ih _
  refine ⟨⟨univ, isOpen_univ, (univ_inter _).symm⟩, hf.contDiffOn, range fun k : ℕ => ((k : ℂ), 0),
    fun q x => ((⌊q.1.re⌋₊.factorial : ℝ)⁻¹ • D ⌊q.1.re⌋₊ (Fin.snoc x 0), 0), fun M => ?_,
    fun q _ => ?_, fun M l z₀ hz₀ h0 => ?_⟩
  · refine ((Set.finite_le_nat ⌊M⌋₊).image fun k : ℕ => ((k : ℂ), (0 : ℕ))).subset ?_
    rintro q ⟨⟨k, rfl⟩, hk⟩
    exact ⟨k, Nat.le_floor (by simpa using hk), rfl⟩
  · have hsnoc : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => (Fin.snoc x 0 : Coord) := by
      refine contDiff_pi.2 fun μ => ?_
      induction μ using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact contDiff_const
      | cast a => simpa using contDiff_apply ℝ ℝ a
    exact ((((hD _).comp hsnoc).const_smul _).prodMk contDiff_const).contDiffOn
  obtain ⟨N, hN, hrange⟩ : ∃ N : ℕ, M ≤ N ∧ ∀ k : ℕ, k < N ↔ (k : ℝ) ≤ M := by
    by_cases hM : M < 0
    · refine ⟨0, by simpa using hM.le, fun k => ?_⟩
      simp only [Nat.not_lt_zero, false_iff, not_le]
      exact hM.trans_le k.cast_nonneg
    · refine ⟨⌊M⌋₊ + 1, by exact_mod_cast (Nat.lt_floor_add_one M).le, fun k => ?_⟩
      rw [Nat.lt_add_one_iff, Nat.le_floor_iff (not_lt.1 hM)]
  have hsum : ∀ w : Coord, (∑ᶠ q ∈ {q ∈ range fun k : ℕ => ((k : ℂ), 0) | q.1.re ≤ M},
      expansionTerm q (fun x => ((⌊q.1.re⌋₊.factorial : ℝ)⁻¹ • D ⌊q.1.re⌋₊ (Fin.snoc x 0), (0 : E)))
        w) = normalTaylor N f w := fun w => by
    have hset : {q ∈ range fun k : ℕ => ((k : ℂ), 0) | q.1.re ≤ M} =
        (((Finset.range N).image fun k : ℕ => ((k : ℂ), (0 : ℕ))) : Set (ℂ × ℕ)) := by
      ext q
      constructor
      · rintro ⟨⟨k, rfl⟩, hk⟩
        exact Finset.mem_image_of_mem _ (Finset.mem_range.2 ((hrange k).2 (by simpa using hk)))
      · simp only [Finset.coe_image, Finset.coe_range, Set.mem_image]
        rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, rfl⟩, by simpa using (hrange k).1 hk⟩
    rw [hset, finsum_mem_coe_finset, Finset.sum_image (fun a _ b _ h => by simpa using h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hup : (Fin.snoc (Fin.init w) 0 : Coord) = Function.update w 3 0 := by
      rw [← Fin.update_snoc_last (p := Fin.init w) (x := w (Fin.last 3)) (z := (0 : ℝ)),
        Fin.snoc_init_self]
      rfl
    simp [expansionTerm, hup, D, smul_smul, div_eq_mul_inv]
  have hflat : ∀ l, IsFlatOfOrder N (conormalDeriv l fun w => f w - normalTaylor N f w) := by
    intro l
    induction l with
    | nil => exact isFlatOfOrder_sub_normalTaylor N hf
    | cons μ l ih => exact ih.step μ
  obtain ⟨C, δ, hδ, hb⟩ := (hflat l).bound z₀ h0
  refine ⟨max C 0, ?_⟩
  simp only [hsum]
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hδ),
    nhdsWithin_le_nhds ((continuous_apply 3).continuousAt.eventually_lt continuousAt_const
      (show z₀ 3 < 1 by rw [h0]; exact one_pos))] with z ⟨_, (hy : 0 < z 3)⟩ hz hy1
  refine (hb z hz hy.le).trans (mul_le_mul (le_max_left _ _) ?_ (pow_nonneg hy.le N)
    (le_max_right _ _))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hy hy1.le hN

/-- **A polyhomogeneous function is conormal of some order.** -/
theorem exists_order {S : Set Coord} {f : Coord → E} (h : IsPolyhomogeneousOn S f) :
    ∃ M : ℝ, ∀ l, ∀ z₀ ∈ S, z₀ 3 = 0 →
      ∃ C, ∀ᶠ z in 𝓝[S ∩ {z | 0 < z 3}] z₀, ‖conormalDeriv l f z‖ ≤ C * z 3 ^ M := by
  obtain ⟨-, -, I, c, hfin, -, hexp⟩ := h
  obtain ⟨m, hm⟩ := ((hfin 0).image fun q => q.1.re).bddBelow
  have hempty : {q ∈ I | q.1.re ≤ min m 0 - 1} = ∅ := by
    refine eq_empty_of_forall_notMem fun q ⟨hq, hle⟩ => ?_
    have h1 := min_le_left m 0
    have h2 := min_le_right m 0
    have := hm ⟨q, ⟨hq, by linarith⟩, rfl⟩
    linarith
  refine ⟨min m 0 - 1, fun l z₀ hz₀ h0 => ?_⟩
  obtain ⟨C, hC⟩ := hexp (min m 0 - 1) l z₀ hz₀ h0
  refine ⟨C, ?_⟩
  simpa [hempty] using hC

/-- If along a path to a boundary point an iterated derivative outgrows every power, the function
is not polyhomogeneous. -/
theorem not_isPolyhomogeneousOn {f : Coord → E}
    (h : ∀ M : ℝ, ∃ l, ∃ z : ℝ → Coord, Tendsto z (𝓝[>] 0) (𝓝[pos] 0) ∧
      Tendsto (fun s => ‖conormalDeriv l f (z s)‖ / z s 3 ^ M) (𝓝[>] 0) atTop) :
    ¬ IsPolyhomogeneousOn half f := fun hf => by
  obtain ⟨M, hM⟩ := exists_order hf
  obtain ⟨l, z, hz, hlim⟩ := h M
  obtain ⟨C, hC⟩ := hM l 0 (show (0 : Coord) ∈ half from le_refl (0 : ℝ)) rfl
  rw [half_inter_pos] at hC
  obtain ⟨s, h1, h2, h3⟩ := ((hz.eventually hC).and
    ((hlim.eventually_gt_atTop C).and (hz.eventually self_mem_nhdsWithin))).exists
  rw [lt_div_iff₀ (Real.rpow_pos_of_pos (show 0 < z s 3 from h3) M)] at h2
  linarith

/-- The point at height `s` over the tangential point `(a, 0, 0)`. -/
def point (a s : ℝ) : Coord := Pi.single 0 a + Pi.single 3 s

/-- A path of such points to the origin. -/
theorem tendsto_point {a : ℝ → ℝ} (ha : Tendsto a (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun s => point (a s) s) (𝓝[>] 0) (𝓝[pos] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun μ => ?_, ?_⟩
  · have hs : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
    by_cases h0 : μ = 0
    · subst h0; simpa [point] using ha
    · by_cases h3 : μ = 3
      · subst h3; simpa [point] using hs
      · simp [point, h0, h3]
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [point, pos] using hs

/-- The function `exp (-1/y) sin (x⁰ exp (3/y))`, which vanishes to infinite order, is not
polyhomogeneous: its `x`-derivatives are not bounded by powers. -/
theorem not_isPolyhomogeneousOn_flat :
    ¬ IsPolyhomogeneousOn half
      fun z => Real.exp (-(z 3)⁻¹) * Real.sin (z 0 * Real.exp (3 * (z 3)⁻¹)) := by
  refine not_isPolyhomogeneousOn fun M => ⟨[0], _, tendsto_point tendsto_const_nhds, ?_⟩
  have hval : ∀ s : ℝ, 0 < s → conormalDeriv [0]
      (fun z : Coord => Real.exp (-(z 3)⁻¹) * Real.sin (z 0 * Real.exp (3 * (z 3)⁻¹)))
        (point 0 s) = Real.exp (2 * s⁻¹) := fun s hs => by
    have hne : point 0 s 3 ≠ 0 := by simp [point, hs.ne']
    have h3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 (point 0 s)
    have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 (point 0 s)
    have hi := (hasDerivAt_inv hne).comp_hasFDerivAt (point 0 s) h3
    have hF := hi.neg.exp.mul ((h0.mul (hi.const_mul 3).exp).sin)
    show (if (0 : Fin 4) = 3 then _ else _) • fderiv ℝ (fun z : Coord => _) _ _ = _
    erw [hF.fderiv]
    simp [point, ← Real.exp_add]
    ring_nf
  refine Tendsto.congr' ?_ ((tendsto_exp_mul_div_rpow_atTop (-M) 2 two_pos).comp
    tendsto_inv_nhdsGT_zero)
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [hval s hs, Real.norm_eq_abs, Real.abs_exp, Function.comp_apply, Real.inv_rpow hs.le,
    Real.rpow_neg hs.le, inv_inv]
  simp [point]

/-- `sin (x⁰ / y)` is not: every `x`-derivative costs a power of `y`. -/
theorem not_isPolyhomogeneousOn_sin_div :
    ¬ IsPolyhomogeneousOn half fun z => Real.sin (z 0 / z 3) := by
  refine not_isPolyhomogeneousOn fun M => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (-M)
  have hval : ∀ k : ℕ, ∀ z ∈ pos,
      conormalDeriv (List.replicate k (0 : Fin 4)) (fun z : Coord => Real.sin (z 0 / z 3)) z =
        (z 3)⁻¹ ^ k * Real.sin (z 0 / z 3 + k * (Real.pi / 2)) := by
    intro k
    induction k with
    | zero => intro z _; simp [conormalDeriv]
    | succ k ih =>
      intro z hz
      have hz' : 0 < z 3 := hz
      have h3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z
      have h0 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 0 z
      have hi := (hasDerivAt_inv hz'.ne').comp_hasFDerivAt z h3
      have hF := (hi.pow k).mul ((h0.mul hi).add_const (k * (Real.pi / 2))).sin
      have hev : conormalDeriv (List.replicate k (0 : Fin 4))
          (fun z : Coord => Real.sin (z 0 / z 3)) =ᶠ[𝓝 z] fun w : Coord =>
            (w 3)⁻¹ ^ k * Real.sin (w 0 * (w 3)⁻¹ + k * (Real.pi / 2)) :=
        eventually_of_mem (isOpen_pos.mem_nhds hz) fun w hw => by
          simpa [div_eq_mul_inv] using ih w hw
      simp only [List.replicate_succ, conormalDeriv, if_neg (show (0 : Fin 4) ≠ 3 by decide),
        one_smul, hev.fderiv_eq]
      erw [hF.fderiv]
      rw [show z 0 / z 3 + ((k + 1 : ℕ) : ℝ) * (Real.pi / 2) =
        z 0 * (z 3)⁻¹ + k * (Real.pi / 2) + Real.pi / 2 by push_cast; ring, Real.sin_add_pi_div_two]
      simp [pow_succ]
      ring
  refine ⟨List.replicate k 0, _, tendsto_point (a := fun s => s * (Real.pi / 2 - k * (Real.pi / 2)))
    ?_, ?_⟩
  · simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const
      (Real.pi / 2 - k * (Real.pi / 2))
  · refine Tendsto.congr' ?_ ((tendsto_rpow_atTop (show 0 < (k : ℝ) + M by linarith)).comp
      tendsto_inv_nhdsGT_zero)
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [hval k _ (show 0 < point _ s 3 by simpa [point] using hs)]
    have hb : s * (Real.pi / 2 - k * (Real.pi / 2)) / s + k * (Real.pi / 2) = Real.pi / 2 := by
      field_simp; ring
    simp [point, hb, abs_of_pos hs, Real.inv_rpow hs.le, Real.rpow_add hs, Real.rpow_natCast]
    field_simp

/-- A function equal to zero near the boundary, with a kink at `y = 1`, is not: it is not smooth
in the interior. -/
theorem not_isPolyhomogeneousOn_kink :
    ¬ IsPolyhomogeneousOn half fun z => |z 3 - 1| + (z 3 - 1) := by
  rintro ⟨-, hsm, -⟩
  rw [half_inter_pos] at hsm
  have hd : DifferentiableAt ℝ (fun t : ℝ => |t| + t) 0 := by
    have hline : DifferentiableAt ℝ (fun t : ℝ => (Pi.single 3 (t + 1) : Coord)) 0 :=
      differentiableAt_pi.2 fun μ => by
        by_cases h : μ = 3
        · subst h; simp
        · simp [h]
    have hz : (Pi.single 3 ((0 : ℝ) + 1) : Coord) ∈ pos := by simp [pos]
    have := ((hsm.differentiableOn (by simp)).differentiableAt
      (isOpen_pos.mem_nhds hz)).comp 0 hline
    simpa [Function.comp_def] using this
  exact not_differentiableAt_abs_zero (by simpa using hd.sub differentiableAt_id)

/-- No function is polyhomogeneous on the boundary plane alone: it is not open in `y ≥ 0`. -/
theorem not_isPolyhomogeneousOn_plane (f : Coord → ℝ) :
    ¬ IsPolyhomogeneousOn {z | z 3 = 0} f := by
  rintro ⟨⟨U, hU, h⟩, -⟩
  have h0 : (0 : Coord) ∈ U ∩ {z | 0 ≤ z 3} := h ▸ rfl
  have hline : Tendsto (fun s : ℝ => point 0 s) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_point tendsto_const_nhds).mono_right nhdsWithin_le_nhds
  obtain ⟨s, hs, hpos⟩ :=
    ((hline.eventually (hU.mem_nhds h0.1)).and self_mem_nhdsWithin).exists
  have hmem : point 0 s ∈ {z : Coord | z 3 = 0} := h ▸ ⟨hs, by simpa [point] using hpos.le⟩
  exact (show (0 : ℝ) < s from hpos).ne' (by simpa [point] using hmem)

/-! ### `1 / log y` -/

/-- The strip below height one. -/
def strip : Set Coord := {z | z 3 < 1} ∩ {z | 0 ≤ z 3}

/-- Its interior part. -/
def openStrip : Set Coord := {z | 0 < z 3} ∩ {z | z 3 < 1}

/-- It is open. -/
theorem isOpen_openStrip : IsOpen openStrip :=
  isOpen_pos.inter (isOpen_lt (continuous_apply 3) continuous_const)

/-- The values of `(y ∂_y)^j (1 / log y)`. -/
def logInvDeriv (j : ℕ) (y : ℝ) : ℝ := (-1) ^ j * j.factorial * (Real.log y)⁻¹ ^ (j + 1)

/-- They are the derivatives. -/
theorem hasDerivAt_logInvDeriv (j : ℕ) {y : ℝ} (hy : 0 < y) (h1 : y < 1) :
    HasDerivAt (logInvDeriv j) (logInvDeriv (j + 1) y / y) y := by
  have hl : Real.log y ≠ 0 := (Real.log_neg hy h1).ne
  refine ((((Real.hasDerivAt_log hy.ne').inv hl).pow (j + 1)).const_mul
    ((-1 : ℝ) ^ j * j.factorial)).congr_deriv ?_
  simp only [logInvDeriv, Nat.factorial_succ, Pi.inv_apply, Nat.add_sub_cancel, inv_pow]
  push_cast
  field_simp
  ring

/-- A non-trivial combination of the derivatives of `1 / log y` times the least power of `log y`
does not tend to zero. -/
theorem tendsto_logInv_combination {n : ℕ} {a : Fin n → ℝ} {j₀ : Fin n}
    (hlow : ∀ j < j₀, a j = 0) :
    Tendsto (fun y => Real.log y ^ (j₀.1 + 1) * ∑ j, a j * logInvDeriv j y) (𝓝[>] 0)
      (𝓝 (a j₀ * ((-1) ^ j₀.1 * j₀.1.factorial))) := by
  have hli : Tendsto (fun y : ℝ => (Real.log y)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_log_nhdsGT_zero.inv_tendsto_atBot
  simp only [Finset.mul_sum]
  rw [← Finset.sum_eq_single_of_mem (f := fun j => if j = j₀ then
    a j₀ * ((-1 : ℝ) ^ j₀.1 * j₀.1.factorial) else 0) j₀ (Finset.mem_univ _)
    (fun j _ hj => if_neg hj) |>.trans (if_pos rfl)]
  refine tendsto_finsetSum _ fun j _ => ?_
  rcases lt_trichotomy j j₀ with hj | hj | hj
  · simp [hlow j hj, hj.ne]
  · subst hj
    rw [if_pos rfl]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    have hl : Real.log y ^ (j.1 + 1) ≠ 0 := pow_ne_zero _ (Real.log_neg hy.1 hy.2).ne
    simp only [logInvDeriv, inv_pow]
    field_simp
  · rw [if_neg hj.ne']
    obtain ⟨d, hd⟩ : ∃ d, (j : ℕ) = j₀.1 + d + 1 := ⟨j.1 - j₀.1 - 1, by omega⟩
    have h := ((hli.pow (d + 1)).const_mul (a j * ((-1 : ℝ) ^ (j : ℕ) * (j : ℕ).factorial)))
    rw [zero_pow (by omega), mul_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    have hl : Real.log y ≠ 0 := (Real.log_neg hy.1 hy.2).ne
    simp only [logInvDeriv, hd, inv_pow]
    field_simp
    ring

/-- `1 / log y`, which is conormal of order zero, is not polyhomogeneous: a finite expansion is
killed by a combination of powers of `y ∂_y`, which leaves a power of `1 / log y`. -/
theorem not_isPolyhomogeneousOn_inv_log :
    ¬ IsPolyhomogeneousOn strip fun z => (Real.log (z 3))⁻¹ := by
  rintro ⟨-, -, I, c, hfin, hc, hexp⟩
  classical
  set s := (hfin 1).toFinset with hs
  have hc' : ∀ q ∈ s, ContDiff ℝ ∞ (c q) := fun q hq => by
    have h := hc q ((hfin 1).mem_toFinset.1 hq).1
    have huniv : {x | (Fin.snoc x 0 : Coord) ∈ strip} = univ := by
      refine eq_univ_of_forall fun x => ?_
      show (Fin.snoc x 0 : Coord) (Fin.last 3) < 1 ∧ 0 ≤ (Fin.snoc x 0 : Coord) (Fin.last 3)
      rw [Fin.snoc_last]
      norm_num
    exact contDiffOn_univ.1 (huniv ▸ h)
  set P : Coord → ℝ := fun w => ∑ q ∈ s, expansionTerm q (c q) w
  have hP : IsTermSum s P := isTermSum_sum hc' fun _ _ => rfl
  -- the functions on the normal axis spanned by the derivatives of the expansion
  set e : ℝ → Coord := fun y => Pi.single 3 y
  have he : ∀ y, e y 3 = y := fun y => Pi.single_eq_same _ _
  have hinit : ∀ y, Fin.init (e y) = (0 : Fin 3 → ℝ) := fun y => funext fun b =>
    Pi.single_eq_of_ne (show b.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last b).ne) _
  let N : ℕ := s.sup fun q => q.2
  let κ := {q // q ∈ s} × Fin (N + 1) × Bool
  let gen : κ → ℝ → ℝ := fun k y => expansionTerm (k.1.1.1, k.2.1.1)
    (fun _ => if k.2.2 then ((1 : ℝ), (0 : ℝ)) else (0, 1)) (e y)
  have hspan : ∀ g : Coord → ℝ, IsTermSum s g →
      ∃ b : κ → ℝ, ∀ y, 0 < y → g (e y) = ∑ k, b k * gen k y := by
    rintro g ⟨m, q, d, hq, -, hg⟩
    have hterm : ∀ i, ∃ b : κ → ℝ, ∀ y, expansionTerm (q i) (d i) (e y) = ∑ k, b k * gen k y := by
      intro i
      obtain ⟨r, hr, h1, h2⟩ := hq i
      have hN : (q i).2 < N + 1 :=
        Nat.lt_succ_of_le (h2.trans (Finset.le_sup (f := fun q : ℂ × ℕ => q.2) hr))
      set k1 : κ := (⟨r, hr⟩, ⟨(q i).2, hN⟩, true)
      set k2 : κ := (⟨r, hr⟩, ⟨(q i).2, hN⟩, false)
      refine ⟨Pi.single k1 (d i 0).1 + Pi.single k2 (d i 0).2, fun y => ?_⟩
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      rw [Fintype.sum_eq_single k1 (fun x hx => by simp [hx]),
        Fintype.sum_eq_single k2 (fun x hx => by simp [hx]), Pi.single_eq_same, Pi.single_eq_same]
      simp only [gen, k1, k2, expansionTerm, hinit, h1, smul_eq_mul, Bool.false_eq_true, if_true,
        if_false]
      ring
    choose b hb using hterm
    refine ⟨∑ i, b i, fun y hy => ?_⟩
    rw [hg (e y) (show 0 < e y 3 by rwa [he])]
    simp only [hb, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  set J : ℕ → List (Fin 4) := fun j => List.replicate j 3
  choose b hb using fun j => hspan _ (hP.conormalDeriv (J j))
  obtain ⟨a, hrel, j₁, hj₁⟩ := (Fintype.not_linearIndependent_iff (R := ℝ)
    (v := fun j : Fin (Fintype.card κ + 1) => b j)).1 fun h => by
      have := h.fintype_card_le_finrank
      simp at this
  obtain ⟨j₀, hj₀, hmin⟩ := (Finset.univ.filter fun j => a j ≠ 0).exists_min_image id
    ⟨j₁, by simpa using hj₁⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hj₀ hmin
  have hlow : ∀ j < j₀, a j = 0 := fun j hj => by_contra fun h => (hmin j h).not_gt hj
  have hkill : ∀ y, 0 < y → ∑ j, a j * conormalDeriv (J j) P (e y) = 0 := fun y hy => by
    simp only [hb _ y hy, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := congrFun hrel k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [← mul_assoc, ← Finset.sum_mul, this, zero_mul]
  -- the derivatives of the remainder
  set R : Coord → ℝ := fun w => (Real.log (w 3))⁻¹ -
    ∑ᶠ q ∈ {q ∈ I | q.1.re ≤ 1}, expansionTerm q (c q) w
  have hR : ∀ j, ∀ z ∈ openStrip,
      conormalDeriv (J j) R z = logInvDeriv j (z 3) - conormalDeriv (J j) P z := by
    intro j
    induction j with
    | zero =>
      intro z _
      simp only [J, List.replicate_zero, conormalDeriv, R, P, hs,
        finsum_mem_eq_finite_toFinset_sum _ (hfin 1)]
      simp [logInvDeriv]
    | succ j ih =>
      intro z hz
      have hev : conormalDeriv (J j) R =ᶠ[𝓝 z]
          fun w => logInvDeriv j (w 3) - conormalDeriv (J j) P w :=
        eventually_of_mem (isOpen_openStrip.mem_nhds hz) ih
      have h3 := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z
      have hL := hasDerivAt_logInvDeriv j (show 0 < z 3 from hz.1) hz.2
      have hF := (hL.comp_hasFDerivAt z h3).fun_sub
          (((hP.conormalDeriv (J j)).deriv 3).1 z hz.1).hasFDerivAt
      simp only [J, List.replicate_succ, conormalDeriv, if_true, smul_eq_mul]
      rw [show fderiv ℝ (conormalDeriv (J j) R) z = _ from hev.fderiv_eq.trans hF.fderiv]
      simp [mul_sub, mul_div_cancel₀ _ (ne_of_gt (show 0 < z 3 from hz.1)), J]
  -- they are `O(y)` on the axis
  have hpath : Tendsto e (𝓝[>] 0) (𝓝[strip ∩ {z | 0 < z 3}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_single (A := fun _ : Fin 4 => ℝ) 3).tendsto' 0 0
      (Pi.single_zero 3)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT one_pos] with y hy
    exact ⟨⟨(he y).trans_lt hy.2, hy.1.le.trans_eq (he y).symm⟩, hy.1.trans_eq (he y).symm⟩
  have h0 : (0 : Coord) ∈ strip := by simp [strip]
  choose C hC using fun j => hexp 1 (J j) 0 h0 rfl
  refine mul_ne_zero hj₀ (by positivity : ((-1 : ℝ) ^ j₀.1 * j₀.1.factorial) ≠ 0) <|
    tendsto_nhds_unique (tendsto_logInv_combination hlow) ?_
  have hsmall := ((tendsto_rpow_mul_log_pow one_pos (j₀.1 + 1)).norm.mul_const
    (∑ j : Fin (Fintype.card κ + 1), |a j| * C j))
  rw [norm_zero, zero_mul] at hsmall
  refine squeeze_zero_norm' ?_ hsmall
  filter_upwards [eventually_all.2 fun j : Fin (Fintype.card κ + 1) => hpath.eventually (hC j),
    Ioo_mem_nhdsGT one_pos] with y hy hy01
  have hmem : e y ∈ openStrip := ⟨hy01.1.trans_eq (he y).symm, (he y).trans_lt hy01.2⟩
  have hcomb : ∑ j, a j * logInvDeriv j y = ∑ j, a j * conormalDeriv (J j) R (e y) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hkill y hy01.1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hR j _ hmem, he]
    ring
  rw [hcomb, norm_mul, Real.rpow_one, norm_mul, Real.norm_of_nonneg hy01.1.le, Finset.mul_sum]
  calc _ ≤ ‖Real.log y ^ (j₀.1 + 1)‖ *
        ∑ j : Fin (Fintype.card κ + 1), |a j| * (C j * y) := by
        refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)) (norm_nonneg _)
        rw [norm_mul, Real.norm_eq_abs (a j)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (hy j).trans_eq (by rw [he, Real.rpow_one])
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

end KapustinWitten.PolyhomogeneousSanity

end
