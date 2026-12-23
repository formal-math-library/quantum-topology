/-
Every link in three-space is isotopic to a Legendrian link.
-/
import Canon.Knot.Legendrian
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Knot.TubeExistence

/-!
# Legendrian representatives

A link is Legendrian for the contact structure `ker (dz - y dx)` when its tangent lines lie in the
contact planes, and every link in `ℝ³` is isotopic to a Legendrian link.

The link is first made transverse to the contact planes: a link that winds around the vertical
axis becomes transverse when it is flattened and then sheared by `z ↦ z + x y`. The contact planes
along a transverse link are the fibres of a tube around it, and a curve that turns fast enough in
these fibres, at the right distance from the link, is Legendrian.

## Main results

* `Checks.LegendrianLinks.isLegendrian_iff`: the tangent lines lie in the contact planes.
* `Checks.LegendrianLinks.exists_isotopicB_transverse`: every link is isotopic to a transverse one.
* `Checks.LegendrianLinks.exists_isotopicB_isLegendrian`: every link is isotopic to a Legendrian
  link.
-/

open scoped Manifold ContDiff
open Real Knot PolyLink

noncomputable section

namespace Checks.LegendrianLinks

variable {n : ℕ}

/-- The plane `ker (dz - y dx)` at a point. -/
def contactPlane (p : R3) : Submodule ℝ R3 :=
  (EuclideanSpace.proj (2 : Fin 3) - p 1 • EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).ker

/-- A vector lies in the contact plane when its last coordinate is `y` times the first. -/
theorem mem_contactPlane {p v : R3} : v ∈ contactPlane p ↔ v 2 = p 1 * v 0 :=
  sub_eq_zero (a := v 2)

/-- A link is Legendrian exactly when its tangent lines lie in the planes `ker (dz - y dx)`. -/
theorem isLegendrian_iff {L : Link (𝓡 3) R3 n} : L.IsLegendrian ↔ ∀ i t,
    (fderiv ℝ (L i) t).range ≤ contactPlane (L i t) := by
  refine forall₂_congr fun i t => ?_
  rw [← mem_contactPlane, ← toSpanSingleton_deriv]
  constructor
  · rintro h _ ⟨r, rfl⟩
    exact (contactPlane (L i t)).smul_mem r h
  · exact fun h => h ⟨1, one_smul ℝ _⟩

/-! ### Bounds along links -/

/-- Finitely many positive periodic functions have a common positive lower bound. -/
theorem exists_pos_le {f : Fin n → ℝ → ℝ} (hf : ∀ i, Continuous (f i))
    (hper : ∀ i, Function.Periodic (f i) (2 * π)) (hpos : ∀ i t, 0 < f i t) :
    ∃ c > 0, ∀ i t, c ≤ f i t := by
  have h : ∀ i, ∃ c > 0, ∀ t, c ≤ f i t := fun i => by
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ :=
      ((hper i).compact_of_continuous two_pi_pos.ne' (hf i)).exists_isLeast (Set.range_nonempty _)
    exact ⟨f i t, hpos i t, fun s => ht ⟨s, rfl⟩⟩
  choose c hc hle using h
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · exact ⟨1, one_pos, fun i => h.elim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min c
    exact ⟨c i, hc i, fun j t => (hi j).trans (hle j t)⟩

/-- Finitely many periodic functions have a common upper bound. -/
theorem exists_forall_le {f : Fin n → ℝ → ℝ} (hf : ∀ i, Continuous (f i))
    (hper : ∀ i, Function.Periodic (f i) (2 * π)) : ∃ C > 0, ∀ i t, f i t ≤ C := by
  obtain ⟨c, hc, h⟩ := exists_pos_le (f := fun i t => Real.exp (-f i t))
    (fun i => (hf i).neg.rexp) (fun i t => by simp only [hper i t]) fun i t => Real.exp_pos _
  refine ⟨max 1 (-Real.log c), by positivity, fun i t => le_max_of_le_right ?_⟩
  have := (Real.log_le_iff_le_exp hc).2 (h i t)
  linarith

/-! ### Transverse representatives -/

/-- Space is flattened by the factor `c` and sheared by `z ↦ z + x y` in the time from `0` to
`1`. -/
def flatShear (c u : ℝ) (p : R3) : R3 :=
  !₂[p 0, (1 + u) * p 1, (1 - u + u * c) * p 2 + u * (p 0 * p 1)]

/-- The velocity of a flattened and sheared curve. -/
theorem hasDerivAt_flatShear (c u : ℝ) {γ : ℝ → R3} {t : ℝ} (h : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun s => flatShear c u (γ s)) !₂[deriv γ t 0, (1 + u) * deriv γ t 1,
      (1 - u + u * c) * deriv γ t 2 + u * (deriv γ t 0 * γ t 1 + γ t 0 * deriv γ t 1)] t := by
  have hx := hasDerivAt_euclidean_iff.1 h.hasDerivAt
  refine hasDerivAt_euclidean_iff.2 fun j => ?_
  fin_cases j
  exacts [hx 0, (hx 1).const_mul _, ((hx 2).const_mul _).add (((hx 0).mul (hx 1)).const_mul u)]

/-- **Every link is isotopic to a transverse link**, one on whose velocities `dz - y dx` is
positive. -/
theorem exists_isotopicB_transverse (L : Link (𝓡 3) R3 n) : ∃ L' : Link (𝓡 3) R3 n,
    L.IsotopicB L' ∧ ∀ i t, 0 < deriv (L' i) t 2 - L' i t 1 * deriv (L' i) t 0 := by
  obtain ⟨K, hLK, hK⟩ := L.exists_isotopic_braided
  have hd : ∀ i (j : Fin 3), Continuous fun t => deriv (K i) t j := fun i j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp ((K.contDiff i).continuous_deriv (by simp))
  have hx : ∀ i (j : Fin 3), ContDiff ℝ ∞ fun t => K i t j := fun i j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (K.contDiff i)
  have hper : ∀ i, Function.Periodic (deriv (K i)) (2 * π) := fun i =>
    Link.deriv_periodic_of_periodic (K.periodic i)
  obtain ⟨a, ha, hle⟩ := exists_pos_le
    (f := fun i t => K i t 0 * deriv (K i) t 1 - K i t 1 * deriv (K i) t 0)
    (fun i => ((hx i 0).continuous.mul (hd i 1)).sub ((hx i 1).continuous.mul (hd i 0)))
    (fun i t => by simp only [K.periodic i t, hper i t]) hK
  obtain ⟨C, hC, hge⟩ := exists_forall_le (f := fun i t => -deriv (K i) t 2)
    (fun i => (hd i 2).neg) fun i t => by simp only [hper i t]
  have hC' : 0 < a / (2 * C) := by positivity
  set c := a / (2 * C)
  have hmid : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - u + u * c := fun u hu => by
    rcases hu.2.lt_or_eq with h | rfl
    · nlinarith [mul_nonneg hu.1 hC'.le]
    · simpa using hC'
  have hder : ∀ u i t, HasDerivAt (fun s => flatShear c u (K i s)) _ t := fun u i t =>
    hasDerivAt_flatShear c u ((K.contDiff i).differentiable (by simp) t)
  have hne : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ i t, deriv (fun s => flatShear c u (K i s)) t ≠ 0 := by
    intro u hu i t h
    rw [(hder u i t).deriv] at h
    have h0 : deriv (K i) t 0 = 0 := congrArg (fun v : R3 => v 0) h
    have h1 : (1 + u) * deriv (K i) t 1 = 0 := congrArg (fun v : R3 => v 1) h
    have h2 : (1 - u + u * c) * deriv (K i) t 2 +
      u * (deriv (K i) t 0 * K i t 1 + K i t 0 * deriv (K i) t 1) = 0 :=
        congrArg (fun v : R3 => v 2) h
    have h1' := (mul_eq_zero.1 h1).resolve_left (by linarith [hu.1])
    rw [h0, h1', zero_mul, mul_zero, add_zero, mul_zero, add_zero] at h2
    have h2' := (mul_eq_zero.1 h2).resolve_left (hmid u hu).ne'
    refine K.deriv_ne_zero i t (PiLp.ext fun j => ?_)
    fin_cases j
    exacts [h0, h1', h2']
  have hinj : ∀ u ∈ Set.Icc (0 : ℝ) 1, Function.Injective (flatShear c u) := by
    intro u hu p q h
    have hj : ∀ j, flatShear c u p j = flatShear c u q j := fun j => by rw [h]
    have h0 : p 0 = q 0 := hj 0
    have h1 : (1 + u) * p 1 = (1 + u) * q 1 := hj 1
    have h2 : (1 - u + u * c) * p 2 + u * (p 0 * p 1) =
      (1 - u + u * c) * q 2 + u * (q 0 * q 1) := hj 2
    have h1' := mul_left_cancel₀ (by linarith [hu.1]) h1
    rw [h0, h1'] at h2
    refine PiLp.ext fun j => ?_
    fin_cases j
    exacts [h0, h1', mul_left_cancel₀ (hmid u hu).ne' (add_right_cancel h2)]
  have hsm : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => flatShear c p.1 (K i p.2) := fun i => by
    have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : ℝ × ℝ => K i p.2 j := fun j =>
      (hx i j).comp contDiff_snd
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    exacts [h 0, (contDiff_const.add contDiff_fst).mul (h 1),
      (((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul contDiff_const)).mul (h 2)).add
        (contDiff_fst.mul ((h 0).mul (h 1)))]
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨Link.ofContDiff (fun i t => flatShear c 1 (K i t))
    (fun i => (hsm i).comp (contDiff_const.prodMk contDiff_id))
    (fun i t => by simp only [K.periodic i t]) (hne 1 h1)
    (fun i j s t h => K.injective (hinj 1 h1 h)),
    hLK.trans (Link.isotopic_of_curveFamily _ _ (fun u i t => flatShear c u (K i t)) hsm
      (fun u _ i t => by simp only [K.periodic i t]) hne
      (fun u hu i j s t h => K.injective (hinj u hu h)) (fun i t => ?_) fun i t => rfl),
    fun i t => ?_⟩
  · refine PiLp.ext fun j => ?_
    fin_cases j <;> simp [flatShear]
  · have hv : deriv (fun s => flatShear c 1 (K i s)) t = _ := (hder 1 i t).deriv
    have h2 : deriv (fun s => flatShear c 1 (K i s)) t 2 = (1 - 1 + 1 * c) * deriv (K i) t 2 +
      1 * (deriv (K i) t 0 * K i t 1 + K i t 0 * deriv (K i) t 1) := by rw [hv]; rfl
    have h0 : deriv (fun s => flatShear c 1 (K i s)) t 0 = deriv (K i) t 0 := by rw [hv]; rfl
    change 0 < deriv (fun s => flatShear c 1 (K i s)) t 2 -
      (1 + 1) * K i t 1 * deriv (fun s => flatShear c 1 (K i s)) t 0
    rw [h2, h0]
    have h3 : c * (2 * C) = a := div_mul_cancel₀ _ (by positivity)
    nlinarith [hle i t, mul_le_mul_of_nonneg_left (hge i t) hC'.le]

/-! ### Legendrian links around transverse links -/

/-- A section of a tube is a link isotopic to the core. -/
theorem exists_isotopicB_section {L : Link (𝓡 3) R3 n} (T : Tube L) {w : Fin n → ℝ → ℂ}
    (hw : ∀ i, ContDiff ℝ ∞ (w i)) (hper : ∀ i, Function.Periodic (w i) (2 * π)) :
    ∃ L' : Link (𝓡 3) R3 n, L.IsotopicB L' ∧ ∀ i t, L' i t = T i (t, w i t) := by
  have hcd : ∀ (u : ℝ) i, ContDiff ℝ ∞ fun s => u • w i s := fun u i => (hw i).const_smul _
  let F : ℝ → Link (𝓡 3) R3 n := fun u =>
    { toFun := fun i s => T i (s, u • w i s)
      contMDiff' := fun i => Tube.contMDiff_comp_curve (T.contMDiff i) contDiff_id (hcd u i)
      periodic' := fun i s => by simp only [hper i s, T.periodic]
      mfderiv_ne_zero' := fun i s => Tube.mfderiv_comp_ne_zero (T.contMDiff i)
        (hasDerivAt_id s) ((hcd u i).differentiable (by simp) s).hasDerivAt (Or.inl one_ne_zero)
        (T.mfderiv_injective i _)
      injective' := fun i j s t h => ⟨(T.injective h).1, (T.injective h).2.2⟩ }
  refine ⟨F 1, ⟨F, fun i => ?_, Link.ext fun i s => ?_, rfl⟩, fun i s => by simp [F]⟩
  · exact (T.contMDiff i).comp (contMDiff_snd.prodMk
      ((contDiff_fst.smul ((hw i).comp contDiff_snd)).contMDiff.comp
        (contMDiff_fst.prodMk_space contMDiff_snd)))
  · simp only [F, zero_smul, T.core]

/-- A tube around a curve whose fibres are tangent along it to the contact planes. -/
def contactTube (γ : ℝ → R3) (p : ℝ × ℂ) : R3 :=
  !₂[γ p.1 0 + p.2.re, γ p.1 1 + p.2.im, γ p.1 2 + γ p.1 1 * p.2.re + p.2.re * p.2.im / 2]

/-- The tube is smooth. -/
theorem contDiff_contactTube {γ : ℝ → R3} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ (contactTube γ) := by
  have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun p : ℝ × ℂ => γ p.1 j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (hγ.comp contDiff_fst)
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have hi : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  exacts [(h 0).add hr, (h 1).add hi, ((h 2).add ((h 1).mul hr)).add ((hr.mul hi).div_const 2)]

/-- The velocity of a section of the tube. -/
theorem hasDerivAt_contactTube {γ : ℝ → R3} {a b : ℝ → ℝ} {a' b' t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s => contactTube γ (s, ⟨a s, b s⟩)) !₂[deriv γ t 0 + a', deriv γ t 1 + b',
      deriv γ t 2 + (deriv γ t 1 * a t + γ t 1 * a') + (a' * b t + a t * b') / 2] t := by
  have hx := hasDerivAt_euclidean_iff.1 hγ.hasDerivAt
  refine hasDerivAt_euclidean_iff.2 fun j => ?_
  fin_cases j
  exacts [(hx 0).add ha, (hx 1).add hb,
    ((hx 2).add ((hx 1).mul ha)).add ((ha.mul hb).div_const 2)]

/-- The differential of the tube along the core. -/
theorem fderiv_contactTube {γ : ℝ → R3} (hγ : ContDiff ℝ ∞ γ) (t : ℝ) (p : ℝ × ℂ) :
    fderiv ℝ (contactTube γ) (t, 0) p = !₂[p.1 * deriv γ t 0 + p.2.re,
      p.1 * deriv γ t 1 + p.2.im, p.1 * deriv γ t 2 + γ t 1 * p.2.re] := by
  have hline : HasDerivAt (fun s : ℝ => (t + s * p.1, (⟨s * p.2.re, s * p.2.im⟩ : ℂ))) p 0 := by
    have h : HasDerivAt (fun s : ℝ => (t, (0 : ℂ)) + s • p) p 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add (t, (0 : ℂ))
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    exact Prod.ext (by simp) (Complex.ext (by simp) (by simp))
  have h0 : (t + 0 * p.1, (⟨0 * p.2.re, 0 * p.2.im⟩ : ℂ)) = (t, 0) :=
    Prod.ext (by simp) (Complex.ext (by simp) (by simp))
  have h1 := (((contDiff_contactTube hγ).differentiable (by simp)
    (t + 0 * p.1, ⟨0 * p.2.re, 0 * p.2.im⟩)).hasFDerivAt.comp_hasDerivAt 0 hline).deriv
  rw [h0] at h1
  have hs : HasDerivAt (fun s : ℝ => γ (t + s * p.1)) (p.1 • deriv γ t) 0 := by
    have := (hγ.differentiable (by simp) (t + 0 * p.1)).hasDerivAt.scomp (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).mul_const p.1).const_add t)
    rw [one_mul, zero_mul, add_zero] at this
    exact this
  have h2 := (hasDerivAt_contactTube hs.differentiableAt
    ((hasDerivAt_id (0 : ℝ)).mul_const p.2.re) ((hasDerivAt_id (0 : ℝ)).mul_const p.2.im)).deriv
  refine h1.symm.trans (h2.trans ?_)
  rw [hs.deriv]
  refine PiLp.ext fun j => ?_
  fin_cases j <;> simp

/-- Along a transverse curve the differential of the tube is invertible. -/
theorem exists_equiv_contactTube {γ : ℝ → R3} (hγ : ContDiff ℝ ∞ γ) {t : ℝ}
    (h : 0 < deriv γ t 2 - γ t 1 * deriv γ t 0) : ∃ e : (ℝ × ℂ) ≃L[ℝ] R3,
      (e : ℝ × ℂ →L[ℝ] R3) = fderiv ℝ (contactTube γ) (t, 0) := by
  have hinj : Function.Injective (fderiv ℝ (contactTube γ) (t, 0) : ℝ × ℂ →ₗ[ℝ] R3) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have hp' := (fderiv_contactTube hγ t p).symm.trans hp
    have h0 : p.1 * deriv γ t 0 + p.2.re = 0 := congrArg (fun v : R3 => v 0) hp'
    have h1 : p.1 * deriv γ t 1 + p.2.im = 0 := congrArg (fun v : R3 => v 1) hp'
    have h2 : p.1 * deriv γ t 2 + γ t 1 * p.2.re = 0 := congrArg (fun v : R3 => v 2) hp'
    have h3 : p.1 = 0 := (mul_eq_zero.1 (show p.1 * (deriv γ t 2 - γ t 1 * deriv γ t 0) = 0 by
      linear_combination h2 - γ t 1 * h0)).resolve_right h.ne'
    rw [h3, zero_mul, zero_add] at h0 h1
    exact Prod.ext h3 (Complex.ext h0 h1)
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ R3 := by
    rw [Module.finrank_prod, Module.finrank_self, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin]
  exact ⟨(LinearMap.linearEquivOfInjective _ hinj hfin).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun p => rfl⟩

/-- The positive solution of the equation `N ρ² = 2 g ρ + 2 f`. -/
theorem quadratic {N g f : ℝ} (hN : 0 < N) (hf : 0 ≤ f) :
    0 ≤ (g + √(g ^ 2 + 2 * N * f)) / N ∧ N * ((g + √(g ^ 2 + 2 * N * f)) / N) ^ 2 =
      2 * g * ((g + √(g ^ 2 + 2 * N * f)) / N) + 2 * f := by
  have h0 : 0 ≤ 2 * N * f := by positivity
  have h1 : √(g ^ 2 + 2 * N * f) ^ 2 = g ^ 2 + 2 * N * f := sq_sqrt (by positivity)
  have h2 : |g| ≤ √(g ^ 2 + 2 * N * f) := abs_le_sqrt (by linarith)
  refine ⟨div_nonneg (by linarith [neg_abs_le g]) hN.le, ?_⟩
  generalize √(g ^ 2 + 2 * N * f) = R at h1
  field_simp
  linear_combination h1

/-- **A curve that turns fast around a transverse link is Legendrian.** -/
theorem exists_turning {L : Link (𝓡 3) R3 n}
    (hL : ∀ i t, 0 < deriv (L i) t 2 - L i t 1 * deriv (L i) t 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Fin n → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (v i)) ∧ (∀ i, Function.Periodic (v i) (2 * π)) ∧
      (∀ i t, ‖v i t‖ < ε) ∧ ∀ i t, deriv (fun s => contactTube (L i) (s, v i s)) t 2 =
        contactTube (L i) (t, v i t) 1 * deriv (fun s => contactTube (L i) (s, v i s)) t 0 := by
  have hd : ∀ i (j : Fin 3), ContDiff ℝ ∞ fun t => deriv (L i) t j := fun i j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (contDiff_infty_iff_deriv.1 (L.contDiff i)).2
  have hx : ∀ i (j : Fin 3), ContDiff ℝ ∞ fun t => L i t j := fun i j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (L.contDiff i)
  have hper : ∀ i, Function.Periodic (deriv (L i)) (2 * π) := fun i =>
    Link.deriv_periodic_of_periodic (L.periodic i)
  obtain ⟨F, hF, hfF⟩ := exists_forall_le
    (f := fun i t => deriv (L i) t 2 - L i t 1 * deriv (L i) t 0)
    (fun i => ((hd i 2).sub ((hx i 1).mul (hd i 0))).continuous)
    fun i t => by simp only [L.periodic i t, hper i t]
  obtain ⟨G, hG, hgG⟩ := exists_forall_le (f := fun i t => |deriv (L i) t 1| + |deriv (L i) t 0|)
    (fun i => (hd i 1).continuous.abs.add (hd i 0).continuous.abs)
    fun i t => by simp only [hper i t]
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * G + 2 * F / ε) / ε)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  set f : Fin n → ℝ → ℝ := fun i t => deriv (L i) t 2 - L i t 1 * deriv (L i) t 0
  set g : Fin n → ℝ → ℝ := fun i t =>
    Real.cos (N * t) * deriv (L i) t 1 + Real.sin (N * t) * deriv (L i) t 0
  set ρ : Fin n → ℝ → ℝ := fun i t => (g i t + √(g i t ^ 2 + 2 * N * f i t)) / N
  have hcos : ContDiff ℝ ∞ fun t : ℝ => Real.cos (N * t) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsin : ContDiff ℝ ∞ fun t : ℝ => Real.sin (N * t) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := fun i => (hd i 2).sub ((hx i 1).mul (hd i 0))
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i => (hcos.mul (hd i 1)).add (hsin.mul (hd i 0))
  have hpos : ∀ i t, 0 < g i t ^ 2 + 2 * N * f i t := fun i t =>
    add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos (by positivity) (hL i t))
  have hρ : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i => ((hg i).add
    ((((hg i).pow 2).add (contDiff_const.mul (hf i))).sqrt fun t => (hpos i t).ne')).div_const _
  have hq : ∀ i t, 0 ≤ ρ i t ∧ N * ρ i t ^ 2 = 2 * g i t * ρ i t + 2 * f i t := fun i t =>
    quadratic hN0 (hL i t).le
  have hc : ∀ t : ℝ, Real.cos (N * (t + 2 * π)) = Real.cos (N * t) := fun t => by
    rw [mul_add, Real.cos_add_nat_mul_two_pi]
  have hs : ∀ t : ℝ, Real.sin (N * (t + 2 * π)) = Real.sin (N * t) := fun t => by
    rw [mul_add, Real.sin_add_nat_mul_two_pi]
  refine ⟨fun i t => ⟨ρ i t * Real.cos (N * t), -(ρ i t * Real.sin (N * t))⟩, fun i => ?_,
    fun i t => ?_, fun i t => ?_, fun i t => ?_⟩
  · exact Complex.equivRealProdCLM.symm.contDiff.comp
      (((hρ i).mul hcos).prodMk ((hρ i).mul hsin).neg)
  · simp only [ρ, g, f, hc, hs, L.periodic i t, hper i t]
  · have hn : ‖(⟨ρ i t * Real.cos (N * t), -(ρ i t * Real.sin (N * t))⟩ : ℂ)‖ = ρ i t := by
      refine (sq_eq_sq₀ (norm_nonneg _) (hq i t).1).1 ?_
      rw [Complex.sq_norm, Complex.normSq_mk]
      linear_combination ρ i t ^ 2 * Real.cos_sq_add_sin_sq (N * t)
    rw [hn]
    by_contra! h
    have h1 : g i t ≤ G := by
      refine le_trans ?_ (hgG i t)
      have hc1 := abs_mul (Real.cos (N * t)) (deriv (L i) t 1)
      have hs1 := abs_mul (Real.sin (N * t)) (deriv (L i) t 0)
      exact add_le_add ((le_abs_self _).trans (hc1.trans_le
        (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))))
        ((le_abs_self _).trans (hs1.trans_le
        (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))))
    have h2 : 2 * G + 2 * F / ε < N * ε := (div_lt_iff₀ hε).1 hN
    have h3 : 2 * F / ε * ε = 2 * F := div_mul_cancel₀ _ hε.ne'
    have h4 : 0 < 2 * F / ε := by positivity
    have h5 : 0 < ρ i t := hε.trans_le h
    nlinarith [(hq i t).2, hfF i t, mul_le_mul_of_nonneg_left h hN0.le,
      mul_le_mul_of_nonneg_right h1 h5.le, mul_le_mul_of_nonneg_left h h4.le]
  · have h1 : HasDerivAt (ρ i) (deriv (ρ i) t) t := ((hρ i).differentiable (by simp) t).hasDerivAt
    have h2 := (hasDerivAt_contactTube ((L.contDiff i).differentiable (by simp) t)
      (h1.mul (hasDerivAt_cos_mul N t)) (h1.mul (hasDerivAt_sin_mul N t)).neg).deriv
    have h3 := congrArg (fun v : R3 => v 0) h2
    have h4 := congrArg (fun v : R3 => v 2) h2
    refine h4.trans (.trans ?_ (congrArg (_ * ·) h3.symm))
    change deriv (L i) t 2 + (deriv (L i) t 1 * (ρ i t * Real.cos (N * t)) + L i t 1 *
        (deriv (ρ i) t * Real.cos (N * t) + ρ i t * -(N * Real.sin (N * t)))) +
        ((deriv (ρ i) t * Real.cos (N * t) + ρ i t * -(N * Real.sin (N * t))) *
          -(ρ i t * Real.sin (N * t)) + ρ i t * Real.cos (N * t) *
          -(deriv (ρ i) t * Real.sin (N * t) + ρ i t * (N * Real.cos (N * t)))) / 2 =
      (L i t 1 + -(ρ i t * Real.sin (N * t))) * (deriv (L i) t 0 +
        (deriv (ρ i) t * Real.cos (N * t) + ρ i t * -(N * Real.sin (N * t))))
    have h5 : N * ρ i t ^ 2 = 2 * (Real.cos (N * t) * deriv (L i) t 1 +
      Real.sin (N * t) * deriv (L i) t 0) * ρ i t +
        2 * (deriv (L i) t 2 - L i t 1 * deriv (L i) t 0) := (hq i t).2
    linear_combination -h5 / 2 - N * ρ i t ^ 2 / 2 * Real.cos_sq_add_sin_sq (N * t)

/-- **Every link in three-space is isotopic to a Legendrian link.** -/
theorem exists_isotopicB_isLegendrian (L : Link (𝓡 3) R3 n) :
    ∃ L' : Link (𝓡 3) R3 n, L.IsotopicB L' ∧ L'.IsLegendrian := by
  obtain ⟨K, hLK, hK⟩ := exists_isotopicB_transverse L
  obtain ⟨ε, hε, -, T, hT⟩ := Tube.exists_eq_comp_univBall K (fun i => contactTube (K i))
    (fun i => contDiff_contactTube (K.contDiff i))
    (fun i t z => by simp only [contactTube, K.periodic i t])
    (fun i t => PiLp.ext fun j => by fin_cases j <;> simp [contactTube])
    (fun i t => exists_equiv_contactTube (K.contDiff i) (hK i t)) one_pos
  obtain ⟨v, hv, hper, hlt, hleg⟩ := exists_turning hK hε
  have hball : ∀ i t, v i t ∈ Metric.ball (0 : ℂ) ε := fun i t => by
    simpa using hlt i t
  obtain ⟨L', hKL', hL'⟩ := exists_isotopicB_section T
    (w := fun i t => (OpenPartialHomeomorph.univBall (0 : ℂ) ε).symm (v i t))
    (fun i => OpenPartialHomeomorph.contDiffOn_univBall_symm.comp_contDiff (hv i) (hball i))
    fun i t => by simp only [hper i t]
  have h : ∀ i, (L' i : ℝ → R3) = fun t => contactTube (K i) (t, v i t) := fun i => by
    funext t
    rw [hL', hT, OpenPartialHomeomorph.right_inv]
    rw [OpenPartialHomeomorph.univBall_target _ hε]
    exact hball i t
  exact ⟨L', hLK.trans hKL', fun i t => by rw [h i]; exact hleg i t⟩

end Checks.LegendrianLinks
