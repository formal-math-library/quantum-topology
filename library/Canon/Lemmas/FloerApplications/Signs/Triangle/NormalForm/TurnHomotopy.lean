/-
Orientations of normal forms on the triangle see only the limits of a turn.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.SignConstant
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TurnChange
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.ModelSign

/-!
# Homotopies and combinations of turns

A turn depends on the product of the integer and the function alone, and turns by two functions
compose to the turn by their sum.  Two functions with the same affine limits at the three corners
agree on the edges, the segment between them consists of turns with these limits, and so an
orientation reads the same after either of them.

## Main results

* `FarFloer.Signs.IsTurnPhase.combination`: integral combinations of the functions of turns.
* `FarFloer.Signs.phasePotential_smul`, `FarFloer.Signs.phasePotential_add`: the turned potentials.
* `FarFloer.Signs.IsTurnPhase.edge_eq`: the values on the edges are fixed by the limits.
* `FarFloer.Signs.IsTurnPhase.sign_eq`: so is the effect on orientations.
-/

open scoped ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis.Orientation Complex
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint scaleBy)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {φ φ' : ℝ × ℝ → ℝ} {l m r l' m' r' : ℤ × ℤ} {k : ℤ}

/-- The turn by `k` of `φ` is the simple turn by the multiple. -/
theorem phaseField_smul (φ : ℝ × ℝ → ℝ) (k : ℤ) :
    (phaseField φ k : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
      phaseField (fun p => k * φ p) 1 := by
  funext p
  ext v i
  simp only [phaseField, FloerAnalysis.TR.endRotation_apply, shiftEnd, Pi.zero_apply]
  split
  · congr 2
    push_cast
    ring
  · simp

/-- The turned potential depends on the product alone. -/
theorem phasePotential_smul (φ : ℝ × ℝ → ℝ) (k : ℤ)
    (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    phasePotential φ k S = phasePotential (fun p => k * φ p) 1 S := by
  have h : (phaseField φ (-k) : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
      phaseField (fun p => k * φ p) (-1) := by
    rw [phaseField_smul φ, phaseField_smul _ (-1)]
    simp
  funext p
  simp only [phasePotential, h, phaseField_smul φ k]

/-- Turns by two functions compose to the turn by the sum. -/
theorem phaseField_add (φ φ' : ℝ × ℝ → ℝ) (k : ℤ) (p : ℝ × ℝ) :
    (phaseField (fun q => φ q + φ' q) k p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =
      phaseField φ k p * phaseField φ' k p := by
  ext v i
  simp only [phaseField, FloerAnalysis.TR.endRotation_apply, mul_apply_eq_comp, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- The rate is additive. -/
theorem phaseRate_add {p : ℝ × ℝ} (hφ : DifferentiableWithinAt ℝ φ strip p)
    (hφ' : DifferentiableWithinAt ℝ φ' strip p) (hp : p ∈ strip) :
    phaseRate (fun q => φ q + φ' q) p = phaseRate φ p + phaseRate φ' p := by
  simp [phaseRate, fderivWithin_fun_add (FloerAnalysis.TR.uniqueDiffOn_strip p hp) hφ hφ',
    Complex.ext_iff]

/-- A function smooth on the triangle is differentiable there within the strip. -/
theorem differentiableWithinAt_of_contDiffOn (hφ : ContDiffOn ℝ ∞ φ triangleStrip) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) : DifferentiableWithinAt ℝ φ strip p :=
  (differentiableWithinAt_inter (isOpen_compl_singleton.mem_nhds hp.2)).1
    ((hφ p hp).differentiableWithinAt (by simp))

/-- On the first coordinate a turn commutes with the generator of the turns. -/
theorem phaseField_diagI (φ : ℝ × ℝ → ℝ) (k l : ℤ) (p : ℝ × ℝ) (v : Fin d → ℂ) :
    phaseField φ k p (diagI (shiftEnd l (0 : Fin d → ℝ)) v) =
      diagI (shiftEnd l (0 : Fin d → ℝ)) (phaseField φ k p v) := by
  funext i
  simp [phaseField, diagI]
  ring

/-- A turn commutes with complex factors. -/
theorem phaseField_smul_complex (φ : ℝ × ℝ → ℝ) (k : ℤ) (p : ℝ × ℝ) (z : ℂ) (v : Fin d → ℂ) :
    phaseField φ k p (z • v) = z • phaseField φ k p v := by
  funext i
  simp [phaseField]
  ring

/-- Turning by two functions in turn is turning by their sum. -/
theorem phasePotential_add (hφ : ContDiffOn ℝ ∞ φ triangleStrip)
    (hφ' : ContDiffOn ℝ ∞ φ' triangleStrip) (k : ℤ) {p : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    phasePotential (fun q => φ q + φ' q) k S p =
      phasePotential φ' k (phasePotential φ k S) p := by
  have e : ∀ v : Fin d → ℂ, phaseField (fun q => φ q + φ' q) (-k) p v =
      phaseField φ' (-k) p (phaseField φ (-k) p v) := fun v => by
    rw [show (fun q => φ q + φ' q) = fun q => φ' q + φ q from funext fun q => add_comm _ _,
      phaseField_add, mul_apply_eq_comp]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [phasePotential_eq (hφ.add hφ') k hp, phasePotential_eq hφ' k hp,
    phasePotential_eq hφ k hp]
  simp only [add_apply, ContinuousLinearMap.comp_apply, e, phaseField_add φ φ' k,
    mul_apply_eq_comp, map_add, scaleBy_mulI_apply, phaseRate_add
      (differentiableWithinAt_of_contDiffOn hφ hp) (differentiableWithinAt_of_contDiffOn hφ' hp)
      hp.1, add_smul]
  rw [phaseField_smul_complex, phaseField_diagI φ' (-k), (phaseField_neg φ' k p _).1]
  abel

/-- An affine combination of limits is the limit of the combination. -/
theorem endLimit_combination {f g : ℝ × ℝ → ℝ} {σ : ℤˣ} {n n' : ℤ × ℤ} (u v : ℤ)
    (hf : EndLimit f (fun s => (n.1 : ℝ) * s + n.2) σ)
    (hg : EndLimit g (fun s => (n'.1 : ℝ) * s + n'.2) σ) :
    EndLimit (fun p => u * f p + v * g p)
      (fun s => ((u * n.1 + v * n'.1 : ℤ) : ℝ) * s + ((u * n.2 + v * n'.2 : ℤ) : ℝ)) σ :=
  ((hf.prodMk hg).comp_contDiff (Φ := fun x : ℝ × ℝ => (u : ℝ) * x.1 + (v : ℝ) * x.2)
    ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd))).congr_limit
      fun s _ => by push_cast; ring

namespace IsTurnPhase

/-- Integral combinations of the functions of turns. -/
theorem combination (h : IsTurnPhase φ l m r) (h' : IsTurnPhase φ' l' m' r') (u v : ℤ) :
    IsTurnPhase (fun p => u * φ p + v * φ' p) (u • l + v • l') (u • m + v • m')
      (u • r + v • r') := by
  refine ⟨(contDiffOn_const.mul h.contDiffOn).add (contDiffOn_const.mul h'.contDiffOn),
    fun p hp he => ?_, ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := h.edge p hp he
    obtain ⟨n', hn'⟩ := h'.edge p hp he
    exact ⟨u * n + v * n', by rw [hn, hn']; push_cast; ring⟩
  all_goals simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · exact endLimit_combination u v h.left h'.left
  · exact endLimit_combination u v h.corner h'.corner
  · exact endLimit_combination u v h.right h'.right

/-- A function with whole values on a connected set is constant there. -/
theorem eq_of_forall_int {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {f : X → ℝ} (hf : ContinuousOn f s) (hZ : ∀ x ∈ s, ∃ n : ℤ, f x = n) {x y : X} (hx : x ∈ s)
    (hy : y ∈ s) : f x = f y := by
  choose! g hg using hZ
  have hgc : ContinuousOn g s :=
    Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff.2
      (hf.congr fun z hz => (hg z hz).symm)
  rw [hg x hx, hg y hy, hs.constant hgc hx hy]

/-- A whole number that a limit zero allows is zero. -/
theorem exists_lt_one_of_endLimit {f : ℝ × ℝ → ℝ} {σ : ℤˣ} (h : EndLimit f (fun _ => 0) σ) :
    ∃ R : ℝ, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → |f p| < 1 := by
  obtain ⟨δ, hδ, C, R, hC⟩ := h.convergesAtEnd 0
  refine ⟨max R ((|C| + 1) / δ), fun p hp hR => ?_⟩
  have h0 := hC p hp ((le_max_left _ _).trans hR)
  rw [norm_iteratedFDerivWithin_zero, sub_zero, Real.norm_eq_abs] at h0
  have hb : (|C| + 1) / δ ≤ |p.2| := (le_max_right _ _).trans
    (hR.trans ((le_abs_self _).trans_eq (by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp)))
  rw [div_le_iff₀ hδ] at hb
  have he : Real.exp (-(δ * |p.2|)) * (δ * |p.2| + 1) ≤ 1 := by
    calc Real.exp (-(δ * |p.2|)) * (δ * |p.2| + 1)
        ≤ Real.exp (-(δ * |p.2|)) * Real.exp (δ * |p.2|) :=
          mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine h0.trans_lt ?_
  rw [show -δ * |p.2| = -(δ * |p.2|) by ring]
  nlinarith [Real.exp_pos (-(δ * |p.2|)), le_abs_self C, abs_nonneg C]

variable (h : IsTurnPhase φ l m r) (h' : IsTurnPhase φ' l m r)
include h h'

/-- **The limits fix the values on the edges.** -/
theorem edge_eq {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (he : p.1 = 0 ∨ p.1 = 1) : φ' p = φ p := by
  have hD := h'.combination h 1 (-1)
  simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, one_smul, neg_smul, add_neg_cancel,
    ← sub_eq_add_neg] at hD
  set D := fun q => φ' q - φ q with hDdef
  have hkey : ∀ (σ : ℤˣ) (s : ℝ) (I : Set ℝ), (s = 0 ∨ s = 1) → IsPreconnected I →
      (∀ t ∈ I, (s, t) ∈ triangleStrip) → (∀ R : ℝ, ∃ t ∈ I, R ≤ ((σ : ℤ) : ℝ) * t) →
      EndLimit D (fun _ => 0) σ → ∀ t ∈ I, D (s, t) = 0 := by
    intro σ s I hs hI hm hfar hlim t ht
    obtain ⟨R, hR⟩ := exists_lt_one_of_endLimit hlim
    obtain ⟨t', ht', hR'⟩ := hfar R
    have e := eq_of_forall_int (f := fun u => D (s, u)) hI
      (hD.contDiffOn.continuousOn.comp (by fun_prop) hm)
      (fun u hu => hD.edge _ (hm u hu) hs) ht ht'
    obtain ⟨n, hn⟩ := hD.edge _ (hm t' ht') hs
    have h1 := hR _ (hm t' ht').1 hR'
    rw [hn, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, ← Int.cast_abs, Int.cast_lt] at h1
    rw [show n = 0 from Int.abs_lt_one_iff.1 h1, Int.cast_zero] at hn
    exact e.trans hn
  have hl : EndLimit D (fun _ => 0) (-1) := hD.left.congr_limit fun s _ => by simp
  have hr : EndLimit D (fun _ => 0) 1 := hD.right.congr_limit fun s _ => by simp
  have hone : ∀ t : ℝ, ((1 : ℝ), t) ∈ triangleStrip := fun t =>
    ⟨⟨by simp, mem_univ _⟩, fun e => by simpa using congrArg Prod.fst (mem_singleton_iff.1 e)⟩
  have hzero : ∀ t : ℝ, t ≠ 0 → ((0 : ℝ), t) ∈ triangleStrip := fun t ht =>
    ⟨⟨by simp, mem_univ _⟩, fun e => ht (by simpa using congrArg Prod.snd (mem_singleton_iff.1 e))⟩
  obtain ⟨s, t⟩ := p
  refine sub_eq_zero.1 ?_
  show D (s, t) = 0
  rcases he with he | he <;> simp only at he <;> subst he
  · have ht : t ≠ 0 := fun e => hp.2 (by simp [e])
    rcases ht.lt_or_gt with ht | ht
    · exact hkey (-1) 0 (Iio 0) (Or.inl rfl) isPreconnected_Iio (fun u hu => hzero u hu.ne)
        (fun R => ⟨-(|R| + 1), show -(|R| + 1) < (0 : ℝ) by linarith [abs_nonneg R], by
          simp; linarith [le_abs_self R]⟩) hl t ht
    · exact hkey 1 0 (Ioi 0) (Or.inl rfl) isPreconnected_Ioi
        (fun u hu => hzero u (ne_of_gt hu))
        (fun R => ⟨|R| + 1, show (0 : ℝ) < |R| + 1 by linarith [abs_nonneg R], by
          simp; linarith [le_abs_self R]⟩) hr t ht
  · exact hkey 1 1 univ (Or.inr rfl) isPreconnected_univ (fun u _ => hone u)
      (fun R => ⟨R, mem_univ _, by simp⟩) hr t (mem_univ _)

/-- The segment between two turns with equal limits. -/
theorem segment (τ : ℝ) : IsTurnPhase (fun p => (1 - τ) * φ p + τ * φ' p) l m r := by
  have hlim : ∀ {f g : ℝ × ℝ → ℝ} {σ : ℤˣ} {e : ℝ → ℝ}, EndLimit f e σ → EndLimit g e σ →
      EndLimit (fun p => (1 - τ) * f p + τ * g p) e σ := fun {f g σ e} hf hg =>
    ((hf.prodMk hg).comp_contDiff (Φ := fun x : ℝ × ℝ => (1 - τ) * x.1 + τ * x.2)
      ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd))).congr_limit
        fun s _ => by ring
  refine ⟨(contDiffOn_const.mul h.contDiffOn).add (contDiffOn_const.mul h'.contDiffOn),
    fun p hp he => ?_, hlim h.left h'.left, hlim h.corner h'.corner, hlim h.right h'.right⟩
  obtain ⟨n, hn⟩ := h.edge p hp he
  exact ⟨n, by rw [h.edge_eq h' hp he, hn]; ring⟩

omit h' in
/-- The function of a turn is bounded on the triangle. -/
theorem exists_abs_le : ∃ C : ℝ, ∀ p ∈ triangleStrip, |φ p| ≤ C := by
  obtain ⟨T₁, C₁, -, b₁⟩ := exists_norm_le_of_endLimit h.left
  obtain ⟨T₂, C₂, -, b₂⟩ := exists_norm_le_of_endLimit h.corner
  obtain ⟨T₃, C₃, -, b₃⟩ := exists_norm_le_of_endLimit h.right
  obtain ⟨K, hK, hKs, hcase⟩ := triangle_cases (max (max T₁ T₂) T₃)
  obtain ⟨C₀, b₀⟩ := hK.exists_bound_of_continuousOn (h.contDiffOn.continuousOn.mono hKs)
  refine ⟨max (max C₀ C₁) (max C₂ C₃), fun p hp => ?_⟩
  rcases hcase p hp with hk | hk | ⟨q, hq, -, hqT, rfl⟩
  · exact (b₀ p hk).trans ((le_max_left _ _).trans (le_max_left _ _))
  · rcases le_or_gt 0 p.2 with h0 | h0
    · rw [abs_of_nonneg h0] at hk
      exact (b₃ p hp.1 (by simpa using (le_max_right _ _).trans hk)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    · rw [abs_of_neg h0] at hk
      exact (b₁ p hp.1 (by simpa using (le_max_left _ _).trans ((le_max_left _ _).trans hk))).trans
        ((le_max_right _ _).trans (le_max_left _ _))
  · refine (b₂ q hq ?_).trans ((le_max_left _ _).trans (le_max_right _ _))
    simp
    linarith [le_max_right T₁ T₂, le_max_left (max T₁ T₂) T₃]

/-- The segment gives a uniformly continuous path of turns. -/
theorem isSupContinuous_segment (k : ℤ) :
    IsSupContinuous
      (fun τ => (phaseField (fun p => (1 - τ) * φ p + τ * φ' p) k :
        ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) (Icc (0 : ℝ) 1) := by
  obtain ⟨C, hC⟩ := h.exists_abs_le
  obtain ⟨C', hC'⟩ := h'.exists_abs_le
  set B := |C| + |C'| + |φ' (0, 0) - φ (0, 0)| with hB
  have hd : ∀ p ∈ strip, |φ' p - φ p| ≤ B := fun p hp => by
    by_cases h0 : p ∈ triangleStrip
    · linarith [abs_sub (φ' p) (φ p), hC p h0, hC' p h0, le_abs_self C, le_abs_self C',
        abs_nonneg (φ' (0, 0) - φ (0, 0))]
    · rw [show p = (0, 0) from not_not.1 fun e => h0 ⟨hp, e⟩]
      linarith [abs_nonneg C, abs_nonneg C']
  set A := ‖diagI (shiftEnd k (0 : Fin d → ℝ))‖
  have hlip : ∀ x y : ℝ, ‖FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) x -
      FloerAnalysis.TR.endRotation (shiftEnd k (0 : Fin d → ℝ)) y‖ ≤ A * ‖x - y‖ := by
    intro x y
    refine (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (FloerAnalysis.TR.hasDerivAt_endRotation _ z).hasDerivWithinAt) (fun z _ => ?_)
      (mem_univ y) (mem_univ x)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (norm_phaseField_le (fun _ => z) k (0, 0))).trans_eq (congrArg _ ?_))
    refine ContinuousLinearMap.ext fun v => funext fun i => ?_
    simp [diagI]
  intro τ₀ _ ε hε
  have hpos : 0 < ε / (A * B + 1) := by positivity
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds τ₀ hpos)] with τ hτ p hp
  refine (hlip _ _).trans ?_
  rw [show ((1 - τ) * φ p + τ * φ' p) - ((1 - τ₀) * φ p + τ₀ * φ' p) = (τ - τ₀) * (φ' p - φ p) by
    ring, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ (by positivity)] at hτ
  have hA : 0 ≤ A := norm_nonneg _
  have := mul_le_mul_of_nonneg_left (hd p hp) (mul_nonneg hA (abs_nonneg (τ - τ₀)))
  nlinarith [abs_nonneg (τ - τ₀)]

variable {a b c : Fin d → ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The segment gives a path of potentials that is continuous after weighting. -/
theorem isTriangleSupContinuous_segment (hS : IsTrianglePotential a b c S) (k : ℤ) :
    IsTriangleSupContinuous
      (fun τ => phasePotential (fun p => (1 - τ) * φ p + τ * φ' p) k S) (Icc (0 : ℝ) 1) := by
  obtain ⟨C, hC⟩ := hS.exists_bound
  obtain ⟨C₀, hC₀⟩ := (h.isTrianglePotential (k := k) hS).exists_bound
  obtain ⟨C₁, hC₁⟩ := (h'.isTrianglePotential (k := k) hS).exists_bound
  set B := (|C| + |C₀|) + (|C| + |C₁|)
  intro τ₀ hτ₀ ε hε
  have hδ : 0 < ε / (4 * (|C| + 1)) := by positivity
  filter_upwards [h.isSupContinuous_segment h' (d := d) k τ₀ hτ₀ _ hδ,
    h.isSupContinuous_segment h' (d := d) (-k) τ₀ hτ₀ _ hδ,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds τ₀
      (show 0 < ε / 2 / (B + 1) by positivity))] with τ hP hN hτ p hp
  have hw : 0 ≤ triangleWeight p := (triangleWeight_le p).2.2
  set R₀ := (scaleBy (phaseRate φ p) (FloerAnalysis.Gauge.mulI d)).comp
    (diagI (shiftEnd k (0 : Fin d → ℝ))) with hR₀
  set R₁ := (scaleBy (phaseRate φ' p) (FloerAnalysis.Gauge.mulI d)).comp
    (diagI (shiftEnd k (0 : Fin d → ℝ))) with hR₁
  have hrate : ∀ t : ℝ, (scaleBy (phaseRate (fun q => (1 - t) * φ q + t * φ' q) p)
      (FloerAnalysis.Gauge.mulI d)).comp (diagI (shiftEnd k (0 : Fin d → ℝ))) =
        (1 - t) • R₀ + t • R₁ := fun t => by
    have e : phaseRate (fun q => (1 - t) * φ q + t * φ' q) p =
        ((1 - t : ℝ) : ℂ) * phaseRate φ p + ((t : ℝ) : ℂ) * phaseRate φ' p := by
      have d₀ := (differentiableWithinAt_of_contDiffOn h.contDiffOn hp).const_mul (1 - t)
      have d₁ := (differentiableWithinAt_of_contDiffOn h'.contDiffOn hp).const_mul t
      have hu := FloerAnalysis.TR.uniqueDiffOn_strip p hp.1
      rw [phaseRate_add d₀ d₁ hp.1]
      simp [phaseRate, fderivWithin_const_mul hu
        (differentiableWithinAt_of_contDiffOn h.contDiffOn hp), fderivWithin_const_mul hu
        (differentiableWithinAt_of_contDiffOn h'.contDiffOn hp), Complex.ext_iff]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [hR₀, hR₁, e, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      scaleBy_mulI_apply, add_smul, mul_smul, Complex.coe_smul]
  set P := fun (t : ℝ) (n : ℤ) =>
    (phaseField (fun q => (1 - t) * φ q + t * φ' q) n p : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
  have hconj : ∀ {f : ℝ × ℝ → ℝ}, ‖(phaseField f (-k) p).comp ((S p).comp (phaseField f k p))‖ ≤
      ‖S p‖ := fun {f} =>
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_phaseField_le f (-k) p))).trans
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_phaseField_le f k p)))
  have hwS : triangleWeight p * ‖S p‖ ≤ |C| := by
    have := hC p hp
    rw [norm_smul, Real.norm_of_nonneg hw] at this
    exact this.trans (le_abs_self _)
  have hwR : ∀ {f : ℝ × ℝ → ℝ} {D : ℝ}, ContDiffOn ℝ ∞ f triangleStrip →
      ‖triangleWeight p • phasePotential f k S p‖ ≤ D →
      triangleWeight p * ‖(scaleBy (phaseRate f p) (FloerAnalysis.Gauge.mulI d)).comp
        (diagI (shiftEnd k (0 : Fin d → ℝ)))‖ ≤ |C| + |D| := fun {f D} hf hD => by
    rw [norm_smul, Real.norm_of_nonneg hw, phasePotential_eq hf k hp, add_comm] at hD
    have := mul_le_mul_of_nonneg_left (hconj (f := f)) hw
    have := mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_add ((scaleBy (phaseRate f p) (FloerAnalysis.Gauge.mulI d)).comp
        (diagI (shiftEnd k (0 : Fin d → ℝ))))
        ((phaseField f (-k) p).comp ((S p).comp (phaseField f k p)))) hw
    rw [mul_sub] at this
    linarith [le_abs_self D]
  have hdiff : triangleWeight p * ‖R₁ - R₀‖ ≤ B := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw).trans ?_
    rw [mul_add]
    linarith [hwR h.contDiffOn (hC₀ p hp), hwR h'.contDiffOn (hC₁ p hp)]
  rw [phasePotential_eq (h.segment h' τ).contDiffOn k hp,
    phasePotential_eq (h.segment h' τ₀).contDiffOn k hp, hrate, hrate, norm_smul,
    Real.norm_of_nonneg hw,
    show (P τ (-k)).comp ((S p).comp (P τ k)) + ((1 - τ) • R₀ + τ • R₁) -
        ((P τ₀ (-k)).comp ((S p).comp (P τ₀ k)) + ((1 - τ₀) • R₀ + τ₀ • R₁)) =
      (P τ (-k) - P τ₀ (-k)).comp ((S p).comp (P τ k)) +
        (P τ₀ (-k)).comp ((S p).comp (P τ k - P τ₀ k)) + (τ - τ₀) • (R₁ - R₀) by
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]; module]
  have n₁ : ‖(P τ (-k) - P τ₀ (-k)).comp ((S p).comp (P τ k))‖ ≤
    ε / (4 * (|C| + 1)) / 1 * ‖S p‖ := by
    rw [div_one]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hN p hp.1)
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (norm_phaseField_le _ k p))) (norm_nonneg _) hδ.le)
  have n₂ : ‖(P τ₀ (-k)).comp ((S p).comp (P τ k - P τ₀ k))‖ ≤
      ε / (4 * (|C| + 1)) / 1 * ‖S p‖ := by
    rw [div_one, mul_comm (ε / _)]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (norm_phaseField_le _ (-k) p))).trans
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hP p hp.1) (norm_nonneg _)))
  refine (mul_le_mul_of_nonneg_left (norm_add₃_le) hw).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  rw [Metric.mem_ball, Real.dist_eq] at hτ
  have e₂ : |τ - τ₀| * B ≤ ε / 2 := by
    have hB : 0 ≤ B := by positivity
    rw [lt_div_iff₀ (by positivity)] at hτ
    nlinarith [abs_nonneg (τ - τ₀)]
  have m₁ := (mul_le_mul_of_nonneg_left n₁ hw).trans_eq (show triangleWeight p *
    (ε / (4 * (|C| + 1)) / 1 * ‖S p‖) = ε / (4 * (|C| + 1)) * (triangleWeight p * ‖S p‖) by ring)
  have m₂ := (mul_le_mul_of_nonneg_left n₂ hw).trans_eq (show triangleWeight p *
    (ε / (4 * (|C| + 1)) / 1 * ‖S p‖) = ε / (4 * (|C| + 1)) * (triangleWeight p * ‖S p‖) by ring)
  have m₃ := mul_le_mul_of_nonneg_left hdiff (abs_nonneg (τ - τ₀))
  have m₄ := mul_le_mul_of_nonneg_left hwS hδ.le
  have e₁' : ε / (4 * (|C| + 1)) * |C| + ε / (4 * (|C| + 1)) ≤ ε / 4 := by
    rw [← mul_add_one, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  rw [mul_add, mul_add]
  linarith

/-- **An orientation sees only the limits of a turn.** -/
theorem sign_eq (ha : IsGeneric a) (hb : IsGeneric b) (hc : IsGeneric c)
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}
    (hsgn : IsTriangleModelSign (shiftEnd (k * l.1) a) (shiftEnd (k * m.1) b)
      (shiftEnd (k * r.1) c) sgn)
    (hS : IsTrianglePotential a b c S) {f : StripBorder d} (hf : IsTriangleFraming f S) :
    sgn (phasePotential φ' k S)
        (f.transport (fieldMul (phaseField φ' (-k))) (fieldMul (phaseField φ' k))) =
      sgn (phasePotential φ k S)
        (f.transport (fieldMul (phaseField φ (-k))) (fieldMul (phaseField φ k))) := by
  have key := hsgn.fieldMul_eq (ha.shiftEnd _) (hb.shiftEnd _) (hc.shiftEnd _)
    (S := fun τ => phasePotential (fun p => (1 - τ) * φ p + τ * φ' p) k S)
    (fun τ _ => (h.segment h' τ).isTrianglePotential hS)
    (h.isTriangleSupContinuous_segment h' hS k) (h.isSupContinuous_segment h' k)
    (h.isSupContinuous_segment h' (-k)) f hf.1 hf.2.1
    (fun τ _ => ((h.segment h' τ).change k).isFraming ((h.segment h' τ).intertwines hS ha hb hc) hf)
  simpa using key

end IsTurnPhase

end FarFloer.Signs
