/-
The potentials of normal forms on the triangle: a convex set of fields bounded after weighting.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Corner
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Setting
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Potentials
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Potentials on the triangle with given ends

The potentials with given ends at the three corners form a convex set.  Each of them is bounded
after multiplication by the weight, so the segment between two of them is a path continuous in the
cylindrical coordinates of the corners, and some of them are constant near the corners.

## Main definitions

* `FarFloer.Signs.IsTriangleStaticPotential`: a potential that is constant near the corners.

## Main results

* `FarFloer.Signs.convex_isTrianglePotential`: the set is convex.
* `FarFloer.Signs.IsTrianglePotential.exists_bound`: its members are bounded after weighting.
* `FarFloer.Signs.exists_static_trianglePotential`: it has members constant near the corners.
* `FarFloer.Signs.isTriangleSupContinuous_segment`: segments are continuous paths.
-/

open scoped ContDiff Topology ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis.Orientation Complex
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerCoordinate
  cornerDerivative scaleBy halfPlanePoint one_lt_norm_halfPlanePoint norm_halfPlanePoint
  add_one_ne_zero sub_one_ne_zero exists_forall_norm_cornerPoint_lt)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b c : Fin d → ℝ} {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- In the structure `i` an endomorphism `z` is the multiplication by `z`. -/
theorem scaleBy_mulI_apply (z : ℂ) (v : Fin d → ℂ) :
    scaleBy z (FloerAnalysis.Gauge.mulI d) v = z • v := by
  ext k
  simp [scaleBy, FloerAnalysis.Gauge.mulI, Complex.ext_iff, sub_eq_add_neg]

/-- In the coordinates of the middle corner a potential is smooth. -/
theorem contDiffOn_cornerPotential (hS : ContDiffOn ℝ ∞ S triangleStrip) :
    ContDiffOn ℝ ∞ (cornerPotential S) (strip ∩ {q : ℝ × ℝ | q.2 < 0}) := by
  have hc : ContDiffOn ℝ ∞ (fun q => conj (cornerDerivative q))
      (strip ∩ {q : ℝ × ℝ | q.2 < 0}) :=
    conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
      (contDiffOn_cornerDerivative.mono inter_subset_right)
  exact (((reCLM.contDiff.comp_contDiffOn hc).smul contDiffOn_const).add
    ((imCLM.contDiff.comp_contDiffOn hc).smul contDiffOn_const)).clm_comp
    (hS.comp (contDiffOn_cornerPoint.mono inter_subset_right)
      fun q hq => (cornerPoint_mem hq.1 hq.2).1)

/-- A combination of two functions that are smooth near an end and have constant limits there has
the combined limit. -/
theorem convergesAtEnd_combination_of_tail {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {f g : ℝ × ℝ → F} {l m : F} {σ : ℤˣ} {R : ℝ}
    (hf : ContDiffOn ℝ ∞ f (endRegion σ R)) (hg : ContDiffOn ℝ ∞ g (endRegion σ R))
    (hl : ConvergesAtEnd f (fun _ => l) σ) (hm : ConvergesAtEnd g (fun _ => m) σ) (u v : ℝ) :
    ConvergesAtEnd (fun p => u • f p + v • g p) (fun _ => u • l + v • m) σ :=
  (((endLimit_of_convergesAtEnd hf contDiffOn_const hl).prodMk
    (endLimit_of_convergesAtEnd hg contDiffOn_const hm)).comp_contDiff
      (Φ := fun q : F × F => u • q.1 + v • q.2)
      ((contDiff_fst.const_smul u).add (contDiff_snd.const_smul v))).convergesAtEnd

/-- Far out at the two ends of the strip one is in the triangle. -/
theorem endRegion_one_subset_triangleStrip (σ : ℤˣ) : endRegion σ 1 ⊆ triangleStrip := fun p hp =>
  ⟨hp.1, fun h => by
    have h2 : (1 : ℝ) < ((σ : ℤ) : ℝ) * p.2 := hp.2
    rw [show p.2 = 0 from by simp [mem_singleton_iff.1 h], mul_zero] at h2
    linarith⟩

/-- Early in the middle corner the half strip lies in the domain of its coordinates. -/
theorem endRegion_subset_corner : endRegion (-1) 0 ⊆ strip ∩ {q : ℝ × ℝ | q.2 < 0} :=
  fun p hp => ⟨hp.1, by
    have h : (0 : ℝ) < ((((-1 : ℤˣ) : ℤ)) : ℝ) * p.2 := hp.2
    simpa using h⟩

/-- The potentials with given ends form a convex set. -/
theorem convex_isTrianglePotential (a b c : Fin d → ℝ) :
    Convex ℝ {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) | IsTrianglePotential a b c S} := by
  intro S hS S' hS' u v _ _ huv
  refine ⟨(hS.contDiffOn.const_smul u).add (hS'.contDiffOn.const_smul v), ?_, ?_, ?_⟩
  · have := convergesAtEnd_combination_of_tail
      (hS.contDiffOn.mono (endRegion_one_subset_triangleStrip _))
      (hS'.contDiffOn.mono (endRegion_one_subset_triangleStrip _)) hS.left hS'.left u v
    rwa [← add_smul, huv, one_smul] at this
  · have := convergesAtEnd_combination_of_tail
      ((contDiffOn_cornerPotential hS.contDiffOn).mono endRegion_subset_corner)
      ((contDiffOn_cornerPotential hS'.contDiffOn).mono endRegion_subset_corner)
      hS.corner hS'.corner u v
    rw [← add_smul, huv, one_smul] at this
    convert this using 1
    funext q
    exact ContinuousLinearMap.ext fun w => by
      simp [cornerPotential]
  · have := convergesAtEnd_combination_of_tail
      (hS.contDiffOn.mono (endRegion_one_subset_triangleStrip _))
      (hS'.contDiffOn.mono (endRegion_one_subset_triangleStrip _)) hS.right hS'.right u v
    rwa [← add_smul, huv, one_smul] at this

/-- The weight is at most the distance from the origin, and at most one. -/
theorem triangleWeight_le (p : ℝ × ℝ) :
    triangleWeight p ≤ ‖equivRealProd.symm p‖ ∧ triangleWeight p ≤ 1 ∧ 0 ≤ triangleWeight p := by
  refine ⟨Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩, Real.sqrt_le_one.2 ?_, Real.sqrt_nonneg _⟩
  · rw [← normSq_eq_norm_sq, normSq_apply]
    simp [equivRealProd_symm_apply]
    have h := Real.add_one_le_exp (-(p.1 ^ 2 + p.2 ^ 2))
    ring_nf at h ⊢
    linarith
  · linarith [Real.exp_pos (-(p.1 ^ 2 + p.2 ^ 2))]

/-- Before the time `-1` of the middle corner the weight is at most the speed of the coordinates. -/
theorem triangleWeight_cornerPoint_le {q : ℝ × ℝ} (hq : q.2 ≤ -1) :
    triangleWeight (cornerPoint q) ≤ 6 * ‖cornerDerivative q‖ := by
  have hq0 : q.2 < 0 := by linarith
  set w := halfPlanePoint q with hw
  have hn : 5 ≤ ‖w‖ := by
    rw [hw, norm_halfPlanePoint]
    nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ -(Real.pi * q.2) by
      nlinarith [Real.pi_pos]),
      Real.pi_gt_three, mul_le_mul_of_nonneg_left hq Real.pi_pos.le]
  have hp := add_one_ne_zero hq0
  have hp1 : ‖w‖ - 1 ≤ ‖w + 1‖ := by simpa using norm_sub_norm_le w (-1)
  have hsmall : ‖-2 / (w + 1)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_neg, Complex.norm_two, div_le_iff₀ (show 0 < ‖w + 1‖ by linarith)]
    linarith
  have hlog : ‖log ((w - 1) / (w + 1))‖ ≤ 3 / ‖w + 1‖ := by
    rw [show (w - 1) / (w + 1) = 1 + -2 / (w + 1) by rw [one_add_div hp]; ring]
    refine (norm_log_one_add_half_le_self hsmall).trans_eq ?_
    rw [norm_div, norm_neg, Complex.norm_two]
    ring
  refine (triangleWeight_le _).1.trans ?_
  rw [cornerPoint, Equiv.symm_apply_apply, norm_div, norm_mul, norm_I, one_mul,
    norm_real, Real.norm_of_nonneg Real.pi_pos.le, cornerDerivative, norm_div, norm_mul,
    Complex.norm_two]
  rw [← hw, show w ^ 2 - 1 = (w - 1) * (w + 1) by ring, norm_mul]
  have hw0 : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_one_ne_zero hq0)
  have hp0 : 0 < ‖w + 1‖ := norm_pos_iff.2 hp
  have hm : ‖w - 1‖ ≤ ‖w‖ + 1 := by simpa using norm_sub_le w 1
  refine (div_le_self (norm_nonneg _) (by linarith [Real.pi_gt_three])).trans (hlog.trans ?_)
  rw [mul_div_assoc', div_le_div_iff₀ hp0 (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hm hp0.le, mul_le_mul_of_nonneg_right hn hp0.le]

/-- A potential is bounded after multiplication by the weight. -/
theorem IsTrianglePotential.exists_bound (hS : IsTrianglePotential a b c S) :
    ∃ C, ∀ p ∈ triangleStrip, ‖triangleWeight p • S p‖ ≤ C := by
  have tail : ∀ {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {l} {σ : ℤˣ},
      ConvergesAtEnd f (fun _ => l) σ →
        ∃ C R : ℝ, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 → ‖f p‖ ≤ C := by
    intro f l σ h
    obtain ⟨δ, hδ, C, R, hC⟩ := h 0
    refine ⟨|C| + ‖l‖, R, fun p hp hR => ?_⟩
    have h0 := hC p hp hR
    rw [norm_iteratedFDerivWithin_zero] at h0
    calc ‖f p‖ = ‖(f p - l) + l‖ := by rw [sub_add_cancel]
      _ ≤ ‖f p - l‖ + ‖l‖ := norm_add_le _ _
      _ ≤ |C| + ‖l‖ := by
        gcongr
        exact h0.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le).trans
          (mul_le_of_le_one_right (abs_nonneg _)
            (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg p.2]))))
  obtain ⟨C₁, R₁, h₁⟩ := tail hS.left
  obtain ⟨C₂, R₂, h₂⟩ := tail hS.corner
  obtain ⟨C₃, R₃, h₃⟩ := tail hS.right
  obtain ⟨ε, hε, hε2, hlt⟩ := exists_cornerCoordinate_lt (max R₂ 1)
  set K : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc (-|R₁|) |R₃|) ∩ {p | ε ≤ ‖p‖} with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hKs : K ⊆ triangleStrip := fun p hp => ⟨⟨hp.1.1, mem_univ _⟩, fun h => by
    have h' : ε ≤ ‖p‖ := hp.2
    rw [mem_singleton_iff.1 h, norm_zero] at h'
    linarith⟩
  obtain ⟨C₀, h₀⟩ := hKc.exists_bound_of_continuousOn (hS.contDiffOn.continuousOn.mono hKs)
  refine ⟨max (max |C₀| |C₁|) (max (6 * |C₂|) |C₃|), fun p hp => ?_⟩
  have hflat : ∀ {C : ℝ}, ‖S p‖ ≤ C → ‖triangleWeight p • S p‖ ≤ |C| := fun h => by
    rw [norm_smul, Real.norm_of_nonneg (triangleWeight_le p).2.2]
    exact (mul_le_of_le_one_left (norm_nonneg _) (triangleWeight_le p).2.1).trans
      (h.trans (le_abs_self _))
  by_cases hn : ‖p‖ < ε
  · have hs : p.1 < 1 / 2 := by
      linarith [(le_abs_self p.1).trans_lt ((norm_fst_le p).trans_lt hn)]
    obtain ⟨hqs, hq0⟩ := cornerCoordinate_mem hp hs
    have hq := hlt p hp hn
    set q := cornerCoordinate p
    have hqp : cornerPoint q = p := cornerPoint_cornerCoordinate hp hs
    have hpot : ‖cornerPotential S q‖ ≤ C₂ := h₂ q hqs (by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      linarith [le_max_left R₂ 1])
    have hcd : (starRingEnd ℂ) (cornerDerivative q) ≠ 0 := by
      simpa using cornerDerivative_ne_zero hq0
    have hb : ‖S p‖ ≤ C₂ / ‖cornerDerivative q‖ :=
      (S p).opNorm_le_bound (div_nonneg ((norm_nonneg _).trans hpot) (norm_nonneg _)) fun v => by
        have h1 := (cornerPotential S q).le_of_opNorm_le hpot v
        rw [cornerPotential, ContinuousLinearMap.comp_apply, scaleBy_mulI_apply, norm_smul,
          RCLike.norm_conj, hqp] at h1
        rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 (cornerDerivative_ne_zero hq0)),
          mul_comm]
        exact h1
    rw [norm_smul, Real.norm_of_nonneg (triangleWeight_le p).2.2, ← hqp]
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    calc _ ≤ 6 * ‖cornerDerivative q‖ * (|C₂| / ‖cornerDerivative q‖) :=
          mul_le_mul (triangleWeight_cornerPoint_le (by linarith [le_max_right R₂ 1]))
            (hqp ▸ hb.trans (by gcongr; exact le_abs_self _)) (norm_nonneg _) (by positivity)
      _ = 6 * |C₂| := by
          field_simp [norm_ne_zero_iff.2 (cornerDerivative_ne_zero hq0)]
  by_cases hl : p.2 < -|R₁|
  · exact (hflat (h₁ p hp.1 (by
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      linarith [le_abs_self R₁]))).trans ((le_max_right _ _).trans (le_max_left _ _))
  by_cases hr : |R₃| < p.2
  · exact (hflat (h₃ p hp.1 (by
      simp only [Units.val_one, Int.cast_one]
      linarith [le_abs_self R₃]))).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact (hflat (h₀ p ⟨⟨hp.1.1, not_lt.1 hl, not_lt.1 hr⟩, not_lt.1 hn⟩)).trans
    ((le_max_left _ _).trans (le_max_left _ _))

/-- The potential is constant beyond the time `R` at the two ends and before the time `-R` of the
middle corner. -/
def IsTriangleStaticPotential (a b c : Fin d → ℝ) (R : ℝ)
    (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  1 ≤ R ∧ ∀ s t : ℝ, (t ≤ -R → S (s, t) = diagI a) ∧ (R ≤ t → S (s, t) = diagI c) ∧
    (s ∈ Icc (0 : ℝ) 1 → t ≤ -R → cornerPotential S (s, t) = diagI b)

/-- A static potential is static beyond a larger time. -/
theorem IsTriangleStaticPotential.mono {R R' : ℝ} (h : IsTriangleStaticPotential a b c R S)
    (hR : R ≤ R') : IsTriangleStaticPotential a b c R' S :=
  ⟨h.1.trans hR, fun s t => ⟨fun ht => (h.2 s t).1 (by linarith),
    fun ht => (h.2 s t).2.1 (by linarith), fun hs ht => (h.2 s t).2.2 hs (by linarith)⟩⟩

/-- There are potentials with given ends that are constant near the corners. -/
theorem exists_static_trianglePotential (a b c : Fin d → ℝ) :
    ∃ R S, IsTrianglePotential a b c S ∧ IsTriangleStaticPotential a b c R S := by
  let χ : ℝ × ℝ → ℝ := fun p => Real.smoothTransition (2 - 16 * (p.1 ^ 2 + p.2 ^ 2))
  let h : ℝ → ℝ := fun t => Real.smoothTransition (t - 1)
  let G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    (scaleBy (conj (cornerDerivative (cornerCoordinate p)))⁻¹ (FloerAnalysis.Gauge.mulI d)).comp
      (diagI b)
  let S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    h (-p.2) • diagI a + h p.2 • diagI c + χ p • G p
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))))
  have hχ0 : ∀ p : ℝ × ℝ, (3 / 8 : ℝ) ≤ |p.1| ∨ (3 / 8 : ℝ) ≤ |p.2| → χ p = 0 := fun p hp =>
    Real.smoothTransition.zero_of_nonpos (by
      rcases hp with hp | hp <;> nlinarith [sq_abs p.1, sq_abs p.2, sq_nonneg p.1, sq_nonneg p.2])
  obtain ⟨R₀, hR₀⟩ := exists_forall_norm_cornerPoint_lt (show (0 : ℝ) < 1 / 8 by norm_num)
  set R := max R₀ 2 with hR
  have hR2 : (2 : ℝ) ≤ R := le_max_right _ _
  have hst : IsTriangleStaticPotential a b c R S := by
    refine ⟨by linarith, fun s t => ⟨fun ht => ?_, fun ht => ?_, fun hs ht => ?_⟩⟩
    · simp [S, h, hχ0 (s, t) (Or.inr (by rw [abs_of_nonpos (by linarith)]; linarith)),
        Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -t - 1 by linarith),
        Real.smoothTransition.zero_of_nonpos (show t - 1 ≤ (0 : ℝ) by linarith)]
      module
    · simp [S, h, hχ0 (s, t) (Or.inr (by rw [abs_of_nonneg (by linarith)]; linarith)),
        Real.smoothTransition.zero_of_nonpos (show -t - 1 ≤ (0 : ℝ) by linarith),
        Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ t - 1 by linarith)]
      module
    · set q : ℝ × ℝ := (s, t)
      have hq : q.2 < 0 := show t < 0 by linarith
      have hn := hR₀ q (show t ≤ -R₀ by linarith [le_max_left R₀ 2])
      have n1 : |(cornerPoint q).1| < 1 / 8 := (norm_fst_le _).trans_lt hn
      have n2 : |(cornerPoint q).2| < 1 / 8 := (norm_snd_le _).trans_lt hn
      have e : S (cornerPoint q) = G (cornerPoint q) := by
        simp [S, h, Real.smoothTransition.zero_of_nonpos (show -(cornerPoint q).2 - 1 ≤ (0 : ℝ) by
            linarith [(abs_lt.1 n2).1]),
          Real.smoothTransition.zero_of_nonpos (show (cornerPoint q).2 - 1 ≤ (0 : ℝ) by
            linarith [(abs_lt.1 n2).2]),
          χ, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 16 *
            ((cornerPoint q).1 ^ 2 + (cornerPoint q).2 ^ 2) by
            nlinarith [sq_abs (cornerPoint q).1, sq_abs (cornerPoint q).2,
              abs_nonneg (cornerPoint q).1, abs_nonneg (cornerPoint q).2])]
        module
      have hc : conj (cornerDerivative q) ≠ 0 := by simpa using cornerDerivative_ne_zero hq
      refine ContinuousLinearMap.ext fun v => ?_
      simp only [cornerPotential, e, G, ContinuousLinearMap.comp_apply,
        ContactIndependence.cornerCoordinate_cornerPoint hq hs, scaleBy_mulI_apply, smul_smul,
        mul_inv_cancel₀ hc, one_smul]
  have hsm : ContDiffOn ℝ ∞ S triangleStrip := by
    intro p hp
    have hh : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ∞ f → ∀ l : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
        ContDiffWithinAt ℝ ∞ (fun q => h (f q) • l) triangleStrip p := fun f hf l =>
      (((Real.smoothTransition.contDiff.comp (hf.sub contDiff_const)).smul
        contDiff_const)).contDiffWithinAt
    refine ((hh _ contDiff_snd.neg _).add (hh _ contDiff_snd _)).add ?_
    rcases lt_or_ge p.1 (1 / 2) with hs | hs
    · have hU : triangleStrip ∩ {p : ℝ × ℝ | p.1 < 1 / 2} ∈ 𝓝[triangleStrip] p :=
        inter_mem_nhdsWithin _ ((isOpen_Iio.preimage continuous_fst).mem_nhds hs)
      have hc : ContDiffOn ℝ ∞ (fun q => (conj (cornerDerivative (cornerCoordinate q)))⁻¹)
          (triangleStrip ∩ {p : ℝ × ℝ | p.1 < 1 / 2}) :=
        (conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
          (contDiffOn_cornerDerivative.comp contDiffOn_cornerCoordinate
            fun q hq => (cornerCoordinate_mem hq.1 hq.2).2)).inv fun q hq => by
          simpa using cornerDerivative_ne_zero (cornerCoordinate_mem hq.1 hq.2).2
      exact (hχ.contDiffOn.smul
        ((((reCLM.contDiff.comp_contDiffOn hc).smul contDiffOn_const).add
          ((imCLM.contDiff.comp_contDiffOn hc).smul contDiffOn_const)).clm_comp contDiffOn_const)
        p ⟨hp, hs⟩).mono_of_mem_nhdsWithin hU
    · refine (contDiffWithinAt_const (c := (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))))
        |>.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds ((isOpen_Ioi.preimage continuous_fst).mem_nhds
          (show p ∈ Prod.fst ⁻¹' Ioi (3 / 8 : ℝ) from show (3 / 8 : ℝ) < p.1 by
            linarith))] with q hq
        rw [hχ0 q (Or.inl ((le_of_lt (show (3 / 8 : ℝ) < q.1 from hq)).trans (le_abs_self _)))]
        module
      · rw [hχ0 p (Or.inl ((show (3 / 8 : ℝ) ≤ p.1 by linarith).trans (le_abs_self _)))]
        module
  refine ⟨R, S, ⟨hsm, ?_, ?_, ?_⟩, hst⟩
  · refine convergesAtEnd_congr_tail
      ((EndLimit.const (diagI a) (-1)).convergesAtEnd) (R₀ := R) fun q _ hq => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hq
    exact (hst.2 q.1 q.2).1 (by linarith)
  · refine convergesAtEnd_congr_tail
      ((EndLimit.const (diagI b) (-1)).convergesAtEnd) (R₀ := R) fun q hs hq => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at hq
    exact (hst.2 q.1 q.2).2.2 hs.1 (by linarith)
  · refine convergesAtEnd_congr_tail
      ((EndLimit.const (diagI c) 1).convergesAtEnd) (R₀ := R) fun q _ hq => ?_
    simp only [Units.val_one, Int.cast_one] at hq
    exact (hst.2 q.1 q.2).2.1 (by linarith)

/-- The segment between two potentials bounded after weighting is continuous, also when it is run
through by a continuous function of the parameter. -/
theorem isTriangleSupContinuous_segment {P : Type*} [TopologicalSpace P] {K : Set P} {u : P → ℝ}
    (hu : ContinuousOn u K) (hS : IsTrianglePotential a b c S)
    (hS' : IsTrianglePotential a b c S') :
    IsTriangleSupContinuous (fun τ p => (1 - u τ) • S p + u τ • S' p) K := by
  obtain ⟨C, hC⟩ := hS.exists_bound
  obtain ⟨C', hC'⟩ := hS'.exists_bound
  intro τ₀ hτ₀ ε hε
  filter_upwards [(hu τ₀ hτ₀).eventually (Metric.ball_mem_nhds (u τ₀)
    (show 0 < ε / (|C| + |C'| + 1) by positivity))] with τ hτ p hp
  replace hτ : |u τ - u τ₀| < ε / (|C| + |C'| + 1) := hτ
  rw [show (1 - u τ) • S p + u τ • S' p - ((1 - u τ₀) • S p + u τ₀ • S' p) =
    (u τ - u τ₀) • (S' p - S p) by module, smul_comm, norm_smul,
    Real.norm_eq_abs, smul_sub]
  calc |u τ - u τ₀| * ‖triangleWeight p • S' p - triangleWeight p • S p‖
      ≤ ε / (|C| + |C'| + 1) * (|C| + |C'| + 1) :=
        mul_le_mul hτ.le ((norm_sub_le _ _).trans (by
          linarith [hC p hp, hC' p hp, le_abs_self C, le_abs_self C']))
          (norm_nonneg _) (by positivity)
    _ = ε := div_mul_cancel₀ _ (by positivity)

end FarFloer.Signs
