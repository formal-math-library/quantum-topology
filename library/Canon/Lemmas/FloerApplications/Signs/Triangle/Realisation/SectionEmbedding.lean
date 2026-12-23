/-
The good unknowns of the triangle as sections of the strip without the origin.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.EndWeight
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedDecay
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedValues
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedClassical
import Canon.Lemmas.FloerAnalysis.TRI.PunctureCoordinate
import Canon.Lemmas.FloerAnalysis.TRI.GaugeTransfer

/-!
# The good unknowns as sections of class `W^{1,p}`

Deep at the origin the coordinate `y` of the strip without the origin and the coordinate `q` of
the middle corner differ by the holomorphic change `q = y + log (2 - e^{-iπy}) / (iπ)`, with
derivative of modulus at most two.  So good unknowns decay with their derivatives in the
coordinates of the punctured strip, and give sections whose representatives they are.

## Main definitions

* `FarFloer.Signs.triangleSectionEmb`: the good unknowns as sections.

## Main results

* `FarFloer.Signs.hasPuncturedDecay_of_mem`: the decay.
* `FarFloer.Signs.rep_triangleSectionEmb`: a good unknown is its own representative.
-/

open Set Filter MeasureTheory Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FarFloer.ContactIndependence
open scoped ContDiff Real Topology ENNReal

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The coordinate of the middle corner as a function of the coordinate at the puncture. -/
def sideCoordinate (w : ℂ) : ℂ :=
  w + log (2 - cexp (-(π * I * w))) / (π * I)

/-- The exponential of a point is the inverse of its half plane point. -/
theorem cexp_neg_eq_inv (y : ℝ × ℝ) :
    cexp (-(π * I * equivRealProdCLM.symm y)) = (halfPlanePoint y)⁻¹ := by
  rw [← cornerExp_zero, cornerExp, ← Complex.exp_neg, ofReal_zero, zero_mul, sub_zero]

/-- **The two coordinates.**  The change carries early points of the strip to earlier ones of the
strip, the middle corner reads it as the inverse coordinate at the puncture, and its derivative
has modulus at most two. -/
theorem sideCoordinate_spec {y : ℝ × ℝ} (hy : y ∈ strip) (hτ : y.2 < 0) :
    holoMap sideCoordinate y ∈ strip ∧ (holoMap sideCoordinate y).2 ≤ y.2 ∧
      cornerPoint (holoMap sideCoordinate y) = holoMap (cornerInv 0) y ∧
      ∃ c : ℂ, ‖c‖ ≤ 2 ∧ HasFDerivAt (holoMap sideCoordinate) (planeMul c) y := by
  set w := equivRealProdCLM.symm y with hw
  set z := cexp (-(π * I * w)) with hz
  have hzi : z = (halfPlanePoint y)⁻¹ := cexp_neg_eq_inv y
  have hH0 : halfPlanePoint y ≠ 0 := Complex.exp_ne_zero _
  have hπI : (π * I : ℂ) ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  have hz1 : ‖z‖ < 1 := by
    rw [hzi, norm_inv]
    exact inv_lt_one_of_one_lt₀ (one_lt_norm_halfPlanePoint hτ)
  have hre : 0 < (2 - z).re := by
    have := (le_abs_self z.re).trans (abs_re_le_norm z)
    simp only [sub_re, re_ofNat]
    linarith
  have hne : (2 : ℂ) - z ≠ 0 := fun h => by simp [h] at hre
  have hnorm : 1 ≤ ‖(2 : ℂ) - z‖ := by
    have := norm_sub_norm_le (2 : ℂ) z
    rw [Complex.norm_ofNat] at this
    linarith
  set T := sideCoordinate w with hT
  have hexp : cexp (π * I * T) = 2 * halfPlanePoint y - 1 := by
    rw [hT, sideCoordinate, mul_add, mul_div_cancel₀ _ hπI, Complex.exp_add, exp_log hne,
      show cexp (π * I * w) = halfPlanePoint y by
        rw [← cornerExp_zero, cornerExp, ofReal_zero, zero_mul, sub_zero],
      hzi, mul_sub, mul_inv_cancel₀ hH0]
    ring
  have hTre : T.re = y.1 + arg (2 - z) / π := by
    have e : T = w + (-I) * log (2 - z) / π := by
      rw [hT, sideCoordinate, ← hz, mul_comm (π : ℂ) I, div_mul_eq_div_div, div_I]
      ring
    rw [e, add_re, div_ofReal_re]
    simp [hw, log_im]
  have hTim : T.im = y.2 - Real.log ‖(2 : ℂ) - z‖ / π := by
    have e : T = w + (-I) * log (2 - z) / π := by
      rw [hT, sideCoordinate, ← hz, mul_comm (π : ℂ) I, div_mul_eq_div_div, div_I]
      ring
    rw [e, add_im, div_ofReal_im]
    simp [hw, log_re]
    ring
  have harg : |arg (2 - z) / π| < 1 / 2 := by
    rw [abs_div, abs_of_pos Real.pi_pos, div_lt_iff₀ Real.pi_pos]
    have := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
    linarith
  have hmem : T.re ∈ Icc (0 : ℝ) 1 := by
    refine re_mem_of_im_exp_nonneg ?_ ?_ ?_
    · rw [hexp]
      simp [halfPlanePoint_im_nonneg hy]
    · linarith [(abs_lt.1 harg).1, hy.1.1]
    · linarith [(abs_lt.1 harg).2, hy.1.2]
  have hΘ : holoMap sideCoordinate y = (T.re, T.im) := by
    simp [holoMap, T, hw, equivRealProdCLM_apply]
  refine ⟨?_, ?_, ?_, 2 / (2 - z), ?_, ?_⟩
  · rw [hΘ]
    exact ⟨hmem, mem_univ _⟩
  · rw [hΘ, hTim]
    have : 0 ≤ Real.log ‖(2 : ℂ) - z‖ / π := div_nonneg (Real.log_nonneg hnorm) Real.pi_pos.le
    linarith
  · have hH : halfPlanePoint (holoMap sideCoordinate y) = 2 * halfPlanePoint y - 1 := by
      rw [← cornerExp_zero, cornerExp, ofReal_zero, zero_mul, sub_zero, holoMap,
        ContinuousLinearEquiv.symm_apply_apply]
      exact hexp
    show equivRealProd _ = equivRealProdCLM (cornerInv 0 w)
    rw [equivRealProdCLM_apply, equivRealProd_apply, hH, cornerInv, ← hz, hzi, ofReal_zero,
      zero_mul, zero_add, mul_comm I (π : ℂ),
      show (2 * halfPlanePoint y - 1 - 1) / (2 * halfPlanePoint y - 1 + 1) =
        1 - (halfPlanePoint y)⁻¹ by field_simp; ring]
  · rw [norm_div, Complex.norm_ofNat, div_le_iff₀ (norm_pos_iff.2 hne)]
    linarith
  · refine hasFDerivAt_holoMap ?_
    have h1 : HasDerivAt (fun w : ℂ => 2 - cexp (-(π * I * w))) (z * (π * I)) w :=
      ((((hasDerivAt_id w).const_mul (π * I : ℂ)).neg.cexp).const_sub 2).congr_deriv
        (by simp [hz])
    refine ((hasDerivAt_id w).add ((h1.clog (Or.inl hre)).div_const (π * I))).congr_deriv ?_
    rw [← hz]
    field_simp
    ring

/-- **Decay.**  A good unknown decays exponentially with its derivative in the coordinates of the
strip without the origin. -/
theorem hasPuncturedDecay_of_mem {u : ℝ × ℝ → Fin d → ℂ} (hu : u ∈ triangleSections d) :
    ∃ K k : ℝ, 0 ≤ K ∧ 0 < k ∧ Punctured.HasPuncturedDecay ({0} : Finset ℝ) K k u := by
  obtain ⟨-, hsm, he, hc⟩ := mem_triangleTargets_iff.1 hu.1
  obtain ⟨k₁, hk₁, K₁, hK₁, h₁⟩ :=
    exists_decay_end (hsm.mono (endRegion_subset_triangleStrip 1)) (he 1) one_pos
  obtain ⟨k₂, hk₂, K₂, hK₂, h₂⟩ :=
    exists_decay_end (hsm.mono (endRegion_subset_triangleStrip (-1))) (he (-1)) one_pos
  have hv : ContDiffOn ℝ ∞ (u ∘ cornerPoint) (Orientation.endRegion (-1) 0) :=
    hsm.comp (contDiffOn_cornerPoint.mono fun q hq => by simpa using hq.2) mapsTo_cornerPoint
  obtain ⟨k₃, hk₃, K₃, hK₃, h₃⟩ := exists_decay_end hv hc (show (0 : ℝ) < 1 / 8 by norm_num)
  obtain ⟨S, hS, hSs, hcases⟩ := triangle_cases 3
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn (hsm.continuousOn.mono hSs)
  obtain ⟨D', hD'⟩ := hS.exists_bound_of_continuousOn (f := fun x => fderivWithin ℝ u strip x)
    (((hsm.fderivWithin uniqueDiffOn_triangleStrip (m := 0) (by simp)).continuousOn.congr
      fun x hx => (fderivWithin_triangleStrip u hx).symm).mono hSs)
  obtain ⟨T, hT⟩ := hS.exists_bound_of_continuousOn (f := fun x : ℝ × ℝ => x.2)
    continuous_snd.continuousOn
  set k := min k₁ (min k₂ k₃)
  have hk : 0 < k := lt_min hk₁ (lt_min hk₂ hk₃)
  set K := max (max K₁ K₂) (max (4 * K₃) (max |D| |D'| * Real.exp (k * |T|)))
  have hK0 : 0 ≤ K := le_max_of_le_left (le_max_of_le_left hK₁)
  have hweak : ∀ {a K' k' t : ℝ}, a ≤ K' * Real.exp (-k' * |t|) → K' ≤ K → k ≤ k' →
      a ≤ K * Real.exp (-k * |t|) := by
    intro a K' k' t ha hK' hk'
    exact ha.trans (mul_le_mul hK' (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t]))
      (Real.exp_nonneg _) hK0)
  refine ⟨K, k, hK0, hk, ⟨?_, fun x hx he' => ?_, fun x hx hbig => ?_, fun c hcm y hy hdeep => ?_⟩⟩
  · rw [puncturedStrip_zero]
    exact hsm.of_le (by exact_mod_cast le_top)
  · intro i
    rcases he' with h | h
    · rw [show x = (0, x.2) from Prod.ext h rfl]
      exact (hu.2 x.2).1 i
    · rw [show x = (1, x.2) from Prod.ext h rfl]
      exact (hu.2 x.2).2 i
  · rw [puncturedStrip_zero] at hx
    rcases hcases x hx with hm | ht | ⟨q, -, hq0, hq, rfl⟩
    · have hb : max |D| |D'| ≤ K * Real.exp (-k * |x.2|) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_nonneg _))
        rw [mul_assoc, ← Real.exp_add]
        refine le_mul_of_one_le_right (by positivity) (Real.one_le_exp ?_)
        have := (Real.norm_eq_abs x.2 ▸ hT x hm).trans (le_abs_self T)
        nlinarith
      exact ⟨(hD x hm).trans (((le_abs_self D).trans (le_max_left _ _)).trans hb),
        (hD' x hm).trans (((le_abs_self D').trans (le_max_right _ _)).trans hb)⟩
    · rcases le_abs.1 ht with h | h
      · obtain ⟨a, b⟩ := h₁ x hx.1 (by simp; linarith)
        exact ⟨hweak a ((le_max_left _ _).trans (le_max_left _ _)) (min_le_left _ _),
          hweak b ((le_max_left _ _).trans (le_max_left _ _)) (min_le_left _ _)⟩
      · obtain ⟨a, b⟩ := h₂ x hx.1 (by simp; linarith)
        exact ⟨hweak a ((le_max_right _ _).trans (le_max_left _ _))
            ((min_le_right _ _).trans (min_le_left _ _)),
          hweak b ((le_max_right _ _).trans (le_max_left _ _))
            ((min_le_right _ _).trans (min_le_left _ _))⟩
    · exfalso
      have h := hbig 0 (Finset.mem_singleton_self 0)
      rw [cornerSize_zero, halfPlanePoint_cornerPoint hq0,
        div_sub_one (ContactIndependence.add_one_ne_zero hq0), norm_div,
        show halfPlanePoint q - 1 - (halfPlanePoint q + 1) = -2 by ring, norm_neg,
        Complex.norm_ofNat] at h
      have hR : 64 ≤ ‖halfPlanePoint q‖ := by
        rw [norm_halfPlanePoint]
        refine le_trans ?_ (Real.exp_le_exp.2 (show 3 * π ≤ -(π * q.2) by nlinarith [Real.pi_pos]))
        rw [show (3 : ℝ) * π = ((3 : ℕ) : ℝ) * π by norm_num, Real.exp_nat_mul]
        refine le_trans (by norm_num : (64 : ℝ) ≤ 4 ^ 3) (pow_le_pow_left₀ (by norm_num) ?_ 3)
        linarith [Real.add_one_le_exp π, Real.pi_gt_three]
      have hw : 63 ≤ ‖halfPlanePoint q + 1‖ := by
        have := norm_sub_norm_le (halfPlanePoint q) (-1)
        rw [norm_neg, norm_one, sub_neg_eq_add] at this
        linarith
      have h2 : (2 / ‖halfPlanePoint q + 1‖) ≤ 2 / 63 := by gcongr
      have h3 : (2 / ‖halfPlanePoint q + 1‖) ^ 2 ≤ (2 / 63 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      norm_num at h3
      linarith
  · obtain rfl := Finset.mem_singleton.1 hcm
    have hy2 : y.2 ≤ -(1 / 8) := by
      by_contra h
      have h' : Real.exp (-1) < Real.exp (2 * π * y.2) :=
        Real.exp_lt_exp.2 (by nlinarith [Real.pi_lt_four, Real.pi_pos, not_le.1 h])
      have : (1 / 16 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      linarith
    obtain ⟨hs, hle, hcp, a, ha, hd⟩ := sideCoordinate_spec hy (by linarith : y.2 < 0)
    set q := holoMap sideCoordinate y
    have hq : q.2 < 0 := by linarith
    obtain ⟨b₀, b₁⟩ := h₃ q hs (by simp; linarith)
    have hexp : Real.exp (-k₃ * |q.2|) ≤ Real.exp (k * y.2) := by
      refine Real.exp_le_exp.2 ?_
      rw [abs_of_neg hq]
      have := (min_le_right k₁ (min k₂ k₃)).trans (min_le_right k₂ k₃)
      nlinarith
    have hK3 : K₃ ≤ K ∧ 4 * K₃ ≤ K := by
      have : 4 * K₃ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
      exact ⟨by linarith, this⟩
    refine ⟨?_, ?_⟩
    · rw [← hcp]
      exact b₀.trans (mul_le_mul hK3.1 hexp (Real.exp_nonneg _) hK0)
    · have hopen : IsOpen {z : ℝ × ℝ | z.2 < 0} := isOpen_lt continuous_snd continuous_const
      have hev : (fun w => u (holoMap (cornerInv 0) w)) =ᶠ[𝓝[strip] y]
          (u ∘ cornerPoint) ∘ holoMap sideCoordinate :=
        mem_of_superset (inter_mem_nhdsWithin _ (hopen.mem_nhds (by simp; linarith)))
          fun z hz => by
            show u (holoMap (cornerInv 0) z) = u (cornerPoint (holoMap sideCoordinate z))
            rw [(sideCoordinate_spec hz.1 hz.2).2.2.1]
      have hdv : DifferentiableWithinAt ℝ (u ∘ cornerPoint) strip q :=
        (differentiableWithinAt_inter ((isOpen_end (-1) 0).mem_nhds (by simp; linarith))).1
          ((hv q ⟨hs, by simp; linarith⟩).differentiableWithinAt (by simp))
      have hcomp : HasFDerivWithinAt ((u ∘ cornerPoint) ∘ holoMap sideCoordinate)
          ((fderivWithin ℝ (u ∘ cornerPoint) strip q).comp (planeMul a)) strip y :=
        (hasFDerivWithinAt_inter (hopen.mem_nhds (by simp; linarith))).1
          (hdv.hasFDerivWithinAt.comp y hd.hasFDerivWithinAt
            fun z hz => (sideCoordinate_spec hz.1 hz.2).1)
      rw [hev.fderivWithin_eq (by simp [q, hcp]), hcomp.fderivWithin (TR.uniqueDiffOn_strip y hy)]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul b₁ ((Punctured.norm_planeMul_le a).trans (by linarith : 2 * ‖a‖ ≤ 4))
        (norm_nonneg _) (mul_nonneg hK₃ (Real.exp_nonneg _))).trans ?_
      rw [mul_comm, ← mul_assoc]
      exact mul_le_mul hK3.2 hexp (Real.exp_nonneg _) hK0

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A good unknown is the representative of a section. -/
theorem exists_triangleSection (hp' : p ≠ ⊤) (u : triangleSectionSubmodule d) :
    ∃ ξ : Punctured.PuncturedSections d isSpaced_zero p,
      Punctured.rep ξ = (u : ℝ × ℝ → Fin d → ℂ) := by
  obtain ⟨K, k, hK, hk, h⟩ := hasPuncturedDecay_of_mem u.2
  obtain ⟨ξ, hξ⟩ := Punctured.exists_section_of_decay (hC := isSpaced_zero) hp' hK hk h
  refine ⟨ξ, funext fun x => ?_⟩
  by_cases hx : x ∈ Punctured.puncturedStrip ({0} : Finset ℝ)
  · exact hξ hx
  · rw [Punctured.rep_of_notMem ξ hx, u.2.1.1 x (by rwa [puncturedStrip_zero] at hx)]

/-- Sections with the same representative are equal. -/
theorem eq_of_rep_eq (hp : 2 < p) (hp' : p ≠ ⊤)
    {ξ η : Punctured.PuncturedSections d isSpaced_zero p}
    (h : Punctured.rep ξ = Punctured.rep η) : ξ = η :=
  sub_eq_zero.1 (Punctured.eq_zero_of_rep_ae hp hp' (by rw [map_sub, h, sub_self]))

/-- The good unknowns as sections of class `W^{1,p}`. -/
def triangleSectionEmb (hp : 2 < p) (hp' : p ≠ ⊤) :
    triangleSectionSubmodule d →ₗ[ℝ] Punctured.PuncturedSections d isSpaced_zero p where
  toFun u := (exists_triangleSection hp' u).choose
  map_add' u v := eq_of_rep_eq hp hp' (by
    rw [map_add, (exists_triangleSection hp' (u + v)).choose_spec,
      (exists_triangleSection hp' u).choose_spec, (exists_triangleSection hp' v).choose_spec]
    rfl)
  map_smul' c u := eq_of_rep_eq hp hp' (by
    rw [map_smul, (exists_triangleSection hp' (c • u)).choose_spec,
      (exists_triangleSection hp' u).choose_spec]
    rfl)

/-- A good unknown is its own representative. -/
theorem rep_triangleSectionEmb (hp : 2 < p) (hp' : p ≠ ⊤) (u : triangleSectionSubmodule d) :
    Punctured.rep (triangleSectionEmb (p := p) hp hp' u) = (u : ℝ × ℝ → Fin d → ℂ) :=
  (exists_triangleSection hp' u).choose_spec

end FarFloer.Signs
