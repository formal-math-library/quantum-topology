/-
A gluing at the middle corner after two turns is close to a gluing at the first corner.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Corner

/-!
# The middle corner turned twice, for long necks

Two turns carry the middle corner to the first one, up to the translation by `log 2 / π` and an
error that tends to zero deep in the end.  So for static potentials the potential glued at the
middle corner becomes, up to an error that tends to zero with the length of the neck, the potential
glued at the first corner for the time `T - log 2 / (2π)`.

## Main definitions

* `FarFloer.Signs.firstTime`: that time.

## Main results

* `FarFloer.Signs.exists_cornerCoordinate_twice_left`: the coordinates after two turns deep in the
  first end.
* `FarFloer.Signs.exists_norm_rotate_twice_cornerGlueField_sub_le`: the closeness.
-/

open Set Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis (cornerCoord cornerDeriv)
open FloerAnalysis.Transverse (endMap endMap_apply endMap_endMap endMap_mem_strip)
open FarFloer.ContactIndependence (triangleStrip triangleWeight halfPlanePoint cornerPoint
  cornerCoordinate cornerCoordinate_cornerPoint exists_forall_norm_cornerPoint_lt scaleBy)
open FarFloer.ContactIndependence.TriangleOrientation (stripPointAtCorner)
open scoped ContDiff Real Topology ComplexConjugate

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b b' c : Fin d → ℝ} {R : ℝ}
  {S S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The time of the first corner that matches the time `T` of the middle corner. -/
def firstTime (T : ℝ) : ℝ :=
  T - Real.log 2 / (2 * π)

/-- A function with limit zero at an end is small deep in it. -/
theorem exists_forall_norm_le_of_endLimit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {σ : ℤˣ} (h : EndLimit f (fun _ => 0) σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → ‖f p‖ ≤ ε := by
  obtain ⟨T, δ, C, -, -, hC, hδ, -, hd⟩ := h.exists_bounds_ge 0
  obtain ⟨T', hT'⟩ := Filter.eventually_atTop.1 (((Real.tendsto_exp_atBot.comp
    (Filter.tendsto_id.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hδ))).const_mul
      C).eventually_le_const
      (show C * 0 < ε by simpa using hε))
  refine ⟨max T T', fun p hp ht => ?_⟩
  have h2 : (endMap σ p).2 = ((σ : ℤ) : ℝ) * p.2 := by simp [endMap_apply]
  have := hd (endMap σ p) ⟨(endMap_mem_strip σ hp).1, show T ≤ (endMap σ p).2 by
    rw [h2]; exact (le_max_left _ _).trans ht⟩
  rw [endMap_endMap, sub_zero, h2] at this
  exact this.trans (hT' _ ((le_max_right _ _).trans ht))

/-- **Deep in the first end the coordinates after two turns** are early coordinates of the middle
corner, and are the point moved back by `log 2 / π` up to a small error. -/
theorem exists_cornerCoordinate_twice_left {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ p ∈ strip, p.2 ≤ -T → p ∈ triangleStrip ∧
      cornerCoord (cornerCoord p) = cornerPoint (cornerCoordinate (cornerCoord (cornerCoord p))) ∧
      cornerCoordinate (cornerCoord (cornerCoord p)) ∈ strip ∧
      ‖cornerCoordinate (cornerCoord (cornerCoord p)) - (p - (0, Real.log 2 / π))‖ ≤ ε ∧
      ‖(halfPlanePoint (cornerCoordinate (cornerCoord (cornerCoord p))))⁻¹‖ ≤ ε := by
  obtain ⟨e₁, T₁, he₁, h₁⟩ := exists_cornerCoord_left
  obtain ⟨e₂, T₂, he₂, h₂⟩ := exists_cornerCoord_right
  obtain ⟨U₁, hU₁⟩ := exists_forall_norm_le_of_endLimit he₁ (show 0 < min ε 1 / 2 by positivity)
  obtain ⟨U₂, hU₂⟩ := exists_forall_norm_le_of_endLimit he₂ (show 0 < min ε 1 / 2 by positivity)
  obtain ⟨U₃, hU₃⟩ := exists_forall_norm_le_of_endLimit endLimit_inv_halfPlanePoint hε
  refine ⟨max (max (max T₁ U₁) (max T₂ U₂ + 1)) (max (U₃ + 1) 1),
    (le_max_right _ _).trans (le_max_right _ _), fun p hp ht => ?_⟩
  rw [le_neg] at ht
  simp only [max_le_iff] at ht
  obtain ⟨⟨⟨t₁, u₁⟩, t₂⟩, t₃, t₄⟩ := ht
  obtain ⟨hpt, e⟩ := h₁ p hp (by linarith)
  have n₁ := hU₁ p hp (by simp; linarith)
  have hRp := (mapsTo_cornerCoord hpt).1
  have l₁ := (norm_snd_le (e₁ p)).trans n₁
  rw [Real.norm_eq_abs, abs_le] at l₁
  have hm : min ε 1 ≤ 1 := min_le_right _ _
  have hdeep : max T₂ U₂ ≤ (cornerCoord p).2 := by
    rw [e]; simp; linarith [l₁.1]
  obtain ⟨-, hs, hneg, hx⟩ := h₂ _ hRp ((le_max_left _ _).trans hdeep)
  have n₂ := hU₂ _ hRp (by simpa using (le_max_right _ _).trans hdeep)
  set Φ := -cornerCoord p + ((1 : ℝ), -(Real.log 2 / π)) + e₂ (cornerCoord p) with hΦ
  have hq : cornerCoordinate (cornerCoord (cornerCoord p)) = Φ := by
    rw [hx, cornerCoordinate_cornerPoint hneg hs.1]
  have hd : ‖Φ - (p - (0, Real.log 2 / π))‖ ≤ min ε 1 := by
    rw [hΦ, e, show -(-p + ((1 : ℝ), (0 : ℝ)) + e₁ p) + ((1 : ℝ), -(Real.log 2 / π)) +
      e₂ (-p + ((1 : ℝ), (0 : ℝ)) + e₁ p) - (p - (0, Real.log 2 / π)) =
        e₂ (-p + ((1 : ℝ), (0 : ℝ)) + e₁ p) - e₁ p by
      ext <;> simp <;> ring, ← e]
    exact (norm_sub_le _ _).trans (by linarith)
  refine ⟨hpt, by rw [hq, ← hx], hq ▸ hs, hq ▸ hd.trans (min_le_left _ _), ?_⟩
  rw [hq]
  refine hU₃ Φ hs ?_
  have hd2 := ((norm_snd_le _).trans hd).trans hm
  rw [Real.norm_eq_abs, abs_le] at hd2
  simp at hd2 ⊢
  linarith [show 0 < Real.log 2 / π by positivity, hd2.2]

/-- A point whose coordinates at the middle corner after two turns are early is deep in the first
end. -/
theorem exists_le_of_cornerCoordinate_twice :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ p ∈ triangleStrip,
      (cornerCoordinate (cornerCoord (cornerCoord p))).2 ≤ -T →
        p.2 ≤ (cornerCoordinate (cornerCoord (cornerCoord p))).2 + Real.log 2 / π + 1 := by
  obtain ⟨e, T, he, hΦ⟩ := exists_cornerCoord_corner
  obtain ⟨U, hU⟩ := exists_forall_norm_le_of_endLimit he one_pos
  refine ⟨max (max T U) 1, le_max_right _ _, fun p hp hq => ?_⟩
  set x := cornerCoord (cornerCoord p) with hx
  have hxt : x ∈ triangleStrip := mapsTo_cornerCoord (mapsTo_cornerCoord hp)
  set q := cornerCoordinate x
  rw [le_neg] at hq
  simp only [max_le_iff] at hq
  have hs := fst_lt_half_of_snd_cornerCoordinate_neg hxt (show q.2 < 0 by linarith [hq.2])
  have hqs : q ∈ strip := (cornerCoordinate_mem hxt hs).1
  have hep := (hΦ q hqs (by linarith [hq.1.1])).2
  rw [cornerPoint_cornerCoordinate hxt hs, hx, cornerCoord_iterate_three hp] at hep
  have l := (norm_snd_le _).trans (hU q hqs (by simp; linarith [hq.1.2]))
  rw [Real.norm_eq_abs, abs_le] at l
  have := congrArg Prod.snd hep
  simp at this
  linarith [l.2]

/-- A static potential of the strip varies little under small moves. -/
theorem exists_modulus_of_isStatic (hS : IsPotential a b S) (hR : IsStatic a b R S) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ p ∈ strip, ∀ p' ∈ strip, ‖p - p'‖ < δ → ‖S p - S p'‖ ≤ ε := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-(|R| + 2)) (|R| + 2)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous
    (hS.contDiffOn.continuousOn.mono (prod_mono le_rfl (subset_univ _)))) ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun p hp p' hp' h => ?_⟩
  rw [lt_min_iff] at h
  have h2 := abs_lt.1 ((norm_snd_le (p - p')).trans_lt h.2)
  rw [Prod.snd_sub] at h2
  by_cases hb : |p.2| ≤ |R| + 1
  · rw [abs_le] at hb
    rw [← dist_eq_norm] at h ⊢
    exact (hu p ⟨hp.1, by linarith, by linarith⟩ p' ⟨hp'.1, by linarith, by linarith⟩ h.1).le
  rw [not_le] at hb
  rcases le_total 0 p.2 with h0 | h0
  · rw [abs_of_nonneg h0] at hb
    rw [show p = (p.1, p.2) from rfl, show p' = (p'.1, p'.2) from rfl,
      (hR _ _).2 (by linarith [le_abs_self R]), (hR _ _).2 (by linarith [le_abs_self R]), sub_self,
      norm_zero]
    exact hε.le
  · rw [abs_of_nonpos h0] at hb
    rw [show p = (p.1, p.2) from rfl, show p' = (p'.1, p'.2) from rfl,
      (hR _ _).1 (by linarith [le_abs_self R]), (hR _ _).1 (by linarith [le_abs_self R]), sub_self,
      norm_zero]
    exact hε.le

/-- An endomorphism times a number near one is near it. -/
theorem norm_scaleBy_conj_comp_sub_le (u : ℂ) (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    ‖(scaleBy (conj (1 + u)) (FloerAnalysis.Gauge.mulI d)).comp L - L‖ ≤ ‖u‖ * ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => by
    rw [sub_apply, ContinuousLinearMap.comp_apply, scaleBy_mulI_apply, map_add, map_one, add_smul,
      one_smul, add_sub_cancel_left, norm_smul, RCLike.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg _)

/-- **The closeness.**  For static potentials and long necks the potential glued at the middle
corner becomes after two turns that of the strip glued at the first corner to the turned
potential, up to an error small after weighting. -/
theorem exists_norm_rotate_twice_cornerGlueField_sub_le (hS : IsTrianglePotential a b c S)
    (hS' : IsPotential b' b S') (hR : IsStatic b' b R S') {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ p ∈ triangleStrip,
      ‖triangleWeight p • (rotatePotential (rotatePotential (cornerGlueField S S' T)) p -
        incomingField S' (rotatePotential (rotatePotential S)) (firstTime T) p)‖ ≤ ε := by
  obtain ⟨C, hC⟩ := hS'.exists_bound
  obtain ⟨w₀, hw, hmod⟩ := exists_modulus_of_isStatic hS' hR (half_pos hε)
  set η := min (min (ε / (2 * (|C| + 1))) (ε / (2 * (‖diagI b‖ + 1)))) (min (w₀ / 2) 1) with hη
  obtain ⟨L, hL1, hleft⟩ := exists_cornerCoordinate_twice_left (show 0 < η by positivity)
  obtain ⟨L', hL'1, hnear⟩ := exists_le_of_cornerCoordinate_twice
  have hend : EndLimit (fun p => rotatePotential (rotatePotential S) p - diagI b) (fun _ => 0)
      (-1) := by
    have h := hS.rotate.rotate.left
    rw [neg_neg] at h
    have he := endLimit_of_convergesAtEnd (hS.rotate.rotate.contDiffOn.mono
      (endRegion_one_subset_triangleStrip _)) contDiffOn_const h
    exact ((he.prodMk (EndLimit.const (diagI b) (-1))).comp_contDiff
      (Φ := fun z : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =>
        z.1 - z.2) (contDiff_fst.sub contDiff_snd)).congr_limit fun _ _ => by simp
  obtain ⟨M, hM⟩ := exists_forall_norm_le_of_endLimit hend (half_pos hε)
  set lam := Real.log 2 / π with hlam
  have hlam' : ∀ T : ℝ, firstTime T = T - lam / 2 := fun T => by rw [firstTime, hlam]; ring
  have hl0 : 0 < lam := by positivity
  refine ⟨2 * (|R| + |M| + L + L' + lam + 2), fun T hT p hp => ?_⟩
  rw [ge_iff_le] at hT
  have hT0 : 0 < T := by linarith [abs_nonneg R, abs_nonneg M]
  have hρ : ∀ {D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, ‖D‖ ≤ ε → ‖triangleWeight p • D‖ ≤ ε :=
    fun hD => by
      rw [norm_smul, Real.norm_of_nonneg (triangleWeight_le p).2.2]
      exact (mul_le_of_le_one_left (norm_nonneg _) (triangleWeight_le p).2.1).trans hD
  refine hρ ?_
  rw [rotatePotential_twice_cornerGlueField S S' hT0 hp]
  set x := cornerCoord (cornerCoord p)
  set q := cornerCoordinate x
  have hdeep : q.2 ≤ -T → p.2 ≤ q.2 + lam + 1 := fun h =>
    hnear p hp (by linarith [abs_nonneg R, abs_nonneg M])
  have hη2 : η ≤ w₀ / 2 ∧ η ≤ 1 :=
    ⟨(min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hηd : η * ‖diagI b‖ ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
      (norm_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  have hηC : η * |C| ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
      (abs_nonneg _)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [abs_nonneg C]
  simp only [incomingField]
  rw [hlam']
  split_ifs with hA hB hB
  · -- both glued
    obtain ⟨-, -, hqs, hd, hu⟩ := hleft p hp.1 (by linarith [hdeep hA, abs_nonneg R, abs_nonneg M])
    have hpt : ((p.1, p.2 + 2 * (T - lam / 2)) : ℝ × ℝ) ∈ strip := ⟨hp.1.1, mem_univ _⟩
    have hm := hmod (stripPointAtCorner T x) ⟨hqs.1, mem_univ _⟩ _ hpt (by
      refine lt_of_le_of_lt (le_of_eq_of_le (congrArg norm ?_) hd) (by linarith [hη2.1, hw])
      ext <;> simp [stripPointAtCorner, x, hlam]; ring)
    refine (norm_sub_le_norm_sub_add_norm_sub _ (S' (stripPointAtCorner T x)) _).trans
      ((add_le_add ((norm_scaleBy_conj_comp_sub_le _ _).trans ?_) hm).trans_eq (add_halves ε))
    exact (mul_le_mul hu ((hC (stripPointAtCorner T x) ⟨hqs.1, mem_univ _⟩).trans
      (le_abs_self C)) (norm_nonneg _)
      (by positivity)).trans hηC
  · -- glued at the middle corner only
    rw [not_le] at hB
    obtain ⟨-, -, -, hd, hu⟩ := hleft p hp.1 (by linarith [hdeep hA, abs_nonneg R, abs_nonneg M])
    have hd2 := ((norm_snd_le _).trans hd).trans hη2.2
    rw [Real.norm_eq_abs, abs_le] at hd2
    simp at hd2
    have e : S' (stripPointAtCorner T x) = diagI b := (hR _ _).2 (by
      show R ≤ q.2 + 2 * T
      linarith [le_abs_self R, abs_nonneg M, hd2.1])
    rw [e]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (diagI b) _).trans
      ((add_le_add ((norm_scaleBy_conj_comp_sub_le _ _).trans ?_) ?_).trans_eq (add_halves ε))
    · exact (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans hηd
    · rw [norm_sub_rev]
      exact hM p hp.1 (by simp; linarith [hdeep hA, le_abs_self M, abs_nonneg R])
  · -- glued at the first corner only
    rw [not_le] at hA
    obtain ⟨-, -, -, hd, -⟩ := hleft p hp.1 (by linarith [abs_nonneg R, abs_nonneg M])
    have hd2 := ((norm_snd_le _).trans hd).trans hη2.2
    rw [Real.norm_eq_abs, abs_le] at hd2
    simp at hd2
    rw [(hR p.1 _).2 (show R ≤ p.2 + 2 * (T - lam / 2) by
      linarith [le_abs_self R, abs_nonneg M, hd2.2])]
    exact (hM p hp.1 (by simp; linarith [le_abs_self M, abs_nonneg R])).trans (by linarith)
  · simp [hε.le]

end FarFloer.Signs
