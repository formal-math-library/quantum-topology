/-
Curves in the tube near the shifted conormal of a knot do not hit the chains.
-/
import Canon.Lemmas.BareCurves.Brane.DiscPoint
import Canon.Lemmas.BareCurves.Brane.TubeCovector
import Canon.Lemmas.BareCurves.Brane.TubeRadius
import Canon.Lemmas.BareCurves.HitChains
import Canon.Lemmas.FurtherProofs.SkeinCount.TorusWall

/-!
# The hits of the curves in the tube

On the velocity of a point of the tube near a knot the covectors of a curve between the two solid
tori have values between zero and the shift.  The covectors of the sheets over the zero section
vanish there, and those of the sheets over the shifted conormal are at least the shift.

## Main result

* `BareCurves.sheetHits_tubeMap`: the curves do not hit the sheets.
-/

open KnotContact Manifold Metric Set SkeinCount SkeinsOnBranes.Flat TopologicalSpace
open Homfly (Annulus.region)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace BareCurves

variable {K K₁ : SpaceKnot} {b g φ : ℝ → ℝ} {N N' : ℝ → Space} {β s δ : ℝ}

/-- The covectors of the tube on the velocity of its points. -/
private theorem inner_tubeMap (hN : IsSpaceFrame K N N') (hφ : IsParameter K b φ K₁ β) (hs : 0 < s)
    {δ' : ℝ} {z : tube} {q : ℝ × (Fin 2 → ℝ)}
    (hq : q = (φ (z.1 0).arg, fun j => δ' * (z.1 j.succ).re))
    (h0 : 0 < ⟪deriv (K 0) q.1, tubeSpeed K N N' q⟫) :
    (tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' z).1 = tubeBase K N N' q ∧
      ⟪(tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' z).2, tubeSpeed K N N' q⟫ =
        b q.1 * (Real.log ‖z.1 0‖ / Real.log 2) := by
  subst hq
  have hz : 0 < ‖z.1 0‖ := lt_trans (by norm_num) z.2.1.1
  obtain ⟨c, hc⟩ : ∃ c, c = s * β / Real.log 2 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin 3 → ℂ,
    Z = ![(‖z.1 0‖ ^ (c - 1) : ℝ) * z.1 0, δ' * z.1 1, δ' * z.1 2] := ⟨_, rfl⟩
  have h1 : (Z 0).arg = (z.1 0).arg := hZ ▸ Complex.arg_real_mul _ (Real.rpow_pos_of_pos hz _)
  have h2 : (fun j : Fin 2 => (Z j.succ).re) = fun j => δ' * (z.1 j.succ).re := by
    funext j
    fin_cases j <;> simp [hZ]
  have h3 : Real.log ‖Z 0‖ = c * Real.log ‖z.1 0‖ := by
    rw [← Real.log_rpow hz, hZ]
    simp [abs_of_pos (Real.rpow_pos_of_pos hz _), Real.rpow_sub_one hz.ne', hz.ne']
  have h4 := hφ.deriv_pos (z.1 0).arg
  have h5 := hφ.tubeSpeed_eq hN (z.1 0).arg fun j => δ' * (z.1 j.succ).re
  have h6 : tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' z = ((tubePoint K₁ (N ∘ φ) (N' ∘ φ) 1 Z).1,
      s⁻¹ • (tubePoint K₁ (N ∘ φ) (N' ∘ φ) 1 Z).2) := by rw [hZ, hc]; rfl
  rw [h6, tubePoint_eq, h1, h2, h3]
  refine ⟨by simp [tubeBase, hφ.apply_eq], ?_⟩
  have h7 := inner_tubeCovector (hφ.isSpaceFrame hN)
    ((z.1 0).arg, fun j => δ' * (z.1 j.succ).re) (by
      rw [h5, hφ.deriv_eq, real_inner_smul_left, real_inner_smul_right]
      positivity) (c * Real.log ‖z.1 0‖) (fun j => -(1 * (Z j.succ).im)) (1, 0)
  simp only [h5, one_smul, Pi.zero_apply, zero_smul, add_zero, mul_one, mul_zero,
    real_inner_smul_right] at h7
  have h8 : s⁻¹ * c = β / Real.log 2 := by
    rw [hc]
    field_simp
  refine mul_left_cancel₀ h4.ne' ?_
  rw [real_inner_smul_left]
  linear_combination s⁻¹ * h7 + Real.log ‖z.1 0‖ * h8 -
    Real.log ‖z.1 0‖ / Real.log 2 * hφ.mul_deriv (z.1 0).arg

private theorem continuous_phaseRoom : Continuous phaseRoom := by
  unfold phaseRoom
  fun_prop

private theorem injective_phaseRoom : Function.Injective phaseRoom := by
  intro q q' h
  have h1 (i : Fin 2) := congrArg (fun v : Room => v.1 i) h
  have h2 (i : Fin 4) := congrArg (fun v : Room => v.2 i) h
  refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i
  exacts [h1 0, h2 0, h2 2, neg_injective (h1 1), neg_injective (h2 1), neg_injective (h2 3)]

private theorem sheetHits_eq_zero {U : Opens (EuclideanSpace ℝ (Fin 3))} {f g : wall U → Phase}
    (hf : Continuous f) (hg : Continuous g) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {u : S → Phase}
    (hu : Continuous u) (h : ∀ p ∈ (𝓡∂ 2).interior S, ∀ w, f w ≠ u p ∧ g w ≠ u p) :
    sheetHits f g u = 0 := by
  refine ((hasHits_empty_iff.2 rfl).mono (empty_subset _) ?_).hitNumber_eq isOpen_univ
    (continuous_phaseRoom.comp hu).continuousOn (continuous_phaseRoom.comp (hf.sumElim hg))
  rintro ⟨p, w⟩ ⟨⟨-, hp⟩, -, h1⟩
  replace h1 := injective_phaseRoom h1
  rcases w with w | w
  exacts [((h p hp w).1 h1.symm).elim, ((h p hp w).2 h1.symm).elim]

private theorem continuous_zeroSheet {ξ : Space → Space} (hξ : Continuous ξ) :
    Continuous (zeroSheet ξ (U := thickening (ball 0 (1 / 2)))) := by
  have h1 : Continuous fun p : wall (thickening (ball (0 : ℂ) (1 / 2))) =>
      discPoint (edgeInv p.1) :=
    continuous_iff_continuousAt.2 fun p => ContinuousAt.comp (g := discPoint)
      (contDiffAt_discPoint (mem_ball_zero_iff.1 (interior_subset p.2))).continuousAt
      (continuous_edgeInv.comp continuous_subtype_val).continuousAt
  have h2 : Continuous fun p : wall (thickening (ball (0 : ℂ) (1 / 2))) => p.1.1 0 := by fun_prop
  exact h1.prodMk (h2.smul (hξ.comp h1))

private theorem continuous_conormalSheet (h : IsConormalFrame K b g N N') {r : ℝ}
    (h0 : ∀ q : ℝ × (Fin 2 → ℝ), ‖q.2‖ ≤ |r| → 0 < ⟪deriv (K 0) q.1, tubeSpeed K N N' q⟫) :
    Continuous (conormalSheet K b g N N' r 1 (U := thickening Annulus.region)) := by
  let G (q : ℝ × ℝ × ℂ) : Phase :=
    conormalPoint K b g N N' (r * q.1 / √(1 + q.1 ^ 2)) 1 (q.1 ^ 2) q.2
  have hG : Continuous G := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => r * q.1 / √(1 + q.1 ^ 2) :=
      ContDiff.div (by fun_prop) (ContDiff.sqrt (by fun_prop) fun q => by positivity) fun q =>
        (Real.sqrt_pos.2 (by positivity)).ne'
    have h2 := h.contDiff_shift.1
    have h3 := h.contDiff_shift.2
    simp only [G, conormalPoint_one]
    refine (contDiffAt_tubeCovector h.toIsSpaceFrame
      (q := fun q : ℝ × ℝ × ℂ => (q.2.1, ![r * q.1 / √(1 + q.1 ^ 2), 0]))
      (contDiff_snd.fst.prodMk (contDiff_pi.2
        (Fin.forall_fin_two.2 ⟨h1, contDiff_const⟩))).contDiffAt (by fun_prop)
      (contDiffAt_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) (h0 _ ?_).ne').continuousAt
    · exact ((h3.comp contDiff_snd.fst).mul
        (Complex.reCLM.contDiff.comp contDiff_snd.snd)).contDiffAt
    · exact ((h3.comp contDiff_snd.fst).mul
        (Complex.imCLM.contDiff.comp contDiff_snd.snd)).contDiffAt
    · exact (pi_norm_le_iff_of_nonneg (abs_nonneg r)).2
        (Fin.forall_fin_two.2 ⟨abs_displacement_le r q.1, by simp⟩)
  have hper (q : ℝ × ℝ × ℂ) : G (q + (0, 2 * Real.pi, 0)) = G q := by
    have h1 := tube_add_int_mul h.toIsSpaceFrame q.2.1 1 ![r * q.1 / √(1 + q.1 ^ 2), 0]
    rw [Int.cast_one, one_mul] at h1
    simp only [G, conormalPoint_one]
    simp [h1, h.periodic_shift.1 q.2.1, h.periodic_shift.2 q.2.1]
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨x, hx⟩ := torusPoint_surjective ⟨edgeInv p.1, p.2⟩
  have h1 (p : wall (thickening Annulus.region)) : conormalSheet K b g N N' r 1 p =
      G (p.1.1 0, torusCoord x.1 (edgeInv p.1)) :=
    apply_eq_of_periodic hper _ ((torusPoint_torusCoord x.1 ⟨edgeInv p.1, p.2⟩).trans
      (torusPoint_torusCoord 0 ⟨edgeInv p.1, p.2⟩).symm)
  rw [funext h1]
  refine hG.continuousAt.comp (ContinuousAt.prodMk (by fun_prop)
    (ContinuousAt.comp (g := torusCoord x.1) ?_
      (continuous_edgeInv.comp continuous_subtype_val).continuousAt))
  have h2 : (torusPoint x : EuclideanSpace ℝ (Fin 3)) = edgeInv p.1 := congrArg Subtype.val hx
  exact h2 ▸ (contDiffAt_torusCoord x).continuousAt

/-- The sheets over the zero section, where the covectors do not vanish. -/
private theorem zeroSheet_ne {ξ : Space → Space} {U : Opens (EuclideanSpace ℝ (Fin 3))} (w : wall U)
    {p : Phase} {q : ℝ × (Fin 2 → ℝ)} (hp : p.1 = tubeBase K N N' q)
    (hp' : ⟪p.2, tubeSpeed K N N' q⟫ ≠ 0)
    (hξ : ⟪ξ (tubeBase K N N' q), tubeSpeed K N N' q⟫ = 0) : zeroSheet ξ w ≠ p := by
  rintro rfl
  rw [← hp] at hξ
  exact hp' ((real_inner_smul_left _ _ _).trans (mul_eq_zero_of_right _ hξ))

/-- The sheets over the shifted conormal, where the covectors are small. -/
private theorem conormalSheet_ne (h : IsConormalFrame K b g N N') {r : ℝ}
    (h1 : ∀ q : ℝ × (Fin 2 → ℝ), ‖q.2‖ < δ → 0 < ⟪deriv (K 0) q.1, tubeSpeed K N N' q⟫)
    (h2 : ∀ q q' : ℝ × (Fin 2 → ℝ), ‖q.2‖ < δ → ‖q'.2‖ < δ →
      tubeBase K N N' q = tubeBase K N N' q' → q.2 = q'.2 ∧ ∃ k : ℤ, q.1 - q'.1 = k * (2 * Real.pi))
    (hr : |r| < δ) {U : Opens (EuclideanSpace ℝ (Fin 3))} (w : wall U) {p : Phase}
    {q : ℝ × (Fin 2 → ℝ)} (hq : ‖q.2‖ < δ) (hp : p.1 = tubeBase K N N' q)
    (hp' : ⟪p.2, tubeSpeed K N N' q⟫ < b q.1) : conormalSheet K b g N N' r 1 w ≠ p := by
  rintro rfl
  rw [conormalSheet, conormalPoint_one] at hp hp'
  generalize torusCoord 0 (edgeInv w.1) = y at hp hp'
  have h3 : ‖![r * w.1.1 0 / √(1 + w.1.1 0 ^ 2), 0]‖ < δ :=
    (pi_norm_lt_iff ((abs_nonneg r).trans_lt hr)).2 (Fin.forall_fin_two.2
      ⟨(abs_displacement_le r _).trans_lt hr, by simpa using (abs_nonneg r).trans_lt hr⟩)
  generalize ![r * w.1.1 0 / √(1 + w.1.1 0 ^ 2), 0] = x at hp hp' h3
  obtain ⟨h4, k, hk⟩ := h2 (y.1, x) q h3 hq hp
  have h5 := inner_tubeCovector h.toIsSpaceFrame (y.1, x) (h1 _ h3).ne' (b y.1 + w.1.1 0 ^ 2)
    ![g y.1 * y.2.re, g y.1 * y.2.im] (1, 0)
  obtain rfl : x = q.2 := h4
  have h6 : y.1 = q.1 + k * (2 * Real.pi) := eq_add_of_sub_eq' hk
  have h7 : tubeSpeed K N N' (y.1, q.2) = tubeSpeed K N N' q :=
    h6 ▸ (tube_add_int_mul h.toIsSpaceFrame q.1 k q.2).2.1
  have h8 : b y.1 = b q.1 := h6 ▸ h.periodic_shift.1.int_mul k q.1
  simp only [h7, one_smul, Pi.zero_apply, zero_smul, add_zero, mul_one, mul_zero] at h5
  linarith [sq_nonneg (w.1.1 0)]

/-- **Curves between the two solid tori** near the knot do not hit the sheets. -/
theorem sheetHits_tubeMap (h : IsConormalFrame K b g N N') (hφ : IsParameter K b φ K₁ β)
    (hs : 0 < s) {ξ : Space → Space} (hξ : Continuous ξ) (hδ : 0 < δ)
    (hξK : ∀ t c c', |c| < δ → |c'| < δ → ⟪ξ (K 0 t + c • N t + c' • N' t),
      deriv (K 0) t + c • deriv N t + c' • deriv N' t⟫ = 0) :
    ∃ δ₀ > 0, ∀ δ' ∈ Ioo 0 δ₀, ∀ r, |r| < δ₀ → ∀ u : BareMap (range tubeBrane),
      (∀ p ∈ (𝓡∂ 2).interior u.carrier, ‖(u.toFun p).1 0‖ ∈ Ioo 1 2) →
        let v := tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' ∘ u.toFun
        sheetHits (U := thickening (ball 0 (1 / 2))) (zeroSheet ξ) (zeroSheet (-ξ)) v = 0 ∧
        sheetHits (U := thickening Annulus.region) (conormalSheet K b g N N' r 1)
          (conormalSheet K b g N N' (-r) 1) v = 0 := by
  obtain ⟨δ₁, hδ₁, h1, h2⟩ := exists_tube_radius h.toIsSpaceFrame
  obtain ⟨δ₂, hδ₂, h3⟩ := exists_isTubeRadius (hφ.isSpaceFrame h.toIsSpaceFrame)
  refine ⟨min δ (min δ₁ δ₂), lt_min hδ (lt_min hδ₁ hδ₂), fun δ' hδ' r hr u hu => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at hδ' hr
  obtain ⟨hδ0, hδ', hδ'₁, hδ'₂⟩ := hδ'
  have hz (z : tube) : z.1 0 ≠ 0 := norm_pos_iff.1 (lt_trans (by norm_num) z.2.1.1)
  have hre (z : tube) : |(δ' * z.1 1).re| < δ' ∧ |(δ' * z.1 2).re| < δ' := by
    have h4 {w : ℂ} (hw : ‖w‖ < 1) : |(δ' * w).re| < δ' := by
      rw [Complex.re_ofReal_mul, abs_mul, abs_of_pos hδ0]
      exact mul_lt_of_lt_one_right hδ0 ((Complex.abs_re_le_norm w).trans_lt hw)
    exact ⟨h4 z.2.2.1, h4 z.2.2.2⟩
  have hv : Continuous (tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ') := by
    have h4 : Continuous fun z : tube => ![(‖z.1 0‖ ^ (s * β / Real.log 2 - 1) : ℝ) * z.1 0,
        δ' * z.1 1, δ' * z.1 2] := by
      have h5 (j : Fin 3) : Continuous fun z : tube => z.1 j :=
        (continuous_apply j).comp continuous_subtype_val
      refine continuous_pi (Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩)
      · exact (Complex.continuous_ofReal.comp ((h5 0).norm.rpow_const fun z =>
          .inl (norm_ne_zero_iff.2 (hz z)))).mul (h5 0)
      · exact continuous_const.mul (h5 1)
      · exact continuous_const.mul (h5 2)
    refine continuous_iff_continuousAt.2 fun z => ContinuousAt.comp
      (g := scaledTube K₁ (N ∘ φ) (N' ∘ φ) s) ?_ h4.continuousAt
    exact ((h3 δ' ⟨hδ0, hδ'₂⟩).hasFDerivAt_scaledTube s ⟨mul_ne_zero
      (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 (hz z)) _).ne') (hz z),
        hre z⟩).1.continuousAt
  replace hv := hv.comp u.continuous_toFun
  have h4 (p : u.carrier) (hp : p ∈ (𝓡∂ 2).interior u.carrier) :
      ∃ (q : ℝ × (Fin 2 → ℝ)) (c : ℝ), ‖q.2‖ < δ' ∧ c ∈ Ioo 0 1 ∧
        (tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' (u.toFun p)).1 = tubeBase K N N' q ∧
        ⟪(tubeMap K₁ (N ∘ φ) (N' ∘ φ) s β δ' (u.toFun p)).2, tubeSpeed K N N' q⟫ = b q.1 * c := by
    obtain ⟨q, hq⟩ : ∃ q : ℝ × (Fin 2 → ℝ), q = (φ ((u.toFun p).1 0).arg,
      fun j => δ' * ((u.toFun p).1 j.succ).re) := ⟨_, rfl⟩
    have h5 : ‖q.2‖ < δ' := by
      rw [hq]
      refine (pi_norm_lt_iff hδ0).2 (Fin.forall_fin_two.2 ?_)
      simpa using hre (u.toFun p)
    have h6 := inner_tubeMap h.toIsSpaceFrame hφ hs hq (h1 q (h5.trans hδ'₁))
    have h7 := Real.log_pos one_lt_two
    exact ⟨q, _, h5, ⟨div_pos (Real.log_pos (hu p hp).1) h7, (div_lt_one h7).2
      (Real.log_lt_log (norm_pos_iff.2 (hz _)) (hu p hp).2)⟩, h6⟩
  refine ⟨sheetHits_eq_zero (continuous_zeroSheet hξ) (continuous_zeroSheet hξ.neg) hv ?_,
    sheetHits_eq_zero (continuous_conormalSheet h ?_) (continuous_conormalSheet h ?_) hv ?_⟩
  · intro p hp w
    obtain ⟨q, c, hq, hc, h5, h6⟩ := h4 p hp
    have h7 := h6 ▸ (mul_pos (h.shift_pos q.1).1 hc.1).ne'
    have h8 := hξK q.1 (q.2 0) (q.2 1) ((norm_le_pi_norm q.2 0).trans_lt (hq.trans hδ'))
      ((norm_le_pi_norm q.2 1).trans_lt (hq.trans hδ'))
    exact ⟨zeroSheet_ne w h5 h7 h8,
      zeroSheet_ne w h5 h7 ((inner_neg_left _ _).trans (neg_eq_zero.2 h8))⟩
  · exact fun q hq => h1 q (hq.trans_lt hr.2.1)
  · exact fun q hq => h1 q (hq.trans_lt ((abs_neg r).trans_lt hr.2.1))
  · intro p hp w
    obtain ⟨q, c, hq, hc, h5, h6⟩ := h4 p hp
    have h7 := h6.trans_lt (mul_lt_of_lt_one_right (h.shift_pos q.1).1 hc.2)
    exact ⟨conormalSheet_ne h h1 h2 hr.2.1 w (hq.trans hδ'₁) h5 h7,
      conormalSheet_ne h h1 h2 ((abs_neg r).trans_lt hr.2.1) w (hq.trans hδ'₁) h5 h7⟩

end BareCurves
