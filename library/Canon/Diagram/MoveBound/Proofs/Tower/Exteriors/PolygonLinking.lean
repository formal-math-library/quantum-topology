/-
The linking number of two polygons.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Exteriors.OffsetLinking
import Canon.Lemmas.LowDimensionalTopology.Tower.GaussSegments

/-!
# Linking of two polygons

A polygon off another one links all its small roundings the same number of times, and this number
is bounded by the product of their numbers of vertices: both are straight off short intervals and
two segments have Gauss integral at most `2π`.

## Main results

* `LowDimensionalTopology.Tower.exists_linksTimes_polygon`.

This file contains auxiliary lemmas only.
-/

open Set Filter Reidemeister
open scoped Topology ContDiff

noncomputable section

namespace LowDimensionalTopology.Tower

variable {k m M : ℕ} {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
  {w : Fin k × ZMod M → EuclideanSpace ℝ (Fin 3)} {i : Fin k} {θ : ℝ}

/-- The coordinates are no longer than the vector. -/
theorem norm_coords3_le (x : EuclideanSpace ℝ (Fin 3)) : ‖Knot.coords3 x‖ ≤ ‖x‖ := by
  simp only [Knot.coords3_apply, Prod.norm_def, max_le_iff]
  exact ⟨PiLp.norm_apply_le x 0, PiLp.norm_apply_le x 1, PiLp.norm_apply_le x 2⟩

/-- A vector is at most twice as long as its coordinates. -/
theorem norm_le_two_mul_norm_coords3 (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ≤ 2 * ‖Knot.coords3 x‖ := by
  have h : ∀ j, |x j| ≤ ‖Knot.coords3 x‖ := fun j => by
    fin_cases j <;> simp [Knot.coords3_apply, Prod.norm_def]
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), h 0, h 1, h 2]

/-- A component rounded, in coordinates, run through in `2π`. -/
def roundedCoords (θ : ℝ) (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) (i : Fin k) (u : ℝ) :
    ℝ × ℝ × ℝ :=
  Knot.coords3 (roundedCurve θ v i (u * (m / (2 * Real.pi))))

/-- The velocity of a rounded component in coordinates. -/
theorem hasDerivAt_roundedCoords {x : EuclideanSpace ℝ (Fin 3)} {u : ℝ}
    (h : HasDerivAt (roundedCurve θ v i) x (u * (m / (2 * Real.pi)))) :
    HasDerivAt (roundedCoords θ v i) (Knot.coords3 (((m : ℝ) / (2 * Real.pi)) • x)) u := by
  have hc : HasDerivAt (fun y : ℝ => y * ((m : ℝ) / (2 * Real.pi))) ((m : ℝ) / (2 * Real.pi))
      u := by
    simpa using (hasDerivAt_id u).mul_const ((m : ℝ) / (2 * Real.pi))
  have h2 : HasDerivAt (fun y => roundedCurve θ v i (y * (m / (2 * Real.pi))))
      (((m : ℝ) / (2 * Real.pi)) • x) u := HasDerivAt.scomp (g₁ := roundedCurve θ v i) u h hc
  exact Knot.coords3.hasFDerivAt.comp_hasDerivAt u h2

/-- The velocity of a rounded component is at most that of its longest edge. -/
theorem norm_deriv_roundedCoords_le (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) {L : ℝ}
    (hL : ∀ a, ‖v (cyclicNext (Fin k) m a) - v a‖ ≤ L) (u : ℝ) :
    ‖deriv (roundedCoords θ v i) u‖ ≤ (m : ℝ) / (2 * Real.pi) * L := by
  rw [(hasDerivAt_roundedCoords (hasDerivAt_roundedCurve hθ hθ4 v i _)).deriv]
  refine (norm_coords3_le _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set x := u * ((m : ℝ) / (2 * Real.pi))
  obtain ⟨h0, h1⟩ := cornerRamp_slope_mem θ (x - round x)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 h1),
    abs_of_nonneg h0]
  have e1 := hL (i, ((round x - 1 : ℤ) : ZMod m))
  have e2 := hL (i, (round x : ℤ))
  simp only [cyclicNext, Int.cast_sub, Int.cast_one, sub_add_cancel] at e1 e2
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left e1 (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left e2 h0]

/-- Off short intervals round the points of its grid a rounded component is straight. -/
theorem exists_roundedCoords_eq [NeZero m] (hθ : 0 < θ) (hθ4 : θ ≤ 1 / 4) (j : ℕ) :
    ∃ P d, ∀ u ∈ Icc ((j : ℝ) * (2 * Real.pi / m) + 2 * Real.pi * θ)
        ((j + 1) * (2 * Real.pi / m) - 2 * Real.pi * θ),
      roundedCoords θ v i u = P + u • d ∧ deriv (roundedCoords θ v i) u = d := by
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 (NeZero.pos m)
  set e := edgeVec (cyclicNext (Fin k) m) v (i, ((j : ℤ) : ZMod m))
  refine ⟨Knot.coords3 (v (i, ((j : ℤ) : ZMod m)) - (j : ℝ) • e),
    Knot.coords3 (((m : ℝ) / (2 * Real.pi)) • e), fun u hu => ?_⟩
  set x := u * ((m : ℝ) / (2 * Real.pi)) with hx
  have h1 : (j : ℝ) + θ ≤ x ∧ x ≤ j + 1 - θ := by
    have hu1 := mul_le_mul_of_nonneg_right hu.1 (show 0 ≤ (m : ℝ) / (2 * Real.pi) by positivity)
    have hu2 := mul_le_mul_of_nonneg_right hu.2 (show 0 ≤ (m : ℝ) / (2 * Real.pi) by positivity)
    have e1 : ((j : ℝ) * (2 * Real.pi / m) + 2 * Real.pi * θ) * (m / (2 * Real.pi)) =
        j + θ * m := by
      field_simp
    have e2 : (((j : ℝ) + 1) * (2 * Real.pi / m) - 2 * Real.pi * θ) * (m / (2 * Real.pi)) =
        j + 1 - θ * m := by
      field_simp
    rw [e1] at hu1
    rw [e2] at hu2
    constructor <;> nlinarith
  have hfl : ⌊x⌋ = (j : ℤ) := Int.floor_eq_iff.2
    ⟨by push_cast; linarith, by push_cast; linarith⟩
  have habs : θ ≤ |x - round x| := by
    rw [abs_sub_round_eq_min, Int.fract, hfl]
    push_cast
    exact le_min (by linarith) (by linarith)
  constructor
  · rw [roundedCoords, ← hx, roundedCurve_eq_polyCurve hθ v i habs, polyCurve_eq_edgePoint,
      edgePoint_eq_add, Int.fract, hfl, ← map_smul, ← map_add, hx]
    congr 1
    simp only [e, edgeVec]
    push_cast
    module
  · rw [(hasDerivAt_roundedCoords (hasDerivAt_roundedCurve_of_le hθ hθ4 v i habs)).deriv, hfl]
    simp [e, edgeVec, cyclicNext]

/-- Roundings of a component run through at a given rate are smooth with the radius. -/
theorem contDiff_roundedCurve_rate {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hpos : ∀ z, 0 < r z)
    (hr4 : ∀ z, r z ≤ 1 / 4) (a : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => roundedCurve (r p.1) v i (p.2 * a) := by
  have hg : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, p.2 * a) :=
    contDiff_fst.prodMk (contDiff_snd.mul contDiff_const)
  have h := (contDiff_roundedCurve_family hr hpos hr4 v i).comp hg
  simp only [Function.comp_def] at h
  exact h

/-- A smooth curve apart from all smaller roundings links each of them as often as the largest. -/
theorem linksTimes_of_linkingIntegral_eq (hθ0 : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγC : ContDiff ℝ ∞ γ)
    (hγp : Function.Periodic γ (2 * Real.pi))
    (hne : ∀ δ ∈ Ioc (0 : ℝ) θ, ∀ x u, roundedCurve δ v i x ≠ γ u) {n : ℤ}
    (hn : Knot.linkingIntegral (fun u => roundedCurve θ v i (u * (m / (2 * Real.pi)))) γ =
      4 * Real.pi * n) : LinksTimes v i γ n := by
  have hper : ∀ δ, Function.Periodic (fun u => roundedCurve δ v i (u * (m / (2 * Real.pi))))
      (2 * Real.pi) := fun δ u => by
    simp only [add_mul, show 2 * Real.pi * ((m : ℝ) / (2 * Real.pi)) = m by field_simp,
      periodic_roundedCurve δ v i _]
  filter_upwards [Ioc_mem_nhdsGT hθ0] with δ hδ J hJ hp hJe ℓ hℓ
  have hmiss : ∀ z, ℓ z ∉ range J := fun z ⟨s, hs⟩ => by
    obtain ⟨u, rfl⟩ := Knot.exists_exp_eq z
    rw [hℓ, hJe] at hs
    exact hne δ hδ _ u hs
  refine ⟨hmiss, ?_⟩
  have h := Knot.linkingWith_mul_eq hJ hp (hγC.of_le (by simp)) ℓ hmiss hℓ
  set r : ℝ → ℝ := fun z => θ + Real.smoothTransition z * (δ - θ)
  have hr : ∀ z, r z ∈ Ioc (0 : ℝ) θ := fun z => by
    have := Real.smoothTransition.nonneg z
    have := Real.smoothTransition.le_one z
    constructor <;> simp only [r] <;> nlinarith [hδ.1, hδ.2]
  have hr' : ContDiff ℝ ∞ r :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hγ₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => γ p.2 := hγC.comp contDiff_snd
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := ENat.LEInfty.out
  have hK₂ : ContDiff ℝ 2 fun p : ℝ × ℝ => roundedCurve (r p.1) v i (p.2 * (m / (2 * Real.pi))) :=
    (contDiff_roundedCurve_rate (v := v) (i := i) hr' (fun z => (hr z).1)
      (fun z => (hr z).2.trans hθ4) ((m : ℝ) / (2 * Real.pi))).of_le h2
  have hfam := Knot.linkingIntegral_eq_of_contDiff_family
    (g₁ := fun z u => roundedCurve (r z) v i (u * (m / (2 * Real.pi)))) (g₂ := fun _ u => γ u)
    hK₂ (hγ₂.of_le h2) (fun z => hper (r z)) (fun _ => hγp)
    (fun z s u => hne _ (hr z) _ u) 0 1
  simp only [r, Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero,
    one_mul, add_sub_cancel] at hfam
  rw [show Knot.linkingIntegral J γ =
    Knot.linkingIntegral (fun u => roundedCurve δ v i (u * (m / (2 * Real.pi)))) fun u => γ u from
      congrArg (fun f => Knot.linkingIntegral f γ) (funext hJe), ← hfam, hn] at h
  exact_mod_cast mul_right_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) (h.trans (mul_comm _ _))

/-- The Gauss integral of two rounded polygons bounds their linking number. -/
theorem natAbs_le_of_linkingIntegral_eq [NeZero m] [NeZero M] (hθ0 : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    {ρ L₁ L₂ : ℝ} (hρ : 0 < ρ) (hθmM : θ * (2 * ((m : ℝ) + M)) ≤ 1)
    (hL₁ : ∀ a, ‖v (cyclicNext (Fin k) m a) - v a‖ ≤ L₁)
    (hL₂ : ∀ a, ‖w (cyclicNext (Fin k) M a) - w a‖ ≤ L₂)
    (hsep : ∀ s u, ρ ≤ ‖roundedCoords θ v i s - roundedCoords θ w i u‖)
    (herr : 6 * ((m : ℝ) / (2 * Real.pi) * L₁) * ((M : ℝ) / (2 * Real.pi) * L₂) / ρ ^ 2 *
      (2 * Real.pi) * (2 * (2 * Real.pi * θ)) * (m + M) ≤ 2 * Real.pi) {n : ℤ}
    (hn : Knot.linkingIntegral (fun u => roundedCurve θ v i (u * (m / (2 * Real.pi))))
      (fun u => roundedCurve θ w i (u * (M / (2 * Real.pi)))) = 4 * Real.pi * n) :
    n.natAbs ≤ m * M := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hpi := Real.pi_pos
  have hC : ∀ N : ℕ, ∀ u : Fin k × ZMod N → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ 1 (roundedCoords θ u i) := fun N u =>
    Knot.coords3.contDiff.comp (((contDiff_roundedCurve hθ0 hθ4 u i).comp
      (contDiff_id.mul contDiff_const)).of_le (by simp))
  have hbound := abs_gaussLinking_le (hC m v) (hC M w) (p := m) (q := M)
    (T := 2 * Real.pi) (η := 2 * Real.pi * θ) (h := 2 * Real.pi / m) (g := 2 * Real.pi / M)
    (by field_simp) (by field_simp) (by positivity) (by positivity)
    (by rw [le_div_iff₀ hm]; nlinarith [mul_pos hpi hθ0])
    (by rw [le_div_iff₀ hM]; nlinarith [mul_pos hpi hθ0])
    hρ hsep (norm_deriv_roundedCoords_le hθ0 hθ4 hL₁) (norm_deriv_roundedCoords_le hθ0 hθ4 hL₂)
    (fun j _ => exists_roundedCoords_eq hθ0 hθ4 j) fun l _ => exists_roundedCoords_eq hθ0 hθ4 l
  have h4 : GaussLinking.gaussLinking (2 * Real.pi) (roundedCoords θ v i) (roundedCoords θ w i) =
      4 * Real.pi * n := hn
  rw [h4, abs_mul, abs_of_pos (by positivity)] at hbound
  have h1 : (1 : ℝ) ≤ m * M := by exact_mod_cast Nat.mul_pos (NeZero.pos m) (NeZero.pos M)
  have h2 : |(n : ℝ)| ≤ m * M := by nlinarith [hbound.trans (add_le_add le_rfl herr)]
  have h3 : ((n.natAbs : ℕ) : ℝ) ≤ ((m * M : ℕ) : ℝ) := by
    push_cast
    rwa [Nat.cast_natAbs, Int.cast_abs]
  exact_mod_cast h3

/-- **Two polygons off one another** link a bounded number of times. -/
theorem exists_linksTimes_polygon [NeZero m] [NeZero M]
    (hoff : ∀ x, polyCurve w i x ∉ range (polyCurve v i)) :
    ∃ n : ℤ, n.natAbs ≤ m * M ∧
      LinksTimes v i (fun u => polyCurve w i (u * (M / (2 * Real.pi)))) n := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hrate : ∀ N : ℕ, 2 * Real.pi * ((N : ℝ) / (2 * Real.pi)) = N := fun N => by field_simp
  obtain ⟨ρ, hρ, hdist⟩ : ∃ ρ > 0, ∀ x y, ρ ≤ ‖polyCurve v i x - polyCurve w i y‖ := by
    have hP : IsCompact (range (polyCurve v i)) := by
      rw [← (periodic_polyCurve v i).image_Icc hm 0]
      exact isCompact_Icc.image (continuous_polyCurve v i)
    have hQ : IsCompact (range (polyCurve w i)) := by
      rw [← (periodic_polyCurve w i).image_Icc hM 0]
      exact isCompact_Icc.image (continuous_polyCurve w i)
    obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist hP hQ.isClosed
      (Set.disjoint_right.2 (by rintro _ ⟨y, rfl⟩; exact hoff y))
    refine ⟨r, NNReal.coe_pos.2 hr, fun x y => ?_⟩
    have h := h _ (mem_range_self x) _ (mem_range_self y)
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg, dist_eq_norm] at h
    exact h.le
  obtain ⟨L₁, -, hL₁⟩ := exists_pos_forall_ge_of_finite fun a : Fin k × ZMod m =>
    ‖v (cyclicNext (Fin k) m a) - v a‖
  obtain ⟨L₂, -, hL₂⟩ := exists_pos_forall_ge_of_finite fun a : Fin k × ZMod M =>
    ‖w (cyclicNext (Fin k) M a) - w a‖
  obtain ⟨δ₁, hδ₁, hnear₁⟩ := exists_isNearPolygon_roundedCurve v (show 0 < ρ / 4 by positivity)
  obtain ⟨δ₂, hδ₂, hnear₂⟩ := exists_isNearPolygon_roundedCurve w (show 0 < ρ / 4 by positivity)
  set C := 6 * ((m : ℝ) / (2 * Real.pi) * L₁) * ((M : ℝ) / (2 * Real.pi) * L₂) / (ρ / 4) ^ 2
  have herr : ∀ᶠ θ in 𝓝[>] (0 : ℝ),
      C * (2 * Real.pi) * (2 * (2 * Real.pi * θ)) * (m + M) ≤ 2 * Real.pi := by
    have h : Continuous fun θ : ℝ =>
        C * (2 * Real.pi) * (2 * (2 * Real.pi * θ)) * ((m : ℝ) + M) := by
      fun_prop
    exact nhdsWithin_le_nhds ((h.tendsto 0).eventually_le_const (by simp; positivity))
  obtain ⟨θ, hθC, hθ1, hθ2, hθ0⟩ := (herr.and ((eventually_nhdsWithin_of_eventually_nhds
    (Iio_mem_nhds (lt_min hδ₁ hδ₂))).and ((eventually_nhdsWithin_of_eventually_nhds (Iic_mem_nhds
      (show (0 : ℝ) < min (1 / 4) (1 / (2 * ((m : ℝ) + M))) by positivity))).and
        self_mem_nhdsWithin))).exists
  obtain ⟨hθv, hθw⟩ := lt_min_iff.1 hθ1
  obtain ⟨hθ4, hθmM⟩ := le_min_iff.1 hθ2
  replace hθ0 : 0 < θ := hθ0
  have hnw := hnear₂ θ ⟨hθ0, hθw⟩ w fun a => by simpa using hδ₂
  have hnv : ∀ δ ∈ Ioc (0 : ℝ) θ, IsNearPolygon (ρ / 4) v (roundedCurve δ v) := fun δ hδ =>
    hnear₁ δ ⟨hδ.1, hδ.2.trans_lt hθv⟩ v fun a => by simpa using hδ₁
  set γ := fun u => roundedCurve θ w i (u * (M / (2 * Real.pi))) with hγ
  have hγC : ContDiff ℝ ∞ γ :=
    (contDiff_roundedCurve hθ0 hθ4 w i).comp (contDiff_id.mul contDiff_const)
  have hγp : Function.Periodic γ (2 * Real.pi) := fun u => by
    simp only [hγ, add_mul, hrate, periodic_roundedCurve θ w i _]
  have hsep : ∀ δ ∈ Ioc (0 : ℝ) θ, ∀ x u, ρ / 2 ≤ ‖roundedCurve δ v i x - γ u‖ := fun δ hδ x u => by
    have h1 := (hnv δ hδ).norm_sub_le i x
    have h2 := hnw.norm_sub_le i (u * (M / (2 * Real.pi)))
    have h3 := hdist x (u * (M / (2 * Real.pi)))
    have h4 := norm_sub_le_norm_sub_add_norm_sub (polyCurve v i x) (roundedCurve δ v i x)
      (polyCurve w i (u * (M / (2 * Real.pi))))
    have h5 := norm_sub_le_norm_sub_add_norm_sub (roundedCurve δ v i x) (γ u)
      (polyCurve w i (u * (M / (2 * Real.pi))))
    rw [norm_sub_rev (polyCurve v i x) (roundedCurve δ v i x)] at h4
    simp only [hγ] at h5 ⊢
    linarith
  set K := fun u => roundedCurve θ v i (u * (m / (2 * Real.pi))) with hK
  have hne : ∀ δ ∈ Ioc (0 : ℝ) θ, ∀ x u, roundedCurve δ v i x ≠ γ u := fun δ hδ x u h => by
    have := hsep δ hδ x u
    rw [h, sub_self, norm_zero] at this
    linarith
  have hKC : ContDiff ℝ ∞ K :=
    (contDiff_roundedCurve hθ0 hθ4 v i).comp (contDiff_id.mul contDiff_const)
  obtain ⟨n, hn⟩ := Knot.exists_int_linkingIntegral (hKC.of_le (by simp)) (hγC.of_le (by simp))
    (fun u => by simp only [hK, add_mul, hrate, periodic_roundedCurve θ v i _]) hγp
    fun s u => hne θ ⟨hθ0, le_rfl⟩ _ u
  have hbound := natAbs_le_of_linkingIntegral_eq hθ0 hθ4 (show 0 < ρ / 4 by positivity)
    (le_div_iff₀ (by positivity) |>.1 hθmM) hL₁ hL₂ (fun s u => ?_) hθC hn
  swap
  · have h1 := hsep θ ⟨hθ0, le_rfl⟩ (s * (m / (2 * Real.pi))) u
    have h2 := norm_le_two_mul_norm_coords3 (roundedCurve θ v i (s * (m / (2 * Real.pi))) - γ u)
    rw [map_sub] at h2
    simp only [roundedCoords]
    simp only [hγ] at h1 h2
    linarith
  refine ⟨n, hbound, ?_⟩
  have hlink := linksTimes_of_linkingIntegral_eq hθ0 hθ4 hγC hγp hne hn
  refine hlink.congr_of_homotopy
    (fun z u => (1 - z) • γ u + z • polyCurve w i (u * (M / (2 * Real.pi))))
    (by have := hγC.continuous; have := continuous_polyCurve w i; fun_prop)
    (fun z u => by simp only [hγp u, add_mul, hrate, periodic_polyCurve w i _])
    (fun z hz u ⟨x, hx⟩ => ?_) (fun u => by simp) fun u => by simp
  have h1 := hnw.norm_sub_le i (u * (M / (2 * Real.pi)))
  have h2 := hdist x (u * (M / (2 * Real.pi)))
  rw [hx, show (1 - z) • γ u + z • polyCurve w i (u * (M / (2 * Real.pi))) -
      polyCurve w i (u * (M / (2 * Real.pi))) =
    (1 - z) • (γ u - polyCurve w i (u * (M / (2 * Real.pi)))) by module, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hz.2)] at h2
  simp only [hγ] at h2
  nlinarith [hz.1, norm_nonneg (roundedCurve θ w i (u * (M / (2 * Real.pi))) -
    polyCurve w i (u * (M / (2 * Real.pi))))]

end LowDimensionalTopology.Tower
