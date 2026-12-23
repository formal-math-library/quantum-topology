/-
Piecewise-linear maps of the plane which take rays below the origin to given rays.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Value.Ccw
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Turning rays of the plane into given ones

A map of the plane which is linear on cones, of positive determinant on each, injective and
positively homogeneous turns the rays at the origin.  Bends along lines through the origin are such
maps, and composites of them take any finitely many directions below the horizontal axis, from
left to right, to any finitely many directions in counterclockwise order.

## Main definitions

* `BordismPresentation.StringNets.IsPositiveConeMap`: these maps.

## Main results

* `BordismPresentation.StringNets.exists_isPositiveConeMap_rays`: the directions can be prescribed.
-/

namespace BordismPresentation.StringNets

open Complex Filter Topology Function

/-- A positively homogeneous injective continuous map of the plane which is everywhere one of
finitely many linear maps of positive determinant. -/
structure IsPositiveConeMap (F : ℂ → ℂ) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous F
  /-- The map is injective. -/
  injective : Injective F
  /-- Half-lines from the origin go to half-lines. -/
  smul : ∀ r : ℝ, 0 ≤ r → ∀ w, F (r • w) = r • F w
  /-- The linear pieces have positive determinant. -/
  pieces : ∃ A : Finset (ℂ →ₗ[ℝ] ℂ), (∀ a ∈ A, 0 < LinearMap.det a) ∧ ∀ w, ∃ a ∈ A, F w = a w

/-- The determinant of a linear map of the plane is the cross product of the images of `1` and
`I`. -/
theorem det_eq_cross (a : ℂ →ₗ[ℝ] ℂ) : LinearMap.det a = cross (a 1) (a I) := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI a, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, cross, mul_comm]

/-- The cross product of two multiples by one complex number. -/
theorem cross_mul_mul (c u v : ℂ) : cross (c * u) (c * v) = normSq c * cross u v := by
  simp only [cross, mul_re, mul_im, normSq_apply]; ring

theorem CcwVec.mul_left {u v w c : ℂ} (hc : c ≠ 0) (h : CcwVec u v w) :
    CcwVec (c * u) (c * v) (c * w) := by
  have hp := normSq_pos.2 hc
  simpa only [CcwVec, cross_mul_mul, mul_pos_iff_of_pos_left hp] using h

/-- A kink of slope `1 + c > 0` keeps the order of the reals. -/
theorem strictMono_kink {c : ℝ} (hc : 0 < 1 + c) : StrictMono fun x : ℝ => x + max x 0 * c := by
  intro s t hst
  dsimp only
  rcases le_total s 0 with hs | hs <;> rcases le_total t 0 with ht | ht <;>
    simp only [max_eq_left, max_eq_right, hs, ht] <;> rcases ht.eq_or_lt with ht' | ht' <;>
    nlinarith

namespace IsPositiveConeMap

variable {F G : ℂ → ℂ}

theorem comp (hG : IsPositiveConeMap G) (hF : IsPositiveConeMap F) :
    IsPositiveConeMap (G ∘ F) := by
  classical
  refine ⟨hG.continuous.comp hF.continuous, hG.injective.comp hF.injective,
    fun r hr w => by rw [comp_apply, hF.smul r hr, hG.smul r hr, comp_apply], ?_⟩
  obtain ⟨A, hA, hFA⟩ := hF.pieces
  obtain ⟨B, hB, hGB⟩ := hG.pieces
  refine ⟨Finset.image₂ (fun b a => b ∘ₗ a) B A, ?_, fun w => ?_⟩
  · simp only [Finset.forall_mem_image₂]
    intro b hb a ha
    rw [LinearMap.det_comp]
    exact mul_pos (hB b hb) (hA a ha)
  · obtain ⟨a, ha, e⟩ := hFA w
    obtain ⟨b, hb, e'⟩ := hGB (a w)
    exact ⟨_, Finset.mem_image₂_of_mem hb ha, by rw [comp_apply, e, e']; rfl⟩

/-- A linear map of positive determinant. -/
theorem of_linearMap (a : ℂ →ₗ[ℝ] ℂ) (ha : 0 < LinearMap.det a) : IsPositiveConeMap a where
  continuous := a.continuous_of_finiteDimensional
  injective := (LinearMap.equivOfDetNeZero a ha.ne').injective
  smul r _ w := map_smul a r w
  pieces := ⟨{a}, by simpa using ha, fun w => ⟨a, Finset.mem_singleton_self a, rfl⟩⟩

theorem id : IsPositiveConeMap fun w => w :=
  of_linearMap LinearMap.id (by simp)

/-- Multiplication by a nonzero complex number. -/
theorem mul_left {c : ℂ} (hc : c ≠ 0) : IsPositiveConeMap fun w => c * w :=
  of_linearMap (LinearMap.mulLeft ℝ c) <| by
    rw [det_eq_cross]
    simpa [cross, normSq_apply] using normSq_pos.2 hc

/-- A shear, with factor `1 + ℓ v`, of positive determinant. -/
theorem shear (ℓ : ℂ →ₗ[ℝ] ℝ) (v : ℂ) (h : 0 < 1 + ℓ v) :
    IsPositiveConeMap fun w => w + ℓ w • v := by
  refine of_linearMap (LinearMap.id + ℓ.smulRight v) ?_
  have hv : ℓ v = v.re * ℓ 1 + v.im * ℓ I := by
    have e := congrArg ℓ (show v.re • (1 : ℂ) + v.im • I = v by simp)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
    exact e.symm
  rw [det_eq_cross]
  simp [cross]
  linarith

/-- A bend along the line `ℓ = 0`: the identity on one side of it and a shear on the other. -/
theorem bend (ℓ : ℂ →ₗ[ℝ] ℝ) (v : ℂ) (h : 0 < 1 + ℓ v) :
    IsPositiveConeMap fun w => w + max (ℓ w) 0 • v where
  continuous := continuous_id.add
    ((ℓ.continuous_of_finiteDimensional.max continuous_const).smul continuous_const)
  injective w w' e := by
    have e₁ := congrArg ℓ e
    simp only [map_add, map_smul, smul_eq_mul] at e₁
    have : ℓ w = ℓ w' := (strictMono_kink h).injective e₁
    simpa [this] using e
  smul r hr w := by
    rw [map_smul, smul_eq_mul, smul_add, smul_smul, mul_max_of_nonneg _ _ hr, mul_zero]
  pieces := by
    classical
    obtain ⟨A₁, hA₁, h₁⟩ := (shear ℓ v h).pieces
    refine ⟨insert LinearMap.id A₁, fun a ha => ?_, fun w => ?_⟩
    · rcases Finset.mem_insert.1 ha with rfl | ha
      · simp
      · exact hA₁ a ha
    · rcases le_total (ℓ w) 0 with hw | hw
      · exact ⟨_, Finset.mem_insert_self _ _, by simp [hw]⟩
      · obtain ⟨a, ha, e⟩ := h₁ w
        exact ⟨a, Finset.mem_insert_of_mem ha, by simpa [hw] using e⟩

end IsPositiveConeMap

/-- The plane bent down along the vertical axis, by the slope `K`. -/
noncomputable def bendDown (K : ℝ) (w : ℂ) : ℂ :=
  w - (K * |w.re|) • I

theorem isPositiveConeMap_bendDown (K : ℝ) : IsPositiveConeMap (bendDown K) := by
  convert (IsPositiveConeMap.bend reLm ((-(2 * K)) • I) (by simp)).comp
    (IsPositiveConeMap.shear reLm (K • I) (by simp)) using 1
  funext w
  rcases le_total w.re 0 with hw | hw <;>
    simp [bendDown, hw, abs_of_nonpos, abs_of_nonneg, Complex.ext_iff] <;> ring

theorem bendDown_neg_bendDown (K : ℝ) (w : ℂ) : bendDown (-K) (bendDown K w) = w := by
  simp [bendDown]

/-- The point of slope `t` on the line one unit below the horizontal axis. -/
def below (t : ℝ) : ℂ :=
  ⟨t, -1⟩

/-- A vector below the axis is a positive multiple of the point of its slope. -/
theorem eq_smul_below {w : ℂ} (hw : w.im < 0) :
    w = (-w.im) • below (w.re / -w.im) := by
  refine Complex.ext ?_ ?_
  · simp [below, div_neg, mul_div_cancel₀ _ hw.ne]
  · simp [below]

/-- Increasing slopes below the axis are taken to increasing slopes by a composite of bends. -/
theorem exists_slope_map : ∀ {n : ℕ} {a b : Fin n → ℝ}, StrictMono a → StrictMono b →
    ∃ F, IsPositiveConeMap F ∧ (∃ φ : ℝ → ℝ, StrictMono φ ∧ ∀ t, F (below t) = below (φ t)) ∧
      ∀ i, F (below (a i)) = below (b i)
  | 0, _, _, _, _ => ⟨_, .id, ⟨fun t => t, strictMono_id, fun _ => rfl⟩, fun i => i.elim0⟩
  | 1, a, b, _, _ => by
    refine ⟨_, IsPositiveConeMap.shear ((a 0 - b 0) • imLm) 1 (by simp),
      ⟨fun t => t + (b 0 - a 0), fun s t h => by simpa using h, fun t => ?_⟩, fun i => ?_⟩
    · simp [below, Complex.ext_iff]
    · fin_cases i; simp [below, Complex.ext_iff]
  | n + 2, a, b, ha, hb => by
    obtain ⟨F, hF, ⟨φ, hφ, hFφ⟩, hi⟩ := exists_slope_map (a := a ∘ Fin.castSucc)
      (b := b ∘ Fin.castSucc) (ha.comp Fin.strictMono_castSucc) (hb.comp Fin.strictMono_castSucc)
    set p := b (Fin.castSucc (Fin.last n)) with hpd
    have hp : φ (a (Fin.castSucc (Fin.last n))) = p := by
      have := congrArg Complex.re ((hFφ _).symm.trans (hi (Fin.last n)))
      simpa [below] using this
    have hq : p < φ (a (Fin.last (n + 1))) := hp ▸ hφ (ha (Fin.castSucc_lt_last _))
    have hr : p < b (Fin.last (n + 1)) := hb (Fin.castSucc_lt_last _)
    set μ := (b (Fin.last (n + 1)) - p) / (φ (a (Fin.last (n + 1))) - p) with hμd
    have hμ : 0 < μ := div_pos (by linarith) (by linarith)
    set ℓ : ℂ →ₗ[ℝ] ℝ := reLm + p • imLm with hℓ
    -- the bend moves slopes above `p` only
    set ψ : ℝ → ℝ := fun t => t + (μ - 1) * max (t - p) 0 with hψd
    have hB : ∀ t, below t + max (ℓ (below t)) 0 • ((μ - 1 : ℝ) : ℂ) = below (ψ t) :=
      fun t => by simp [hℓ, hψd, below, Complex.ext_iff, sub_eq_add_neg]; ring
    have hψ : StrictMono ψ := fun s t hst => by
      have h := strictMono_kink (c := μ - 1) (by linarith)
        (show s - p < t - p by linarith)
      dsimp only at h
      simp only [hψd]
      linarith
    refine ⟨_, (IsPositiveConeMap.bend ℓ ((μ - 1 : ℝ) : ℂ) (by simpa [hℓ] using hμ)).comp hF,
      ⟨ψ ∘ φ, hψ.comp hφ, fun t => by rw [comp_apply, hFφ, hB]; rfl⟩, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      rw [comp_apply, hFφ, hB]
      congr 1
      simp only [hψd, hμd, max_eq_left (by linarith : 0 ≤ φ (a (Fin.last (n + 1))) - p)]
      field_simp [(sub_pos.2 hq).ne']
      ring
    | cast i =>
      rw [comp_apply, show F (below (a i.castSucc)) = below (b i.castSucc) from hi i, hB]
      congr 1
      have : b i.castSucc ≤ p := hb.monotone (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last _))
      simp [hψd, max_eq_right (sub_nonpos.2 this)]

/-- A direction just after `l` comes before every direction but that of `l`. -/
theorem eventually_ccwVec_turned {l v : ℂ} (hl : l ≠ 0) (hv : ¬ SameRay ℝ l v) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, CcwVec l (l * (1 + δ * I)) v := by
  have h₁ : ∀ δ : ℝ, cross l (l * (1 + δ * I)) = δ * normSq l := fun δ => by
    simp [cross, normSq_apply]; ring
  have h₂ : ∀ δ : ℝ, cross (l * (1 + δ * I)) v =
      cross l v - δ * (l.re * v.re + l.im * v.im) := fun δ => by simp [cross]; ring
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < cross l (l * (1 + δ * I)) :=
    eventually_mem_nhdsWithin.mono fun δ hδ => by rw [h₁]; exact mul_pos hδ (normSq_pos.2 hl)
  rcases lt_trichotomy 0 (cross l v) with hc | hc | hc
  · have : ∀ᶠ δ : ℝ in 𝓝 0, 0 < cross l v - δ * (l.re * v.re + l.im * v.im) :=
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.eventually_const_lt
        (by simpa using hc)
    filter_upwards [hp, nhdsWithin_le_nhds this] with δ h h'
    exact .inl ⟨h, by rwa [h₂]⟩
  · obtain ⟨r, rfl⟩ := exists_eq_smul_of_cross_eq_zero hl hc.symm
    have hr : r < 0 := by
      by_contra hr
      exact hv (SameRay.sameRay_nonneg_smul_right l (not_lt.1 hr))
    filter_upwards [hp] with δ h
    refine .inl ⟨h, ?_⟩
    rw [cross_smul_right]
    have : cross (l * (1 + δ * I)) l < 0 := by rw [cross_swap l]; linarith
    exact mul_pos_of_neg_of_neg hr this
  · filter_upwards [hp] with δ h
    exact .inr (.inr ⟨by rw [cross_swap l v]; linarith, h⟩)

/-- Two vectors which follow `I` counterclockwise are in their order from left to right once the
plane is bent down far enough. -/
theorem eventually_cross_bendDown {a b : ℂ} (h : CcwVec I a b) :
    ∀ᶠ K : ℝ in atTop, 0 < cross (bendDown K a) (bendDown K b) := by
  set D := |a.re| * b.re - a.re * |b.re| with hD
  have e : ∀ K, cross (bendDown K a) (bendDown K b) = cross a b + K * D := fun K => by
    simp [cross, bendDown, hD]; ring
  have : 0 < D ∨ (D = 0 ∧ 0 < cross a b) := by
    simp only [CcwVec, cross, I_re, I_im] at h
    rcases h with ⟨ha, hc⟩ | ⟨hc, hb⟩ | ⟨hb, ha⟩
    · rcases lt_or_ge 0 b.re with hb | hb
      · left; rw [hD, abs_of_neg (by linarith : a.re < 0), abs_of_pos hb]; nlinarith
      · right
        refine ⟨?_, by simpa [cross] using hc⟩
        rw [hD, abs_of_neg (by linarith : a.re < 0), abs_of_nonpos hb]; ring
    · rcases lt_or_ge a.re 0 with ha | ha
      · left; rw [hD, abs_of_neg ha, abs_of_pos (by linarith : 0 < b.re)]; nlinarith
      · right
        refine ⟨?_, by simpa [cross] using hc⟩
        rw [hD, abs_of_nonneg ha, abs_of_pos (by linarith : 0 < b.re)]; ring
    · left
      rw [hD, abs_of_neg (by linarith : a.re < 0), abs_of_pos (by linarith : 0 < b.re)]; nlinarith
  rcases this with hp | ⟨h0, hc⟩
  · filter_upwards [eventually_gt_atTop (-cross a b / D)] with K hK
    rw [e]
    rw [div_lt_iff₀ hp] at hK
    linarith
  · exact Eventually.of_forall fun K => by rw [e, h0]; linarith

/-- A vector not straight up lies below the axis once the plane is bent down far enough. -/
theorem eventually_im_bendDown {a : ℂ} (ha : ¬ SameRay ℝ I a) :
    ∀ᶠ K : ℝ in atTop, (bendDown K a).im < 0 := by
  have e : ∀ K, (bendDown K a).im = a.im - K * |a.re| := fun K => by simp [bendDown]
  rcases eq_or_ne a.re 0 with h | h
  · refine Eventually.of_forall fun K => ?_
    have : a.im < 0 := by
      by_contra hn
      refine ha ?_
      rw [show a = a.im • I from Complex.ext (by simp [h]) (by simp)]
      exact SameRay.sameRay_nonneg_smul_right I (not_lt.1 hn)
    simp [e, h, this]
  · filter_upwards [eventually_gt_atTop (a.im / |a.re|)] with K hK
    rw [div_lt_iff₀ (abs_pos.2 h)] at hK
    rw [e]; linarith

/-- **Prescribed directions.**  Directions in counterclockwise order are those of the images of
given directions below the axis, from left to right, under some positive cone map. -/
theorem exists_isPositiveConeMap_rays {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) {v : Fin n → ℂ}
    (hv : ∀ i, v i ≠ 0) (hne : ∀ i j, i ≠ j → ¬ SameRay ℝ (v i) (v j))
    (hccw : ∀ i j l, i < j → j < l → CcwVec (v i) (v j) (v l)) :
    ∃ F, IsPositiveConeMap F ∧ ∀ i, ∃ r : ℝ, 0 < r ∧ F (below (t i)) = r • v i := by
  cases n with
  | zero => exact ⟨_, .id, fun i => i.elim0⟩
  | succ n =>
    set l := v (Fin.last n) with hl
    -- a direction between the last and the first
    obtain ⟨δ, hδ, hδ0⟩ :=
      ((eventually_all.2 fun i : Fin n => eventually_ccwVec_turned (hv (Fin.last n))
          (hne (Fin.last n) i.castSucc (Fin.castSucc_lt_last i).ne')).and
        eventually_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
    have hδ0 : (0 : ℝ) < δ := hδ0
    set d := l * (1 + δ * I) with hd
    have hd0 : d ≠ 0 := mul_ne_zero (hv _) fun e => by simpa using congrArg Complex.re e
    have hld : 0 < cross l d := by
      rw [hd, show cross l (l * (1 + δ * I)) = δ * normSq l by
        simp [cross, normSq_apply]; ring]
      exact mul_pos hδ0 (normSq_pos.2 (hv _))
    -- seen from there the directions follow each other
    have hdij : ∀ i j, i < j → CcwVec d (v i) (v j) := by
      intro i j hij
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last (hij.trans_le (Fin.le_last j)).ne
      induction j using Fin.lastCases with
      | last => exact (hδ i).rotate
      | cast j =>
        have hl' := (hccw i.castSucc j.castSucc (Fin.last n) hij
          (Fin.castSucc_lt_last j)).rotate.rotate
        exact (hl'.rotate.trans (hδ i).rotate.rotate).rotate.rotate
    have hup : ∀ i, ¬ SameRay ℝ d (v i) := by
      intro i
      induction i using Fin.lastCases with
      | last =>
        intro h
        rcases h with h | h | ⟨a, b, ha, hb, hab⟩
        · exact hd0 h
        · exact hv _ h
        · have : a * cross l d = b * cross l l := by
            rw [← cross_smul_right, hab, cross_smul_right]
          rw [cross_self, mul_zero] at this
          exact (mul_pos ha hld).ne' this
      | cast i => exact (hδ i).rotate.ne
    set m : ℂ := I / d with hm
    have hm0 : m ≠ 0 := div_ne_zero I_ne_zero hd0
    have hmd : m * d = I := div_mul_cancel₀ I hd0
    have h₁ : ∀ i, ∀ᶠ K : ℝ in atTop, (bendDown K (m * v i)).im < 0 := fun i =>
      eventually_im_bendDown fun h => hup i <| by
        rw [← hmd] at h
        simpa [← mul_assoc, inv_mul_cancel₀ hm0] using
          h.map (LinearMap.mulLeft ℝ m⁻¹)
    have h₂ : ∀ i j, i < j → ∀ᶠ K : ℝ in atTop,
        0 < cross (bendDown K (m * v i)) (bendDown K (m * v j)) := fun i j hij =>
      eventually_cross_bendDown (hmd ▸ (hdij i j hij).mul_left hm0)
    obtain ⟨K, hK₁, hK₂⟩ := ((eventually_all.2 h₁).and (eventually_all.2 fun i =>
      eventually_all.2 fun j => eventually_imp_distrib_left.2 (h₂ i j))).exists
    set w : Fin (n + 1) → ℂ := fun i => bendDown K (m * v i) with hw
    have hs : StrictMono fun i => (w i).re / -(w i).im := fun i j hij => by
      have := hK₂ i j hij
      simp only [cross] at this
      rw [div_lt_div_iff₀ (neg_pos.2 (hK₁ i)) (neg_pos.2 (hK₁ j))]
      simp only [hw] at *
      linarith
    obtain ⟨Φ, hΦ, -, hΦv⟩ := exists_slope_map ht hs
    refine ⟨_, ((IsPositiveConeMap.mul_left (inv_ne_zero hm0)).comp
      (isPositiveConeMap_bendDown (-K))).comp hΦ,
      fun i => ⟨(-(w i).im)⁻¹, inv_pos.2 (neg_pos.2 (hK₁ i)), ?_⟩⟩
    have hi : w i = (-(w i).im) • below ((w i).re / -(w i).im) := eq_smul_below (hK₁ i)
    have e : below ((w i).re / -(w i).im) = (-(w i).im)⁻¹ • w i :=
      (inv_smul_smul₀ (neg_ne_zero.2 (hK₁ i).ne) _).symm.trans (congrArg _ hi.symm)
    have hr : 0 ≤ (-(w i).im)⁻¹ := (inv_pos.2 (neg_pos.2 (hK₁ i))).le
    rw [comp_apply, hΦv i, e, comp_apply, (isPositiveConeMap_bendDown (-K)).smul _ hr,
      mul_smul_comm]
    congr 1
    simp [hw, bendDown_neg_bendDown, hm0]

end BordismPresentation.StringNets
