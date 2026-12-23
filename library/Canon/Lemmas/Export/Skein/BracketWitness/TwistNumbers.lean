import Canon.Lemmas.Export.Skein.BracketWitness.Bands

/-!
# Half-twist numbers of three bands

The flat annulus round the circle and the horizontal band along the figure eight are nowhere
vertical; the annulus with a left-handed full twist is vertical twice, with sign `-1` each time.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Export.BracketWitness

open Skein Skein.Fibred Skein.SurfaceDiagram Diagram Real

/-- The parameters with shadow at the origin of a figure eight differ by a half turn. -/
theorem eight_shadow_cases {s t : ℝ}
    (h : Reidemeister.shadowL (eightCurve s) = Reidemeister.shadowL (eightCurve t)) :
    (∃ k : ℤ, s - t = k * (2 * π)) ∨ (sin s = 0 ∧ sin t = 0 ∧ cos t = -cos s) := by
  rw [eightCurve, eightCurve, shadowL_vec, shadowL_vec] at h
  have h0 : sin s = sin t := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 : sin s * cos s = sin t * cos t := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  by_cases hs : sin s = 0
  · have e1 : cos s ^ 2 = cos t ^ 2 := by
      have a := sin_sq_add_cos_sq s
      have b := sin_sq_add_cos_sq t
      rw [← h0, hs] at b
      rw [hs] at a
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e1 with hc | hc
    · exact Or.inl (exists_sub_eq hc h0)
    · exact Or.inr ⟨hs, h0 ▸ hs, by linarith⟩
  · rw [← h0] at h1
    exact Or.inl (exists_sub_eq (mul_left_cancel₀ hs h1) h0)

/-- The shadows of the cores of bands along the figure eight are regular. -/
theorem isRegularOver_eight {v : ℝ → Space} {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands eightCurve v w)) :
    IsRegularOver spaceOrientation proj (fun i s => bands eightCurve v w i (s, 0)) univ := by
  have hpi : (2 * π) ≠ 0 := by positivity
  have key : ∀ i j s s', proj (bands eightCurve v w i (s, 0)) =
      proj (bands eightCurve v w j (s', 0)) → (i = j ∧ ∃ k : ℤ, s' = s + k) ∨
      (sin (2 * π * s) = 0 ∧ sin (2 * π * s') = 0 ∧ cos (2 * π * s') = -cos (2 * π * s)) := by
    intro i j s s' h
    have h' := congrArg logChart h
    rw [logChart_proj_eq, logChart_proj_eq, bands_core, bands_core] at h'
    refine (eight_shadow_cases h').imp_left fun ⟨k, hk⟩ => ⟨Subsingleton.elim i j, -k, ?_⟩
    apply mul_left_cancel₀ hpi
    push_cast
    linarith
  refine isRegularOver_of_exists_isFibreChart (isCoreSystem_of_isBandFamily hb)
    (fun i s _ => ⟨logChart, id, isFibreChart_id, proj_mem_source _, ?_⟩)
    (fun i j s s' _ h hne => ⟨logChart, id, isFibreChart_id, proj_mem_source _, ?_⟩)
    fun i j k s s' s'' _ h h' => ?_
  · rw [deriv_shadow contDiff_data.2.2.2.1 v w i s]
    exact smul_ne_zero hpi (shadowL_deriv_eightCurve_ne_zero _)
  · obtain ⟨hs, hs', hc⟩ := (key i j s s' h).resolve_left hne
    rw [deriv_shadow contDiff_data.2.2.2.1 v w i s, deriv_shadow contDiff_data.2.2.2.1 v w j s',
      LinearIndependent.pair_iff]
    intro a b hab
    simp only [deriv_eightCurve, shadowL_vec, hs, hs', hc] at hab
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hab
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hab
    simp at e0 e1
    have hc2 : cos (2 * π * s) * cos (2 * π * s) = 1 := by
      have := sin_sq_add_cos_sq (2 * π * s)
      rw [hs] at this
      linarith
    rw [hc2, mul_one] at e1
    have hne0 : cos (2 * π * s) ≠ 0 := fun h0 => by simp [h0] at hc2
    have hab' : (a - b) * (2 * π) = 0 := by
      refine mul_right_cancel₀ hne0 ?_
      linear_combination e0
    have hab2 : (a + b) * (2 * π) = 0 := by linear_combination e1
    have h1 := (mul_eq_zero.1 hab').resolve_right hpi
    have h2 := (mul_eq_zero.1 hab2).resolve_right hpi
    exact ⟨by linarith, by linarith⟩
  · rcases key i j s s' h with h1 | ⟨-, -, h1⟩
    · exact Or.inl h1
    rcases key j k s' s'' h' with h2 | ⟨-, -, h2⟩
    · exact Or.inr (Or.inl h2)
    rcases key i k s s'' (h.trans h') with h3 | ⟨hs, -, h3⟩
    · exact Or.inr (Or.inr h3)
    exfalso
    have := sin_sq_add_cos_sq (2 * π * s)
    rw [hs] at this
    nlinarith

/-- A nowhere vertical band has half-twist number zero. -/
theorem isHalfTwistNumber_zero {c v : ℝ → Space} {w : ℝ}
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands c v w))
    (hne : ∀ i s, twistDet proj logChart (bands c v w) i s ≠ 0) :
    IsHalfTwistNumber spaceOrientation proj (bands c v w) 0 := by
  refine ⟨∅, fun _ => 0, fun x => ?_, fun x hx => absurd hx (Finset.notMem_empty x), by simp⟩
  refine iff_of_false (Finset.notMem_empty x) fun hx => hne x.1 x.2 ?_
  exact (isFibreChart_id.isVerticalAt_iff hb.1 x.1 BoundarylessManifold.isInteriorPoint
    (proj_mem_source _)).1 hx.2

/-- The twist function of the flat annulus. -/
theorem twistDet_flat_ne_zero {w : ℝ} (hw : 0 < w) (i : Fin 1) (s : ℝ) :
    twistDet proj logChart (bands circleCurve radial w) i s ≠ 0 := by
  rw [twistDet_bands contDiff_data.1, deriv_circleCurve, radial, shadowL_vec, shadowL_vec]
  refine mul_ne_zero (by positivity) ?_
  simp [planeDet]
  nlinarith [sin_sq_add_cos_sq (2 * π * s)]

/-- The twist function of the band along the figure eight. -/
theorem twistDet_eight_ne_zero {w : ℝ} (hw : 0 < w) (i : Fin 1) (s : ℝ) :
    twistDet proj logChart (bands eightCurve eightNormal w) i s ≠ 0 := by
  rw [twistDet_bands contDiff_data.2.2.2.1]
  exact mul_ne_zero (by positivity) (planeDet_eight_pos _).ne'

/-- The flat annulus is a regular germ with half-twist number `0`. -/
theorem flat_germ {w : ℝ} (hw : 0 < w)
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands circleCurve radial w)) :
    IsRegularGerm spaceOrientation proj (bands circleCurve radial w) ∧
      IsHalfTwistNumber spaceOrientation proj (bands circleCurve radial w) 0 :=
  ⟨isRegularGerm_bands hb (isRegularOver_circle hb)
    fun i s h => absurd h (twistDet_flat_ne_zero hw i s),
    isHalfTwistNumber_zero hb (twistDet_flat_ne_zero hw)⟩

/-- The band along the figure eight is a regular germ with half-twist number `0`. -/
theorem eight_germ {w : ℝ} (hw : 0 < w)
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands eightCurve eightNormal w)) :
    IsRegularGerm spaceOrientation proj (bands eightCurve eightNormal w) ∧
      IsHalfTwistNumber spaceOrientation proj (bands eightCurve eightNormal w) 0 :=
  ⟨isRegularGerm_bands hb (isRegularOver_eight hb)
    fun i s h => absurd h (twistDet_eight_ne_zero hw i s),
    isHalfTwistNumber_zero hb (twistDet_eight_ne_zero hw)⟩

/-- The twist function of the twisted annulus. -/
theorem twistDet_twisted (w : ℝ) (i : Fin 1) :
    twistDet proj logChart (bands circleCurve turning w) i =
      fun s => -(2 * π * w * cos (2 * π * s)) := by
  funext s
  rw [twistDet_bands contDiff_data.1, deriv_circleCurve, turning, shadowL_vec, shadowL_vec]
  simp [planeDet]
  linear_combination (-(2 * π * w * cos (2 * π * s))) * sin_sq_add_cos_sq (2 * π * s)

/-- The derivative of the twist function of the twisted annulus. -/
theorem deriv_twistDet_twisted (w : ℝ) (i : Fin 1) (s : ℝ) :
    deriv (twistDet proj logChart (bands circleCurve turning w) i) s =
      2 * π * w * (2 * π) * sin (2 * π * s) := by
  rw [twistDet_twisted]
  have h1 : HasDerivAt (fun s => 2 * π * s) (2 * π) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  have h2 := ((h1.cos).const_mul (2 * π * w)).fun_neg
  exact h2.deriv.trans (by ring)

/-- The annulus with one left-handed full twist is a regular germ with half-twist number `-2`. -/
theorem twisted_germ {w : ℝ} (hw : 0 < w)
    (hb : IsBandFamily 𝓘(ℝ, Space) (bands circleCurve turning w)) :
    IsRegularGerm spaceOrientation proj (bands circleCurve turning w) ∧
      IsHalfTwistNumber spaceOrientation proj (bands circleCurve turning w) (-2) := by
  have hpw : 2 * π * w ≠ 0 := by positivity
  have hsin : ∀ s, cos (2 * π * s) = 0 → sin (2 * π * s) ≠ 0 := fun s hc hs => by
    simpa [hc, hs] using sin_sq_add_cos_sq (2 * π * s)
  have hz : ∀ i s, twistDet proj logChart (bands circleCurve turning w) i s = 0 ↔
      cos (2 * π * s) = 0 := fun i s => by
    simp [twistDet_twisted, hpw]
  have hv : ∀ i s, IsVerticalAt spaceOrientation proj (bands circleCurve turning w) i s ↔
      cos (2 * π * s) = 0 := fun i s =>
    (isFibreChart_id.isVerticalAt_iff hb.1 i BoundarylessManifold.isInteriorPoint
      (proj_mem_source _)).trans (hz i s)
  have hsimple : ∀ i s, twistDet proj logChart (bands circleCurve turning w) i s = 0 →
      deriv (twistDet proj logChart (bands circleCurve turning w) i) s ≠ 0 := fun i s h => by
    rw [deriv_twistDet_twisted]
    exact mul_ne_zero (by positivity) (hsin s ((hz i s).1 h))
  refine ⟨isRegularGerm_bands hb (isRegularOver_circle hb) hsimple,
    {((0 : Fin 1), (1 / 4 : ℝ)), ((0 : Fin 1), (3 / 4 : ℝ))}, fun _ => -1, fun x => ?_,
    fun x hx e ψ h hsrc => ?_, ?_⟩
  · obtain ⟨i, s⟩ := x
    rw [hv, Subsingleton.elim i 0]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and, mem_Ico]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨by norm_num, by norm_num⟩,
          by rw [show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]⟩
      · exact ⟨⟨by norm_num, by norm_num⟩,
          by rw [show 2 * π * (3 / 4) = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]⟩
    · rintro ⟨⟨h0, h1⟩, hc⟩
      obtain ⟨k, hk⟩ := cos_eq_zero_iff.1 hc
      have hs : s = (2 * (k : ℝ) + 1) / 4 := by
        refine mul_left_cancel₀ (show 2 * π ≠ 0 by positivity) ?_
        linear_combination hk
      have hk0 : (-1 : ℤ) < k := by
        have : (-1 : ℝ) < k := by linarith
        exact_mod_cast this
      have hk1 : k < 2 := by
        have : (k : ℝ) < 2 := by linarith
        exact_mod_cast this
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · left; rw [hs]; norm_num
      · right; rw [hs]; norm_num
  · obtain ⟨i, s⟩ := x
    have hc : cos (2 * π * s) = 0 := by
      rcases Finset.mem_insert.1 hx with hx | hx
      · obtain ⟨-, rfl⟩ := Prod.mk.injEq .. ▸ hx
        rw [show 2 * π * (1 / 4) = π / 2 by ring, cos_pi_div_two]
      · obtain ⟨-, rfl⟩ := Prod.mk.injEq .. ▸ Finset.mem_singleton.1 hx
        rw [show 2 * π * (3 / 4) = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
    have hr := h.mem_range _ BoundarylessManifold.isInteriorPoint hsrc
    have hne : deriv (fun s => logChart (proj (bands circleCurve turning w i (s, 0)))) s ≠ 0 := by
      rw [deriv_shadow contDiff_data.1]
      exact smul_ne_zero (by positivity) (shadowL_deriv_circleCurve_ne_zero _)
    rw [isFibreChart_id.twistSign_eq h hb.1 i ⟨_, rfl⟩ hr ((hz i s).2 hc) hne]
    have hid : ∀ q : Space, chartHeight id q = q 2 := fun q => by
      rw [chartHeight, show (id : Space → Space) = fun x => x from rfl]
      exact congrArg (fun y : Space => y 2)
        (Function.leftInverse_invFun Function.injective_id q)
    have hlift : twistLift proj logChart id (bands circleCurve turning w) i s =
        w * sin (2 * π * s) := by
      rw [twistLift]
      simp only [hid]
      have h0 : (fun s => bands circleCurve turning w i (s, 0) 2) = fun _ => (0 : ℝ) := by
        funext u
        rw [bands_core]
        simp [circleCurve]
      rw [h0, deriv_const, mul_zero, sub_zero]
      have h1 : (fun t => bands circleCurve turning w i (s, t) 2) =
          fun t => w * sin (2 * π * s) * t := by
        funext t
        simp [bands, curveBand, circleCurve, turning]
        ring
      rw [h1]
      simp
    rw [twistSign, hlift, deriv_twistDet_twisted, sign_mul, sign_mul, sign_pos hw,
      sign_pos (show 0 < 2 * π * w * (2 * π) by positivity)]
    rcases (hsin s hc).lt_or_gt with h' | h' <;> simp [h', sign_pos]
  · rw [Finset.sum_pair (by norm_num)]
    norm_num

/-- The circle in a vertical plane. -/
def verticalCurve (θ : ℝ) : Space := !₂[cos θ, 0, sin θ]

/-- A band round the vertical circle. -/
theorem exists_verticalBands : ∃ w : ℝ, 0 < w ∧
    IsBandFamily 𝓘(ℝ, Space) (bands verticalCurve (fun _ => !₂[0, 1, 0]) w) ∧
    ∃ L : FramedLink 𝓘(ℝ, Space) Space,
      (L : Set Space) = bandSet (bands verticalCurve (fun _ => !₂[0, 1, 0]) w) := by
  have hd : ∀ θ, deriv verticalCurve θ = !₂[-sin θ, 0, cos θ] := fun θ =>
    (hasDerivAt_vec (hasDerivAt_cos θ) (hasDerivAt_const θ 0) (hasDerivAt_sin θ)).deriv
  refine exists_bands ?_ contDiff_const (fun θ => by simp [verticalCurve]) (fun _ => rfl)
    (fun s t h => exists_sub_eq (by simpa [verticalCurve] using congrArg (fun x : Space => x 0) h)
      (by simpa [verticalCurve] using congrArg (fun x : Space => x 2) h)) fun θ => ?_
  · refine contDiff_piLp' 2 fun i => ?_
    fin_cases i <;> simp [verticalCurve] <;> fun_prop
  · rw [hd, LinearIndependent.pair_iff]
    intro a b hab
    have e0 := congrArg (fun x : Space => x 0) hab
    have e1 := congrArg (fun x : Space => x 1) hab
    have e2 := congrArg (fun x : Space => x 2) hab
    simp at e0 e1 e2
    refine ⟨?_, e1⟩
    rcases e0 with h | h
    · exact h
    rcases e2 with h' | h'
    · exact h'
    exact absurd (sin_sq_add_cos_sq θ) (by simp [h, h'])

/-- The shadow of the vertical circle stops at the parameter `0`. -/
theorem deriv_shadow_vertical (v : ℝ → Space) (w : ℝ) :
    deriv (fun s => logChart (proj (bands verticalCurve v w 0 (s, 0)))) 0 = 0 := by
  have hc : ContDiff ℝ ∞ verticalCurve := contDiff_piLp' 2 fun i => by
    fin_cases i <;> simp [verticalCurve] <;> fun_prop
  rw [deriv_shadow hc, mul_zero, show deriv verticalCurve 0 = !₂[-sin 0, 0, cos 0] from
    (hasDerivAt_vec (hasDerivAt_cos 0) (hasDerivAt_const 0 0) (hasDerivAt_sin 0)).deriv,
    shadowL_vec]
  ext i
  fin_cases i <;> simp

/-- A deformation of bands that keeps their cores, in a disc of the logarithmic chart, and ends
in a germ with simple vertical points does not change the half-twist number. -/
theorem deformation_eq [T2Space (EuclideanHalfSpace 2)] {c v : ℝ → Space} {w r : ℝ}
    (hr : ∀ θ, ‖Reidemeister.shadowL (c θ)‖ ≤ r) {a : ℤ}
    (hb : IsRegularGerm spaceOrientation proj (bands c v w) ∧
        IsHalfTwistNumber spaceOrientation proj (bands c v w) a)
    {G : ℝ → Fin 1 → ℝ × ℝ → Space} (hG : IsGermFamily 𝓘(ℝ, Space) G) (h0 : G 0 = bands c v w)
    (hfix : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, G u i (s, 0) = bands c v w i (s, 0))
    (hsimple : ∀ e ψ, IsFibreChart spaceOrientation proj e ψ → ∀ i s, proj (G 1 i (s,
        0)) ∈ e.source →
      twistDet proj e (G 1) i s = 0 → deriv (twistDet proj e (G 1) i) s ≠ 0)
    {h : ℤ} (hh : IsHalfTwistNumber spaceOrientation proj (G 1) h) : h = a := by
  obtain ⟨hreg, hn⟩ := hb
  have hcore : (fun i s => G 1 i (s, 0)) = fun i s => bands c v w i (s, 0) :=
    funext fun i => funext fun s => hfix 1 (right_mem_Icc.2 zero_le_one) i s
  refine (halfTwistNumber_eq_of_family hG (r := r) (fun u hu i s => by rw [hfix u hu, h0]) ?_
    (h0 ▸ hreg) ⟨hG.2 1 (right_mem_Icc.2 zero_le_one), hcore ▸ hreg.2.1, hsimple⟩
    (h0 ▸ hn) hh).symm
  intro i s
  rw [h0, bands_core]
  exact hr _

/-- The shadows of the circle and of the figure eight lie in the disc of radius `2`. -/
theorem norm_shadowL_le (θ : ℝ) : ‖Reidemeister.shadowL (circleCurve θ)‖ ≤ 2 ∧
    ‖Reidemeister.shadowL (eightCurve θ)‖ ≤ 2 := by
  rw [circleCurve, eightCurve, shadowL_vec, shadowL_vec, EuclideanSpace.norm_eq,
    EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Real.sqrt_le_left (by norm_num)]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have := sin_sq_add_cos_sq θ
  constructor <;> nlinarith [sq_nonneg (sin θ), sq_nonneg (cos θ), sq_nonneg (sin θ * cos θ)]

/-- The constant family of a band germ is a germ family. -/
theorem isGermFamily_const {g : Fin 1 → ℝ × ℝ → Space} (hg : IsBandGerm 𝓘(ℝ, Space) g) :
    IsGermFamily 𝓘(ℝ, Space) fun _ => g :=
  ⟨fun i => (hg.1 i).comp (contMDiff_iff_contDiff.2 contDiff_snd), fun _ _ => hg⟩

end Export.BracketWitness
