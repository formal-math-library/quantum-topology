/-
A square in a smooth closed disc with given germs at its three windows.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.AngleLift
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.CircleLift
import Canon.Bridge.Proofs.GilmerMasbaum.Standardisation.Extraction.SquareRim
import Canon.Lemmas.Manifold.GermExtension

/-!
# A square in a disc with given windows

Three germs of the plane that take short segments of the vertical axis onto the circle of a disc
are given.  The lift of the circle through the angles along the segments reparametrises the
circle; a map that fixes the circle and is the change of coordinates near the windows carries
the loop round the square onto it.

## Main results

* `Standardisation.Extraction.exists_chart_of_germs`: the chart of the square.
-/

noncomputable section

open Set Filter Function Complex Metric
open scoped Real Topology ContDiff Manifold

namespace Standardisation.Extraction

open Canon.PlaneCurves (IsLoop)

/-- The point of a band over a point near the window of a slot. -/
def windowInv (k : Fin 3) (w : ℂ) : ℂ :=
  ⟨slotSign k * (w.im - slotSign k), windowCoord k w⟩

/-- It inverts the arm of the slot. -/
theorem windowInv_arm (k : Fin 3) (z : ℂ) : windowInv k (arm k false z) = z := by
  refine Complex.ext ?_ ?_
  · simp [windowInv, arm]
    linear_combination z.re * slotSign_mul_self k
  · simp [windowInv, windowCoord, arm]
    linear_combination z.im * slotSign_mul_self k

/-- It is inverted by the arm of the slot. -/
theorem arm_windowInv (k : Fin 3) (w : ℂ) : arm k false (windowInv k w) = w := by
  refine Complex.ext ?_ ?_
  · simp [windowInv, windowCoord, arm]
    linear_combination -(slotX k - w.re) * slotSign_mul_self k
  · simp [windowInv, arm]
    linear_combination (w.im - slotSign k) * slotSign_mul_self k

/-- Three angles in cyclic order, the last one given. -/
theorem exists_ordered_angles (a : Fin 3 → ℝ) (root : Fin 3)
    (hne : ∀ i j, i ≠ j → ∀ m : ℤ, a i ≠ a j + m) :
    ∃ (σ : Equiv.Perm (Fin 3)) (b : Fin 3 → ℝ), σ 2 = root ∧
      (∀ i, ∃ m : ℤ, b i = a (σ i) + m) ∧ b 0 < b 1 ∧ b 1 < b 2 ∧ b 2 < b 0 + 1 := by
  set c : Fin 3 → ℝ := fun i => a root + Int.fract (a i - a root)
  have hc : ∀ i, ∃ m : ℤ, c i = a i + m := fun i =>
    ⟨-⌊a i - a root⌋, by simp only [c, Int.fract]; push_cast; ring⟩
  have hlo : ∀ i ≠ root, a root < c i ∧ c i < a root + 1 := fun i hi => by
    have h0 : Int.fract (a i - a root) ≠ 0 := fun h => by
      obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.1 h
      exact hne i root hi m (by linarith)
    exact ⟨lt_add_of_pos_right _ ((Int.fract_nonneg _).lt_of_ne (Ne.symm h0)),
      add_lt_add_right (Int.fract_lt_one _) _⟩
  have hcne : ∀ i j, i ≠ j → c i ≠ c j := fun i j hij h => by
    obtain ⟨m, hm⟩ := hc i
    obtain ⟨n, hn⟩ := hc j
    exact hne i j hij (n - m) (by push_cast; linarith)
  obtain ⟨p, q, hp, hq, hpq, hlt⟩ : ∃ p q, p ≠ root ∧ q ≠ root ∧ p ≠ q ∧ c p < c q := by
    have h3 : ∀ k : Fin 3, ∃ p q, p ≠ k ∧ q ≠ k ∧ p ≠ q := by decide
    obtain ⟨p, q, hp, hq, hpq⟩ := h3 root
    rcases (hcne p q hpq).lt_or_gt with h | h
    · exact ⟨p, q, hp, hq, hpq, h⟩
    · exact ⟨q, p, hq, hp, hpq.symm, h⟩
  have hinj : Injective ![p, q, root] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj),
    ![c p, c q, a root + 1], rfl, fun i => ?_, hlt, ?_, ?_⟩
  · fin_cases i
    · exact hc p
    · exact hc q
    · exact ⟨1, by simp⟩
  · simpa using (hlo q hq).2
  · simpa using (hlo p hp).1

/-- The circle covered by a lift. -/
theorem range_circle_comp {φ : ℝ → ℝ} (hφ : Continuous φ) (hper : ∀ t, φ (t + 1) = φ t + 1) :
    range (fun t => circleMap 0 1 (2 * π * φ t)) = sphere (0 : ℂ) 1 := by
  rw [← range_circleMap_two_pi]
  refine Subset.antisymm (range_subset_iff.2 fun t => ⟨φ t, rfl⟩) (range_subset_iff.2 fun s => ?_)
  have hsub : ∀ s ∈ Icc (φ 0) (φ 0 + 1), ∃ t, φ t = s := fun s hs => by
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc zero_le_one hφ.continuousOn
      (show s ∈ Icc (φ 0) (φ 1) by rwa [show φ 1 = φ 0 + 1 by simpa using hper 0])
    exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hsub (s - ⌊s - φ 0⌋)
    ⟨by linarith [Int.floor_le (s - φ 0)], by linarith [Int.lt_floor_add_one (s - φ 0)]⟩
  refine ⟨t, ?_⟩
  have h : Periodic (fun x : ℝ => circleMap 0 1 (2 * π * x)) 1 :=
    Canon.PlaneCurves.isLoop_circle.periodic
  simp only [ht]
  simpa using h.sub_int_mul_eq ⌊s - φ 0⌋ (x := s)

/-- An arc of the circle of period one misses the complementary arc. -/
theorem disjoint_circle_arcs {l r l' r' : ℝ} (h : r < l') (h' : r' < l + 1) :
    Disjoint ((fun t : ℝ => circleMap 0 1 (2 * π * t)) '' Icc l r)
      ((fun t : ℝ => circleMap 0 1 (2 * π * t)) '' Icc l' r') := by
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
  obtain ⟨m, hm⟩ := Canon.PlaneCurves.isLoop_circle.inj s t he.symm
  have h1 : (0 : ℝ) < m := by linarith [hs.2, ht.1]
  have h2 : (m : ℝ) < 1 := by linarith [hs.1, ht.2]
  norm_cast at h1 h2
  omega

/-- A map that fixes an arc of the unit circle fixes its tangent vectors. -/
theorem fderiv_apply_mul_I_of_fix_arc {g : ℂ → ℂ} {t₀ : ℝ}
    (hd : DifferentiableAt ℝ g (circleMap 0 1 (2 * π * t₀)))
    (hfix : ∀ᶠ t in 𝓝 t₀, g (circleMap 0 1 (2 * π * t)) = circleMap 0 1 (2 * π * t)) :
    fderiv ℝ g (circleMap 0 1 (2 * π * t₀)) (circleMap 0 1 (2 * π * t₀) * I) =
      circleMap 0 1 (2 * π * t₀) * I := by
  have he : HasDerivAt (fun t : ℝ => circleMap 0 1 (2 * π * t))
      ((2 * π) • (circleMap 0 1 (2 * π * t₀) * I)) t₀ := by
    simpa [Function.comp_def] using (hasDerivAt_circleMap 0 1 (2 * π * t₀)).scomp t₀
      ((hasDerivAt_id t₀).const_mul (2 * π))
  have h := (hd.hasFDerivAt.comp_hasDerivAt t₀ he).unique (he.congr_of_eventuallyEq hfix)
  rw [map_smul] at h
  exact smul_right_injective ℂ (show (2 * π : ℝ) ≠ 0 by positivity) h

/-- **The square.**  Germs with positive Jacobian that take short segments of the vertical axis
to three places of the circle of a disc, the right of the axis outside the disc, are the germs at
the windows of a chart that takes the square into the disc; a given one is in the slot `0`. -/
theorem exists_chart_of_germs (P : ℂ ≃ₘ[ℝ] ℂ) (hP : ∀ z, 0 < (fderiv ℝ P z).det)
    {H : Fin 3 → ℂ → ℂ} {O : Fin 3 → Set ℂ} (hO : ∀ i, IsOpen (O i))
    (hH : ∀ i, ContDiffOn ℝ ∞ (H i) (O i)) (hHd : ∀ i, ∀ z ∈ O i, 0 < (fderiv ℝ (H i) z).det)
    {η : ℝ} (hη : 0 < η) (hseg : ∀ i (y : ℝ), |y| ≤ η → (⟨0, y⟩ : ℂ) ∈ O i)
    (hcircle : ∀ i (y : ℝ), |y| ≤ η → H i ⟨0, y⟩ ∈ P '' sphere 0 1)
    (hout : ∀ i, ∀ z ∈ O i, 0 < z.re → H i z ∉ P '' closedBall 0 1)
    (hne : ∀ i j, i ≠ j → H i ⟨0, 0⟩ ≠ H j ⟨0, 0⟩) (root : Fin 3) :
    ∃ ε₀ > 0, ∃ π₀ : Equiv.Perm (Fin 3), π₀ root = 0 ∧ ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      ∃ D : ℂ ≃ₘ[ℝ] ℂ, (∀ z, 0 < (fderiv ℝ D z).det) ∧
        D '' stdSquare ⊆ P '' closedBall 0 1 ∧ ∀ i, ∀ y ∈ Icc (-2 : ℝ) 2,
          (fun z => D (arm (π₀ i) false z)) =ᶠ[𝓝 (⟨0, y⟩ : ℂ)]
            fun z => H i ⟨z.re, ε * z.im⟩ := by
  set e : ℝ → ℂ := fun t => circleMap 0 1 (2 * π * t) with he
  -- the germs read in the disc
  set Q : Fin 3 → ℂ → ℂ := fun i => P.symm ∘ H i
  have hQ : ∀ i, ContDiffOn ℝ ∞ (Q i) (O i) := fun i => P.symm.contDiff.comp_contDiffOn (hH i)
  have hQd : ∀ i, ∀ z ∈ O i, 0 < (fderiv ℝ (Q i) z).det := fun i z hz => by
    have hd := (hH i).contDiffAt ((hO i).mem_nhds hz) |>.differentiableAt (by simp)
    have h1 : fderiv ℝ (H i) z =
        (fderiv ℝ P (Q i z)).comp (fderiv ℝ (Q i) z) := by
      rw [← fderiv_comp z (P.contDiff.differentiable (by simp) _)
        ((P.symm.contDiff.differentiable (by simp) _).comp z hd)]
      congr 1
      funext w
      exact (P.apply_symm_apply _).symm
    have h2 := hHd i z hz
    rw [h1, Canon.det_clm_comp] at h2
    exact (mul_pos_iff.1 h2).elim (fun h => h.2) fun h => absurd h.1 (not_lt.2 (hP _).le)
  have hQc : ∀ i (y : ℝ), |y| ≤ η → ‖Q i ⟨0, y⟩‖ = 1 := fun i y hy => by
    obtain ⟨v, hv, hve⟩ := hcircle i y hy
    simp only [Q, comp_apply, ← hve, P.symm_apply_apply]
    exact mem_sphere_zero_iff_norm.1 hv
  have hQo : ∀ i, ∀ z ∈ O i, 0 < z.re → 1 ≤ ‖Q i z‖ := fun i z hz hre => by
    by_contra h
    exact hout i z hz hre
      ⟨Q i z, mem_closedBall_zero_iff.2 (not_le.1 h).le, P.apply_symm_apply _⟩
  have hη0 : |(0 : ℝ)| ≤ η := by simpa using hη.le
  have hang : ∀ i, ∃ a : ℝ, e a = Q i ⟨0, 0⟩ := fun i => by
    have h : Q i ⟨0, 0⟩ ∈ range e := by
      rw [he, range_circleMap_two_pi]
      exact mem_sphere_zero_iff_norm.2 (hQc i 0 hη0)
    exact h
  choose a ha using hang
  have hper : Periodic e 1 := Canon.PlaneCurves.isLoop_circle.periodic
  obtain ⟨σ, b, hσ, hbm, hb01, hb12, hb20⟩ := exists_ordered_angles a root fun i j hij m h =>
    hne i j hij (P.symm.injective (show Q i _ = Q j _ by
      rw [← ha i, ← ha j, h]
      simpa using hper.int_mul m (a j)))
  have hbe : ∀ j, e (b j) = Q (σ j) ⟨0, 0⟩ := fun j => by
    obtain ⟨m, hm⟩ := hbm j
    rw [hm, ← ha]
    simpa using hper.int_mul m (a (σ j))
  choose ηv v hηv0 hηvle hv0 hv using fun j =>
    exists_angle (hO (σ j)) (hQ (σ j)) (hQd (σ j)) hη (hseg (σ j)) (hQc (σ j)) (hQo (σ j)) (hbe j)
  -- how small the windows are
  have hvc : ∀ j, ContinuousAt (v j) 0 := fun j =>
    (hv j 0 (by simpa using hηv0 j)).1.continuousAt
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ j, |2 * ε| < ηv j) ∧ v 0 (2 * ε) < v 1 (-(2 * ε)) ∧
      v 1 (2 * ε) < v 2 (-(2 * ε)) ∧ v 2 (2 * ε) < v 0 (-(2 * ε)) + 1 := by
    have h2 : ∀ j, ContinuousAt (fun ε => v j (2 * ε)) 0 := fun j =>
      ContinuousAt.comp_of_eq (hvc j) (by fun_prop) (by simp)
    have h3 : ∀ j, ContinuousAt (fun ε => v j (-(2 * ε))) 0 := fun j =>
      ContinuousAt.comp_of_eq (hvc j) (by fun_prop) (by simp)
    refine (eventually_all.2 fun j => ?_).and (((h2 0).eventually_lt (h3 1) ?_).and
      (((h2 1).eventually_lt (h3 2) ?_).and ((h2 2).eventually_lt
        ((h3 0).add continuousAt_const) ?_)))
    · have hc : ContinuousAt (fun ε : ℝ => |2 * ε|) 0 := by fun_prop
      exact hc.eventually (Iio_mem_nhds (by simpa using hηv0 j))
    all_goals simpa [hv0]
  obtain ⟨ε₁, hε₁, hε₁e⟩ := Metric.eventually_nhds_iff.1 hsmall
  refine ⟨ε₁ / 2, half_pos hε₁, σ.symm.trans (finRotate 3), ?_, fun ε hε => ?_⟩
  · rw [Equiv.trans_apply, σ.symm_apply_eq.2 hσ.symm]
    rfl
  have hrot : ∀ j, finRotate 3 j = windowSlot j := by
    intro j
    fin_cases j <;> rfl
  obtain ⟨hε2, hu01, hu12, hu20⟩ := hε₁e (show dist ε 0 < ε₁ by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hε.1]
    linarith [hε.2])
  obtain ⟨c, l, r, hc, hsquare, hlr, h01, h12, h20, hwin⟩ := exists_squareRim
  set y : Fin 3 → ℝ → ℝ := fun j t => windowCoord (windowSlot j) (c t)
  have hyc : ∀ j, ContDiff ℝ ∞ (y j) := fun j =>
    contDiff_const.mul (contDiff_const.sub (reCLM.contDiff.comp hc.contDiff))
  have hyb : ∀ j, ∀ t ∈ Icc (l j) (r j), |y j t| ≤ 2 := fun j t ht => by
    have hm : MonotoneOn (y j) (Icc (l j) (r j)) :=
      (strictMonoOn_of_deriv_pos (convex_Icc _ _) (hyc j).continuous.continuousOn
        fun s hs => ((hwin j).1 s (interior_subset hs)).2).monotoneOn
    rw [abs_le]
    constructor
    · rw [← (hwin j).2.1]
      exact hm (left_mem_Icc.2 (hlr j).le) ht ht.1
    · rw [← (hwin j).2.2]
      exact hm ht (right_mem_Icc.2 (hlr j).le) ht.2
  have hεy : ∀ j, ∀ t ∈ Icc (l j) (r j), |ε * y j t| < ηv j := fun j t ht => by
    refine lt_of_le_of_lt ?_ (hε2 j)
    rw [abs_mul, abs_mul, abs_two, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hyb j t ht) (abs_nonneg ε)
  -- the lift through the angles
  set u : Fin 3 → ℝ → ℝ := fun j t => v j (ε * y j t)
  have hu : ∀ j, IncreasingOn (u j) (l j) (r j) := fun j t ht => by
    have hc1 : ContinuousAt (fun s => |ε * y j s|) t :=
      (continuous_const.mul (hyc j).continuous).abs.continuousAt
    refine ⟨(hc1.eventually (Iio_mem_nhds (hεy j t ht))).mono fun s hs =>
      (hv j _ hs).1.comp s (contDiff_const.mul (hyc j)).contDiffAt, ?_⟩
    have h1 := ((hyc j).differentiable (by simp) t).hasDerivAt.const_mul ε
    rw [show u j = v j ∘ fun s => ε * y j s from rfl,
      ((((hv j _ (hεy j t ht)).1.differentiableAt (by simp)).hasDerivAt).comp t h1).deriv]
    exact mul_pos (hv j _ (hεy j t ht)).2.1 (mul_pos hε.1 ((hwin j).1 t ht).2)
  have hend : ∀ j, u j (l j) = v j (-(2 * ε)) ∧ u j (r j) = v j (2 * ε) := fun j => by
    simp only [u, y, (hwin j).2.1, (hwin j).2.2]
    constructor <;> ring_nf
  obtain ⟨φ, hφ, hφd, hφ1, hφu⟩ := exists_lift hu (hlr 0).le h01 (hlr 1).le h12 (hlr 2).le h20
    (by rwa [(hend 0).2, (hend 1).1]) (by rwa [(hend 1).2, (hend 2).1])
    (by rwa [(hend 2).2, (hend 0).1])
  set c₁ : ℝ → ℂ := fun t => P (e (φ t))
  have hcP : IsLoop (P ∘ e) := by
    refine ⟨P.contDiff.comp Canon.PlaneCurves.isLoop_circle.contDiff,
      fun t => congrArg P (hper t), fun s t h => Canon.PlaneCurves.isLoop_circle.inj s t
        (P.injective h), fun t => ?_⟩
    rw [((P.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      (Canon.PlaneCurves.isLoop_circle.contDiff.differentiable (by simp) t).hasDerivAt).deriv]
    exact fun h0 => Canon.PlaneCurves.isLoop_circle.deriv_ne t
      (((fderiv ℝ P (e t)).toContinuousLinearEquivOfDetNeZero (hP _).ne').injective
        (by simpa using h0))
  have hc₁ : IsLoop c₁ := isLoop_comp hcP hφ hφd hφ1
  have hr₁ : range c₁ = P '' sphere 0 1 := by
    rw [← range_circle_comp hφ.continuous hφ1, ← range_comp]
    rfl
  obtain ⟨D₀, hD₀⟩ := exists_disc_param hc
  obtain ⟨D₂, hD₂⟩ := exists_disc_param hc₁
  have hD₂ball : D₂ '' closedBall 0 1 = P '' closedBall 0 1 := by
    rw [← closure_inside_range_of_param hD₂, hr₁]
    show closure (Jordan.inside (P.toHomeomorph '' sphere 0 1)) = _
    rw [Jordan.inside_image, Jordan.inside_sphere one_pos, ← P.toHomeomorph.image_closure,
      closure_ball (0 : ℂ) one_ne_zero]
    rfl
  -- the change of coordinates near a window
  set k : Fin 3 → Fin 3 := windowSlot
  set sc : Fin 3 → ℂ → ℂ := fun j w => ⟨(windowInv (k j) w).re, ε * (windowInv (k j) w).im⟩
  have hsc : ∀ j, ContDiff ℝ ∞ (sc j) := fun j => by
    have h : sc j = fun w => ((slotSign (k j) * (w.im - slotSign (k j)) : ℝ) : ℂ) +
        ((ε * (10 * slotSign (k j) * (slotX (k j) - w.re)) : ℝ) : ℂ) * I := by
      funext w
      apply Complex.ext <;> simp [sc, windowInv, windowCoord]
    rw [h]
    exact (ofRealCLM.contDiff.comp (contDiff_const.mul (imCLM.contDiff.sub contDiff_const))).add
      ((ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.mul
        (contDiff_const.sub reCLM.contDiff)))).mul contDiff_const)
  set N : Fin 3 → Set ℂ := fun j => sc j ⁻¹' O (σ j) ∩
    ((Ioo (-1 : ℝ) 1) ×ℂ (Ioo (slotSign (k j) - 1) (slotSign (k j) + 1)))
  have hN : ∀ j, IsOpen (N j) := fun j =>
    ((hO _).preimage (hsc j).continuous).inter (isOpen_Ioo.reProdIm isOpen_Ioo)
  set V₀ : Fin 3 → Set ℂ := fun j => D₀ ⁻¹' N j
  set gl : Fin 3 → ℂ → ℂ := fun j z => D₂.symm (H (σ j) (sc j (D₀ z)))
  have hgl : ∀ j, ContDiffOn ℝ ∞ (gl j) (V₀ j) := fun j =>
    D₂.symm.contDiff.comp_contDiffOn ((hH _).comp
      ((hsc j).comp D₀.contDiff).contDiffOn fun z hz => hz.1)
  -- the parameters that fit
  have hgood : ∀ j, ∀ t ∈ Icc (l j) (r j), ∀ᶠ s in 𝓝 t,
      e s ∈ V₀ j ∧ gl j (e s) = e s := by
    intro j t ht
    have h1 : ∀ᶠ s in 𝓝 t, |ε * y j s| < ηv j :=
      ((continuous_const.mul (hyc j).continuous).abs.continuousAt).eventually
        (Iio_mem_nhds (hεy j t ht))
    have hy2 : ∀ᶠ s in 𝓝 t, |y j s| < 5 / 2 :=
      ((hyc j).continuous.abs.continuousAt).eventually
        (Iio_mem_nhds (lt_of_le_of_lt (hyb j t ht) (by norm_num)))
    filter_upwards [h1, hy2, (hφu j t ht), ((hwin j).1 t ht).1] with s hs hs2 hsφ hsim
    have hsc' : sc j (c s) = ⟨0, ε * y j s⟩ := by
      apply Complex.ext <;> simp [sc, windowInv, y, k, hsim]
    have hmem : sc j (c s) ∈ O (σ j) := by
      rw [hsc']
      exact hseg _ _ (hs.le.trans (hηvle j))
    have hre : (c s).re ∈ Ioo (-1 : ℝ) 1 := by
      obtain ⟨h5, h6⟩ := abs_lt.1 hs2
      simp only [y, windowCoord] at h5 h6
      generalize windowSlot j = i at h5 h6
      fin_cases i <;> simp [slotSign, slotX] at h5 h6 <;> constructor <;> linarith
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show sc j (D₀ (e s)) ∈ O (σ j)
      rw [hD₀]
      exact hmem
    · show D₀ (e s) ∈ _
      rw [hD₀, mem_reProdIm]
      exact ⟨hre, by rw [hsim]; constructor <;> linarith⟩
    · show D₂.symm (H (σ j) (sc j (D₀ (e s)))) = e s
      rw [hD₀, hsc', show H (σ j) ⟨0, ε * y j s⟩ = D₂ (e s) from ?_, D₂.symm_apply_apply]
      rw [hD₂]
      show _ = P (e (φ s))
      rw [hsφ, show e (u j s) = Q (σ j) ⟨0, ε * y j s⟩ from (hv j _ hs).2.2]
      exact (P.apply_symm_apply _).symm
  -- neighbourhoods of the windows on the circle
  have hgrow : ∀ j, ∃ ν > 0, r j + ν < l j - ν + 1 ∧
      ∀ s ∈ Icc (l j - ν) (r j + ν), e s ∈ V₀ j ∧ gl j (e s) = e s := by
    intro j
    obtain ⟨d, hd, hsub⟩ := isCompact_Icc.exists_thickening_subset_open isOpen_interior
      fun t ht => mem_interior_iff_mem_nhds.2 (hgood j t ht)
    have hgap : r j < l j + 1 := by
      fin_cases j <;> simp <;> linarith [hlr 0, hlr 1, hlr 2]
    obtain ⟨ν, hνd⟩ : ∃ ν, ν = min d (l j + 1 - r j) / 3 := ⟨_, rfl⟩
    have hν : 0 < ν := by linarith [lt_min hd (sub_pos.2 hgap)]
    refine ⟨ν, hν, by linarith [min_le_right d (l j + 1 - r j)], fun s hs =>
      interior_subset (s := {s | e s ∈ V₀ j ∧ gl j (e s) = e s})
        (hsub (mem_thickening_iff.2 ⟨max (l j) (min s (r j)),
          ⟨le_max_left _ _, max_le (hlr j).le (min_le_right _ _)⟩, ?_⟩))⟩
    rw [Real.dist_eq, abs_lt]
    have hνd' : ν < d := by linarith [min_le_left d (l j + 1 - r j)]
    rcases le_total s (l j) with h | h
    · rw [max_eq_left ((min_le_left _ _).trans h)]
      constructor <;> linarith [hs.1]
    · rw [max_eq_right (le_min h (hlr j).le)]
      rcases le_total s (r j) with h' | h'
      · rw [min_eq_left h']
        constructor <;> linarith
      · rw [min_eq_right h']
        constructor <;> linarith [hs.2]
  choose ν hν hνgap hνgood using hgrow
  set A : Fin 3 → Set ℂ := fun j => e '' Icc (l j) (r j)
  have hA : ∀ j, IsCompact (A j) := fun j =>
    isCompact_Icc.image Canon.PlaneCurves.isLoop_circle.contDiff.continuous
  have hAd : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    have d01 := disjoint_circle_arcs (l := l 0) (r := r 0) (r' := r 1) h01
      (by linarith [hlr 2])
    have d02 := disjoint_circle_arcs (l := l 0) (r := r 0) (l' := l 2) (r' := r 2)
      (by linarith [hlr 1]) h20
    have d12 := disjoint_circle_arcs (l := l 1) (r := r 1) (r' := r 2) h12
      (by linarith [hlr 0])
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact d01
      | exact d01.symm
      | exact d02
      | exact d02.symm
      | exact d12
      | exact d12.symm
  set others : Fin 3 → Set ℂ := fun j => ⋃ i ∈ ({j}ᶜ : Set (Fin 3)), A i
  set V : Fin 3 → Set ℂ := fun j => (V₀ j ∩ (e '' Icc (r j + ν j) (l j - ν j + 1))ᶜ) ∩
    {z | infDist z (A j) < infDist z (others j)}
  have hVo : ∀ j, IsOpen (V j) := fun j =>
    (((hN j).preimage D₀.continuous).inter
      (isCompact_Icc.image
        Canon.PlaneCurves.isLoop_circle.contDiff.continuous).isClosed.isOpen_compl).inter
      (isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _))
  have hAne : ∀ j, (A j).Nonempty := fun j => (nonempty_Icc.2 (hlr j).le).image e
  have hAV : ∀ j, A j ⊆ V j := by
    rintro j _ ⟨t, ht, rfl⟩
    refine ⟨⟨(hνgood j t ⟨by linarith [ht.1, hν j], by linarith [ht.2, hν j]⟩).1,
      disjoint_left.1 (disjoint_circle_arcs (l := l j) (r := r j) (by linarith [hν j])
        (by linarith [hν j])) ⟨t, ht, rfl⟩⟩, ?_⟩
    show infDist (e t) (A j) < infDist (e t) (others j)
    rw [infDist_zero_of_mem (show e t ∈ A j from ⟨t, ht, rfl⟩)]
    obtain ⟨i, hi⟩ : ∃ i, i ∈ ({j}ᶜ : Set (Fin 3)) := ⟨j + 1, by fin_cases j <;> decide⟩
    have hcl : IsClosed (others j) := (toFinite _).isClosed_biUnion fun i _ => (hA i).isClosed
    refine (hcl.notMem_iff_infDist_pos ((hAne i).mono (subset_biUnion_of_mem (u := A) hi))).1
      fun hm => ?_
    obtain ⟨i', hi', hm'⟩ := mem_iUnion₂.1 hm
    exact disjoint_left.1 (hAd i' j hi') hm' ⟨t, ht, rfl⟩
  have hVd : ∀ i j, i ≠ j → Disjoint (V i) (V j) := fun i j hij => by
    refine disjoint_left.2 fun z hi hj => ?_
    have h1 : infDist z (others i) ≤ infDist z (A j) :=
      infDist_le_infDist_of_subset (subset_biUnion_of_mem (u := A) (Ne.symm hij)) (hAne j)
    have h2 : infDist z (others j) ≤ infDist z (A i) :=
      infDist_le_infDist_of_subset (subset_biUnion_of_mem (u := A) hij) (hAne i)
    linarith [show infDist z (A i) < infDist z (others i) from hi.2,
      show infDist z (A j) < infDist z (others j) from hj.2]
  choose χ hχ hχ01 hχ1 C hC hCV hχ0 using fun j =>
    Manifold.exists_contDiff_eq_one_near (hA j) (hVo j) (hAV j)
  -- the map fixing the circle
  set g : ℂ → ℂ := fun z => z + ∑ j, χ j z • (gl j z - z)
  have hterm : ∀ j, ContDiff ℝ ∞ fun z => χ j z • (gl j z - z) := fun j => by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ C j
    · exact (hχ j).contDiffAt.smul ((((hgl j).mono fun w hw => hw.1.1).contDiffAt
        ((hVo j).mem_nhds (hCV j hz))).sub contDiffAt_id)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(hC j).isClosed.isOpen_compl.mem_nhds hz] with w hw
      simp [hχ0 j w hw]
  have hg : ContDiff ℝ ∞ g := contDiff_id.add (ContDiff.sum fun j _ => hterm j)
  have hcirc : ∀ j z, ‖z‖ = 1 → z ∈ V j → ∃ s ∈ Ioo (l j - ν j) (r j + ν j), e s = z := by
    intro j z hz hzV
    obtain ⟨t, rfl⟩ : z ∈ range e := by
      rw [he, range_circleMap_two_pi]
      exact mem_sphere_zero_iff_norm.2 hz
    obtain ⟨s, hsd⟩ : ∃ s, s = toIcoMod (one_pos (α := ℝ)) (l j - ν j) t := ⟨_, rfl⟩
    have hes : e s = e t := by
      rw [hsd, toIcoMod]
      simpa using hper.sub_int_mul_eq (toIcoDiv (one_pos (α := ℝ)) (l j - ν j) t) (x := t)
    have hs : s ∈ Ico (l j - ν j) (l j - ν j + 1) := hsd ▸ toIcoMod_mem_Ico _ _ _
    have hlt : s < r j + ν j := not_le.1 fun h => hzV.1.2 ⟨s, ⟨h, hs.2.le⟩, hes⟩
    refine ⟨s, ⟨hs.1.lt_of_ne fun h => hzV.1.2 ?_, hlt⟩, hes⟩
    exact ⟨s + 1, ⟨by linarith [hνgap j], by linarith⟩, (hper s).trans hes⟩
  have hfixl : ∀ j z, ‖z‖ = 1 → z ∈ V j → gl j z = z := fun j z hz hzV => by
    obtain ⟨s, hs, rfl⟩ := hcirc j z hz hzV
    exact (hνgood j s (Ioo_subset_Icc_self hs)).2
  have hfix : ∀ z : ℂ, ‖z‖ = 1 → g z = z := fun z hz => by
    refine add_eq_left.2 (Finset.sum_eq_zero fun j _ => ?_)
    by_cases hzC : z ∈ C j
    · rw [hfixl j z hz (hCV j hzC), sub_self, smul_zero]
    · simp [hχ0 j z hzC]
  have hlpos : ∀ j z, ‖z‖ = 1 → z ∈ V j → 0 < (fderiv ℝ (gl j) z).det := by
    intro j z hz hzV
    have hz0 : z ∈ V₀ j := hzV.1.1
    have hV₀ : IsOpen (V₀ j) := (hN j).preimage D₀.continuous
    have hd := ((hgl j).contDiffAt (hV₀.mem_nhds hz0)).differentiableAt (by simp)
    obtain ⟨s, hs, hsz⟩ := hcirc j z hz hzV
    have hT : fderiv ℝ (gl j) z (z * I) = z * I := by
      subst hsz
      exact fderiv_apply_mul_I_of_fix_arc hd (eventually_of_mem
        (Ioo_mem_nhds hs.1 hs.2) fun x hx => (hνgood j x (Ioo_subset_Icc_self hx)).2)
    have hscd : ∀ w, (fderiv ℝ (sc j) w).det ≠ 0 := fun w => by
      have h : HasFDerivAt (sc j) ((((slotSign (k j)) • imCLM : ℂ →L[ℝ] ℝ)).smulRight (1 : ℂ) +
          (((-(ε * (10 * slotSign (k j)))) • reCLM : ℂ →L[ℝ] ℝ)).smulRight I) w := by
        have h1 : HasFDerivAt (fun w : ℂ => slotSign (k j) * (w.im - slotSign (k j)))
            ((slotSign (k j)) • imCLM : ℂ →L[ℝ] ℝ) w :=
          (imCLM.hasFDerivAt.sub_const _).const_mul _
        have h2 : HasFDerivAt (fun w : ℂ => ε * (10 * slotSign (k j) * (slotX (k j) - w.re)))
            ((-(ε * (10 * slotSign (k j)))) • reCLM : ℂ →L[ℝ] ℝ) w := by
          refine (((reCLM.hasFDerivAt.const_sub _).const_mul _).const_mul ε).congr_fderiv ?_
          ext v
          simp
          ring
        refine ((h1.smul_const (1 : ℂ)).add (h2.smul_const I)).congr_of_eventuallyEq
          (Eventually.of_forall fun w => ?_)
        apply Complex.ext <;> simp [sc, windowInv, windowCoord]
      rw [h.fderiv, Canon.det_clm_complex]
      simp [hε.1.ne']
      rcases eq_or_ne (slotSign (k j)) 0 with h0 | h0
      · exact absurd (h0 ▸ slotSign_mul_self (k j)) (by norm_num)
      · exact h0
    have hcomp : HasFDerivAt (gl j) ((fderiv ℝ D₂.symm (H (σ j) (sc j (D₀ z)))).comp
        ((fderiv ℝ (H (σ j)) (sc j (D₀ z))).comp
          ((fderiv ℝ (sc j) (D₀ z)).comp (fderiv ℝ D₀ z)))) z :=
      (D₂.symm.contDiff.differentiable (by simp) _).hasFDerivAt.comp z
        ((((hH _).contDiffAt ((hO _).mem_nhds hz0.1)).differentiableAt
          (by simp)).hasFDerivAt.comp z (((hsc j).differentiable (by simp) _).hasFDerivAt.comp z
            (D₀.contDiff.differentiable (by simp) z).hasFDerivAt))
    have hne0 : (fderiv ℝ (gl j) z).det ≠ 0 := by
      rw [hcomp.fderiv, Canon.det_clm_comp, Canon.det_clm_comp, Canon.det_clm_comp]
      exact mul_ne_zero (det_fderiv_ne_zero _ _) (mul_ne_zero (hHd _ _ hz0.1).ne'
        (mul_ne_zero (hscd _) (det_fderiv_ne_zero _ _)))
    refine lt_of_le_of_ne ?_ hne0.symm
    rw [Canon.det_eq_of_fix_tangent hz hT]
    have hray : HasDerivAt (fun s : ℝ => gl j (((1 + s : ℝ) : ℂ) * z))
        (fderiv ℝ (gl j) z z) 0 := by
      have h0 : HasDerivAt (fun s : ℝ => ((1 + s : ℝ) : ℂ) * z) z 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp).mul_const z
      have h1 : HasFDerivAt (gl j) (fderiv ℝ (gl j) z) (((1 + (0 : ℝ) : ℝ) : ℂ) * z) := by
        simpa using hd.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (l := gl j) (0 : ℝ) h1 h0
    have h := inner_outward hray (by simp [hfixl j z hz hzV, hz]) (by
      have hc : ContinuousAt (fun s : ℝ => ((1 + s : ℝ) : ℂ) * z) 0 := by fun_prop
      filter_upwards [nhdsWithin_le_nhds (hc.eventually (hV₀.mem_nhds (show
        ((1 + (0 : ℝ) : ℝ) : ℂ) * z ∈ V₀ j by simpa using hz0))), self_mem_nhdsWithin]
        with s hs hs0
      have hlong : 1 < ‖((1 + s : ℝ) : ℂ) * z‖ := by
        rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact lt_of_lt_of_le (by linarith [mem_Ioi.1 hs0]) (le_abs_self _)
      set w := D₀ (((1 + s : ℝ) : ℂ) * z) with hw
      have hwN : w ∈ N j := hs
      obtain ⟨hwO, hwre, hwim⟩ := hwN
      have hpos : 0 < (sc j w).re := by
        by_contra hle
        have hsq : w ∈ stdSquare := by
          simp only [sc, windowInv, not_lt] at hle
          rw [stdSquare, mem_reProdIm]
          refine ⟨Ioo_subset_Icc_self hwre, ?_⟩
          simp only [mem_preimage] at hwim
          generalize k j = i at hle hwim
          fin_cases i <;> simp [slotSign] at hle hwim <;> constructor <;> linarith
        have hcl := hsquare hsq
        rw [closure_inside_range_of_param hD₀] at hcl
        obtain ⟨x, hx, hxe⟩ := hcl
        rw [D₀.injective (hxe.trans hw), mem_closedBall_zero_iff] at hx
        linarith
      by_contra hlt
      refine hout _ _ hwO hpos ?_
      rw [← hD₂ball]
      exact ⟨gl j (((1 + s : ℝ) : ℂ) * z), mem_closedBall_zero_iff.2 (not_le.1 hlt).le,
        D₂.apply_symm_apply _⟩)
    simpa [hfixl j z hz hzV] using h
  have hpos : ∀ z : ℂ, ‖z‖ = 1 → 0 < (fderiv ℝ g z).det := fun z hz => by
    by_cases hC' : ∃ j, z ∈ C j
    · obtain ⟨j, hj⟩ := hC'
      have hev : g =ᶠ[𝓝 z] fun w => w + χ j w • (gl j w - w) := by
        filter_upwards [(hVo j).mem_nhds (hCV j hj)] with w hw
        refine congrArg (fun a => w + a) (Finset.sum_eq_single j (fun i _ hij => ?_) (by simp))
        rw [hχ0 i w fun hiC => disjoint_left.1 (hVd i j hij) (hCV i hiC) hw, zero_smul]
      have hzV := hCV j hj
      have hd := (((hgl j).mono fun w hw => hw.1.1).contDiffAt
        ((hVo j).mem_nhds hzV)).differentiableAt (by simp)
      have hfd : HasFDerivAt (fun w => w + χ j w • (gl j w - w))
          (χ j z • fderiv ℝ (gl j) z + (1 - χ j z) • ContinuousLinearMap.id ℝ ℂ) z := by
        refine ((hasFDerivAt_id z).add ((((hχ j).differentiable (by simp)) z).hasFDerivAt.smul
          (hd.hasFDerivAt.sub (hasFDerivAt_id z)))).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun v => ?_
        simp [hfixl j z hz hzV]
        ring
      have hL : fderiv ℝ (gl j) z (z * I) = z * I := by
        obtain ⟨s, hs, rfl⟩ := hcirc j z hz hzV
        exact fderiv_apply_mul_I_of_fix_arc hd (eventually_of_mem
          (Ioo_mem_nhds hs.1 hs.2) fun x hx => (hνgood j x (Ioo_subset_Icc_self hx)).2)
      rw [hev.fderiv_eq, hfd.fderiv,
        Canon.det_segment_id (mul_ne_zero (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero))
          I_ne_zero) hL]
      have hp := hlpos j z hz hzV
      obtain ⟨h0, h1⟩ := hχ01 j z
      rcases h0.lt_or_eq with h | h
      · nlinarith
      · rw [← h]
        norm_num
    · have hev : g =ᶠ[𝓝 z] id := by
        filter_upwards [eventually_all.2 fun j =>
          (hC j).isClosed.isOpen_compl.mem_nhds (not_exists.1 hC' j)] with w hw
        refine add_eq_left.2 (Finset.sum_eq_zero fun j _ => ?_)
        rw [hχ0 j w (hw j), zero_smul]
      rw [hev.fderiv_eq, fderiv_id]
      simp [ContinuousLinearMap.det]
  obtain ⟨G, η', hη', hG, -, -⟩ := Canon.exists_diffeomorph_eqOn_of_fix_circle isOpen_univ
    (subset_univ _) hg.contDiffOn hfix hpos
  set D := (D₀.symm.trans G).trans D₂
  have hDev : ∀ j, ∀ y' ∈ Icc (-2 : ℝ) 2,
      (fun z => D (arm (k j) false z)) =ᶠ[𝓝 (⟨0, y'⟩ : ℂ)]
        fun z => H (σ j) ⟨z.re, ε * z.im⟩ := by
    intro j y' hy'
    -- the point of the loop over the point of the window
    obtain ⟨t, ht, hty⟩ : y' ∈ y j '' Icc (l j) (r j) :=
      intermediate_value_Icc (hlr j).le (hyc j).continuous.continuousOn
        (by rw [show y j (l j) = -2 from (hwin j).2.1, show y j (r j) = 2 from (hwin j).2.2]
            exact hy')
    have hct : c t = arm (k j) false ⟨0, y'⟩ := by
      rw [← arm_windowInv (k j) (c t)]
      congr 1
      refine Complex.ext ?_ hty
      simp [windowInv, k, ((hwin j).1 t ht).1.self_of_nhds]
    have hz : e t ∈ A j := ⟨t, ht, rfl⟩
    have hone : ∀ᶠ w in 𝓝 (e t), G w = gl j w := by
      have hn : ∀ᶠ w in 𝓝 (e t), |‖w‖ - 1| < η' :=
        ((continuous_norm.sub continuous_const).abs.continuousAt).eventually
          (Iio_mem_nhds (by simpa [he] using hη'))
      filter_upwards [hn, eventually_nhdsSet_iff_forall.1 (hχ1 j) _ hz,
        (hVo j).mem_nhds (hAV j hz)] with w hw h1 hwV
      rw [hG w hw]
      show w + ∑ i, χ i w • (gl i w - w) = gl j w
      rw [Finset.sum_eq_single j (fun i _ hij => by
        rw [hχ0 i w fun hiC => disjoint_left.1 (hVd i j hij) (hCV i hiC) hwV, zero_smul])
        (by simp), h1, one_smul, add_sub_cancel]
    have hd0 : D₀.symm (arm (k j) false ⟨0, y'⟩) = e t := by
      rw [← hct, ← hD₀ t]
      exact D₀.symm_apply_apply _
    have hc' : ContinuousAt (fun z => D₀.symm (arm (k j) false z)) (⟨0, y'⟩ : ℂ) :=
      (D₀.symm.continuous.comp (contDiff_arm (k j) false).continuous).continuousAt
    filter_upwards [hc'.eventually (hd0.symm ▸ hone)] with z hz
    show D₂ (G (D₀.symm (arm (k j) false z))) = _
    rw [hz]
    simp only [gl, D₀.apply_symm_apply, D₂.apply_symm_apply, sc, windowInv_arm]
  refine ⟨D, fun z => ?_, ?_, fun i y' hy' => ?_⟩
  · have h0 := hDev 0 0 (by norm_num)
    have hsd : HasFDerivAt (fun z : ℂ => (⟨z.re, ε * z.im⟩ : ℂ))
        (reCLM.smulRight (1 : ℂ) + (ε • imCLM : ℂ →L[ℝ] ℝ).smulRight I) (⟨0, 0⟩ : ℂ) := by
      refine ((reCLM.hasFDerivAt.smul_const (1 : ℂ)).add
        ((imCLM.hasFDerivAt.const_mul ε).smul_const I)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_)
      apply Complex.ext <;> simp
    have hO0 : (⟨(⟨0, 0⟩ : ℂ).re, ε * (⟨0, 0⟩ : ℂ).im⟩ : ℂ) ∈ O (σ 0) := by
      simpa using hseg (σ 0) 0 hη0
    have hH0 := (((hH _).contDiffAt ((hO _).mem_nhds hO0)).differentiableAt
      (by simp)).hasFDerivAt.comp (⟨0, 0⟩ : ℂ) hsd
    have harm := ((contDiff_arm (k 0) false).differentiable (by simp) (⟨0, 0⟩ : ℂ)).hasFDerivAt
    have h1 : 0 < ((fderiv ℝ D (arm (k 0) false ⟨0, 0⟩)).comp
        (fderiv ℝ (arm (k 0) false) ⟨0, 0⟩)).det := by
      rw [← ((D.contDiff.differentiable (by simp) _).hasFDerivAt.comp _ harm).fderiv,
        show (⇑D ∘ arm (k 0) false) = fun z => D (arm (k 0) false z) from rfl, h0.fderiv_eq,
        show (fun z : ℂ => H (σ 0) ⟨z.re, ε * z.im⟩) = H (σ 0) ∘ fun z : ℂ => ⟨z.re, ε * z.im⟩
          from rfl, hH0.fderiv, Canon.det_clm_comp]
      refine mul_pos (hHd _ _ hO0) ?_
      rw [Canon.det_clm_complex]
      simp [hε.1]
    rw [Canon.det_clm_comp] at h1
    have h2 : 0 < (fderiv ℝ (arm (k 0) false) ⟨0, 0⟩).det := by
      have h : HasFDerivAt (arm (k 0) false)
          (((-(slotSign (k 0) / 10)) • imCLM : ℂ →L[ℝ] ℝ).smulRight (1 : ℂ) +
            ((slotSign (k 0)) • reCLM : ℂ →L[ℝ] ℝ).smulRight I) (⟨0, 0⟩ : ℂ) := by
        refine (((imCLM.hasFDerivAt.const_mul (-(slotSign (k 0) / 10))).const_add
          (slotX (k 0))).smul_const (1 : ℂ) |>.add (((reCLM.hasFDerivAt.const_mul
            (slotSign (k 0))).const_add (slotSign (k 0))).smul_const I)).congr_of_eventuallyEq
          (Eventually.of_forall fun z => ?_)
        apply Complex.ext <;> simp [arm]
        ring
      rw [h.fderiv, Canon.det_clm_complex]
      simp
      rw [div_mul_eq_mul_div, slotSign_mul_self]
      norm_num
    exact det_fderiv_pos_of_exists _
      ((mul_pos_iff.1 h1).resolve_right fun h => absurd h.2 (not_lt.2 h2.le)).1 z
  · have hGs : G.toHomeomorph '' sphere 0 1 = sphere 0 1 := by
      refine (image_congr fun w hw => ?_).trans (image_id _)
      have h1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      show G w = w
      rw [hG w (by simpa [h1] using hη'), hfix w h1]
    have hGb : G.toHomeomorph '' closedBall 0 1 = closedBall 0 1 := by
      have h := Jordan.inside_image G.toHomeomorph (sphere 0 1)
      rw [hGs, Jordan.inside_sphere one_pos] at h
      rw [← closure_ball (0 : ℂ) one_ne_zero, G.toHomeomorph.image_closure, ← h]
    rintro _ ⟨w, hw, rfl⟩
    have hcl := hsquare hw
    rw [closure_inside_range_of_param hD₀] at hcl
    obtain ⟨x, hx, rfl⟩ := hcl
    show D₂ (G (D₀.symm (D₀ x))) ∈ _
    rw [D₀.symm_apply_apply, ← hD₂ball]
    exact mem_image_of_mem D₂ (hGb ▸ mem_image_of_mem G.toHomeomorph hx : G x ∈ closedBall 0 1)
  · have h := hDev (σ.symm i) y' hy'
    rw [σ.apply_symm_apply] at h
    rw [Equiv.trans_apply, hrot]
    exact h

end Standardisation.Extraction
