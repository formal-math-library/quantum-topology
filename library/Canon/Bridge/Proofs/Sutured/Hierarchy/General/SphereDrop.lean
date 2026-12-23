/-
Sphere components of sheets dropped in any three-manifold.
-/
import Canon.Other.Proofs.Lemmas.Analysis.Staircase
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ClosedComponents

/-!
# Dropping the spheres of a sheet in a piece whose spheres bound balls

A compact part of a sheet away from the edge that is closed off from the rest can be dropped by a
turn of the map near it.  About a sphere that bounds a ball in the piece the turn has a lift that
vanishes on the edge, so in any manifold the sphere components of a sheet can be dropped without
changing the class relative to the edge, and shifted sheets stay shifted.

## Main results

* `Canon.Sutured.Piece.IsShifted.of_lift_eq_zero`
* `Canon.Sutured.Piece.IsSheet.exists_turned_sheet_eq_diff`
* `Canon.Sutured.Piece.IsSheet.exists_sphereFree_of_spheresBoundBalls`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ₀ φ φ' : N → ℂ} {δ : ℝ} {o : N → ℝ} {k : ℕ}

/-- A map that differs from a shifted one by a lift that vanishes on the edge is shifted alike. -/
theorem IsShifted.of_lift_eq_zero (h : P.IsShifted φ₀ δ o k φ) {θ : N → ℝ}
    (hθ : ContinuousOn θ P.side) (hθ0 : EqOn θ 0 P.edge)
    (hφ' : ∀ x ∈ P.side, φ' x = φ x * (Circle.exp (θ x) : ℂ)) : P.IsShifted φ₀ δ o k φ' := by
  obtain ⟨a, b, u, ha, hb, hu, hφ, hua⟩ := h
  refine ⟨a, b, fun x => u x + θ x / (2 * π), ha, hb, hu.add (hθ.div_const _),
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [hφ' x hx, hφ x hx, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, mul_add,
      mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  · simp only [hθ0 hx, Pi.zero_apply, zero_div, add_zero, hua x hx]

/-- A turn of the circle in the window of width `ε`: constantly `2π` below it, `0` above it and
`π` at zero. -/
private def turnAngle (ε t : ℝ) : ℝ := 2 * π * (1 - riseWindow ε t)

/-- The turn is smooth. -/
private theorem contDiff_turnAngle (ε : ℝ) : ContDiff ℝ ∞ (turnAngle ε) :=
  contDiff_const.mul (contDiff_const.sub contDiff_riseWindow)

/-- Outside the window the turn is a whole one. -/
private theorem exp_turnAngle_eq_one {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ |t|) :
    Circle.exp (turnAngle ε t) = 1 := by
  rcases le_abs'.1 ht with ht | ht
  · rw [turnAngle, riseWindow_of_le hε ht]
    exact Circle.exp_eq_one.2 ⟨1, by push_cast; ring⟩
  · rw [turnAngle, riseWindow_of_ge hε ht]
    simp

/-- The turn moves no value of positive real part to one. -/
private theorem mul_exp_turnAngle_ne_one {ε : ℝ} (hε : 0 < ε) {z : ℂ} (hre : 0 < z.re) :
    z * (Circle.exp (turnAngle ε z.im) : ℂ) ≠ 1 := by
  intro h
  set s := turnAngle ε z.im with hs
  have hz : z = ((Circle.exp (-s) : Circle) : ℂ) := by
    rw [← mul_one ((Circle.exp (-s) : Circle) : ℂ), ← h, mul_left_comm, ← Circle.coe_mul,
      ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, Circle.coe_one, mul_one]
  have hzre : z.re = Real.cos s := by
    rw [hz, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hzim : z.im = -Real.sin s := by
    rw [hz, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hπ := Real.pi_pos
  obtain ⟨hr0, hr1⟩ := riseWindow_mem_Icc (w := ε) z.im
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · have hle := monotone_riseWindow hε hi.le
    rw [riseWindow_zero] at hle
    have hs' : π ≤ s ∧ s ≤ 2 * π := by rw [hs, turnAngle]; constructor <;> nlinarith
    have hsin : Real.sin (s - π) = -Real.sin s := Real.sin_sub_pi s
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := s - π) (by linarith) (by linarith)
    linarith
  · rw [hs, hi, turnAngle, riseWindow_zero, show 2 * π * (1 - 1 / 2) = π by ring,
      Real.cos_pi] at hzre
    linarith
  · have hle := monotone_riseWindow hε hi.le
    rw [riseWindow_zero] at hle
    have hs' : 0 ≤ s ∧ s ≤ π := by rw [hs, turnAngle]; constructor <;> nlinarith
    have := Real.sin_nonneg_of_nonneg_of_le_pi hs'.1 hs'.2
    linarith

variable [T2Space N]

/-- A part of a sheet away from the edge, closed off from the rest, can be dropped by a turn that is
one on the edge and outside a given neighbourhood of the part.  Minus the turn has that part as its
sheet. -/
theorem IsSheet.exists_turned_sheet_eq_diff (hφ : P.IsSheet φ) {C : Set N} (hC : C ⊆ P.sheet φ)
    (hCc : IsCompact C) (hrest : IsCompact (P.sheet φ \ C)) (hCe : Disjoint C P.edge) {O : Set N}
    (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ (φ' : N → ℂ) (g : N → Circle), P.IsSheet φ' ∧ P.sheet φ' = P.sheet φ \ C ∧
      EqOn φ' φ P.edge ∧ (∀ x ∈ P.sheet φ', φ' =ᶠ[𝓝 x] φ) ∧ Continuous g ∧
      (∀ x ∉ O, g x = 1) ∧ (∀ x, φ' x = φ x * (g x : ℂ)) ∧
      P.IsSheet (fun x => -(g x : ℂ)) ∧ P.sheet (fun x => -(g x : ℂ)) = C ∧
      EqOn (fun x => -(g x : ℂ)) (fun _ => -1) P.edge := by
  classical
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hφc := hφ.contMDiff.continuous
  obtain ⟨V, hV, hCV, hVU', hVc⟩ := exists_open_between_and_isCompact_closure hCc
    (U := ({x | 0 < P.height x} ∩ {x | 0 < (φ x).re} ∩ (P.sheet φ \ C)ᶜ) ∩ O)
    ((((isOpen_lt continuous_const P.continuous_height).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hφc))).inter
        hrest.isClosed.isOpen_compl).inter hO)
    fun x hx => ⟨⟨⟨(hC hx).1.lt_of_ne fun e => disjoint_left.1 hCe hx e.symm,
      by simp [(hC hx).2]⟩, fun h => h.2 hx⟩, hCO hx⟩
  have hVU := hVU'.trans inter_subset_left
  have hne : ∀ x ∈ frontier V, 0 < |(φ x).im| := by
    intro x hx
    refine abs_pos.2 fun h0 => ?_
    have hU := hVU (frontier_subset_closure hx)
    have hxS : x ∈ P.sheet φ :=
      ⟨hU.1.1.le, hφ.eq_one_of_im_eq_zero hU.1.1.le h0 hU.1.2.le⟩
    have hxC : x ∈ C := by
      by_contra h
      exact hU.2 ⟨hxS, h⟩
    exact hx.2 (hV.interior_eq.symm ▸ hCV hxC)
  obtain ⟨ε, hε, hεV⟩ : ∃ ε > 0, ∀ x ∈ frontier V, ε < |(φ x).im| := by
    rcases (frontier V).eq_empty_or_nonempty with he | hn
    · exact ⟨1, one_pos, fun x hx => absurd hx (he ▸ notMem_empty x)⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := (hVc.of_isClosed_subset isClosed_frontier
        frontier_subset_closure).exists_isMinOn hn
          (Complex.continuous_im.comp hφc).abs.continuousOn
      exact ⟨|(φ x₀).im| / 2, half_pos (hne x₀ hx₀), fun x hx =>
        (half_lt_self (hne x₀ hx₀)).trans_le (hmin hx)⟩
  let T : N → Circle := fun x => Circle.exp (turnAngle ε (φ x).im)
  let g : N → Circle := fun x => if x ∈ V then T x else 1
  have hg_out : ∀ x ∉ V, g =ᶠ[𝓝 x] fun _ => 1 := by
    intro x hx
    by_cases hxV : x ∈ closure V
    · filter_upwards [(isOpen_lt continuous_const (Complex.continuous_im.comp hφc).abs).mem_nhds
        (hεV x ⟨hxV, fun h => hx (interior_subset h)⟩)] with y hy
      by_cases hyV : y ∈ V
      · exact (if_pos hyV).trans (exp_turnAngle_eq_one hε hy.le)
      · exact if_neg hyV
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxV] with y hy
      exact if_neg fun h => hy (subset_closure h)
  have hg_in : ∀ x ∈ V, g =ᶠ[𝓝 x] T := fun x hx => by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact if_pos hy
  have hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (T x : ℂ) :=
    (show ContDiff ℝ ∞ fun t => ((Circle.exp (turnAngle ε t) : Circle) : ℂ) by
      simp only [Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_turnAngle ε)).mul
        contDiff_const).cexp).contMDiff.comp hφ.contMDiff_im
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => (g x : ℂ) := fun x => by
    by_cases hx : x ∈ V
    · exact hT.contMDiffAt.congr_of_eventuallyEq ((hg_in x hx).fun_comp _)
    · exact contMDiffAt_const.congr_of_eventuallyEq ((hg_out x hx).fun_comp _)
  have hgc : Continuous g := (hgs.continuous).subtype_mk _
  let φ' : N → ℂ := fun x => φ x * g x
  have hφ's : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ' :=
    contDiff_mul.contMDiff.comp (hφ.contMDiff.prodMk_space hgs)
  have hfar : ∀ x ∉ closure V, φ' =ᶠ[𝓝 x] φ := fun x hx => by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    show φ y * g y = φ y
    rw [show g y = 1 from if_neg fun h => hy (subset_closure h), Circle.coe_one, mul_one]
  have hedge : ∀ x ∈ P.edge, x ∉ closure V := fun x hx h => (hVU h).1.1.ne' hx
  have hsheet : P.sheet φ' = P.sheet φ \ C := by
    ext x
    by_cases hx : x ∈ V
    · refine iff_of_false (fun h => ?_) fun h => (hVU (subset_closure hx)).2 h
      have h1 : φ x * g x = 1 := h.2
      rw [show g x = T x from if_pos hx] at h1
      exact mul_exp_turnAngle_ne_one hε (hVU (subset_closure hx)).1.2 h1
    · have h1 : φ' x = φ x := by
        show φ x * g x = φ x
        rw [show g x = 1 from if_neg hx, Circle.coe_one, mul_one]
      exact ⟨fun h => ⟨⟨h.1, h1 ▸ h.2⟩, fun hC' => hx (hCV hC')⟩,
        fun h => ⟨h.1.1, h1.trans h.1.2⟩⟩
  have hnear : ∀ x, 0 ≤ P.height x → φ' x = 1 → x ∉ closure V ∧ φ x = 1 := fun x hx h => by
    have hm : x ∈ P.sheet φ \ C := hsheet ▸ (show x ∈ P.sheet φ' from ⟨hx, h⟩)
    exact ⟨fun hc => (hVU hc).2 hm, hm.1.2⟩
  let ψ : N → ℂ := fun x => -(g x : ℂ)
  have hψ0 : ∀ x ∉ V, ψ x = -1 := fun x hx => by
    show -(g x : ℂ) = -1
    rw [show g x = 1 from if_neg hx, Circle.coe_one]
  have hψV : ∀ x ∈ V, ∀ᶠ y in 𝓝 x,
      (ψ y).im = Real.sin (2 * π * riseWindow ε (φ y).im) ∧
        ψ y = (Circle.exp (π - 2 * π * riseWindow ε (φ y).im) : ℂ) := fun x hx => by
    filter_upwards [hV.mem_nhds hx] with y hy
    have he : ψ y = (Circle.exp (π - 2 * π * riseWindow ε (φ y).im) : ℂ) := by
      show -(g y : ℂ) = _
      rw [show g y = T y from if_pos hy]
      show -(Circle.exp (2 * π * (1 - riseWindow ε (φ y).im)) : ℂ) = _
      rw [mul_sub, mul_one, sub_eq_add_neg, Circle.exp_add, sub_eq_add_neg π, Circle.exp_add,
        Circle.exp_two_pi, one_mul, Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I,
        neg_one_mul]
    refine ⟨?_, he⟩
    rw [he, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub]
  have hψone : ∀ x, 0 ≤ P.height x → ψ x = 1 → x ∈ V ∧ riseWindow ε (φ x).im = 1 / 2 := by
    intro x _ h
    have hx : x ∈ V := by
      by_contra hx
      rw [hψ0 x hx] at h
      norm_num at h
    rw [(hψV x hx).self_of_nhds.2, Circle.coe_eq_one, Circle.exp_eq_one] at h
    obtain ⟨n, hn⟩ := h
    obtain ⟨h0, h1⟩ := riseWindow_mem_Icc (w := ε) (φ x).im
    have hlo : ((-1 : ℤ) : ℝ) < n := by push_cast; nlinarith [Real.pi_pos]
    have hhi : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [Real.pi_pos]
    have := Int.cast_lt.1 hlo
    have := Int.cast_lt.1 hhi
    obtain rfl : n = 0 := by omega
    rw [Int.cast_zero, zero_mul] at hn
    exact ⟨hx, by nlinarith [Real.pi_pos]⟩
  have hψsheet : P.sheet ψ = C := by
    ext x
    refine ⟨fun h => ?_, fun hx => ⟨(hC hx).1, ?_⟩⟩
    · obtain ⟨hxV, hr⟩ := hψone x h.1 h.2
      have hU := hVU (subset_closure hxV)
      have hxS : x ∈ P.sheet φ := ⟨h.1, hφ.eq_one_of_im_eq_zero h.1
        (eq_zero_of_riseWindow_eq_half hε hr) hU.1.2.le⟩
      by_contra hxC
      exact hU.2 ⟨hxS, hxC⟩
    · rw [(hψV x (hCV hx)).self_of_nhds.2, (hC hx).2, Complex.one_im, riseWindow_zero,
        show π - 2 * π * (1 / 2) = 0 by ring, Circle.exp_zero, Circle.coe_one]
  have hψe : ∀ x ∈ P.edge, ψ x ≠ 1 := fun x hx h => by
    rw [hψ0 x fun h' => hedge x hx (subset_closure h')] at h
    norm_num at h
  have hψ : P.IsSheet ψ := by
    refine ⟨contDiff_neg.contMDiff.comp hgs, fun x _ => by
        show ‖-(g x : ℂ)‖ = 1
        rw [norm_neg, Circle.norm_coe],
      fun x hx h => ?_, fun x hx h => absurd h (hψe x hx), fun x hx _ h => absurd h (hψe x hx),
      fun x hx => hψe x (P.filled_subset hx).1⟩
    have hxC : x ∈ C := hψsheet ▸ (show x ∈ P.sheet ψ from ⟨hx, h⟩)
    have hd := ((contDiff_riseWindow (w := ε)).differentiable (by simp) 0).hasDerivAt
    have hsin : HasDerivAt (fun t => Real.sin (2 * π * riseWindow ε t))
        (-(2 * π * deriv (riseWindow ε) 0)) ((φ x).im) := by
      rw [(hC hxC).2, Complex.one_im]
      have h := (Real.hasDerivAt_sin (2 * π * riseWindow ε 0)).comp (0 : ℝ) (hd.const_mul (2 * π))
      rw [riseWindow_zero, show 2 * π * (1 / 2) = π by ring, Real.cos_pi, neg_one_mul] at h
      exact h
    rw [(show (fun y => (ψ y).im) =ᶠ[𝓝 x]
        (fun t => Real.sin (2 * π * riseWindow ε t)) ∘ fun y => (φ y).im from
      (hψV x (hCV hxC)).mono fun y hy => hy.1).mfderiv_eq,
      (hsin.hasFDerivAt.hasMFDerivAt.comp x
        (hφ.contMDiff_im.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
    intro h0
    refine hφ.regular x (hC hxC).1 (hC hxC).2 (ContinuousLinearMap.ext fun v => ?_)
    have h1 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v) *
        -(2 * π * deriv (riseWindow ε) 0) = 0 := DFunLike.congr_fun h0 v
    refine (mul_eq_zero.1 h1).resolve_right
      (neg_ne_zero.2 (mul_ne_zero Real.two_pi_pos.ne' (ne_of_gt ?_)))
    rw [deriv_riseWindow, zero_div, zero_add]
    exact mul_pos (deriv_smoothTransition_pos (by norm_num) (by norm_num)) (by positivity)
  refine ⟨φ', g, ⟨hφ's, fun x hx => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx hs h => ?_,
    fun x hx => ?_⟩, hsheet, fun x hx => (hfar x (hedge x hx)).eq_of_nhds,
    fun x hx => hfar x (hnear x hx.1 hx.2).1, hgc,
    fun x hx => if_neg fun h => hx (hVU' (subset_closure h)).2, fun _ => rfl, hψ, hψsheet,
    fun x hx => hψ0 x fun h => hedge x hx (subset_closure h)⟩
  · rw [norm_mul, hφ.norm_eq_one x hx, Circle.norm_coe, mul_one]
  · obtain ⟨hc, h1⟩ := hnear x hx h
    rw [(show (fun y => (φ' y).im) =ᶠ[𝓝 x] fun y => (φ y).im from
      (hfar x hc).fun_comp Complex.im).mfderiv_eq]
    exact hφ.regular x hx h1
  · obtain ⟨hc, h1⟩ := hnear x hx.ge h
    rw [(show (fun y => (P.height y, (φ' y).im)) =ᶠ[𝓝 x] fun y => (P.height y, (φ y).im) from
      (hfar x hc).mono fun y hy => by simp only [hy]).mfderiv_eq]
    exact hφ.transverse x hx h1
  · obtain ⟨hc, h1⟩ := hnear x hx.ge h
    rw [(show (fun y => (P.height y, P.sign y, (φ' y).im)) =ᶠ[𝓝 x]
      fun y => (P.height y, P.sign y, (φ y).im) from
      (hfar x hc).mono fun y hy => by simp only [hy]).mfderiv_eq]
    exact hφ.transverse_sutures x hx hs h1
  · rw [(hfar x (hedge x (P.filled_subset hx).1)).eq_of_nhds]
    exact hφ.ne_one_of_filled x hx

variable [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

/-- In any manifold a sheet without spheres loses no Euler characteristic with a compact part
away from the edge that is closed off from the rest. -/
theorem IsSheet.eulerCharacteristic_le_diff (hN : IsOrientableManifold 3 N) (hφ : P.IsSheet φ)
    (hfree : SphereFree (P.sheet φ))
    {C : Set N} (hC : C ⊆ P.sheet φ) (hCc : IsCompact C) (hrest : IsCompact (P.sheet φ \ C))
    (hCe : Disjoint C P.edge) :
    eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ \ C) := by
  obtain ⟨φ', -, hφ', hsheet, -⟩ :=
    hφ.exists_turned_sheet_eq_diff hC hCc hrest hCe isOpen_univ (subset_univ C)
  obtain ⟨b, hb⟩ := hφ'.exists_hasEulerChar hN
  replace hb : HasEulerChar ↥(P.sheet φ \ C) b := hb.of_homeomorph (Homeomorph.setCongr hsheet)
  have hLC : C = {x | x ∈ {y | 0 < (φ y).re} ∩ (P.sheet φ \ C)ᶜ ∧
      0 ≤ P.height x ∧ (φ x).im = 0} := by
    ext x
    refine ⟨fun h => ⟨⟨by simp [(hC h).2], fun h' => h'.2 h⟩, (hC h).1, by simp [(hC h).2]⟩,
      fun h => ?_⟩
    by_contra hx
    exact h.1.2 ⟨⟨h.2.1, hφ.eq_one_of_im_eq_zero h.2.1 h.2.2 h.1.1.le⟩, hx⟩
  have hO : IsOpen ({y | 0 < (φ y).re} ∩ (P.sheet φ \ C)ᶜ) :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)).inter
      hrest.isClosed.isOpen_compl
  have hreg : ∀ x ∈ C, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0 := fun x hx =>
    hφ.regular x (hC hx).1 (hC hx).2
  have htr : ∀ x ∈ C, P.height x = 0 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, P.height y)) x) := fun x hx h0 =>
    absurd h0 (fun e => disjoint_left.1 hCe hx e)
  obtain ⟨hfin, -⟩ := exists_hasEulerChar_levelPart hN P.isCompactSide hφ.contMDiff_im hO hLC hCc
    hreg htr
  obtain ⟨a, ha, ha0⟩ := exists_hasEulerChar_of_components hfin (fun _ => 0) fun x => by
    obtain ⟨c, hc, -, -, h0⟩ := exists_hasEulerChar_component_levelPart hN P.isCompactSide
      hφ.contMDiff_im hO hLC hCc hreg htr x
    refine ⟨c, hc, h0 (fun y _ h => disjoint_left.1 hCe y.2 h) ⟨fun e => ?_⟩⟩
    have hop : ∀ y ∈ connectedComponentIn (P.sheet φ) x, y ∈ C := by
      have hcl : IsPreconnected (connectedComponentIn (P.sheet φ) x) :=
        isPreconnected_connectedComponentIn
      intro y hy
      by_contra hyC
      obtain ⟨z, -, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 hcl C (P.sheet φ \ C)
        hCc.isClosed hrest.isClosed
        (fun z hz => (em (z ∈ C)).imp_right fun h => ⟨connectedComponentIn_subset _ _ hz, h⟩)
        ⟨x, mem_connectedComponentIn (hC x.2), x.2⟩
        ⟨y, hy, connectedComponentIn_subset _ _ hy, hyC⟩
      exact hz₂.2 hz₁
    have heq : connectedComponentIn C x = connectedComponentIn (P.sheet φ) x :=
      (connectedComponentIn_mono _ hC).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (hC x.2)) hop)
    exact (hfree x (hC x.2)).false ((Homeomorph.setCongr
      (heq.symm.trans (connectedComponentIn_eq_image x.2))).trans
        ((IsEmbedding.subtypeVal.homeomorphImage (connectedComponent x)).symm.trans e))
  rw [Finset.sum_const_zero] at ha0
  let U : Set (P.sheet φ) := Subtype.val ⁻¹' C
  have hUo : IsOpen U := by
    rw [show U = (Subtype.val ⁻¹' (P.sheet φ \ C))ᶜ from Set.ext fun x =>
      ⟨fun h h' => h'.2 h, fun h => by_contra fun h' => h ⟨x.2, h'⟩⟩]
    exact (hrest.isClosed.preimage continuous_subtype_val).isOpen_compl
  let eC : C ≃ₜ U :=
    { toFun := fun x => ⟨⟨x.1, hC x.2⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eR : ↥(P.sheet φ \ C) ≃ₜ ↥(Uᶜ) :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hS := HasEulerChar.of_disjoint (U := U) (V := Uᶜ) hUo
    (hCc.isClosed.preimage continuous_subtype_val).isOpen_compl (union_compl_self U)
    disjoint_compl_right (ha.of_homeomorph eC) (hb.of_homeomorph eR)
  rw [hS.eulerCharacteristic_eq, hb.eulerCharacteristic_eq]
  linarith

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The components that stay do not change. -/
private theorem connectedComponentIn_sdiff {p : Set N → Prop} {x : N}
    (hx : x ∈ P.sheet φ \ {y | y ∈ P.sheet φ ∧ p (connectedComponentIn (P.sheet φ) y)}) :
    connectedComponentIn
      (P.sheet φ \ {y | y ∈ P.sheet φ ∧ p (connectedComponentIn (P.sheet φ) y)}) x =
        connectedComponentIn (P.sheet φ) x :=
  (connectedComponentIn_mono x sdiff_subset).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx.1) fun _ hy => ⟨connectedComponentIn_subset _ _ hy,
        fun h => hx.2 ⟨hx.1, connectedComponentIn_eq hy ▸ h.2⟩⟩)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- A map to the circle that is one outside a ball in a chart onto space has a lift that vanishes
outside the closed ball. -/
private theorem exists_lift_of_eq_one_off_ball
    (Φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))) (hΦ : Φ.target = univ) {r : ℝ}
    (hr : 0 < r) {g : N → Circle} (hg : Continuous g)
    (hg1 : ∀ x ∉ Φ.symm '' ball 0 r, g x = 1) :
    ∃ θ : N → ℝ, Continuous θ ∧ (∀ x ∉ Φ.symm '' closedBall 0 r, θ x = 0) ∧
      ∀ x, Circle.exp (θ x) = g x := by
  classical
  have hmem : ∀ y, y ∈ Φ.target := fun y => hΦ ▸ mem_univ y
  have hs : Continuous Φ.symm := continuousOn_univ.1 (hΦ ▸ Φ.continuousOn_symm)
  obtain ⟨θ₀, ⟨-, hθ₀⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun y => g (Φ.symm y), hg.comp hs⟩ 0 (g (Φ.symm 0) : ℂ).arg (Circle.exp_arg _)
  replace hθ₀ : ∀ y, Circle.exp (θ₀ y) = g (Φ.symm y) := fun y => congrFun hθ₀ y
  set S : Set (EuclideanSpace ℝ (Fin 3)) := (closedBall 0 r)ᶜ with hS
  have hSc : IsPreconnected S := by
    have heq : S = (fun q : EuclideanSpace ℝ (Fin 3) × ℝ => q.2 • q.1) ''
        (sphere 0 1 ×ˢ Ioi r) := by
      ext y
      simp only [hS, mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_image, mem_prod,
        mem_sphere_zero_iff_norm, mem_Ioi]
      constructor
      · intro hy
        have hy0 : ‖y‖ ≠ 0 := (hr.trans hy).ne'
        exact ⟨(‖y‖⁻¹ • y, ‖y‖), ⟨by simp [norm_smul, inv_mul_cancel₀ hy0], hy⟩,
          smul_inv_smul₀ hy0 y⟩
      · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
        rw [norm_smul, hu, mul_one, Real.norm_eq_abs]
        exact ht.trans_le (le_abs_self t)
    rw [heq]
    exact ((isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) _ _).prod
      isPreconnected_Ioi).image _ (continuous_snd.smul continuous_fst).continuousOn
  have hout : ∀ y ∈ S, ∃ m : ℤ, θ₀ y = m * (2 * π) := fun y hy => by
    refine Circle.exp_eq_one.1 ((hθ₀ y).trans (hg1 _ ?_))
    rintro ⟨z, hz, he⟩
    exact hy (Φ.symm.injOn (hmem z) (hmem y) he ▸ ball_subset_closedBall hz)
  obtain ⟨u, hu⟩ : (sphere (0 : EuclideanSpace ℝ (Fin 3)) (r + 1)).Nonempty :=
    NormedSpace.sphere_nonempty.2 (by linarith)
  have huS : u ∈ S := by
    simp only [hS, mem_compl_iff, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.1 hu]
    linarith
  have hconst : ∀ y ∈ S, θ₀ y = θ₀ u := fun y hy =>
    ((Set.countable_range fun i : ℤ => (i : ℝ) * (2 * π)).mono <| by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨i, hi⟩ := hout z hz
      exact ⟨i, hi.symm⟩ : (θ₀ '' S).Countable).isTotallyDisconnected _ subset_rfl
      (hSc.image θ₀ θ₀.continuous.continuousOn) (mem_image_of_mem θ₀ hy) (mem_image_of_mem θ₀ huS)
  have hn : Circle.exp (θ₀ u) = 1 := Circle.exp_eq_one.2 (hout u huS)
  let θ : N → ℝ := fun x => if x ∈ Φ.source then θ₀ (Φ x) - θ₀ u else 0
  have hzero : ∀ x ∉ Φ.symm '' closedBall 0 r, θ x = 0 := fun x hx => by
    show (if x ∈ Φ.source then _ else _) = _
    split_ifs with hs'
    · exact sub_eq_zero.2 (hconst _ fun h => hx ⟨_, h, Φ.left_inv hs'⟩)
    · rfl
  refine ⟨θ, continuous_iff_continuousAt.2 fun x => ?_, hzero, fun x => ?_⟩
  · by_cases hx : x ∈ Φ.symm '' closedBall 0 r
    · obtain ⟨y, -, rfl⟩ := hx
      refine ContinuousAt.congr (f := fun z => θ₀ (Φ z) - θ₀ u)
        (((θ₀.continuous.continuousAt).comp (Φ.continuousAt (Φ.map_target (hmem y)))).sub
          continuousAt_const) ?_
      filter_upwards [Φ.open_source.mem_nhds (Φ.map_target (hmem y))] with z hz
      exact (if_pos hz).symm
    · refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
      filter_upwards [((isCompact_closedBall _ r).image hs).isClosed.isOpen_compl.mem_nhds hx]
        with z hz
      exact (hzero z hz).symm
  · show Circle.exp (if x ∈ Φ.source then _ else _) = _
    split_ifs with hs'
    · rw [Circle.exp_sub, hn, div_one, hθ₀, Φ.left_inv hs']
    · rw [Circle.exp_zero]
      refine (hg1 x ?_).symm
      rintro ⟨z, -, rfl⟩
      exact hs' (Φ.map_target (hmem z))

/-- A sphere component of a sheet in a piece whose spheres bound balls has a neighbourhood such
that each map to the circle that is one outside it has a lift that vanishes on the edge. -/
private theorem IsSheet.exists_nhds_forall_lift (hφ : P.IsSheet φ)
    (hB : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) {x : N} (hx : x ∈ P.sheet φ)
    (e : connectedComponentIn (P.sheet φ) x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ O : Set N, IsOpen O ∧ connectedComponentIn (P.sheet φ) x ⊆ O ∧ ∀ g : N → Circle,
      Continuous g → (∀ y ∉ O, g y = 1) → ∃ θ : N → ℝ, Continuous θ ∧
        (∀ y ∈ P.edge, θ y = 0) ∧ ∀ y, Circle.exp (θ y) = g y := by
  have := hφ.isTopologicalManifoldWithBoundary_sheet.1.locallyPathConnectedSpace
  set K := connectedComponentIn (P.sheet φ) x
  obtain ⟨W, hW, hWeq⟩ := isOpen_induced_iff.1
    (isOpen_connectedComponent (x := (⟨x, hx⟩ : P.sheet φ)))
  have hWK : ∀ z ∈ P.sheet φ, z ∈ W ↔ z ∈ K := fun z hz => by
    show _ ↔ z ∈ connectedComponentIn (P.sheet φ) x
    rw [connectedComponentIn_eq_image hx]
    constructor
    · exact fun h => ⟨⟨z, hz⟩, hWeq.subset h, rfl⟩
    · rintro ⟨⟨w, hw⟩, h, rfl⟩
      exact hWeq.superset h
  set U : Set N := W ∩ ({y | 0 < P.height y} ∩ {y | 0 < (φ y).re})
  have hKU : {y | y ∈ U ∧ (φ y).im = 0} = K := by
    ext y
    refine ⟨fun ⟨⟨hyW, hy0, hyre⟩, him⟩ => ?_, fun hy => ?_⟩
    · exact (hWK y ⟨(show 0 < P.height y from hy0).le, hφ.eq_one_of_im_eq_zero
        (show 0 < P.height y from hy0).le him (show 0 < (φ y).re from hyre).le⟩).1 hyW
    · have hyS := connectedComponentIn_subset _ _ hy
      exact ⟨⟨(hWK y hyS).2 hy, hyS.1.lt_of_ne fun h => hφ.height_ne_zero_of_sphere hy e h.symm,
        by simp [hyS.2]⟩, by simp [hyS.2]⟩
  obtain ⟨Φ, -, -, hΦ, hKΦ, hball⟩ := hB U (fun y => (φ y).im)
    (hW.inter ((isOpen_lt continuous_const P.continuous_height).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous))))
    hφ.contMDiff_im.contMDiffOn
    (fun y hy h0 => by
      have hyK := connectedComponentIn_subset _ _ (hKU.subset ⟨hy, h0⟩)
      exact hφ.regular y hyK.1 hyK.2)
    (fun y hy => hy.1.2.1) ⟨(Homeomorph.setCongr hKU).trans e⟩
  rw [hKU] at hKΦ
  have hs : Continuous Φ.symm := continuousOn_univ.1 (hΦ ▸ Φ.continuousOn_symm)
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).exists_cthickening_subset_open
      ((isOpen_lt continuous_const P.continuous_height).preimage hs)
      (fun y hy => hball (mem_image_of_mem _ hy))
  rw [cthickening_closedBall hδ.le zero_le_one] at hsub
  refine ⟨Φ.symm '' ball 0 (δ + 1), Φ.symm.isOpen_image_of_subset_source isOpen_ball
    (by simp [hΦ]), ?_, fun g hg hg1 => ?_⟩
  · rw [hKΦ]
    exact image_mono fun y hy => by
      rw [mem_sphere_zero_iff_norm] at hy
      rw [mem_ball_zero_iff, hy]
      linarith
  · obtain ⟨θ, hθ, hθ0, hθg⟩ := exists_lift_of_eq_one_off_ball Φ hΦ (by linarith) hg hg1
    refine ⟨θ, hθ, fun y hy => hθ0 y ?_, hθg⟩
    rintro ⟨z, hz, rfl⟩
    exact (show 0 < P.height (Φ.symm z) from hsub hz).ne' hy

/-- In a piece whose spheres bound balls the sphere components of a sheet can be dropped by a turn
with a lift that vanishes on the edge. -/
theorem IsSheet.exists_sphereFree_of_spheresBoundBalls (hφ : P.IsSheet φ)
    (hB : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) :
    ∃ φ', P.IsSheet φ' ∧ SphereFree (P.sheet φ') ∧
      P.sheet φ' = P.sheet φ \ {x | x ∈ P.sheet φ ∧ Nonempty
        (connectedComponentIn (P.sheet φ) x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} ∧
      EqOn φ' φ P.edge ∧ (∀ x ∈ P.sheet φ', φ' =ᶠ[𝓝 x] φ) ∧
      ∃ θ : N → ℝ, ContinuousOn θ P.side ∧ EqOn θ 0 P.edge ∧
        ∀ x ∈ P.side, φ' x = φ x * (Circle.exp (θ x) : ℂ) := by
  set S := P.sheet φ
  set cc := connectedComponentIn S
  let F : Set (Set N) := {K ∈ cc '' S |
    Nonempty (K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
  have hfin : F.Finite := by
    have : CompactSpace S := isCompact_iff_compactSpace.1 hφ.isCompact_sheet
    have := hφ.isTopologicalManifoldWithBoundary_sheet.1.locallyPathConnectedSpace
    have hR : (range (connectedComponent : S → Set S)).Finite := by
      obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun z : S => connectedComponent z)
        (fun _ => isOpen_connectedComponent) fun z _ => mem_iUnion.2 ⟨z, mem_connectedComponent⟩
      refine (t.finite_toSet.image connectedComponent).subset ?_
      rintro _ ⟨z, rfl⟩
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 (ht (mem_univ z))
      exact ⟨w, hw, connectedComponent_eq hzw⟩
    refine (hR.image (image Subtype.val)).subset ?_
    rintro _ ⟨⟨z, hz, rfl⟩, -⟩
    exact ⟨_, mem_range_self (⟨z, hz⟩ : S), (connectedComponentIn_eq_image hz).symm⟩
  suffices h : ∀ G : Set (Set N), G.Finite → G ⊆ F → ∃ φ', P.IsSheet φ' ∧
      P.sheet φ' = S \ {x | x ∈ S ∧ cc x ∈ G} ∧ EqOn φ' φ P.edge ∧
      (∀ x ∈ P.sheet φ', φ' =ᶠ[𝓝 x] φ) ∧ ∃ θ : N → ℝ, Continuous θ ∧ EqOn θ 0 P.edge ∧
        ∀ x, φ' x = φ x * (Circle.exp (θ x) : ℂ) by
    obtain ⟨φ', hφ', hsheet, hedge, hev, θ, hθ, hθ0, hθ'⟩ := h F hfin subset_rfl
    have hset : {x | x ∈ S ∧ cc x ∈ F} = {x | x ∈ S ∧
        Nonempty (cc x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} :=
      Set.ext fun x => and_congr_right fun hx =>
        and_iff_right (mem_image_of_mem cc hx)
    rw [hset] at hsheet
    refine ⟨φ', hφ', fun x hx => ⟨fun e => ?_⟩, hsheet, hedge, hev, θ, hθ.continuousOn, hθ0,
      fun x _ => hθ' x⟩
    rw [hsheet] at hx e
    exact hx.2 ⟨hx.1, ⟨(Homeomorph.setCongr (connectedComponentIn_sdiff
      (p := fun K => Nonempty (K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) hx)).symm.trans e⟩⟩
  intro G hG
  induction G, hG using Set.Finite.induction_on with
  | empty =>
    exact fun _ => ⟨φ, hφ, by simp [S], fun _ _ => rfl, fun _ _ => .rfl, fun _ => 0,
      continuous_const, fun _ _ => rfl, fun x => by simp⟩
  | @insert K G hKG _ ih =>
    intro hGF
    obtain ⟨φ₁, hφ₁, hsheet₁, hedge₁, hev₁, θ₁, hθ₁, hθ₁0, hθ₁'⟩ :=
      ih ((subset_insert K G).trans hGF)
    obtain ⟨⟨x, hx, rfl⟩, ⟨e⟩⟩ := hGF (mem_insert _ G)
    have hx₁ : x ∈ P.sheet φ₁ := hsheet₁ ▸ ⟨hx, fun h => hKG h.2⟩
    have hcc : connectedComponentIn (P.sheet φ₁) x = cc x := by
      rw [hsheet₁]
      exact connectedComponentIn_sdiff (p := fun L => L ∈ G) ⟨hx, fun h => hKG h.2⟩
    obtain ⟨O, hO, hKO, hlift⟩ :=
      hφ₁.exists_nhds_forall_lift hB hx₁ ((Homeomorph.setCongr hcc).trans e)
    rw [hcc] at hKO
    have hKeq : cc x = {y | y ∈ S ∧ cc y ∈ ({cc x} : Set (Set N))} :=
      Set.ext fun y => ⟨fun hy => ⟨connectedComponentIn_subset _ _ hy,
        (connectedComponentIn_eq hy).symm⟩,
        fun hy => (show cc y = cc x from hy.2) ▸ mem_connectedComponentIn hy.1⟩
    have hrest : P.sheet φ₁ \ cc x = {y | y ∈ S ∧ cc y ∉ insert (cc x) G} := by
      ext y
      have hmem : y ∈ cc x ↔ y ∈ S ∧ cc y = cc x := (Set.ext_iff.1 hKeq y).trans Iff.rfl
      rw [hsheet₁]
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, mem_insert_iff, hmem]
      tauto
    obtain ⟨φ₂, g, hφ₂, hsheet₂, hedge₂, hev₂, hgc, hg1, hg, -⟩ := hφ₁.exists_turned_sheet_eq_diff
      (C := cc x) (hcc ▸ connectedComponentIn_subset _ _)
      (hKeq ▸ hφ.isCompact_setOf_component fun L => L ∈ ({cc x} : Set (Set N)))
      (hrest ▸ hφ.isCompact_setOf_component fun L => L ∉ insert (cc x) G)
      (disjoint_left.2 fun y hy he => hφ.height_ne_zero_of_sphere hy e he) hO hKO
    obtain ⟨θ, hθ, hθ0, hθg⟩ := hlift g hgc hg1
    refine ⟨φ₂, hφ₂, ?_, hedge₂.trans hedge₁, fun y hy => ?_, fun y => θ₁ y + θ y, hθ₁.add hθ,
      fun y hy => by simp [hθ₁0 hy, hθ0 y hy], fun y => ?_⟩
    · rw [hsheet₂, hrest]
      ext y
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
      tauto
    · exact (hev₂ y hy).trans (hev₁ y (hsheet₂ ▸ hy : y ∈ P.sheet φ₁ \ cc x).1)
    · rw [hg y, hθ₁' y, ← hθg y, Circle.exp_add, Circle.coe_mul, mul_assoc]

end Canon.Sutured.Piece

end
