/-
The double curve sum of two sheets of different classes.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.SheetEuler

/-!
# The double curve sum of two sheets of different classes

Two transverse sheets, the second away from the edge, have as their sum the set where the rises of
the two turns differ by a half.  For a narrow window it is cut out by a map that is the first one
near the edge and has the class of the first times the conjugate of the second.  No lift of the
quotient of the two maps is needed.

## Main definitions

* `Canon.Sutured.Piece.crossSum`

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_collar`
* `Canon.Sutured.Piece.IsTransversePair.exists_isSheet_crossSum`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real ComplexConjugate

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ} {w : ℝ}

/-- The points of the piece where the rises of the turns of the two maps differ by a half. -/
def crossSum (P : Piece N) (w : ℝ) (φ ψ : N → ℂ) : Set N :=
  {x | 0 ≤ P.height x ∧ |riseWindow w (turn (φ x)) - riseWindow w (turn (ψ x))| = 1 / 2}

/-- On the circle the turn with the staircase correction added is the rise at the turn. -/
private theorem periodicTurn_stairOff (hw : 0 < w) (hw4 : w ≤ 1 / 4) {z : ℂ} (hz : ‖z‖ = 1) :
    periodicTurn (stairOff w) z = riseWindow w (turn z) - turn z := by
  have ht : |turn z - ((0 : ℤ) : ℝ)| ≤ 1 - w := by
    obtain ⟨h1, h2⟩ := turn_mem_Ioc z
    rw [Int.cast_zero, sub_zero, abs_le]
    constructor <;> linarith
  rw [periodicTurn_eq (periodic_stairOff w) (by rw [Complex.normSq_eq_norm_sq, hz]; norm_num)
    (norm_mul_exp_turn z), stairOff, stair_eq hw hw4 0 ht, Int.cast_zero, zero_add, sub_zero]

/-- Whole turns are one. -/
private theorem exp_two_pi_eq_one_iff {s : ℝ} :
    (Circle.exp (2 * π * s) : ℂ) = 1 ↔ ∃ n : ℤ, s = n := by
  rw [Circle.coe_eq_one, Circle.exp_eq_one]
  exact ⟨fun ⟨n, hn⟩ => ⟨n, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩,
    fun ⟨n, hn⟩ => ⟨n, by rw [hn]; ring⟩⟩

/-- Off the window the rise is zero or one. -/
private theorem riseWindow_eq_zero_or_one (hw : 0 < w) {t : ℝ} (h : w ≤ |t|) :
    riseWindow w t = 0 ∨ riseWindow w t = 1 :=
  (le_abs'.1 h).imp (riseWindow_of_le hw) (riseWindow_of_ge hw)

/-- A mean of a turn and its centred rise is a whole number just at zero. -/
private theorem exists_mean_eq_intCast_iff (hw : 0 < w) {a ρ : ℝ}
    (ha : a ∈ Ioc (-1 / 2 : ℝ) (1 / 2)) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    (∃ n : ℤ, a + ρ * (riseWindow w a - a - 1 / 2) = n) ↔ a = 0 := by
  refine ⟨fun ⟨n, hn⟩ => ?_, fun h => ⟨0, by subst h; rw [riseWindow_zero]; simp⟩⟩
  obtain ⟨h0, h1⟩ := riseWindow_mem_Icc (w := w) a
  have hn0 : n = 0 := by
    have hlo : ((-1 : ℤ) : ℝ) < n := by rw [← hn]; push_cast; nlinarith [ha.1, ha.2, hρ.1, hρ.2]
    have hhi : (n : ℝ) < ((1 : ℤ) : ℝ) := by
      rw [← hn]; push_cast; nlinarith [ha.1, ha.2, hρ.1, hρ.2]
    have := Int.cast_lt.1 hlo
    have := Int.cast_lt.1 hhi
    omega
  subst hn0
  by_contra hne
  have hhalf : riseWindow w a ≠ 1 / 2 := fun h => hne (eq_zero_of_riseWindow_eq_half hw h)
  rw [Int.cast_zero] at hn
  rcases lt_or_gt_of_ne hne with h | h
  · have hle := monotone_riseWindow hw h.le
    rw [riseWindow_zero] at hle
    have hlt := lt_of_le_of_ne hle hhalf
    rcases hρ.1.eq_or_lt with e | e
    · subst e; linarith
    · nlinarith [mul_pos e (sub_pos.2 hlt), hρ.2]
  · have hle := monotone_riseWindow hw h.le
    rw [riseWindow_zero] at hle
    have hlt := lt_of_le_of_ne hle hhalf.symm
    rcases hρ.1.eq_or_lt with e | e
    · subst e; linarith
    · nlinarith [mul_pos e (sub_pos.2 hlt), hρ.2]

/-- Where a map is the exponential of a real function at a whole number, its imaginary part moves
with that function. -/
private theorem mfderiv_im_ne_zero {f : N → ℂ} {D : N → ℝ} {x : N}
    {L : TangentSpace (𝓡 3) x →L[ℝ] ℝ} (hD : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) D x L)
    (hint : ∃ n : ℤ, D x = n) (hf : ∀ᶠ y in 𝓝 x, f y = (Circle.exp (2 * π * D y) : ℂ))
    {v : TangentSpace (𝓡 3) x} (hv : L v ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f y).im) x ≠ 0 := by
  have hs : HasDerivAt (fun t => Real.sin (2 * π * t)) (2 * π) (D x) := by
    obtain ⟨n, hn⟩ := hint
    have h := (Real.hasDerivAt_sin (2 * π * D x)).comp (D x) ((hasDerivAt_id' _).const_mul (2 * π))
    rw [hn, show 2 * π * (n : ℝ) = n * (2 * π) by ring, Real.cos_int_mul_two_pi, one_mul,
      mul_one] at h
    rw [hn]
    exact h
  have he : (fun y => (f y).im) =ᶠ[𝓝 x] (fun t => Real.sin (2 * π * t)) ∘ D :=
      hf.mono fun y hy => by
    show (f y).im = Real.sin (2 * π * D y)
    rw [hy, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [he.mfderiv_eq, (hs.hasFDerivAt.hasMFDerivAt.comp x hD).mfderiv]
  intro h0
  have h1 : (show ℝ from L v) * (2 * π) = 0 := DFunLike.congr_fun h0 v
  exact hv ((mul_eq_zero.1 h1).resolve_right Real.two_pi_pos.ne')

/-- A sheet of a map that is minus one on the edge stays away from a collar of the edge. -/
theorem IsSheet.exists_collar [T2Space N] (hψ : P.IsSheet ψ) (hψe : EqOn ψ (fun _ => -1) P.edge) :
    ∃ c > (0 : ℝ), ∃ w > (0 : ℝ), ∀ x ∈ P.side, P.height x ≤ c → w < |turn (ψ x)| := by
  obtain ⟨c, hc, hcoll⟩ : ∃ c > (0 : ℝ), ∀ x ∈ P.sheet ψ, c ≤ P.height x := by
    rcases (P.sheet ψ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (he ▸ notMem_empty x)⟩
    obtain ⟨z, hz, hmin⟩ := hψ.isCompact_sheet.exists_isMinOn hne
      P.continuous_height.continuousOn
    refine ⟨P.height z, hz.1.lt_of_ne fun e => ?_, fun x hx => hmin hx⟩
    have h1 : ψ z = -1 := hψe (show z ∈ P.edge from e.symm)
    rw [hz.2] at h1
    norm_num at h1
  refine ⟨c / 2, half_pos hc, ?_⟩
  set K := {x | x ∈ P.side ∧ P.height x ≤ c / 2}
  have hK : IsCompact K := P.isCompact_side.inter_right
    (isClosed_le P.continuous_height continuous_const)
  rcases K.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x hx hle => absurd ⟨hx, hle⟩ (eq_empty_iff_forall_notMem.1 he x)⟩
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne
    (hψ.contMDiff.continuous.sub continuous_const).norm.continuousOn (f := fun x => ‖ψ x - 1‖)
  have hpos : 0 < ‖ψ z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => by
    linarith [hcoll z ⟨hz.1, h⟩, hz.2])
  refine ⟨‖ψ z - 1‖ / (4 * π), by positivity, fun x hx hle => ?_⟩
  have h1 : ‖ψ z - 1‖ ≤ ‖ψ x - 1‖ := hmin ⟨hx, hle⟩
  have h2 := norm_sub_one_le_turn (hψ.norm_eq_one x hx)
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- For narrow windows the sum of a transverse pair, whose second map is minus one on the edge, is
the sheet of a map equal to the first on the edge, of the class of the product of the first and
minus the conjugate of the second. -/
theorem IsTransversePair.exists_isSheet_crossSum (hp : P.IsTransversePair φ ψ)
    (hψe : EqOn ψ (fun _ => -1) P.edge) :
    ∃ w₀ > (0 : ℝ), w₀ ≤ 1 / 4 ∧ ∀ w ∈ Ioo 0 w₀, ∃ (Ω : N → ℂ) (u : N → ℝ),
      P.IsSheet Ω ∧ P.sheet Ω = P.crossSum w φ ψ ∧ ContinuousOn u P.side ∧ EqOn u 0 P.edge ∧
      ∀ x ∈ P.side, Ω x = φ x * -conj (ψ x) * (Circle.exp (2 * π * u x) : ℂ) := by
  have hφc := hp.isSheet_left.contMDiff
  have hψc := hp.isSheet_right.contMDiff
  have hh := P.isCompactSide.contMDiff
  obtain ⟨r, hr, hr4, hbox⟩ := hp.exists_crossBox
  obtain ⟨hsurj, -⟩ := hbox r ⟨hr, le_rfl⟩
  obtain ⟨c, hc, w₁, hw₁, hfar⟩ := hp.isSheet_right.exists_collar hψe
  refine ⟨min r w₁, lt_min hr hw₁, (min_le_left _ _).trans hr4, fun w ⟨hw, hwlt⟩ => ?_⟩
  obtain ⟨hwr, hww₁⟩ := lt_min_iff.1 hwlt
  have hw4 : w ≤ 1 / 4 := hwr.le.trans hr4
  set per : ℂ → ℝ := periodicTurn (stairOff w)
  have hper : ContDiff ℝ ∞ per :=
    contDiff_periodicTurn (periodic_stairOff w) ((contDiff_stair hw hw4).sub contDiff_id)
  set ρ : N → ℝ := fun x => Real.smoothTransition (2 * P.height x / c - 1)
  have hρs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ := (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const c).sub contDiff_const)).contMDiff.comp hh
  have hρI : ∀ x, ρ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hρ0 : ∀ x ∈ P.edge, ρ =ᶠ[𝓝 x] 0 := fun x hx => by
    filter_upwards [P.continuous_height.continuousAt.eventually
      (gt_mem_nhds (show P.height x < c / 2 from hx.trans_lt (by positivity)))] with y hy
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [sub_nonpos, div_le_one hc]
    linarith
  have hρ1 : ∀ x ∈ P.side, |turn (ψ x)| ≤ w → ρ =ᶠ[𝓝 x] 1 ∧ 0 < P.height x := fun x hx hb => by
    have hlt : c < P.height x := by
      by_contra! h
      linarith [hfar x hx h]
    refine ⟨?_, by linarith⟩
    filter_upwards [P.continuous_height.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
    refine Real.smoothTransition.one_of_one_le ?_
    rw [le_sub_iff_add_le, le_div_iff₀ hc]
    linarith
  set κ : ℂ → ℂ := fun z => z * (Circle.exp (2 * π * per z) : ℂ)
  have hκ : ∀ {z : ℂ}, ‖z‖ = 1 → κ z = (Circle.exp (2 * π * riseWindow w (turn z)) : ℂ) :=
    fun {z} hz => by
      show z * _ = _
      rw [show per z = _ from periodicTurn_stairOff hw hw4 hz]
      conv_lhs => arg 1; rw [← exp_turn hz]
      rw [← Circle.coe_mul, ← Circle.exp_add]
      ring_nf
  have hκ1 : ∀ {z : ℂ}, ‖z‖ = 1 → w ≤ |turn z| → κ z = 1 := fun {z} hz ht => by
    rw [hκ hz, exp_two_pi_eq_one_iff]
    rcases riseWindow_eq_zero_or_one hw ht with h | h <;> rw [h]
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
  set Ω : N → ℂ := fun x => φ x * (Circle.exp (2 * π * (ρ x * (per (φ x) - 1 / 2))) : ℂ) *
    (((1 - ρ x : ℝ) : ℂ) + (ρ x : ℂ) * conj (κ (ψ x)))
  have hΩs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Ω := by
    have he : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ =>
        p.1.1 * ((Circle.exp (2 * π * (p.2 * (per p.1.1 - 1 / 2))) : Circle) : ℂ) *
          (((1 - p.2 : ℝ) : ℂ) + (p.2 : ℂ) * conj (κ p.1.2)) := by
      have h1 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ => p.1.1 := contDiff_fst.comp contDiff_fst
      have h2 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ => p.1.2 := contDiff_snd.comp contDiff_fst
      have h3 : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℝ => p.2 := contDiff_snd
      have hκs : ContDiff ℝ ∞ κ := by
        simp only [κ, Circle.coe_exp]
        exact contDiff_id.mul ((Complex.ofRealCLM.contDiff.comp
          (contDiff_const.mul hper)).mul contDiff_const).cexp
      simp only [Circle.coe_exp]
      exact (h1.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (h3.mul ((hper.comp h1).sub contDiff_const)))).mul contDiff_const).cexp).mul
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub h3)).add
          ((Complex.ofRealCLM.contDiff.comp h3).mul
            (Complex.conjCLE.contDiff.comp (hκs.comp h2))))
    exact he.contMDiff.comp ((hφc.prodMk_space hψc).prodMk_space hρs)
  set u : N → ℝ := fun x => ρ x * (per (φ x) - 1 / 2) + 1 / 2 - per (ψ x)
  have hn₁ := hp.isSheet_left.norm_eq_one
  have hn₂ := hp.isSheet_right.norm_eq_one
  -- the last factor on the piece
  have hfac : ∀ x ∈ P.side, ((1 - ρ x : ℝ) : ℂ) + (ρ x : ℂ) * conj (κ (ψ x)) = conj (κ (ψ x)) := by
    intro x hx
    rcases le_or_gt |turn (ψ x)| w with hb | hb
    · rw [show ρ x = 1 from (hρ1 x hx hb).1.self_of_nhds]
      simp
    · rw [hκ1 (hn₂ x hx) hb.le, map_one, mul_one]
      push_cast
      ring
  have hΩexp : ∀ x ∈ P.side, Ω x = (Circle.exp (2 * π * (turn (φ x) +
      ρ x * (riseWindow w (turn (φ x)) - turn (φ x) - 1 / 2) -
        riseWindow w (turn (ψ x)))) : ℂ) := by
    intro x hx
    show _ * _ * _ = _
    rw [hfac x hx, hκ (hn₂ x hx), ← Circle.coe_inv_eq_conj, ← Circle.exp_neg,
      show per (φ x) = _ from periodicTurn_stairOff hw hw4 (hn₁ x hx)]
    conv_lhs => arg 1; arg 1; rw [← exp_turn (hn₁ x hx)]
    rw [← Circle.coe_mul, ← Circle.coe_mul, ← Circle.exp_add, ← Circle.exp_add]
    ring_nf
  have hclass : ∀ x ∈ P.side, Ω x = φ x * -conj (ψ x) * (Circle.exp (2 * π * u x) : ℂ) := by
    intro x hx
    have hneg : -conj (ψ x) = (Circle.exp (2 * π * (1 / 2 - turn (ψ x))) : ℂ) := by
      conv_lhs => rw [← exp_turn (hn₂ x hx)]
      rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg, sub_eq_add_neg, mul_add, Circle.exp_add,
        Circle.coe_mul, show 2 * π * (1 / 2) = π by ring, mul_neg, Circle.coe_exp π,
        Complex.exp_pi_mul_I, neg_one_mul]
    rw [hΩexp x hx, hneg]
    conv_rhs => arg 1; arg 1; rw [← exp_turn (hn₁ x hx)]
    rw [← Circle.coe_mul, ← Circle.coe_mul, ← Circle.exp_add, ← Circle.exp_add]
    simp only [u, show per (φ x) = _ from periodicTurn_stairOff hw hw4 (hn₁ x hx),
      show per (ψ x) = _ from periodicTurn_stairOff hw hw4 (hn₂ x hx)]
    refine congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨-1, ?_⟩)
    push_cast
    ring
  have hmem : ∀ x ∈ P.side, Ω x = 1 ↔ x ∈ P.crossSum w φ ψ := by
    intro x hx
    rw [hΩexp x hx, exp_two_pi_eq_one_iff]
    obtain ⟨ha0, ha1⟩ := riseWindow_mem_Icc (w := w) (turn (φ x))
    obtain ⟨hb0, hb1⟩ := riseWindow_mem_Icc (w := w) (turn (ψ x))
    set A := riseWindow w (turn (φ x))
    rcases le_or_gt |turn (ψ x)| w with hb | hb
    · rw [show ρ x = 1 from (hρ1 x hx hb).1.self_of_nhds]
      set B := riseWindow w (turn (ψ x))
      refine ⟨fun ⟨n, hn⟩ => ⟨hx, ?_⟩, fun h => ?_⟩
      · have hlo : ((-2 : ℤ) : ℝ) < n := by rw [← hn]; push_cast; linarith
        have hhi : (n : ℝ) < ((1 : ℤ) : ℝ) := by rw [← hn]; push_cast; linarith
        have := Int.cast_lt.1 hlo
        have := Int.cast_lt.1 hhi
        rcases (show n = 0 ∨ n = -1 by omega) with rfl | rfl <;> push_cast at hn
        · rw [show A - B = 1 / 2 by linarith]; norm_num
        · rw [show A - B = -(1 / 2) by linarith]; norm_num
      · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2)).1 h.2 with h | h
        · exact ⟨0, by push_cast; linarith⟩
        · exact ⟨-1, by push_cast; linarith⟩
    · obtain hB | hB := riseWindow_eq_zero_or_one hw hb.le
      all_goals
        have key := exists_mean_eq_intCast_iff hw (turn_mem_Ioc (φ x)) (hρI x)
        show _ ↔ (_ ∧ |A - riseWindow w (turn (ψ x))| = 1 / 2)
        rw [hB]
      · rw [sub_zero, key, sub_zero, abs_of_nonneg ha0]
        exact ⟨fun h => ⟨hx, by simp [A, h, riseWindow_zero]⟩,
          fun h => eq_zero_of_riseWindow_eq_half hw h.2⟩
      · have hshift : ∀ s : ℝ, (∃ n : ℤ, s - 1 = n) ↔ ∃ n : ℤ, s = n := fun s =>
          ⟨fun ⟨n, hn⟩ => ⟨n + 1, by push_cast; linarith⟩,
            fun ⟨n, hn⟩ => ⟨n - 1, by push_cast; linarith⟩⟩
        rw [hshift, key, abs_of_nonpos (by linarith)]
        exact ⟨fun h => ⟨hx, by simp [A, h, riseWindow_zero]; norm_num⟩,
          fun h => eq_zero_of_riseWindow_eq_half hw (by linarith [h.2])⟩
  have hedge : ∀ x ∈ P.edge, Ω =ᶠ[𝓝 x] φ := fun x hx => (hρ0 x hx).mono fun y hy => by
    show _ * _ * _ = _
    rw [show ρ y = 0 from hy]
    simp
  refine ⟨Ω, u, ⟨hΩs, fun x hx => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx hs h1 => ?_,
    fun x hx => ?_⟩, ?_, ?_, fun x hx => ?_, hclass⟩
  · rw [hΩexp x hx, Circle.norm_coe]
  · by_cases hx0 : P.height x = 0
    · rw [(show (fun y => (Ω y).im) =ᶠ[𝓝 x] fun y => (φ y).im from
        (hedge x hx0).fun_comp Complex.im).mfderiv_eq]
      exact hp.isSheet_left.regular x hx ((hedge x hx0).eq_of_nhds ▸ h1)
    have hpos : 0 < P.height x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hin : ∀ᶠ y in 𝓝 x, y ∈ P.side :=
      (P.continuous_height.continuousAt.eventually (lt_mem_nhds hpos)).mono fun y hy => le_of_lt hy
    have hcs := ((hmem x hx).1 h1).2
    have hint : ∃ n : ℤ, turn (φ x) + ρ x * (riseWindow w (turn (φ x)) - turn (φ x) - 1 / 2) -
        riseWindow w (turn (ψ x)) = n := exp_two_pi_eq_one_iff.1 ((hΩexp x hx).symm.trans h1)
    have hturn : ∀ {χ : N → ℂ}, P.IsSheet χ → |turn (χ x)| ≤ w →
        MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (χ y)) x := fun {χ} hχ ht => by
      refine ((contDiffAt_turn (Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, fun h => ?_⟩
        )).contMDiffAt.comp x (hχ.contMDiff x)).mdifferentiableAt (by simp)
      · rw [turn, h, abs_of_pos (by positivity)] at ht
        have : π / (2 * π) = 1 / 2 := by field_simp
        linarith
      · simpa [h] using hχ.norm_eq_one x hx
    have hrw : ∀ t : ℝ, HasDerivAt (riseWindow w) (deriv (riseWindow w) t) t := fun t =>
      ((contDiff_riseWindow (w := w)).differentiable (by simp) t).hasDerivAt
    have hrw0 : ∀ {t : ℝ}, |t| < w → 0 < deriv (riseWindow w) t := fun {t} ht => by
      have h := deriv_stair_pos hw hw4 (θ := t) 0 (by simpa using ht)
      rwa [deriv_stair hw hw4 0 (by simpa using ht.trans_le (by linarith)), Int.cast_zero,
        sub_zero] at h
    rcases le_or_gt |turn (ψ x)| w with hb | hb
    · obtain ⟨hρx, -⟩ := hρ1 x hx hb
      have hβ := (hturn hp.isSheet_right hb).hasMFDerivAt
      rcases le_or_gt |turn (φ x)| w with ha | ha
      · -- in the square
        have hα := (hturn hp.isSheet_left ha).hasMFDerivAt
        set A := deriv (riseWindow w) (turn (φ x))
        set B := deriv (riseWindow w) (turn (ψ x))
        have hAB : A ≠ 0 ∨ B ≠ 0 := by
          rcases lt_or_eq_of_le ha with h | h
          · exact .inl (hrw0 h).ne'
          refine .inr (hrw0 (lt_of_le_of_ne hb fun h' => ?_)).ne'
          rcases riseWindow_eq_zero_or_one hw h.ge with e | e <;>
            rcases riseWindow_eq_zero_or_one hw h'.ge with e' | e' <;>
            rw [e, e'] at hcs <;> norm_num at hcs
        have hD : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ)
            (fun y => riseWindow w (turn (φ y)) + -(riseWindow w (turn (ψ y)) + 1 / 2)) x _ :=
          ((hrw _).hasFDerivAt.hasMFDerivAt.comp x hα).add
            (((hrw _).hasFDerivAt.hasMFDerivAt.comp x hβ).add
              (hasMFDerivAt_const (1 / 2 : ℝ) x)).neg
        obtain ⟨v, hvα, hvβ⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
            (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y)) x v) = A ∧
            (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (ψ y)) x v) = -B := by
          obtain ⟨v, hv⟩ := (hsurj x ⟨hx, ha.trans_lt hwr, hb.trans_lt hwr⟩).1 (A, -B)
          exact ⟨v, Prod.ext_iff.1 ((mfderiv_pair_apply hα.mdifferentiableAt
            hβ.mdifferentiableAt v).symm.trans hv)⟩
        refine mfderiv_im_ne_zero hD ?_ ?_ (v := v) ?_
        · obtain ⟨n, hn⟩ := hint
          rw [show ρ x = 1 from hρx.self_of_nhds] at hn
          exact ⟨n, by linarith⟩
        · filter_upwards [hρx, hin] with y hy hyP
          rw [hΩexp y hyP, show ρ y = 1 from hy]
          ring_nf
        · show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y)) x v) * A +
            -((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (ψ y)) x v) * B + 0) ≠ 0
          rw [hvα, hvβ]
          intro h
          rcases hAB with h' | h' <;> exact h' (by nlinarith [sq_nonneg A, sq_nonneg B])
      · -- on the second sheet alone
        have h0 : turn (ψ x) = 0 :=
          ((abs_riseWindow_sub_eq_half_iff hw fun h => ha.not_ge h.1).1 hcs).resolve_left
            fun h => by rw [h, abs_zero] at ha; linarith
        have hev : ∀ᶠ y in 𝓝 x, κ (φ y) = 1 := by
          have hlt : (φ x).re < Real.cos (2 * π * w) := lt_of_not_ge fun h =>
            ha.not_ge ((abs_turn_le_iff (hn₁ x hx) hw.le (by linarith)).2 h)
          filter_upwards [hin, (Complex.continuous_re.comp hφc.continuous).continuousAt.eventually
            (gt_mem_nhds hlt)] with y hy (hy' : (φ y).re < _)
          exact hκ1 (hn₁ y hy) (le_of_lt (lt_of_not_ge fun h =>
            hy'.not_ge ((abs_turn_le_iff (hn₁ y hy) hw.le (by linarith)).1 h)))
        have hD : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => -(riseWindow w (turn (ψ y)) + 1 / 2)) x _ :=
          (((hrw _).hasFDerivAt.hasMFDerivAt.comp x hβ).add (hasMFDerivAt_const (1 / 2 : ℝ) x)).neg
        obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
            (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (ψ y)) x v) ≠ 0 := by
          by_contra! hall
          have hψ1 : ψ x = 1 := eq_one_of_turn_eq_zero (hn₂ x hx) h0
          refine hp.isSheet_right.regular x hx hψ1 ?_
          have hi := (Complex.imCLM.hasFDerivAt (x := ψ x)).hasMFDerivAt.comp x
            ((hψc x).mdifferentiableAt (by simp)).hasMFDerivAt
          have ht := ((hψ1 ▸ hasFDerivAt_turn_one).hasMFDerivAt.comp x
            ((hψc x).mdifferentiableAt (by simp)).hasMFDerivAt)
          rw [show (fun y => (ψ y).im) = Complex.imCLM ∘ ψ from rfl, hi.mfderiv]
          refine ContinuousLinearMap.ext fun z => ?_
          have := hall z
          rw [show (fun y => turn (ψ y)) = turn ∘ ψ from rfl, ht.mfderiv] at this
          exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
        refine mfderiv_im_ne_zero hD ?_ ?_ (v := v) ?_
        · exact ⟨-1, by rw [h0, riseWindow_zero]; norm_num⟩
        · filter_upwards [hev, hρx, hin] with y hy hy1 hyP
          rw [hκ (hn₁ y hyP), exp_two_pi_eq_one_iff] at hy
          obtain ⟨m, hm⟩ := hy
          rw [hΩexp y hyP, show ρ y = 1 from hy1]
          refine congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨m, ?_⟩)
          rw [hm]
          ring
        · show -((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (ψ y)) x v) *
            deriv (riseWindow w) (turn (ψ x)) + 0) ≠ 0
          simpa using mul_ne_zero hv (hrw0 (by rw [h0, abs_zero]; exact hw)).ne'
    · -- on the first sheet alone
      have h0 : turn (φ x) = 0 :=
        ((abs_riseWindow_sub_eq_half_iff hw fun h => hb.not_ge h.2).1 hcs).resolve_right
          fun h => by rw [h, abs_zero] at hb; linarith
      have hev : ∀ᶠ y in 𝓝 x, κ (ψ y) = 1 := by
        have hlt : (ψ x).re < Real.cos (2 * π * w) := lt_of_not_ge fun h =>
          hb.not_ge ((abs_turn_le_iff (hn₂ x hx) hw.le (by linarith)).2 h)
        filter_upwards [hin, (Complex.continuous_re.comp hψc.continuous).continuousAt.eventually
          (gt_mem_nhds hlt)] with y hy (hy' : (ψ y).re < _)
        exact hκ1 (hn₂ y hy) (le_of_lt (lt_of_not_ge fun h =>
          hy'.not_ge ((abs_turn_le_iff (hn₂ y hy) hw.le (by linarith)).1 h)))
      have hα := (hturn hp.isSheet_left (by rw [h0, abs_zero]; exact hw.le)).hasMFDerivAt
      have hρd := ((hρs x).mdifferentiableAt (by simp)).hasMFDerivAt
      have hD : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y) +
          ρ y * (riseWindow w (turn (φ y)) + -(turn (φ y) + 1 / 2))) x _ :=
        hα.add (hρd.mul' (((hrw _).hasFDerivAt.hasMFDerivAt.comp x hα).add
          ((hα.add (hasMFDerivAt_const (1 / 2 : ℝ) x)).neg)))
      obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y)) x v) ≠ 0 := by
        by_contra! hall
        have hφ1 : φ x = 1 := eq_one_of_turn_eq_zero (hn₁ x hx) h0
        refine hp.isSheet_left.regular x hx hφ1 ?_
        have hi := (Complex.imCLM.hasFDerivAt (x := φ x)).hasMFDerivAt.comp x
          ((hφc x).mdifferentiableAt (by simp)).hasMFDerivAt
        have ht := ((hφ1 ▸ hasFDerivAt_turn_one).hasMFDerivAt.comp x
          ((hφc x).mdifferentiableAt (by simp)).hasMFDerivAt)
        rw [show (fun y => (φ y).im) = Complex.imCLM ∘ φ from rfl, hi.mfderiv]
        refine ContinuousLinearMap.ext fun z => ?_
        have := hall z
        rw [show (fun y => turn (φ y)) = turn ∘ φ from rfl, ht.mfderiv] at this
        exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
      refine mfderiv_im_ne_zero hD ?_ ?_ (v := v) ?_
      · exact ⟨0, by rw [h0, riseWindow_zero]; push_cast; ring⟩
      · filter_upwards [hev, hin] with y hy hyP
        rw [hκ (hn₂ y hyP), exp_two_pi_eq_one_iff] at hy
        obtain ⟨m, hm⟩ := hy
        rw [hΩexp y hyP]
        refine congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨-m, ?_⟩)
        rw [hm]
        push_cast
        ring
      · set a := (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => turn (φ y)) x v)
        set d := (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ρ x v)
        set A := deriv (riseWindow w) (turn (φ x))
        show a + (ρ x * (a * A + -(a + 0)) +
          d * (riseWindow w (turn (φ x)) + -(turn (φ x) + 1 / 2))) ≠ 0
        rw [show riseWindow w (turn (φ x)) + -(turn (φ x) + 1 / 2) = 0 by
          rw [h0, riseWindow_zero]; ring, mul_zero, add_zero,
          show a + ρ x * (a * A + -(a + 0)) = a * (1 - ρ x + ρ x * A) by ring]
        have hA : 0 < A := hrw0 (by rw [h0, abs_zero]; exact hw)
        refine mul_ne_zero hv (ne_of_gt ?_)
        rcases (hρI x).1.eq_or_lt with e | e
        · rw [← e]; norm_num
        · nlinarith [(hρI x).2, mul_pos e hA]
  · rw [(show (fun y => (P.height y, (Ω y).im)) =ᶠ[𝓝 x] fun y => (P.height y, (φ y).im) from
      (hedge x hx).mono fun y hy => by simp only [hy]).mfderiv_eq]
    exact hp.isSheet_left.transverse x hx ((hedge x hx).eq_of_nhds ▸ h1)
  · rw [(show (fun y => (P.height y, P.sign y, (Ω y).im)) =ᶠ[𝓝 x]
        fun y => (P.height y, P.sign y, (φ y).im) from
      (hedge x hx).mono fun y hy => by simp only [hy]).mfderiv_eq]
    exact hp.isSheet_left.transverse_sutures x hx hs ((hedge x hx).eq_of_nhds ▸ h1)
  · rw [(hedge x (P.filled_subset hx).1).eq_of_nhds]
    exact hp.isSheet_left.ne_one_of_filled x hx
  · ext x
    exact ⟨fun h => (hmem x h.1).1 h.2, fun h => ⟨h.1, (hmem x h.1).2 h⟩⟩
  · exact (((hρs.continuous.mul ((hper.continuous.comp hφc.continuous).sub continuous_const)).add
      continuous_const).sub (hper.continuous.comp hψc.continuous)).continuousOn
  · have ht : turn (-1 : ℂ) = 1 / 2 := by
      rw [turn, Complex.arg_neg_one]
      field_simp
    show ρ x * _ + 1 / 2 - per (ψ x) = 0
    rw [(hρ0 x hx).eq_of_nhds, hψe hx, Pi.zero_apply, zero_mul, zero_add,
      show per (-1 : ℂ) = _ from periodicTurn_stairOff hw hw4 (by simp), ht,
      riseWindow_of_ge hw (by linarith)]
    norm_num

end Canon.Sutured.Piece

end
