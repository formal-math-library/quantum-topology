/-
Turns of discs in the plane that carry given radii to given radii.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.UnitInterval

/-!
# Turns of discs

Inside a disc of the plane the radii can be turned, each by its own angle, as long as their cyclic
order remains.  Near the centre they are then straight again, and near the boundary nothing moves,
so that full turns count.

## Main results

* `Planar.exists_disc_turns`: several disjoint discs at once.
-/

open Set Metric Topology Filter Real
open scoped unitInterval

namespace Planar

/-- An increasing periodic sequence over the integers extends to the line. -/
theorem exists_orderIso_of_int {t : ℤ → ℝ} (ht : StrictMono t) {k : ℕ} (hk : 0 < k) {a : ℝ}
    (hta : ∀ m, t (m + k) = t m + a) :
    ∃ τ : ℝ ≃o ℝ, (∀ m : ℤ, τ m = t m) ∧ ∀ x, τ (x + k) = τ x + a := by
  let f (x : ℝ) : ℝ := t ⌊x⌋ + Int.fract x * (t (⌊x⌋ + 1) - t ⌊x⌋)
  have hpos (m : ℤ) : 0 < t (m + 1) - t m := sub_pos.2 (ht (by omega))
  have hf : StrictMono f := fun x y hxy => by
    rcases (Int.floor_mono hxy.le).eq_or_lt with h | h
    · have h1 : Int.fract x < Int.fract y := by
        rw [Int.fract, Int.fract, h]
        linarith
      simp only [f, h]
      linarith [mul_lt_mul_of_pos_right h1 (hpos ⌊y⌋)]
    · have h1 := mul_lt_mul_of_pos_right (Int.fract_lt_one x) (hpos ⌊x⌋)
      have h2 := mul_nonneg (Int.fract_nonneg y) (hpos ⌊y⌋).le
      have h3 := ht.monotone (Int.add_one_le_of_lt h)
      simp only [f]
      linarith
  have ha : 0 < a := by linarith [hta 0, ht (show (0 : ℤ) < 0 + k by omega)]
  have hn (n : ℕ) : t (n * k) = t 0 + n * a ∧ t (-(n * k)) = t 0 - n * a := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hta (n * k)
      have h2 := hta (-((n + 1 : ℕ) * k))
      rw [show (-((n + 1 : ℕ) * k) + k : ℤ) = -(n * k) by push_cast; ring, ih.2] at h2
      rw [show ((n + 1 : ℕ) * k : ℤ) = n * k + k by push_cast; ring, h1, ih.1]
      rw [show (-(n * k + k) : ℤ) = -((n + 1 : ℕ) * k) by push_cast; ring]
      push_cast at h2 ⊢
      constructor <;> linarith
  have hs : Function.Surjective f := fun y => by
    obtain ⟨n, hn'⟩ := exists_nat_gt (|y - t 0| / a)
    have h1 : |y - t 0| < n * a := (div_lt_iff₀ ha).1 hn'
    obtain ⟨m, hm, hm'⟩ := Int.exists_greatest_of_bdd (P := fun m => t m ≤ y)
      ⟨n * k, fun z hz => ht.le_iff_le.1 (by linarith [(hn n).1, le_abs_self (y - t 0)])⟩
      ⟨-(n * k), by linarith [(hn n).2, neg_abs_le (y - t 0)]⟩
    have h2 : y < t (m + 1) := lt_of_not_ge fun h => by linarith [hm' _ h]
    have h3 := hpos m
    have h4 : (y - t m) / (t (m + 1) - t m) ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) h3.le, (div_lt_one h3).2 (by linarith)⟩
    have h5 : ⌊(m : ℝ) + (y - t m) / (t (m + 1) - t m)⌋ = m :=
      Int.floor_eq_iff.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
    refine ⟨m + (y - t m) / (t (m + 1) - t m), ?_⟩
    simp only [f, Int.fract, h5]
    field_simp
    ring
  refine ⟨hf.orderIsoOfSurjective f hs, fun m => ?_, fun x => ?_⟩
  · show f m = t m
    simp [f]
  · show f (x + k) = f x + a
    simp only [f, Int.fract_add_natCast, Int.floor_add_natCast, hta]
    rw [show ⌊x⌋ + (k : ℤ) + 1 = ⌊x⌋ + 1 + k by ring, hta]
    ring

/-- An increasing map of the line that commutes with full turns acts on the plane by turning the
radii, straight near zero and not at all off the unit disc. -/
theorem exists_isotopy_of_orderIso (ψ : ℝ ≃o ℝ) (hψ : ∀ x, ψ (x + 2 * π) = ψ x + 2 * π) :
    ∃ H : I → ℂ ≃ₜ ℂ, Continuous (fun p : I × ℂ => H p.1 p.2) ∧ H 0 = 1 ∧
      ∀ (u : I) (ρ x : ℝ), 0 ≤ ρ → H u (ρ * Complex.exp (x * Complex.I)) =
        ρ * Complex.exp ((x + u * max 0 (min 1 (2 - 2 * ρ)) * (ψ x - x) : ℝ) * Complex.I) := by
  have hp : Function.Periodic (fun x => ψ x - x) (2 * π) := fun x => by
    show ψ (x + 2 * π) - (x + 2 * π) = ψ x - x
    rw [hψ]
    ring
  let D : Real.Angle → ℝ := hp.lift
  have hD : Continuous D := continuous_coinduced_dom.2 (ψ.continuous.sub continuous_id)
  let l (ρ : ℝ) : ℝ := max 0 (min 1 (2 - 2 * ρ))
  have hl (ρ : ℝ) : l ρ ∈ Icc (0 : ℝ) 1 := ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  let T (u : I) (z : ℂ) : ℂ := z * Complex.exp ((u * l ‖z‖ * D z.arg : ℝ) * Complex.I)
  have hT (u : I) (ρ x : ℝ) (hρ : 0 ≤ ρ) : T u (ρ * Complex.exp (x * Complex.I)) =
      ρ * Complex.exp ((x + u * l ρ * (ψ x - x) : ℝ) * Complex.I) := by
    rcases hρ.eq_or_lt with rfl | hρ
    · simp [T]
    have h1 : ((ρ * Complex.exp (x * Complex.I)).arg : Real.Angle) = x := by
      have := Complex.arg_mul_cos_add_sin_mul_I_coe_angle hρ x
      rwa [Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.ofReal_cos, Complex.ofReal_sin,
        ← Complex.exp_mul_I] at this
    have h2 : ‖(ρ : ℂ) * Complex.exp (x * Complex.I)‖ = ρ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hρ.le]
    simp only [T, h1, h2]
    rw [show D x = ψ x - x from rfl, mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have hn (u : I) (z : ℂ) : ‖T u z‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hc : Continuous fun p : I × ℂ => T p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun ⟨u, z⟩ => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · have h0 : T u 0 = 0 := by simp [T]
      refine (h0 ▸ tendsto_zero_iff_norm_tendsto_zero.2 ?_ : Tendsto _ _ (𝓝 (T u 0)))
      simp only [hn]
      exact (continuous_snd.norm.tendsto' (u, (0 : ℂ)) 0 norm_zero)
    · have h0 : ContinuousAt (fun p : I × ℂ => (p.2.arg : Real.Angle)) (u, z) :=
        ContinuousAt.comp (g := fun z : ℂ => (z.arg : Real.Angle))
          (Complex.continuousAt_arg_coe_angle hz) continuousAt_snd
      have h1 : ContinuousAt (fun p : I × ℂ => D p.2.arg) (u, z) := hD.continuousAt.comp h0
      have h2 : Continuous fun p : I × ℂ => (p.1 : ℝ) * l ‖p.2‖ := by fun_prop
      exact continuousAt_snd.mul (Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp (h2.continuousAt.mul h1)).mul
          continuousAt_const))
  have hb (u : I) : Function.Bijective (T u) := by
    have hχ (ρ : ℝ) : ∃ χ : ℝ ≃o ℝ, (∀ x, χ x = x + u * l ρ * (ψ x - x)) ∧
        ∀ x (n : ℤ), χ (x + n * (2 * π)) = χ x + n * (2 * π) := by
      obtain ⟨hc0, hc1⟩ : u * l ρ ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg u.2.1 (hl ρ).1, mul_le_one₀ u.2.2 (hl ρ).1 (hl ρ).2⟩
      set c := u * l ρ
      have hF : StrictMono fun x => x + c * (ψ x - x) := fun x y hxy => by
        have h1 := ψ.strictMono hxy
        rcases hc0.eq_or_lt with h | h
        · simpa only [← h, zero_mul, add_zero]
        · nlinarith [mul_pos h (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 hc1) (sub_pos.2 hxy).le]
      have hF' (x : ℝ) (n : ℤ) : (x + n * (2 * π)) + c * (ψ (x + n * (2 * π)) - (x + n * (2 * π))) =
          x + c * (ψ x - x) + n * (2 * π) := by
        have : ψ (x + n * (2 * π)) - (x + n * (2 * π)) = ψ x - x := hp.int_mul n x
        rw [this]
        ring
      have hs : Function.Surjective fun x => x + c * (ψ x - x) := fun y => by
        obtain ⟨n, hn⟩ := exists_nat_ge (|y - c * ψ 0| / (2 * π))
        rw [div_le_iff₀ two_pi_pos] at hn
        have h1 := hF' 0 n
        have h2 := hF' 0 (-n)
        push_cast at h1 h2
        refine mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨0 + -n * (2 * π), ?_⟩
          ⟨0 + n * (2 * π), ?_⟩
        · rw [h2]
          linarith [neg_abs_le (y - c * ψ 0)]
        · rw [h1]
          linarith [le_abs_self (y - c * ψ 0)]
      exact ⟨hF.orderIsoOfSurjective _ hs, fun _ => rfl, hF'⟩
    constructor
    · intro z w h
      have h1 : ‖z‖ = ‖w‖ := by rw [← hn u z, h, hn]
      obtain ⟨χ, hχ, hχ'⟩ := hχ ‖z‖
      rcases eq_or_ne z 0 with rfl | hz
      · rw [norm_zero, eq_comm, norm_eq_zero] at h1
        exact h1.symm
      rw [← Complex.norm_mul_exp_arg_mul_I z, ← Complex.norm_mul_exp_arg_mul_I w, ← h1] at h ⊢
      rw [hT u _ _ (norm_nonneg z), hT u _ _ (norm_nonneg z), ← hχ, ← hχ] at h
      have h2 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)) h
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
      have h3 : χ z.arg = χ w.arg + n * (2 * π) := by
        have := congrArg Complex.im hn
        simpa using this
      rw [← hχ', χ.apply_eq_iff_eq] at h3
      rw [h3]
      congr 1
      exact Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by push_cast; ring⟩
    · intro w
      obtain ⟨χ, hχ, -⟩ := hχ ‖w‖
      refine ⟨‖w‖ * Complex.exp (χ.symm w.arg * Complex.I), ?_⟩
      rw [hT u _ _ (norm_nonneg w), ← hχ, χ.apply_symm_apply, Complex.norm_mul_exp_arg_mul_I]
  have hcu (u : I) : Continuous (T u) := hc.comp (Continuous.prodMk_right u)
  have hpr (u : I) : IsProperMap (T u) := isProperMap_iff_tendsto_cocompact.2 ⟨hcu u, by
    rw [← cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
    exact (tendsto_comap (f := norm)).congr fun z => (hn u z).symm⟩
  refine ⟨fun u => (Equiv.ofBijective _ (hb u)).toHomeomorphOfContinuousClosed (hcu u)
    (hpr u).isClosedMap, hc, Homeomorph.ext fun z => ?_, hT⟩
  show T 0 z = z
  simp [T]

/-- Finitely many angles, continued by full turns `a`, are carried to as many others in the same
order by an increasing map of the line that commutes with full turns. -/
theorem exists_orderIso_of_angles {t s : ℤ → ℝ} (ht : StrictMono t) (hs : StrictMono s) {k : ℕ}
    (hk : 0 < k) {a : ℝ} (hta : ∀ m, t (m + k) = t m + a) (hsa : ∀ m, s (m + k) = s m + a) :
    ∃ ψ : ℝ ≃o ℝ, (∀ m, ψ (t m) = s m) ∧ ∀ x, ψ (x + a) = ψ x + a := by
  obtain ⟨τ, hτ, hτa⟩ := exists_orderIso_of_int ht hk hta
  obtain ⟨τ', hτ', hτa'⟩ := exists_orderIso_of_int hs hk hsa
  refine ⟨τ.symm.trans τ', fun m => ?_, fun x => ?_⟩
  · rw [OrderIso.trans_apply, ← hτ, τ.symm_apply_apply, hτ']
  · have : τ.symm (x + a) = τ.symm x + k := by
      rw [τ.symm_apply_eq, hτa, τ.apply_symm_apply]
    rw [OrderIso.trans_apply, this, hτa', OrderIso.trans_apply]

/-- **Turns of discs.**  For each of finitely many disjoint discs let an increasing map of angles be
given that commutes with full turns.  An isotopy of the plane that moves only points inside the
discs turns every radius to its new angle near the centre, less and less farther out. -/
theorem exists_disc_turns {P : Type*} [Finite P] {c : P → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hd : Pairwise fun q q' => Disjoint (closedBall (c q) ε) (closedBall (c q') ε))
    {ψ : P → ℝ ≃o ℝ} (hψ : ∀ q x, ψ q (x + 2 * π) = ψ q x + 2 * π) :
    ∃ H : I → ℂ ≃ₜ ℂ, Continuous (fun p : I × ℂ => H p.1 p.2) ∧ H 0 = 1 ∧
      (∀ u z, (∀ q, z ∉ ball (c q) ε) → H u z = z) ∧
        ∀ (u : I) (q : P) (x : ℝ), ∀ ρ ∈ Icc (0 : ℝ) 1,
          H u (c q + ε * (ρ * Complex.exp (x * Complex.I))) = c q + ε * (ρ * Complex.exp
            ((x + u * min 1 (2 - 2 * ρ) * (ψ q x - x) : ℝ) * Complex.I)) := by
  classical
  have := Fintype.ofFinite P
  have key (F : Finset P) : ∃ H : I → ℂ ≃ₜ ℂ, Continuous (fun p : I × ℂ => H p.1 p.2) ∧ H 0 = 1 ∧
      (∀ u z, (∀ q ∈ F, z ∉ ball (c q) ε) → H u z = z) ∧
        ∀ (u : I), ∀ q ∈ F, ∀ (x : ℝ), ∀ ρ ∈ Icc (0 : ℝ) 1,
          H u (c q + ε * (ρ * Complex.exp (x * Complex.I))) = c q + ε * (ρ * Complex.exp
            ((x + u * min 1 (2 - 2 * ρ) * (ψ q x - x) : ℝ) * Complex.I)) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, continuous_snd, rfl, fun _ _ _ => rfl, by simp⟩
    | insert a F haF ih =>
      obtain ⟨H, hH, hH0, hHf, hHt⟩ := ih
      obtain ⟨G, hG, hG0, hGt⟩ := exists_isotopy_of_orderIso (ψ a) (hψ a)
      let A : ℂ ≃ₜ ℂ := affineHomeomorph (ε : ℂ) (c a) (Complex.ofReal_ne_zero.2 hε.ne')
      have hA (z : ℂ) : A z = c a + ε * z := add_comm _ _
      have hfix (u : I) {z : ℂ} (hz : z ∉ ball (c a) ε) : A (G u (A.symm z)) = z := by
        obtain ⟨w, rfl⟩ := A.surjective z
        have hw : 1 ≤ ‖w‖ := by
          rw [hA, mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hε.le, not_lt] at hz
          exact (le_mul_iff_one_le_right hε).1 hz
        have := hGt u ‖w‖ w.arg (norm_nonneg w)
        rw [Complex.norm_mul_exp_arg_mul_I, max_eq_left (min_le_of_right_le (by linarith)),
          mul_zero, zero_mul, add_zero, Complex.norm_mul_exp_arg_mul_I] at this
        rw [A.symm_apply_apply, this]
      have hmem (q : P) (x : ℝ) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
          c q + ε * (ρ * Complex.exp (x * Complex.I)) ∈ closedBall (c q) ε := by
        rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, norm_mul,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hε.le, Real.norm_of_nonneg hρ.1, mul_one]
        exact mul_le_of_le_one_right hε.le hρ.2
      refine ⟨fun u => (H u).trans (A.symm.trans ((G u).trans A)), ?_, ?_, fun u z hz => ?_,
        fun u q hq x ρ hρ => ?_⟩
      · exact A.continuous.comp (hG.comp (continuous_fst.prodMk (A.symm.continuous.comp hH)))
      · ext z
        simp [hH0, hG0]
      · rw [Homeomorph.trans_apply, hHf u z fun q hq => hz q (Finset.mem_insert_of_mem hq)]
        exact hfix u (hz a (Finset.mem_insert_self a F))
      · rw [Homeomorph.trans_apply]
        rcases Finset.mem_insert.1 hq with rfl | hq
        · rw [hHf u _ fun q' hq' h => disjoint_left.1 (hd (ne_of_mem_of_not_mem hq' haF))
            (ball_subset_closedBall h) (hmem q _ hρ)]
          rw [← hA, ← hA]
          show A (G u (A.symm (A _))) = _
          rw [A.symm_apply_apply, hGt u ρ _ hρ.1,
            max_eq_right (le_min zero_le_one (by linarith [hρ.2]))]
        · rw [hHt u q hq x ρ hρ]
          exact hfix u fun h => disjoint_left.1 (hd (ne_of_mem_of_not_mem hq haF)) (hmem q _ hρ)
            (ball_subset_closedBall h)
  simpa using key Finset.univ

end Planar
