/-
The crossings of the winding curve in the band and the turns of a lift there.
-/
import Canon.Lemmas.FloerAnalysis.SURG.WindingLift

/-!
# Crossings of the winding curve in the band

A family that meets the band in radii has periodic sets of levels.  If the longitude's radius is
none of them, the crossings of the winding curve inside the band are the angles of the levels
`q - 2 π k`, where `q` is a level in the period left of `s₀` and `k ≤ a + b`.  A lift of a map
to the circle that is `1` on the family makes `C + ℓ q - k` turns there, for the turns `ℓ q` of
the lift along the core and a number `C` that does not depend on `a` and `b`.

## Main definitions

* `FloerAnalysis.Surgery.turns`: the number of turns, rounded, of a real function at an angle.
* `FloerAnalysis.Surgery.coreLevel`: the angle of a point of the core in the period left of `s₀`.
* `FloerAnalysis.Surgery.bandAngle`: the angle at which the winding curve meets a level.

## Main results

* `FloerAnalysis.Surgery.IsBandRadius.windingCurve_mem_iff_levels`: the crossings.
* `FloerAnalysis.Surgery.IsBandRadius.exists_turns_bandAngle`: the turns of the lift there.
* `FloerAnalysis.Surgery.IsBandRadius.windingLift_outside`: the lift outside the band.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter
open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FloerAnalysis.Surgery

/-- The number of turns of `H` at `θ`, rounded. -/
def turns (H : ℝ → ℝ) (θ : ℝ) : ℤ :=
  round (H θ / (2 * π))

/-- A whole number of turns is that number. -/
theorem turns_eq {H : ℝ → ℝ} {θ : ℝ} {k : ℤ} (h : H θ = k * (2 * π)) : turns H θ = k := by
  rw [turns, h, mul_div_assoc, div_self (by positivity), mul_one, round_intCast]

/-- The angle of the point `u` of the core that lies in the period left of `s₀`. -/
def coreLevel (s₀ : ℝ) (u : Circle) : ℝ :=
  toIcoMod Real.two_pi_pos (s₀ - 2 * π) (Complex.arg u)

/-- It lies in that period. -/
theorem coreLevel_mem (s₀ : ℝ) (u : Circle) : coreLevel s₀ u ∈ Ico (s₀ - 2 * π) s₀ := by
  simpa [coreLevel] using toIcoMod_mem_Ico Real.two_pi_pos (s₀ - 2 * π) (Complex.arg u)

/-- It is an angle of the point. -/
theorem exp_coreLevel (s₀ : ℝ) (u : Circle) : Circle.exp (coreLevel s₀ u) = u := by
  conv_rhs => rw [← Circle.exp_arg u]
  refine Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos (s₀ - 2 * π) (Complex.arg u), ?_⟩
  have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (s₀ - 2 * π) (Complex.arg u)
  rw [zsmul_eq_mul] at this
  rw [coreLevel, Int.cast_neg]
  linarith

/-- An angle in that period is the level of its point. -/
theorem coreLevel_exp {s₀ q : ℝ} (hq : q ∈ Ico (s₀ - 2 * π) s₀) :
    coreLevel s₀ (Circle.exp q) = q := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (exp_coreLevel s₀ (Circle.exp q))
  have h := coreLevel_mem s₀ (Circle.exp q)
  have hπ := Real.two_pi_pos
  have h1 : (m : ℝ) < 1 := by nlinarith [hq.1, h.2]
  have h2 : (-1 : ℝ) < m := by nlinarith [hq.2, h.1]
  have : m = 0 := by
    have : m < 1 := by exact_mod_cast h1
    have : (-1 : ℤ) < m := by exact_mod_cast h2
    omega
  simpa [this] using hm

/-- The angle in `(-δ, δ)` at which the winding curve meets the level `s`, and `0` if there is
none. -/
def bandAngle (δ ε : ℝ) (a b : ℕ) (s₀ s : ℝ) : ℝ :=
  open scoped Classical in
  if h : ∃ θ, θ ∈ Ioo (-δ) δ ∧ s₀ + windingShift δ ε a b θ = s then h.choose else 0

variable {δ ε : ℝ} {a b : ℕ} {s₀ : ℝ}

/-- The angle of a level between the two ends of the shift. -/
theorem IsMiddle.bandAngle_spec (h : IsMiddle δ ε) {s : ℝ}
    (hs : s ∈ Ioo (s₀ - 2 * π * (a + b + 1)) s₀) :
    bandAngle δ ε a b s₀ s ∈ Ioo (-δ) δ ∧
      s₀ + windingShift δ ε a b (bandAngle δ ε a b s₀ s) = s := by
  have he := (existsUnique_crossing_windingCurve h a b s₀ hs).exists
  rw [bandAngle, dif_pos he]
  exact he.choose_spec

/-- It is the only one. -/
theorem IsMiddle.bandAngle_eq (h : IsMiddle δ ε) {θ : ℝ} (hθ : θ ∈ Ioo (-δ) δ) :
    bandAngle δ ε a b s₀ (s₀ + windingShift δ ε a b θ) = θ := by
  have hs : s₀ + windingShift δ ε a b θ ∈ Ioo (s₀ - 2 * π * (a + b + 1)) s₀ := by
    have := h.windingShift_mem a b hθ
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  exact (existsUnique_crossing_windingCurve h a b s₀ hs).unique (h.bandAngle_spec hs) ⟨hθ, rfl⟩

/-- The levels of the crossings in the band lie between the two ends of the shift. -/
theorem level_mem_Ioo {q : ℝ} (hq : q ∈ Ioo (s₀ - 2 * π) s₀) {k : ℕ} (hk : k ≤ a + b) :
    q - 2 * π * k ∈ Ioo (s₀ - 2 * π * (a + b + 1)) s₀ := by
  have hπ := Real.pi_pos
  have hk' : (k : ℝ) ≤ a + b := by exact_mod_cast hk
  constructor <;> nlinarith [hq.1, hq.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The level and the number of full periods of a crossing in the band are unique. -/
theorem eq_of_level_eq {q q' : ℝ} (hq : q ∈ Ico (s₀ - 2 * π) s₀)
    (hq' : q' ∈ Ico (s₀ - 2 * π) s₀) {k k' : ℕ} (h : q - 2 * π * k = q' - 2 * π * k') :
    q = q' ∧ k = k' := by
  have hπ := Real.pi_pos
  have h1 : ((k : ℤ) - k' : ℝ) < 1 := by push_cast; nlinarith [hq.2, hq'.1]
  have h2 : (-1 : ℝ) < ((k : ℤ) - k' : ℝ) := by push_cast; nlinarith [hq.1, hq'.2]
  have : (k : ℤ) = k' := by
    have : (k : ℤ) - k' < 1 := by exact_mod_cast h1
    have : (-1 : ℤ) < (k : ℤ) - k' := by exact_mod_cast h2
    omega
  obtain rfl : k = k' := by exact_mod_cast this
  exact ⟨by linarith, rfl⟩

variable {S : Type*} [TopologicalSpace S] {ι : Type*} [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
  {α : ι → Circle → S} {L : ι → Set ℝ}

/-- The levels of a radial family are periodic. -/
theorem IsRadialFamily.add_int_mul_mem_iff (hα : IsRadialFamily G α L) (hG : IsBand G) (i : ι)
    (x : ℝ) (k : ℤ) : x + k * (2 * π) ∈ L i ↔ x ∈ L i := by
  rw [← hα.mem_iff i (x + k * (2 * π), 0) (by simp), ← hα.mem_iff i (x, 0) (by simp),
    hG.periodic_int]

/-- A level that is no radius of the longitude lies inside the period left of `s₀`. -/
theorem IsRadialFamily.mem_Ioo (hα : IsRadialFamily G α L) (hG : IsBand G) {i : ι}
    (hs₀ : s₀ ∉ L i) {q : ℝ} (hqL : q ∈ L i) (hq : q ∈ Ico (s₀ - 2 * π) s₀) :
    q ∈ Ioo (s₀ - 2 * π) s₀ := by
  refine ⟨hq.1.lt_of_ne fun he => hs₀ ?_, hq.2⟩
  rw [← hα.add_int_mul_mem_iff hG i s₀ (-1)]
  convert hqL using 1
  rw [← he]
  push_cast
  ring

/-- Every level between the two ends of the shift is a level of the period left of `s₀`, less
full periods. -/
theorem IsRadialFamily.exists_level (hα : IsRadialFamily G α L) (hG : IsBand G) {i : ι}
    (hs₀ : s₀ ∉ L i) {s : ℝ} (hs : s ∈ Ioo (s₀ - 2 * π * (a + b + 1)) s₀) (hsL : s ∈ L i) :
    ∃ (q : ℝ) (k : ℕ), q ∈ L i ∧ q ∈ Ioo (s₀ - 2 * π) s₀ ∧ k ≤ a + b ∧ s = q - 2 * π * k := by
  have hπ := Real.two_pi_pos
  set m := ⌈(s₀ - s) / (2 * π)⌉ - 1 with hm
  have hmlo : (m : ℝ) < (s₀ - s) / (2 * π) := by
    have := Int.ceil_lt_add_one ((s₀ - s) / (2 * π))
    rw [hm]
    push_cast
    linarith
  have hmhi : (s₀ - s) / (2 * π) ≤ m + 1 := by
    rw [hm]
    push_cast
    linarith [Int.le_ceil ((s₀ - s) / (2 * π))]
  have hm0 : 0 ≤ m := by
    have : (0 : ℝ) < (s₀ - s) / (2 * π) := div_pos (by linarith [hs.2]) hπ
    have := Int.ceil_pos.2 this
    omega
  have hmle : m ≤ a + b := by
    have h1 : (m : ℝ) < a + b + 1 :=
      hmlo.trans ((div_lt_iff₀ hπ).2 (by linarith [hs.1]))
    have : m < (a : ℤ) + b + 1 := by exact_mod_cast h1
    omega
  rw [lt_div_iff₀ hπ] at hmlo
  rw [div_le_iff₀ hπ] at hmhi
  have hqL : s + m * (2 * π) ∈ L i := (hα.add_int_mul_mem_iff hG i s m).2 hsL
  have hcast : ((m.toNat : ℕ) : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg hm0
  refine ⟨s + m * (2 * π), m.toNat, hqL, hα.mem_Ioo hG hs₀ hqL ⟨by nlinarith, by linarith⟩,
    by omega, ?_⟩
  rw [hcast]
  ring

namespace IsBandRadius

variable {c : Circle → S} (hc : IsBandRadius G c s₀) (hG : IsBand G)

include hc hG

/-- **The crossings of the winding curve.**  Inside the band there is one for every level of a
period and every full turn, outside they are those of the longitude. -/
theorem windingCurve_mem_iff_levels (h : IsMiddle δ ε) (hδ : δ < 1) (hα : IsRadialFamily G α L)
    {i : ι} (hs₀ : s₀ ∉ L i) (u : Circle) :
    windingCurve G c δ ε a b u ∈ range (α i) ↔
      (∃ (q : ℝ) (k : ℕ), q ∈ L i ∧ q ∈ Ioo (s₀ - 2 * π) s₀ ∧ k ≤ a + b ∧
        u = Circle.exp (bandAngle δ ε a b s₀ (q - 2 * π * k))) ∨
      (∀ θ : ℝ, |θ| < δ → u ≠ Circle.exp θ) ∧ c u ∈ range (α i) := by
  rw [hc.windingCurve_mem_iff hG a b h hδ hα i u]
  refine or_congr_left ⟨?_, ?_⟩
  · rintro ⟨θ, hθ, rfl, hL⟩
    have hw := h.windingShift_mem a b (abs_lt.1 hθ)
    obtain ⟨q, k, hqL, hq, hk, e⟩ := hα.exists_level hG hs₀ (a := a) (b := b)
      ⟨by linarith [hw.1], by linarith [hw.2]⟩ hL
    exact ⟨q, k, hqL, hq, hk, by rw [← e, h.bandAngle_eq (abs_lt.1 hθ)]⟩
  · rintro ⟨q, k, hqL, hq, hk, rfl⟩
    obtain ⟨hθ, hs⟩ := h.bandAngle_spec (level_mem_Ioo (a := a) (b := b) hq hk)
    refine ⟨_, abs_lt.2 hθ, rfl, ?_⟩
    rw [hs, show q - 2 * π * k = q + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring]
    exact (hα.add_int_mul_mem_iff hG i q _).2 hqL

/-- **The turns at the crossings in the band**: those on the core at the level, less the number
of full periods, plus a number that is the same for all `a` and `b`. -/
theorem exists_turns_bandAngle (h : IsMiddle δ ε) (hδ : δ < 1) (hα : IsRadialFamily G α L)
    {f : C(S, Circle)} (hfα : ∀ i u, f (α i u) = 1) {Hm H₀ : ℝ → ℝ} (hHm : Continuous Hm)
    (hHmG : ∀ s, Circle.exp (Hm s) = f (G (s, 0))) (hHm1 : ∀ s, Hm (s + 2 * π) = Hm s + 2 * π)
    (hH₀ : IsCircleLift f c H₀) :
    ∃ C : ℤ, ∀ (a b : ℕ) {H : ℝ → ℝ}, IsCircleLift f (windingCurve G c δ ε a b) H →
      H (-δ) = H₀ (-δ) → ∀ {i : ι} {q : ℝ} {k : ℕ}, q ∈ L i → q ∈ Ioo (s₀ - 2 * π) s₀ →
        k ≤ a + b →
        H (bandAngle δ ε a b s₀ (q - 2 * π * k)) = (C + turns Hm q - k : ℤ) * (2 * π) := by
  obtain ⟨M, hM, hMG, hM0, hM2⟩ := exists_bandLift f hG.contMDiff.continuous hG.periodic hHm
    hHmG (n := 1) (by simpa using hHm1)
  refine ⟨round ((H₀ (-δ) - M (s₀, -δ)) / (2 * π)), fun a b H hH h0 i q k hqL hq hk => ?_⟩
  obtain ⟨hθ, hs⟩ := h.bandAngle_spec (level_mem_Ioo (a := a) (b := b) hq hk)
  set θ := bandAngle δ ε a b s₀ (q - 2 * π * k)
  have hθ1 : |θ| < 1 := (abs_lt.2 hθ).trans hδ
  have hL : q - 2 * π * k ∈ L i := by
    rw [show q - 2 * π * k = q + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; ring]
    exact (hα.add_int_mul_mem_iff hG i q _).2 hqL
  have hone : ∀ t, |t| < 1 → f (G (q - 2 * π * k, t)) = 1 := fun t ht => by
    obtain ⟨u, hu⟩ := (hα.mem_iff i (q - 2 * π * k, t) ht).2 hL
    rw [← hu, hfα]
  have hper : Periodic (fun u => Hm u - u) (2 * π) := fun u => by simp only [hHm1]; ring
  have hHmq : Hm (q - 2 * π * k) = Hm q - k * (2 * π) := by
    have e := hper.sub_nat_mul_eq (x := q) k
    rw [mul_comm (k : ℝ)] at e
    linarith
  have hbd := (hc.exists_windingLift hG a b h hδ hM hMG (fun s t => by simpa using hM2 s t) hH₀
    hH h0).1 θ hθ1
  rw [hs, bandLift_eq_core hM hMG hone hθ1, hM0, hHmq] at hbd
  -- both sides are whole numbers of turns
  obtain ⟨m, hm⟩ := hH.exists_eq_int_mul (θ := θ) (by
    rw [hc.windingCurve_exp hG a b hθ1, hs]; exact hone θ hθ1)
  obtain ⟨m', hm'⟩ := Circle.exp_eq_one.1 ((hHmG (q - 2 * π * k)).trans (hone 0 (by simp)))
  have hC : H₀ (-δ) - M (s₀, -δ) = ((m - m' : ℤ) : ℝ) * (2 * π) := by
    push_cast
    linarith
  have hq' : Hm q = ((m' + k : ℤ) : ℝ) * (2 * π) := by push_cast; linarith
  rw [turns_eq hq', hC, mul_div_assoc, div_self (by positivity), mul_one, round_intCast, hm]
  congr 2
  ring_nf

/-- Outside the band the lift is that along the longitude less `a + b + 1` turns, and its degree
is less by as much. -/
theorem windingLift_outside (h : IsMiddle δ ε) (hδ : δ < 1) {f : C(S, Circle)} {Hm H₀ H : ℝ → ℝ}
    (hHm : Continuous Hm) (hHmG : ∀ s, Circle.exp (Hm s) = f (G (s, 0)))
    (hHm1 : ∀ s, Hm (s + 2 * π) = Hm s + 2 * π) (hH₀ : IsCircleLift f c H₀)
    (hH : IsCircleLift f (windingCurve G c δ ε a b) H) (h0 : H (-δ) = H₀ (-δ)) {n : ℤ}
    (hn : ∀ θ, H₀ (θ + 2 * π) = H₀ θ + n * (2 * π)) :
    (∀ θ ∈ Icc δ (2 * π - δ), H θ = H₀ θ - 2 * π * (a + b + 1)) ∧
      ∀ θ, H (θ + 2 * π) = H θ + (n - (a + b + 1 : ℤ) : ℤ) * (2 * π) := by
  obtain ⟨M, hM, hMG, -, hM2⟩ := exists_bandLift f hG.contMDiff.continuous hG.periodic hHm
    hHmG (n := 1) (by simpa using hHm1)
  obtain ⟨-, hout, hdeg⟩ :=
    hc.exists_windingLift hG a b h hδ hM hMG (fun s t => by simpa using hM2 s t) hH₀ hH h0
  exact ⟨hout, hdeg n hn⟩

end IsBandRadius

end FloerAnalysis.Surgery
