/-
Functions of the parameters of a band which turn about two of its points.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Basic
import Canon.Lemmas.FloerAnalysis.SpinClass.Bands

/-!
# Turns about points of a band

On the band with parameters `(δ, θ)`, `|δ| ≤ ε`, the phase `o (δ / ε) (θ - θₐ)`, with the
difference of angles reduced, turns oppositely along the two edges and jumps only along the angle
of the point `θₐ`.  Half the difference of two such phases is, up to a linear phase, the real
function `bandTurn`: it vanishes on the edges and jumps across the middle of the band by the
passages from one point to the other.

## Main definitions

* `FloerAnalysis.SpinClass.pointPhase`, `FloerAnalysis.SpinClass.bandTurn`.

## Main results

* `FloerAnalysis.SpinClass.exists_int_pointPhase`: their relation.
* `FloerAnalysis.SpinClass.exists_log_of_sq_eq`: a logarithm of a root of an exponential.
-/

open scoped Topology Real
open Set Filter Function

noncomputable section

namespace FloerAnalysis.SpinClass

/-- The step across the middle of a band, zero on its edges. -/
def bandStep (ε δ : ℝ) : ℝ := if 0 < δ then (δ / ε - 1) / 2 else (δ / ε + 1) / 2

/-- The turning function of two points of a band. -/
def bandTurn (o : ℤ) (ε θp θq : ℝ) (p : ℝ × ℝ) : ℝ :=
  -((o : ℝ) * (crossCount p.2 θp θq : ℝ) * bandStep ε p.1)

/-- The angle from `a`, reduced to one turn. -/
def reducedAngle (a θ : ℝ) : ℝ := θ - a - 2 * π * ⌊(θ - a) / (2 * π)⌋

/-- The phase of one point of a band. -/
def pointPhase (o : ℤ) (ε a : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (((-((o : ℝ) * (p.1 / ε) * reducedAngle a p.2) : ℝ) : ℂ) * Complex.I)

/-- The angle `θ` is that of `a`. -/
def IsAngle (a θ : ℝ) : Prop := ∃ n : ℤ, θ = a + n * (2 * π)

theorem not_isInt_of_not_isAngle {a θ : ℝ} (h : ¬IsAngle a θ) (n : ℤ) :
    (θ - a) / (2 * π) ≠ n := fun e => h ⟨n, by
  rw [div_eq_iff (by positivity)] at e
  linarith⟩

theorem crossCount_periodic (a b : ℝ) : Periodic (fun θ => crossCount θ a b) (2 * π) := fun θ => by
  have h : ∀ s, (s - (θ + 2 * π)) / (2 * π) = (s - θ) / (2 * π) - 1 := fun s => by
    field_simp
    ring
  simp only [crossCount, h, Int.floor_sub_one]
  ring

/-- The passages between two angles are bounded. -/
theorem abs_crossCount_le (θ a b : ℝ) :
    |(crossCount θ a b : ℝ)| ≤ |b - a| / (2 * π) + 2 := by
  have h1 := Int.floor_le ((b - θ) / (2 * π))
  have h2 := Int.lt_floor_add_one ((b - θ) / (2 * π))
  have h3 := Int.floor_le ((a - θ) / (2 * π))
  have h4 := Int.lt_floor_add_one ((a - θ) / (2 * π))
  have e : (b - θ) / (2 * π) - (a - θ) / (2 * π) = (b - a) / (2 * π) := by ring
  have hu : (b - a) / (2 * π) ≤ |b - a| / (2 * π) :=
    div_le_div_of_nonneg_right (le_abs_self _) Real.two_pi_pos.le
  have hl : -(|b - a| / (2 * π)) ≤ (b - a) / (2 * π) := by
    rw [← neg_div]
    exact div_le_div_of_nonneg_right (neg_abs_le _) Real.two_pi_pos.le
  rw [crossCount, abs_le]
  push_cast
  constructor <;> linarith

theorem periodic_bandTurn (o : ℤ) (ε a b δ : ℝ) :
    Periodic (fun θ => bandTurn o ε a b (δ, θ)) (2 * π) := fun θ => by
  simp only [bandTurn, crossCount_periodic a b θ]

theorem periodic_reducedAngle (a : ℝ) : Periodic (reducedAngle a) (2 * π) := fun θ => by
  have h : (θ + 2 * π - a) / (2 * π) = (θ - a) / (2 * π) + 1 := by field_simp; ring
  simp only [reducedAngle, h, Int.floor_add_one]
  push_cast
  ring

theorem periodic_pointPhase (o : ℤ) (ε a δ : ℝ) :
    Periodic (fun θ => pointPhase o ε a (δ, θ)) (2 * π) := fun θ => by
  simp only [pointPhase, periodic_reducedAngle a θ]

theorem bandStep_edge {ε δ : ℝ} (hε : 0 < ε) (h : |δ| = ε) : bandStep ε δ = 0 := by
  rcases abs_choice δ with e | e
  · rw [h] at e
    subst e
    simp [bandStep, hε, hε.ne']
  · rw [h] at e
    obtain rfl : δ = -ε := by linarith
    simp [bandStep, hε.not_gt, hε.ne']

theorem bandTurn_edge (o : ℤ) {ε δ : ℝ} (a b θ : ℝ) (hε : 0 < ε) (h : |δ| = ε) :
    bandTurn o ε a b (δ, θ) = 0 := by
  simp [bandTurn, bandStep_edge hε h]

/-- On an edge the phase is that of the angle itself. -/
theorem pointPhase_edge (o : ℤ) {ε δ : ℝ} (a θ : ℝ) (hε : 0 < ε) (h : |δ| = ε) :
    pointPhase o ε a (δ, θ) =
      Complex.exp (((-((o : ℝ) * (δ / ε) * (θ - a)) : ℝ) : ℂ) * Complex.I) := by
  obtain ⟨s, hs⟩ : ∃ s : ℤ, δ / ε = s := by
    rcases abs_choice δ with e | e <;> rw [h] at e
    · exact ⟨1, by rw [← e, div_self hε.ne']; simp⟩
    · exact ⟨-1, by rw [show δ = -ε by linarith, neg_div, div_self hε.ne']; simp⟩
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨o * s * ⌊(θ - a) / (2 * π)⌋, ?_⟩
  simp only [reducedAngle, hs]
  push_cast
  ring

/-- Near an angle which is not that of the point the whole turns are constant. -/
theorem eventually_floor_eq {a θ : ℝ} (h : ¬IsAngle a θ) :
    ∀ᶠ t in 𝓝 θ, ⌊(t - a) / (2 * π)⌋ = ⌊(θ - a) / (2 * π)⌋ ∧
      ⌊(a - t) / (2 * π)⌋ = -⌊(t - a) / (2 * π)⌋ - 1 := by
  set x := (θ - a) / (2 * π) with hx
  have h1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le _) (not_isInt_of_not_isAngle h _).symm
  have hc : Continuous fun t : ℝ => (t - a) / (2 * π) := by fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds h1 (Int.lt_floor_add_one _))] with t ht
  obtain ⟨hl, hr⟩ := ht
  have e : ⌊(t - a) / (2 * π)⌋ = ⌊x⌋ := Int.floor_eq_iff.2 ⟨hl.le, hr⟩
  refine ⟨e, ?_⟩
  rw [e, Int.floor_eq_iff, show (a - t) / (2 * π) = -((t - a) / (2 * π)) by ring]
  push_cast
  constructor <;> linarith

/-- The passages, off the two points. -/
theorem crossCount_eq_floor {a b θ : ℝ} (ha : ¬IsAngle a θ) (hb : ¬IsAngle b θ) :
    crossCount θ a b = ⌊(θ - a) / (2 * π)⌋ - ⌊(θ - b) / (2 * π)⌋ := by
  rw [crossCount, ((eventually_floor_eq ha).self_of_nhds).2,
    ((eventually_floor_eq hb).self_of_nhds).2]
  ring

theorem eventually_crossCount_eq {a b θ : ℝ} (ha : ¬IsAngle a θ) (hb : ¬IsAngle b θ) :
    ∀ᶠ t in 𝓝 θ, crossCount t a b = crossCount θ a b := by
  filter_upwards [eventually_floor_eq ha, eventually_floor_eq hb] with t h1 h2
  have h1' := (eventually_floor_eq ha).self_of_nhds
  have h2' := (eventually_floor_eq hb).self_of_nhds
  simp only [crossCount, h1.2, h2.2, h1'.2, h2'.2, h1.1, h2.1]

theorem continuousAt_pointPhase (o : ℤ) (ε : ℝ) {a : ℝ} {p : ℝ × ℝ} (h : ¬IsAngle a p.2) :
    ContinuousAt (pointPhase o ε a) p := by
  refine ContinuousAt.congr (f := fun q : ℝ × ℝ => Complex.exp
    (((-((o : ℝ) * (q.1 / ε) * (q.2 - a - 2 * π * ⌊(p.2 - a) / (2 * π)⌋)) : ℝ) : ℂ) *
      Complex.I)) (by fun_prop) ?_
  filter_upwards [continuous_snd.continuousAt.eventually (eventually_floor_eq h)] with q hq
  simp only [pointPhase, reducedAngle, hq.1]

/-- The exponential of the turning function is continuous off the angles of the points. -/
theorem continuousAt_exp_bandTurn (o : ℤ) (ε : ℝ) {a b : ℝ} {p : ℝ × ℝ} (ha : ¬IsAngle a p.2)
    (hb : ¬IsAngle b p.2) :
    ContinuousAt (fun q => Complex.exp (2 * π * Complex.I * bandTurn o ε a b q)) p := by
  refine ContinuousAt.congr (f := fun q : ℝ × ℝ => Complex.exp (2 * π * Complex.I *
    ((-((o : ℝ) * (crossCount p.2 a b : ℝ) * ((q.1 / ε + 1) / 2)) : ℝ) : ℂ))) (by fun_prop) ?_
  filter_upwards [continuous_snd.continuousAt.eventually (eventually_crossCount_eq ha hb)]
    with q hq
  refine Complex.exp_eq_exp_iff_exists_int.2
    ⟨if 0 < q.1 then -(o * crossCount p.2 a b) else 0, ?_⟩
  simp only [bandTurn, bandStep, hq]
  split_ifs <;> push_cast <;> ring

/-- Off the middle the turning function is continuous too. -/
theorem continuousAt_bandTurn (o : ℤ) (ε : ℝ) {a b : ℝ} {p : ℝ × ℝ} (ha : ¬IsAngle a p.2)
    (hb : ¬IsAngle b p.2) (h0 : p.1 ≠ 0) : ContinuousAt (bandTurn o ε a b) p := by
  have hs : ContinuousAt (fun q : ℝ × ℝ => bandStep ε q.1) p := by
    rcases lt_or_gt_of_ne h0 with h | h
    · refine ContinuousAt.congr (f := fun q : ℝ × ℝ => (q.1 / ε + 1) / 2) (by fun_prop) ?_
      filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h)] with q hq
      simp [bandStep, hq.not_gt]
    · refine ContinuousAt.congr (f := fun q : ℝ × ℝ => (q.1 / ε - 1) / 2) (by fun_prop) ?_
      filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with q hq
      simp [bandStep, hq]
  refine ContinuousAt.congr (f := fun q => -((o : ℝ) * (crossCount p.2 a b : ℝ) * bandStep ε q.1))
    ((continuousAt_const.mul hs).neg) ?_
  filter_upwards [continuous_snd.continuousAt.eventually (eventually_crossCount_eq ha hb)]
    with q hq
  simp only [bandTurn, hq]

/-- **Two phases and the turning function.** -/
theorem exists_int_pointPhase (o : ℤ) {ε a b : ℝ} (hε : 0 < ε) {p : ℝ × ℝ}
    (h : |p.1| = ε ∨ (¬IsAngle a p.2 ∧ ¬IsAngle b p.2)) :
    pointPhase o ε b p = Complex.exp (((o : ℝ) * (p.1 / ε) * (b - a) : ℝ) * Complex.I) *
      pointPhase o ε a p * Complex.exp (2 * π * Complex.I * bandTurn o ε a b p) ^ 2 := by
  obtain ⟨δ, θ⟩ := p
  rcases h with h | ⟨ha, hb⟩
  · rw [pointPhase_edge o b θ hε h, pointPhase_edge o a θ hε h, bandTurn_edge o a b θ hε h,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_pow, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [pointPhase, pointPhase, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    refine Complex.exp_eq_exp_iff_exists_int.2
      ⟨if 0 < δ then -(o * crossCount θ a b) else o * crossCount θ a b, ?_⟩
    simp only [bandTurn, bandStep, reducedAngle, crossCount_eq_floor ha hb]
    split_ifs <;> push_cast <;> ring

/-- A continuous root of an exponential has a logarithm. -/
theorem exists_log_of_sq_eq {X : Type*} [TopologicalSpace X] {S : Set X} {f l : X → ℂ}
    (hf : ContinuousOn f S) (hl : ContinuousOn l S) (h : ∀ q ∈ S, f q ^ 2 = Complex.exp (l q)) :
    ∃ l' : X → ℂ, ContinuousOn l' S ∧ ∀ q ∈ S, Complex.exp (l' q) = f q := by
  set u : X → ℂ := fun q => f q * Complex.exp (-(l q / 2)) with hu
  refine ⟨fun q => l q / 2 + π * Complex.I * ((1 - u q) / 2),
    (hl.div_const 2).add (continuousOn_const.mul ((continuousOn_const.sub
      (hf.mul (Complex.continuous_exp.comp_continuousOn (hl.div_const 2).neg))).div_const 2)),
    fun q hq => ?_⟩
  have hu2 : u q ^ 2 = 1 := by
    rw [hu, mul_pow, h q hq, ← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    rw [show l q + 2 * -(l q / 2) = 0 by ring, Complex.exp_zero]
  have hfu : f q = Complex.exp (l q / 2) * u q := by
    rw [hu, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  rcases sq_eq_one_iff.1 hu2 with e | e
  · simp [e, hfu]
  · rw [hfu, e, Complex.exp_add]
    simp only [e]
    norm_num [Complex.exp_pi_mul_I]

end FloerAnalysis.SpinClass
