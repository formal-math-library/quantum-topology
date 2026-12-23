/-
The word of a torus braid, read off its track.
-/
import Canon.Lemmas.Braid.ClosedBraid.TorusTrack
import Canon.Lemmas.Braid.ConfLoop.PassOver
import Canon.Lemmas.Knot.Stereographic

/-!
# The word of a torus braid, read off its track
-/

open scoped Manifold ContDiff

namespace Braid

namespace ClosedBraid

open Real

/-! ### The cyclic rotation of the strands -/

/-- The cyclic rotation of `Fin p` adds one modulo `p`. -/
theorem val_finRotate {p : ℕ} (k : Fin p) : (finRotate p k : ℕ) = (k + 1) % p := by
  cases p with
  | zero => exact k.elim0
  | succ n => rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- The `j`-th power of the cyclic rotation of `Fin p` adds `j` modulo `p`. -/
theorem val_finRotate_pow {p : ℕ} (j : ℕ) (k : Fin p) :
    ((finRotate p ^ j) k : ℕ) = (k + j) % p := by
  induction j with
  | zero => simp [Nat.mod_eq_of_lt k.isLt]
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, val_finRotate, ih, Nat.mod_add_mod, add_assoc]

/-! ### The strands of a torus knot -/

/-- The angle, on the circle in the half-plane, of the strand `k` of the torus knot with `p`
strands and `q` twists at the angle `θ` around the axis, for the phase `c`. -/
noncomputable def torusAngle (p q : ℕ) (c : ℝ) (k : Fin p) (θ : ℝ) : ℝ :=
  (q * θ + c + 2 * π * k) / p

/-- The radius of the strand `k` at the angle `θ`, for the Möbius parameter `a`. -/
noncomputable def torusRadius (p q : ℕ) (a c : ℝ) (k : Fin p) (θ : ℝ) : ℝ :=
  trackRadius a (torusAngle p q c k θ)

/-- The height of the strand `k` at the angle `θ`, for the Möbius parameter `a`. -/
noncomputable def torusHeight (p q : ℕ) (a c : ℝ) (k : Fin p) (θ : ℝ) : ℝ :=
  trackHeight a (torusAngle p q c k θ)

variable {p q : ℕ}

/-- After `j` of the `q` steps of a full turn the strand `k` has the angle that the strand
`k + j` had, up to full turns of the circle. -/
theorem torusAngle_add_step (hp : 0 < p) (hq : 0 < q) (c : ℝ) (j : ℕ) (k : Fin p) (θ : ℝ) :
    torusAngle p q c k (θ + 2 * π * j / q) =
      torusAngle p q c ((finRotate p ^ j) k) θ + (((k + j) / p : ℕ) : ℝ) * (2 * π) := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have h : ((k : ℕ) : ℝ) + j = (((k + j) % p : ℕ) : ℝ) + p * (((k + j) / p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div (k + j) p).symm
  unfold torusAngle
  rw [val_finRotate_pow]
  field_simp
  linear_combination 2 * π * h

/-- After `j` of the `q` steps of a full turn the strand `k` has the radius that the strand
`k + j` had. -/
theorem torusRadius_add_step (hp : 0 < p) (hq : 0 < q) (a c : ℝ) (j : ℕ) (k : Fin p) (θ : ℝ) :
    torusRadius p q a c k (θ + 2 * π * j / q) = torusRadius p q a c ((finRotate p ^ j) k) θ := by
  unfold torusRadius
  rw [torusAngle_add_step hp hq, ← Int.cast_natCast, trackRadius_add_int_mul_two_pi]

/-- After `j` of the `q` steps of a full turn the strand `k` has the height that the strand
`k + j` had. -/
theorem torusHeight_add_step (hp : 0 < p) (hq : 0 < q) (a c : ℝ) (j : ℕ) (k : Fin p) (θ : ℝ) :
    torusHeight p q a c k (θ + 2 * π * j / q) = torusHeight p q a c ((finRotate p ^ j) k) θ := by
  unfold torusHeight
  rw [torusAngle_add_step hp hq, ← Int.cast_natCast, trackHeight_add_int_mul_two_pi]

/-- The angle of a strand on the circle is a smooth function of the angle around the axis. -/
theorem contDiff_torusAngle (p q : ℕ) (c : ℝ) (k : Fin p) : ContDiff ℝ ∞ (torusAngle p q c k) := by
  unfold torusAngle
  fun_prop

/-- The strands of the torus knot form a loop of configurations, whose monodromy is the `q`-th
power of the cyclic rotation of the strands. -/
theorem isConfLoop_torus (hp : 0 < p) (hq : 0 < q) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (c : ℝ) :
    IsConfLoop (finRotate p ^ q) (torusRadius p q a c) (torusHeight p q a c) where
  contDiff_r k := contDiff_trackRadius contDiff_const (contDiff_torusAngle p q c k)
    (fun _ => ha0) (fun _ => ha1)
  contDiff_z k := contDiff_trackHeight contDiff_const (contDiff_torusAngle p q c k)
    (fun _ => ha0) (fun _ => ha1)
  pos k θ := trackRadius_pos ha0 ha1 _
  inj θ k k' hr hz := by
    obtain ⟨m, hm⟩ := exists_int_of_track_eq ha0 ha1 hr hz
    have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
    have h1 : ((k : ℕ) : ℝ) - (k' : ℕ) = m * p := by
      unfold torusAngle at hm
      field_simp at hm
      have hπ := pi_pos
      have h2 : 2 * π * (((k : ℕ) : ℝ) - (k' : ℕ)) = 2 * π * (m * p) := by linarith
      exact mul_left_cancel₀ (by positivity) h2
    have h2 : ((k : ℕ) : ℤ) = (k' : ℕ) + m * p := by
      have : (((k : ℕ) : ℤ) : ℝ) = (((k' : ℕ) : ℤ) + m * p : ℤ) := by
        push_cast
        linarith
      exact_mod_cast this
    have h3 : ((k : ℕ) : ℤ) % p = ((k' : ℕ) : ℤ) % p := by
      rw [h2, Int.add_mul_emod_self_right]
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k.isLt),
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast k'.isLt)] at h3
    exact Fin.ext (by exact_mod_cast h3)
  shift_r k θ := by
    have h := torusRadius_add_step hp hq a c q k θ
    rwa [mul_div_assoc, div_self (Nat.cast_ne_zero.2 hq.ne'), mul_one] at h
  shift_z k θ := by
    have h := torusHeight_add_step hp hq a c q k θ
    rwa [mul_div_assoc, div_self (Nat.cast_ne_zero.2 hq.ne'), mul_one] at h

/-- Changing the Möbius parameter gives a homotopic loop of configurations. -/
theorem confHomotopic_torus (hp : 0 < p) (hq : 0 < q) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (c : ℝ) :
    ConfHomotopic (finRotate p ^ q) (torusRadius p q 0 c) (torusHeight p q 0 c)
      (torusRadius p q a c) (torusHeight p q a c) := by
  have hs0 : ∀ u : ℝ, 0 ≤ a * smoothTransition u := fun u =>
    mul_nonneg ha0 (smoothTransition.nonneg u)
  have hs1 : ∀ u : ℝ, a * smoothTransition u < 1 := fun u =>
    lt_of_le_of_lt (mul_le_of_le_one_right ha0 (smoothTransition.le_one u)) ha1
  have hsm : ContDiff ℝ ∞ fun x : ℝ × ℝ => a * smoothTransition x.1 :=
    contDiff_const.mul (smoothTransition.contDiff.comp contDiff_fst)
  refine ⟨fun u => torusRadius p q (a * smoothTransition u) c,
    fun u => torusHeight p q (a * smoothTransition u) c, fun k => ?_, fun k => ?_,
    fun u _ => isConfLoop_torus hp hq (hs0 u) (hs1 u) c, ?_, ?_, ?_, ?_⟩
  · exact contDiff_trackRadius hsm ((contDiff_torusAngle p q c k).comp contDiff_snd)
      (fun x => hs0 x.1) (fun x => hs1 x.1)
  · exact contDiff_trackHeight hsm ((contDiff_torusAngle p q c k).comp contDiff_snd)
      (fun x => hs0 x.1) (fun x => hs1 x.1)
  · simp [smoothTransition.zero]
  · simp [smoothTransition.zero]
  · simp [smoothTransition.one]
  · simp [smoothTransition.one]

/-- Changing the phase by half a step gives a homotopic loop of configurations. -/
theorem confHomotopic_torus_phase (hp : 0 < p) (hq : 0 < q) {a : ℝ} (ha0 : 0 ≤ a)
    (ha1 : a < 1) :
    ConfHomotopic (finRotate p ^ q) (torusRadius p q a 0) (torusHeight p q a 0)
      (torusRadius p q a π) (torusHeight p q a π) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  have h := ConfHomotopic.comp_reparam (isConfLoop_torus hp hq ha0 ha1 0)
    (φ := fun θ => θ + π / q) (by fun_prop) (fun θ => by ring)
  have e : ∀ (k : Fin p) (θ : ℝ), torusAngle p q 0 k (θ + π / q) = torusAngle p q π k θ := by
    intro k θ
    unfold torusAngle
    field_simp
    ring
  have er : (fun (k : Fin p) θ => torusRadius p q a 0 k (θ + π / q)) = torusRadius p q a π := by
    funext k θ
    unfold torusRadius
    rw [e]
  have ez : (fun (k : Fin p) θ => torusHeight p q a 0 k (θ + π / q)) = torusHeight p q a π := by
    funext k θ
    unfold torusHeight
    rw [e]
  rwa [er, ez] at h

/-! ### The word read in one step -/

/-- The half-width `π / (2 p)` of the arc that the Möbius transformation spreads over the upper
half of the circle: a quarter of the angle between two neighbouring strands. -/
noncomputable def torusWidth (p : ℕ) : ℝ :=
  π / (2 * p)

/-- The half-width of the spread arc is positive. -/
theorem torusWidth_pos (hp : 0 < p) : 0 < torusWidth p := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  unfold torusWidth
  positivity

/-- The spread arc has the width `π / p`, half the angle between two neighbouring strands. -/
theorem two_mul_torusWidth (hp : 0 < p) : 2 * torusWidth p = π / p := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  unfold torusWidth
  field_simp

/-- The half-width of the spread arc is at most a quarter of a turn. -/
theorem torusWidth_le (hp : 0 < p) : torusWidth p ≤ π / 2 := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold torusWidth
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pi_pos]

/-- A strand other than the last one stays between the angles `π / p` and `2π - π / p` during
the first step. -/
theorem torusAngle_mem_arc (hp : 0 < p) {k : Fin p} (hk : (k : ℕ) + 1 < p) {θ : ℝ}
    (h0 : 0 ≤ q * θ) (h1 : q * θ ≤ 2 * π) :
    π / p ≤ torusAngle p q π k θ ∧ torusAngle p q π k θ ≤ 2 * π - π / p := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hk' : ((k : ℕ) : ℝ) + 2 ≤ p := by exact_mod_cast (by omega : (k : ℕ) + 2 ≤ p)
  have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
  unfold torusAngle
  constructor
  · rw [div_le_div_iff_of_pos_right hp']
    nlinarith [pi_pos]
  · rw [div_le_iff₀ hp', sub_mul, div_mul_cancel₀ _ hp'.ne']
    nlinarith [pi_pos]

/-- Every strand is between the angles `π / p` and `2π - π / (2 p)` during the first quarter of
the first step. -/
theorem torusAngle_mem_arc_of_le (hp : 0 < p) (k : Fin p) {θ : ℝ} (h0 : 0 ≤ q * θ)
    (h1 : q * θ ≤ π / 2) :
    π / p ≤ torusAngle p q π k θ ∧ torusAngle p q π k θ ≤ 2 * π - torusWidth p := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hk' : ((k : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast k.isLt
  have hk0 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
  have e : (2 * π - π / (2 * p)) * p = 2 * π * p - π / 2 := by
    field_simp
  unfold torusAngle torusWidth
  constructor
  · rw [div_le_div_iff_of_pos_right hp']
    nlinarith [pi_pos]
  · rw [div_le_iff₀ hp', e]
    nlinarith [pi_pos]

/-- The angle of the last strand, counted from the top of the circle. -/
theorem torusAngle_last (hp : 0 < p) {k : Fin p} (hk : (k : ℕ) + 1 = p) (θ : ℝ) :
    torusAngle p q π k θ = (q * θ - π) / p + ((1 : ℤ) : ℝ) * (2 * π) := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have hk' : ((k : ℕ) : ℝ) + 1 = p := by exact_mod_cast hk
  unfold torusAngle
  field_simp
  push_cast
  linear_combination 2 * π * hk'

/-- The radius of the last strand, in terms of its angle counted from the top of the circle. -/
theorem torusRadius_last (hp : 0 < p) (a : ℝ) {k : Fin p} (hk : (k : ℕ) + 1 = p) (θ : ℝ) :
    torusRadius p q a π k θ = trackRadius a ((q * θ - π) / p) := by
  unfold torusRadius
  rw [torusAngle_last hp hk, trackRadius_add_int_mul_two_pi]

/-- The height of the last strand, in terms of its angle counted from the top of the circle. -/
theorem torusHeight_last (hp : 0 < p) (a : ℝ) {k : Fin p} (hk : (k : ℕ) + 1 = p) (θ : ℝ) :
    torusHeight p q a π k θ = trackHeight a ((q * θ - π) / p) := by
  unfold torusHeight
  rw [torusAngle_last hp hk, trackHeight_add_int_mul_two_pi]

/-- At every angle around the axis the angles of the strands on the circle increase with the
number of the strand. -/
theorem torusAngle_lt_torusAngle (hp : 0 < p) (c : ℝ) {k k' : Fin p} (h : k < k') (θ : ℝ) :
    torusAngle p q c k θ < torusAngle p q c k' θ := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hk : ((k : ℕ) : ℝ) < (k' : ℕ) := by exact_mod_cast h
  unfold torusAngle
  rw [div_lt_div_iff_of_pos_right hp']
  nlinarith [pi_pos]

/-- The angle of a strand on the circle increases with the angle around the axis. -/
theorem torusAngle_lt_of_lt (hp : 0 < p) (hq : 0 < q) (c : ℝ) (k : Fin p) {θ θ' : ℝ}
    (h : θ < θ') : torusAngle p q c k θ < torusAngle p q c k θ' := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  unfold torusAngle
  rw [div_lt_div_iff_of_pos_right hp']
  nlinarith

/-- **The first step of the torus loop.** For the Möbius parameter that spreads the arc of
half-width `π / (2 p)` over the upper half of the circle, and the phase `π`, the strands are in
the slots of their numbers at the angle `0`, and over the angles from `0` to `2π / q` the last
strand passes over all the others: the loop reads the word `(p - 2, true), …, (0, true)`, and
leaves every strand in the slot of the next number. -/
theorem exists_readsOn_torus_step (hp : 2 ≤ p) (hq : 0 < q) :
    ∃ W : List (Fin (p - 1) × Bool),
      W.map (fun l => ((l.1 : ℕ), l.2)) =
        (List.range (p - 1)).map (fun c => (p - 1 - 1 - c, true)) ∧
      ReadsOn (torusRadius p q (trackParam (torusWidth p)) π)
        (torusHeight p q (trackParam (torusWidth p)) π) W (Equiv.refl (Fin p)) 0 (2 * π / q) := by
  have hp0 : 0 < p := by omega
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 hp0
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have hδ0 := torusWidth_pos hp0
  have hδ2 := torusWidth_le hp0
  have h2δ := two_mul_torusWidth hp0
  have hδπ : torusWidth p < π := by linarith [pi_pos]
  have ha0 := trackParam_nonneg hδ0.le hδ2
  have ha1 := trackParam_lt_one hδ0 hδ2
  have haδ := two_mul_trackParam hδ0.le hδ2
  have anti := strictAntiOn_trackRadius ha0 ha1 hδ0 hδπ haδ
  have mono := strictMonoOn_trackRadius ha0 ha1 hδπ haδ
  generalize trackParam (torusWidth p) = a at ha0 ha1 haδ anti mono
  -- the angles of the step
  have hin : q * (π / (2 * q)) = π / 2 := by field_simp
  have hout : q * (3 * π / (2 * q)) = 3 * π / 2 := by field_simp
  have hT : q * (2 * π / q) = 2 * π := by field_simp
  have h0in : (0 : ℝ) < π / (2 * q) := by positivity
  have hinout : π / (2 * q) < 3 * π / (2 * q) := by
    rw [div_lt_div_iff_of_pos_right (by positivity)]
    linarith [pi_pos]
  have houtT : 3 * π / (2 * q) < 2 * π / q := by
    rw [div_lt_div_iff₀ (by positivity) hq']
    nlinarith [pi_pos]
  have hqθ : ∀ {θ θ' : ℝ}, θ ≤ θ' → q * θ ≤ q * θ' := fun h =>
    mul_le_mul_of_nonneg_left h hq'.le
  -- the last strand
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin p, (a₀ : ℕ) + 1 = p := ⟨⟨p - 1, by omega⟩, by simp; omega⟩
  have hne : ∀ b : Fin p, b ≠ a₀ → (b : ℕ) + 1 < p := by
    intro b hb
    have h1 := b.isLt
    have h2 : (b : ℕ) ≠ a₀ := fun h => hb (Fin.ext h)
    omega
  -- the other strands are in the lower arc during the whole step
  have harc : ∀ b : Fin p, b ≠ a₀ → ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π / q),
      torusWidth p < torusAngle p q π b θ ∧ torusAngle p q π b θ < 2 * π - torusWidth p := by
    intro b hb θ hθ
    have h1 := torusAngle_mem_arc hp0 (hne b hb) (θ := θ) (q := q)
      (mul_nonneg hq'.le hθ.1) (by rw [← hT]; exact hqθ hθ.2)
    constructor <;> linarith [h1.1, h1.2]
  -- before the passage every strand is in the lower arc
  have hidle : ∀ θ ∈ Set.Icc (0 : ℝ) (π / (2 * q)), ∀ b b' : Fin p, b < b' →
      torusRadius p q a π b' θ < torusRadius p q a π b θ := by
    intro θ hθ b b' hbb
    have h1 := torusAngle_mem_arc_of_le hp0 b (θ := θ) (q := q)
      (mul_nonneg hq'.le hθ.1) (by rw [← hin]; exact hqθ hθ.2)
    have h2 := torusAngle_mem_arc_of_le hp0 b' (θ := θ) (q := q)
      (mul_nonneg hq'.le hθ.1) (by rw [← hin]; exact hqθ hθ.2)
    exact anti ⟨by linarith [h1.1], h1.2⟩ ⟨by linarith [h2.1], h2.2⟩
      (torusAngle_lt_torusAngle hp0 π hbb θ)
  -- the angle of the last strand during the passage
  have hμ : ∀ θ ∈ Set.Icc (π / (2 * q)) (3 * π / (2 * q)),
      (q * θ - π) / p ∈ Set.Icc (-torusWidth p) (torusWidth p) := by
    intro θ hθ
    have h1 := hqθ hθ.1
    have h2 := hqθ hθ.2
    rw [hin] at h1
    rw [hout] at h2
    have h3 : torusWidth p = π / 2 / p := by
      rw [← mul_right_inj' (two_ne_zero' ℝ), h2δ]
      ring
    rw [h3, ← neg_div]
    exact ⟨by rw [div_le_div_iff_of_pos_right hp']; linarith,
      by rw [div_le_div_iff_of_pos_right hp']; linarith⟩
  have hsub : Set.Icc (π / (2 * q)) (3 * π / (2 * q)) ⊆ Set.Icc (0 : ℝ) (2 * π / q) :=
    Set.Icc_subset_Icc h0in.le houtT.le
  have hinm : π / (2 * q) ∈ Set.Icc (π / (2 * q)) (3 * π / (2 * q)) := ⟨le_rfl, hinout.le⟩
  have houtm : 3 * π / (2 * q) ∈ Set.Icc (π / (2 * q)) (3 * π / (2 * q)) := ⟨hinout.le, le_rfl⟩
  -- the passage
  obtain ⟨W, hW, hread⟩ := exists_readsOn_of_pass_over (N := p)
    (r := torusRadius p q a π) (z := torusHeight p q a π) a₀
    (fun k => ((isConfLoop_torus hp0 hq ha0 ha1 π).contDiff_r k).continuous)
    (fun b hb => by
      rw [torusRadius_last hp0 a ha₀]
      have h1 := harc b hb _ (hsub houtm)
      have h2 : (q * (3 * π / (2 * q)) - π) / p = torusWidth p := by
        rw [hout, ← mul_right_inj' (two_ne_zero' ℝ), h2δ]
        ring
      rw [h2]
      exact anti ⟨le_rfl, by linarith [pi_pos]⟩ ⟨h1.1.le, h1.2.le⟩ h1.1)
    (p - 1) (π / (2 * q)) (Equiv.refl (Fin p)) hinout (by simp; omega)
    (fun b b' hbb => hidle _ ⟨h0in.le, le_rfl⟩ b b' hbb)
    (fun θ hθ b b' hb hb' hlt => by
      have hbb : b' < b := by
        rcases lt_trichotomy b b' with h1 | h1 | h1
        · linarith [hidle _ ⟨h0in.le, le_rfl⟩ b b' h1]
        · rw [h1] at hlt
          exact absurd hlt (lt_irrefl _)
        · exact h1
      have h1 := harc b hb θ (hsub hθ)
      have h2 := harc b' hb' θ (hsub hθ)
      exact anti ⟨h2.1.le, h2.2.le⟩ ⟨h1.1.le, h1.2.le⟩ (torusAngle_lt_torusAngle hp0 π hbb θ))
    (fun b hb x hx y hy hxy => by
      have h1 : torusRadius p q a π a₀ x < torusRadius p q a π a₀ y := by
        rw [torusRadius_last hp0 a ha₀, torusRadius_last hp0 a ha₀]
        refine mono (hμ x hx) (hμ y hy) ?_
        rw [div_lt_div_iff_of_pos_right hp']
        nlinarith
      have h2 : torusRadius p q a π b y < torusRadius p q a π b x := by
        have h3 := harc b hb x (hsub hx)
        have h4 := harc b hb y (hsub hy)
        exact anti ⟨h3.1.le, h3.2.le⟩ ⟨h4.1.le, h4.2.le⟩ (torusAngle_lt_of_lt hp0 hq π b hxy)
      show torusRadius p q a π a₀ x - torusRadius p q a π b x <
        torusRadius p q a π a₀ y - torusRadius p q a π b y
      linarith)
    (fun θ hθ b hb => by
      have h1 := harc b hb θ (hsub hθ)
      have h2 : torusHeight p q a π b θ < 0 := trackHeight_neg ha0 ha1 hδ0.le haδ h1.1 h1.2
      have h3 : 0 ≤ torusHeight p q a π a₀ θ := by
        rw [torusHeight_last hp0 a ha₀]
        exact trackHeight_nonneg ha0 ha1 hδπ.le haδ (abs_le.2 (hμ θ hθ))
      linarith)
  refine ⟨W, hW, ?_⟩
  -- after the passage the last strand is outermost
  have hidle' : ∀ θ ∈ Set.Icc (3 * π / (2 * q)) (2 * π / q), ∀ b b' : Fin p,
      finRotate p b < finRotate p b' →
        torusRadius p q a π b' θ < torusRadius p q a π b θ := by
    intro θ hθ b b' hbb
    have hθm : θ ∈ Set.Icc (0 : ℝ) (2 * π / q) := ⟨by linarith [hθ.1, hinout], hθ.2⟩
    rw [Fin.lt_def, val_finRotate, val_finRotate] at hbb
    have h1 := hqθ hθ.1
    have h2 := hqθ hθ.2
    rw [hout] at h1
    rw [hT] at h2
    by_cases hb' : b' = a₀
    · rw [hb', ha₀, Nat.mod_self] at hbb
      exact absurd hbb (Nat.not_lt_zero _)
    · by_cases hb : b = a₀
      · rw [hb, torusRadius_last hp0 a ha₀]
        have h3 := harc b' hb' θ hθm
        have h4 := torusAngle_mem_arc hp0 (hne b' hb') (θ := θ) (q := q) (by linarith [pi_pos]) h2
        have h5 : (q * θ - π) / p ≤ π / p := by
          rw [div_le_div_iff_of_pos_right hp']
          linarith
        have h6 : torusWidth p ≤ (q * θ - π) / p := by
          have h7 : torusWidth p = π / 2 / p := by
            rw [← mul_right_inj' (two_ne_zero' ℝ), h2δ]
            ring
          rw [h7, div_le_div_iff_of_pos_right hp']
          linarith
        have h8 : (q * θ - π) / p < torusAngle p q π b' θ := by
          have hk0 : (0 : ℝ) ≤ ((b' : ℕ) : ℝ) := Nat.cast_nonneg _
          unfold torusAngle
          rw [div_lt_div_iff_of_pos_right hp']
          nlinarith [pi_pos]
        exact anti ⟨h6, by linarith [pi_pos]⟩ ⟨h3.1.le, h3.2.le⟩ h8
      · have h3 := harc b hb θ hθm
        have h4 := harc b' hb' θ hθm
        rw [Nat.mod_eq_of_lt (hne b hb), Nat.mod_eq_of_lt (hne b' hb')] at hbb
        exact anti ⟨h3.1.le, h3.2.le⟩ ⟨h4.1.le, h4.2.le⟩
          (torusAngle_lt_torusAngle hp0 π (Fin.lt_def.2 (by omega)) θ)
  have hslots : slotsAfter W (Equiv.refl (Fin p)) = finRotate p :=
    slots_eq_of_order (f := fun b => torusRadius p q a π b (3 * π / (2 * q))) hread.idle_end
      (hidle' _ ⟨le_rfl, houtT.le⟩)
  have hi : IdleOn (torusRadius p q a π) (Equiv.refl (Fin p)) 0 (π / (2 * q)) := hidle
  have hi' : IdleOn (torusRadius p q a π) (finRotate p) (3 * π / (2 * q)) (2 * π / q) := hidle'
  refine (hread.extend_left h0in.le hi).extend_right houtT.le ?_
  rw [hslots]
  exact hi'

/-! ### The word read in a full turn -/

/-- The torus loop reads the word of its first step once in each of its first `j` steps. -/
theorem readsOn_torus_steps (hp : 0 < p) (hq : 0 < q) {a : ℝ} {W : List (Fin (p - 1) × Bool)}
    (hW : ReadsOn (torusRadius p q a π) (torusHeight p q a π) W (Equiv.refl (Fin p)) 0
      (2 * π / q)) {j : ℕ} (hj : 1 ≤ j) :
    ReadsOn (torusRadius p q a π) (torusHeight p q a π) (List.replicate j W).flatten
      (Equiv.refl (Fin p)) 0 (2 * π * j / q) := by
  induction j, hj using Nat.le_induction with
  | base => simpa using hW
  | succ j hj ih =>
    have hstep := ((hW.relabel (finRotate p ^ j).symm).shift (2 * π * j / q)).congr
      (r' := torusRadius p q a π) (z' := torusHeight p q a π)
      (fun θ _ b => by
        have h := torusRadius_add_step hp hq a π j b (θ - 2 * π * j / q)
        rw [sub_add_cancel] at h
        exact h)
      (fun θ _ b => by
        have h := torusHeight_add_step hp hq a π j b (θ - 2 * π * j / q)
        rw [sub_add_cancel] at h
        exact h)
    rw [zero_add] at hstep
    have hs := slots_eq_of_order (f := fun b => torusRadius p q a π b (2 * π * j / q))
      ih.idle_end hstep.idle_start
    rw [← hs] at hstep
    have h := ih.append hstep
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    convert h using 1
    push_cast
    ring

/-! ### The torus of revolution and the Clifford torus -/

/-- The inverse stereographic projection carries the point of the torus of revolution at the
angle `θ` around the axis and the angle `ψ` on the circle in the half-plane to the point of the
Clifford torus with the angles `θ` and `ψ`. -/
theorem stereoInv_cyl_track (θ ψ : ℝ) :
    (Knot.stereoInv (cyl (trackRadius 0 ψ, trackHeight 0 ψ) θ) : EuclideanSpace ℝ (Fin 4)) =
      Knot.torusPoint (1 / √2) (1 / √2) θ ψ := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h2' : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hD : 0 < √2 - sin ψ := by
    have h1 : (1 : ℝ) < √2 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [sin_le_one ψ]
  have hn : ‖cyl (trackRadius 0 ψ, trackHeight 0 ψ) θ‖ ^ 2 + 1 = 2 * √2 / (√2 - sin ψ) := by
    rw [Knot.norm_sq_eq_sum_three]
    simp only [cyl, trackRadius, trackHeight, trackU_zero, trackV_zero]
    simp
    field_simp
    linear_combination cos_sq_add_sin_sq θ + cos_sq_add_sin_sq ψ -
      sq_sqrt (zero_le_two (α := ℝ))
  rw [Knot.stereoInv_apply, hn]
  have hn' : ‖cyl (trackRadius 0 ψ, trackHeight 0 ψ) θ‖ ^ 2 - 1 =
      2 * √2 / (√2 - sin ψ) - 2 := by linarith
  rw [hn']
  unfold Knot.torusPoint
  simp only [cyl, trackRadius, trackHeight, trackU_zero, trackV_zero]
  ext i
  fin_cases i <;> simp <;> field_simp
  ring

end ClosedBraid

end Braid
