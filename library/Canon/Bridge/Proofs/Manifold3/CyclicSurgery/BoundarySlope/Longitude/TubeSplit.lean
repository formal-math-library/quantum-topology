/-
The split along a tubed surface pushed off the torus.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.PushedTube
import Canon.Bridge.Proofs.Manifold3.Sides.Half
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The split along a pushed tubed surface

Giving the tube on the annulus `l` of the first piece to the second piece takes two circles of a
split away: the pieces `pushedOne l` and `pushedTwo l` are straight on the collar below height
one, after a change of angle of degree one which opens the window about the annulus to the span of
one annulus of the second piece.  So they form a split with one pair of circles fewer, whose
surface is the tubed surface pushed off the torus.

## Main definitions

* `CyclicSurgery.Split.tubeSplit`: the split.

## Main results

* `CyclicSurgery.Split.tubeSplit_circle`: its circles are those off the tube.
* `CyclicSurgery.Split.exists_tubeSplit_torus`: its torus is that of the split, turned.
* `CyclicSurgery.Split.tubeSplit_flat`: its surface is flat off the collar.
-/

open Set Metric Topology Real
open scoped NNReal unitInterval

noncomputable section

namespace CyclicSurgery

/-- The turned angle: the interval `[0, 1]` opens to `[l - 1, l + 2]`, the next `2 m - 1` units
are carried rigidly. -/
def mergeAngle (m l : ℕ) (u : ℝ) : ℝ :=
  u + ((l : ℝ) - 1) + 2 * (⌊u / (2 * m)⌋ + min (2 * m * Int.fract (u / (2 * m))) 1)

theorem continuous_mergeAngle {m : ℕ} (hm : 0 < m) (l : ℕ) : Continuous (mergeAngle m l) := by
  have hP : (1 : ℝ) ≤ 2 * m := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have h : Continuous fun u : ℝ => ((fun x => min (2 * (m : ℝ) * x) 1 - x) ∘ Int.fract)
      (u / (2 * m)) :=
    (ContinuousOn.comp_fract'' (f := fun x : ℝ => min (2 * (m : ℝ) * x) 1 - x) (by fun_prop)
      (by simp [min_eq_right hP])).comp (by fun_prop)
  refine ((continuous_id.add (continuous_const (y := (l : ℝ) - 1))).add
    ((continuous_const (y := (2 : ℝ))).mul (((continuous_id.div_const (2 * m : ℝ))).add h))).congr
    fun u => ?_
  simp only [mergeAngle, id, Function.comp_apply, Int.fract, Pi.add_apply, Pi.mul_apply]
  ring

/-- One turn on is one turn on. -/
theorem mergeAngle_add_int_mul {m : ℕ} (hm : 0 < m) (l : ℕ) (u : ℝ) (j : ℤ) :
    mergeAngle m l (u + j * (2 * m)) = mergeAngle m l u + j * (2 * ((m + 1 : ℕ) : ℝ)) := by
  have h : (u + j * (2 * m)) / (2 * (m : ℝ)) = u / (2 * m) + j := by
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
  simp only [mergeAngle, h, Int.floor_add_intCast, Int.fract_add_intCast]
  push_cast
  ring

theorem strictMono_mergeAngle {m : ℕ} (hm : 0 < m) (l : ℕ) : StrictMono (mergeAngle m l) := by
  intro u v huv
  have hP : (0 : ℝ) < 2 * m := by positivity
  have hd : u / (2 * m) < v / (2 * m : ℝ) := by gcongr
  have hu0 := Int.fract_nonneg (u / (2 * (m : ℝ)))
  have hv0 := Int.fract_nonneg (v / (2 * (m : ℝ)))
  have hle : (⌊u / (2 * (m : ℝ))⌋ : ℝ) + min (2 * m * Int.fract (u / (2 * m))) 1 ≤
      ⌊v / (2 * (m : ℝ))⌋ + min (2 * m * Int.fract (v / (2 * m))) 1 := by
    rcases (Int.floor_mono hd.le).lt_or_eq with h | h
    · have h' : (⌊u / (2 * (m : ℝ))⌋ : ℝ) + 1 ≤ ⌊v / (2 * (m : ℝ))⌋ := by exact_mod_cast h
      have := min_le_right (2 * (m : ℝ) * Int.fract (u / (2 * m))) 1
      have : 0 ≤ min (2 * (m : ℝ) * Int.fract (v / (2 * m))) 1 :=
        le_min (mul_nonneg hP.le hv0) zero_le_one
      linarith
    · rw [h]
      gcongr
      simp only [Int.fract]
      rw [h]
      linarith
  unfold mergeAngle
  linarith

/-- On the first unit the angle moves three times as fast. -/
theorem mergeAngle_of_le_one {m : ℕ} (hm : 0 < m) (l : ℕ) {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    mergeAngle m l u = (l : ℝ) - 1 + 3 * u := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : u / (2 * m) ∈ Ico (0 : ℝ) 1 :=
    ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩
  have e : 2 * (m : ℝ) * (u / (2 * m)) = u := by field_simp
  rw [mergeAngle, Int.fract_eq_self.2 hr, Int.floor_eq_zero_iff.2 hr, e, min_eq_left h1]
  push_cast
  ring

/-- Then it moves rigidly. -/
theorem mergeAngle_of_one_le {m : ℕ} (hm : 0 < m) (l : ℕ) {u : ℝ} (h1 : 1 ≤ u)
    (hu : u ≤ 2 * m) : mergeAngle m l u = u + l + 1 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rcases hu.lt_or_eq with hu | rfl
  · have hr : u / (2 * m) ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith), (div_lt_one (by linarith)).2 hu⟩
    have e : 2 * (m : ℝ) * (u / (2 * m)) = u := by field_simp
    rw [mergeAngle, Int.fract_eq_self.2 hr, Int.floor_eq_zero_iff.2 hr, e, min_eq_right h1]
    push_cast
    ring
  · rw [mergeAngle, div_self (by positivity), Int.floor_one, Int.fract_one, mul_zero,
      min_eq_left zero_le_one]
    push_cast
    ring

/-- The angle on a circle of `2 m` units. -/
def unitAngle (m : ℕ) (u : ℝ) : Circle := Circle.exp (π * u / m)

theorem exists_unitAngle_eq {m : ℕ} (hm : 0 < m) (z : Circle) : ∃ u, unitAngle m u = z := by
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  exact ⟨x * m / π, congrArg Circle.exp (by field_simp)⟩

theorem unitAngle_eq_iff {m : ℕ} (hm : 0 < m) {u v : ℝ} :
    unitAngle m u = unitAngle m v ↔ ∃ j : ℤ, u = v + j * (2 * m) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  refine Circle.exp_eq_exp.trans (exists_congr fun j => ?_)
  constructor <;> intro h
  · field_simp at h
    linarith
  · rw [h]
    field_simp

theorem isQuotientMap_unitAngle {m : ℕ} (hm : 0 < m) : IsQuotientMap (unitAngle m) := by
  have hm' : π / (m : ℝ) ≠ 0 := div_ne_zero pi_ne_zero (by exact_mod_cast hm.ne')
  have e : unitAngle m = Circle.exp ∘ Homeomorph.mulLeft₀ _ hm' :=
    funext fun u => congrArg Circle.exp (mul_div_right_comm π u (m : ℝ))
  refine IsOpenMap.isQuotientMap ?_ ?_ (exists_unitAngle_eq hm)
  · rw [e]
    exact isLocalHomeomorph_circleExp.isOpenMap.comp (Homeomorph.mulLeft₀ _ hm').isOpenMap
  · exact Circle.exp.continuous.comp (by fun_prop)

/-- **The change of angle.** A homeomorphism of the circle, deformed to the identity, that reads
the turned angle. -/
theorem exists_mergeTurn {m : ℕ} (hm : 0 < m) (l : ℕ) :
    ∃ ψ : Circle ≃ₜ Circle, (∀ u, ψ (unitAngle m u) = unitAngle (m + 1) (mergeAngle m l u)) ∧
      (ψ : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) := by
  choose r hr using exists_unitAngle_eq (m := m) hm
  let g : ℝ → ℝ := fun u => π * mergeAngle m l u / ((m + 1 : ℕ) : ℝ) - π * u / m
  let G : Circle → ℝ := fun z => g (r z)
  have hG : ∀ u, G (unitAngle m u) = g u := fun u => by
    obtain ⟨j, hj⟩ := (unitAngle_eq_iff hm).1 (hr (unitAngle m u))
    show g (r (unitAngle m u)) = g u
    rw [hj]
    simp only [g, mergeAngle_add_int_mul hm]
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
    ring
  have hGc : Continuous G := (isQuotientMap_unitAngle hm).continuous_iff.2 (by
    rw [show G ∘ unitAngle m = g from funext hG]
    exact ((continuous_const.mul (continuous_mergeAngle hm l)).div_const _).sub
      ((continuous_const.mul continuous_id).div_const _))
  let f : Circle → Circle := fun z => z * Circle.exp (G z)
  have hf : ∀ u, f (unitAngle m u) = unitAngle (m + 1) (mergeAngle m l u) := fun u => by
    show unitAngle m u * Circle.exp (G (unitAngle m u)) = _
    rw [hG, unitAngle, unitAngle, ← Circle.exp_add]
    exact congrArg Circle.exp (add_sub_cancel _ _)
  have hfc : Continuous f := continuous_id.mul (Circle.exp.continuous.comp hGc)
  have hbij : Function.Bijective f := by
    refine ⟨fun z w h => ?_, fun z => ?_⟩
    · obtain ⟨u, rfl⟩ := exists_unitAngle_eq hm z
      obtain ⟨v, rfl⟩ := exists_unitAngle_eq hm w
      rw [hf, hf, unitAngle_eq_iff m.succ_pos] at h
      obtain ⟨j, hj⟩ := h
      rw [← mergeAngle_add_int_mul hm] at hj
      exact (unitAngle_eq_iff hm).2 ⟨j, (strictMono_mergeAngle hm l).injective hj⟩
    · obtain ⟨t, rfl⟩ := exists_unitAngle_eq m.succ_pos z
      set P : ℝ := 2 * ((m + 1 : ℕ) : ℝ)
      have hP : 0 < P := by positivity
      set a := mergeAngle m l 0
      set j := ⌊(t - a) / P⌋
      have h1 : (j : ℝ) * P ≤ t - a := (le_div_iff₀ hP).1 (Int.floor_le _)
      have h2 : t - a ≤ ((j : ℝ) + 1) * P := ((div_lt_iff₀ hP).1 (Int.lt_floor_add_one _)).le
      have hend : mergeAngle m l (2 * m) = a + P := by
        have h := mergeAngle_add_int_mul hm l 0 1
        rw [zero_add, Int.cast_one, one_mul, one_mul] at h
        exact h
      obtain ⟨u, -, hu⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 2 * m)
        (continuous_mergeAngle hm l).continuousOn (show t - j * P ∈ Icc a (mergeAngle m l (2 * m))
          from ⟨by linarith, by rw [hend]; linarith⟩)
      refine ⟨unitAngle m u, ?_⟩
      rw [hf, hu, unitAngle_eq_iff m.succ_pos]
      refine ⟨-j, ?_⟩
      simp only [P]
      push_cast
      ring
  refine ⟨hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), hf, ⟨?_⟩⟩
  exact ContinuousMap.Homotopy.symm
    { toFun := fun p => p.2 * Circle.exp ((p.1 : ℝ) * G p.2)
      continuous_toFun :=
        continuous_snd.mul (Circle.exp.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).mul (hGc.comp continuous_snd)))
      map_zero_left := fun z => by simp
      map_one_left := fun z => by
        show z * Circle.exp (((1 : I) : ℝ) * G z) = f z
        simp [f] }

/-- The change of angle. -/
def mergeTurn {m : ℕ} (hm : 0 < m) (l : ℕ) : Circle ≃ₜ Circle := (exists_mergeTurn hm l).choose

theorem mergeTurn_unitAngle {m : ℕ} (hm : 0 < m) (l : ℕ) (u : ℝ) :
    mergeTurn hm l (unitAngle m u) = unitAngle (m + 1) (mergeAngle m l u) :=
  (exists_mergeTurn hm l).choose_spec.1 u

theorem mergeTurn_homotopic {m : ℕ} (hm : 0 < m) (l : ℕ) :
    (mergeTurn hm l : C(Circle, Circle)).Homotopic (ContinuousMap.id Circle) :=
  (exists_mergeTurn hm l).choose_spec.2

/-- The heights squeezed below one. -/
def lowHeight (r : ℝ≥0) : ℝ≥0 := r / (1 + r)

theorem lowHeight_lt_one (r : ℝ≥0) : lowHeight r < 1 :=
  (div_lt_one (lt_of_lt_of_le one_pos (self_le_add_right 1 r))).2
    (lt_add_of_pos_left r one_pos)

theorem isOpenEmbedding_lowHeight : IsOpenEmbedding lowHeight := by
  have hmono : StrictMono lowHeight := fun a b hab => by
    have hab' : (a : ℝ) < b := hab
    have ha : (0 : ℝ) ≤ a := a.2
    show ((a / (1 + a) : ℝ≥0) : ℝ) < ((b / (1 + b) : ℝ≥0) : ℝ)
    push_cast
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    linarith
  have hrange : range lowHeight = Iio 1 := by
    refine subset_antisymm (range_subset_iff.2 lowHeight_lt_one) fun y hy => ?_
    have hy' : (y : ℝ) < 1 := hy
    refine ⟨y / (1 - y), NNReal.eq ?_⟩
    show ((y / (1 - y) / (1 + y / (1 - y)) : ℝ≥0) : ℝ) = y
    push_cast [NNReal.coe_sub (le_of_lt (show y < 1 from hy))]
    have : (1 : ℝ) - y ≠ 0 := by linarith
    field_simp
    ring
  exact ⟨hmono.isEmbedding_of_ordConnected (hrange ▸ ordConnected_Iio), hrange ▸ isOpen_Iio⟩

namespace Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- The change of angle about the annulus `l`. -/
def tubeTurn (l : ℕ) (hn : 2 ≤ S.num) : Circle ≃ₜ Circle :=
  mergeTurn (show 0 < S.num - 1 by omega) l

theorem tubeTurn_unitAngle (l : ℕ) (hn : 2 ≤ S.num) (u : ℝ) :
    S.tubeTurn l hn (unitAngle (S.num - 1) u) = S.rimAngle (mergeAngle (S.num - 1) l u) := by
  rw [tubeTurn, mergeTurn_unitAngle, show S.num - 1 + 1 = S.num by omega]
  rfl

/-- An angle after the window and before its next turn is not in the window. -/
theorem rimAngle_notMem_window_of_le {l : ℕ} {t : ℝ} (h1 : (l : ℝ) + 2 ≤ t)
    (h2 : t ≤ (l : ℝ) - 1 + 2 * S.num) : S.rimAngle t ∉ S.window l := by
  rintro ⟨s, hs, he⟩
  obtain ⟨j, rfl⟩ := S.rimAngle_eq_iff.1 he
  have hn : (0 : ℝ) < 2 * S.num := by have := S.num_pos; positivity
  have hj0 : (j : ℝ) < 0 := by
    by_contra h
    nlinarith [hs.2, mul_nonneg (not_lt.1 h) hn.le]
  have hj : (j : ℝ) ≤ -1 := by
    exact_mod_cast (show j ≤ -1 by have : j < 0 := by exact_mod_cast hj0
                                   omega)
  nlinarith [hs.1, mul_le_mul_of_nonneg_right hj hn.le]

/-- **The two sides in the new angles.** Below height one the new pieces are straight. -/
theorem tubeTurn_sides {l : ℕ} (hl : Odd l) (hn : 2 ≤ S.num) (z : Circle) :
    ((((S.tubeTurn l hn z : Circle) : ℂ) ^ S.num).im ≤ 0 ∧ S.tubeTurn l hn z ∉ S.window l ↔
        ((z : ℂ) ^ (S.num - 1)).im ≤ 0) ∧
      (0 ≤ (((S.tubeTurn l hn z : Circle) : ℂ) ^ S.num).im ∨ S.tubeTurn l hn z ∈ S.band l ↔
        0 ≤ ((z : ℂ) ^ (S.num - 1)).im) := by
  have hm : 0 < S.num - 1 := by omega
  have hm' : (0 : ℝ) < 2 * ((S.num - 1 : ℕ) : ℝ) := by positivity
  obtain ⟨u₀, rfl⟩ := exists_unitAngle_eq hm z
  -- one period suffices
  obtain ⟨u, hu0, hu1, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ≤ 2 * ((S.num - 1 : ℕ) : ℝ) ∧
      unitAngle (S.num - 1) u₀ = unitAngle (S.num - 1) u := by
    set j := ⌊u₀ / (2 * ((S.num - 1 : ℕ) : ℝ))⌋
    have h1 := (le_div_iff₀ hm').1 (Int.floor_le (u₀ / (2 * ((S.num - 1 : ℕ) : ℝ))))
    have h2 := (div_lt_iff₀ hm').1 (Int.lt_floor_add_one (u₀ / (2 * ((S.num - 1 : ℕ) : ℝ))))
    exact ⟨u₀ - j * (2 * ((S.num - 1 : ℕ) : ℝ)), by linarith, by linarith,
      (unitAngle_eq_iff hm).2 ⟨j, by ring⟩⟩
  have hne : ((S.num - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [hu, tubeTurn_unitAngle, S.im_rimAngle_pow,
    show ((unitAngle (S.num - 1) u : ℂ) ^ (S.num - 1)).im = sin (π * u) by
      rw [unitAngle, TubedPosition.im_exp_pow]
      congr 1
      field_simp]
  have hnum : ((S.num - 1 : ℕ) : ℝ) = (S.num : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rcases le_or_gt u 1 with h1 | h1
  · -- the merged span
    rw [mergeAngle_of_le_one hm l hu0 h1]
    have hs : 0 ≤ sin (π * u) := sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (mul_le_of_le_one_right pi_pos.le h1)
    obtain ⟨j, hj⟩ := hl
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun _ => hs, fun _ => ?_⟩⟩
    · by_contra hlt
      refine h.2 (mem_image_of_mem _ ⟨?_, ?_⟩)
      · have : 0 < u := by
          refine hu0.lt_of_ne fun e => ?_
          subst e
          simp at hlt
        linarith
      · have : u < 1 := by
          refine h1.lt_of_ne fun e => ?_
          subst e
          simp at hlt
        linarith
    · -- only the two ends
      have h01 : u = 0 ∨ u = 1 := by
        by_contra hne'
        rw [not_or] at hne'
        exact (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (hu0.lt_of_ne (Ne.symm hne'.1)))
          (mul_lt_of_lt_one_right pi_pos (h1.lt_of_ne hne'.2))).not_ge h
      rcases h01 with rfl | rfl
      · refine ⟨le_of_eq ?_, ?_⟩
        · rw [show π * ((l : ℝ) - 1 + 3 * 0) = ((2 * j : ℕ) : ℝ) * π by
            subst hj; push_cast; ring]
          exact sin_nat_mul_pi _
        · rintro ⟨s, hs', he⟩
          obtain ⟨i, rfl⟩ := S.rimAngle_eq_iff.1 he
          have e1 : (0 : ℝ) < i * (2 * S.num) := by linarith [hs'.1]
          have e2 : (i : ℝ) * (2 * S.num) < 3 := by linarith [hs'.2]
          have e1' : (0 : ℤ) < i * (2 * S.num) := by exact_mod_cast e1
          have e2' : i * (2 * S.num) < (3 : ℤ) := by exact_mod_cast e2
          have hi : 0 < i := pos_of_mul_pos_left e1' (by positivity)
          nlinarith
      · refine ⟨le_of_eq ?_, ?_⟩
        · rw [show π * ((l : ℝ) - 1 + 3 * 1) = ((2 * j + 3 : ℕ) : ℝ) * π by
            subst hj; push_cast; ring]
          exact sin_nat_mul_pi _
        · refine S.rimAngle_notMem_window_of_le (by linarith) ?_
          have : (2 : ℝ) ≤ S.num := by exact_mod_cast hn
          linarith
    · by_cases hb : 3 * u ∈ Icc (1 : ℝ) 2
      · exact .inr (mem_image_of_mem _ ⟨by linarith [hb.1], by linarith [hb.2]⟩)
      · refine .inl ?_
        rw [mem_Icc, not_and_or, not_le, not_le] at hb
        rcases hb with hb | hb
        · have h := neg_one_pow_mul_sin_nonneg (l := 2 * j) (t := (l : ℝ) - 1 + 3 * u)
            ⟨by subst hj; push_cast; linarith, by subst hj; push_cast; linarith⟩
          rwa [Even.neg_one_pow ⟨j, two_mul j⟩, one_mul] at h
        · have h := neg_one_pow_mul_sin_nonneg (l := 2 * j + 2) (t := (l : ℝ) - 1 + 3 * u)
            ⟨by subst hj; push_cast; linarith, by subst hj; push_cast; linarith⟩
          rwa [Even.neg_one_pow ⟨j + 1, by ring⟩, one_mul] at h
  · -- the rigid part
    rw [mergeAngle_of_one_le hm l h1.le hu1]
    obtain ⟨j, hj⟩ := hl
    have hsin : sin (π * (u + l + 1)) = sin (π * u) := by
      rw [show π * (u + l + 1) = π * u + ((j + 1 : ℕ) : ℝ) * (2 * π) by subst hj; push_cast; ring,
        sin_add_nat_mul_two_pi]
    have hw : S.rimAngle (u + l + 1) ∉ S.window l :=
      S.rimAngle_notMem_window_of_le (by linarith) (by rw [hnum] at hu1; linarith)
    exact ⟨by simp [hsin, hw],
      by simp [hsin, show S.rimAngle (u + l + 1) ∉ S.band l from fun h =>
        hw (S.band_subset_window l h)]⟩

variable [T2Space M]

/-- **The split along the pushed tubed surface.** -/
def tubeSplit {l : ℕ} (hl : Odd l) (hn : 2 ≤ S.num) : Split M where
  pieceOne := S.pushedOne l
  pieceTwo := S.pushedTwo l
  isClosed_pieceOne := S.isClosed_pushedOne l
  isClosed_pieceTwo := S.isClosed_pushedTwo l
  union_eq_univ := S.pushedOne_union_pushedTwo hl
  num := S.num - 1
  num_pos := by omega
  collar := S.collar ∘ Prod.map (Prod.map id (S.tubeTurn l hn)) lowHeight
  isOpenEmbedding_collar := S.isOpenEmbedding_collar.comp
    ((IsOpenEmbedding.id.prodMap (S.tubeTurn l hn).isOpenEmbedding).prodMap
      isOpenEmbedding_lowHeight)
  collar_mem_pieceOne q := by
    refine (S.collar_mem_pushedOne l _).trans ?_
    simp only [Prod.map_fst, Prod.map_snd, lowHeight_lt_one, and_true]
    exact (S.tubeTurn_sides hl hn q.1.2).1
  collar_mem_pieceTwo q := by
    refine (S.collar_mem_pushedTwo l _).trans ?_
    simp only [Prod.map_fst, Prod.map_snd, (lowHeight_lt_one q.2).le, and_true]
    exact (S.tubeTurn_sides hl hn q.1.2).2

variable {l : ℕ} (hl : Odd l) (hn : 2 ≤ S.num)

/-- The surface is the pushed tubed surface. -/
theorem tubeSplit_surface : (S.tubeSplit hl hn).surface = S.pushedTube l := rfl

/-- The torus is that of the split in the new angle. -/
theorem tubeSplit_torus (q : Circle × Circle) :
    (S.tubeSplit hl hn).torus q = S.torus (q.1, S.tubeTurn l hn q.2) := by
  show S.collar ((_, _), lowHeight 0) = _
  rw [show lowHeight 0 = 0 by simp [lowHeight]]
  rfl

/-- **The torus is turned by a homeomorphism deformed to the identity.** -/
theorem exists_tubeSplit_torus : ∃ Ψ : Circle × Circle ≃ₜ Circle × Circle,
    (∀ q, (S.tubeSplit hl hn).torus q = S.torus (Ψ q)) ∧
      (Ψ : C(Circle × Circle, Circle × Circle)).Homotopic (ContinuousMap.id _) := by
  refine ⟨(Homeomorph.refl Circle).prodCongr (S.tubeTurn l hn), S.tubeSplit_torus hl hn, ?_⟩
  exact (ContinuousMap.Homotopic.refl ContinuousMap.fst).prodMk
    ((mergeTurn_homotopic (show 0 < S.num - 1 by omega) l).comp
      (ContinuousMap.Homotopic.refl ContinuousMap.snd))

theorem range_tubeSplit_torus : range (S.tubeSplit hl hn).torus = range S.torus := by
  obtain ⟨Ψ, hΨ, -⟩ := S.exists_tubeSplit_torus hl hn
  rw [show ((S.tubeSplit hl hn).torus : Circle × Circle → M) = S.torus ∘ Ψ from funext hΨ,
    Ψ.surjective.range_comp]

/-- **The circles are those off the tube.** -/
theorem tubeSplit_circle {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ 2 * (S.num - 1)) :
    (S.tubeSplit hl hn).circle k = S.circle (k + l + 1) := by
  ext u
  show (S.tubeSplit hl hn).torus (u, unitAngle (S.num - 1) k) = _
  rw [tubeSplit_torus, tubeTurn_unitAngle, mergeAngle_of_one_le (by omega) l
    (by exact_mod_cast h1) (by exact_mod_cast hk), show ((k : ℝ) + l + 1) = ((k + l + 1 : ℕ) : ℝ)
      by push_cast; ring]
  rfl

/-- **The surface is flat off the collar.** -/
theorem tubeSplit_flat (hbd : range S.torus = TopManifold.boundary 3 M)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0)) :
    ∀ n ∈ (S.tubeSplit hl hn).surface, n ∉ range (S.tubeSplit hl hn).collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ (S.tubeSplit hl hn).pieceOne ↔ 0 ≤ (Φ y).2) ∧
          (y ∈ (S.tubeSplit hl hn).pieceTwo ↔ (Φ y).2 ≤ 0) := by
  intro x hx hxc
  obtain ⟨c, hxs, hc⟩ := S.exists_pushed_chart hl hflat hx
  have hpos : 0 < (c x).1.1 0 := (c x).1.2.lt_of_ne fun h => hxc <| by
    have hb : x ∈ range S.torus := by
      rw [hbd]
      exact ⟨c.transHomeomorph Canon.halfSpaceProdLine, hxs,
        (Canon.halfSpaceProdLine_apply_zero (c x)).trans h.symm⟩
    rw [← S.range_tubeSplit_torus hl hn] at hb
    obtain ⟨q, hq⟩ := hb
    exact ⟨(q, 0), hq⟩
  let half := (Canon.euclideanToHalfSpace (n := 2)).prod (OpenPartialHomeomorph.refl ℝ)
  exact ⟨c.trans half.symm, ⟨hxs, hpos, trivial⟩, fun y hy => hc y hy.1⟩

end Split

end CyclicSurgery

end
