import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Straightening a channel

In a handle with radial levels a child meets the rest along a bent face: the floor of a channel
and the parts of its two walls below the floor.  In coordinates along the channel `(s, y)` and
across the stage `(R, U)`, with `R` towards the child, the floor is `R = max (1 / 2) |U|` over
`|y| < 1`.  A homeomorphism of compact support, repeated along the channel, makes this face the
square at `R = 1` with the coordinates of the child, and turns it along the channel as prescribed.

## Main definitions

* `DiscEmbedding.StageEmbedding.straighten`: the homeomorphism.

## Main results

* `DiscEmbedding.StageEmbedding.straighten_attach`: the bent face goes to the square.
* `DiscEmbedding.StageEmbedding.straighten_fst_le`: nothing else crosses it.
-/

open Set Function Complex Filter
open scoped Topology

noncomputable section

namespace DiscEmbedding.StageEmbedding

/-- A continuous real function at bounded distance from the identity is onto. -/
theorem surjective_of_abs_sub_le {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (h : ∀ t, |g t - t| ≤ C) : Surjective g := fun a => by
  have h1 := abs_le.1 (h (a - C))
  have h2 := abs_le.1 (h (a + C))
  have hC : 0 ≤ C := (abs_nonneg _).trans (h 0)
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show a - C ≤ a + C by linarith) hg.continuousOn
    (show a ∈ Icc (g (a - C)) (g (a + C)) from ⟨by linarith, by linarith⟩)
  exact ⟨t, ht⟩

/-- A continuous family of strictly increasing functions of the line onto itself, as a
homeomorphism preserving the parameter. -/
def fibreHomeomorph {X : Type*} [TopologicalSpace X] (f : X → ℝ → ℝ)
    (hf : Continuous fun q : X × ℝ => f q.1 q.2) (hm : ∀ x, StrictMono (f x))
    (hs : ∀ x, Surjective (f x)) : X × ℝ ≃ₜ X × ℝ where
  toFun q := (q.1, f q.1 q.2)
  invFun q := (q.1, surjInv (hs q.1) q.2)
  left_inv q := Prod.ext rfl ((hm q.1).injective (surjInv_eq (hs q.1) _))
  right_inv q := Prod.ext rfl (surjInv_eq (hs q.1) _)
  continuous_toFun := continuous_fst.prodMk hf
  continuous_invFun := by
    refine continuous_fst.prodMk ?_
    rw [continuous_iff_continuousAt]
    intro q
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have h1 : f q.1 a < q.2 := by simpa [surjInv_eq (hs q.1)] using hm q.1 ha
      have hc : Continuous fun p : X × ℝ => f p.1 a :=
        hf.comp (continuous_fst.prodMk continuous_const)
      filter_upwards [(isOpen_lt hc continuous_snd).mem_nhds
        (show q ∈ {p : X × ℝ | f p.1 a < p.2} from h1)] with p hp
      have hp : f p.1 a < p.2 := hp
      exact (hm p.1).lt_iff_lt.1 (hp.trans_eq (surjInv_eq (hs p.1) _).symm)
    · have h1 : q.2 < f q.1 a := by simpa [surjInv_eq (hs q.1)] using hm q.1 ha
      have hc : Continuous fun p : X × ℝ => f p.1 a :=
        hf.comp (continuous_fst.prodMk continuous_const)
      filter_upwards [(isOpen_lt continuous_snd hc).mem_nhds
        (show q ∈ {p : X × ℝ | p.2 < f p.1 a} from h1)] with p hp
      have hp : p.2 < f p.1 a := hp
      exact (hm p.1).lt_iff_lt.1 ((surjInv_eq (hs p.1) p.2).trans_lt hp)

/-- The third of four real coordinates of `ℂ × ℂ` as the last. -/
def lastRe : ℂ × ℂ ≃ₜ (ℝ × ℝ × ℝ) × ℝ where
  toFun p := ((p.1.re, p.1.im, p.2.im), p.2.re)
  invFun q := ((q.1.1 : ℂ) + q.1.2.1 * I, (q.2 : ℂ) + q.1.2.2 * I)
  left_inv p := Prod.ext (Complex.ext (by simp) (by simp)) (Complex.ext (by simp) (by simp))
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The second of four real coordinates of `ℂ × ℂ` as the last. -/
def lastIm : ℂ × ℂ ≃ₜ (ℝ × ℂ) × ℝ where
  toFun p := ((p.1.re, p.2), p.1.im)
  invFun q := ((q.1.1 : ℂ) + q.2 * I, q.1.2)
  left_inv p := Prod.ext (Complex.ext (by simp) (by simp)) rfl
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The first of four real coordinates of `ℂ × ℂ` as the last. -/
def lastAlong : ℂ × ℂ ≃ₜ (ℝ × ℂ) × ℝ where
  toFun p := ((p.1.im, p.2), p.1.re)
  invFun q := ((q.2 : ℂ) + q.1.1 * I, q.1.2)
  left_inv p := Prod.ext (Complex.ext (by simp) (by simp)) rfl
  right_inv q := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- How much of the width is left at a point. -/
def width (R U : ℝ) : ℝ := min 1 (max (max (1 / 2) |U|) (max R (1 - 2 * R)))

/-- The bump `y` on `[-1, 1]`, falling linearly to `0` at `±2`. -/
def hat (y : ℝ) : ℝ := 2 * max (-1) (min y 1) - max (-2) (min y 2)

/-- The depth of the floor under a point of the narrowed channel. -/
def floorDepth (Y U : ℝ) : ℝ := min 1 (max (max (1 / 2) |U|) |Y|)

/-- The tent with value `1` at `σ`, supported on `[0, 2]`. -/
def tent (σ R : ℝ) : ℝ := max 0 (min (R / σ) ((2 - R) / (2 - σ)))

/-- How far the turn along the channel has been made at a point. -/
def turned (Y R U : ℝ) : ℝ :=
  max 0 (min 1 (min (2 - |Y|) (min (2 - |U|) (min (4 / 3 * R - 1 / 3) (2 - R)))))

theorem width_mem (R U : ℝ) : width R U ∈ Icc (1 / 2 : ℝ) 1 :=
  ⟨le_min (by norm_num) (le_max_of_le_left (le_max_left _ _)), min_le_left _ _⟩

theorem floorDepth_mem (Y U : ℝ) : floorDepth Y U ∈ Icc (1 / 2 : ℝ) 1 :=
  ⟨le_min (by norm_num) (le_max_of_le_left (le_max_left _ _)), min_le_left _ _⟩

theorem turned_mem (Y R U : ℝ) : turned Y R U ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem abs_hat_le (y : ℝ) : |hat y| ≤ 1 := by
  rw [hat, abs_le]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem hat_of_abs_le {y : ℝ} (h : |y| ≤ 1) : hat y = y := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [hat, min_eq_left h2, max_eq_right h1, min_eq_left (by linarith), max_eq_right (by linarith)]
  ring

theorem hat_of_le_abs {y : ℝ} (h : 2 ≤ |y|) : hat y = 0 := by
  rw [hat]
  rcases le_abs.1 h with h | h
  · rw [min_eq_right (by linarith), max_eq_right (by norm_num), min_eq_right h,
      max_eq_right (by norm_num)]
    ring
  · rw [min_eq_left (by linarith : y ≤ 1), max_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_left (by linarith)]
    ring

/-- Narrowing keeps the order of the line. -/
theorem strictMono_narrow {k : ℝ} (hk : k ∈ Icc (1 / 2 : ℝ) 1) :
    StrictMono fun y => y - (1 - k) * hat y := fun a b hab => by
  have hd : hat b - hat a ≤ b - a := by
    simp only [hat, max_def, min_def]
    split_ifs <;> linarith
  have h1 : (1 - k) * (hat b - hat a) ≤ (1 - k) * (b - a) :=
    mul_le_mul_of_nonneg_left hd (by linarith [hk.2])
  show a - (1 - k) * hat a < b - (1 - k) * hat b
  nlinarith [hk.1]

theorem tent_eq_one {σ : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 1) : tent σ σ = 1 := by
  rw [tent, div_self (by linarith [hσ.1]), div_self (by linarith [hσ.2]), min_self,
    max_eq_right zero_le_one]

theorem tent_eq_zero {σ R : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 1) (h : R ≤ 0 ∨ 2 ≤ R) :
    tent σ R = 0 := by
  refine max_eq_left ?_
  rcases h with h | h
  · exact min_le_of_left_le (div_nonpos_of_nonpos_of_nonneg h (by linarith [hσ.1]))
  · exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hσ.2]))

theorem tent_mem {σ : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 1) (R : ℝ) : tent σ R ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  rcases le_total R σ with h | h
  · exact min_le_of_left_le ((div_le_one (by linarith [hσ.1])).2 h)
  · exact min_le_of_right_le ((div_le_one (by linarith [hσ.2])).2 (by linarith))

/-- Deepening keeps the order of the line. -/
theorem strictMono_deepen {σ : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 1) :
    StrictMono fun R => R + (1 - σ) * tent σ R := fun a b hab => by
  have h2σ : 0 < 2 - σ := by linarith [hσ.2]
  -- the tent falls at most as fast as `1 / (2 - σ)`
  have hd : tent σ a - tent σ b ≤ (b - a) / (2 - σ) := by
    have hpos : 0 ≤ (b - a) / (2 - σ) := div_nonneg (by linarith) h2σ.le
    have e : (2 - a) / (2 - σ) = (2 - b) / (2 - σ) + (b - a) / (2 - σ) := by ring
    have hσ0 : a / σ ≤ b / σ := div_le_div_of_nonneg_right hab.le (by linarith [hσ.1])
    simp only [tent, max_def, min_def]
    split_ifs <;> linarith
  have h1 : (1 - σ) * (tent σ a - tent σ b) ≤ (1 - σ) * ((b - a) / (2 - σ)) :=
    mul_le_mul_of_nonneg_left hd (by linarith [hσ.2])
  have h2 : (1 - σ) * ((b - a) / (2 - σ)) < b - a := by
    rw [mul_div_assoc', div_lt_iff₀ h2σ]
    nlinarith
  show a + (1 - σ) * tent σ a < b + (1 - σ) * tent σ b
  linarith

/-- Narrowing the channel to the width of its face. -/
def narrow : ℂ × ℂ ≃ₜ ℂ × ℂ :=
  lastIm.trans ((fibreHomeomorph (fun x y => y - (1 - width x.2.re x.2.im) * hat y)
    (by unfold width hat; fun_prop) (fun x => strictMono_narrow (width_mem _ _))
    fun x => surjective_of_abs_sub_le (C := 1) (by unfold hat; fun_prop) fun y => by
      have h1 := width_mem x.2.re x.2.im
      rw [sub_sub_cancel_left, abs_neg, abs_mul]
      exact mul_le_one₀ (abs_le.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩) (abs_nonneg _)
        (abs_hat_le y)).trans lastIm.symm)

/-- Deepening the channel to one level. -/
def deepen : ℂ × ℂ ≃ₜ ℂ × ℂ :=
  lastRe.trans ((fibreHomeomorph
    (fun x R => R + (1 - floorDepth x.2.1 x.2.2) * tent (floorDepth x.2.1 x.2.2) R)
    (by
      have hc : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => floorDepth q.1.2.1 q.1.2.2 := by
        unfold floorDepth; fun_prop
      refine continuous_snd.add ((continuous_const.sub hc).mul ?_)
      unfold tent
      exact continuous_const.max ((continuous_snd.div hc fun q => by
        linarith [(floorDepth_mem q.1.2.1 q.1.2.2).1]).min
        ((continuous_const.sub continuous_snd).div (continuous_const.sub hc) fun q => by
          linarith [(floorDepth_mem q.1.2.1 q.1.2.2).2])))
    (fun x => strictMono_deepen (floorDepth_mem _ _))
    fun x => surjective_of_abs_sub_le (C := 1) (by unfold tent; fun_prop) fun R => by
      have h1 := floorDepth_mem x.2.1 x.2.2
      have h2 := tent_mem h1 R
      rw [add_sub_cancel_left, abs_mul]
      exact mul_le_one₀ (abs_le.2 ⟨by linarith [h1.2], by linarith [h1.1]⟩) (abs_nonneg _)
        (abs_le.2 ⟨by linarith [h2.1], h2.2⟩)).trans lastRe.symm)

variable (L : ℝ → ℝ) (hL : Continuous L) (hLm : StrictMono L) (hL1 : ∀ t, L (t + 1) = L t + 1)

include hL hL1 in
theorem exists_abs_sub_le : ∃ C, ∀ t, |L t - t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun t => L t - t) (hL.sub continuous_id).continuousOn
  have hper : Periodic (fun t => L t - t) 1 := fun t => by simp [hL1]
  refine ⟨C, fun t => ?_⟩
  obtain ⟨u, hu, he⟩ := hper.exists_mem_Ico₀ one_pos t
  calc |L t - t| = |L u - u| := by rw [show L t - t = L u - u from he]
    _ ≤ C := by simpa using hC u (Ico_subset_Icc_self hu)

/-- Turning along the channel, by `L` at the face. -/
def turnAlong : ℂ × ℂ ≃ₜ ℂ × ℂ :=
  lastAlong.trans ((fibreHomeomorph
    (fun x s => (1 - turned x.1 x.2.re x.2.im) * s + turned x.1 x.2.re x.2.im * L s)
    (by
      have hc : Continuous fun q : (ℝ × ℂ) × ℝ => turned q.1.1 q.1.2.re q.1.2.im := by
        unfold turned; fun_prop
      exact ((continuous_const.sub hc).mul continuous_snd).add (hc.mul (hL.comp continuous_snd)))
    (fun x a b hab => by
      have h1 := turned_mem x.1 x.2.re x.2.im
      have h2 := hLm hab
      show _ * a + _ * L a < _ * b + _ * L b
      rcases h1.1.eq_or_lt with h | h
      · rw [← h]; linarith
      · nlinarith [h1.2])
    fun x => by
      obtain ⟨C, hC⟩ := exists_abs_sub_le L hL hL1
      refine surjective_of_abs_sub_le (C := C) (by fun_prop) fun s => ?_
      have h1 := turned_mem x.1 x.2.re x.2.im
      rw [show (1 - turned x.1 x.2.re x.2.im) * s + turned x.1 x.2.re x.2.im * L s - s =
        turned x.1 x.2.re x.2.im * (L s - s) by ring, abs_mul, abs_of_nonneg h1.1]
      exact (mul_le_mul_of_nonneg_right h1.2 (abs_nonneg _)).trans_eq (one_mul _) |>.trans (hC s))
    |>.trans lastAlong.symm)

/-- The straightening of a channel, turning by `L` along the face. -/
def straighten : ℂ × ℂ ≃ₜ ℂ × ℂ := (narrow.trans deepen).trans (turnAlong L hL hLm hL1)

theorem narrow_apply (p : ℂ × ℂ) : narrow p =
    ((p.1.re : ℂ) + (p.1.im - (1 - width p.2.re p.2.im) * hat p.1.im : ℝ) * I, p.2) := by
  simp [narrow, fibreHomeomorph, lastIm]

theorem deepen_apply (p : ℂ × ℂ) : deepen p =
    ((p.1.re : ℂ) + p.1.im * I, ((p.2.re + (1 - floorDepth p.1.im p.2.im) *
      tent (floorDepth p.1.im p.2.im) p.2.re : ℝ) : ℂ) + p.2.im * I) := by
  simp [deepen, fibreHomeomorph, lastRe]

theorem turnAlong_apply (p : ℂ × ℂ) : turnAlong L hL hLm hL1 p =
    ((((1 - turned p.1.im p.2.re p.2.im) * p.1.re + turned p.1.im p.2.re p.2.im * L p.1.re : ℝ) : ℂ)
      + p.1.im * I, p.2) := by
  simp [turnAlong, fibreHomeomorph, lastAlong]

theorem narrow_of_outside {p : ℂ × ℂ}
    (h : p.2.re ≤ 0 ∨ 2 ≤ p.2.re ∨ 2 ≤ |p.1.im| ∨ 2 ≤ |p.2.im|) : narrow p = p := by
  have h1 : width p.2.re p.2.im = 1 ∨ hat p.1.im = 0 := by
    rcases h with h | h | h | h
    · exact Or.inl (min_eq_left (le_max_of_le_right (le_max_of_le_right (by linarith))))
    · exact Or.inl (min_eq_left (le_max_of_le_right (le_max_of_le_left (by linarith))))
    · exact Or.inr (hat_of_le_abs h)
    · exact Or.inl (min_eq_left (le_max_of_le_left (le_max_of_le_right (by linarith))))
  rw [narrow_apply]
  refine Prod.ext (Complex.ext (by simp) ?_) rfl
  rcases h1 with h1 | h1 <;> simp [h1]

theorem deepen_of_outside {p : ℂ × ℂ}
    (h : p.2.re ≤ 0 ∨ 2 ≤ p.2.re ∨ 2 ≤ |p.1.im| ∨ 2 ≤ |p.2.im|) : deepen p = p := by
  have h1 : floorDepth p.1.im p.2.im = 1 ∨ tent (floorDepth p.1.im p.2.im) p.2.re = 0 := by
    rcases h with h | h | h | h
    · exact Or.inr (tent_eq_zero (floorDepth_mem _ _) (Or.inl h))
    · exact Or.inr (tent_eq_zero (floorDepth_mem _ _) (Or.inr h))
    · exact Or.inl (min_eq_left (le_max_of_le_right (by linarith)))
    · exact Or.inl (min_eq_left (le_max_of_le_left (le_max_of_le_right (by linarith))))
  rw [deepen_apply]
  refine Prod.ext (Complex.ext (by simp) (by simp)) (Complex.ext ?_ (by simp))
  rcases h1 with h1 | h1 <;> simp [h1]

theorem turnAlong_of_outside {p : ℂ × ℂ}
    (h : p.2.re ≤ 0 ∨ 2 ≤ p.2.re ∨ 2 ≤ |p.1.im| ∨ 2 ≤ |p.2.im|) :
    turnAlong L hL hLm hL1 p = p := by
  have h1 : turned p.1.im p.2.re p.2.im = 0 := by
    refine max_eq_left (min_le_of_right_le ?_)
    rcases h with h | h | h | h
    · exact min_le_of_right_le (min_le_of_right_le (min_le_of_left_le (by linarith)))
    · exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (by linarith)))
    · exact min_le_of_left_le (by linarith)
    · exact min_le_of_right_le (min_le_of_left_le (by linarith))
  rw [turnAlong_apply]
  refine Prod.ext (Complex.ext ?_ (by simp)) rfl
  simp [h1]

/-- The straightening is supported near the channel, on the side of the child. -/
theorem straighten_of_outside {p : ℂ × ℂ}
    (h : p.2.re ≤ 0 ∨ 2 ≤ p.2.re ∨ 2 ≤ |p.1.im| ∨ 2 ≤ |p.2.im|) :
    straighten L hL hLm hL1 p = p := by
  simp only [straighten, Homeomorph.trans_apply]
  rw [narrow_of_outside h, deepen_of_outside h, turnAlong_of_outside L hL hLm hL1 h]

include hL1 in
/-- The turn commutes with whole turns. -/
theorem L_add_int (t : ℝ) (n : ℤ) : L (t + n) = L t + n := by
  have hper : Periodic (fun t => L t - t) 1 := fun t => by simp [hL1]
  have := hper.int_mul n t
  simp only [mul_one] at this
  linarith

/-- The straightening repeats along the channel. -/
theorem straighten_add (p : ℂ × ℂ) (n : ℤ) :
    straighten L hL hLm hL1 (p.1 + n, p.2) =
      ((straighten L hL hLm hL1 p).1 + n, (straighten L hL hLm hL1 p).2) := by
  have h1 : narrow (p.1 + n, p.2) = ((narrow p).1 + n, (narrow p).2) := by
    simp [narrow_apply]; ring
  have h2 : ∀ q : ℂ × ℂ, deepen (q.1 + n, q.2) = ((deepen q).1 + n, (deepen q).2) := fun q => by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp [deepen_apply]
  have h3 : ∀ q : ℂ × ℂ, turnAlong L hL hLm hL1 (q.1 + n, q.2) =
      ((turnAlong L hL hLm hL1 q).1 + n, (turnAlong L hL hLm hL1 q).2) := fun q => by
    simp [turnAlong_apply, L_add_int L hL1]; ring
  simp only [straighten, Homeomorph.trans_apply]
  rw [h1, h2, h3]

/-- **The face is straightened**: the point of the bent face with the coordinates `(Y, U)` of the
child goes to that point of the square at level `1`, turned by `L`. -/
theorem straighten_attach (s : ℝ) {Y U : ℝ} (hY : |Y| ≤ 1) (hU : |U| ≤ 1) :
    straighten L hL hLm hL1 ((s : ℂ) + (Y / max (1 / 2) (max |Y| |U|) : ℝ) * I,
      ((max (1 / 2) (max |Y| |U|) : ℝ) : ℂ) + U * I) =
      ((L s : ℂ) + Y * I, 1 + U * I) := by
  set r := max (1 / 2) (max |Y| |U|)
  have hr : 1 / 2 ≤ r ∧ r ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) (max_le hY hU)⟩
  have hYr : |Y| ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hUr : |U| ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  have hw : width r U = r := by
    rw [width, max_eq_left (show 1 - 2 * r ≤ r by linarith), max_eq_right (max_le hr.1 hUr),
      min_eq_right hr.2]
  have hy : hat (Y / r) = Y / r := hat_of_abs_le (by
    rw [abs_div, abs_of_pos (by linarith : 0 < r), div_le_one (by linarith)]
    exact hYr)
  have hd : floorDepth Y U = r := by
    rw [floorDepth, show max (max (1 / 2) |U|) |Y| = r by
      rw [max_assoc, max_comm |U| |Y|], min_eq_right hr.2]
  have h1 : narrow ((s : ℂ) + (Y / r : ℝ) * I, (r : ℂ) + U * I) =
      ((s : ℂ) + Y * I, (r : ℂ) + U * I) := by
    rw [narrow_apply]
    refine Prod.ext (Complex.ext (by simp) ?_) rfl
    simp [hw, hy]
    rw [show Y / r - (1 - r) * (Y / r) = r * (Y / r) by ring,
      mul_div_cancel₀ Y (by linarith : r ≠ 0)]
  have h2 : deepen ((s : ℂ) + Y * I, (r : ℂ) + U * I) = ((s : ℂ) + Y * I, 1 + U * I) := by
    rw [deepen_apply]
    refine Prod.ext (Complex.ext (by simp) (by simp)) (Complex.ext ?_ (by simp))
    simp [hd, tent_eq_one (σ := r) ⟨hr.1, hr.2⟩]
  have h3 : turnAlong L hL hLm hL1 ((s : ℂ) + Y * I, 1 + U * I) =
      ((L s : ℂ) + Y * I, 1 + U * I) := by
    have ht : turned Y 1 U = 1 := by
      rw [turned, max_eq_right (le_min zero_le_one (le_min (by linarith)
        (le_min (by linarith) (le_min (by norm_num) (by norm_num)))))]
      exact min_eq_left (le_min (by linarith) (le_min (by linarith)
        (le_min (by norm_num) (by norm_num))))
    rw [turnAlong_apply]
    refine Prod.ext (Complex.ext ?_ (by simp)) rfl
    simp [ht]
  simp only [straighten, Homeomorph.trans_apply]
  rw [h1, h2, h3]

/-- **Only the channel crosses the face**: a point at most `1` towards the child, outside the open
channel, stays there. -/
theorem straighten_fst_le {p : ℂ × ℂ} (hR : p.2.re ≤ 1)
    (hch : 1 ≤ |p.1.im| ∨ p.2.re ≤ max (1 / 2) |p.2.im|) :
    (straighten L hL hLm hL1 p).2.re ≤ 1 := by
  set y := p.1.im with hy
  set R := p.2.re with hRdef
  set U := p.2.im with hUdef
  set Y := y - (1 - width R U) * hat y with hYdef
  have he : (straighten L hL hLm hL1 p).2.re =
      R + (1 - floorDepth Y U) * tent (floorDepth Y U) R := by
    simp only [straighten, Homeomorph.trans_apply, narrow_apply, deepen_apply, turnAlong_apply]
    simp [hYdef, hy, hRdef, hUdef]
  have hσ := floorDepth_mem Y U
  set σ := floorDepth Y U with hσdef
  have hRσ : R ≤ σ := by
    rw [hσdef, floorDepth]
    refine le_min hR ?_
    rcases hch with hch | hch
    · refine le_max_of_le_right ?_
      -- beyond the walls the narrowed place is at least `min 1 R` away
      have hk := width_mem R U
      have hkR : R ≤ width R U := le_min hR (le_max_of_le_right (le_max_left _ _))
      have hmono := strictMono_narrow hk
      rcases le_abs.1 hch with h | h
      · have := hmono.monotone h
        simp only [hat_of_abs_le (show |(1 : ℝ)| ≤ 1 by simp), mul_one] at this
        exact (show R ≤ Y by rw [hYdef]; linarith).trans (le_abs_self _)
      · have := hmono.monotone (show y ≤ -1 by linarith)
        simp only [hat_of_abs_le (show |(-1 : ℝ)| ≤ 1 by simp), mul_neg, mul_one] at this
        exact (show R ≤ -Y by rw [hYdef]; linarith).trans (neg_le_abs _)
    · exact le_max_of_le_left hch
  rw [he]
  have ht := tent_mem hσ R
  have := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 1 - σ by linarith [hσ.2])
  linarith

/-- The middle of the channel is stretched from the half level to the level, and turned onto
itself. -/
theorem exists_straighten_eq (t : ℝ) {R : ℝ} (hR : R ∈ Icc (0 : ℝ) (1 / 2)) :
    ∃ t' : ℝ, straighten L hL hLm hL1 ((t' : ℂ), (R : ℂ)) = ((t : ℂ), ((2 * R : ℝ) : ℂ)) := by
  set q := (turnAlong L hL hLm hL1).symm ((t : ℂ), ((2 * R : ℝ) : ℂ))
  have hq : turnAlong L hL hLm hL1 q = ((t : ℂ), ((2 * R : ℝ) : ℂ)) :=
    Homeomorph.apply_symm_apply _ _
  rw [turnAlong_apply] at hq
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hq
  have hY : q.1.im = 0 := by simpa using congrArg Complex.im h1
  refine ⟨q.1.re, ?_⟩
  have hn : narrow ((q.1.re : ℂ), (R : ℂ)) = ((q.1.re : ℂ), (R : ℂ)) := by
    rw [narrow_apply]
    simp [hat]
  have hd : deepen ((q.1.re : ℂ), (R : ℂ)) = ((q.1.re : ℂ), ((2 * R : ℝ) : ℂ)) := by
    have hf : floorDepth 0 0 = 1 / 2 := by norm_num [floorDepth]
    have ht : tent (1 / 2) R = 2 * R := by
      rw [tent, min_eq_left, max_eq_right] <;>
        first
        | (rw [div_le_iff₀ (by norm_num), div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
           nlinarith [hR.1, hR.2])
        | (rw [le_div_iff₀ (by norm_num)]; linarith [hR.1])
        | ring
    rw [deepen_apply]
    simp only [ofReal_re, ofReal_im, hf, ht]
    refine Prod.ext (by simp) ?_
    push_cast
    ring
  simp only [straighten, Homeomorph.trans_apply, hn, hd]
  rw [show ((q.1.re : ℂ), ((2 * R : ℝ) : ℂ)) = q from
    Prod.ext (Complex.ext rfl (by simp [hY])) h2.symm]
  exact Homeomorph.apply_symm_apply _ _

end DiscEmbedding.StageEmbedding
