/-
The surface of saddles and twisted strips swept through a four-strand plat.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Chessboard.Profile
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatTwistWord
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The swept surface

In coordinates `(x, y, u)` the standard surface is cut out by the equation
`A (1 - x²) = B (1 - y²)`, `A + B = 1`, `A - B` the height profile, and the rim inequality.  Its
sections are pairs of arcs that join the points `(± 1, ± 1)`, horizontally where the profile is
`-1`, vertically where it is `1`, and cross at the saddles.  Turning one of the two strips between
the saddles `i` and `i + 1` through `c i` half turns gives the surface
`Knot.SliceRibbon.Lisca.Chessboard.surface`; its edge is a plat.

## Main results

* `Knot.SliceRibbon.Lisca.Chessboard.mem_surface_iff_of_slab`: between two saddles the surface is
  the standard one moved by a diffeomorphism of space.
* `Knot.SliceRibbon.Lisca.Chessboard.mem_surface_iff_of_notMem`: off the twisted slabs it is the
  standard one.
-/

open scoped ContDiff Manifold Topology
open Set Real
open Canon.PlatModel (twistTurn bandCentre)

noncomputable section

namespace Knot.SliceRibbon.Lisca.Chessboard

variable {n : ℕ} {c : Fin n → ℤ}

/-! ### The standard surface -/

/-- Whether the strips between the saddles `i` and `i + 1` are the horizontal ones. -/
def bandSide (n i : ℕ) : Bool := decide (Even (n - i))

/-- The change of heights to those of the plat: `0` goes above the twists. -/
def platHeight (n : ℕ) (u : ℝ) : ℝ := (u - (n + 1)) / (5 * (n + 2))

/-- The fall of the cups of a plat at a height of the plat. -/
def cupFall (z : ℝ) : ℝ := 1 - Canon.PlatModel.verticalStretch z ^ 2 * (1 - z ^ 2)

/-- The equation of the standard surface. -/
def level (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 + pattern n (p 2)) / 2 * (1 - p 0 ^ 2) - (1 - pattern n (p 2)) / 2 * (1 - p 1 ^ 2)

/-- The function that is negative on the surface and zero on its edge. -/
def rim (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 0 ^ 2 + p 1 ^ 2 + cupFall
    (platHeight n (p 2)) - 2

/-- The standard surface. -/
def standardSurface (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) := {p | level n p = 0 ∧ rim n p ≤ 0}

/-- The edge of the standard surface. -/
def standardEdge (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) := {p | level n p = 0 ∧ rim n p = 0}

theorem contDiff_cupFall : ContDiff ℝ ∞ cupFall :=
  contDiff_const.sub ((Canon.PlatModel.contDiff_verticalStretch.pow 2).mul (by fun_prop))

theorem contDiff_platHeight (n : ℕ) : ContDiff ℝ ∞ (platHeight n) :=
  (contDiff_id.sub contDiff_const).div_const _

theorem contDiff_level (n : ℕ) : ContDiff ℝ ∞ (level n) := by
  have h : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => pattern n (p 2) :=
    (contDiff_pattern n).comp (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2) (by fun_prop)
  unfold level
  fun_prop

theorem contDiff_rim (n : ℕ) : ContDiff ℝ ∞ (rim n) := by
  have h : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => cupFall (platHeight n (p 2)) :=
    (contDiff_cupFall.comp (contDiff_platHeight n)).comp
        (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2) (by fun_prop)
  unfold rim
  fun_prop

theorem cupFall_of_abs_le {z : ℝ} (h : |z| ≤ 1 / 4) : cupFall z = 0 := by
  rw [cupFall, Canon.PlatModel.verticalStretch_sq h, sub_self]

theorem cupFall_of_half_le {z : ℝ} (h : 1 / 2 ≤ |z|) : cupFall z = z ^ 2 := by
  have hz : Canon.PlatModel.heightCutoff (z ^ 2) = 0 := by
    rw [Canon.PlatModel.heightCutoff, smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs z, abs_nonneg z]) (by norm_num)),
      mul_zero]
  simp [cupFall, Canon.PlatModel.verticalStretch, hz]

theorem cupFall_nonneg (z : ℝ) : 0 ≤ cupFall z := by
  have h := Canon.PlatModel.one_sub_heightCutoff_pos z
  have hc : Canon.PlatModel.heightCutoff (z ^ 2) ≤ z ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg z) (smoothTransition.le_one _)
  rw [cupFall, Canon.PlatModel.verticalStretch, inv_pow, sq_sqrt h.le, sub_nonneg,
    inv_mul_le_one₀ h]
  linarith

theorem platHeight_le_quarter {u : ℝ} (h : u ∈ Icc (-(3 / 2) : ℝ) (n + 2)) :
    |platHeight n u| ≤ 1 / 4 := by
  have hd : (0 : ℝ) < 5 * (n + 2) := by positivity
  rw [platHeight, abs_div, abs_of_pos hd, div_le_iff₀ hd, abs_le]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor <;> linarith [h.1, h.2]

theorem rim_eq_of_mem_Icc {p : EuclideanSpace ℝ (Fin 3)} (h : p 2 ∈ Icc (-(3 / 2) : ℝ) (n + 2)) :
    rim n p = p 0 ^ 2 + p 1 ^ 2 - 2 := by
  rw [rim, cupFall_of_abs_le (platHeight_le_quarter h), add_zero]

/-- The value of the profile on a band. -/
def sideValue (h : Bool) : ℝ := if h then -1 else 1

theorem neg_neg_one_pow (i : ℕ) : -(-1 : ℝ) ^ i = sideValue (decide (Even i)) := by
  rcases Nat.even_or_odd i with h | h
  · simp [sideValue, h, h.neg_one_pow]
  · simp [sideValue, Nat.not_even_iff_odd.2 h, h.neg_one_pow]

theorem pattern_band {i : ℕ} (hi : i < n) {u : ℝ}
    (hu : u ∈ Icc ((i : ℝ) + 1 / 4) (i + 3 / 4)) : pattern n u = sideValue (bandSide n i) :=
  (pattern_middle hi hu).trans (neg_neg_one_pow _)

/-- The equations of the standard surface in the middle between two saddles. -/
theorem level_rim_band {i : ℕ} (hi : i < n) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 2 ∈ Icc ((i : ℝ) + 1 / 4) (i + 3 / 4)) :
    level n p = (if bandSide n i then p 1 ^ 2 - 1 else 1 - p 0 ^ 2) ∧
      rim n p = p 0 ^ 2 + p 1 ^ 2 - 2 := by
  have hin : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  refine ⟨?_, rim_eq_of_mem_Icc ⟨?_, by linarith [hp.2]⟩⟩
  · rw [level, pattern_band hi hp]
    cases bandSide n i <;> simp [sideValue]
  · linarith [hp.1, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]

/-! ### The half turns -/

/-- The number of half turns between the saddles `i` and `i + 1`. -/
def turns (c : Fin n → ℤ) (i : ℕ) : ℤ := if h : i < n then c ⟨i, h⟩ else 0

theorem turns_of_le {i : ℕ} (h : n ≤ i) : turns c i = 0 := dif_neg (not_lt.2 h)

/-- The progress of the turns at a point of the interval between two saddles. -/
def phase (v : ℝ) : ℝ := smoothTransition (smoothTransition (3 * v - 1))

theorem contDiff_phase : ContDiff ℝ ∞ phase :=
  smoothTransition.contDiff.comp (smoothTransition.contDiff.comp (by fun_prop))

theorem phase_of_le {v : ℝ} (h : v ≤ 1 / 3) : phase v = 0 := by
  rw [phase, smoothTransition.zero_of_nonpos (x := 3 * v - 1) (by linarith), smoothTransition.zero]

theorem phase_of_ge {v : ℝ} (h : 2 / 3 ≤ v) : phase v = 1 := by
  rw [phase, smoothTransition.one_of_one_le (x := 3 * v - 1) (by linarith), smoothTransition.one]

/-- The angle of the turns between the saddles `i` and `i + 1`. -/
def bandTurn (c : Fin n → ℤ) (i : ℕ) (u : ℝ) : ℝ := turns c i * π * phase (u - i)

theorem contDiff_bandTurn (i : ℕ) : ContDiff ℝ ∞ (bandTurn c i) :=
  contDiff_const.mul (contDiff_phase.comp (contDiff_id.sub contDiff_const))

/-- The angle of the turn at a height. -/
def turnAt (c : Fin n → ℤ) (u : ℝ) : ℝ :=
  if 1 / 3 ≤ u - ⌊u⌋₊ ∧ u - ⌊u⌋₊ < 3 / 4 then bandTurn c ⌊u⌋₊ u else 0

/-- The map that undoes the turns. -/
def untwist (n : ℕ) (c : Fin n → ℤ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(twistTurn (bandCentre (bandSide n ⌊p 2⌋₊)) (-turnAt c (p 2)) (p 0, p 1)).1,
    (twistTurn (bandCentre (bandSide n ⌊p 2⌋₊)) (-turnAt c (p 2)) (p 0, p 1)).2, p 2]

/-- The standard surface with the half turns `c` in its strips. -/
def surface (n : ℕ) (c : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin 3)) := untwist n c ⁻¹'
    standardSurface n

/-- The edge of the twisted surface. -/
def edge (n : ℕ) (c : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin 3)) := untwist n c ⁻¹' standardEdge n

@[simp] theorem untwist_apply_two (p : EuclideanSpace ℝ (Fin 3)) : untwist n c p 2 = p 2 := rfl

/-- The diffeomorphism of space that makes the turns between the saddles `i` and `i + 1`. -/
def bandMap (n : ℕ) (c : Fin n → ℤ) (i : ℕ) : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    EuclideanSpace ℝ (Fin 3) where
  toFun p := !₂[(twistTurn (bandCentre (bandSide n i)) (bandTurn c i (p 2)) (p 0, p 1)).1,
    (twistTurn (bandCentre (bandSide n i)) (bandTurn c i (p 2)) (p 0, p 1)).2, p 2]
  invFun p := !₂[(twistTurn (bandCentre (bandSide n i)) (-bandTurn c i (p 2)) (p 0, p 1)).1,
    (twistTurn (bandCentre (bandSide n i)) (-bandTurn c i (p 2)) (p 0, p 1)).2, p 2]
  left_inv p := by
    ext j
    fin_cases j <;> simp [Canon.PlatModel.twistTurn_twistTurn]
  right_inv p := by
    ext j
    fin_cases j <;> simp [Canon.PlatModel.twistTurn_twistTurn]
  contMDiff_toFun := by
    have h : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
        twistTurn (bandCentre (bandSide n i)) (bandTurn c i (p 2)) (p 0, p 1) :=
      (Canon.PlatModel.contDiff_twistTurn _).comp
        (f := fun p : EuclideanSpace ℝ (Fin 3) => (bandTurn c i (p 2), p 0, p 1))
        (((contDiff_bandTurn i).comp (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2)
            (by fun_prop)).prodMk
          (by fun_prop))
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun j => ?_)
    fin_cases j <;> simp
    · exact h.fst
    · exact h.snd
    · fun_prop
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) =>
        twistTurn (bandCentre (bandSide n i)) (-bandTurn c i (p 2)) (p 0, p 1) :=
      (Canon.PlatModel.contDiff_twistTurn _).comp
        (f := fun p : EuclideanSpace ℝ (Fin 3) => (-bandTurn c i (p 2), p 0, p 1))
        ((((contDiff_bandTurn i).neg).comp (f := fun p : EuclideanSpace ℝ (Fin 3) => p 2)
            (by fun_prop)).prodMk
          (by fun_prop))
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun j => ?_)
    fin_cases j <;> simp
    · exact h.fst
    · exact h.snd
    · fun_prop

@[simp] theorem bandMap_apply_two (i : ℕ) (p : EuclideanSpace ℝ (Fin 3)) : bandMap n c i p 2 = p
    2 := rfl

@[simp] theorem bandMap_symm_apply_two (i : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    (bandMap n c i).symm p 2 = p 2 := rfl

/-- Between two saddles the map that undoes the turns is a diffeomorphism. -/
theorem untwist_of_slab {i : ℕ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 2 ∈ Ico (i : ℝ) (i + 3 / 4)) :
    untwist n c p = (bandMap n c i).symm p := by
  have hfl : ⌊p 2⌋₊ = i := (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans hp.1)).2
    ⟨hp.1, by linarith [hp.2]⟩
  have ht : turnAt c (p 2) = bandTurn c i (p 2) := by
    rw [turnAt, hfl]
    split_ifs with h
    · rfl
    · rw [bandTurn, phase_of_le, mul_zero]
      rw [not_and_or] at h
      rcases h with h | h
      · exact (not_le.1 h).le
      · exact absurd (show p 2 - i < 3 / 4 by linarith [hp.2]) h
  rw [untwist, ht, hfl]
  rfl

/-- Between two saddles the surface is the moved standard surface. -/
theorem mem_surface_iff_of_slab {i : ℕ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 2 ∈ Ico (i : ℝ) (i + 3 / 4)) :
    (p ∈ surface n c ↔ p ∈ bandMap n c i '' standardSurface n) ∧
      (p ∈ edge n c ↔ p ∈ bandMap n c i '' standardEdge n) := by
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), p ∈ bandMap n c i '' S ↔ untwist n c p ∈ S :=
      fun S => by
    rw [untwist_of_slab hp]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rwa [Diffeomorph.symm_apply_apply]
    · exact fun h => ⟨_, h, Diffeomorph.apply_symm_apply _ _⟩
  exact ⟨(himg _).symm, (himg _).symm⟩

/-! ### Whole numbers of half turns keep the strips -/

theorem twistTurn_int_mul_pi_band (h : Bool) (k : ℤ) {q : ℝ × ℝ}
    (hq : if h then q.2 ^ 2 = 1 ∧ q.1 ^ 2 ≤ 1 else q.1 ^ 2 = 1 ∧ q.2 ^ 2 ≤ 1) :
    (twistTurn (bandCentre h) (k * π) q).1 ^ 2 = q.1 ^ 2 ∧
      (twistTurn (bandCentre h) (k * π) q).2 ^ 2 = q.2 ^ 2 := by
  have hone : ∀ s : ℝ, s ≤ 5 / 4 → Canon.PlatModel.twistCutoff s = 1 := fun s hs =>
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hzero : ∀ s : ℝ, 2 ≤ s → Canon.PlatModel.twistCutoff s = 0 := fun s hs =>
    smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))
  have hk : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  cases h <;> simp only [if_true, Bool.false_eq_true, if_false] at hq
  · rcases sq_eq_one_iff.1 hq.1 with e | e
    · simp only [twistTurn, bandCentre, Bool.false_eq_true, if_false, sub_zero]
      rw [hone ((q.1 - 1) ^ 2 + q.2 ^ 2) (by rw [e]; linarith [hq.2])]
      simp only [mul_one, cos_int_mul_pi, sin_int_mul_pi, e]
      exact ⟨by norm_num, by linear_combination q.2 ^ 2 * hk⟩
    · simp [twistTurn, bandCentre, hzero ((q.1 - 1) ^ 2 + q.2 ^ 2)
        (by rw [e]; nlinarith)]
  · rcases sq_eq_one_iff.1 hq.1 with e | e
    · simp [twistTurn, bandCentre, hzero (q.1 ^ 2 + (q.2 + 1) ^ 2) (by rw [e]; nlinarith)]
    · simp only [twistTurn, bandCentre, if_true, sub_zero, sub_neg_eq_add]
      rw [hone (q.1 ^ 2 + (q.2 + 1) ^ 2) (by rw [e]; linarith [hq.2])]
      simp only [mul_one, cos_int_mul_pi, sin_int_mul_pi, e]
      exact ⟨by linear_combination q.1 ^ 2 * hk, by norm_num⟩

/-- Whole numbers of half turns keep the standard surface and its edge in the middle between two
saddles. -/
theorem mem_standard_iff_of_turn {i : ℕ} (hi : i < n) (k : ℤ) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p 2 ∈ Icc ((i : ℝ) + 1 / 4) (i + 3 / 4)) {p' : EuclideanSpace ℝ (Fin 3)} (h2 : p' 2 = p 2)
    (h : (p' 0, p' 1) = twistTurn (bandCentre (bandSide n i)) (k * π) (p 0, p 1)) :
    (p' ∈ standardSurface n ↔ p ∈ standardSurface n) ∧
      (p' ∈ standardEdge n ↔ p ∈ standardEdge n) := by
  have back : (p 0, p 1) = twistTurn (bandCentre (bandSide n i)) ((-k : ℤ) * π) (p' 0, p' 1) := by
    rw [h, Canon.PlatModel.twistTurn_twistTurn, Int.cast_neg, neg_mul, neg_add_cancel,
      Canon.PlatModel.twistTurn_zero]
  have key : ∀ (k : ℤ) (p p' : EuclideanSpace ℝ (Fin 3)), p 2 ∈ Icc ((i : ℝ) + 1 / 4) (i + 3 / 4) →
      p' 2 = p 2 →
      (p' 0, p' 1) = twistTurn (bandCentre (bandSide n i)) (k * π) (p 0, p 1) →
      (p ∈ standardSurface n → p' ∈ standardSurface n) ∧
        (p ∈ standardEdge n → p' ∈ standardEdge n) := by
    intro k p p' hp h2 h
    obtain ⟨hl, hr⟩ := level_rim_band hi hp
    obtain ⟨hl', hr'⟩ := level_rim_band hi (p := p') (h2.symm ▸ hp)
    have hsq : level n p = 0 → rim n p ≤ 0 →
        level n p' = level n p ∧ rim n p' = rim n p := fun e1 e2 => by
      rw [hl] at e1
      rw [hr] at e2
      have hcond : if bandSide n i then p 1 ^ 2 = 1 ∧ p 0 ^ 2 ≤ 1
          else p 0 ^ 2 = 1 ∧ p 1 ^ 2 ≤ 1 := by
        rcases Bool.eq_false_or_eq_true (bandSide n i) with hb | hb <;>
          simp only [hb, if_true, Bool.false_eq_true, if_false] at e1 ⊢ <;>
          constructor <;> linarith
      obtain ⟨a, b⟩ := twistTurn_int_mul_pi_band (bandSide n i) k (q := (p 0, p 1)) hcond
      rw [← h] at a b
      rw [hl, hr, hl', hr']
      dsimp only at a b
      rw [a, b]
      exact ⟨rfl, rfl⟩
    exact ⟨fun hm => ⟨(hsq hm.1 hm.2).1.trans hm.1, (hsq hm.1 hm.2).2.trans_le hm.2⟩,
      fun hm => ⟨(hsq hm.1 hm.2.le).1.trans hm.1, (hsq hm.1 hm.2.le).2.trans hm.2⟩⟩
  obtain ⟨a, b⟩ := key k p p' hp h2 h
  obtain ⟨a', b'⟩ := key (-k) p' p (h2.symm ▸ hp) h2.symm back
  exact ⟨⟨a', a⟩, ⟨b', b⟩⟩

/-- Off the slabs in which the strips turn the surface is the standard one. -/
theorem mem_surface_iff_of_notMem {p : EuclideanSpace ℝ (Fin 3)}
    (hp : ∀ i < n, p 2 ∉ Ioo ((i : ℝ) + 1 / 3) (i + 2 / 3)) :
    (p ∈ surface n c ↔ p ∈ standardSurface n) ∧ (p ∈ edge n c ↔ p ∈ standardEdge n) := by
  simp only [surface, edge, mem_preimage]
  have hid : turnAt c (p 2) = 0 → untwist n c p = p := fun h => by
    ext j
    fin_cases j <;> simp [untwist, h]
  by_cases hw : 1 / 3 ≤ p 2 - ⌊p 2⌋₊ ∧ p 2 - ⌊p 2⌋₊ < 3 / 4
  · set i := ⌊p 2⌋₊
    rcases Nat.lt_or_ge i n with hi | hi
    · rcases le_or_gt (p 2 - i) (1 / 3) with h | h
      · rw [hid (by rw [turnAt, if_pos hw, bandTurn, phase_of_le h, mul_zero])]
        exact ⟨Iff.rfl, Iff.rfl⟩
      · have h23 : 2 / 3 ≤ p 2 - i := by
          by_contra hlt
          exact hp i hi ⟨by linarith, by linarith⟩
        refine mem_standard_iff_of_turn hi (-turns c i) ⟨by linarith, by linarith [hw.2]⟩ rfl ?_
        rw [show ((-turns c i : ℤ) : ℝ) * π = -turnAt c (p 2) by
          rw [turnAt, if_pos hw, bandTurn, phase_of_ge h23]; push_cast; ring]
        simp [untwist, i]
    · rw [hid (by rw [turnAt, if_pos hw, bandTurn, turns_of_le hi, Int.cast_zero, zero_mul,
        zero_mul])]
      exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [hid (if_neg hw)]
    exact ⟨Iff.rfl, Iff.rfl⟩

end Knot.SliceRibbon.Lisca.Chessboard
