import Canon.CobordismSingularities.Structured.Proofs.Extend.LinkFamily.Coords
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# An isotopy in the free coordinates of a cone point

Two sequences in the free coordinates at a cone point of codimension `i + 1` are joined as
follows: the coordinates that the stratum `i` alone may use are spread into every third of them,
a witness of the first sequence is grown in the free ones, the spread sequences are interpolated,
and the witness and the spreading are removed.  The witness keeps every coordinate times bumps of
the radial coordinates which vanish on the bands, so it is a product there, and with it nothing
collapses: neither points nor vectors.

## Main definitions

* `CobordismSingularities.Extend.blockCoord k i b`: the coordinates that are spread.
* `CobordismSingularities.Extend.spread k i a`: the spreading.
* `CobordismSingularities.Extend.witness k i δ`, `witnessRate`: the witness, its derivative.
* `CobordismSingularities.Extend.isotopy k i δ a c t q e`: the joining sequences.
* `CobordismSingularities.Extend.spreadWeight`, `witnessAmount`, `stepWeight`: the timetable.

## Main results

* `CobordismSingularities.Extend.spread_injective`.
* `CobordismSingularities.Extend.eq_of_isotopy_eq`, `eq_zero_of_isotopyRate_eq_zero`: nothing
  collapses.
* `CobordismSingularities.Extend.isotopy_band`: products in the bands.
* `CobordismSingularities.Extend.contDiff_isotopy`, `hasDerivAt_isotopy`: smoothness.
-/

open HigherBord Set
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Extend

variable {k i : ℕ}

/-- The body coordinates of the stratum of codimension `i` that no deeper stratum uses. -/
def blockCoord (k i b : ℕ) : ℕ := k + (2 ^ i * (2 * b + 1) - 1)

/-- The blocks have distinct coordinates. -/
theorem blockCoord_injective : Function.Injective (blockCoord k i) := by
  intro a b h
  simp only [blockCoord, add_right_inj] at h
  have ha : 0 < 2 ^ i * (2 * a + 1) := by positivity
  have hb : 0 < 2 ^ i * (2 * b + 1) := by positivity
  have h' : 2 ^ i * (2 * a + 1) = 2 ^ i * (2 * b + 1) := by omega
  have := Nat.eq_of_mul_eq_mul_left (by positivity) h'
  omega

/-- The blocks are not radial. -/
theorem le_blockCoord (b : ℕ) : k ≤ blockCoord k i b := Nat.le_add_right _ _

/-- The blocks are free coordinates of every stratum of the link. -/
theorem blockCoord_mem_linkSlots {m : ℕ} (hm : m < i) (hi : i < k) (b : ℕ) :
    blockCoord k i b ∈ linkSlots k i m := by
  have h1 : blockCoord k i b - k + 1 = 2 ^ i * (2 * b + 1) := by
    have : 0 < 2 ^ i * (2 * b + 1) := by positivity
    simp only [blockCoord]
    omega
  refine ⟨Or.inr ⟨le_blockCoord b, ?_⟩, ?_⟩
  · rw [h1]
    exact (pow_dvd_pow 2 hm).mul_right _
  · rintro (h | h | ⟨-, h⟩)
    · have := le_blockCoord (k := k) (i := i) b
      unfold radialCoord at h
      omega
    · have := le_blockCoord (k := k) (i := i) b
      omega
    · rw [h1, pow_succ, Nat.mul_dvd_mul_iff_left (by positivity)] at h
      omega

open scoped Classical in
/-- The coordinates outside the blocks, and for `b` the coordinate `b` of the blocks, as one
function. -/
def blockIndex (k i p : ℕ) : Option ℕ :=
  if h : ∃ b, blockCoord k i b = p then some h.choose else none

/-- The index of a block coordinate. -/
theorem blockIndex_blockCoord (b : ℕ) : blockIndex k i (blockCoord k i b) = some b := by
  have h : ∃ b', blockCoord k i b' = blockCoord k i b := ⟨b, rfl⟩
  rw [blockIndex, dif_pos h, blockCoord_injective h.choose_spec]

/-- Off the blocks there is no index. -/
theorem blockIndex_of_forall_ne {p : ℕ} (h : ∀ b, blockCoord k i b ≠ p) :
    blockIndex k i p = none :=
  dif_neg fun ⟨b, hb⟩ => h b hb

/-- The blocks spread with weight `a`: the coordinate `b` goes to `3 b + 1`. -/
def spread (k i : ℕ) (a : ℝ) (x : ℕ → ℝ) : ℕ → ℝ := fun p =>
  match blockIndex k i p with
  | none => x p
  | some b => (1 - a) * x p + if b % 3 = 1 then a * x (blockCoord k i (b / 3)) else 0

/-- The spreading on a block coordinate. -/
theorem spread_blockCoord (a : ℝ) (x : ℕ → ℝ) (b : ℕ) :
    spread k i a x (blockCoord k i b) = (1 - a) * x (blockCoord k i b) +
      if b % 3 = 1 then a * x (blockCoord k i (b / 3)) else 0 := by
  simp [spread, blockIndex_blockCoord]

/-- The spreading keeps the other coordinates. -/
theorem spread_of_forall_ne (a : ℝ) (x : ℕ → ℝ) {p : ℕ} (h : ∀ b, blockCoord k i b ≠ p) :
    spread k i a x p = x p := by
  simp [spread, blockIndex_of_forall_ne h]

/-- The spreading is linear. -/
theorem spread_smul_add (a c c' : ℝ) (x y : ℕ → ℝ) :
    spread k i a (c • x + c' • y) = c • spread k i a x + c' • spread k i a y := by
  funext p
  simp only [spread, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split
  · rfl
  · split_ifs <;> ring

/-- No spreading. -/
theorem spread_zero (x : ℕ → ℝ) : spread k i 0 x = x := by
  funext p
  simp only [spread]
  split <;> simp

/-- **The spreading is injective.** -/
theorem spread_injective (a : ℝ) : Function.Injective (spread k i a) := by
  intro x y h
  funext p
  by_cases hp : ∃ b, blockCoord k i b = p
  swap
  · simpa [spread_of_forall_ne a _ (not_exists.1 hp)] using congrFun h p
  obtain ⟨b, rfl⟩ := hp
  by_cases ha : a = 0
  · simpa [ha, spread_zero] using congrFun h (blockCoord k i b)
  by_cases ha1 : a = 1
  · have hb := congrFun h (blockCoord k i (3 * b + 1))
    simp only [spread_blockCoord, show (3 * b + 1) % 3 = 1 by omega,
      show (3 * b + 1) / 3 = b by omega, if_true, ha1, sub_self, zero_mul, zero_add, one_mul] at hb
    exact hb
  · induction b using Nat.strong_induction_on with
    | _ b ih =>
      have hb := congrFun h (blockCoord k i b)
      simp only [spread_blockCoord] at hb
      split_ifs at hb with h3
      · rw [ih (b / 3) (by omega)] at hb
        exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm ha1)) (by linarith)
      · exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm ha1)) (by linarith)

/-- The bump that vanishes on the band of width `δ / 2`. -/
def bump (δ r : ℝ) : ℝ := Real.smoothTransition (4 * (r / δ) ^ 2 - 1)

/-- The bump vanishes exactly near zero. -/
theorem bump_eq_zero_iff {δ r : ℝ} (hδ : 0 < δ) : bump δ r = 0 ↔ |r| ≤ δ / 2 := by
  rw [bump, Real.smoothTransition.zero_iff_nonpos]
  have h : |r / δ| = |r| / δ := by rw [abs_div, abs_of_pos hδ]
  constructor
  · intro h1
    have : (|r| / δ) ^ 2 ≤ (1 / 2) ^ 2 := by rw [← h, sq_abs]; linarith
    have h2 := (sq_le_sq₀ (by positivity) (by norm_num)).1 this
    rw [div_le_iff₀ hδ] at h2
    linarith
  · intro h1
    have h2 : |r| / δ ≤ 1 / 2 := by rw [div_le_iff₀ hδ]; linarith
    have : (|r| / δ) ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    rw [← h, sq_abs] at this
    linarith

/-- A coordinate times its bump has positive rate where the bump is not zero. -/
theorem bump_add_mul_deriv_pos {δ r : ℝ} (hδ : 0 < δ) (h : bump δ r ≠ 0) :
    0 < bump δ r + r * deriv (bump δ) r := by
  have hd : HasDerivAt (bump δ)
      (deriv Real.smoothTransition (4 * (r / δ) ^ 2 - 1) * (8 * r / δ ^ 2)) r := by
    have h1 : HasDerivAt (fun r : ℝ => 4 * (r / δ) ^ 2 - 1) (8 * r / δ ^ 2) r := by
      refine (((((hasDerivAt_id r).div_const δ).pow 2).const_mul 4).sub_const 1).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
      ring
    exact ((Real.smoothTransition.contDiff.differentiable one_ne_zero _).hasDerivAt).comp r h1
  rw [hd.deriv]
  have hb : 0 < bump δ r := (Real.smoothTransition.nonneg _).lt_of_ne (Ne.symm h)
  have : 0 ≤ deriv Real.smoothTransition (4 * (r / δ) ^ 2 - 1) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h2 : r * (deriv Real.smoothTransition (4 * (r / δ) ^ 2 - 1) * (8 * r / δ ^ 2)) =
      deriv Real.smoothTransition (4 * (r / δ) ^ 2 - 1) * (8 * (r * r) / δ ^ 2) := by ring
  rw [h2]
  have := mul_self_nonneg r
  positivity

/-- A coordinate times its bump is strictly monotone, so injective where the bump is not zero. -/
theorem eq_of_mul_bump_eq {δ r r' : ℝ} (hδ : 0 < δ) (h : r * bump δ r = r' * bump δ r')
    (hr : bump δ r ≠ 0) : r = r' := by
  have hmono : ∀ u v : ℝ, 0 ≤ u → u < v → bump δ v ≠ 0 → u * bump δ u < v * bump δ v := by
    intro u v hu huv hv
    have hle : bump δ u ≤ bump δ v := Real.smoothTransition.monotone (by
      have : (u / δ) ^ 2 ≤ (v / δ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ((div_le_div_iff_of_pos_right hδ).2 huv.le) 2
      linarith)
    have hpos : 0 < bump δ v := (Real.smoothTransition.nonneg _).lt_of_ne (Ne.symm hv)
    calc u * bump δ u ≤ u * bump δ v := mul_le_mul_of_nonneg_left hle hu
      _ < v * bump δ v := mul_lt_mul_of_pos_right huv hpos
  have hr0 : r ≠ 0 := fun h0 => hr ((bump_eq_zero_iff hδ).2 (by rw [h0, abs_zero]; linarith))
  have hb : 0 < bump δ r := (Real.smoothTransition.nonneg _).lt_of_ne (Ne.symm hr)
  have hr' : bump δ r' ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h
    exact (mul_ne_zero hr0 hr) h
  have hb' : 0 < bump δ r' := (Real.smoothTransition.nonneg _).lt_of_ne (Ne.symm hr')
  have habs : |r| = |r'| := by
    have heven : ∀ u, bump δ |u| = bump δ u := fun u => by simp [bump, div_pow, sq_abs]
    have hkey : |r| * bump δ |r| = |r'| * bump δ |r'| := by
      have := congrArg abs h
      rwa [abs_mul, abs_mul, abs_of_pos hb, abs_of_pos hb', ← heven r, ← heven r'] at this
    rcases lt_trichotomy |r| |r'| with hlt | he | hlt
    · exact absurd hkey (hmono _ _ (abs_nonneg r) hlt (by rwa [heven])).ne
    · exact he
    · exact absurd hkey (hmono _ _ (abs_nonneg r') hlt (by rwa [heven])).ne'
  rcases abs_eq_abs.1 habs with he | he
  · exact he
  · exfalso
    subst he
    have : bump δ (-r') = bump δ r' := by simp [bump, neg_div]
    rw [this] at h
    exact mul_ne_zero (neg_ne_zero.1 hr0) hr' (by linarith)

open scoped Classical in
/-- The weight of the coordinate `p`: the bumps of the radial coordinates of the strata of the
link that do not use it. -/
def slotWeight (k i : ℕ) (δ : ℝ) (x : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∏ m ∈ (Finset.range i).filter fun m => p ∉ linkSlots k i m, bump δ (x (radialCoord k m))

open scoped Classical in
/-- The derivative of the weight along `v`. -/
def slotWeightRate (k i : ℕ) (δ : ℝ) (x v : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ m ∈ (Finset.range i).filter fun m => p ∉ linkSlots k i m,
    (∏ m' ∈ ((Finset.range i).filter fun m => p ∉ linkSlots k i m).erase m,
      bump δ (x (radialCoord k m'))) * (deriv (bump δ) (x (radialCoord k m)) * v (radialCoord k m))

/-- The witness: each coordinate `p` times its weight, in the block `3 p + 2`. -/
def witness (k i : ℕ) (δ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ := fun p =>
  match blockIndex k i p with
  | none => 0
  | some b => if b % 3 = 2 then x (b / 3) * slotWeight k i δ x (b / 3) else 0

/-- The derivative of the witness along `v`. -/
def witnessRate (k i : ℕ) (δ : ℝ) (x v : ℕ → ℝ) : ℕ → ℝ := fun p =>
  match blockIndex k i p with
  | none => 0
  | some b => if b % 3 = 2 then
      v (b / 3) * slotWeight k i δ x (b / 3) + x (b / 3) * slotWeightRate k i δ x v (b / 3)
    else 0

/-- The joining sequences: spread by `a`, witness by `c`, interpolated by `t`. -/
def isotopy (k i : ℕ) (δ a c t : ℝ) (q e : ℕ → ℝ) : ℕ → ℝ :=
  spread k i a ((1 - t) • q + t • e) + c • witness k i δ q

/-- Its derivative along vectors `v` and `u`. -/
def isotopyRate (k i : ℕ) (δ a c t : ℝ) (q v u : ℕ → ℝ) : ℕ → ℝ :=
  spread k i a ((1 - t) • v + t • u) + c • witnessRate k i δ q v

/-- The free coordinates of deeper strata are fewer. -/
theorem linkSlots_anti {m m' : ℕ} (h : m ≤ m') : linkSlots k i m' ⊆ linkSlots k i m := fun _ hp =>
  ⟨stratumCoords_anti (Nat.succ_le_succ h) hp.1, hp.2⟩

/-- A radial coordinate is free for exactly the shallower strata. -/
theorem radialCoord_mem_linkSlots_iff {m m' : ℕ} (hm : m < i) (hi : i < k) :
    radialCoord k m ∈ linkSlots k i m' ↔ m' < m := by
  simp only [linkSlots, stratumCoords, radialCoord, mem_sdiff, mem_insert_iff, mem_ofPred_eq]
  omega

/-- The weight away from the bump of the deepest band. -/
theorem slotWeight_ne_zero {δ : ℝ} {x : ℕ → ℝ} {p : ℕ}
    (h : ∀ m < i, p ∉ linkSlots k i m → bump δ (x (radialCoord k m)) ≠ 0) :
    slotWeight k i δ x p ≠ 0 := by
  classical
  refine Finset.prod_ne_zero_iff.2 fun m hm => ?_
  obtain ⟨hm, hp⟩ := Finset.mem_filter.1 hm
  exact h m (Finset.mem_range.1 hm) hp

/-- Equal radial coordinates give equal weights. -/
theorem slotWeight_congr {δ : ℝ} {x y : ℕ → ℝ} {p : ℕ}
    (h : ∀ m < i, p ∉ linkSlots k i m → x (radialCoord k m) = y (radialCoord k m)) :
    slotWeight k i δ x p = slotWeight k i δ y p := by
  classical
  refine Finset.prod_congr rfl fun m hm => ?_
  obtain ⟨hm, hp⟩ := Finset.mem_filter.1 hm
  rw [h m (Finset.mem_range.1 hm) hp]

open scoped Classical in
/-- The weight at a radial coordinate splits off the bump of that coordinate. -/
theorem slotWeight_radialCoord {δ : ℝ} (x : ℕ → ℝ) {m : ℕ} (hm : m < i) (hi : i < k) :
    slotWeight k i δ x (radialCoord k m) = bump δ (x (radialCoord k m)) *
      ∏ m' ∈ (Finset.range i).filter (m < ·), bump δ (x (radialCoord k m')) := by
  have h : (Finset.range i).filter (fun m' => radialCoord k m ∉ linkSlots k i m') =
      insert m ((Finset.range i).filter (m < ·)) := by
    ext m'
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      radialCoord_mem_linkSlots_iff hm hi]
    omega
  rw [slotWeight, h, Finset.prod_insert (by simp)]

/-- **The witness and the interpolation determine the sequence.** Near the bands where the bumps
vanish `e` differs from `q` in the coordinates of the deeper stratum alone, the same for `e'`. -/
theorem eq_of_witness_eq (hi : i < k) {δ t : ℝ} (hδ : 0 < δ) {q e q' e' : ℕ → ℝ}
    (hb : ∀ m < i, |q (radialCoord k m)| ≤ δ / 2 → ∀ p ∉ linkSlots k i m, e p = q p)
    (hb' : ∀ m < i, |q' (radialCoord k m)| ≤ δ / 2 → ∀ p ∉ linkSlots k i m, e' p = q' p)
    (hw : ∀ p, q p * slotWeight k i δ q p = q' p * slotWeight k i δ q' p)
    (hx : (1 - t) • q + t • e = (1 - t) • q' + t • e') : q = q' := by
  classical
  -- the radial coordinates above the deepest band of `q` agree
  have hrad : ∀ (d m : ℕ), m < i → i ≤ m + d →
      (∀ m' < i, m ≤ m' → bump δ (q (radialCoord k m')) ≠ 0) →
      q (radialCoord k m) = q' (radialCoord k m) := by
    intro d
    induction d with
    | zero => intro m hm hle; omega
    | succ d ih =>
      intro m hm hle hne
      have hdeep : ∀ m' < i, m < m' → q (radialCoord k m') = q' (radialCoord k m') :=
        fun m' hm' hlt => ih m' hm' (by omega) fun m'' h1 h2 => hne m'' h1 (by omega)
      have h := hw (radialCoord k m)
      have hP : ∏ m' ∈ (Finset.range i).filter (m < ·), bump δ (q (radialCoord k m')) =
          ∏ m' ∈ (Finset.range i).filter (m < ·), bump δ (q' (radialCoord k m')) :=
        Finset.prod_congr rfl fun m' hm' => congrArg (bump δ)
          (hdeep m' (Finset.mem_range.1 (Finset.mem_filter.1 hm').1) (Finset.mem_filter.1 hm').2)
      rw [slotWeight_radialCoord q hm hi, slotWeight_radialCoord q' hm hi, ← mul_assoc,
        ← mul_assoc, ← hP] at h
      refine eq_of_mul_bump_eq hδ (mul_right_cancel₀ ?_ h) (hne m hm le_rfl)
      exact Finset.prod_ne_zero_iff.2 fun m' hm' =>
        hne m' (Finset.mem_range.1 (Finset.mem_filter.1 hm').1) (Finset.mem_filter.1 hm').2.le
  by_cases hall : ∀ m < i, bump δ (q (radialCoord k m)) ≠ 0
  · funext p
    have h := hw p
    rw [← slotWeight_congr fun m hm _ =>
      hrad i m hm (Nat.le_add_left _ _) fun m' h1 _ => hall m' h1]
      at h
    exact mul_right_cancel₀ (slotWeight_ne_zero fun m hm _ => hall m hm) h
  obtain ⟨m₀, hm₀, hmax⟩ : ∃ m₀, (m₀ < i ∧ bump δ (q (radialCoord k m₀)) = 0) ∧
      ∀ m < i, m₀ < m → bump δ (q (radialCoord k m)) ≠ 0 := by
    let s := (Finset.range i).filter fun m => bump δ (q (radialCoord k m)) = 0
    have hs : s.Nonempty := by
      push Not at hall
      obtain ⟨m, hm, h⟩ := hall
      exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, h⟩⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (s.max'_mem hs)
    exact ⟨_, ⟨Finset.mem_range.1 h1, h2⟩, fun m hm hlt h0 =>
      absurd (s.le_max' m (Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, h0⟩)) (not_le.2 hlt)⟩
  have hdeep : ∀ m < i, m₀ < m → q (radialCoord k m) = q' (radialCoord k m) := fun m hm hlt =>
    hrad i m hm (Nat.le_add_left _ _) fun m' h1 h2 => hmax m' h1 (hlt.trans_le h2)
  have hq' : bump δ (q' (radialCoord k m₀)) = 0 := by
    have h := hw (radialCoord k m₀)
    rw [slotWeight_radialCoord q hm₀.1 hi, slotWeight_radialCoord q' hm₀.1 hi, hm₀.2, zero_mul,
      mul_zero, eq_comm, mul_eq_zero, mul_eq_zero] at h
    rcases h with h | h | h
    · rw [bump_eq_zero_iff hδ, h, abs_zero]
      linarith
    · exact h
    · obtain ⟨m, hm, h0⟩ := Finset.prod_eq_zero_iff.1 h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
      rw [← hdeep m (Finset.mem_range.1 h1) h2] at h0
      exact absurd h0 (hmax m (Finset.mem_range.1 h1) h2)
  funext p
  by_cases hp : p ∈ linkSlots k i m₀
  · have h := hw p
    have hlt : ∀ m, p ∉ linkSlots k i m → m₀ < m := fun m hpm => by
      by_contra hle
      exact hpm (linkSlots_anti (not_lt.1 hle) hp)
    rw [← slotWeight_congr fun m hm hpm => hdeep m hm (hlt m hpm)] at h
    exact mul_right_cancel₀ (slotWeight_ne_zero fun m hm hpm => hmax m hm (hlt m hpm)) h
  · have h := congrFun hx p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hb m₀ hm₀.1 ((bump_eq_zero_iff hδ).1 hm₀.2) p hp,
      hb' m₀ hm₀.1 ((bump_eq_zero_iff hδ).1 hq') p hp] at h
    linarith

/-- **The witness and the interpolation determine the vector.** -/
theorem eq_zero_of_witnessRate_eq_zero (hi : i < k) {δ t : ℝ} (hδ : 0 < δ) {q v u : ℕ → ℝ}
    (hb : ∀ m < i, |q (radialCoord k m)| ≤ δ / 2 → ∀ p ∉ linkSlots k i m, u p = v p)
    (hw : ∀ p, v p * slotWeight k i δ q p + q p * slotWeightRate k i δ q v p = 0)
    (hx : (1 - t) • v + t • u = 0) : v = 0 := by
  classical
  have hrate : ∀ p, (∀ m < i, p ∉ linkSlots k i m → v (radialCoord k m) = 0) →
      slotWeightRate k i δ q v p = 0 := fun p h => Finset.sum_eq_zero fun m hm => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
    rw [h m (Finset.mem_range.1 h1) h2, mul_zero, mul_zero]
  have hrad : ∀ (d m : ℕ), m < i → i ≤ m + d →
      (∀ m' < i, m ≤ m' → bump δ (q (radialCoord k m')) ≠ 0) → v (radialCoord k m) = 0 := by
    intro d
    induction d with
    | zero => intro m hm hle; omega
    | succ d ih =>
      intro m hm hle hne
      have hset : (Finset.range i).filter (fun m' => radialCoord k m ∉ linkSlots k i m') =
          insert m ((Finset.range i).filter (m < ·)) := by
        ext m'
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
          radialCoord_mem_linkSlots_iff hm hi]
        omega
      have h := hw (radialCoord k m)
      rw [slotWeight_radialCoord q hm hi, slotWeightRate, hset,
        Finset.sum_insert (by simp), Finset.erase_insert (by simp),
        Finset.sum_eq_zero fun m' hm' => by
          obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm'
          rw [ih m' (Finset.mem_range.1 h1) (by omega) fun m'' h3 h4 => hne m'' h3 (by omega),
            mul_zero, mul_zero], add_zero] at h
      have hP : ∏ m' ∈ (Finset.range i).filter (m < ·), bump δ (q (radialCoord k m')) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun m' hm' =>
          hne m' (Finset.mem_range.1 (Finset.mem_filter.1 hm').1) (Finset.mem_filter.1 hm').2.le
      have h' : v (radialCoord k m) * (bump δ (q (radialCoord k m)) + q (radialCoord k m) *
          deriv (bump δ) (q (radialCoord k m))) *
            ∏ m' ∈ (Finset.range i).filter (m < ·), bump δ (q (radialCoord k m')) = 0 := by
        linear_combination h
      simpa [hP, (bump_add_mul_deriv_pos hδ (hne m hm le_rfl)).ne'] using h'
  by_cases hall : ∀ m < i, bump δ (q (radialCoord k m)) ≠ 0
  · funext p
    have h := hw p
    rw [hrate p fun m hm _ => hrad i m hm (Nat.le_add_left _ _) fun m' h1 _ => hall m' h1,
      mul_zero, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_right (slotWeight_ne_zero fun m hm _ => hall m hm)
  obtain ⟨m₀, hm₀, hmax⟩ : ∃ m₀, (m₀ < i ∧ bump δ (q (radialCoord k m₀)) = 0) ∧
      ∀ m < i, m₀ < m → bump δ (q (radialCoord k m)) ≠ 0 := by
    let s := (Finset.range i).filter fun m => bump δ (q (radialCoord k m)) = 0
    have hs : s.Nonempty := by
      push Not at hall
      obtain ⟨m, hm, h⟩ := hall
      exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, h⟩⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (s.max'_mem hs)
    exact ⟨_, ⟨Finset.mem_range.1 h1, h2⟩, fun m hm hlt h0 =>
      absurd (s.le_max' m (Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, h0⟩)) (not_le.2 hlt)⟩
  funext p
  by_cases hp : p ∈ linkSlots k i m₀
  · have h := hw p
    have hlt : ∀ m, p ∉ linkSlots k i m → m₀ < m := fun m hpm => by
      by_contra hle
      exact hpm (linkSlots_anti (not_lt.1 hle) hp)
    rw [hrate p fun m hm hpm => hrad i m hm (Nat.le_add_left _ _) fun m' h1 h2 =>
      hmax m' h1 ((hlt m hpm).trans_le h2), mul_zero, add_zero] at h
    exact (mul_eq_zero.1 h).resolve_right
      (slotWeight_ne_zero fun m hm hpm => hmax m hm (hlt m hpm))
  · have h := congrFun hx p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      hb m₀ hm₀.1 ((bump_eq_zero_iff hδ).1 hm₀.2) p hp] at h
    show v p = 0
    linarith

/-- The spread interpolation and the witness are read in different blocks. -/
theorem parts_of_spread_add_witness_eq {c : ℝ} {x x' y y' : ℕ → ℝ} {g g' : ℕ → ℝ}
    (hy : ∀ b, y (blockCoord k i b) = if b % 3 = 2 then g (b / 3) else 0)
    (hy' : ∀ b, y' (blockCoord k i b) = if b % 3 = 2 then g' (b / 3) else 0)
    (h0 : ∀ p, (∀ b, blockCoord k i b ≠ p) → y p = 0 ∧ y' p = 0)
    (h : spread k i 1 x + c • y = spread k i 1 x' + c • y') : x = x' ∧ (c ≠ 0 → g = g') := by
  refine ⟨funext fun p => ?_, fun hc => funext fun b => ?_⟩
  · by_cases hp : ∃ b, blockCoord k i b = p
    · obtain ⟨b, rfl⟩ := hp
      have hb := congrFun h (blockCoord k i (3 * b + 1))
      simpa [spread_blockCoord, hy, hy', show (3 * b + 1) % 3 = 1 by omega,
        show (3 * b + 1) / 3 = b by omega] using hb
    · have hb := congrFun h p
      simpa [spread_of_forall_ne _ _ (not_exists.1 hp), (h0 p (not_exists.1 hp)).1,
        (h0 p (not_exists.1 hp)).2] using hb
  · have hb := congrFun h (blockCoord k i (3 * b + 2))
    simpa [spread_blockCoord, hy, hy', show (3 * b + 2) % 3 = 2 by omega,
      show (3 * b + 2) / 3 = b by omega, hc] using hb

/-- The witness on a block coordinate. -/
theorem witness_blockCoord (δ : ℝ) (q : ℕ → ℝ) (b : ℕ) :
    witness k i δ q (blockCoord k i b) =
      if b % 3 = 2 then q (b / 3) * slotWeight k i δ q (b / 3) else 0 := by
  simp [witness, blockIndex_blockCoord]

/-- The rate of the witness on a block coordinate. -/
theorem witnessRate_blockCoord (δ : ℝ) (q v : ℕ → ℝ) (b : ℕ) :
    witnessRate k i δ q v (blockCoord k i b) = if b % 3 = 2 then
      v (b / 3) * slotWeight k i δ q (b / 3) + q (b / 3) * slotWeightRate k i δ q v (b / 3)
    else 0 := by
  simp [witnessRate, blockIndex_blockCoord]

/-- The witness vanishes off the blocks. -/
theorem witness_of_forall_ne (δ : ℝ) (q : ℕ → ℝ) {p : ℕ} (h : ∀ b, blockCoord k i b ≠ p) :
    witness k i δ q p = 0 := by
  simp [witness, blockIndex_of_forall_ne h]

/-- The rate of the witness vanishes off the blocks. -/
theorem witnessRate_of_forall_ne (δ : ℝ) (q v : ℕ → ℝ) {p : ℕ}
    (h : ∀ b, blockCoord k i b ≠ p) : witnessRate k i δ q v p = 0 := by
  simp [witnessRate, blockIndex_of_forall_ne h]

/-- **No two sequences collapse**: with a witness and full spreading, or without interpolation. -/
theorem eq_of_isotopy_eq (hi : i < k) {δ a c t : ℝ} (hδ : 0 < δ) {q e q' e' : ℕ → ℝ}
    (hb : ∀ m < i, |q (radialCoord k m)| ≤ δ / 2 → ∀ p ∉ linkSlots k i m, e p = q p)
    (hb' : ∀ m < i, |q' (radialCoord k m)| ≤ δ / 2 → ∀ p ∉ linkSlots k i m, e' p = q' p)
    (hac : c ≠ 0 ∧ a = 1 ∨ c = 0 ∧ ((1 - t) • q + t • e = (1 - t) • q' + t • e' → q = q'))
    (h : isotopy k i δ a c t q e = isotopy k i δ a c t q' e') : q = q' := by
  rcases hac with ⟨hc, rfl⟩ | ⟨rfl, hinj⟩
  · obtain ⟨hx, hg⟩ := parts_of_spread_add_witness_eq (g := fun p => q p * slotWeight k i δ q p)
      (g' := fun p => q' p * slotWeight k i δ q' p) (witness_blockCoord δ q)
      (witness_blockCoord δ q')
      (fun p hp => ⟨witness_of_forall_ne δ q hp, witness_of_forall_ne δ q' hp⟩) h
    exact eq_of_witness_eq hi hδ hb hb' (congrFun (hg hc)) hx
  · simp only [isotopy, zero_smul, add_zero] at h
    exact hinj (spread_injective a h)

/-- **No vector collapses.** -/
theorem eq_zero_of_isotopyRate_eq_zero (hi : i < k) {δ a c t : ℝ} (hδ : 0 < δ) {q v u : ℕ → ℝ}
    (hb : ∀ m < i, |q (radialCoord k m)| ≤ δ / 2 → ∀ p ∉ linkSlots k i m, u p = v p)
    (hac : c ≠ 0 ∧ a = 1 ∨ c = 0 ∧ ((1 - t) • v + t • u = 0 → v = 0))
    (h : isotopyRate k i δ a c t q v u = 0) : v = 0 := by
  have h0 : spread k i a (0 : ℕ → ℝ) = 0 := by
    simpa using spread_smul_add (k := k) (i := i) a 0 0 0 0
  rcases hac with ⟨hc, rfl⟩ | ⟨rfl, hinj⟩
  · obtain ⟨hx, hg⟩ := parts_of_spread_add_witness_eq
      (g := fun p => v p * slotWeight k i δ q p + q p * slotWeightRate k i δ q v p) (g' := 0)
      (y' := 0) (x' := 0) (witnessRate_blockCoord δ q v) (fun b => by simp)
      (fun p hp => ⟨witnessRate_of_forall_ne δ q v hp, rfl⟩)
      (c := c) (x := (1 - t) • v + t • u) (y := witnessRate k i δ q v)
      (by rw [h0, smul_zero, add_zero]; exact h)
    exact eq_zero_of_witnessRate_eq_zero hi hδ hb (congrFun (hg hc)) hx
  · simp only [isotopyRate, zero_smul, add_zero] at h
    exact hinj (spread_injective a (h.trans h0.symm))

open scoped Classical in
/-- **Products in the bands.** Where the radial coordinate of a band is small the sequences change
in the coordinates of its stratum alone, as their projections do. -/
theorem isotopy_band (hi : i < k) {δ a c t : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : m < i) {q e : ℕ → ℝ}
    (hq : |q (radialCoord k m)| ≤ δ / 2) (he : ∀ p ∉ linkSlots k i m, e p = q p) :
    isotopy k i δ a c t q e =
      (fun p => if p ∈ linkSlots k i m then 0 else q p) +
        isotopy k i δ a c t (fun p => if p ∈ linkSlots k i m then q p else 0)
          fun p => if p ∈ linkSlots k i m then e p else 0 := by
  funext p
  by_cases hp : ∃ b, blockCoord k i b = p
  · obtain ⟨b, rfl⟩ := hp
    have hblock : ∀ b, blockCoord k i b ∈ linkSlots k i m := fun b =>
      blockCoord_mem_linkSlots hm hi b
    simp only [isotopy, Pi.add_apply, Pi.smul_apply, spread_blockCoord, witness_blockCoord,
      smul_eq_mul, hblock, if_true, zero_add]
    congr 2
    split_ifs with h3 hs
    · congr 1
      refine slotWeight_congr fun m' hm' hn => ?_
      have : m < m' := by
        by_contra hle
        exact hn (linkSlots_anti (not_lt.1 hle) hs)
      simp [(radialCoord_mem_linkSlots_iff hm' hi).2 this]
    · rw [zero_mul]
      refine mul_eq_zero.2 (Or.inr (Finset.prod_eq_zero (i := m) ?_ ((bump_eq_zero_iff hδ).2 hq)))
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hm, hs⟩
    · rfl
  · have hp' := not_exists.1 hp
    simp only [isotopy, Pi.add_apply, Pi.smul_apply, spread_of_forall_ne _ _ hp',
      witness_of_forall_ne _ _ hp', smul_eq_mul, mul_zero, add_zero]
    by_cases hs : p ∈ linkSlots k i m
    · simp [hs]
    · simp only [hs, if_false, mul_zero, add_zero, he p hs]
      ring

/-- The isotopy keeps the coordinates outside the blocks and interpolates them. -/
theorem isotopy_of_forall_ne (δ a c t : ℝ) (q e : ℕ → ℝ) {p : ℕ}
    (h : ∀ b, blockCoord k i b ≠ p) : isotopy k i δ a c t q e p = (1 - t) * q p + t * e p := by
  simp [isotopy, spread_of_forall_ne _ _ h, witness_of_forall_ne _ _ h]

/-- Without spreading and witness the sequences are interpolated. -/
theorem isotopy_zero_zero (δ t : ℝ) (q e : ℕ → ℝ) :
    isotopy k i δ 0 0 t q e = (1 - t) • q + t • e := by
  simp [isotopy, spread_zero]

/-- The bump is smooth. -/
theorem contDiff_bump (δ : ℝ) : ContDiff ℝ ∞ (bump δ) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul ((contDiff_id.div_const δ).pow 2)).sub contDiff_const)

/-- **Each coordinate of the isotopy is smooth** in the weights and the sequences. -/
theorem contDiff_isotopy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : ℝ)
    {a c t : E → ℝ} {q e : E → ℕ → ℝ} (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c)
    (ht : ContDiff ℝ ∞ t) (hq : ∀ p, ContDiff ℝ ∞ fun z => q z p)
    (he : ∀ p, ContDiff ℝ ∞ fun z => e z p) (p : ℕ) :
    ContDiff ℝ ∞ fun z => isotopy k i δ (a z) (c z) (t z) (q z) (e z) p := by
  have hx : ∀ p, ContDiff ℝ ∞ fun z => ((1 - t z) • q z + t z • e z) p := fun p => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((contDiff_const.sub ht).mul (hq p)).add (ht.mul (he p))
  by_cases hp : ∃ b, blockCoord k i b = p
  · obtain ⟨b, rfl⟩ := hp
    simp only [isotopy, Pi.add_apply, Pi.smul_apply, spread_blockCoord, witness_blockCoord,
      smul_eq_mul]
    have hw : ∀ p, ContDiff ℝ ∞ fun z => slotWeight k i δ (q z) p := fun p =>
      contDiff_prod fun m _ => (contDiff_bump δ).comp (hq _)
    have h1 := hx (blockCoord k i b)
    have h2 := hx (blockCoord k i (b / 3))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    split_ifs with h3 h4
    · exact (((contDiff_const.sub ha).mul h1).add (ha.mul h2)).add
        (hc.mul ((hq _).mul (hw _)))
    · exact (((contDiff_const.sub ha).mul h1).add (ha.mul h2)).add (hc.mul contDiff_const)
    · exact (((contDiff_const.sub ha).mul h1).add contDiff_const).add
        (hc.mul ((hq _).mul (hw _)))
    · exact (((contDiff_const.sub ha).mul h1).add contDiff_const).add (hc.mul contDiff_const)
  · simp only [isotopy_of_forall_ne _ _ _ _ _ _ (not_exists.1 hp)]
    have := hx p
    simpa using this

open scoped Classical in
/-- **The derivative of the isotopy** along vectors at fixed weights. -/
theorem hasDerivAt_isotopy (δ a c t : ℝ) (q v : ℕ → ℝ) (e u : ℕ → ℝ) (p : ℕ) :
    HasDerivAt (fun s : ℝ => isotopy k i δ a c t (q + s • v) (e + s • u) p)
      (isotopyRate k i δ a c t q v u p) 0 := by
  have hl : ∀ p, HasDerivAt (fun s : ℝ => (q + s • v) p) (v p) 0 := fun p => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v p)).const_add (q p)
  have hx : ∀ p, HasDerivAt (fun s : ℝ => (1 - t) * (q p + s * v p) + t * (e p + s * u p))
      ((1 - t) * v p + t * u p) 0 := fun p => by
    refine (((((hasDerivAt_id (0 : ℝ)).mul_const (v p)).const_add (q p)).const_mul
      (1 - t)).add ((((hasDerivAt_id (0 : ℝ)).mul_const (u p)).const_add (e p)).const_mul t))
      |>.congr_deriv ?_
    ring
  by_cases hp : ∃ b, blockCoord k i b = p
  swap
  · simp only [isotopy_of_forall_ne _ _ _ _ _ _ (not_exists.1 hp), isotopyRate, Pi.add_apply,
      Pi.smul_apply, spread_of_forall_ne _ _ (not_exists.1 hp),
      witnessRate_of_forall_ne _ _ _ (not_exists.1 hp), smul_eq_mul, mul_zero, add_zero]
    simpa using hx p
  obtain ⟨b, rfl⟩ := hp
  simp only [isotopy, isotopyRate, Pi.add_apply, Pi.smul_apply, spread_blockCoord,
    witness_blockCoord, witnessRate_blockCoord, smul_eq_mul]
  refine HasDerivAt.add (HasDerivAt.add ?_ ?_) (HasDerivAt.const_mul c ?_)
  · simpa using (hx (blockCoord k i b)).const_mul (1 - a)
  · split_ifs
    · simpa using (hx (blockCoord k i (b / 3))).const_mul a
    · exact hasDerivAt_const _ _
  split_ifs
  swap
  · exact hasDerivAt_const _ _
  have hw : HasDerivAt (fun s : ℝ => slotWeight k i δ (q + s • v) (b / 3))
      (slotWeightRate k i δ q v (b / 3)) 0 := by
    have h := HasDerivAt.fun_finsetProd
      (u := (Finset.range i).filter fun m => b / 3 ∉ linkSlots k i m)
      (f := fun m (s : ℝ) => bump δ ((q + s • v) (radialCoord k m)))
      (f' := fun m => deriv (bump δ) (q (radialCoord k m)) * v (radialCoord k m))
      (x := 0) fun m _ => by
        refine HasDerivAt.comp (h₂ := bump δ) (0 : ℝ) ?_ (hl _)
        simpa using ((contDiff_bump δ).differentiable (by simp) _).hasDerivAt
    simpa [slotWeight, slotWeightRate] using h
  simpa [Pi.mul_def] using (hl (b / 3)).mul hw

/-- The weight of the spreading at the time `σ`, up to the amplitude `A`. -/
def spreadWeight (A σ : ℝ) : ℝ :=
  A * Real.smoothTransition (5 * σ) * (1 - Real.smoothTransition (5 * σ - 4))

/-- The amount of witness at the time `σ`, up to the amplitude `C`. -/
def witnessAmount (C σ : ℝ) : ℝ :=
  C * Real.smoothTransition (5 * σ - 1) * (1 - Real.smoothTransition (5 * σ - 3))

/-- The interpolation at the time `σ`. -/
def stepWeight (σ : ℝ) : ℝ := Real.smoothTransition (5 * σ - 2)

/-- While the witness is there the spreading is full. -/
theorem spreadWeight_eq {A C σ : ℝ} (h : witnessAmount C σ ≠ 0) : spreadWeight A σ = A := by
  simp only [witnessAmount, ne_eq, mul_eq_zero, not_or] at h
  have h1 : 0 < 5 * σ - 1 := by
    by_contra hle
    exact h.1.2 (Real.smoothTransition.zero_of_nonpos (not_lt.1 hle))
  have h2 : 5 * σ - 3 < 1 := by
    by_contra hle
    exact h.2 (by rw [Real.smoothTransition.one_of_one_le (not_lt.1 hle), sub_self])
  rw [spreadWeight, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- While the interpolation runs the witness has its full amount. -/
theorem witnessAmount_eq {C σ : ℝ} (h : stepWeight σ ≠ 0) (h' : stepWeight σ ≠ 1) :
    witnessAmount C σ = C := by
  have h1 : 0 < 5 * σ - 2 := by
    by_contra hle
    exact h (Real.smoothTransition.zero_of_nonpos (not_lt.1 hle))
  have h2 : 5 * σ - 2 < 1 := by
    by_contra hle
    exact h' (Real.smoothTransition.one_of_one_le (not_lt.1 hle))
  rw [witnessAmount, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- At time zero nothing has moved. -/
theorem isotopy_time_zero (δ A C : ℝ) (q e : ℕ → ℝ) :
    isotopy k i δ (spreadWeight A 0) (witnessAmount C 0) (stepWeight 0) q e = q := by
  simp [spreadWeight, witnessAmount, stepWeight, isotopy_zero_zero,
    Real.smoothTransition.zero_of_nonpos]

/-- At time one the second sequence is reached. -/
theorem isotopy_time_one (δ A C : ℝ) (q e : ℕ → ℝ) :
    isotopy k i δ (spreadWeight A 1) (witnessAmount C 1) (stepWeight 1) q e = e := by
  norm_num [spreadWeight, witnessAmount, stepWeight, isotopy_zero_zero,
    Real.smoothTransition.one_of_one_le]

end CobordismSingularities.Extend
