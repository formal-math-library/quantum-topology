/-
The loop of configurations of a closed braid whose last strand goes once around the one before it.
-/
import Canon.Lemmas.Braid.ClosedBraid.InnerStrand
import Canon.Lemmas.Braid.ClosedBraid.PathLoop
import Canon.Lemmas.Braid.ClosedBraid.Reads

/-!
# A last strand that goes once around the one before it

Let `u` be a word on `n + 1` strands and `(i, b)` the letter of the last two of `n + 2` slots.  The
loop of configurations of the closed braid of `u`, read on one more strand, followed by the full
twist `(i, b) (i, b)`, is homotopic to a loop in which the old strands keep at a distance at least
`5` from the axis, except that the strand that is in the last slot of `u` during the twist dips, at
height `0`, to the distance `2` at one angle, and in which the new strand is the circle of radius
`3` about the axis, tilted about the half-plane of this angle.

## Main definitions

* `Braid.MeridianStrand.bump`: the periodic bump that makes the dip.
* `Braid.MeridianStrand.radius`, `Braid.MeridianStrand.height`: the loop, the dip at the angle `0`.

## Main results

* `Braid.MeridianStrand.confHomotopic_radius_height`: the homotopy.
-/

open scoped ContDiff

noncomputable section

namespace Braid

namespace MeridianStrand

open ClosedBraid

/-- A periodic bump that is `1` at the angle `0` and vanishes unless the angle is closer than `δ`
to a full turn. -/
def bump (δ x : ℝ) : ℝ :=
  Real.smoothTransition ((Real.cos x - Real.cos δ) / (1 - Real.cos δ))

/-- The bump is smooth. -/
theorem contDiff_bump (δ : ℝ) : ContDiff ℝ ∞ (bump δ) :=
  Real.smoothTransition.contDiff.comp ((Real.contDiff_cos.sub contDiff_const).div_const _)

/-- The bump is periodic. -/
theorem bump_add_two_pi (δ x : ℝ) : bump δ (x + 2 * Real.pi) = bump δ x := by
  rw [bump, bump, Real.cos_add_two_pi]

/-- The bump has values at most `1`. -/
theorem bump_le_one (δ x : ℝ) : bump δ x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The bump has values at least `0`. -/
theorem bump_nonneg (δ x : ℝ) : 0 ≤ bump δ x :=
  Real.smoothTransition.nonneg _

variable {δ x : ℝ}

/-- The cosine of a positive angle up to `π` is less than `1`. -/
theorem cos_lt_one (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) : Real.cos δ < 1 := by
  simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hδπ hδ

/-- The bump is `1` where the cosine is `1`. -/
theorem bump_of_cos_eq_one (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) (hx : Real.cos x = 1) :
    bump δ x = 1 := by
  rw [bump, hx, div_self (sub_ne_zero.2 (cos_lt_one hδ hδπ).ne'), Real.smoothTransition.one]

/-- The bump vanishes where the cosine is at most that of `δ`. -/
theorem bump_of_cos_le (hx : Real.cos x ≤ Real.cos δ) :
    bump δ x = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_nonneg.2 (Real.cos_le_one δ)))

/-- The bump vanishes half a turn away from its middle. -/
theorem bump_of_cos_eq_neg_one (hx : Real.cos x = -1) : bump δ x = 0 :=
  bump_of_cos_le (hx ▸ Real.neg_one_le_cos δ)

/-- An angle that is `δ` away from the full turns has cosine at most that of `δ`. -/
theorem cos_le_cos_of_far (hδ : 0 ≤ δ) (h1 : δ ≤ x) (h2 : x ≤ 2 * Real.pi - δ) :
    Real.cos x ≤ Real.cos δ := by
  rcases le_total x Real.pi with hx | hx
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hδ hx h1
  · rw [← Real.cos_two_pi_sub x]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hδ (by linarith) (by linarith)

variable {n : ℕ} (u : List (Fin (n + 1 - 1) × Bool))

/-- Half the angle of the full twist: the share of one letter. -/
def halfWidth : ℝ := 2 * Real.pi / (u.length + 2)

/-- The angle of the middle of the full twist. -/
def centre : ℝ := 2 * Real.pi - halfWidth u

/-- The radii of the strands of `u`, which rest during the twist. -/
def oldRadius : Fin (n + 1) → ℝ → ℝ :=
  pathLoopR (strandPerm u) (strand u) (u.length + 2)

/-- The heights of the strands of `u`, which rest during the twist. -/
def oldHeight : Fin (n + 1) → ℝ → ℝ :=
  pathLoopZ (strandPerm u) (strand u) (u.length + 2)

/-- The sign of the height of the last strand, for the letter with the flag `b`. -/
def sign (b : Bool) : ℝ := if b then -1 else 1

/-- How much of the dip the strand `a` of `u` makes: all of it if the strand is in the last slot
during the twist, and nothing if it is in another one. -/
def dipAt (a : Fin (n + 1)) (θ : ℝ) : ℝ :=
  bump (halfWidth u) (θ - centre u) * Real.smoothTransition (2 - oldRadius u a θ)

/-- The radii of the deformed loop, before it is turned: the new strand stays at the distance `3`,
and the strands of `u` are moved outwards by `4`, up to the dip. -/
def radiusAt : Fin (n + 2) → ℝ → ℝ :=
  Fin.lastCases (fun _ => 3) fun a θ => oldRadius u a θ + (4 - 3 * dipAt u a θ)

/-- The heights of the deformed loop, before it is turned. -/
def heightAt (b : Bool) : Fin (n + 2) → ℝ → ℝ :=
  Fin.lastCases (fun θ => sign b * Real.sin (θ - centre u)) (oldHeight u)

/-- The radii of the deformed loop, the middle of the twist at the angle `0`. -/
def radius (k : Fin (n + 2)) (θ : ℝ) : ℝ := radiusAt u k (θ + centre u)

/-- The heights of the deformed loop, the middle of the twist at the angle `0`. -/
def height (b : Bool) (k : Fin (n + 2)) (θ : ℝ) : ℝ := heightAt u b k (θ + centre u)

/-- Half the twist takes a positive angle. -/
theorem halfWidth_pos : 0 < halfWidth u := by
  unfold halfWidth
  positivity

/-- Half the twist takes at most half a turn. -/
theorem halfWidth_le_pi : halfWidth u ≤ Real.pi := by
  have h : (0 : ℝ) ≤ u.length := Nat.cast_nonneg _
  rw [halfWidth, div_le_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- The speed of the letters in terms of the width of the twist. -/
theorem halfWidth_mul : halfWidth u * (u.length + 2) = 2 * Real.pi := by
  rw [halfWidth, div_mul_cancel₀]
  positivity

/-- The loop of the old strands. -/
theorem isConfLoop_old : IsConfLoop (strandPerm u) (oldRadius u) (oldHeight u) :=
  isConfLoop_pathLoop (isBraidPath_strand u (by linarith)) (strand_injective u)

/-- The old strands stay at distance `1` from the axis. -/
theorem one_le_oldRadius (a : Fin (n + 1)) (θ : ℝ) : 1 ≤ oldRadius u a θ := by
  obtain ⟨k, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
  rw [(isConfLoop_old u).shift_r_int, oldRadius,
    pathLoopR_of_mem_Icc (isBraidPath_strand u (by linarith)) _ (Set.Ico_subset_Icc_self hθ₀)]
  linarith [(strand_re_mem u ((strandPerm u ^ k) a) ((u.length + 2) * (θ₀ / (2 * Real.pi)))).2]

/-- The depth is in the twist exactly at the angles after its beginning. -/
theorem length_le_depth_iff {θ : ℝ} :
    (u.length : ℝ) ≤ (u.length + 2) * (θ / (2 * Real.pi)) ↔ centre u - halfWidth u ≤ θ := by
  have e : centre u - halfWidth u = 2 * Real.pi * ((u.length : ℝ) / (u.length + 2)) := by
    unfold centre halfWidth
    field_simp
    ring
  rw [e, ← le_div_iff₀' (by positivity : (0 : ℝ) < 2 * Real.pi),
    div_le_iff₀' (by positivity : (0 : ℝ) < (u.length : ℝ) + 2)]

/-- The depth is before the twist exactly at the angles up to its beginning. -/
theorem depth_le_length_iff {θ : ℝ} :
    (u.length + 2) * (θ / (2 * Real.pi)) ≤ u.length ↔ θ ≤ centre u - halfWidth u := by
  have e : centre u - halfWidth u = 2 * Real.pi * ((u.length : ℝ) / (u.length + 2)) := by
    unfold centre halfWidth
    field_simp
    ring
  rw [e, ← le_div_iff₀' (by positivity : (0 : ℝ) < (u.length : ℝ) + 2),
    div_le_iff₀' (by positivity : (0 : ℝ) < 2 * Real.pi)]

/-- During the twist the old strands rest in their slots. -/
theorem oldRadius_of_twist (a : Fin (n + 1)) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * Real.pi)
    (h : centre u - halfWidth u ≤ θ) :
    oldRadius u a θ = (n : ℝ) + 1 - ((strandPerm u a).val : ℝ) ∧ oldHeight u a θ = 0 := by
  have hd := (length_le_depth_iff u).2 h
  have hp := isBraidPath_strand u (Λ := (u.length : ℝ) + 2) (by linarith)
  constructor
  · rw [oldRadius, pathLoopR_of_mem_Icc hp a ⟨h0, h1⟩, strand_of_length_le u a hd,
      Complex.natCast_re]
    push_cast
    ring
  · rw [oldHeight, pathLoopZ_of_mem_Icc hp a ⟨h0, h1⟩, strand_of_length_le u a hd,
      Complex.natCast_im, neg_zero]

/-- Before the twist the bump vanishes. -/
theorem bump_of_le_twist {θ : ℝ} (h0 : 0 ≤ θ) (h : θ ≤ centre u - halfWidth u) :
    bump (halfWidth u) (θ - centre u) = 0 := by
  have hc : centre u = 2 * Real.pi - halfWidth u := rfl
  refine bump_of_cos_le ?_
  rw [← Real.cos_neg]
  exact cos_le_cos_of_far (halfWidth_pos u).le (by linarith) (by linarith)

/-- The bump is the same at angles that differ by full turns. -/
theorem bump_add_int_mul (δ x : ℝ) (k : ℤ) : bump δ (x + k * (2 * Real.pi)) = bump δ x := by
  rw [bump, bump, Real.cos_add_int_mul_two_pi]

/-- During the twist the strand in the last slot makes the dip. -/
theorem dipAt_of_twist (a : Fin (n + 1)) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 2 * Real.pi)
    (h : centre u - halfWidth u ≤ θ) : dipAt u a θ =
      if strandPerm u a = Fin.last n then bump (halfWidth u) (θ - centre u) else 0 := by
  rw [dipAt, (oldRadius_of_twist u a h0 h1 h).1]
  split_ifs with ha
  · rw [ha, Fin.val_last, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  · have hlt : ((strandPerm u a).val : ℝ) + 1 ≤ n := by
      exact_mod_cast lt_of_le_of_ne (Nat.lt_succ_iff.1 (strandPerm u a).isLt)
        fun e => ha (Fin.ext (by simpa using e))
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- If the last slot is fixed, its strand makes the dip in every turn. -/
theorem dipAt_eq (hlast : strandPerm u (Fin.last n) = Fin.last n) (a : Fin (n + 1)) (θ : ℝ) :
    dipAt u a θ = if a = Fin.last n then bump (halfWidth u) (θ - centre u) else 0 := by
  obtain ⟨k, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
  have e : θ₀ + (k : ℝ) * (2 * Real.pi) - centre u = θ₀ - centre u + k * (2 * Real.pi) := by ring
  have hd : dipAt u a (θ₀ + k * (2 * Real.pi)) = dipAt u ((strandPerm u ^ k) a) θ₀ := by
    rw [dipAt, dipAt, (isConfLoop_old u).shift_r_int, e, bump_add_int_mul]
  rw [hd, e, bump_add_int_mul]
  rcases le_total θ₀ (centre u - halfWidth u) with h | h
  · rw [dipAt, bump_of_le_twist u hθ₀.1 h, zero_mul, ite_self]
  · have hk : (strandPerm u ^ (1 + k)) (Fin.last n) = Fin.last n :=
      Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hlast _
    have ha : strandPerm u ((strandPerm u ^ k) a) = Fin.last n ↔ a = Fin.last n := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add]
      exact ⟨fun h => (strandPerm u ^ (1 + k)).injective (h.trans hk.symm), fun h => h ▸ hk⟩
    rw [dipAt_of_twist u _ hθ₀.1 hθ₀.2.le h, if_congr ha rfl rfl]

/-- The radii of the old strands in the deformed loop, if the last slot is fixed: its strand
dips. -/
theorem radius_castSucc (hlast : strandPerm u (Fin.last n) = Fin.last n) (a : Fin (n + 1))
    (θ : ℝ) : radius u a.castSucc θ = oldRadius u a (θ + centre u) +
      (4 - if a = Fin.last n then 3 * bump (halfWidth u) θ else 0) := by
  simp only [radius, radiusAt, Fin.lastCases_castSucc, dipAt_eq u hlast, add_sub_cancel_right,
    mul_ite, mul_zero]

/-- The heights of the old strands in the deformed loop. -/
theorem height_castSucc (b : Bool) (a : Fin (n + 1)) (θ : ℝ) :
    height u b a.castSucc θ = oldHeight u a (θ + centre u) := by
  simp [height, heightAt]

/-- Where the bump is not zero, the strand before the last is in its slot. -/
theorem oldRadius_last_of_bump (hlast : strandPerm u (Fin.last n) = Fin.last n) {θ : ℝ}
    (hb : bump (halfWidth u) (θ - centre u) ≠ 0) :
    oldRadius u (Fin.last n) θ = 1 ∧ oldHeight u (Fin.last n) θ = 0 := by
  obtain ⟨k, θ₀, hθ₀, rfl⟩ := exists_int_mul_add_mem_Ico θ
  have hk : (strandPerm u ^ k) (Fin.last n) = Fin.last n :=
    Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hlast k
  rw [(isConfLoop_old u).shift_r_int, (isConfLoop_old u).shift_z_int, hk]
  have hge : centre u - halfWidth u ≤ θ₀ := by
    by_contra hlt
    refine hb ?_
    rw [add_sub_right_comm, bump_add_int_mul]
    exact bump_of_le_twist u hθ₀.1 (not_le.1 hlt).le
  obtain ⟨hr, hz⟩ := oldRadius_of_twist u (Fin.last n) hθ₀.1 hθ₀.2.le hge
  exact ⟨by rw [hr, hlast, Fin.val_last]; ring, hz⟩

/-- The dip is at most `1`. -/
theorem dipAt_le_one (a : Fin (n + 1)) (θ : ℝ) : dipAt u a θ ≤ 1 :=
  mul_le_one₀ (bump_le_one _ _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

/-- The word on `n + 2` strands: `u` followed by the full twist of the last two. -/
def twisted (i : Fin (n + 1 + 1 - 1)) (b : Bool) : List (Fin (n + 1 + 1 - 1) × Bool) :=
  u.map liftLetter ++ [(i, b), (i, b)]

variable (i : Fin (n + 1 + 1 - 1)) (b : Bool)

/-- The full twist leaves the slots. -/
theorem strandPerm_twist :
    strandPerm ([(i, b), (i, b)] : List (Fin (n + 1 + 1 - 1) × Bool)) = 1 := by
  refine Equiv.ext fun k => ?_
  rw [strandPerm_cons, strandPerm_cons, strandPerm_nil, one_mul, Equiv.Perm.mul_apply]
  exact adjSwap_adjSwap i k

/-- The permutation of the twisted word on the old slots. -/
theorem strandPerm_twisted_castSucc (a : Fin (n + 1)) :
    strandPerm (twisted u i b) a.castSucc = (strandPerm u a).castSucc := by
  rw [twisted, strandPerm_append, strandPerm_twist, one_mul, strandPerm_map_liftLetter_castSucc]

/-- The permutation of the twisted word fixes the last slot. -/
theorem strandPerm_twisted_last :
    strandPerm (twisted u i b) (Fin.last (n + 1)) = Fin.last (n + 1) := by
  rw [twisted, strandPerm_append, strandPerm_twist, one_mul, strandPerm_map_liftLetter_last]

/-- The radii of the deformed loop are smooth. -/
theorem contDiff_radiusAt (k : Fin (n + 2)) : ContDiff ℝ ∞ (radiusAt u k) := by
  induction k using Fin.lastCases with
  | last => simpa [radiusAt] using contDiff_const
  | cast a =>
    simp only [radiusAt, Fin.lastCases_castSucc, dipAt]
    have h := (isConfLoop_old u).contDiff_r a
    exact h.add (contDiff_const.sub (contDiff_const.mul
      (((contDiff_bump _).comp (contDiff_id.sub contDiff_const)).mul
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub h)))))

/-- The heights of the deformed loop are smooth. -/
theorem contDiff_heightAt (k : Fin (n + 2)) : ContDiff ℝ ∞ (heightAt u b k) := by
  induction k using Fin.lastCases with
  | last =>
    simp only [heightAt, Fin.lastCases_last]
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.sub contDiff_const))
  | cast a =>
    simp only [heightAt, Fin.lastCases_castSucc]
    exact (isConfLoop_old u).contDiff_z a

/-- The radii of the deformed loop are positive. -/
theorem radiusAt_pos (k : Fin (n + 2)) (θ : ℝ) : 0 < radiusAt u k θ := by
  induction k using Fin.lastCases with
  | last => simp [radiusAt]
  | cast a =>
    simp only [radiusAt, Fin.lastCases_castSucc]
    linarith [one_le_oldRadius u a θ, dipAt_le_one u a θ]

/-- The monodromy of the radii of the deformed loop. -/
theorem radiusAt_add_two_pi (k : Fin (n + 2)) (θ : ℝ) :
    radiusAt u k (θ + 2 * Real.pi) = radiusAt u (strandPerm (twisted u i b) k) θ := by
  induction k using Fin.lastCases with
  | last => rw [strandPerm_twisted_last]; simp [radiusAt]
  | cast a =>
    rw [strandPerm_twisted_castSucc]
    have e : θ + 2 * Real.pi - centre u = θ - centre u + 2 * Real.pi := by ring
    simp only [radiusAt, Fin.lastCases_castSucc, dipAt, (isConfLoop_old u).shift_r, e,
      bump_add_two_pi]

/-- The monodromy of the heights of the deformed loop. -/
theorem heightAt_add_two_pi (k : Fin (n + 2)) (θ : ℝ) :
    heightAt u b k (θ + 2 * Real.pi) = heightAt u b (strandPerm (twisted u i b) k) θ := by
  induction k using Fin.lastCases with
  | last =>
    rw [strandPerm_twisted_last]
    simp only [heightAt, Fin.lastCases_last]
    have e : θ + 2 * Real.pi - centre u = θ - centre u + 2 * Real.pi := by ring
    rw [e, Real.sin_add_two_pi]
  | cast a =>
    rw [strandPerm_twisted_castSucc]
    simp only [heightAt, Fin.lastCases_castSucc, (isConfLoop_old u).shift_z]

/-! ### The two letters of the twist -/

/-- The strands of the twisted word before the twist. -/
theorem strand_twisted_of_le (k : Fin (n + 2)) {s : ℝ} (hs : s ≤ u.length) :
    strand (twisted u i b) k s = strand (u.map liftLetter) k s :=
  strand_append_of_le _ _ k (by simpa using hs)

/-- The strands of the twisted word during the twist, in the slot `k`. -/
theorem strand_twisted_of_ge (k : Fin (n + 2)) {s : ℝ} (hs : (u.length : ℝ) ≤ s) :
    strand (twisted u i b) k s = strand ([(i, b), (i, b)] : List (Fin (n + 1 + 1 - 1) × Bool))
      (strandPerm (u.map liftLetter) k) (s - u.length) := by
  rw [twisted, strand_append_of_ge _ _ k (by simpa using hs), List.length_map]

variable {i}

/-- During the twist a strand outside the last two slots stays. -/
theorem twist_of_lt (hi : i.val = n) {k : Fin (n + 2)} (hk : k.val < n) {s : ℝ} :
    strand ([(i, b), (i, b)] : List (Fin (n + 1 + 1 - 1) × Bool)) k s = (k.val : ℂ) := by
  have h1 : k.val ≠ i.val := by omega
  have h2 : k.val ≠ i.val + 1 := by omega
  have hk' : BraidGroup.adjSwap (n + 2) i k = k := Fin.ext (adjSwap_val_other i h1 h2)
  simp only [strand_cons, strand_nil, hk']
  split_ifs <;> simp [halfTurn_other (a := (i, b)) h1 h2]

/-- During the twist the two last strands stay between their slots. -/
theorem twist_re_mem (hi : i.val = n) {k : Fin (n + 2)} (hk : n ≤ k.val) {s : ℝ} :
    (n : ℝ) ≤ (strand ([(i, b), (i, b)] : List (Fin (n + 1 + 1 - 1) × Bool)) k s).re ∧
      (strand ([(i, b), (i, b)] : List (Fin (n + 1 + 1 - 1) × Bool)) k s).re ≤ n + 1 := by
  have hh : ∀ k : Fin (n + 2), n ≤ k.val → ∀ s,
      (n : ℝ) ≤ (halfTurn (i, b) k s).re ∧ (halfTurn (i, b) k s).re ≤ n + 1 := by
    intro k hk s
    rcases (show k.val = i.val ∨ k.val = i.val + 1 by omega) with h | h
    · simpa [hi] using halfTurn_left_re (i, b) h s
    · simpa [hi] using halfTurn_right_re (i, b) h s
  have hh' : ∀ k : Fin (n + 2), n ≤ k.val → n ≤ (BraidGroup.adjSwap (n + 2) i k).val := by
    intro k hk
    rcases (show k.val = i.val ∨ k.val = i.val + 1 by omega) with h | h
    · rw [adjSwap_val_left i h]; omega
    · rw [adjSwap_val_right i h]; omega
  simp only [strand_cons, strand_nil]
  split_ifs
  · exact hh k hk s
  · exact hh _ (hh' k hk) _
  · rw [Complex.natCast_re]
    have h1 := hh' _ (hh' k hk)
    have h2 := (BraidGroup.adjSwap (n + 2) i (BraidGroup.adjSwap (n + 2) i k)).isLt
    constructor
    · exact_mod_cast h1
    · exact_mod_cast (show (BraidGroup.adjSwap (n + 2) i (BraidGroup.adjSwap (n + 2) i k)).val ≤
        n + 1 by omega)

/-- The height of the right strand of a letter above the left one. -/
theorem halfTurn_im_sub {k l : Fin (n + 2)} (hk : k.val = i.val) (hl : l.val = i.val + 1)
    (s : ℝ) : (halfTurn (i, b) k s).im - (halfTurn (i, b) l s).im =
      -Real.sin (turnAngle b s) := by
  rw [halfTurn_left _ hk, halfTurn_right _ hl]
  simp [Complex.exp_ofReal_mul_I_im]
  ring

/-- The height difference of the last two strands during the twist has the sign of the height of
the tilted circle, and in the middle the last strand is the outer one. -/
theorem twist_pattern (hi : i.val = n) {s : ℝ} (h0 : 0 < s) (h2 : s < 2) :
    let P := strand ([(i, b), (i, b)] : List (Fin (n + 1 + 1 - 1) × Bool))
      (Fin.last n).castSucc s
    let Q := strand ([(i, b), (i, b)] : List (Fin (n + 1 + 1 - 1) × Bool)) (Fin.last (n + 1)) s
    (s = 1 → 0 < P.re - Q.re) ∧ (s < 1 → 0 < (P.im - Q.im) * (-sign b)) ∧
      (1 < s → 0 < (P.im - Q.im) * sign b) := by
  intro P Q
  have hl : ((Fin.last n).castSucc : Fin (n + 2)).val = i.val := by simp [hi]
  have hr : (Fin.last (n + 1) : Fin (n + 2)).val = i.val + 1 := by simp [hi]
  have hP : P = if s ≤ 1 then halfTurn (i, b) (Fin.last n).castSucc s
      else halfTurn (i, b) (Fin.last (n + 1)) (s - 1) := by
    simp only [P, strand_cons, strand_nil]
    have e : BraidGroup.adjSwap (n + 2) i (Fin.last n).castSucc = Fin.last (n + 1) :=
      Fin.ext ((adjSwap_val_left i hl).trans hr.symm)
    rw [e]
    split_ifs with h h'
    · rfl
    · rfl
    · linarith
  have hQ : Q = if s ≤ 1 then halfTurn (i, b) (Fin.last (n + 1)) s
      else halfTurn (i, b) (Fin.last n).castSucc (s - 1) := by
    simp only [Q, strand_cons, strand_nil]
    have e : BraidGroup.adjSwap (n + 2) i (Fin.last (n + 1)) = (Fin.last n).castSucc :=
      Fin.ext ((adjSwap_val_right i hr).trans hl.symm)
    rw [e]
    split_ifs with h h'
    · rfl
    · rfl
    · linarith
  have hsin : ∀ t, 0 < t → t < 1 → 0 < Real.sin (turnAngle b t) * sign b := by
    intro t ht0 ht1
    have h := crossBump_pos ht0 ht1
    rw [crossBump] at h
    cases b <;> simpa [turnAngle, sign] using h
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hP, hQ, h, if_pos le_rfl, if_pos le_rfl, halfTurn_left_re_eq _ hl,
      halfTurn_right_re_eq _ hr, Real.smoothTransition.one, mul_one, Real.cos_pi]
    linarith
  · rw [hP, hQ, if_pos h.le, if_pos h.le, halfTurn_im_sub b hl hr]
    nlinarith [hsin s h0 h]
  · rw [hP, hQ, if_neg h.not_ge, if_neg h.not_ge]
    have := halfTurn_im_sub b hl hr (s - 1)
    rw [show (halfTurn (i, b) (Fin.last (n + 1)) (s - 1)).im -
      (halfTurn (i, b) (Fin.last n).castSucc (s - 1)).im = Real.sin (turnAngle b (s - 1)) by
        linarith]
    exact hsin _ (by linarith) (by linarith)

/-- The radial and vertical positions of the twisted word in the first turn. -/
theorem strandPos_twisted (k : Fin (n + 2)) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    strandPos (twisted u i b) k θ =
      pagePos (n + 2) (strand (twisted u i b) k ((u.length + 2) * (θ / (2 * Real.pi)))) := by
  rw [strandPos_of_mem_Ico _ k hθ.1 hθ.2]
  simp [twisted]

variable (i)

/-- **The homotopy**: the closed braid of the twisted word is homotopic to the deformed loop. -/
theorem confHomotopic_radius_height (hi : i.val = n) :
    ConfHomotopic (strandPerm (twisted u i b)) (fun k θ => (strandPos (twisted u i b) k θ).1)
      (fun k θ => (strandPos (twisted u i b) k θ).2) (radius u) (height u b) := by
  set w := twisted u i b with hw
  have hc := isConfLoop_strandPos w
  have hδ := halfWidth_pos u
  have hδπ := halfWidth_le_pi u
  have hcen : centre u = 2 * Real.pi - halfWidth u := rfl
  have H : ConfHomotopic (strandPerm w) (fun k θ => (strandPos w k θ).1)
      (fun k θ => (strandPos w k θ).2) (radiusAt u) (heightAt u b) := by
    refine ConfHomotopic.of_pattern_Ico hc (contDiff_radiusAt u) (contDiff_heightAt u b)
      (radiusAt_pos u) (radiusAt_add_two_pi u i b) (heightAt_add_two_pi u i b)
      fun θ hθ k l hkl => ?_
    have hp := isBraidPath_strand u (Λ := (u.length : ℝ) + 2) (by linarith)
    set s := ((u.length : ℝ) + 2) * (θ / (2 * Real.pi)) with hs
    simp only [hw, strandPos_twisted u b _ hθ, ← hs, pagePos, Nat.cast_add, Nat.cast_ofNat]
    by_cases hsL : s ≤ u.length
    · -- before the twist the old strands are moved outwards, the last is idle inside
      have hdip : ∀ a, dipAt u a θ = 0 := fun a => by
        rw [dipAt, bump_of_le_twist u hθ.1 ((depth_le_length_iff u).1 hsL), zero_mul]
      have hcast : ∀ a : Fin (n + 1),
          (n : ℝ) + 2 - (strand w a.castSucc s).re = oldRadius u a θ + 1 ∧
            -(strand w a.castSucc s).im = oldHeight u a θ := by
        intro a
        rw [hw, strand_twisted_of_le u i b _ hsL, strand_map_liftLetter_castSucc, oldRadius,
          oldHeight, pathLoopR_of_mem_Icc hp a (Set.Ico_subset_Icc_self hθ),
          pathLoopZ_of_mem_Icc hp a (Set.Ico_subset_Icc_self hθ), ← hs]
        constructor
        · push_cast
          ring
        · rfl
      have hq : (n : ℝ) + 2 - (strand w (Fin.last (n + 1)) s).re = 1 := by
        rw [hw, strand_twisted_of_le u i b _ hsL, strand_map_liftLetter_last, Complex.natCast_re]
        push_cast
        ring
      induction k using Fin.lastCases with
      | last =>
        induction l using Fin.lastCases with
        | last => exact absurd rfl hkl
        | cast a =>
          left
          simp only [← hw, hq, (hcast a).1, radiusAt, Fin.lastCases_last, Fin.lastCases_castSucc,
            hdip]
          refine mul_pos_of_neg_of_neg ?_ ?_ <;> linarith [one_le_oldRadius u a θ]
      | cast a =>
        induction l using Fin.lastCases with
        | last =>
          left
          simp only [← hw, hq, (hcast a).1, radiusAt, Fin.lastCases_last, Fin.lastCases_castSucc,
            hdip]
          refine mul_pos ?_ ?_ <;> linarith [one_le_oldRadius u a θ]
        | cast c =>
          simp only [← hw, (hcast a).1, (hcast c).1, (hcast a).2, (hcast c).2, radiusAt, heightAt,
            Fin.lastCases_castSucc, hdip, mul_zero, sub_zero]
          have hac : a ≠ c := fun e => hkl (e ▸ rfl)
          rcases (isConfLoop_old u).ne_or_ne θ hac with h | h
          · left
            simpa [add_sub_add_right_eq_sub] using mul_self_pos.2 (sub_ne_zero.2 h)
          · right
            exact mul_self_pos.2 (sub_ne_zero.2 h)
    · -- during the twist the two last strands turn about each other, the others rest outside
      rw [not_le] at hsL
      have hθc : centre u - halfWidth u ≤ θ := (length_le_depth_iff u).1 hsL.le
      have hold := fun a => oldRadius_of_twist u a hθ.1 hθ.2.le hθc
      have hdip := fun a => dipAt_of_twist u a hθ.1 hθ.2.le hθc
      have hslot : ∀ a : Fin (n + 1), strand w a.castSucc s =
          strand ([(i, b), (i, b)] : List (Fin (n + 1 + 1 - 1) × Bool))
            (strandPerm u a).castSucc (s - u.length) := fun a => by
        rw [hw, strand_twisted_of_ge u i b _ hsL.le, strandPerm_map_liftLetter_castSucc]
      have hq : strand w (Fin.last (n + 1)) s =
          strand ([(i, b), (i, b)] : List (Fin (n + 1 + 1 - 1) × Bool))
            (Fin.last (n + 1)) (s - u.length) := by
        rw [hw, strand_twisted_of_ge u i b _ hsL.le, strandPerm_map_liftLetter_last]
      have hfar : ∀ a : Fin (n + 1), strandPerm u a ≠ Fin.last n →
          (n : ℝ) + 2 - (strand w a.castSucc s).re = (n : ℝ) + 2 - (strandPerm u a).val ∧
            ((strandPerm u a).val : ℝ) + 1 ≤ n := fun a ha => by
        have hlt : (strandPerm u a).val < n := lt_of_le_of_ne
          (Nat.lt_succ_iff.1 (strandPerm u a).isLt) fun e => ha (Fin.ext (by simpa using e))
        refine ⟨?_, by exact_mod_cast hlt⟩
        rw [hslot, twist_of_lt b hi (by simpa using hlt), Complex.natCast_re]
        simp
      have hnear : (n : ℝ) ≤ (strand w (Fin.last (n + 1)) s).re := by
        rw [hq]
        exact (twist_re_mem b hi (by simp)).1
      have hnear' : ∀ a : Fin (n + 1), strandPerm u a = Fin.last n →
          (n : ℝ) ≤ (strand w a.castSucc s).re := fun a ha => by
        rw [hslot, ha]
        exact (twist_re_mem b hi (by simp)).1
      -- the pair of the last two
      have hpair : ∀ a : Fin (n + 1), strandPerm u a = Fin.last n →
          0 < ((strand w a.castSucc s).re - (strand w (Fin.last (n + 1)) s).re) *
            (3 - (oldRadius u a θ + (4 - 3 * bump (halfWidth u) (θ - centre u)))) ∨
          0 < (-(strand w (Fin.last (n + 1)) s).im - -(strand w a.castSucc s).im) *
            (sign b * Real.sin (θ - centre u) - oldHeight u a θ) := by
        intro a ha
        have hx : θ - centre u = halfWidth u * (s - u.length - 1) := by
          have h2π := halfWidth_mul u
          have e : halfWidth u * s = θ := by
            rw [hs, ← mul_assoc, h2π, mul_div_cancel₀ θ (by positivity)]
          rw [hcen]
          linear_combination h2π - e
        have h0 : 0 < s - u.length := by linarith
        have h2 : s - u.length < 2 := by
          have : s < (u.length : ℝ) + 2 := by
            rw [hs]
            refine mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 hθ.2)
          linarith
        obtain ⟨hmid, hl, hr⟩ := twist_pattern b hi h0 h2
        rw [← hq] at hmid hl hr
        have hP : strand ([(i, b), (i, b)] : List (Fin (n + 1 + 1 - 1) × Bool))
            (Fin.last n).castSucc (s - u.length) = strand w a.castSucc s := by
          rw [hslot, ha]
        rw [hP] at hmid hl hr
        rw [(hold _).1, (hold _).2, ha, Fin.val_last]
        rcases lt_trichotomy (s - u.length) 1 with h | h | h
        · right
          have hsin : Real.sin (θ - centre u) < 0 :=
            Real.sin_neg_of_neg_of_neg_pi_lt (by rw [hx]; nlinarith) (by rw [hx]; nlinarith)
          have := mul_pos (hl h) (neg_pos.2 hsin)
          linarith
        · left
          rw [bump_of_cos_eq_one hδ hδπ (by rw [hx, h, sub_self, mul_zero, Real.cos_zero])]
          have := hmid h
          nlinarith
        · right
          have hsin : 0 < Real.sin (θ - centre u) :=
            Real.sin_pos_of_pos_of_lt_pi (by rw [hx]; nlinarith) (by rw [hx]; nlinarith)
          have := mul_pos (hr h) hsin
          linarith
      have hb3 := bump_le_one (halfWidth u) (θ - centre u)
      induction k using Fin.lastCases with
      | last =>
        induction l using Fin.lastCases with
        | last => exact absurd rfl hkl
        | cast a =>
          simp only [← hw, radiusAt, heightAt, Fin.lastCases_last, Fin.lastCases_castSucc, hdip]
          by_cases ha : strandPerm u a = Fin.last n
          · rw [if_pos ha]
            refine (hpair a ha).imp (fun h => lt_of_lt_of_eq h (by ring)) id
          · left
            rw [(hfar a ha).1, if_neg ha, (hold a).1]
            refine mul_pos_of_neg_of_neg ?_ ?_ <;> linarith [(hfar a ha).2]
      | cast a =>
        induction l using Fin.lastCases with
        | last =>
          simp only [← hw, radiusAt, heightAt, Fin.lastCases_last, Fin.lastCases_castSucc, hdip]
          by_cases ha : strandPerm u a = Fin.last n
          · rw [if_pos ha]
            refine (hpair a ha).imp (fun h => lt_of_lt_of_eq h (by ring))
              (fun h => lt_of_lt_of_eq h (by ring))
          · left
            rw [(hfar a ha).1, if_neg ha, (hold a).1]
            refine mul_pos ?_ ?_ <;> linarith [(hfar a ha).2]
        | cast c =>
          left
          simp only [← hw, radiusAt, Fin.lastCases_castSucc, (hold a).1, (hold c).1, hdip]
          have hac : strandPerm u a ≠ strandPerm u c := fun e =>
            hkl (congrArg Fin.castSucc ((strandPerm u).injective e))
          by_cases ha : strandPerm u a = Fin.last n
          · have hc' : strandPerm u c ≠ Fin.last n := fun e => hac (ha.trans e.symm)
            rw [if_pos ha, if_neg hc', (hfar c hc').1, ha, Fin.val_last]
            refine mul_pos_of_neg_of_neg ?_ ?_ <;> nlinarith [(hfar c hc').2, hnear' a ha,
              bump_nonneg (halfWidth u) (θ - centre u)]
          · by_cases hc' : strandPerm u c = Fin.last n
            · rw [if_pos hc', if_neg ha, (hfar a ha).1, hc', Fin.val_last]
              refine mul_pos ?_ ?_ <;> nlinarith [(hfar a ha).2, hnear' c hc',
                bump_nonneg (halfWidth u) (θ - centre u)]
            · rw [(hfar a ha).1, (hfar c hc').1, if_neg ha, if_neg hc']
              have hne : ((strandPerm u a).val : ℝ) ≠ (strandPerm u c).val := fun e =>
                hac (Fin.ext (by exact_mod_cast e))
              have := mul_self_pos.2 (sub_ne_zero.2 hne.symm)
              linarith
  exact H.trans (ConfHomotopic.comp_reparam H.isConfLoop_right
    (φ := fun θ => θ + centre u) (contDiff_id.add contDiff_const) fun θ => by ring)

end MeridianStrand

end Braid
