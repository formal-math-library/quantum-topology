/-
The places where the legs of the pictures cross the rim.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LegForks
import Canon.Bridge.Proofs.GilmerMasbaum.Position.RimArcs
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalLinks
import Canon.Skein.CableCentre

/-!
# Legs across the rim

A leg is the graph `x = s H y`: upright but near the crossing height, where it is the ray of slope
`x / y = s`.  It then crosses every circle near the rim of the standard handlebody once, along a
radius, and stays to the right of the holes and of the petals round them.  The slopes of the legs
lie in a short interval divided in slots, one for each banded point, and the arc of a point on the
rim is affine on every strand of its cable, with one width for all strands.

## Main definitions

* `Canon.BHMVPlanar.legLevel g`: the function `H`.
* `Canon.BHMVPlanar.legSlope g c q`: the slope of the leg at the place `q`.
* `Canon.BHMVPlanar.rimSlope g c ε i`: the slopes along the arc of the point `i`.
* `Canon.BHMVPlanar.rimPoint g s`: the point of the rim of slope `s`.

## Main results

* `Canon.BHMVPlanar.sq_leg_lt`, `Canon.BHMVPlanar.lt_sq_leg`: the two sides of a leg.
* `Canon.BHMVPlanar.rimSlope_cableStrand`: the strands of a cable follow the legs.
-/

noncomputable section

open Set Real Finset
open Canon.PlanarMatching (bundleSize bundleSize_eq_sum)
open scoped ContDiff

namespace Canon.BHMVPlanar

/-- The position of the legs beside the petals. -/
def crossPosition (g : ℕ) : ℝ := 3 * g + 5 / 4

/-- The height at which the legs cross the rim. -/
def crossHeight (g : ℕ) : ℝ := √((3 * (g : ℝ) + 2) ^ 2 - crossPosition g ^ 2)

/-- The half height of the window round a crossing. -/
def crossWindow (g : ℕ) : ℝ := 1 / (1000 * ((g : ℝ) + 1))

/-- The least slope of a leg. -/
def slopeBase (g : ℕ) : ℝ := crossPosition g / crossHeight g

/-- The length of the interval of the slopes of the legs. -/
def slopeSpan (g : ℕ) : ℝ := crossWindow g / (4 * (3 * (g : ℝ) + 2))

theorem crossPosition_pos (g : ℕ) : 0 < crossPosition g := by
  unfold crossPosition; positivity

theorem sq_crossHeight (g : ℕ) :
    crossHeight g ^ 2 + crossPosition g ^ 2 = (3 * (g : ℝ) + 2) ^ 2 := by
  rw [crossHeight, sq_sqrt (by unfold crossPosition; nlinarith [(Nat.cast_nonneg g : (0:ℝ) ≤ g)]),
    sub_add_cancel]

theorem crossHeight_mem (g : ℕ) : crossHeight g ∈ Ioo (3 / 2 : ℝ) (3 * g + 2) := by
  have h := sq_crossHeight g
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h0 : 0 ≤ crossHeight g := sqrt_nonneg _
  simp only [crossPosition] at h
  exact ⟨by nlinarith, by nlinarith⟩

theorem crossHeight_pos (g : ℕ) : 0 < crossHeight g := by linarith [(crossHeight_mem g).1]

theorem crossWindow_mem (g : ℕ) : crossWindow g ∈ Ioc (0 : ℝ) (1 / 1000) := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨by unfold crossWindow; positivity, ?_⟩
  unfold crossWindow
  gcongr
  linarith

theorem slopeSpan_mem (g : ℕ) : slopeSpan g ∈ Ioc (0 : ℝ) (1 / 8000) := by
  obtain ⟨h, h'⟩ := crossWindow_mem g
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  refine ⟨by unfold slopeSpan; positivity, ?_⟩
  rw [slopeSpan, div_le_iff₀ (by positivity)]
  nlinarith

theorem slopeBase_pos (g : ℕ) : 0 < slopeBase g :=
  div_pos (crossPosition_pos g) (crossHeight_pos g)

theorem slopeBase_mul_crossHeight (g : ℕ) : slopeBase g * crossHeight g = crossPosition g :=
  div_mul_cancel₀ _ (crossHeight_pos g).ne'

/-- The slopes times twice the window are small. -/
theorem slopeBase_mul_crossWindow_le (g : ℕ) : slopeBase g * crossWindow g ≤ 1 / 500 := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h1 := (crossHeight_mem g).1
  have hb : slopeBase g ≤ 2 / 3 * crossPosition g := by
    rw [slopeBase, div_le_iff₀ (crossHeight_pos g)]
    nlinarith [crossPosition_pos g]
  have h0 := (crossWindow_mem g).1
  calc slopeBase g * crossWindow g ≤ 2 / 3 * crossPosition g * crossWindow g := by gcongr
    _ ≤ 1 / 500 := by
      rw [crossPosition, crossWindow, mul_one_div, div_le_iff₀ (by positivity)]
      linarith

/-! ### The level of a leg -/

/-- The height itself in the window round the crossing and the crossing height away from it. -/
def legLevel (g : ℕ) (y : ℝ) : ℝ :=
  crossHeight g + smoothTransition (2 - ((y - crossHeight g) / crossWindow g) ^ 2) *
    (y - crossHeight g)

theorem contDiff_legLevel (g : ℕ) : ContDiff ℝ ∞ (legLevel g) :=
  contDiff_const.add ((smoothTransition.contDiff.comp (contDiff_const.sub
    (((contDiff_id.sub contDiff_const).div_const _).pow 2))).mul (contDiff_id.sub contDiff_const))

theorem legLevel_of_abs_le {g : ℕ} {y : ℝ} (h : |y - crossHeight g| ≤ crossWindow g) :
    legLevel g y = y := by
  have hw := (crossWindow_mem g).1
  rw [legLevel, smoothTransition.one_of_one_le, one_mul, add_sub_cancel]
  have : ((y - crossHeight g) / crossWindow g) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hw]
    exact (div_le_one hw).2 h
  linarith

theorem legLevel_of_le_abs {g : ℕ} {y : ℝ} (h : 2 * crossWindow g ≤ |y - crossHeight g|) :
    legLevel g y = crossHeight g := by
  have hw := (crossWindow_mem g).1
  rw [legLevel, smoothTransition.zero_of_nonpos, zero_mul, add_zero]
  have h2 : 2 ≤ |(y - crossHeight g) / crossWindow g| := by
    rw [abs_div, abs_of_pos hw]
    exact (le_div_iff₀ hw).2 h
  nlinarith [sq_abs ((y - crossHeight g) / crossWindow g)]

/-- Below the lower cut and above the upper one a leg is upright. -/
theorem legLevel_of_le {g : ℕ} {y : ℝ} (h : y ≤ 4 / 5 ∨ netHeight g - 3 / 2 ≤ y) :
    legLevel g y = crossHeight g := by
  refine legLevel_of_le_abs ?_
  obtain ⟨h1, h2⟩ := crossHeight_mem g
  have hw := crossWindow_mem g
  simp only [netHeight, Set.mem_Ioc] at *
  rcases h with h | h
  · exact le_abs.2 (.inr (by linarith))
  · exact le_abs.2 (.inl (by linarith))

theorem abs_legLevel_sub_le (g : ℕ) (y : ℝ) :
    |legLevel g y - crossHeight g| ≤ 2 * crossWindow g := by
  rcases le_or_gt (2 * crossWindow g) |y - crossHeight g| with h | h
  · rw [legLevel_of_le_abs h, sub_self, abs_zero]
    linarith [(crossWindow_mem g).1]
  · rw [legLevel, add_sub_cancel_left, abs_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)) h.le

theorem legLevel_pos (g : ℕ) (y : ℝ) : 0 < legLevel g y := by
  have := abs_le.1 (abs_legLevel_sub_le g y)
  linarith [(crossHeight_mem g).1, (crossWindow_mem g).2]

theorem legLevel_le {g : ℕ} {y : ℝ} (h : y ≤ crossHeight g) : legLevel g y ≤ crossHeight g :=
  add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _)
    (by linarith))

theorem le_legLevel {g : ℕ} {y : ℝ} (h : crossHeight g ≤ y) : crossHeight g ≤ legLevel g y :=
  le_add_of_nonneg_right (mul_nonneg (smoothTransition.nonneg _) (by linarith))

variable {g : ℕ} {s : ℝ}

/-- A leg lies right of the petals and left of the rim. -/
theorem leg_mem (hs : s ∈ Icc (slopeBase g) (slopeBase g + slopeSpan g)) (y : ℝ) :
    s * legLevel g y ∈ Ioo (3 * (g : ℝ) + 6 / 5) (3 * g + 3 / 2) := by
  obtain ⟨hl, hu⟩ := abs_le.1 (abs_legLevel_sub_le g y)
  have hp := legLevel_pos g y
  have hs0 := slopeBase_pos g
  have hsp := slopeSpan_mem g
  have hw := slopeBase_mul_crossWindow_le g
  have hw0 := crossWindow_mem g
  have hX := slopeBase_mul_crossHeight g
  have hy := crossHeight_mem g
  have hsy : slopeSpan g * (crossHeight g + 2 * crossWindow g) ≤ 1 / 1000 := by
    have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    rw [slopeSpan, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc crossWindow g * (crossHeight g + 2 * crossWindow g)
        ≤ (1 / 1000) * (2 * (3 * (g : ℝ) + 2)) := by
          have := hy.2; have := hw0.2
          exact mul_le_mul hw0.2 (by linarith) (by linarith [hy.1, hw0.1]) (by norm_num)
      _ ≤ 1 / 1000 * (4 * (3 * (g : ℝ) + 2)) := by gcongr; norm_num
  simp only [crossPosition] at hX
  constructor
  · calc 3 * (g : ℝ) + 6 / 5 < slopeBase g * (crossHeight g - 2 * crossWindow g) := by linarith
      _ ≤ slopeBase g * legLevel g y := mul_le_mul_of_nonneg_left (by linarith) hs0.le
      _ ≤ s * legLevel g y := mul_le_mul_of_nonneg_right hs.1 hp.le
  · calc s * legLevel g y
        ≤ (slopeBase g + slopeSpan g) * (crossHeight g + 2 * crossWindow g) :=
          mul_le_mul hs.2 (by linarith) hp.le (by linarith [hsp.1])
      _ < 3 * (g : ℝ) + 3 / 2 := by linarith

/-- In the window a leg is a ray. -/
theorem leg_eq_ray {y : ℝ} (h : |y - crossHeight g| ≤ crossWindow g) :
    (s * legLevel g y) ^ 2 + y ^ 2 = (s ^ 2 + 1) * y ^ 2 := by
  rw [legLevel_of_abs_le h]
  ring

/-- Below the window a leg lies inside the rim. -/
theorem sq_leg_lt (hs : s ∈ Icc (slopeBase g) (slopeBase g + slopeSpan g)) {y : ℝ}
    (h₀ : -(4 / 5) ≤ y) (h : y ≤ crossHeight g - crossWindow g) :
    (s * legLevel g y) ^ 2 + y ^ 2 < (3 * (g : ℝ) + 2) ^ 2 - crossWindow g := by
  have hw0 := crossWindow_mem g
  have hy := crossHeight_mem g
  have hs0 := slopeBase_pos g
  have hH := legLevel_le (show y ≤ crossHeight g by linarith [hw0.1])
  have hX := slopeBase_mul_crossHeight g
  have hy2 : y ^ 2 ≤ (crossHeight g - crossWindow g) ^ 2 :=
    sq_le_sq' (by linarith [hy.1, hw0.2]) h
  have hsX : s * legLevel g y ≤ crossPosition g + slopeSpan g * crossHeight g := by
    calc s * legLevel g y ≤ (slopeBase g + slopeSpan g) * crossHeight g :=
          mul_le_mul hs.2 hH (legLevel_pos g y).le (by linarith [(slopeSpan_mem g).1])
      _ = _ := by rw [add_mul, hX]
  have hsq : (s * legLevel g y) ^ 2 ≤
      (crossPosition g + slopeSpan g * crossHeight g) ^ 2 := by
    refine sq_le_sq' ?_ hsX
    have : 0 ≤ s * legLevel g y := mul_nonneg (hs0.le.trans hs.1) (legLevel_pos g y).le
    linarith [crossPosition_pos g, mul_pos (slopeSpan_mem g).1 (crossHeight_pos g)]
  have hb : slopeSpan g * crossHeight g * (4 * (3 * (g : ℝ) + 2)) =
      crossWindow g * crossHeight g := by
    have : (3 * (g : ℝ) + 2) ≠ 0 := by positivity
    rw [slopeSpan]; field_simp
  have hXR : crossPosition g ≤ 3 * (g : ℝ) + 2 := by unfold crossPosition; linarith
  have hd0 := mul_pos (slopeSpan_mem g).1 (crossHeight_pos g)
  have hdR : slopeSpan g * crossHeight g ≤ 3 * (g : ℝ) + 2 :=
    (mul_le_of_le_one_left (crossHeight_pos g).le (by linarith [(slopeSpan_mem g).2])).trans hy.2.le
  have h2 : 2 * crossPosition g * (slopeSpan g * crossHeight g) ≤
      crossWindow g * crossHeight g / 2 := by
    linarith [mul_le_mul_of_nonneg_left hXR hd0.le]
  have h3 : (slopeSpan g * crossHeight g) ^ 2 ≤ crossWindow g * crossHeight g / 4 := by
    linarith [mul_le_mul_of_nonneg_left hdR hd0.le]
  have h4 : crossWindow g * (3 / 2) < crossWindow g * crossHeight g :=
    mul_lt_mul_of_pos_left hy.1 hw0.1
  have h5 : crossWindow g ^ 2 ≤ crossWindow g / 1000 := by
    linarith [mul_le_mul_of_nonneg_left hw0.2 hw0.1.le]
  have := sq_crossHeight g
  nlinarith

/-- Above the window a leg lies outside the rim. -/
theorem lt_sq_leg (hs : slopeBase g ≤ s) {y : ℝ} (h : crossHeight g + crossWindow g ≤ y) :
    (3 * (g : ℝ) + 2) ^ 2 + crossWindow g < (s * legLevel g y) ^ 2 + y ^ 2 := by
  have hw0 := crossWindow_mem g
  have hy := crossHeight_mem g
  have hH := le_legLevel (show crossHeight g ≤ y by linarith [hw0.1])
  have h1 : crossPosition g ≤ s * legLevel g y := by
    rw [← slopeBase_mul_crossHeight]
    exact mul_le_mul hs hH (crossHeight_pos g).le ((slopeBase_pos g).le.trans hs)
  have h2 := pow_le_pow_left₀ (crossPosition_pos g).le h1 2
  have h3 := pow_le_pow_left₀
    (show 0 ≤ crossHeight g + crossWindow g by linarith [hy.1, hw0.1]) h 2
  have := sq_crossHeight g
  nlinarith [mul_lt_mul_of_pos_left hy.1 hw0.1, hw0.1, sq_nonneg (crossWindow g)]

/-! ### The slots of the points -/

variable (g) {n : ℕ} (c : Fin n → ℕ)

/-- The lower end of the slot of a point. -/
def slotStart (i : Fin n) : ℝ := slopeBase g + slopeSpan g * (i : ℕ) / n

/-- The distance of the slopes of neighbouring strands of one point. -/
def slotStep (i : Fin n) : ℝ := slopeSpan g / (n * (c i + 1))

/-- The slope of a strand: they decrease along each cable. -/
def strandSlope (i : Fin n) (k : Fin (c i)) : ℝ :=
  slotStart g i + slotStep g c i * ((c i : ℝ) - (k : ℕ))

/-- The point and the strand of a place in the row of the legs. -/
def legStrand (q : Fin (bundleSize c)) : Σ i, Fin (c i) :=
  finSigmaFinEquiv.symm (Fin.cast (bundleSize_eq_sum c) q)

/-- The slope of the leg at a place: they increase along the row. -/
def legSlope (q : Fin (bundleSize c)) : ℝ :=
  strandSlope g c (legStrand c q).1 (legStrand c q).2.rev

/-- The place of a strand in the row of the legs. -/
def legPlace (i : Fin n) (k : Fin (c i)) : Fin (bundleSize c) :=
  Fin.cast (bundleSize_eq_sum c).symm (finSigmaFinEquiv ⟨i, k.rev⟩)

theorem legSlope_legPlace (i : Fin n) (k : Fin (c i)) :
    legSlope g c (legPlace c i k) = strandSlope g c i k := by
  have h : legStrand c (legPlace c i k) = ⟨i, k.rev⟩ := by
    simp [legStrand, legPlace]
  have key : ∀ z : Σ i, Fin (c i), z = ⟨i, k.rev⟩ →
      strandSlope g c z.1 z.2.rev = strandSlope g c i k := by
    rintro _ rfl
    simp
  exact key _ h

theorem exists_legPlace (q : Fin (bundleSize c)) : ∃ i k, legPlace c i k = q :=
  ⟨(legStrand c q).1, (legStrand c q).2.rev, by
    rw [legPlace, Fin.rev_rev]
    simp [legStrand]⟩

variable {g}

theorem slotStep_pos (i : Fin n) : 0 < slotStep g c i := by
  have : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  exact div_pos (slopeSpan_mem g).1 (by positivity)

theorem slotStep_mul (i : Fin n) : slotStep g c i * (c i + 1) = slopeSpan g / n := by
  have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  have : ((c i : ℝ) + 1) ≠ 0 := by positivity
  rw [slotStep]; field_simp

/-- The slots lie in the interval of the slopes, one after another. -/
theorem slotStart_mem (i : Fin n) :
    slopeBase g ≤ slotStart g i ∧
      slotStart g i + slopeSpan g / n ≤ slopeBase g + slopeSpan g ∧
      ∀ j, i < j → slotStart g i + slopeSpan g / n ≤ slotStart g j := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have h0 := (slopeSpan_mem g).1
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have e : ∀ x : ℝ, slopeSpan g * x / n + slopeSpan g / n = slopeSpan g * (x + 1) / n :=
    fun x => by ring
  refine ⟨le_add_of_nonneg_right (by positivity), ?_, fun j hij => ?_⟩
  · rw [slotStart, add_assoc, e]
    gcongr
    rw [div_le_iff₀ hn]
    exact mul_le_mul_of_nonneg_left hi h0.le
  · have hj : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast (Fin.lt_def.1 hij)
    rw [slotStart, slotStart, add_assoc, e]
    gcongr

/-- A strand keeps a step from both ends of its slot. -/
theorem strandSlope_mem (i : Fin n) (k : Fin (c i)) :
    strandSlope g c i k ∈ Icc (slotStart g i + slotStep g c i)
      (slotStart g i + slopeSpan g / n - slotStep g c i) := by
  have hk : ((k : ℕ) : ℝ) + 1 ≤ c i := by exact_mod_cast k.2
  have h := slotStep_pos (g := g) c i
  have hm := slotStep_mul (g := g) c i
  have h0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  constructor <;> simp only [strandSlope] <;> nlinarith

/-- The slopes of the legs lie in their interval. -/
theorem legSlope_mem (q : Fin (bundleSize c)) :
    legSlope g c q ∈ Ioo (slopeBase g) (slopeBase g + slopeSpan g) := by
  obtain ⟨h1, h2⟩ := strandSlope_mem (g := g) c (legStrand c q).1 (legStrand c q).2.rev
  obtain ⟨h3, h4, -⟩ := slotStart_mem (g := g) (legStrand c q).1
  have := slotStep_pos (g := g) c (legStrand c q).1
  simp only [legSlope, Set.mem_Ioo] at *
  constructor <;> linarith

/-- The slopes increase along the row. -/
theorem strictMono_legSlope : StrictMono (legSlope g c) := by
  intro q r hqr
  obtain ⟨i, k, rfl⟩ := exists_legPlace c q
  obtain ⟨j, l, rfl⟩ := exists_legPlace c r
  rw [legSlope_legPlace, legSlope_legPlace]
  simp only [legPlace, Fin.lt_def, Fin.val_cast, finSigmaFinEquiv_apply, Fin.val_rev] at hqr
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h1 := (strandSlope_mem (g := g) c i k).2
    have h2 := (strandSlope_mem (g := g) c j l).1
    have h3 := (slotStart_mem (g := g) i).2.2 j hij
    linarith [slotStep_pos (g := g) c i, slotStep_pos (g := g) c j]
  · have : (l : ℕ) < k := by omega
    have : ((l : ℕ) : ℝ) < (k : ℕ) := by exact_mod_cast this
    simp only [strandSlope]
    gcongr
    exact slotStep_pos c i
  · exfalso
    have hs : ∑ a : Fin j.val, c (Fin.castLE j.2.le a) + c j ≤
        ∑ a : Fin i.val, c (Fin.castLE i.2.le a) := by
      have e : ∀ m : Fin n, ∑ a : Fin m.val, c (Fin.castLE m.2.le a) = ∑ a ∈ Finset.Iio m, c a :=
        fun m => by
          refine Finset.sum_bij (fun a _ => Fin.castLE m.2.le a) (fun a _ => ?_)
            (fun a _ b _ e => Fin.castLE_injective _ e) (fun b hb => ?_) fun a _ => rfl
          · exact Finset.mem_Iio.2 (Fin.lt_def.2 a.2)
          · exact ⟨⟨b, Fin.lt_def.1 (Finset.mem_Iio.1 hb)⟩, Finset.mem_univ _, rfl⟩
      rw [e, e, add_comm, ← Finset.sum_insert (by simp)]
      exact Finset.sum_le_sum_of_subset fun a ha => by
        simp only [Finset.mem_insert, Finset.mem_Iio] at ha ⊢
        rcases ha with rfl | ha
        exacts [hij, ha.trans hij]
    have := l.2
    omega

/-! ### The arcs of the points on the rim -/

/-- A half width of the strands is thin if it is positive and less than a quarter of each step. -/
def IsThin (g : ℕ) (c : Fin n → ℕ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ i, 4 * ε < slotStep g c i

variable (g) in
/-- The slope along the arc of a point: decreasing, and affine on every strand of its cable. -/
def rimSlope (ε : ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  if c i = 0 then slotStart g i + slopeSpan g / (2 * n) - ε * t
  else slotStart g i + slotStep g c i * c i - 2 * c i * ε * (t - (-1 + 1 / c i)) -
    (slotStep g c i - 4 * ε) *
      ∑ l ∈ Finset.range (c i - 1),
        smoothTransition (c i * (t - (-1 + (2 * l + 1) / c i) - 1 / (2 * c i)))

theorem contDiff_rimSlope (ε : ℝ) (i : Fin n) : ContDiff ℝ ∞ (rimSlope g c ε i) := by
  unfold rimSlope
  split_ifs
  · fun_prop
  · have : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
    fun_prop

variable {c} {ε : ℝ}

theorem deriv_rimSlope_neg (hε : IsThin g c ε) (i : Fin n) (t : ℝ) :
    deriv (rimSlope g c ε i) t < 0 := by
  obtain ⟨h0, hs⟩ := hε
  by_cases hc : c i = 0
  · have h : HasDerivAt (rimSlope g c ε i) (-ε) t := by
      rw [show rimSlope g c ε i = fun t => slotStart g i + slopeSpan g / (2 * n) - ε * t from
        funext fun t => if_pos hc]
      simpa using ((hasDerivAt_id t).const_mul ε).const_sub (slotStart g i + slopeSpan g / (2 * n))
    rw [h.deriv]
    linarith
  have hcp : (0 : ℝ) < c i := Nat.cast_pos.2 (Nat.pos_of_ne_zero hc)
  let u : ℕ → ℝ → ℝ := fun l t => c i * (t - (-1 + (2 * l + 1) / c i) - 1 / (2 * c i))
  have hu : ∀ l, HasDerivAt (u l) (c i) t := fun l => by
    simpa using (((hasDerivAt_id t).sub_const _).sub_const _).const_mul (c i : ℝ)
  have hd : ∀ y, HasDerivAt smoothTransition (deriv smoothTransition y) y := fun y =>
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt
  have hsum : HasDerivAt (fun t => ∑ l ∈ Finset.range (c i - 1), smoothTransition (u l t))
      (∑ l ∈ Finset.range (c i - 1), deriv smoothTransition (u l t) * c i) t :=
    HasDerivAt.fun_sum fun l _ => (hd _).comp t (hu l)
  have h : HasDerivAt (rimSlope g c ε i)
      (-(2 * c i * ε) - (slotStep g c i - 4 * ε) *
        ∑ l ∈ Finset.range (c i - 1), deriv smoothTransition (u l t) * c i) t := by
    rw [show rimSlope g c ε i = fun t => slotStart g i + slotStep g c i * c i -
      2 * c i * ε * (t - (-1 + 1 / c i)) -
        (slotStep g c i - 4 * ε) * ∑ l ∈ Finset.range (c i - 1), smoothTransition (u l t) from
      funext fun t => if_neg hc]
    exact ((((hasDerivAt_id t).sub_const _).const_mul (2 * (c i : ℝ) * ε)).const_sub _).fun_sub
      (hsum.const_mul _) |>.congr_deriv (by simp)
  rw [h.deriv]
  have : 0 ≤ (slotStep g c i - 4 * ε) *
      ∑ l ∈ Finset.range (c i - 1), deriv smoothTransition (u l t) * c i :=
    mul_nonneg (by linarith [hs i]) (Finset.sum_nonneg fun l _ =>
      mul_nonneg smoothTransition.monotone.deriv_nonneg hcp.le)
  nlinarith [mul_pos hcp h0]

theorem strictAnti_rimSlope (hε : IsThin g c ε) (i : Fin n) :
    StrictAnti (rimSlope g c ε i) :=
  strictAnti_of_deriv_neg fun t => deriv_rimSlope_neg hε i t

/-- The strands of a cable follow the legs, with one half width. -/
theorem rimSlope_cableStrand (ε : ℝ) (i : Fin n) (k : Fin (c i)) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) 1) :
    rimSlope g c ε i (Skein.cableStrand (c i) k t) = strandSlope g c i k - ε * t := by
  have hc : c i ≠ 0 := (Nat.lt_of_le_of_lt (Nat.zero_le _) k.2).ne'
  have hcp : (0 : ℝ) < c i := Nat.cast_pos.2 (Nat.pos_of_ne_zero hc)
  have hsum : ∀ l : ℕ, smoothTransition (c i * (Skein.cableStrand (c i) k t -
      (-1 + (2 * (l : ℝ) + 1) / c i) - 1 / (2 * c i))) = if l < k then 1 else 0 := fun l => by
    have e : (c i : ℝ) * (Skein.cableStrand (c i) k t - (-1 + (2 * (l : ℝ) + 1) / c i) -
        1 / (2 * c i)) = 2 * ((k : ℕ) - l : ℝ) + (t - 1) / 2 := by
      simp only [Skein.cableStrand, Skein.cableCentre]
      field_simp
      ring
    rw [e]
    split_ifs with h
    · have : (l : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
      exact smoothTransition.one_of_one_le (by linarith [ht.1])
    · have : ((k : ℕ) : ℝ) ≤ l := by exact_mod_cast (not_lt.1 h)
      exact smoothTransition.zero_of_nonpos (by linarith [ht.2])
  have hcard : ((Finset.range (c i - 1)).filter fun l => l < (k : ℕ)) = Finset.range k := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    have := k.2
    omega
  rw [rimSlope, if_neg hc, Finset.sum_congr rfl fun l _ => hsum l, Finset.sum_boole, hcard,
    Finset.card_range, strandSlope, Skein.cableStrand, Skein.cableCentre]
  field_simp
  ring

/-- An arc lies inside its slot. -/
theorem rimSlope_mem (hε : IsThin g c ε) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    rimSlope g c ε i t ∈ Ioo (slotStart g i) (slotStart g i + slopeSpan g / n) := by
  have hm := (strictAnti_rimSlope hε i).antitone
  have h0 := hε.1
  have hs := hε.2 i
  have hstep := slotStep_pos (g := g) c i
  have hmul := slotStep_mul (g := g) c i
  refine ⟨lt_of_lt_of_le ?_ (hm ht.2), lt_of_le_of_lt (hm ht.1) ?_⟩
  all_goals
    by_cases hc : c i = 0
    · simp only [rimSlope, if_pos hc]
      have : slotStep g c i = slopeSpan g / n := by simpa [hc] using hmul
      have : slopeSpan g / (2 * n) = slopeSpan g / n / 2 := by ring
      linarith
    have hcp : (0 : ℝ) < c i := Nat.cast_pos.2 (Nat.pos_of_ne_zero hc)
    first
    | have e : rimSlope g c ε i 1 = strandSlope g c i ⟨c i - 1, by omega⟩ - 2 * ε := by
        have hsum : ∀ l ∈ Finset.range (c i - 1), smoothTransition (c i * ((1 : ℝ) -
            (-1 + (2 * (l : ℝ) + 1) / c i) - 1 / (2 * c i))) = 1 := fun l hl => by
          refine smoothTransition.one_of_one_le ?_
          have : (l : ℝ) + 2 ≤ c i := by
            have := Finset.mem_range.1 hl
            exact_mod_cast (show l + 2 ≤ c i by omega)
          field_simp
          linarith
        rw [rimSlope, if_neg hc, Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_range,
          nsmul_one, strandSlope, Nat.cast_sub (by omega : 1 ≤ c i)]
        push_cast
        field_simp
        ring
      rw [e]
      linarith [(strandSlope_mem (g := g) c i ⟨c i - 1, by omega⟩).1]
    | have e : rimSlope g c ε i (-1) = slotStart g i + slotStep g c i * c i + 2 * ε := by
        have hsum : ∀ l ∈ Finset.range (c i - 1), smoothTransition (c i * ((-1 : ℝ) -
            (-1 + (2 * (l : ℝ) + 1) / c i) - 1 / (2 * c i))) = 0 := fun l _ => by
          refine smoothTransition.zero_of_nonpos ?_
          field_simp
          linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
        rw [rimSlope, if_neg hc, Finset.sum_eq_zero hsum]
        field_simp
        ring
      rw [e]
      linarith

/-- The arcs are disjoint. -/
theorem rimSlope_inj (hε : IsThin g c ε) {i j : Fin n} {t u : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hu : u ∈ Icc (-1 : ℝ) 1) (h : rimSlope g c ε i t = rimSlope g c ε j u) : i = j ∧ t = u := by
  have h1 := rimSlope_mem hε i ht
  have h2 := rimSlope_mem hε j hu
  rcases lt_trichotomy i j with hij | rfl | hij
  · linarith [(slotStart_mem (g := g) i).2.2 j hij, h1.2, h2.1]
  · exact ⟨rfl, (strictAnti_rimSlope hε i).injective h⟩
  · linarith [(slotStart_mem (g := g) j).2.2 i hij, h2.2, h1.1]

/-- The point of the rim of the standard surface of slope `x / y = s`. -/
def rimPoint (g : ℕ) (s : ℝ) : HandlebodyProfile.Surface g :=
  ⟨!₂[(3 * (g : ℝ) + 2) * cos (π / 2 - arctan s), (3 * (g : ℝ) + 2) * sin (π / 2 - arctan s), 0],
    HandlebodyProfile.rounded_rim g _⟩

/-- Its coordinates. -/
theorem rimPoint_coord (g : ℕ) (s : ℝ) :
    RegularFunction.incl (rimPoint g s) =
      ((3 * (g : ℝ) + 2) / √(1 + s ^ 2)) • !₂[s, 1, 0] := by
  refine PiLp.ext fun k => ?_
  fin_cases k <;>
    simp [rimPoint, RegularFunction.incl, cos_pi_div_two_sub, sin_pi_div_two_sub, sin_arctan,
      cos_arctan] <;> ring

end Canon.BHMVPlanar

end
