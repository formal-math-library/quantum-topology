/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.LegEnds
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanFront
import Canon.Lemmas.RibbonGraph.Centred

/-!
# The ends of the column of a plan

The six faces between the two sides of a plan stand over the six free spots, three at either end
of the column; all other faces are at middle heights.  A reading with its framings turned at the
ends shows the legs to those faces as verticals of the column, framed towards the viewer.

## Main definitions

* `DefectTQFT.MoveBall.PatternPlan.IsReaching`: which face is over which spot.
* `DefectTQFT.MoveBall.PatternPlan.IsEndTurned`: the turns bring the framings there to the front.
* `DefectTQFT.MoveBall.PatternPlan.cutTime`, `DefectTQFT.MoveBall.PatternPlan.farTime`: where a
  leg leaves the cube and the column.
* `DefectTQFT.MoveBall.endBoundary`: the three ends at either side of the cube.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.turnedRead_band`: a leg beyond the middle heights.
* `DefectTQFT.MoveBall.PatternPlan.turnedRead_leg_mem_openCube`: between its ends it is in the
  cube.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

universe u

noncomputable section

namespace DefectTQFT.MoveBall

open DualModel (bary vertex leg legFraming)

theorem strictMono_columnLevel : StrictMono columnLevel :=
  strictMono_of_deriv_pos deriv_columnLevel_pos

/-- The height at which the column reaches the bottom, or the top, of the cube. -/
def cutHeight (top : Bool) : ℝ :=
  bif top then 15 / 4 else 1 / 4

/-- The height at which the column ends. -/
def farHeight (top : Bool) : ℝ :=
  (columnLevel_surjective (level top + outward top)).choose

theorem columnLevel_farHeight (top : Bool) :
    columnLevel (farHeight top) = level top + outward top :=
  (columnLevel_surjective (level top + outward top)).choose_spec

theorem columnLevel_cutHeight (top : Bool) : columnLevel (cutHeight top) = level top := by
  cases top <;> rw [cutHeight, cond, columnLevel_of_mem ⟨by norm_num, by norm_num⟩] <;>
    norm_num [level]

theorem outward_mul_farHeight_mem (top : Bool) : outward top * farHeight top ∈
    Ioo (outward top * cutHeight top) (outward top * Bands.endHeight top) := by
  have h := columnLevel_farHeight top
  have hc := columnLevel_cutHeight top
  have hm := mem_height_of_columnLevel_mem (z := farHeight top)
    (by rw [h]; cases top <;> norm_num [level, outward])
  have hlt := strictMono_columnLevel.lt_iff_lt (a := farHeight top) (b := cutHeight top)
  have hgt := strictMono_columnLevel.lt_iff_lt (a := cutHeight top) (b := farHeight top)
  rw [h, hc] at hlt hgt
  cases top
  · have := hlt.1 (by norm_num [level, outward])
    simp only [outward, cutHeight, Bands.endHeight, cond, Bool.false_eq_true, if_false] at this ⊢
    constructor <;> linarith [hm.1]
  · have := hgt.1 (by norm_num [level, outward])
    simp only [outward, cutHeight, Bands.endHeight, cond, if_true] at this ⊢
    constructor <;> linarith [hm.2]

theorem middleLevel_mem_Icc (l : Fin 5) : middleLevel l ∈ Icc (1 / 2 : ℝ) (7 / 2) := by
  fin_cases l <;> norm_num [middleLevel]

/-- The squares of the distances of the free spots from the centre. -/
theorem freeSpot_mem (top : Bool) (n : Fin 3) :
    ((freeSpot top n).1 - 4 / 5) ^ 2 + (freeSpot top n).2 ^ 2 ≤ 2401 / 400 := by
  cases top <;> fin_cases n <;> norm_num [freeSpot]

/-! ### The boundaries -/

section Boundary

variable {C : Type u} {N : ℕ}

/-- **The ends at one side of the cube**: a point at the port of each of the given spots, framed
to the viewer. -/
def endBoundary (port : Bool → Fin 3 → ℝ) (hport : ∀ top n, port top n ∈ Ioo (0 : ℝ) 1)
    (hinj : ∀ top, Function.Injective (port top)) (spot : Fin N → Bool × Fin 3)
    (hspot : Function.Injective spot) (obj : Fin N → C) (dir : Fin N → Bool) (top : Bool) :
    Boundary C where
  pts := (fun e => ((1 / 2, port top (spot e).2), (1, 0), obj e, dir e == top)) ''
    {e | (spot e).1 = top}
  finite := (Set.toFinite _).image _
  mem_openSquare := by
    rintro _ ⟨e, -, rfl⟩
    exact ⟨by norm_num, hport _ _⟩
  framing_ne_zero := by
    rintro _ ⟨e, -, rfl⟩
    simp
  position_injective := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ h
    obtain rfl : e = e' := hspot (Prod.ext (he.trans he'.symm) (hinj top (congrArg Prod.snd h :)))
    rfl

theorem isCentred_endBoundary {port : Bool → Fin 3 → ℝ}
    {hport : ∀ top n, port top n ∈ Ioo (0 : ℝ) 1} {hinj : ∀ top, Function.Injective (port top)}
    {spot : Fin N → Bool × Fin 3} {hspot : Function.Injective spot} {obj : Fin N → C}
    {dir : Fin N → Bool} {top : Bool} :
    (endBoundary port hport hinj spot hspot obj dir top).IsCentred := by
  rintro _ ⟨e, -, rfl⟩
  exact ⟨rfl, rfl⟩

end Boundary

namespace PatternPlan

variable (plan : PatternPlan) (P : Finset (Fin 5)) (spotOf : Fin 5 → Fin 5 → Bool × Fin 3)

/-- **The faces between the two sides stand at the six spots of the ends, the others at middle
heights.** -/
structure IsReaching : Prop where
  comm : ∀ k m, spotOf k m = spotOf m k
  injective : ∀ k ∈ P, ∀ m ∉ P, ∀ k' ∈ P, ∀ m' ∉ P,
    spotOf k m = spotOf k' m' → k = k' ∧ m = m'
  surjective : ∀ s, ∃ k ∈ P, ∃ m ∉ P, spotOf k m = s
  outer : ∀ k j, ¬(k ∈ P ↔ k.succAbove j ∈ P) →
    plan.faceSpot k j =
        freeSpot (spotOf k (k.succAbove j)).1 (spotOf k (k.succAbove j)).2 ∧
      DualModel.isUpper (faceSlot plan.places k j) = (spotOf k (k.succAbove j)).1 ∧
      faceLevel (plan.places.symm k) (faceSlot plan.places k j) =
        Bands.endHeight (spotOf k (k.succAbove j)).1
  inner : ∀ k j, (k ∈ P ↔ k.succAbove j ∈ P) →
    faceLevel (plan.places.symm k) (faceSlot plan.places k j) ∈ Icc (1 / 2 : ℝ) (7 / 2)

/-- The direction from left to right at an end. -/
def endDir (top : Bool) : ℝ × ℝ :=
  plan.across (bandPos (bif top then 4 else 0))

variable (ht : plan.IsTurning) (E : EndTurns)

/-- **The ends of a turned column fit a plan**: distinct ports in the square, and turns that
bring the framing of each face there to the viewer. -/
structure IsEndTurned : Prop where
  port_injective : ∀ top, Function.Injective ((bands ht).endPort top)
  port_mem : ∀ top n, (bands ht).endPort top n ∈ Ioo (0 : ℝ) 1
  ratio_ne : ∀ top, E.ratio top ≠ 0
  root_eq : ∀ top n, E.root top n = 1 / 2 + E.ratio top * (bands ht).endPort top n
  forward : plan.TurnsForward E
  turned : ∀ k j, ¬(k ∈ P ↔ k.succAbove j ∈ P) →
    0 < planTurn (plan.endDir (spotOf k (k.succAbove j)).1) (plan.faceSpread k j) / 256 +
        E.ratio (spotOf k (k.succAbove j)).1 *
          (planForm (plan.endDir (spotOf k (k.succAbove j)).1) (plan.faceSpread k j) / 32) ∧
      E.slope (spotOf k (k.succAbove j)).1 (spotOf k (k.succAbove j)).2 *
          (planTurn (plan.endDir (spotOf k (k.succAbove j)).1) (plan.faceSpread k j) / 256 +
            E.ratio (spotOf k (k.succAbove j)).1 *
              (planForm (plan.endDir (spotOf k (k.succAbove j)).1) (plan.faceSpread k j) / 32)) =
        -(planForm (plan.endDir (spotOf k (k.succAbove j)).1) (plan.faceSpread k j) / 32)

/-- **The numbers of the column are moderate.** -/
structure IsModerate : Prop where
  dir : ∀ b, ((bands ht).dir b).1 ^ 2 + ((bands ht).dir b).2 ^ 2 ≤ 29
  side : ∀ b, |(bands ht).leanSide b| ≤ 500
  slant : ∀ b, |(bands ht).slant b| ≤ 3 / 10
  depth : ∀ b, |(bands ht).leanDepth b| ≤ 20

/-- Where a leg to a face between the sides leaves the cube. -/
def cutTime (k : Fin 5) (j : Fin 4) : ℝ :=
  plan.legTime k j (cutHeight (spotOf k (k.succAbove j)).1)

/-- Where it leaves the column. -/
def farTime (k : Fin 5) (j : Fin 4) : ℝ :=
  plan.legTime k j (farHeight (spotOf k (k.succAbove j)).1)

variable {plan} {P} {spotOf} {ht} {E} {k : Fin 5} {j : Fin 4}

section Reaching

variable (hreach : plan.IsReaching P spotOf)
include hreach

theorem slotSign_of_outer (h : ¬(k ∈ P ↔ k.succAbove j ∈ P)) :
    plan.slotSign k j = outward (spotOf k (k.succAbove j)).1 := by
  rw [slotSign, (hreach.outer k j h).2.1]

theorem isReached_cutHeight (h : ¬(k ∈ P ↔ k.succAbove j ∈ P)) :
    plan.IsReached k j (cutHeight (spotOf k (k.succAbove j)).1) ∧
      plan.IsReached k j (farHeight (spotOf k (k.succAbove j)).1) := by
  obtain ⟨-, -, hL⟩ := hreach.outer k j h
  have hm := middleLevel_mem_Icc (plan.places.symm k)
  have hf := outward_mul_farHeight_mem (spotOf k (k.succAbove j)).1
  simp only [IsReached, slotSign_of_outer hreach h, hL]
  generalize (spotOf k (k.succAbove j)).1 = b at hf ⊢
  cases b <;> simp only [outward, cutHeight, Bands.endHeight, cond, Bool.false_eq_true, if_false,
      if_true, mem_Ioo] at hf ⊢ <;>
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hm.1, hm.2, hf.1, hf.2]

/-- **A leg leaves the middle heights only over a spot of that end.** -/
theorem exists_spot_of_legZ (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (h : plan.legZ k j u ∉ Ioo (23 / 50 : ℝ) (177 / 50)) :
    ∃ top n, plan.faceSpot k j = freeSpot top n ∧
      (bif top then 177 / 50 ≤ plan.legZ k j u else plan.legZ k j u ≤ 23 / 50) ∧
      ((plan.cellSpace k (leg j u)).1, (plan.cellSpace k (leg j u)).2.1) = freeSpot top n := by
  obtain ⟨h₀, h₁⟩ := slotSign_mul_legZ_mem (plan := plan) (k := k) (j := j) hc hs hu
  obtain ⟨m₀, m₁⟩ := middleLevel_mem_Icc (plan.places.symm k)
  have hside : plan.slotSign k j = 1 ∨ plan.slotSign k j = -1 :=
    (abs_eq zero_le_one).1 (plan.abs_slotSign k j)
  by_cases hio : k ∈ P ↔ k.succAbove j ∈ P
  · obtain ⟨L₀, L₁⟩ := hreach.inner k j hio
    refine absurd ?_ h
    rcases hside with e | e <;> rw [e] at h₀ h₁ <;>
      rcases le_max_iff.1 h₁ with h₂ | h₂ <;> constructor <;> linarith
  · obtain ⟨hspot, -, hL⟩ := hreach.outer k j hio
    have hsl := slotSign_of_outer hreach hio
    refine ⟨_, _, hspot, ?_⟩
    have hfar : 1 / 100 < |plan.legZ k j u - middleLevel (plan.places.symm k)| := by
      rw [lt_abs]
      simp only [mem_Ioo, not_and_or, not_lt] at h
      rcases h with h | h
      exacts [Or.inr (by linarith), Or.inl (by linarith)]
    refine ⟨?_, (plan.cellSpace_leg_vertical k hc hs j hu hfar).trans hspot⟩
    rw [hsl] at h₀ h₁
    rw [hL] at h₁
    simp only [mem_Ioo, not_and_or, not_lt] at h
    generalize (spotOf k (k.succAbove j)).1 = b at h₀ h₁ ⊢
    cases b <;> simp only [outward, Bands.endHeight, cond, Bool.false_eq_true, if_false, if_true]
        at h₀ h₁ ⊢ <;>
      rcases h with h | h <;> rcases le_max_iff.1 h₁ with h₂ | h₂ <;> linarith

end Reaching

/-! ### The reading of a leg -/

variable (plan) in
/-- A squeezed point next to the coupon is over the fixed disc. -/
theorem cellSpace_core_mem (hc : plan.IsCoreTilt) (hs : plan.IsSlow) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ solid) (hr : radiusSq w ≤ innerRadiusSq) : plan.cellSpace k w ∈ core := by
  rw [plan.cellSpace_core k hc hs hw hr]
  have hp := abs_place_le (plan.places.symm k) (reslot_mem plan.places k hw)
  rw [place_reslot] at hp
  obtain ⟨p₁, p₂⟩ := hp
  have hC := place_zero_mem (plan.places.symm k)
  simp only [Prod.fst_add, Prod.snd_add] at p₁ p₂
  obtain ⟨a₀, a₁⟩ := abs_le.1 p₁
  obtain ⟨b₀, b₁⟩ := abs_le.1 p₂
  have c₁ : |(place (plan.places.symm k) 0).1 - 4 / 5| ≤ 6 / 5 :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (place (plan.places.symm k) 0).2]) (by norm_num)
  have c₂ : |(place (plan.places.symm k) 0).2| ≤ 6 / 5 :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((place (plan.places.symm k) 0).1 - 4 / 5)])
      (by norm_num)
  obtain ⟨e₀, e₁⟩ := abs_le.1 c₁
  obtain ⟨f₀, f₁⟩ := abs_le.1 c₂
  show centreDistSq _ < _
  simp only [centreDistSq]
  nlinarith

variable (ht) in
/-- The reading at middle heights over the disc is in the cube. -/
theorem turnedRead_mem_openCube (hmod : plan.IsModerate ht) {x : ℝ × ℝ × ℝ} (hx : x ∈ core)
    (hz : x.2.2 ∈ Icc (23 / 50 : ℝ) (177 / 50)) :
    (bands ht).shape.turnedRead E x ∈ openCube := by
  rw [(bands ht).turnedRead_middle E ⟨by linarith [hz.1], by linarith [hz.2]⟩]
  exact (bands ht).read_mem_openCube hx hz hmod.dir
    (fun b => (place_zero_mem (bandPos b)).trans (by norm_num)) hmod.side hmod.slant hmod.depth

variable (hreach : plan.IsReaching P spotOf)

include hreach in
/-- **Strictly between the heights of the cuts a leg is read inside the cube.** -/
theorem turnedRead_leg_mem_openCube (hc : plan.IsCoreTilt) (hs : plan.IsSlow)
    (hmod : plan.IsModerate ht) (hE : plan.IsEndTurned P spotOf ht E) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hz : plan.legZ k j u ∈ Ioo (1 / 4 : ℝ) (15 / 4)) :
    (bands ht).shape.turnedRead E (plan.cellSpace k (leg j u)) ∈ openCube := by
  have hx := plan.cellSpace_leg_mem_core k hc hs j hu
  by_cases hmid : plan.legZ k j u ∈ Icc (23 / 50 : ℝ) (177 / 50)
  · exact turnedRead_mem_openCube ht hmod hx hmid
  obtain ⟨top, n, -, hside, hplane⟩ := exists_spot_of_legZ hreach hc hs hu
    fun h => hmid (Ioo_subset_Icc_self h)
  have hX : plan.cellSpace k (leg j u) =
      (((bands ht).spot top n).1, ((bands ht).spot top n).2, plan.legZ k j u) :=
    Prod.ext (congrArg Prod.fst hplane :) (Prod.ext (congrArg Prod.snd hplane :) rfl)
  rw [hX]
  set z := plan.legZ k j u
  have hlev : columnLevel z ∈ Ioo (0 : ℝ) 1 := by
    rw [columnLevel_of_mem (Ioo_subset_Icc_self hz)]
    constructor <;> linarith [hz.1, hz.2]
  by_cases hend : bif top then 357 / 100 ≤ z else z ≤ 43 / 100
  · rw [((bands ht).turnedRead_end E (hE.port_injective top) (hE.root_eq top) (hE.ratio_ne top)
      n hend).1]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, hE.port_mem top n⟩, hlev⟩
  have hmid' : z ∈ Icc (17 / 40 : ℝ) (143 / 40) := by
    cases top <;> simp only [cond, not_le] at hend hside <;> constructor <;> linarith
  rw [(bands ht).turnedRead_middle E
    (x := (((bands ht).spot top n).1, ((bands ht).spot top n).2, z)) hmid']
  obtain ⟨hY, s, hs₀, hXs⟩ := (bands ht).read_spot (hE.port_injective top) n hside
  have ha := ((bands ht).abs_along_le (z := Bands.endHeight top) (M := 27 / 5) (N := 49 / 20)
    (v := (bands ht).spot top n - (4 / 5, 0))
    (((bands ht).dirSq_le hmod.dir _).trans (by norm_num))
    (by simpa [bands] using (freeSpot_mem top n).trans (by norm_num)) (by norm_num)).2
  obtain ⟨a₀, a₁⟩ := abs_le.1 ha
  refine ⟨⟨⟨?_, ?_⟩, by rw [hY]; exact hE.port_mem top n⟩, ?_⟩
  · rw [hXs]
    nlinarith [mul_le_mul_of_nonneg_left a₀ hs₀.1, hs₀.2]
  · rw [hXs]
    nlinarith [mul_le_mul_of_nonneg_left a₁ hs₀.1, hs₀.2]
  · exact hlev

include hreach in
/-- **A leg beyond the middle heights is read as a vertical of the column**, with the framing
of the middle of the spot turned to the viewer. -/
theorem turnedRead_band (hE : plan.IsEndTurned P spotOf ht E)
    (h : ¬(k ∈ P ↔ k.succAbove j ∈ P)) {u : ℝ} (hu : u < 1) (hb : 1 - band < shareAt u)
    (hz : bif (spotOf k (k.succAbove j)).1 then 293 / 80 ≤ plan.legZ k j u
      else plan.legZ k j u ≤ 27 / 80) :
    (bands ht).shape.turnedRead E (plan.cellSpace k (leg j u)) =
        (1 / 2, (bands ht).endPort (spotOf k (k.succAbove j)).1 (spotOf k (k.succAbove j)).2,
          columnLevel (plan.legZ k j u)) ∧
      (fderiv ℝ ((bands ht).shape.turnedRead E ∘ plan.cellSpace k) (leg j u)
          (legFraming j u)).1 =
        planTurn (plan.endDir (spotOf k (k.succAbove j)).1) (plan.faceSpread k j) / 256 +
          E.ratio (spotOf k (k.succAbove j)).1 *
            (planForm (plan.endDir (spotOf k (k.succAbove j)).1) (plan.faceSpread k j) / 32) ∧
      (fderiv ℝ ((bands ht).shape.turnedRead E ∘ plan.cellSpace k) (leg j u)
          (legFraming j u)).2.1 = 0 := by
  obtain ⟨hplane, hν, -, -⟩ := plan.fderiv_cellSpace_band k j hu hb
  obtain ⟨hspot, -, -⟩ := hreach.outer k j h
  obtain ⟨-, hslope⟩ := hE.turned k j h
  rw [show place (plan.places.symm k) 0 + plan.faceShift k j = plan.faceSpot k j from rfl,
    hspot] at hplane
  clear hspot
  revert hplane hz hslope
  generalize (spotOf k (k.succAbove j)).1 = top, (spotOf k (k.succAbove j)).2 = n
  intro hz hplane hslope
  set z := plan.legZ k j u
  have hu₀ : 15 / 17 < u := mem_of_band_lt_shareAt hb.le
  have hX : plan.cellSpace k (leg j u) =
      (((bands ht).spot top n).1, ((bands ht).spot top n).2, z) :=
    Prod.ext (congrArg Prod.fst hplane :) (Prod.ext (congrArg Prod.snd hplane :) rfl)
  have hend : bif top then 357 / 100 < z else z < 43 / 100 := by
    revert hz
    cases top <;> simp only [cond] <;> intro hz <;> linarith
  have hend' : bif top then 357 / 100 ≤ z else z ≤ 43 / 100 := by
    revert hend
    cases top <;> simp only [cond] <;> intro hend <;> linarith
  obtain ⟨hpt, hhor⟩ := (bands ht).turnedRead_end E (hE.port_injective top) (hE.root_eq top)
    (hE.ratio_ne top) n hend'
  refine ⟨by rw [hX, hpt], ?_⟩
  set R := (bands ht).shape.turnedRead E
  set x : ℝ × ℝ × ℝ := (((bands ht).spot top n).1, ((bands ht).spot top n).2, z)
  have hR : DifferentiableAt ℝ R x :=
    ((bands ht).shape.isPositiveMap_turnedRead E).contDiffOn.contDiffAt univ_mem
      |>.differentiableAt (by simp)
  have hwin : ∀ᶠ t : ℝ in 𝓝 z, bif top then 357 / 100 ≤ t else t ≤ 43 / 100 := by
    revert hend
    cases top <;> simp only [cond] <;> intro hend
    exacts [eventually_le_nhds hend, eventually_ge_nhds hend]
  have hvert : fderiv ℝ R x (0, 0, 1) = (0, 0, deriv columnLevel z) :=
    (HasFDerivAt.comp_hasDerivAt (l := R)
      (f := fun t : ℝ => (((bands ht).spot top n).1, ((bands ht).spot top n).2, t)) z
      hR.hasFDerivAt ((hasDerivAt_const z _).prodMk
        ((hasDerivAt_const z _).prodMk (hasDerivAt_id z)))).unique
      (((hasDerivAt_const z (1 / 2 : ℝ)).prodMk ((hasDerivAt_const z ((bands ht).endPort top n)).prodMk
        (hasDerivAt_columnLevel z).differentiableAt.hasDerivAt)).congr_of_eventuallyEq
        (hwin.mono fun t ht' => ((bands ht).turnedRead_end E (hE.port_injective top)
          (hE.root_eq top) (hE.ratio_ne top) n ht').1))
  have hw : (bif top then EndTurns.highWeight (columnLevel z)
      else EndTurns.lowWeight (columnLevel z)) = 1 := by
    revert hz
    have hmono := strictMono_columnLevel.monotone
    cases top <;> simp only [cond] <;> intro hz
    · refine EndTurns.lowWeight_of_le ((hmono hz).trans ?_)
      rw [columnLevel_of_mem ⟨by norm_num, by norm_num⟩]
      norm_num
    · refine EndTurns.highWeight_of_ge (le_trans ?_ (hmono hz))
      rw [columnLevel_of_mem ⟨by norm_num, by norm_num⟩]
      norm_num
  have hdir : (bands ht).dirAt (Bands.endHeight top) = plan.endDir top := dirAt_end ht top
  set v := fderiv ℝ (plan.cellSpace k) (leg j u) (legFraming j u)
  have hv : v = (v.1, v.2.1, 0) + v.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by ext <;> simp
  have hF : fderiv ℝ (R ∘ plan.cellSpace k) (leg j u) (legFraming j u) = fderiv ℝ R x v := by
    rw [fderiv_comp _ (by rwa [hX]) (differentiableAt_cellSpace
      (Or.inr (mem_iUnion.2 ⟨j, u, ⟨by linarith, hu⟩, rfl⟩))), hX]
    rfl
  rw [hF, hv, map_add, map_smul, hvert, hhor (v.1, v.2.1)]
  have hν' : (v.1, v.2.1) = plan.faceSpread k j := hν
  rw [hν', hw]
  simp only [Bands.aside, Bands.along, hdir, planTurn, planForm, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zero, add_zero] at hslope ⊢
  constructor
  · linear_combination -(E.ratio top) * hslope
  · linear_combination hslope

end PatternPlan

end DefectTQFT.MoveBall

end
