/-
The plane of the closed curves of the strands among stacked circles.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.SlotFrame
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.GraphLayout
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.NodeChart

/-!
# The plane of a strand

A closed curve of the strand `p` is given by the turn about the axis and a radial coordinate `ρ`:
the point is at the height of the strand and at the distance `exp (-ρ)` from the axis, except that
in the two windows of its lines a negative `ρ` goes into the coordinate planes of the slots, where
both descriptions agree for `ρ` near `0`.  Near the axes the coordinate planes stay outside the
cylinder through the circles or reach it only at the height of their line.

## Main definitions

* `GraphLink.windowAcross`: the coordinate across a line at a turn about the axis.
* `GraphLink.windowPoint`, `GraphLink.ringPoint`: the point.
* `GraphLink.IsRingPath`: the curves in the plane of a strand that stay disjoint.

## Main results

* `GraphLink.frameSpace_slotPoint`: near a line the coordinates of a slot are the polar ones.
* `GraphLink.exists_axis_tube`: the coordinate planes near the axes.
-/

noncomputable section

open Set Function
open scoped Real ContDiff

namespace Manifold3.GraphLink

open Canon.UnknotTube (V)
open Canon.StrandSystem (sweep spread_base)
open Clasper.GraphLink (axialBound)

variable {N d : ℕ}

/-- The coordinate across the line `j` of the slot `v` at the turn `θ`, measured from the nearest
of the times of the line. -/
def windowAcross (v : Fin d) (fw : Bool) (c : ℝ) (j : Fin 3) (θ : ℝ) : ℝ :=
  (θ - slotClock d v fw c (slotTime j) - round (θ - slotClock d v fw c (slotTime j))) *
    (dirSign fw * lineSign j) * (5 * d) / c

/-- The point of the plane of the line `j` of the slot `v` with the radial coordinate `ρ` and the
turn `θ`. -/
def windowPoint (t : Fin 3 → Fin N) (v : Fin d) (fw : Bool) (c : ℝ) (j : Fin 3) (θ ρ : ℝ) : V :=
  frameSpace t d v fw c (slotPoint j (7 / 3 + ρ / ![1, 2, 2] j) (windowAcross v fw c j θ) 0)

/-- The point of the strand `p` with the turn `θ` and the radial coordinate `ρ`, the windows of
its two lines having the half breadth `ε`. -/
def ringPoint (Λ : SlotLayout d N) (fw : Fin d → Bool) (c ε : ℝ) (p : Fin N) (θ ρ : ℝ) : V :=
  let a := Λ.place (p, false)
  let a' := Λ.place (p, true)
  if ρ < 0 ∧ |windowAcross a.1 (fw a.1) c a.2 θ| < ε then
    windowPoint (Λ.pos a.1) a.1 (fw a.1) c a.2 θ ρ
  else if ρ < 0 ∧ |windowAcross a'.1 (fw a'.1) c a'.2 θ| < ε then
    windowPoint (Λ.pos a'.1) a'.1 (fw a'.1) c a'.2 θ ρ
  else sweep θ (ρ, -((p : ℕ) + 1 : ℝ))

/-- A closed curve of the plane of a strand that goes once about the axis and, where it leaves the
polar part, stays in its windows and apart from the curves of the other planes: where it is behind
along its axis it is within the bound across, and it passes the axis only behind the bound. -/
structure IsRingPath (Λ : SlotLayout d N) (fw : Fin d → Bool) (k c ε : ℝ) (p : Fin N)
    (θ ρ : ℝ → ℝ) : Prop where
  contDiff_turn : ContDiff ℝ ∞ θ
  contDiff_radial : ContDiff ℝ ∞ ρ
  turn_add_one : ∀ s, θ (s + 1) = θ s + 1
  periodic_radial : Periodic ρ 1
  window : ∀ s, ρ s < 0 → ∃ b, |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
    (Λ.place (p, b)).2 (θ s)| < ε
  lower : ∀ s b, |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
      (Λ.place (p, b)).2 (θ s)| < ε → -3 ≤ 7 / 3 + ρ s / ![1, 2, 2] (Λ.place (p, b)).2
  far : ∀ s b, |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
      (Λ.place (p, b)).2 (θ s)| < ε →
    k * axialBound ≤
      |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 (θ s)| →
    0 < 7 / 3 + ρ s / ![1, 2, 2] (Λ.place (p, b)).2
  tip : ∀ s b,
    windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c (Λ.place (p, b)).2 (θ s) = 0 →
    7 / 3 + ρ s / ![1, 2, 2] (Λ.place (p, b)).2 < -(k * axialBound)

/-- The sign of a line squares to `1`. -/
theorem lineSign_mul_self (j : Fin 3) : lineSign j * lineSign j = 1 := by
  fin_cases j <;> norm_num [lineSign]

/-- Near the line the coordinate planes are polar. -/
theorem frameSpace_slotPoint (t : Fin 3 → Fin N) (v : Fin d) (fw : Bool) (c : ℝ) (j : Fin 3)
    {ρ b : ℝ} (hρ : -(1 / 10) ≤ ρ) (hρ' : ρ ≤ 1 / 2) (hb : j = 1 → b ≤ 1 / 2) :
    frameSpace t d v fw c (slotPoint j (7 / 3 + ρ / ![1, 2, 2] j) b 0) =
      sweep (slotClock d v fw c (slotTime j) + dirSign fw * lineSign j * c * b / (5 * d))
        (ρ, -((t (lineOfRank j) : ℕ) + 1 : ℝ)) := by
  have hσ : (1 : ℝ) ≤ ![1, 2, 2] j := by fin_cases j <;> norm_num
  have h1 : -(1 / 10) ≤ ρ / ![1, 2, 2] j := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have h2 : ρ / ![1, 2, 2] j ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hclamp : Canon.ClaspModel.clamp 2 (5 / 2) ρ = ρ :=
    (Canon.ClaspModel.clamp_props zero_le_two (by norm_num) ρ).1
      (by rw [abs_le]; constructor <;> linarith)
  have e : ![1, 2, 2] j * (7 / 3 + ρ / ![1, 2, 2] j - 7 / 3) = ρ := by
    field_simp; ring
  rw [frameSpace, slotMap_slotPoint (by norm_num) (by linarith) (fun _ => by linarith) hb]
  simp only [slotTarget, squeezePoint, mul_zero, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, turnPlane, e,
    hclamp, rankMap_slotPos, spread_base]
  congr 1
  have hd : (0 : ℝ) < d := by exact_mod_cast v.pos
  simp only [slotClock, lineSign]
  field_simp
  ring

/-- In its window the point of the plane is the polar one near the line. -/
theorem windowPoint_eq_sweep (t : Fin 3 → Fin N) (v : Fin d) (fw : Bool) {c : ℝ} (hc : c ≠ 0)
    (j : Fin 3) {θ ρ : ℝ} (hρ : -(1 / 10) ≤ ρ) (hρ' : ρ ≤ 1 / 2)
    (hw : |windowAcross v fw c j θ| ≤ 1 / 2) :
    windowPoint t v fw c j θ ρ = sweep θ (ρ, -((t (lineOfRank j) : ℕ) + 1 : ℝ)) := by
  rw [windowPoint, frameSpace_slotPoint t v fw c j hρ hρ' fun _ => (le_abs_self _).trans hw]
  set z := θ - slotClock d v fw c (slotTime j)
  rw [← Canon.StrandSystem.sweep_add_int _ (round z)]
  congr 1
  have hd : (0 : ℝ) < d := by exact_mod_cast v.pos
  have hs : dirSign fw * lineSign j * (dirSign fw * lineSign j) = 1 := by
    rw [mul_mul_mul_comm, lineSign_mul_self]; cases fw <;> simp [dirSign]
  have e : dirSign fw * lineSign j * c * windowAcross v fw c j θ / (5 * d) = z - round z := by
    rw [windowAcross]
    field_simp
    linear_combination (z - round z) * hs
  rw [e]
  simp only [z]
  ring

/-- Short of the lines the coordinate planes near the axes are outside the cylinder through the
circles, and all around the times of a slot are bounded there. -/
theorem exists_axis_tube :
    ∃ ε M : ℝ, 0 < ε ∧ ε ≤ 1 / 16 ∧ ∀ j a b h, -3 ≤ a → |b| ≤ ε → |h| ≤ ε →
      (a ≤ 11 / 5 → slotMap (slotPoint j a b h) 1 < 0) ∧
        (a ≤ 10 / 3 → |slotMap (slotPoint j a b h) 2 - 1 / 2| ≤ M) := by
  have hP : ∀ j : Fin 3, Continuous fun q : ℝ × ℝ × ℝ => slotMap (slotPoint j q.1 q.2.1 q.2.2) :=
    fun j => contDiff_slotMap.continuous.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by
        show Continuous fun q : ℝ × ℝ × ℝ => if i = j then q.1 else if i = j + 1 then q.2.1 else
            q.2.2
        split_ifs <;> fun_prop))
  have hc : ∀ (j : Fin 3) (i : Fin 3),
      Continuous fun q : ℝ × ℝ × ℝ => slotMap (slotPoint j q.1 q.2.1 q.2.2) i := fun j i =>
    (PiLp.continuous_apply 2 _ i).comp (hP j)
  have key : ∀ j : Fin 3, ∃ δ > 0, ∀ a b h, -3 ≤ a → a ≤ 11 / 5 → |b| < δ → |h| < δ →
      slotMap (slotPoint j a b h) 1 < 0 := by
    intro j
    let U : Set (ℝ × ℝ × ℝ) := {q | slotMap (slotPoint j q.1 q.2.1 q.2.2) 1 < 0}
    have hU : IsOpen U := isOpen_lt (hc j 1) continuous_const
    have hKU : Icc (-3 : ℝ) (11 / 5) ×ˢ ({0} : Set (ℝ × ℝ)) ⊆ U := by
      rintro ⟨a, b, h⟩ ⟨ha, hq⟩
      simp only [Set.mem_singleton_iff, Prod.mk_eq_zero] at hq
      obtain ⟨rfl, rfl⟩ := hq
      show slotMap (slotPoint j a 0 0) 1 < 0
      rw [slotPoint_zero_height]
      exact slotMap_planar_below j (by linarith [ha.2])
    obtain ⟨δ, hδ, hsub⟩ :=
      (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open hU hKU
    refine ⟨δ, hδ, fun a b h ha ha' hb hh => ?_⟩
    have hK : ((a, 0, 0) : ℝ × ℝ × ℝ) ∈ Icc (-3 : ℝ) (11 / 5) ×ˢ ({0} : Set (ℝ × ℝ)) :=
      ⟨⟨ha, ha'⟩, rfl⟩
    have hd : dist ((a, b, h) : ℝ × ℝ × ℝ) (a, 0, 0) < δ := by
      simp only [Prod.dist_eq, dist_self, Real.dist_0_eq_abs]
      exact max_lt hδ (max_lt hb hh)
    have hm := hsub (Metric.mem_thickening_iff.2 ⟨_, hK, hd⟩)
    simpa only [U, mem_ofPred_eq] using hm
  choose δ hδ hbelow using key
  have hbd : ∀ j : Fin 3, ∃ M, ∀ q ∈ Icc (-3 : ℝ) (10 / 3) ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1),
      ‖slotMap (slotPoint j q.1 q.2.1 q.2.2) 2 - 1 / 2‖ ≤ M := fun j =>
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
      ((hc j 2).sub continuous_const).continuousOn
  choose M hM using hbd
  refine ⟨min (1 / 16) (min (min (δ 0) (δ 1)) (δ 2) / 2), max (max (M 0) (M 1)) (M 2),
    lt_min (by norm_num) (half_pos (lt_min (lt_min (hδ 0) (hδ 1)) (hδ 2))), min_le_left _ _,
    fun j a b h ha hb hh => ⟨fun ha' => ?_, fun ha' => ?_⟩⟩
  · have : min (min (δ 0) (δ 1)) (δ 2) ≤ δ j := by fin_cases j <;> simp
    have hlt : min (1 / 16) (min (min (δ 0) (δ 1)) (δ 2) / 2) < δ j :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith [hδ j])
    exact hbelow j a b h ha ha' (hb.trans_lt hlt) (hh.trans_lt hlt)
  · have h16 := min_le_left (1 / 16 : ℝ) (min (min (δ 0) (δ 1)) (δ 2) / 2)
    have := hM j (a, b, h) ⟨⟨ha, ha'⟩, abs_le.1 (by linarith), abs_le.1 (by linarith)⟩
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    fin_cases j <;> simp

end Manifold3.GraphLink
