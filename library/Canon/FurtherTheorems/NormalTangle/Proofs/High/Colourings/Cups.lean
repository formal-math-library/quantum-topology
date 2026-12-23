/-
Colourings of cups.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Cup
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Blackboard

/-!
# Colourings of cups

Along a cup the bases make half a turn.  So the colours of its ends are equal if the left one is
positive, and opposite if it is negative.

## Main results

* `FieldTheoryResults.FramedCurves.numColourings_of_cupFrame`
-/

open Matrix hiding row
open Set Topology Function InnerProductSpace FurtherNotions.SpinReduction
open FurtherTheorems FurtherTheorems.FramedCurves
open TangleB.Curve
open scoped RealInnerProductSpace

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ}

attribute [local instance] isTopologicalGroup_spin

/-- Two half turns change the sign. -/
theorem halfTurn_mul_halfTurn : halfTurn k * halfTurn k = spinSign (k + 2) (-1) := by
  let l : unitInterval → unitInterval := fun t => ⟨t / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  let u : unitInterval → unitInterval := fun t =>
    ⟨1 / 2 + t / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  have hl : Continuous l := Continuous.subtype_mk (by fun_prop) _
  have hu : Continuous u := Continuous.subtype_mk (by fun_prop) _
  obtain ⟨ε, hε⟩ := exists_lift_eq (δ := fun t => fullTurn k (u t))
    (δ' := fun t => halfTurn k * fullTurn k (l t)) ((fullTurn k).continuous.comp hu)
    (continuous_const.mul ((fullTurn k).continuous.comp hl)) fun t => Subtype.ext (by
    rw [map_mul]
    show (rotation (k + 2) (fullTurn k (u t))).1 =
      (rotation (k + 2) (halfTurn k)).1 * (rotation (k + 2) (fullTurn k (l t))).1
    rw [rotation_halfTurn, rotation_fullTurn, rotation_fullTurn, planeRotation_mul row_ne_height,
      show 2 * Real.pi * (u t : ℝ) = Real.pi + 2 * Real.pi * (l t : ℝ) by simp only [u, l]; ring,
      Circle.exp_add, Circle.coe_mul, Circle.coe_exp Real.pi, Complex.exp_pi_mul_I])
  have h0 := hε 0
  have h1 := hε 1
  have hl0 : l 0 = 0 := Subtype.ext (by simp [l])
  have hu0 : u 0 = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext (by simp [u])
  have hl1 : l 1 = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext (by simp [l])
  have hu1 : u 1 = 1 := Subtype.ext (by simp [u]; norm_num)
  simp only [hl0, hu0, hl1, hu1, (fullTurn k).source, (fullTurn k).target, mul_one] at h0 h1
  have h2 : ε = 1 := spinSign_injective _ ((right_eq_mul.1 h0).trans (map_one _).symm)
  rw [h2, map_one, one_mul] at h1
  exact h1

section Frames

variable (s : Bool)

/-- Turning the plane of the row and the height moves the last vector of a standard basis. -/
theorem planeRotation_signFrame_last (z : ℂ) :
    toEuclideanLin (planeRotation (row : Fin (k + 2)) height z) (signFrame s (Fin.last k)) =
      (bif s then 1 else -1 : ℝ) • (z.re • along k + z.im • up k) := by
  have h := row_ne_height (k := k)
  rw [signFrame_row, map_smul]
  congr 1
  ext l
  simp only [toLpLin_apply, PiLp.ofLp_single, mulVec_single_one, col_apply, planeRotation_apply]
  by_cases hr : l = row
  · simp [hr, h, h.symm, along, up]
  · by_cases hh : l = height
    · simp [hh, h.symm, along, up]
    · simp [hr, hh, along, up]

theorem planeRotation_signFrame_castSucc (z : ℂ) (j : Fin k) :
    toEuclideanLin (planeRotation (row : Fin (k + 2)) height z) (signFrame s j.castSucc) =
      EuclideanSpace.single (depth j) 1 := by
  have h1 : (row : Fin (k + 2)) ≠ depth j := fun h =>
    (Fin.castSucc_lt_last j).ne' (Fin.castSucc_injective _ h)
  have h2 : (height : Fin (k + 2)) ≠ depth j := (Fin.castSucc_lt_last _).ne'
  rw [signFrame_depth]
  ext l
  simp only [toLpLin_apply, PiLp.ofLp_single, mulVec_single_one, col_apply, planeRotation_apply]
  by_cases hr : l = row
  · simp [hr, h1, h2]
  · by_cases hh : l = height
    · simp [hh, h1, h2]
    · simp [hr, hh, Pi.single_apply]

/-- Along a cup the bases make half a turn. -/
theorem hasTurning_cupFrame : HasTurning (fun t => completion (cupFrame k s t)) (halfTurn k) := by
  let τ : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hτ : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hτc : Continuous τ := continuous_subtype_val.comp continuous_projIcc
  let θ : ℝ → unitInterval := fun t => ⟨τ t / 2, by linarith [(hτ t).1], by linarith [(hτ t).2]⟩
  have hθ : Continuous θ := Continuous.subtype_mk (by fun_prop) _
  let V : ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) := fun t j =>
    toEuclideanLin (rotation (k + 2) (fullTurn k (θ t))).1 (signFrame s j)
  have hz : ∀ t, (Circle.exp (2 * Real.pi * θ t) : ℂ).re = Real.cos (Real.pi * τ t) ∧
      (Circle.exp (2 * Real.pi * θ t) : ℂ).im = Real.sin (Real.pi * τ t) := fun t => by
    rw [show 2 * Real.pi * (θ t : ℝ) = Real.pi * τ t by simp only [θ]; ring, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    exact ⟨rfl, rfl⟩
  have hVd : ∀ t (j : Fin k), V t j.castSucc = EuclideanSpace.single (depth j) 1 := fun t j => by
    simp only [V, rotation_fullTurn]
    exact planeRotation_signFrame_castSucc s _ j
  have hVr : ∀ t, V t (Fin.last k) = (bif s then 1 else -1 : ℝ) •
      (Real.cos (Real.pi * τ t) • along k + Real.sin (Real.pi * τ t) • up k) := fun t => by
    simp only [V, rotation_fullTurn]
    rw [planeRotation_signFrame_last, (hz t).1, (hz t).2]
  have hV : Continuous V := continuous_pi fun j => by
    induction j using Fin.lastCases with
    | last =>
      simp only [hVr]
      fun_prop
    | cast j =>
      simp only [hVd]
      exact continuous_const
  have h0 : ∀ t ≤ 0, V t = signFrame s := fun t ht => funext fun j => by
    have h1 : τ t = 0 := by simp [τ, projIcc_of_le_left _ ht]
    induction j using Fin.lastCases with
    | last => simp [hVr, h1, signFrame_row, along]
    | cast j => rw [hVd, signFrame_depth]
  have h1 : ∀ t, 1 ≤ t → V t = signFrame (!s) := fun t ht => funext fun j => by
    have h1 : τ t = 1 := by simp [τ, projIcc_of_right_le _ ht]
    induction j using Fin.lastCases with
    | last => cases s <;> simp [hVr, h1, signFrame_row, along]
    | cast j => rw [hVd, signFrame_depth]
  refine HasTurning.of_frames hV (continuous_cupFrame s) (fun t r hr => ?_)
    ((h0 0 le_rfl).trans (cupFrame_of_le s 0 le_rfl).symm)
    ((h1 1 le_rfl).trans (cupFrame_of_ge s 1 le_rfl).symm)
    ⟨fun t => fullTurn k (θ t) * endLift s, ((fullTurn k).continuous.comp hθ).mul continuous_const,
      fun t => ?_, ?_⟩
  · rcases le_or_gt t 0 with ht | ht
    · simpa only [h0 t ht, cupFrame_of_le s t ht, sub_self, smul_zero, add_zero] using
        linearIndependent_signFrame s
    rcases le_or_gt 1 t with ht' | ht'
    · simpa only [h1 t ht', cupFrame_of_ge s t ht', sub_self, smul_zero, add_zero] using
        linearIndependent_signFrame (!s)
    obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ (bif s then 1 else -1) = σ :=
      ⟨_, by cases s <;> simp, rfl⟩
    have hsin : 0 < Real.sin (Real.pi * τ t) := by
      rw [show τ t = t by simp [τ, projIcc_of_mem _ ⟨ht.le, ht'.le⟩]]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hstep := deriv_smoothStep_nonneg t
    let v := V t (Fin.last k) + r • (cupFrame k s t (Fin.last k) - V t (Fin.last k))
    have hv : v row ≠ 0 ∨ v height ≠ 0 := by
      by_contra! h
      have h2 : σ * (Real.cos (Real.pi * τ t) +
          r * (deriv smoothHump t - Real.cos (Real.pi * τ t))) = 0 := by
        have h2 := h.1
        simp [v, hVr, cupFrame_last, hσ', along, up] at h2
        linear_combination h2
      have h3 : σ * (Real.sin (Real.pi * τ t) +
          r * (1 / 2 * deriv smoothStep t - Real.sin (Real.pi * τ t))) = 0 := by
        have h3 := h.2
        simp [v, hVr, cupFrame_last, hσ', along, up, row_ne_height.symm] at h3
        linear_combination h3
      replace h2 := (mul_eq_zero.1 h2).resolve_left hσ
      replace h3 := (mul_eq_zero.1 h3).resolve_left hσ
      have h4 : r = 1 := by nlinarith [hr.1, hr.2, mul_nonneg hr.1 hstep]
      rw [h4] at h2 h3
      exact (deriv_smoothStep_or_smoothHump_ne_zero t).elim (· (by linarith)) (· (by linarith))
    convert linearIndependent_snoc hv using 2 with j
    induction j using Fin.lastCases with
    | last => simp [v]
    | cast j => simp [hVd, cupFrame_castSucc]
  · have hO := (rotation (k + 2) (fullTurn k (θ t))).2
    show (rotation (k + 2) (fullTurn k (θ t) * endLift s)).1 = polar (completion fun j =>
      toEuclideanLin (rotation (k + 2) (fullTurn k (θ t))).1 (signFrame s j))
    rw [completion_map hO, polar_mul_left hO, ← rotation_endLift, map_mul]
    rfl
  · have h2 : θ 0 = 0 := Subtype.ext (by simp [θ, τ])
    have h3 : θ 1 = ⟨1 / 2, by norm_num, by norm_num⟩ := Subtype.ext (by simp [θ, τ])
    simp only [h2, h3, (fullTurn k).source, one_mul]
    rfl

end Frames

/-- The colour at the right end of a cup is that at the left end, up to this sign. -/
theorem halfTurn_mul_endLift (s : Bool) : halfTurn k * endLift s =
    spinSign (k + 2) (bif s then 1 else -1) * endLift (!s) := by
  cases s
  · show halfTurn k * (halfTurn k * endLiftTrue k) = _
    rw [← mul_assoc, halfTurn_mul_halfTurn]
    rfl
  · show _ = spinSign (k + 2) 1 * _
    rw [map_one, one_mul]
    rfl

variable {s : Bool} {M : FramedCurves k [] [s, !s]} {S : Type*} [MulAction ℤˣ S]

/-- The part of a cup in the cube. -/
theorem cupCurve_height_mem_iff {t : ℝ} :
    (cupCurve k t height ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1) ∧
      (cupCurve k t height = 1 ↔ t = 0 ∨ t = 1) := by
  rw [cupCurve, place_height]
  rcases le_or_gt t 0 with h | h
  · rw [smoothHump_of_le (by linarith)]
    constructor <;> constructor <;> intro h'
    · constructor <;> linarith [h'.2]
    · constructor <;> linarith [h'.1]
    · exact .inl (by linarith)
    · rcases h' with rfl | rfl <;> linarith
  rcases le_or_gt 1 t with h' | h'
  · rw [smoothHump_of_ge (by linarith)]
    constructor <;> constructor <;> intro h'
    · constructor <;> linarith [h'.2]
    · constructor <;> linarith [h'.2]
    · exact .inr (by linarith)
    · rcases h' with rfl | rfl <;> linarith
  · have h1 := smoothHump_pos h h'
    have h2 : smoothHump t ≤ 1 := by
      rcases eq_or_ne t (1 / 2) with rfl | h2
      · rw [smoothHump_half]
        norm_num
      · linarith [smoothHump_lt_half h2]
    refine ⟨⟨fun _ => ⟨h.le, h'.le⟩, fun _ => ⟨by linarith, by linarith⟩⟩, fun h3 => ?_, ?_⟩
    · linarith
    · rintro (rfl | rfl) <;> linarith

open Classical in
/-- **Cups.**  The colours of the ends of a cup are equal if the left end is positive, and opposite
if it is negative. -/
theorem numColourings_of_cupFrame (hM : M.carrier = range (cupCurve k))
    (hF : ∀ t, M.frameAt (cupCurve k t) = cupFrame k s t) (x x' : S) :
    numColourings M [] [x, x'] = if x' = (bif s then (1 : ℤˣ) else -1) • x then 1 else 0 := by
  have hm : ∀ t, cupCurve k t ∈ M.carrier := fun t => hM ▸ mem_range_self t
  obtain ⟨δ, h0, hδ⟩ := exists_lift (γ := fun t => completion (cupFrame k s t)) (x₀ := 0)
    (g₀ := endLift s) (continuousOn_completion.comp_continuous (continuous_cupFrame s)
      (linearIndependent_cupFrame s)) (fun t => completion_mem (linearIndependent_cupFrame s t))
    (by rw [rotation_endLift, cupFrame_of_le s 0 le_rfl])
  have h1 := (hasTurning_cupFrame s).apply_one δ.continuous hδ
  rw [h0, halfTurn_mul_endLift] at h1
  generalize (bif s then (1 : ℤˣ) else -1) = ε at h1 ⊢
  let Φ : unitInterval → lifts M := fun t => ⟨(cupCurve k t, δ t), hm t,
    cupCurve_height_mem_iff.1.2 t.2, by rw [hF]; exact hδ t⟩
  have hΦ : Continuous Φ := Continuous.subtype_mk
    ((contDiff_cupCurve.continuous.comp continuous_subtype_val).prodMk
      (δ.continuous.comp continuous_subtype_val)) _
  have hs : ∀ y, ∃ (ε : ℤˣ) (t : unitInterval), ε • Φ t = y := fun y => by
    obtain ⟨t, ht⟩ : y.1.1 ∈ range (cupCurve k) := hM ▸ y.2.1
    have h2 := y.2.2.2
    rw [← ht, hF] at h2
    obtain ⟨ε', hε'⟩ := exists_eq_spinSign_mul (g := δ t) (h := y.1.2)
      (Subtype.ext ((hδ t).trans h2.symm))
    exact ⟨ε', ⟨t, cupCurve_height_mem_iff.1.1 (ht ▸ y.2.2.1)⟩,
      Subtype.ext (Prod.ext ht hε'.symm)⟩
  have hex : ∀ u : S, ∃! c : Colouring M S, ∀ t, c.colour (Φ t) = u := fun u => by
    refine existsUnique_colouring hΦ hs (.const u) fun t t' ε' ht => ?_
    obtain rfl : t = t' := Subtype.ext (injective_cupCurve (congrArg (fun y => y.1.1) ht))
    have h2 : δ t = spinSign (k + 2) ε' * δ t := congrArg (fun y => y.1.2) ht
    rw [spinSign_injective _ ((right_eq_mul.1 h2).trans (map_one _).symm), one_smul]
  have hconst : ∀ (c : Colouring M S) t, c.colour (Φ t) = c.colour (Φ 0) := fun c t =>
    (c.isLocallyConstant.comp_continuous hΦ).apply_eq_of_preconnectedSpace t 0
  have hb : bottom M = [] := List.map_eq_nil_iff.1 (isRow_bottom M).map_eq
  have ht : top M = [Φ 0, ε • Φ 1] := (isRow_top M).eq {
    map_eq := by
      show [δ 0, spinSign (k + 2) ε * δ 1] = [endLift s, endLift (!s)]
      rw [h0, h1, ← mul_assoc, ← map_mul, Int.units_mul_self, map_one, one_mul]
    pairwise := by
      refine List.pairwise_pair.2 ?_
      show cupCurve k 0 row < cupCurve k 1 row
      rw [cupCurve_of_le _ le_rfl, cupCurve_of_ge _ le_rfl, place_row, place_row]
      norm_num
    mem_iff := fun x hx => by
      obtain ⟨t, rfl⟩ : x ∈ range (cupCurve k) := hM ▸ hx
      rw [cupCurve_height_mem_iff.2]
      have h2 : ∀ y : lifts M, y ∈ [Φ 0, ε • Φ 1] ↔ y = Φ 0 ∨ y = ε • Φ 1 := by simp
      simp only [h2, or_and_right, exists_or, exists_eq_left]
      exact or_congr (injective_cupCurve.eq_iff.symm.trans eq_comm)
        (injective_cupCurve.eq_iff.symm.trans eq_comm) }
  have key : ∀ c : Colouring M S, ((bottom M).map c.colour = [] ∧ (top M).map c.colour = [x, x']) ↔
      c.colour (Φ 0) = x ∧ x' = ε • x := fun c => by
    rw [hb, ht]
    simp only [List.map_nil, true_and, List.map_cons, List.cons.injEq, and_true, c.colour_smul,
      hconst c 1]
    refine and_congr_right fun h => ?_
    rw [h, eq_comm]
  rw [numColourings, Nat.card_congr (Equiv.subtypeEquivRight key)]
  split_ifs with hx
  · obtain ⟨c, hc, hu⟩ := hex x
    have : Unique {c : Colouring M S // c.colour (Φ 0) = x ∧ x' = ε • x} :=
      ⟨⟨⟨c, hc 0, hx⟩⟩, fun c' => Subtype.ext (hu c'.1 fun t => (hconst _ t).trans c'.2.1)⟩
    exact Nat.card_unique
  · exact Nat.card_eq_zero.2 (.inl ⟨fun c => hx c.2.2⟩)

end FieldTheoryResults.FramedCurves
