/-
The fragment of a bulk insertion in its coordinates.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.BulkCoordinates
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Chart

/-!
# The fragment of a bulk insertion

In the coordinates at a bulk insertion the fragment is the square `[0, 4] × [1, 2]` of the field,
with slots at `x = 1`, on the parabola and at `x = 3`, and a square of the pair which the parabola
leaves twice across its top, on the right; two short straight ribbons stand for those of the
objects of the field.

## Main definitions

* `DefectTQFT.FRS.BulkPiece.plainPart`: the fragment.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS.BulkPiece

open Net (Plane)

/-- The corner and sides of the square of the field (`true`) or of the pair. -/
def squareCorner (field : Bool) : Plane := if field then !₂[0, 1] else !₂[5 / 4, 7 / 8]

/-- The sides along the bases. -/
def squareBase (field : Bool) : Plane := if field then !₂[4, 0] else !₂[0, -(3 / 4)]

/-- The sides from bottom to top. -/
def squareHeight (field : Bool) : Plane := if field then !₂[0, 1] else !₂[9 / 32, 0]

theorem square_field (q : ℝ × ℝ) :
    affineSquare (squareCorner true) (squareBase true) (squareHeight true) q =
      !₂[4 * q.1, 1 + q.2] := by
  ext i
  fin_cases i <;> simp [affineSquare, squareCorner, squareBase, squareHeight]
  ring

theorem square_pair (q : ℝ × ℝ) :
    affineSquare (squareCorner false) (squareBase false) (squareHeight false) q =
      !₂[5 / 4 + 9 / 32 * q.2, 7 / 8 - 3 / 4 * q.1] := by
  ext i
  fin_cases i <;> simp [affineSquare, squareCorner, squareBase, squareHeight] <;> ring

/-- A short straight ribbon arriving at the place `slot` of the bottom of the field. -/
def stub (slot s : ℝ) : Plane := !₂[slot * (9 / 10 + s / 10), 9 / 10 + s / 10]

/-- The ribbon along the parabola from the pair to the field. -/
def link (s : ℝ) : Plane := !₂[parabola (3 / 4 + s / 4), 3 / 4 + s / 4]

/-- The inner ribbons: those of the objects of the field and the one from the pair between. -/
def innerCore : Fin 3 → ℝ → Plane := ![stub 1, link, stub 3]

/-- The places of the slots. -/
def slotPlace : Fin 2 → Plane := ![!₂[parabola 2, 2], !₂[parabola (1 / 4), 1 / 4]]

/-- The directions there. -/
def slotVec : Fin 2 → Plane := ![!₂[3 / 2, 1], !₂[1 / 4, -1]]

/-- The legs of the coupons of the field (`true`) and of the pair. -/
def plainLegs : Bool → Bool → List (Fin 3 ⊕ Fin 2)
  | true, false => [.inl 0, .inl 1, .inl 2]
  | true, true => [.inr 0]
  | false, true => [.inl 1, .inr 1]
  | false, false => []

theorem free_plainLegs (r : Fin 3) (e : Bool) :
    (∀ d, Sum.inl r ∉ plainLegs d (!e)) ↔ e = false ∧ r ≠ 1 := by
  fin_cases r <;> cases e <;> simp [plainLegs]

theorem slot_plainLegs {d : Bool} {i : ℕ} {j : Fin 2}
    (h : (plainLegs d true)[i]? = some (Sum.inr j)) : (d = true ∧ i = 0) ∨ (d = false ∧ i = 1) := by
  rcases d <;> rcases i with _ | _ | i <;> simp [plainLegs] at h ⊢

theorem inner_plainLegs {d : Bool} {i : ℕ} {r : Fin 3}
    (h : (plainLegs d true)[i]? = some (Sum.inl r)) : d = false ∧ i = 0 ∧ r = 1 := by
  rcases d <;> rcases i with _ | _ | i <;> simp [plainLegs] at h ⊢
  exact h.symm

theorem bottom_plainLegs {above : Bool} {r : Fin 3}
    (h : (plainLegs true false)[if above then 0 else 2]? = some (Sum.inl r)) :
    r = if above then 0 else 2 := by
  rcases above <;> simp [plainLegs] at h ⊢ <;> exact h.symm

theorem contDiff_innerCore (r : Fin 3) : ContDiff ℝ ∞ (innerCore r) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => (3 / 4 + s / 4 : ℝ) := by fun_prop
  fin_cases r <;> refine (contDiff_piLp 2).2 fun i => ?_ <;> fin_cases i <;>
    simp [innerCore, stub, link] <;>
    first
      | exact contDiff_parabola.comp h
      | fun_prop

theorem contDiffOn_stub (slot : ℝ) : ContDiffOn ℝ ∞ (stub slot) (Icc 0 1) := by
  refine ((contDiff_piLp 2).2 fun i => ?_).contDiffOn
  fin_cases i <;> simp [stub] <;> fun_prop

theorem derivWithin_stub (slot : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin (stub slot) (Icc 0 1) s = !₂[slot / 10, 1 / 10] := by
  have h : HasDerivAt (fun u => (9 / 10 + u / 10 : ℝ) • (!₂[slot, 1] : Plane))
      ((1 / 10 : ℝ) • !₂[slot, 1]) s :=
    (((hasDerivAt_id' s).div_const 10).const_add _).smul_const _
  have e : stub slot = fun u => (9 / 10 + u / 10 : ℝ) • (!₂[slot, 1] : Plane) := funext fun u =>
    PiLp.ext fun i => by fin_cases i <;> simp [stub, mul_comm]
  rw [e, h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  ext i
  fin_cases i <;> simp
  ring

theorem derivWithin_link {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    derivWithin link (Icc 0 1) s = !₂[(1 + s) / 16, 1 / 4] := by
  have hy : HasDerivAt (fun u : ℝ => 3 / 4 + u / 4) (1 / 4) s :=
    (((hasDerivAt_id' s).div_const 4).const_add _)
  have hg := (hasDerivAt_parabola (3 / 4 + s / 4)).comp s hy
  have h : HasDerivAt (fun u => parabola (3 / 4 + u / 4) • (!₂[1, 0] : Plane) +
      (3 / 4 + u / 4) • (!₂[0, 1] : Plane))
      (((3 / 4 + s / 4 - 1 / 2) * (1 / 4)) • !₂[1, 0] + (1 / 4 : ℝ) • !₂[0, 1]) s :=
    (hg.smul_const _).add (hy.smul_const _)
  have e : link = fun u => parabola (3 / 4 + u / 4) • (!₂[1, 0] : Plane) +
      (3 / 4 + u / 4) • (!₂[0, 1] : Plane) := funext fun u =>
    PiLp.ext fun i => by fin_cases i <;> simp [link]
  rw [e, h.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  ext i
  fin_cases i <;> simp
  ring

theorem square_mem_openBox (field : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    affineSquare (squareCorner field) (squareBase field) (squareHeight field) q ∈ openBox := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  cases field <;> simp only [square_field, square_pair] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp <;> linarith

theorem innerCore_mem_openBox (r : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    innerCore r s ∈ openBox := by
  obtain ⟨h0, h1⟩ := hs
  fin_cases r <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [innerCore, stub, link, parabola] <;> nlinarith

theorem slotPlace_mem_openBox (j : Fin 2) : slotPlace j ∈ openBox := by
  fin_cases j <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [slotPlace, parabola] <;> norm_num

/-- Half of the angle on the circle between the point of height `1` and a slot. -/
def slotHalfAngle : Fin 2 → ℝ := ![1 / 8, 3 / 32]

/-- The distances of the slots from the point of height `1`. -/
def slotRadius (r : ℝ) (j : Fin 2) : ℝ := 2 * r * Real.sin (slotHalfAngle j)

theorem slotHalfAngle_mem (j : Fin 2) : slotHalfAngle j ∈ Ioc (0 : ℝ) (1 / 8) := by
  fin_cases j <;> norm_num [slotHalfAngle]

theorem arcsin_chord {r : ℝ} (hr : 0 < r) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) (1 / 8)) :
    Real.arcsin (2 * r * Real.sin α / (2 * r)) = α := by
  rw [mul_div_cancel_left₀ _ (by positivity)]
  exact Real.arcsin_sin (by linarith [hα.1, Real.pi_pos]) (by linarith [hα.2, Real.pi_gt_three])

theorem slotRadius_mem {r : ℝ} (hr : 0 < r) (j : Fin 2) : slotRadius r j ∈ Ioo 0 (r / 4) := by
  obtain ⟨h1, h2⟩ := slotHalfAngle_mem j
  refine ⟨mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi h1
    (by linarith [Real.pi_gt_three])), ?_⟩
  show 2 * r * Real.sin (slotHalfAngle j) < r / 4
  nlinarith [Real.sin_lt h1]

theorem rayHeight_slotRadius {r : ℝ} (hr : 0 < r) (j : Fin 2) :
    (!₂[parabola (rayHeight r j (slotRadius r j)), rayHeight r j (slotRadius r j)] : Plane) =
      slotPlace j := by
  simp only [rayHeight, slotRadius, arcsin_chord hr (Ioc_subset_Icc_self (slotHalfAngle_mem j))]
  fin_cases j <;> norm_num [slotHalfAngle, raySide, slotPlace]

theorem rayHeight_mem {r : ℝ} (hr : 0 < r) (j : Fin 2) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 (slotRadius r j)) : rayHeight r j ρ ∈ Icc (1 / 4 : ℝ) 2 := by
  have h1 : 0 ≤ Real.arcsin (ρ / (2 * r)) :=
    Real.arcsin_nonneg.2 (div_nonneg hρ.1 (by positivity))
  have h2 : Real.arcsin (ρ / (2 * r)) ≤ slotHalfAngle j :=
    (Real.monotone_arcsin (div_le_div_of_nonneg_right hρ.2 (by positivity))).trans_eq
      (arcsin_chord hr (Ioc_subset_Icc_self (slotHalfAngle_mem j)))
  fin_cases j <;> simp [rayHeight, raySide, slotHalfAngle] at h2 ⊢ <;> constructor <;> linarith

/-- The heights between the slots, other than `1`, are reached before the slots. -/
theorem exists_rayHeight_eq {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : y ∈ Icc (1 / 4 : ℝ) 2)
    (h1 : y ≠ 1) : ∃ j, ∃ ρ ∈ Ioc 0 (slotRadius r j), rayHeight r j ρ = y := by
  obtain ⟨j, hj1, hj2⟩ : ∃ j : Fin 2, 0 < raySide j * (y - 1) / 8 ∧
      raySide j * (y - 1) / 8 ≤ slotHalfAngle j := by
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨1, by simp [raySide]; linarith, by simp [raySide, slotHalfAngle]; linarith [hy.1]⟩
    · exact ⟨0, by simp [raySide]; linarith, by simp [raySide, slotHalfAngle]; linarith [hy.2]⟩
  set α := raySide j * (y - 1) / 8 with hα
  have hα8 : α ≤ 1 / 8 := hj2.trans (slotHalfAngle_mem j).2
  refine ⟨j, 2 * r * Real.sin α, ⟨mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi hj1
    (by linarith [Real.pi_gt_three])), ?_⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three, (slotHalfAngle_mem j).2])
      hj2) (by positivity)
  · rw [rayHeight, arcsin_chord hr ⟨hj1.le, hα8⟩, hα]
    fin_cases j <;> simp [raySide] <;> ring

/-- The velocity of a ray at its slot is along the direction of the slot. -/
theorem exists_derivWithin_rayPlace {r : ℝ} (hr : 0 < r) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun ρ => (!₂[parabola (rayHeight r j ρ), rayHeight r j ρ] : Plane))
        (Icc 0 (r / 4)) ∧
      ∃ t > (0 : ℝ), derivWithin
        (fun ρ => (!₂[parabola (rayHeight r j ρ), rayHeight r j ρ] : Plane)) (Icc 0 (r / 4))
        (slotRadius r j) = t • slotVec j := by
  have hh : ContDiffOn ℝ ∞ (rayHeight r j) (Icc 0 (r / 4)) := by
    refine contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_const.mul ?_))
    intro ρ hρ
    have h1 : ρ / (2 * r) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [hρ.2]
    have h2 : (-1 : ℝ) < ρ / (2 * r) :=
      lt_of_lt_of_le (by norm_num) (div_nonneg hρ.1 (by positivity))
    exact ((Real.contDiffAt_arcsin h2.ne' h1.ne).comp ρ
      (contDiffAt_id.div_const _)).contDiffWithinAt
  obtain ⟨ha0, har⟩ := slotRadius_mem hr j
  set a := slotRadius r j with ha
  set x := a / (2 * r) with hx
  have hxlt : x < 1 := by rw [hx, div_lt_one (by positivity)]; linarith
  have hxgt : -1 < x := by linarith [div_pos ha0 (show 0 < 2 * r by positivity)]
  set t := 8 * (1 / √(1 - x ^ 2) * (1 / (2 * r))) with ht
  refine ⟨?_, t, ?_, ?_⟩
  · refine contDiffOn_euclidean.2 fun i => ?_
    fin_cases i
    · exact contDiff_parabola.comp_contDiffOn hh
    · exact hh
  · have := Real.sqrt_pos.2 (show 0 < 1 - x ^ 2 by nlinarith)
    positivity
  have hha : HasDerivAt (rayHeight r j) (raySide j * t) a := by
    have hq : HasDerivAt (fun ρ : ℝ => ρ / (2 * r)) (1 / (2 * r)) a :=
      (hasDerivAt_id' a).div_const _
    have hq' : HasDerivAt Real.arcsin (1 / √(1 - x ^ 2)) x :=
      Real.hasDerivAt_arcsin hxgt.ne' hxlt.ne
    exact (((hq'.comp a hq).const_mul 8).const_mul (raySide j)).const_add 1
  have h : HasDerivAt (fun ρ => parabola (rayHeight r j ρ) • (!₂[1, 0] : Plane) +
      rayHeight r j ρ • (!₂[0, 1] : Plane))
      (((rayHeight r j a - 1 / 2) * (raySide j * t)) • !₂[1, 0] +
        (raySide j * t) • !₂[0, 1]) a :=
    (((hasDerivAt_parabola _).comp a hha).smul_const _).add (hha.smul_const _)
  have e : (fun ρ => (!₂[parabola (rayHeight r j ρ), rayHeight r j ρ] : Plane)) =
      fun ρ => parabola (rayHeight r j ρ) • (!₂[1, 0] : Plane) +
        rayHeight r j ρ • (!₂[0, 1] : Plane) := funext fun ρ =>
    PiLp.ext fun i => by fin_cases i <;> simp
  have hj := congrArg (fun z : Plane => z 1) (rayHeight_slotRadius hr j)
  simp only [Matrix.cons_val_one] at hj
  rw [e, h.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by positivity : (0 : ℝ) < r / 4) _ ⟨ha0.le, har.le⟩)]
  ext i
  fin_cases j <;> fin_cases i <;> simp [slotPlace] at hj <;>
    simp [raySide, slotVec, ha, hj] <;> ring

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- **The fragment of the bulk insertion `p`.** -/
def plainPart (p : X.Bulk) :
    PlanePart X box 1 2 slotPlace slotVec (fun _ => true) (fun _ => A) where
  Coupon := Bool
  Inner := Fin 3
  colour := ![X.bulkLeft p, A, X.bulkRight p]
  kind field := if field then .bulkField p else .pair p
  corner := squareCorner
  base := squareBase
  height := squareHeight
  core := innerCore
  legs := plainLegs
  morph field := if field then (CouponKind.bulkField p : CouponKind X).morphism
    else (CouponKind.pair p : CouponKind X).morphism
  morph_left field := by cases field <;> rfl
  morph_right field := by cases field <;> rfl
  positive field := by cases field <;> simp [area, squareBase, squareHeight]
  square_mem field _ hq := openBox_subset (square_mem_openBox field hq)
  square_disjoint c c' hne := by
    refine disjoint_left.2 ?_
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', e⟩
    have e1 := congrArg (fun z : Plane => z 1) e
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    obtain ⟨⟨h1', h2'⟩, h3', h4'⟩ := hq'
    cases c <;> cases c' <;> first | exact hne rfl | skip
    all_goals simp only [square_field, square_pair] at e1
    all_goals simp at e1
    all_goals linarith
  core_smooth r := (contDiff_innerCore r).contDiffOn
  core_mem r _ hs := openBox_subset (innerCore_mem_openBox r hs)
  core_regular r s hs e := by
    have e1 := congrArg (fun z : Plane => z 1) e
    fin_cases r <;> simp [innerCore, derivWithin_stub _ hs, derivWithin_link hs] at e1
  core_injective r r' s hs s' hs' e := by
    have e0 := congrArg (fun z : Plane => z 0) e
    have e1 := congrArg (fun z : Plane => z 1) e
    obtain ⟨h0, h1⟩ := hs
    obtain ⟨h0', h1'⟩ := hs'
    fin_cases r <;> fin_cases r' <;> simp [innerCore, stub, link, parabola] at e0 e1 ⊢ <;>
      first
        | linarith
        | nlinarith
  core_square r c s hs q hq e := by
    have e0 := congrArg (fun z : Plane => z 0) e
    have e1 := congrArg (fun z : Plane => z 1) e
    obtain ⟨h0, h1⟩ := hs
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hq
    cases c <;> simp only [square_field, square_pair] at e0 e1
    · fin_cases r <;> simp [innerCore, stub, link, parabola] at e0 e1
      · linarith
      · refine ⟨true, by simp [plainLegs], ?_, ?_⟩ <;> simp [level] <;> nlinarith
      · linarith
    · fin_cases r <;> simp [innerCore, stub, link] at e0 e1 <;>
        refine ⟨false, by simp [plainLegs], ?_, ?_⟩ <;> simp [level] <;> linarith
  pt_mem j := openBox_subset (slotPlace_mem_openBox j)
  core_pt r j s hs e := by
    have e0 := congrArg (fun z : Plane => z 0) e
    have e1 := congrArg (fun z : Plane => z 1) e
    obtain ⟨h0, h1⟩ := hs
    fin_cases r <;> fin_cases j <;>
      simp [innerCore, stub, link, slotPlace, parabola] at e0 e1 <;> linarith
  legs_nodup c top := by cases c <;> cases top <;> simp [plainLegs]
  legs_unique c c' top x hx hx' := by
    cases c <;> cases c' <;> cases top <;> first | rfl | skip
    all_goals
      simp only [plainLegs, List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    all_goals
      rcases hx with rfl | rfl <;> simp at hx'
  legs_out c top j hj := by cases c <;> cases top <;> simp [plainLegs] at hj ⊢
  slot_leg j := ⟨if j = 0 then true else false, by fin_cases j <;> simp [plainLegs]⟩
  legs_attached c top := by
    have hu : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hl : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    cases c <;> cases top
    · exact ⟨[], by simp [List.sortedLT_iff_pairwise], by simp, List.Forall₂.nil⟩
    · refine ⟨[1 / 6, 5 / 6], by simp [List.sortedLT_iff_pairwise]; norm_num, by norm_num,
        .cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ .nil)⟩
      · rw [square_pair]
        ext i
        fin_cases i <;> simp [innerCore, link, parabola, level] <;> norm_num
      · refine ⟨-(1 / 3), 2 / 9, by norm_num, ?_⟩
        simp [innerCore, level, derivWithin_link hl]
        ext i
        fin_cases i <;> simp [squareBase, squareHeight, outward] <;> norm_num
      · rw [square_pair]
        ext i
        fin_cases i <;> simp [slotPlace, parabola, level] <;> norm_num
      · refine ⟨4 / 3, 8 / 9, by norm_num, ?_⟩
        ext i
        fin_cases i <;> simp [slotVec, squareBase, squareHeight, outward]
        norm_num
    · refine ⟨[1 / 4, 13 / 32, 3 / 4], by simp [List.sortedLT_iff_pairwise]; norm_num,
        by norm_num, .cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ (.cons ⟨?_, ?_⟩ .nil))⟩
      iterate 3
        · rw [square_field]
          ext i
          fin_cases i <;> simp [innerCore, stub, link, parabola, level] <;> norm_num
        · first
            | (refine ⟨-(1 / 40), 1 / 10, by norm_num, ?_⟩
               simp [innerCore, level, derivWithin_stub _ hu]
               ext i
               fin_cases i <;> simp [squareBase, squareHeight, outward] <;> norm_num
               done)
            | (refine ⟨-(1 / 32), 1 / 4, by norm_num, ?_⟩
               simp [innerCore, level, derivWithin_link hu]
               ext i
               fin_cases i <;> simp [squareBase, squareHeight, outward] <;> norm_num
               done)
            | (refine ⟨-(3 / 40), 1 / 10, by norm_num, ?_⟩
               simp [innerCore, level, derivWithin_stub _ hu]
               ext i
               fin_cases i <;> simp [squareBase, squareHeight, outward]
               norm_num)
    · refine ⟨[21 / 32], by simp [List.sortedLT_iff_pairwise], by norm_num, .cons ⟨?_, ?_⟩ .nil⟩
      · rw [square_field]
        ext i
        fin_cases i <;> simp [slotPlace, parabola, level] <;> norm_num
      · refine ⟨3 / 8, 1, one_pos, ?_⟩
        ext i
        fin_cases i <;> simp [slotVec, squareBase, squareHeight, outward]
        norm_num

omit [RightRigidCategory C] in
/-- The fragment lies inside the box. -/
theorem plainPart_image_subset (p : X.Bulk) : (plainPart p).image ⊆ openBox := by
  rintro z (hz | hz)
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hz
    exact square_mem_openBox c hq
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hz
    exact innerCore_mem_openBox r hs

omit [RightRigidCategory C] in
/-- The fragment meets the parabola between the heights `1 / 4` and `2` only. -/
theorem height_mem_of_mem_image (p : X.Bulk) {z : Plane} (hz : z ∈ (plainPart p).image)
    (h : z 0 = parabola (z 1)) : z 1 ∈ Icc (1 / 4 : ℝ) 2 := by
  rcases hz with hz | hz
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
    cases c
    · replace h : affineSquare (squareCorner false) (squareBase false) (squareHeight false) q 0 =
          parabola
            (affineSquare (squareCorner false) (squareBase false) (squareHeight false) q 1) := h
      show affineSquare (squareCorner false) (squareBase false) (squareHeight false) q 1 ∈ _
      rw [square_pair] at h ⊢
      simp [parabola] at h ⊢
      constructor <;> nlinarith
    · show affineSquare (squareCorner true) (squareBase true) (squareHeight true) q 1 ∈ _
      rw [square_field]
      simp
      constructor <;> linarith
  · obtain ⟨r, s, ⟨h0, h1⟩, rfl⟩ := mem_iUnion.1 hz
    replace h : innerCore r s 0 = parabola (innerCore r s 1) := h
    show innerCore r s 1 ∈ _
    fin_cases r <;> simp [innerCore, stub, link, parabola] at h ⊢ <;> constructor <;> nlinarith

omit [RightRigidCategory C] in
/-- Between these heights the parabola lies on the squares and the ribbon between them. -/
theorem parabola_mem (p : X.Bulk) {y : ℝ} (hy : y ∈ Icc (1 / 4 : ℝ) 2) :
    (∃ c, !₂[parabola y, y] ∈ (plainPart p).square c '' unitSquare) ∨
      !₂[parabola y, y] ∈ (plainPart p).core (1 : Fin 3) '' Icc 0 1 := by
  rcases le_or_gt y (3 / 4) with h | h
  · refine Or.inl ⟨false, ((7 / 8 - y) * (4 / 3), (parabola y - 5 / 4) * (32 / 9)),
      ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    iterate 4 (simp only [parabola]; nlinarith [hy.1])
    show affineSquare (squareCorner false) (squareBase false) (squareHeight false) _ = _
    rw [square_pair]
    ext i
    fin_cases i <;> simp <;> ring
  rcases le_or_gt y 1 with h' | h'
  · refine Or.inr ⟨4 * y - 3, ⟨by linarith, by linarith⟩, ?_⟩
    show link _ = _
    simp only [link, show 3 / 4 + (4 * y - 3) / 4 = y by ring]
  · refine Or.inl ⟨true, (parabola y / 4, y - 1), ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    iterate 4 (simp only [parabola]; nlinarith [hy.2])
    show affineSquare (squareCorner true) (squareBase true) (squareHeight true) _ = _
    rw [square_field]
    ext i
    fin_cases i <;> simp
    ring

/-- The parabola meets the edge of each square in at most two points. -/
theorem square_edge_parabola (field : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hedge : q.1 = 0 ∨ q.1 = 1 ∨ q.2 = 0 ∨ q.2 = 1)
    (h : affineSquare (squareCorner field) (squareBase field) (squareHeight field) q 0 =
      parabola (affineSquare (squareCorner field) (squareBase field) (squareHeight field) q 1)) :
    affineSquare (squareCorner field) (squareBase field) (squareHeight field) q 1 ∈
      ({1 / 4, 3 / 4, 1, 2} : Set ℝ) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  cases field
  · rw [square_pair] at h ⊢
    simp [parabola] at h ⊢
    rcases hedge with e | e | e | e <;> rw [e] at h
    · nlinarith
    · nlinarith
    · nlinarith
    · rcases mul_eq_zero.1 (show
          (7 / 8 - 3 / 4 * q.1 - 1 / 4) * (7 / 8 - 3 / 4 * q.1 - 3 / 4) = 0 by
        linarith) with e' | e'
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
  · rw [square_field] at h ⊢
    simp [parabola] at h ⊢
    rcases hedge with e | e | e | e
    · rw [e] at h; nlinarith
    · rw [e] at h; nlinarith
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

end DefectTQFT.FRS.BulkPiece

end
