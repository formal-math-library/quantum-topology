import Canon.Lemmas.BorderedFloer.PuncturedTorus.Holonomy
import Mathlib.Data.List.Rotate
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.Module
import Mathlib.Topology.LocallyFinite

/-!
# Polygons through the centres of squares

A finite list of steps, each a letter of the free group on two generators or a rest, gives a closed
polygon in the punctured torus through centres of squares.  Its holonomy is the product of its
letters.

## Main definitions

* `BorderedFloer.PuncturedTorus.stepOf`: the lattice vector of a step.
* `BorderedFloer.PuncturedTorus.corner`: the squares that the polygon passes.
* `BorderedFloer.PuncturedTorus.interp`: piecewise linear interpolation of a sequence of points.
* `BorderedFloer.PuncturedTorus.polygon`: the polygon of a list of steps.

## Main results

* `BorderedFloer.PuncturedTorus.eq_of_succ_sub_eq`: a sequence is determined by its start and its
  differences.
* `BorderedFloer.PuncturedTorus.holonomy_polygon`: the holonomy of a polygon.
-/

open Set Filter Topology

noncomputable section

namespace BorderedFloer.PuncturedTorus

/-- The lattice vector of a step: right and left for the first generator and its inverse, up and
down for the second, none for a rest. -/
def stepOf : Option (Fin 2 × Bool) → ℤ × ℤ
  | none => 0
  | some (i, e) => (if i = 0 then (1, 0) else (0, 1)) * (if e then 1 else -1)

variable (l : List (Option (Fin 2 × Bool)))

/-- The total displacement of a list of steps. -/
def totalStep : ℤ × ℤ :=
  (l.map stepOf).sum

/-- The square that the polygon of a list of steps reaches after `j` steps, the list being
repeated with period its length. -/
def corner (j : ℤ) : ℤ × ℤ :=
  (j / (l.length : ℤ)) • totalStep l + ((l.take (j % (l.length : ℤ)).toNat).map stepOf).sum

/-- Piecewise linear interpolation of a sequence of points indexed by the integers. -/
def interp (v : ℤ → ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  v ⌊x⌋ + Int.fract x • (v (⌊x⌋ + 1) - v ⌊x⌋)

/-- The closed polygon through centres of squares with the given steps, one period in a unit of
time. -/
def polygon (t : ℝ) : ℝ × ℝ :=
  interp (fun j => centre (corner l j)) ((l.length : ℝ) * t)

variable {l}

/-- A sequence indexed by the integers is determined by its value at `0` and its differences. -/
theorem eq_of_succ_sub_eq {G : Type*} [AddGroup G] {f g : ℤ → G} (h0 : f 0 = g 0)
    (h : ∀ j, -f j + f (j + 1) = -g j + g (j + 1)) : f = g := by
  funext j
  induction j with
  | zero => exact h0
  | succ n ih => simpa [ih] using h n
  | pred n ih =>
    have := h (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    simpa using this

/-- On a unit interval between integers the interpolation is linear. -/
theorem interp_eq {v : ℤ → ℝ × ℝ} {x : ℝ} {n : ℤ} (h₁ : (n : ℝ) ≤ x) (h₂ : x ≤ n + 1) :
    interp v x = v n + (x - n) • (v (n + 1) - v n) := by
  rcases h₂.eq_or_lt with rfl | h₂
  · rw [interp, show (n : ℝ) + 1 = ((n + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast,
      Int.fract_intCast]
    push_cast
    simp
  · have : ⌊x⌋ = n := Int.floor_eq_iff.2 ⟨h₁, h₂⟩
    rw [interp, this, Int.fract, this]

/-- The interpolation takes the given values at the integers. -/
@[simp] theorem interp_intCast (v : ℤ → ℝ × ℝ) (n : ℤ) : interp v n = v n := by
  simp [interp]

/-- The interpolation is continuous. -/
theorem continuous_interp (v : ℤ → ℝ × ℝ) : Continuous (interp v) := by
  have hlf : LocallyFinite fun n : ℤ => Icc (n : ℝ) (n + 1) := fun x => by
    refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith),
      (finite_Icc (⌊x⌋ - 2) (⌊x⌋ + 2)).subset fun n ⟨y, ⟨hy1, hy2⟩, hy3, hy4⟩ => ?_⟩
    have a1 := Int.floor_le x
    have a2 := Int.lt_floor_add_one x
    have b1 : ((⌊x⌋ - 3 : ℤ) : ℝ) < n := by push_cast; linarith
    have b2 : (n : ℝ) < ((⌊x⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
    have b1' : ⌊x⌋ - 3 < n := by exact_mod_cast b1
    have b2' : n < ⌊x⌋ + 3 := by exact_mod_cast b2
    exact ⟨by omega, by omega⟩
  refine hlf.continuous ?_ (fun n => isClosed_Icc) fun n => ?_
  · exact eq_univ_of_forall fun x => mem_iUnion.2
      ⟨⌊x⌋, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  · exact (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).smul
      continuousOn_const)).congr fun x hx => interp_eq hx.1 hx.2

/-- The polygon starts at the first corner. -/
@[simp] theorem corner_zero : corner l 0 = 0 := by
  simp [corner]

/-- Over a period the corner moves by the total displacement. -/
theorem corner_add_length (hl : l ≠ []) (j : ℤ) :
    corner l (j + l.length) = corner l j + totalStep l := by
  have hN : (l.length : ℤ) ≠ 0 := by simpa using hl
  unfold corner
  rw [Int.add_emod_right, Int.add_ediv_of_dvd_right dvd_rfl, Int.ediv_self hN, add_smul, one_smul]
  abel

/-- The position of a step in the list. -/
def stepAt (hl : l ≠ []) (j : ℤ) : Option (Fin 2 × Bool) :=
  l[(j % (l.length : ℤ)).toNat]'(by
    have hN : (0 : ℤ) < l.length := by
      exact_mod_cast List.length_pos_of_ne_nil hl
    have := Int.emod_lt_of_pos j hN
    omega)

/-- Successive corners differ by the step at that position. -/
theorem corner_succ (hl : l ≠ []) (j : ℤ) :
    corner l (j + 1) = corner l j + stepOf (stepAt hl j) := by
  have hN : (0 : ℤ) < l.length := by exact_mod_cast List.length_pos_of_ne_nil hl
  have h0 := Int.emod_nonneg j hN.ne'
  have h1 := Int.emod_lt_of_pos j hN
  have hd := Int.mul_ediv_add_emod j (l.length : ℤ)
  set i := (j % (l.length : ℤ)).toNat with hi
  have hi' : i < l.length := by omega
  have hsum : ((l.take (i + 1)).map stepOf).sum =
      ((l.take i).map stepOf).sum + stepOf (stepAt hl j) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, List.map_append,
      List.sum_append, List.map_singleton, List.sum_singleton]
    rfl
  rcases eq_or_lt_of_le (show i + 1 ≤ l.length by omega) with he | hlt
  · have hq : (j + 1) / (l.length : ℤ) = j / (l.length : ℤ) + 1 ∧
        (j + 1) % (l.length : ℤ) = 0 := by
      refine (Int.ediv_emod_unique hN).2 ⟨?_, le_rfl, hN⟩
      have : ((i : ℤ) + 1 = l.length) := by exact_mod_cast he
      rw [mul_add, mul_one]
      omega
    simp only [corner, hq.1, hq.2, ← hi]
    rw [add_assoc ((j / (l.length : ℤ)) • totalStep l), ← hsum, he, List.take_length]
    simp [totalStep, add_smul]
  · have hq : (j + 1) / (l.length : ℤ) = j / (l.length : ℤ) ∧
        (j + 1) % (l.length : ℤ) = ((i + 1 : ℕ) : ℤ) := by
      refine (Int.ediv_emod_unique hN).2 ⟨?_, by positivity, by exact_mod_cast hlt⟩
      push_cast
      omega
    simp only [corner, hq.1, hq.2, ← hi, Int.toNat_natCast]
    rw [add_assoc, ← hsum]

/-- The steps of the first generator are horizontal. -/
theorem stepOf_zero (e : Bool) : stepOf (some (0, e)) = if e then (1, 0) else (-1, 0) := by
  cases e <;> rfl

/-- The steps of the second generator are vertical. -/
theorem stepOf_one (e : Bool) : stepOf (some (1, e)) = if e then (0, 1) else (0, -1) := by
  cases e <;> rfl

/-- Adjacent or equal squares have their centres in the hull of one chart. -/
theorem exists_hull (p : ℤ × ℤ) (s : Option (Fin 2 × Bool)) :
    ∃ i : Chart, centre p ∈ i.hull ∧ centre (p + stepOf s) ∈ i.hull := by
  obtain _ | ⟨a, e⟩ := s
  · refine ⟨.square p, ?_, ?_⟩ <;> simp [stepOf, centre, Chart.hull] <;> norm_num
  · obtain ⟨i, hi⟩ : ∃ i : Chart, i = if a = 0 then (if e then .vert (p.1 + 1, p.2) else .vert p)
        else (if e then .horiz (p.1, p.2 + 1) else .horiz p) := ⟨_, rfl⟩
    refine ⟨i, ?_, ?_⟩ <;> fin_cases a <;> cases e
    all_goals simp [hi, stepOf_zero, stepOf_one, centre, Chart.hull]
    all_goals norm_num
    all_goals repeat' (first | constructor | linarith)

/-- A point of a segment with ends in a hull is in the hull. -/
theorem interp_mem_hull {v : ℤ → ℝ × ℝ} {i : Chart} {n : ℤ} {x : ℝ} (h₁ : (n : ℝ) ≤ x)
    (h₂ : x ≤ n + 1) (ha : v n ∈ i.hull) (hb : v (n + 1) ∈ i.hull) : interp v x ∈ i.hull := by
  rw [interp_eq h₁ h₂]
  have := (Chart.convex_hull i) ha hb (a := 1 - (x - n)) (b := x - n) (by linarith) (by linarith)
    (by ring)
  convert this using 1
  module

/-- The polygon moves by the total displacement over a period. -/
theorem polygon_add_one (hl : l ≠ []) (t : ℝ) :
    polygon l (t + 1) = polygon l t + latticePoint (totalStep l) := by
  have e : (l.length : ℝ) * (t + 1) = (l.length : ℝ) * t + ((l.length : ℤ) : ℝ) := by
    push_cast
    ring
  simp only [polygon, interp, e, Int.floor_add_intCast, Int.fract_add_intCast]
  rw [add_right_comm _ (l.length : ℤ) 1, corner_add_length hl, corner_add_length hl, centre_add,
    centre_add]
  simp only [add_sub_add_right_eq_sub]
  abel

/-- The polygon is a closed curve. -/
theorem isClosedCurve_polygon (hl : l ≠ []) : IsClosedCurve (polygon l) := by
  refine ⟨(continuous_interp _).comp (continuous_const.mul continuous_id),
    ⟨totalStep l, polygon_add_one hl⟩, fun t => ?_⟩
  set n := ⌊(l.length : ℝ) * t⌋
  obtain ⟨i, hi, hi'⟩ := exists_hull (corner l n) (stepAt hl n)
  rw [← corner_succ hl] at hi'
  exact Chart.ne_latticePoint_of_mem_hull (interp_mem_hull (Int.floor_le _)
    (Int.lt_floor_add_one _).le hi hi')

/-- The chart of the centre of a square is the square. -/
theorem chartAt_centre (p : ℤ × ℤ) : chartAt (centre p) = .square p := by
  have h : ∀ n : ℤ, ⌊(n : ℝ) + 1 / 2⌋ = n ∧ (n : ℝ) + 1 / 2 ≠ n := fun n =>
    ⟨Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩, by linarith⟩
  simp only [chartAt, centre, (h _).1, if_neg (h _).2]

/-- The letter of a step, as an element of the free group. -/
def letterOf (s : Option (Fin 2 × Bool)) : FreeGroup (Fin 2) :=
  FreeGroup.mk s.toList

/-- Along a step from one centre to the next a sheet is multiplied on the right by the letter of
the step. -/
theorem IsSheet.apply_step {α : ℝ → ℝ × ℝ} {w : ℝ → FreeGroup (Fin 2)} (hw : IsSheet α w)
    (p : ℤ × ℤ) (s : Option (Fin 2 × Bool)) {a b : ℝ} (hab : a < b)
    (hα : ∀ t ∈ Icc a b, α t =
      centre p + ((t - a) / (b - a)) • latticePoint (stepOf s)) :
    w b = w a * letterOf s := by
  have hd : 0 < b - a := sub_pos.2 hab
  set m₁ := a + (b - a) / 4
  set m₂ := b - (b - a) / 4
  have ea : α a = centre p := by rw [hα a (left_mem_Icc.2 hab.le)]; simp
  have eb : α b = centre (p + stepOf s) := by
    rw [hα b (right_mem_Icc.2 hab.le), div_self hd.ne', one_smul, centre_add]
  obtain _ | ⟨k, e⟩ := s
  · have h := hw.eq_on_chart (i := .square p) (isPreconnected_Icc (a := a) (b := b))
      (fun t ht => by rw [hα t ht]; simp [stepOf, centre, Chart.domain]; norm_num)
      (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
    simp only [ea, eb, stepOf, add_zero, chartAt_centre, transition_self, mul_one] at h
    simp [← h, letterOf, ← FreeGroup.one_eq_mk]
  set u := stepOf (some (k, e)) with hu
  -- a point of the segment, by its share
  have hpar : ∀ x y, ∀ t ∈ Icc (a + (b - a) * x) (a + (b - a) * y),
      x ≤ (t - a) / (b - a) ∧ (t - a) / (b - a) ≤ y := fun x y t ht => by
    rw [le_div_iff₀ hd, div_le_iff₀ hd]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨E, hsq, hE, hsq', hval⟩ : ∃ E : Chart,
      (∀ x ∈ Icc (0 : ℝ) (1 / 4), centre p + x • latticePoint u ∈ (Chart.square p).domain) ∧
      (∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), centre p + x • latticePoint u ∈ E.domain) ∧
      (∀ x ∈ Icc (3 / 4 : ℝ) 1,
        centre p + x • latticePoint u ∈ (Chart.square (p + u)).domain) ∧
      transition (.square p) E * transition E (.square (p + u)) = letterOf (some (k, e)) := by
    have g₀ : ∀ e, u = stepOf (some (0, e)) → u = if e then (1, 0) else (-1, 0) :=
      fun e h => h.trans (stepOf_zero e)
    have g₁ : ∀ e, u = stepOf (some (1, e)) → u = if e then (0, 1) else (0, -1) :=
      fun e h => h.trans (stepOf_one e)
    fin_cases k <;> cases e
    · rw [g₀ false rfl]
      refine ⟨.vert p, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
      all_goals simp [centre, latticePoint, Chart.domain, transition, forward, letterOf,
        FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      all_goals norm_num
      all_goals repeat' (first | constructor | linarith [hx.1, hx.2])
    · rw [g₀ true rfl]
      refine ⟨.vert (p.1 + 1, p.2), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
      all_goals simp [centre, latticePoint, Chart.domain, transition, forward, letterOf,
        FreeGroup.of, Prod.ext_iff]
      all_goals norm_num
      all_goals repeat' (first | constructor | linarith [hx.1, hx.2])
    · rw [g₁ false rfl]
      refine ⟨.horiz p, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
      all_goals simp [centre, latticePoint, Chart.domain, transition, forward, letterOf,
        FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
      all_goals norm_num
      all_goals repeat' (first | constructor | linarith [hx.1, hx.2])
    · rw [g₁ true rfl]
      refine ⟨.horiz (p.1, p.2 + 1), fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
      all_goals simp [centre, latticePoint, Chart.domain, transition, forward, letterOf,
        FreeGroup.of, Prod.ext_iff]
      all_goals norm_num
      all_goals repeat' (first | constructor | linarith [hx.1, hx.2])
  have hm : a < m₁ ∧ m₁ < m₂ ∧ m₂ < b :=
    ⟨by simp only [m₁]; linarith, by simp only [m₁, m₂]; linarith, by simp only [m₂]; linarith⟩
  have i₁ : ∀ t ∈ Icc a m₁, α t ∈ (Chart.square p).domain := fun t ht => by
    rw [hα t ⟨ht.1, by linarith [ht.2, hm.2.1, hm.2.2]⟩]
    exact hsq _ (hpar 0 (1 / 4) t ⟨by linarith [ht.1], by simp only [m₁] at ht; linarith [ht.2]⟩)
  have i₂ : ∀ t ∈ Icc m₁ m₂, α t ∈ E.domain := fun t ht => by
    rw [hα t ⟨by linarith [ht.1, hm.1], by linarith [ht.2, hm.2.2]⟩]
    exact hE _ (hpar (1 / 4) (3 / 4) t ⟨by simp only [m₁] at ht; linarith [ht.1],
      by simp only [m₂] at ht; linarith [ht.2]⟩)
  have i₃ : ∀ t ∈ Icc m₂ b, α t ∈ (Chart.square (p + u)).domain := fun t ht => by
    rw [hα t ⟨by linarith [ht.1, hm.1, hm.2.1], ht.2⟩]
    exact hsq' _ (hpar (3 / 4) 1 t ⟨by simp only [m₂] at ht; linarith [ht.1],
      by linarith [ht.2]⟩)
  have h₁ := hw.eq_on_chart isPreconnected_Icc i₁ (left_mem_Icc.2 hm.1.le)
    (right_mem_Icc.2 hm.1.le)
  have h₂ := hw.eq_on_chart isPreconnected_Icc i₂ (left_mem_Icc.2 hm.2.1.le)
    (right_mem_Icc.2 hm.2.1.le)
  have h₃ := hw.eq_on_chart isPreconnected_Icc i₃ (left_mem_Icc.2 hm.2.2.le)
    (right_mem_Icc.2 hm.2.2.le)
  simp only [ea, eb, chartAt_centre, transition_self, mul_one] at h₁ h₃
  have c₁ : ∀ t, (∀ q, α t ≠ latticePoint q) → ∀ {i j : Chart}, α t ∈ i.domain → α t ∈ j.domain →
      transition (chartAt (α t)) i * transition i j = transition (chartAt (α t)) j :=
    fun t ht i j hi hj => transition_mul (mem_chartAt_domain ht) hi hj
  have o₁ := Chart.ne_latticePoint_of_mem_hull
    (Chart.domain_subset_hull _ (i₁ _ (right_mem_Icc.2 hm.1.le)))
  have o₂ := Chart.ne_latticePoint_of_mem_hull
    (Chart.domain_subset_hull _ (i₃ _ (left_mem_Icc.2 hm.2.2.le)))
  calc w b = w m₂ * transition (chartAt (α m₂)) (.square (p + u)) := h₃.symm
    _ = w m₂ * transition (chartAt (α m₂)) E * transition E (.square (p + u)) := by
        rw [mul_assoc, c₁ m₂ o₂ (i₂ _ (right_mem_Icc.2 hm.2.1.le))
          (i₃ _ (left_mem_Icc.2 hm.2.2.le))]
    _ = w m₁ * transition (chartAt (α m₁)) (.square p) * transition (.square p) E *
          transition E (.square (p + u)) := by
        rw [← h₂, mul_assoc (w m₁) (transition _ (.square p)), c₁ m₁ o₁
          (i₁ _ (right_mem_Icc.2 hm.1.le)) (i₂ _ (left_mem_Icc.2 hm.2.1.le))]
    _ = w a * letterOf (some (k, e)) := by rw [← h₁, mul_assoc, hval]

/-- The holonomy of a polygon is the product of its letters. -/
theorem holonomy_polygon (hl : l ≠ []) :
    holonomy (polygon l) = ConjClasses.mk (FreeGroup.mk l.reduceOption) := by
  have hc := isClosedCurve_polygon hl
  obtain ⟨w, hw⟩ := exists_isSheet_of_isClosedCurve hc
  have hN : (0 : ℝ) < l.length := by exact_mod_cast List.length_pos_of_ne_nil hl
  have key : ∀ i : ℕ, i ≤ l.length →
      w (i / l.length) = w 0 * FreeGroup.mk (l.take i).reduceOption := by
    intro i
    induction i with
    | zero => simp [List.reduceOption, FreeGroup.one_eq_mk]
    | succ i ih =>
      intro hi
      have hi' : i < l.length := hi
      have hst : stepAt hl (i : ℤ) = l[i] := by
        have e : ((i : ℤ) % (l.length : ℤ)).toNat = i := by
          rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hi'), Int.toNat_natCast]
        simp [stepAt, e]
      rw [hw.apply_step (corner l i) (l[i]) (a := (i : ℝ) / l.length)
        (b := ((i + 1 : ℕ) : ℝ) / l.length) (by push_cast; gcongr; linarith) fun t ht => ?_,
        ih hi'.le, mul_assoc, letterOf, FreeGroup.mul_mk]
      · rw [List.take_succ_eq_append_getElem hi']
        rcases l[i] <;> simp [List.reduceOption, List.filterMap_append]
      · obtain ⟨h1, h2⟩ := ht
        rw [div_le_iff₀ hN] at h1
        rw [le_div_iff₀ hN] at h2
        push_cast at h2
        rw [polygon, interp_eq (n := (i : ℤ)) (by push_cast; linarith) (by push_cast; linarith),
          corner_succ hl, hst, centre_add, add_sub_cancel_left]
        congr 2
        push_cast
        field_simp
        ring
  rw [holonomy_eq hw hc, ConjClasses.mk_eq_mk_iff_isConj]
  have h1 := key l.length le_rfl
  rw [div_self hN.ne', List.take_length] at h1
  rw [h1]
  exact (isConj_iff.2 ⟨w 0, rfl⟩ : IsConj (FreeGroup.mk l.reduceOption) _).symm

end BorderedFloer.PuncturedTorus
