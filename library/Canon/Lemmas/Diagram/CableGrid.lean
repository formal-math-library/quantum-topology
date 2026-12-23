/-
The darts of the cable of a knot diagram placed on the parallels of the diagram.
-/
import Canon.Lemmas.Diagram.CableDarts
import Canon.Lemmas.Diagram.Parallel
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Diagram.PresentsErase

/-!
# The cable of a code on the parallels of its knot diagram

Let an oriented code `P` be placed on a knot diagram `D` by a marking, and let the parallels of
`D` form a grid.  The plane diagram `Dk` of the parallels at the levels `ε, 2ε, …, kε` has, near
every crossing of `D`, a grid of `k ^ 2` crossings.  A placement of the cable puts every dart of
the cable with `k` copies on the parallel whose number is the copy of the dart, at the parameter
of the crossing of this parallel, near the parameter of the dart of `P` beside which the dart
runs, with the parallel whose number is the copy of the transverse strand.

## Main definitions and results

* `Diagram.PD.IsCablePlacement`: the darts of the cable are placed on the parallels.
* `Diagram.PD.IsCablePlacement.eq_of_apply_eq`: the placement is unique.
* `Diagram.PD.IsCablePlacement.exists_dart_of_apply_eq`: every crossing of a parallel near the
  parameter of a dart of the code is the place of a dart of the cable.
* `Diagram.PD.IsCablePlacement.pr_lt_of_lt`: along a parallel, in the direction of the curve, the
  darts of the cable that leave their crossings towards one side of a grid come in the order of
  decreasing numbers of crossings between them and the side.
-/

open scoped ContDiff

namespace Diagram

/-- A parameter of a double point of a closed curve of period `2π` may be changed by a multiple
of the period. -/
theorem IsDoubleParam.add_int_mul {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : Function.Periodic γ (2 * Real.pi)) {a b : ℝ} (h : IsDoubleParam γ a b) (m : ℤ) :
    IsDoubleParam γ (a + m * (2 * Real.pi)) b := by
  refine ⟨((hγ.int_mul m) a).trans h.1, ?_⟩
  rintro ⟨m', hm'⟩
  exact h.2 ⟨m' - m, by push_cast; linarith⟩

/-- Two partners of one parameter of a double point of a knot diagram differ by a multiple of the
period. -/
theorem PlaneDiagram.exists_eq_add_of_isDoubleParam (D : PlaneDiagram 1) {a b b' : ℝ}
    (h : IsDoubleParam (D 0) a b) (h' : IsDoubleParam (D 0) a b') :
    ∃ n : ℤ, b' = b + n * (2 * Real.pi) := by
  rcases D.no_triple (i := 0) (j := 0) (k := 0) h.1.symm h'.1 with h1 | h1 | h1
  · obtain ⟨-, m, hm⟩ := h1
    exact absurd ⟨-m, by push_cast; linarith⟩ h.2
  · obtain ⟨-, m, hm⟩ := h1
    exact absurd ⟨m, hm⟩ h'.2
  · obtain ⟨-, m, hm⟩ := h1
    exact ⟨-m, by push_cast; linarith⟩

/-- A point of a curve of a plane diagram that is a crossing is a double point of the curves. -/
theorem PlaneDiagram.exists_of_apply_mem_crossings {n : ℕ} (D : PlaneDiagram n) {i : Fin n}
    {t : ℝ} (h : D i t ∈ D.crossings) : ∃ j t', D i t = D j t' ∧ ¬ SameParam i j t t' := by
  obtain ⟨i', j', s', t', h1, h2, hne⟩ := h
  by_cases hs : SameParam i i' t s'
  · exact ⟨j', t', h2.symm, fun h3 => hne (hs.symm.trans h3)⟩
  · exact ⟨i', s', h1.symm, hs⟩

namespace PD

variable {P : PD} {o : P.Orientation} {D : PlaneDiagram 1} {comp : P.Dart → Fin 1}
  {par : P.Dart → ℝ}

/-- In a marking of a knot diagram, the parameters of a dart and of the next dart
counterclockwise are the two parameters of a double point. -/
theorem IsMarking.isDoubleParam_rot (hP : P.IsMarking o D comp par) (d : P.Dart) :
    IsDoubleParam (D 0) (par d) (par (P.rot d)) := by
  obtain ⟨c, i⟩ := d
  have h01 : IsDoubleParam (D 0) (par (c, 0)) (par (c, 1)) := by
    rw [isDoubleParam_iff]
    have h1 := hP.2.1 c
    rw [Subsingleton.elim (comp (c, 0)) 0, Subsingleton.elim (comp (c, 1)) 0] at h1
    exact h1
  have h0 := (hP.1 (c, 0)).2
  have h1 := (hP.1 (c, 1)).2
  change par (c, 0 + 2) = par (c, 0) at h0
  change par (c, 1 + 2) = par (c, 1) at h1
  change IsDoubleParam (D 0) (par (c, i)) (par (c, i + 1))
  fin_cases i
  · exact h01
  · change IsDoubleParam (D 0) (par (c, 1)) (par (c, 0 + 2))
    rw [h0]
    exact h01.symm
  · change IsDoubleParam (D 0) (par (c, 0 + 2)) (par (c, 1 + 2))
    rw [h0, h1]
    exact h01
  · change IsDoubleParam (D 0) (par (c, 1 + 2)) (par (c, 0))
    rw [h1]
    exact h01.symm

/-- In a marking of a knot diagram, a dart and the next dart counterclockwise are directed alike
exactly when the tangent vectors at their parameters form a positive pair. -/
theorem IsMarking.out_eq_rot_iff_zero (hP : P.IsMarking o D comp par) (d : P.Dart) :
    o.out d = o.out (P.rot d) ↔
      0 < planeDet (deriv (D 0) (par d)) (deriv (D 0) (par (P.rot d))) := by
  have h := hP.out_eq_rot_iff d
  rwa [Subsingleton.elim (comp d) 0, Subsingleton.elim (comp (P.rot d)) 0] at h

/-- In a marking of a knot diagram, every parameter of a double point is, up to a multiple of the
period, the parameter of a dart. -/
theorem IsMarking.exists_dart_of_isDoubleParam (hP : P.IsMarking o D comp par) {a b : ℝ}
    (h : IsDoubleParam (D 0) a b) : ∃ (d : P.Dart) (n : ℤ), a = par d + n * (2 * Real.pi) := by
  have hc : D 0 a ∈ D.crossings := D.mem_crossings h.1 ((isDoubleParam_iff D a b).1 h).2
  obtain ⟨c, -, hc'⟩ := hP.2.2.2.2.1.surjOn hc
  rcases D.sameParam_or_sameParam (hP.2.1 c).1 hc'.symm (hP.2.1 c).2 with h1 | h1
  · obtain ⟨-, n, hn⟩ := h1
    exact ⟨(c, 0), n, by linarith⟩
  · obtain ⟨-, n, hn⟩ := h1
    exact ⟨(c, 1), n, by linarith⟩

/-- **A placement of the cable on the parallels.**  The code `P` with the orientation `o` is
placed on the knot diagram `D` by the marking `comp`, `par`; the parallels of `D` form a grid
with the bound `ε₀` and the radius `δ`; the plane diagram `Dk` consists of the parallels of `D`
at the levels `ε, 2ε, …, kε ≤ ε₀`; and `pr` places the darts of the cable of `P` with `k` copies:
the dart `x`, which runs beside the dart `d` of `P`, sits on the parallel whose number is the
copy of `x`, at a parameter within `δ` of the parameter of `d`, and at the same point of the
plane as the next dart counterclockwise at its crossing. -/
structure IsCablePlacement (P : PD) (o : P.Orientation) (D : PlaneDiagram 1)
    (comp : P.Dart → Fin 1) (par : P.Dart → ℝ) (z : ℝ → ℝ) (ε₀ δ ε : ℝ) {k : ℕ}
    (Dk : PlaneDiagram k) (pr : (P.cable fun _ => k).Dart → ℝ) : Prop where
  marking : P.IsMarking o D comp par
  grid : IsParallelGrid (D 0) z ε₀ δ
  pos : 0 < ε
  mul_le : ε * k ≤ ε₀
  apply_eq : ∀ j t, Dk j t = parallel (D 0) (ε * ((j : ℝ) + 1)) t
  abs_sub_lt : ∀ x, |pr x - par (P.cableEquiv k x).1| < δ
  apply_rot : ∀ x, Dk (P.cableCopy o k x) (pr x) =
    Dk (P.cableCopy o k ((P.cable fun _ => k).rot x)) (pr ((P.cable fun _ => k).rot x))

namespace IsCablePlacement

variable {z : ℝ → ℝ} {ε₀ δ ε : ℝ} {k : ℕ} {Dk : PlaneDiagram k}
  {pr : (P.cable fun _ => k).Dart → ℝ}

/-- The levels of the parallels of a placement are within the bound of the grid. -/
theorem abs_level_le (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr) (j : Fin k) :
    |ε * ((j : ℝ) + 1)| ≤ ε₀ := by
  have h1 : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast j.isLt
  have h2 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : 0 ≤ ε * (((j : ℕ) : ℝ) + 1) := mul_nonneg h.pos.le (by linarith)
  rw [abs_of_nonneg h3]
  exact (mul_le_mul_of_nonneg_left h1 h.pos.le).trans h.mul_le

/-- Two parallels of a placement at different levels have different numbers. -/
theorem level_injective (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr) {i j : Fin k}
    (hij : ε * ((i : ℝ) + 1) = ε * ((j : ℝ) + 1)) : i = j := by
  have h1 : ((i : ℕ) : ℝ) + 1 = ((j : ℕ) : ℝ) + 1 := mul_left_cancel₀ h.pos.ne' hij
  exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h1))

/-- The two parallels through the place of a dart of the cable meet there. -/
theorem parallel_eq (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr)
    (x : (P.cable fun _ => k).Dart) :
    parallel (D 0) (ε * ((P.cableCopy o k x : ℝ) + 1)) (pr x) =
      parallel (D 0) (ε * ((P.cableCopy o k ((P.cable fun _ => k).rot x) : ℝ) + 1))
        (pr ((P.cable fun _ => k).rot x)) := by
  rw [← h.apply_eq, ← h.apply_eq]
  exact h.apply_rot x

/-- The next dart counterclockwise of a dart of the cable is placed within `δ` of the parameter
of the next dart counterclockwise of the code. -/
theorem abs_sub_rot_lt (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr)
    (x : (P.cable fun _ => k).Dart) :
    |pr ((P.cable fun _ => k).rot x) - par (P.rot (P.cableEquiv k x).1)| < δ := by
  have h1 := h.abs_sub_lt ((P.cable fun _ => k).rot x)
  rwa [cableEquiv_rot_fst] at h1

/-- The levels of the parallels of a placement increase with their numbers. -/
theorem level_lt (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr) {i j : Fin k}
    (hij : i < j) : ε * ((i : ℝ) + 1) < ε * ((j : ℝ) + 1) := by
  have h1 : ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) := Nat.cast_lt.2 hij
  exact mul_lt_mul_of_pos_left (by linarith) h.pos

/-- **The placement is unique.**  A crossing of the parallel of a dart `x` of the cable with the
parallel of the next dart counterclockwise, at parameters within `δ` of the parameters of the
darts of the code beside which the two darts run, is the place of `x`. -/
theorem eq_of_apply_eq (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr)
    (x : (P.cable fun _ => k).Dart) {t t' : ℝ} (ht : |t - par (P.cableEquiv k x).1| < δ)
    (ht' : |t' - par (P.rot (P.cableEquiv k x).1)| < δ)
    (he : Dk (P.cableCopy o k x) t = Dk (P.cableCopy o k ((P.cable fun _ => k).rot x)) t') :
    t = pr x ∧ t' = pr ((P.cable fun _ => k).rot x) := by
  rw [h.apply_eq, h.apply_eq] at he
  have hu := h.grid.existsUnique _ _ (h.marking.isDoubleParam_rot (P.cableEquiv k x).1) _ _
    (h.abs_level_le (P.cableCopy o k x))
    (h.abs_level_le (P.cableCopy o k ((P.cable fun _ => k).rot x)))
  have e := hu.unique (y₁ := (t, t')) (y₂ := (pr x, pr ((P.cable fun _ => k).rot x)))
    ⟨ht, ht', he⟩ ⟨h.abs_sub_lt x, h.abs_sub_rot_lt x, h.parallel_eq x⟩
  exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- The two darts of a strand through a crossing of the cable are placed at the same
parameter. -/
theorem pr_opp (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr)
    (x : (P.cable fun _ => k).Dart) : pr ((P.cable fun _ => k).opp x) = pr x := by
  have hro : (P.cable fun _ => k).rot ((P.cable fun _ => k).opp x) =
      (P.cable fun _ => k).opp ((P.cable fun _ => k).rot x) :=
    Prod.ext rfl (add_right_comm x.2 2 1)
  have hro' : P.rot (P.opp (P.cableEquiv k x).1) = P.opp (P.rot (P.cableEquiv k x).1) :=
    Prod.ext rfl (add_right_comm (P.cableEquiv k x).1.2 2 1)
  have h1 := h.abs_sub_lt ((P.cable fun _ => k).opp x)
  rw [cableEquiv_opp_fst, (h.marking.1 _).2] at h1
  have h2 := h.abs_sub_rot_lt ((P.cable fun _ => k).opp x)
  rw [cableEquiv_opp_fst, hro', (h.marking.1 _).2] at h2
  have h3 := h.apply_rot ((P.cable fun _ => k).opp x)
  rw [hro, cableCopy_opp, cableCopy_opp, ← hro] at h3
  exact (h.eq_of_apply_eq x h1 h2 h3).1

/-- A dart of the cable and the next dart counterclockwise are placed at different parameter
points. -/
theorem not_sameParam (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr)
    (x : (P.cable fun _ => k).Dart) :
    ¬ SameParam (P.cableCopy o k x) (P.cableCopy o k ((P.cable fun _ => k).rot x)) (pr x)
      (pr ((P.cable fun _ => k).rot x)) := by
  rintro ⟨-, m, hm⟩
  have hab := h.marking.isDoubleParam_rot (P.cableEquiv k x).1
  have h2 := hab.symm.add_int_mul (D.periodic 0) m
  have hne : par (P.cableEquiv k x).1 ≠ par (P.rot (P.cableEquiv k x).1) + m * (2 * Real.pi) :=
    fun e => hab.2 ⟨m, by linarith⟩
  have h3 := h.grid.separated _ _ _ _ hab h2 hne
  have h4 := abs_lt.1 (h.abs_sub_lt x)
  have h5 := abs_lt.1 (h.abs_sub_rot_lt x)
  have h6 : |par (P.cableEquiv k x).1 -
      (par (P.rot (P.cableEquiv k x).1) + m * (2 * Real.pi))| < 2 * δ := by
    rw [abs_lt]
    constructor <;> linarith
  linarith [h.grid.δ_pos]

/-- The two parameters of a double point of the diagram of the parallels are within `δ` of the
two parameters of a double point of the knot diagram. -/
theorem exists_window (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr) {i j : Fin k}
    {t t' : ℝ} (he : Dk i t = Dk j t') (hne : ¬ SameParam i j t t') :
    ∃ a b, IsDoubleParam (D 0) a b ∧ |t - a| < δ ∧ |t' - b| < δ := by
  rw [h.apply_eq, h.apply_eq] at he
  rcases h.grid.complete _ _ _ _ (h.abs_level_le i) (h.abs_level_le j) he with ⟨hs, hm⟩ | hw
  · exact absurd ⟨h.level_injective hs, hm⟩ hne
  · exact hw

/-- **Every crossing in a window is the place of a dart.**  If the `i`-th parallel, at a parameter
`t` within `δ` of the parameter of the dart `d` of the code, meets the `j`-th parallel, then `t`
is the place of the dart of the cable that runs beside `d` on the `i`-th copy and whose crossing
lies on the `j`-th copy of the transverse strand. -/
theorem exists_dart_of_apply_eq (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr)
    {d : P.Dart} {i j : Fin k} {t t' : ℝ} (ht : |t - par d| < δ) (he : Dk i t = Dk j t')
    (hne : ¬ SameParam i j t t') :
    ∃ y : (P.cable fun _ => k).Dart, (P.cableEquiv k y).1 = d ∧ P.cableCopy o k y = i ∧
      P.cableCopy o k ((P.cable fun _ => k).rot y) = j ∧ pr y = t := by
  obtain ⟨a, b, hab, hta, htb⟩ := h.exists_window he hne
  have hd := h.marking.isDoubleParam_rot d
  have ha : a = par d := by
    by_contra hne'
    have h3 := h.grid.separated _ _ _ _ hab hd hne'
    have h4 := abs_lt.1 hta
    have h5 := abs_lt.1 ht
    have h6 : |a - par d| < 2 * δ := by
      rw [abs_lt]
      constructor <;> linarith
    linarith [h.grid.δ_pos]
  rw [ha] at hab
  obtain ⟨n, hn⟩ := D.exists_eq_add_of_isDoubleParam hd hab
  obtain ⟨y, hy1, hy2, hy3⟩ := P.exists_cableDart o k d i j
  refine ⟨y, hy1, hy2, hy3, ?_⟩
  have ht1 : |t - par (P.cableEquiv k y).1| < δ := by rw [hy1]; exact ht
  have ht2 : |t' - n * (2 * Real.pi) - par (P.rot (P.cableEquiv k y).1)| < δ := by
    have e : t' - n * (2 * Real.pi) - par (P.rot d) = t' - b := by rw [hn]; ring
    rw [hy1, e]
    exact htb
  have he' : Dk (P.cableCopy o k y) t =
      Dk (P.cableCopy o k ((P.cable fun _ => k).rot y)) (t' - n * (2 * Real.pi)) := by
    rw [hy2, hy3, he]
    exact Dk.apply_eq_of_sameParam ⟨rfl, n, by ring⟩
  exact (h.eq_of_apply_eq y ht1 ht2 he').1.symm

/-- **The order of two crossings on a parallel.**  Let two darts of the cable run beside the same
dart of the code on the same copy.  If the transverse strand at the first has the smaller number,
the difference of their parameters has the sign of the determinant of the tangent vectors at the
two parameters of the double point. -/
theorem pr_sub_mul_planeDet_pos (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr)
    {x y : (P.cable fun _ => k).Dart} (hd : (P.cableEquiv k x).1 = (P.cableEquiv k y).1)
    (hl : P.cableCopy o k x = P.cableCopy o k y)
    (hlt : P.cableCopy o k ((P.cable fun _ => k).rot x) <
      P.cableCopy o k ((P.cable fun _ => k).rot y)) :
    0 < (pr x - pr y) * planeDet (deriv (D 0) (par (P.cableEquiv k x).1))
      (deriv (D 0) (par (P.rot (P.cableEquiv k x).1))) := by
  have hy1 := h.abs_sub_lt y
  have hy2 := h.abs_sub_rot_lt y
  have hy3 := h.parallel_eq y
  rw [← hd] at hy1 hy2
  rw [← hl] at hy3
  exact h.grid.monotone _ _ (h.marking.isDoubleParam_rot _) _ _ _ _ _ _ _ (h.abs_level_le _)
    (h.abs_level_le _) (h.abs_level_le _) (h.abs_sub_lt x) (h.abs_sub_rot_lt x) hy1 hy2
    (h.parallel_eq x) hy3 (h.level_lt hlt)

/-- At the two parameters of the double point of a dart of the code and the next dart
counterclockwise the tangent vectors have a nonzero determinant. -/
theorem planeDet_rot_ne_zero (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr) (d : P.Dart) :
    planeDet (deriv (D 0) (par d)) (deriv (D 0) (par (P.rot d))) ≠ 0 := by
  have h1 := (isDoubleParam_iff D _ _).1 (h.marking.isDoubleParam_rot d)
  exact D.planeDet_deriv_ne_zero h1.1 h1.2

/-- **The order of the darts along a parallel, outgoing darts.**  Let two darts of the cable run
beside the same dart of the code, along which the curve leaves the crossing, on the same copy.
The dart with more crossings of the grid between itself and the side of the grid is placed at the
smaller parameter. -/
theorem pr_lt_of_lt (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr)
    {x y : (P.cable fun _ => k).Dart} (hd : (P.cableEquiv k x).1 = (P.cableEquiv k y).1)
    (hl : P.cableCopy o k x = P.cableCopy o k y) (ho : o.out (P.cableEquiv k x).1 = true)
    (hs : (P.cableEquiv k y).2.2 < (P.cableEquiv k x).2.2) : pr x < pr y := by
  have hiff := h.marking.out_eq_rot_iff_zero (P.cableEquiv k x).1
  have hne := h.planeDet_rot_ne_zero (P.cableEquiv k x).1
  have hx := P.cableCopy_rot o k x
  have hy := P.cableCopy_rot o k y
  rw [← hd] at hy
  cases hr : o.out (P.rot (P.cableEquiv k x).1)
  · rw [hr, if_neg Bool.false_ne_true] at hx hy
    have hdet : planeDet (deriv (D 0) (par (P.cableEquiv k x).1))
        (deriv (D 0) (par (P.rot (P.cableEquiv k x).1))) < 0 := by
      rw [ho, hr] at hiff
      exact lt_of_le_of_ne (not_lt.1 fun h0 => Bool.noConfusion (hiff.2 h0)) hne
    have hlt : P.cableCopy o k ((P.cable fun _ => k).rot x) <
        P.cableCopy o k ((P.cable fun _ => k).rot y) := by
      rw [hx, hy]
      exact Fin.rev_lt_rev.2 hs
    have h1 := h.pr_sub_mul_planeDet_pos hd hl hlt
    nlinarith
  · rw [hr, if_pos rfl] at hx hy
    have hdet : 0 < planeDet (deriv (D 0) (par (P.cableEquiv k x).1))
        (deriv (D 0) (par (P.rot (P.cableEquiv k x).1))) := by
      rw [ho, hr] at hiff
      exact hiff.1 rfl
    have hlt : P.cableCopy o k ((P.cable fun _ => k).rot y) <
        P.cableCopy o k ((P.cable fun _ => k).rot x) := by
      rw [hx, hy]
      exact hs
    have h1 := h.pr_sub_mul_planeDet_pos hd.symm hl.symm hlt
    rw [← hd] at h1
    nlinarith

/-- **The order of the darts along a parallel, incoming darts.**  Let two darts of the cable run
beside the same dart of the code, along which the curve arrives at the crossing, on the same
copy.  The dart with more crossings of the grid between itself and the side of the grid is placed
at the larger parameter. -/
theorem pr_lt_of_lt_of_out_eq_false (h : IsCablePlacement P o D comp par z ε₀ δ ε Dk pr)
    {x y : (P.cable fun _ => k).Dart} (hd : (P.cableEquiv k x).1 = (P.cableEquiv k y).1)
    (hl : P.cableCopy o k x = P.cableCopy o k y) (ho : o.out (P.cableEquiv k x).1 = false)
    (hs : (P.cableEquiv k y).2.2 < (P.cableEquiv k x).2.2) : pr y < pr x := by
  have hiff := h.marking.out_eq_rot_iff_zero (P.cableEquiv k x).1
  have hne := h.planeDet_rot_ne_zero (P.cableEquiv k x).1
  have hx := P.cableCopy_rot o k x
  have hy := P.cableCopy_rot o k y
  rw [← hd] at hy
  cases hr : o.out (P.rot (P.cableEquiv k x).1)
  · rw [hr, if_neg Bool.false_ne_true] at hx hy
    have hdet : 0 < planeDet (deriv (D 0) (par (P.cableEquiv k x).1))
        (deriv (D 0) (par (P.rot (P.cableEquiv k x).1))) := by
      rw [ho, hr] at hiff
      exact hiff.1 rfl
    have hlt : P.cableCopy o k ((P.cable fun _ => k).rot x) <
        P.cableCopy o k ((P.cable fun _ => k).rot y) := by
      rw [hx, hy]
      exact Fin.rev_lt_rev.2 hs
    have h1 := h.pr_sub_mul_planeDet_pos hd hl hlt
    nlinarith
  · rw [hr, if_pos rfl] at hx hy
    have hdet : planeDet (deriv (D 0) (par (P.cableEquiv k x).1))
        (deriv (D 0) (par (P.rot (P.cableEquiv k x).1))) < 0 := by
      rw [ho, hr] at hiff
      exact lt_of_le_of_ne (not_lt.1 fun h0 => Bool.noConfusion (hiff.2 h0)) hne
    have hlt : P.cableCopy o k ((P.cable fun _ => k).rot y) <
        P.cableCopy o k ((P.cable fun _ => k).rot x) := by
      rw [hx, hy]
      exact hs
    have h1 := h.pr_sub_mul_planeDet_pos hd.symm hl.symm hlt
    rw [← hd] at h1
    nlinarith

end IsCablePlacement

end PD

end Diagram
