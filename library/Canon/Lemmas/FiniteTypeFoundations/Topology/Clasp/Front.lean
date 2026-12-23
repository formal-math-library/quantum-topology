/-
Paths in front of a row of clasps.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Charts

/-!
# The front of a row of clasps

The clasps stay behind the plane `y = -1/2` and, near the faces, behind the plane `y = -1/12`:
paths in front of them with the same ends are homotopic in the exterior.

## Main results

* `FiniteTypeFoundations.Clasp.mk_eq_of_inFront`.
-/

open Set Topology Real
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

namespace Clasp

variable {g : ℕ}

/-- How far back the front reaches at a height. -/
def frontLimit (z : ℝ) : ℝ :=
  -(1 / 2) + 5 / 12 * max 0 (min 1 ((5 * |z| - 3) / 2))

theorem frontLimit_le (z : ℝ) : frontLimit z ≤ -(1 / 12) := by
  have : max 0 (min 1 ((5 * |z| - 3) / 2)) ≤ (1 : ℝ) := max_le zero_le_one (min_le_left _ _)
  rw [frontLimit]; linarith

theorem frontLimit_of_one_le {z : ℝ} (h : 1 ≤ |z|) : frontLimit z = -(1 / 12) := by
  rw [frontLimit, min_eq_left (by linarith), max_eq_right zero_le_one]; norm_num

theorem neg_half_le_frontLimit (z : ℝ) : -(1 / 2) ≤ frontLimit z := by
  rw [frontLimit]
  linarith [le_max_left (0 : ℝ) (min 1 ((5 * |z| - 3) / 2))]

theorem frontLimit_of_le {z : ℝ} (h : |z| ≤ 3 / 5) : frontLimit z = -(1 / 2) := by
  rw [frontLimit, max_eq_left ((min_le_right _ _).trans (by linarith))]; norm_num

/-- A point of space in front of the clasps. -/
def IsFront (q : Space) : Prop :=
  q 1 ≤ frontLimit (q 2)

/-- The cube in front of the clasps is in the exterior. -/
theorem inExterior_of_isFront {q : Space} (hq : q ∈ standardCube) (hf : IsFront q) :
    InExterior g q := by
  refine ⟨hq, fun top ht => ?_⟩
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 ht
  rw [mem_ball_zero_iff] at hw
  set a : ArcIndex g g := faceArc top i with ha
  set T := hookParam t with hT
  have e2 : claspTube a (t, w) 2 = faceSign a * hookHeight T (hookSize T w) := by
    simp [claspTube, handlePoint, hT]
  have e1 : claspTube a (t, w) 1 = faceSign a * (hookSize T w * hookSide T) *
      sin (Clasp.angle a T) - discScale T * w.re / 12 * cos (Clasp.angle a T) := by
    simp [claspTube, handlePoint, hT]
  have hy := abs_le.1 (abs_claspTube_le a t (hw.le.trans one_le_two)).2
  unfold IsFront at hf
  rcases le_or_gt |claspTube a (t, w) 2| (3 / 5) with h | h
  · rw [frontLimit_of_le h] at hf
    linarith
  rw [e2, abs_mul, abs_faceSign, one_mul] at h
  have hR : 1 ≤ hookRise T := by
    by_contra hc
    rw [not_le] at hc
    have := hookHeight_mem (hookSize_mem_of_le (hc.le.trans one_le_two)
      (hw.le.trans one_le_two)) hc
    exact h.not_ge (abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩)
  rw [hookHeight_of_one_le hR, abs_of_pos (by linarith)] at h
  have ho : outward T = 1 := outward_of_ge (by linarith)
  rw [Clasp.angle, discScale, ho, sub_self, mul_zero, sin_zero, cos_zero] at e1
  norm_num at e1
  have hre := abs_le.1 (Complex.abs_re_le_norm w)
  have := hf.trans (frontLimit_le _)
  linarith

/-- A point of space pushed in front of the clasps. -/
def frontPoint (q : Space) : Space :=
  !₂[max (-1) (min 1 (q 0)), max (-1) (min (q 1) (frontLimit (max (-1) (min 1 (q 2))))),
    max (-1) (min 1 (q 2))]

theorem continuous_frontPoint : Continuous frontPoint := by
  unfold frontPoint frontLimit; fun_prop

theorem frontPoint_spec (q : Space) :
    frontPoint q ∈ standardCube ∧ IsFront (frontPoint q) := by
  have key : ∀ x : ℝ, |max (-1) (min 1 x)| ≤ 1 := fun x =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  set z := max (-1) (min 1 (q 2)) with hz
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · show |frontPoint q 0| ≤ 1
    simp only [frontPoint, Matrix.cons_val_zero]
    exact key _
  · show |frontPoint q 1| ≤ 1
    simp only [frontPoint, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact abs_le.2 ⟨le_max_left _ _, max_le (by norm_num)
      ((min_le_right _ _).trans (by linarith [frontLimit_le z]))⟩
  · show |frontPoint q 2| ≤ 1
    simp only [frontPoint, Matrix.cons_val]
    exact key _
  · show frontPoint q 1 ≤ frontLimit (frontPoint q 2)
    simp only [frontPoint, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    exact max_le (by linarith [neg_half_le_frontLimit z]) (min_le_right _ _)

theorem frontPoint_eq_self {q : Space} (hq : q ∈ standardCube) (hf : IsFront q) :
    frontPoint q = q := by
  obtain ⟨h0, h1, h2⟩ := hq
  rw [abs_le] at h0 h1 h2
  rw [eq_iff_coord]
  simp only [frontPoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have e : max (-1) (min 1 (q 2)) = q 2 := by rw [min_eq_right h2.2, max_eq_right h2.1]
  rw [e, min_eq_right h0.2, max_eq_right h0.1, min_eq_left hf, max_eq_right h1.1]
  exact ⟨rfl, rfl, rfl⟩

/-- The chart of the front. -/
def frontChart (g : ℕ) : C(Space, (claspBottomTop g).exterior) :=
  extMap frontPoint continuous_frontPoint fun q =>
    inExterior_of_isFront (frontPoint_spec q).1 (frontPoint_spec q).2

/-- A path of the exterior in front of the clasps. -/
def InFront {x y : (claspBottomTop g).exterior} (γ : Path x y) : Prop :=
  ∀ t, IsFront (spacePoint (γ t : (claspBottomTop g).carrier))

theorem InFront.trans {x y z : (claspBottomTop g).exterior} {γ : Path x y} {γ' : Path y z}
    (h : InFront γ) (h' : InFront γ') : InFront (γ.trans γ') := fun t => by
  rw [Path.trans_apply]
  split_ifs
  · exact h _
  · exact h' _

theorem InFront.symm {x y : (claspBottomTop g).exterior} {γ : Path x y} (h : InFront γ) :
    InFront γ.symm :=
  fun _ => h _

/-- **Paths in front of the clasps** with the same ends are homotopic in the exterior. -/
theorem mk_eq_of_inFront {x y : (claspBottomTop g).exterior} {γ γ' : Path x y} (h : InFront γ)
    (h' : InFront γ') : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk γ' := by
  have key : ∀ δ : Path x y, InFront δ → ∀ t,
      δ t = frontChart g (spacePoint (δ t : (claspBottomTop g).carrier)) := fun δ hδ t => by
    show δ t = extPoint g (frontPoint _)
    rw [frontPoint_eq_self (spacePoint_mem _) (hδ t)]
    exact eq_extPoint _
  let lift : ∀ δ : Path x y, Path (spacePoint (x : (claspBottomTop g).carrier))
      (spacePoint (y : (claspBottomTop g).carrier)) := fun δ =>
    ⟨⟨fun t => spacePoint (δ t : (claspBottomTop g).carrier),
      continuous_spacePoint.comp (continuous_subtype_val.comp δ.continuous)⟩,
      by simp, by simp⟩
  exact Path.Homotopic.Quotient.eq.2
    (homotopic_of_lifts (frontChart g) (lift γ) (lift γ') (key γ h) (key γ' h'))

end Clasp

end FiniteTypeFoundations

end
