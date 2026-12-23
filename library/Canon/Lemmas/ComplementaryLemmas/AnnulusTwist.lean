import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# A push and a full twist of the annulus

The annulus is the product of a circle with an interval. The push moves points near an arc of the
outer boundary circle only. The full twist moves a whole circle, which lies in no embedded square.

## Main definitions

* `ComplementaryLemmas.Annulus.push`: the push of an arc of the outer circle into the annulus.
* `ComplementaryLemmas.Annulus.twist`: the full twist.

## Main statements

* `ComplementaryLemmas.Annulus.not_subset_range`: no embedded square contains the middle circle.
-/

noncomputable section

open Set unitInterval

namespace ComplementaryLemmas.Annulus

/-- An arc of the outer boundary circle of the annulus: an eighth of a turn on both sides of `0`. -/
def outerArc : C(I, UnitAddCircle × I) :=
  ⟨fun t => ((((t : ℝ) - 1 / 2) / 4 : ℝ), 1),
    ((AddCircle.continuous_mk' 1).comp (by fun_prop)).prodMk continuous_const⟩

/-- The quarter turn on both sides of `0`, as an image of the square. -/
def sector : C(I × I, UnitAddCircle × I) :=
  ⟨fun p => ((((p.1 : ℝ) - 1 / 2) / 2 : ℝ), p.2),
    ((AddCircle.continuous_mk' 1).comp (by fun_prop)).prodMk continuous_snd⟩

theorem injective_sector : Function.Injective sector := fun p q h => by
  have h1 : ((((p.1 : ℝ) - 1 / 2) / 2 : ℝ) : UnitAddCircle) = (((q.1 : ℝ) - 1 / 2) / 2 : ℝ) :=
    congrArg Prod.fst h
  have hm : ∀ a : I, ((a : ℝ) - 1 / 2) / 2 ∈ Ico (-1 / 4 : ℝ) (-1 / 4 + 1) := fun a =>
    ⟨by linarith [a.2.1], by linarith [a.2.2]⟩
  have h2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hm p.1) (hm q.1)).1 h1
  exact Prod.ext (Subtype.ext (by linarith)) (congrArg (fun x : UnitAddCircle × I => x.2) h)

theorem mem_range_sector {x : UnitAddCircle × I} (h : ‖x.1‖ ≤ 1 / 4) : x ∈ range sector := by
  obtain ⟨z, s⟩ := x
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
  have h' : |r - round r| ≤ 1 / 4 := by
    have hr := AddCircle.norm_eq 1 (x := r)
    rw [inv_one, one_mul, mul_one] at hr
    exact hr ▸ h
  obtain ⟨h1, h2⟩ := abs_le.1 h'
  refine ⟨(⟨2 * (r - round r) + 1 / 2, by linarith, by linarith⟩, s), Prod.ext ?_ rfl⟩
  show (((2 * (r - round r) + 1 / 2 - 1 / 2) / 2 : ℝ) : UnitAddCircle) = (r : UnitAddCircle)
  rw [show (2 * (r - round r) + 1 / 2 - 1 / 2) / 2 = r - round r from by ring, AddCircle.coe_sub,
    (AddCircle.coe_eq_zero_iff 1 (x := (round r : ℝ))).2 ⟨round r, by simp⟩, sub_zero]

theorem norm_outerArc_lt (t : I) : ‖(outerArc t).1‖ < 1 / 4 := by
  have h : |((t : ℝ) - 1 / 2) / 4| ≤ 1 / 8 := abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  have h' := (AddCircle.norm_coe_eq_abs_iff 1 (x := ((t : ℝ) - 1 / 2) / 4) one_ne_zero).2
    (h.trans (by norm_num))
  exact (h'.trans_le h).trans_lt (by norm_num)

/-- How far the push moves a point of the outer circle: most at `0`, and not at all beyond a quarter
of a turn. -/
def depth (z : UnitAddCircle) : ℝ := max 0 (1 / 4 - ‖z‖)

theorem depth_mem (z : UnitAddCircle) : 0 ≤ depth z ∧ depth z ≤ 1 / 4 :=
  ⟨le_max_left _ _, max_le (by norm_num) (by linarith [norm_nonneg z])⟩

theorem push_mem (x : UnitAddCircle × I) : (1 - depth x.1) * x.2 ∈ I := by
  have h := depth_mem x.1
  have h1 := mul_nonneg h.1 x.2.2.1
  have h2 := mul_le_mul_of_nonneg_right h.2 x.2.2.1
  constructor <;> linarith [x.2.2.1, x.2.2.2]

/-- The push of the outer circle of the annulus into the annulus, near `0`. -/
def push : C(UnitAddCircle × I, UnitAddCircle × I) :=
  ⟨fun x => (x.1, ⟨(1 - depth x.1) * x.2, push_mem x⟩),
    continuous_fst.prodMk (Continuous.subtype_mk (by unfold depth; fun_prop) push_mem)⟩

/-- The full twist of the annulus: it fixes both boundary circles and turns the circle at the
distance `s` from the inner one by `s` full turns. -/
def twist : C(UnitAddCircle × I, UnitAddCircle × I) :=
  ⟨fun x => (x.1 + ((x.2 : ℝ) : UnitAddCircle), x.2),
    (continuous_fst.add ((AddCircle.continuous_mk' 1).comp (by fun_prop))).prodMk continuous_snd⟩

/-- The circle has no continuous choice of an angle. -/
theorem not_exists_angle : ¬∃ h : C(UnitAddCircle, ℝ), ∀ z, ((h z : ℝ) : UnitAddCircle) = z := by
  rintro ⟨h, hh⟩
  have key : (fun x : ℝ => h (x : UnitAddCircle)) = fun x => x + h 0 :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
      (h.continuous.comp (AddCircle.continuous_mk' 1)) (by fun_prop)
      (funext fun x => by
        show ((h (x : UnitAddCircle) : ℝ) : UnitAddCircle) = ((x + h 0 : ℝ) : UnitAddCircle)
        rw [hh, AddCircle.coe_add, hh, add_zero]) 0 (by simp)
  have h1 := congrFun key 1
  simp only [AddCircle.coe_period] at h1
  linarith

/-- No embedded square of the annulus contains the circle half way between the boundary circles. -/
theorem not_subset_range {D : C(I × I, UnitAddCircle × I)} (hD : Function.Injective D) :
    ¬∀ z, (z, (⟨1 / 2, by norm_num, by norm_num⟩ : I)) ∈ range D := by
  intro hr
  choose φ hφ using hr
  have hφc : Continuous φ := by
    rw [(D.continuous.isClosedEmbedding hD).isEmbedding.continuous_iff]
    exact (continuous_id.prodMk continuous_const).congr fun z => (hφ z).symm
  let f : C(ℝ × ℝ, UnitAddCircle) :=
    ⟨fun p => (D (projIcc 0 1 zero_le_one p.1, projIcc 0 1 zero_le_one p.2)).1, by fun_prop⟩
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (f 0)
  obtain ⟨G, ⟨-, hG⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts f 0 r hr
  refine not_exists_angle ⟨⟨fun z => G ((φ z).1, (φ z).2), by fun_prop⟩, fun z => ?_⟩
  refine (congrFun hG ((φ z).1, (φ z).2)).trans ?_
  show (D (projIcc 0 1 zero_le_one ((φ z).1 : ℝ), projIcc 0 1 zero_le_one ((φ z).2 : ℝ))).1 = z
  rw [projIcc_val, projIcc_val]
  exact congrArg Prod.fst (hφ z)

end ComplementaryLemmas.Annulus

end
