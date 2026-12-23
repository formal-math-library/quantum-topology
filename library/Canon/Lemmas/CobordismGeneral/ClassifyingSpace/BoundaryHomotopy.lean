import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Real

/-!
# Cubes whose boundary can be moved to a point

Let `D` be a self-map of a space `B` that is homotopic to the constant map at `b`. A family of
cubes in `B` whose boundaries are fixed by `D` gives a family of `n`-loops at `b`: each cube is
shrunk to the middle of the unit cube and the homotopy is carried out on the shell around it.

## Main results

* `CobordismGeneral.exists_genLoop_of_fixed_boundary`
-/

open Set Topology
open scoped unitInterval Topology.Homotopy

namespace CobordismGeneral

variable {n : ℕ}

/-- The position of a point of the cube relative to the centre, from `-1` to `1`. -/
def centred (t : Fin n → I) : Fin n → ℝ := fun i => 2 * (t i : ℝ) - 1

/-- A coordinate of the centred position is at most one in absolute value. -/
theorem norm_centred_le (t : Fin n → I) : ‖centred t‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_le.2
    ⟨by linarith [(t i).2.1, show centred t i = 2 * (t i : ℝ) - 1 from rfl],
      by linarith [(t i).2.2, show centred t i = 2 * (t i : ℝ) - 1 from rfl]⟩

/-- The centred position of a boundary point has norm one. -/
theorem norm_centred_of_mem_boundary {t : Fin n → I} (ht : t ∈ Cube.boundary (Fin n)) :
    ‖centred t‖ = 1 := by
  obtain ⟨i, hi⟩ := ht
  refine le_antisymm (norm_centred_le t) (le_trans ?_ (norm_le_pi_norm (centred t) i))
  rcases hi with hi | hi <;> simp [centred, hi]
  all_goals norm_num

/-- The point of the cube from which a point is carried: the middle is stretched onto the cube
and the shell is projected onto the boundary. -/
noncomputable def stretch (t : Fin n → I) : Fin n → I :=
  fun i => projIcc 0 1 zero_le_one ((centred t i / max ‖centred t‖ (1 / 2) + 1) / 2)

/-- The stretch is continuous. -/
theorem continuous_stretch : Continuous (stretch (n := n)) := by
  have hc : Continuous (centred (n := n)) := continuous_pi fun i =>
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub continuous_const
  refine continuous_pi fun i => continuous_projIcc.comp ((((continuous_apply i).comp hc).div
    (hc.norm.max continuous_const) fun t => ?_).add continuous_const |>.div_const 2)
  exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)).ne'

/-- A point of the shell is projected onto the boundary. -/
theorem stretch_mem_boundary {t : Fin n → I} (ht : 1 / 2 ≤ ‖centred t‖) :
    stretch t ∈ Cube.boundary (Fin n) := by
  have hpos : 0 < ‖centred t‖ := lt_of_lt_of_le (by norm_num) ht
  obtain ⟨i, hi⟩ : ∃ i, ‖centred t‖ ≤ |centred t i| := by
    by_contra h
    push Not at h
    exact lt_irrefl _ ((pi_norm_lt_iff hpos).2 fun i => h i)
  have hi' : |centred t i| = ‖centred t‖ :=
    le_antisymm (norm_le_pi_norm (centred t) i) hi
  have hs : stretch t i =
      projIcc 0 1 zero_le_one ((centred t i / ‖centred t‖ + 1) / 2) := by
    simp only [stretch, max_eq_left ht]
  refine ⟨i, ?_⟩
  rcases eq_or_eq_neg_of_abs_eq hi' with h | h
  · refine Or.inr (hs.trans ?_)
    rw [h, div_self hpos.ne', show ((1 : ℝ) + 1) / 2 = 1 by norm_num, projIcc_right]
    rfl
  · refine Or.inl (hs.trans ?_)
    rw [h, neg_div, div_self hpos.ne', show (-(1 : ℝ) + 1) / 2 = 0 by norm_num, projIcc_left]
    rfl

/-- The middle half of the cube is stretched affinely. -/
theorem stretch_of_norm_le {t : Fin n → I} (ht : ‖centred t‖ ≤ 1 / 2) (i : Fin n) :
    stretch t i = projIcc 0 1 zero_le_one (2 * (t i : ℝ) - 1 / 2) := by
  simp only [stretch, max_eq_right ht, centred]
  congr 1
  ring

/-- A family of cubes with boundaries fixed by a self-map homotopic to the constant map at `b`
gives a family of `n`-loops at `b` that carries the family in the middle half of the cube. -/
theorem exists_genLoop_of_fixed_boundary {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
    {b : B} (f : C(P × (Fin n → I), B)) {D : C(B, B)}
    (hD : D.Homotopic (ContinuousMap.const B b))
    (hf : ∀ p, ∀ t ∈ Cube.boundary (Fin n), D (f (p, t)) = f (p, t)) :
    ∃ Φ : C(P, Ω^ (Fin n) B b), ∀ p t, (∀ i, |2 * (t i : ℝ) - 1| ≤ 1 / 2) →
      (Φ p).1 t = f (p, fun i => projIcc 0 1 zero_le_one (2 * (t i : ℝ) - 1 / 2)) := by
  obtain ⟨H⟩ := hD
  let r : P × (Fin n → I) → ℝ := fun x => ‖centred x.2‖
  have hr : Continuous r := (continuous_pi fun i => (continuous_const.mul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub
      continuous_const).norm
  let inner : P × (Fin n → I) → B := fun x => f (x.1, stretch x.2)
  have hinner : Continuous inner :=
    f.continuous.comp (continuous_fst.prodMk (continuous_stretch.comp continuous_snd))
  let F : P × (Fin n → I) → B := fun x =>
    if r x ≤ 1 / 2 then inner x
    else H (projIcc 0 1 zero_le_one (2 * r x - 1), inner x)
  have hF : Continuous F := by
    refine continuous_if_le hr continuous_const hinner.continuousOn ?_ fun x hx => ?_
    · exact (H.continuous.comp ((continuous_projIcc.comp ((continuous_const.mul hr).sub
        continuous_const)).prodMk hinner)).continuousOn
    · rw [hx, show (2 * (1 / 2 : ℝ) - 1) = 0 by norm_num, projIcc_left]
      exact ((H.apply_zero _).trans (hf x.1 _ (stretch_mem_boundary hx.ge))).symm
  have hb : ∀ p, ∀ t ∈ Cube.boundary (Fin n), F (p, t) = b := fun p t ht => by
    have h1 : r (p, t) = 1 := norm_centred_of_mem_boundary ht
    simp only [F, h1]
    norm_num
  refine ⟨⟨fun p => ⟨⟨fun t => F (p, t), hF.comp (continuous_const.prodMk continuous_id)⟩, hb p⟩,
    (ContinuousMap.curry ⟨F, hF⟩).continuous.subtype_mk _⟩, fun p t ht => ?_⟩
  have h : ‖centred t‖ ≤ 1 / 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 ht
  show F (p, t) = _
  simp only [F, r, inner, if_pos h]
  exact congrArg (fun q => f (p, q)) (funext fun i => stretch_of_norm_le h i)

end CobordismGeneral
