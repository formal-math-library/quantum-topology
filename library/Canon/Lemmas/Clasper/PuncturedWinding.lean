/-
The winding around the puncture of the result of the clasp around the puncture.
-/
import Canon.Lemmas.Clasper.ArcWinding
import Canon.Lemmas.Clasper.PuncturedClasp

/-!
# The winding after the clasp around a puncture

Surgery on `Clasper.puncturedLeafEdge` changes the angle by which the strand of the punctured
plane winds, with respect to the direction from the puncture.  So the move is not one of those
that keep the winding, as the moves along tree claspers without leaves do.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The direction from the puncture of a point of the thickened punctured plane. -/
def puncturedDir (p : puncturedPlane × unitInterval) : Circle := Jordan.dir (p.1 : ℂ)

/-- The direction from the puncture is continuous. -/
theorem continuous_puncturedDir : Continuous puncturedDir :=
  Jordan.continuousOn_dir.comp_continuous (continuous_subtype_val.comp continuous_fst)
    fun p => p.1.2

/-- The result of surgery on the clasper around the puncture winds by another angle than the
vertical arc. -/
theorem exists_isSurgery_puncturedStrand_not_sameAngle :
    ∃ γ' : StringLink 𝓘(ℝ, ℂ) (fun _ : Fin 1 => puncturedBase),
      puncturedStrand.IsSurgery puncturedLeafEdge γ' ∧
        ¬ SameAngle puncturedDir (puncturedStrand.arc 0) (γ'.arc 0) := by
  obtain ⟨γ', hs, harc, -⟩ := Link.exists_isSurgery_of_isSurgeryMap (γ := puncturedStrand)
    isSurgeryMap_puncturedLeafEdge
  refine ⟨γ', hs, fun h => ?_⟩
  obtain ⟨θ, hθc, hθ, hθ1⟩ := exists_angle_claspStrand
  let g : ℝ → ℝ := fun s => Real.tan (Real.pi * (max (1 / 4) (min (3 / 4) s) - 1 / 2))
  have hg : Continuous g := by
    refine Real.continuousOn_tan_Ioo.comp_continuous (by fun_prop) fun s => ?_
    have h1 : (1 : ℝ) / 4 ≤ max (1 / 4) (min (3 / 4) s) := le_max_left _ _
    have h2 : max (1 / 4) (min (3 / 4) s) ≤ (3 : ℝ) / 4 :=
      max_le (by norm_num) (min_le_left _ _)
    constructor <;> nlinarith [Real.pi_pos]
  have key := h (fun _ => 0) (fun s => θ (g s)) continuous_const (hθc.comp hg)
    (fun s => by
      unfold puncturedDir
      rw [puncturedStrand_arc, Circle.exp_zero]
      have h1 : ((puncturedBase : puncturedPlane) : ℂ) = ((26 / 5 : ℝ) : ℂ) := by
        show (26 / 5 : ℂ) = _
        push_cast
        rfl
      rw [h1]
      exact dir_ofReal_of_pos (by norm_num))
    (fun s => by
      unfold puncturedDir
      rw [harc, puncturedStrand_arc, coe_puncturedSurgery_fst, hθ])
  have e1 : g 1 = 1 := by
    show Real.tan _ = 1
    rw [min_eq_left (by norm_num), max_eq_right (by norm_num),
      show Real.pi * ((3 : ℝ) / 4 - 1 / 2) = Real.pi / 4 by ring, Real.tan_pi_div_four]
  have e0 : g 0 = -1 := by
    show Real.tan _ = -1
    rw [min_eq_right (by norm_num), max_eq_left (by norm_num),
      show Real.pi * ((1 : ℝ) / 4 - 1 / 2) = -(Real.pi / 4) by ring, Real.tan_neg,
      Real.tan_pi_div_four]
  simp only [e1, e0] at key
  linarith [Real.pi_pos]

end Clasper
