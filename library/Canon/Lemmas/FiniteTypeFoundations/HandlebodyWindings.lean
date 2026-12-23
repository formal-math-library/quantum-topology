/-
The winding along a handle extends over the handlebody.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Windings
import Canon.Lemmas.FiniteTypeFoundations.StandardHandlebody

/-!
# Windings along the handles on the Lagrangian

The angle along a handle extends over the handlebody, so its winding vanishes on the classes
which die there.

## Main results

* `FiniteTypeFoundations.Windings.winding_alongMap_eq_zero`.
-/

noncomputable section

namespace FiniteTypeFoundations.Windings

open Set Topology AlgebraicTopology CategoryTheory TopManifold HandleTwist
open scoped unitInterval

variable {g : ℕ}

/-- The angle along handle `i` extends over the handlebody. -/
theorem exists_extension_alongMap (i : Fin g) :
    ∃ G : C(standardHandlebody g, Circle), G.comp (handlebodyInclusion g) = alongMap i := by
  classical
  let A : Set (standardHandlebody g) :=
    {x | 0 ≤ (x : Space) 2 ∧ coreDistSq g i x ≤ (1 / 12) ^ 2}
  let B : Set (standardHandlebody g) := {x | (x : Space) 2 ≤ 0} ∪
    ⋃ (j : Fin g) (_ : j ≠ i), {x | coreDistSq g j x ≤ (1 / 12) ^ 2}
  have hz : Continuous fun x : standardHandlebody g => (x : Space) 2 :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val
  have hd : ∀ j, Continuous fun x : standardHandlebody g => coreDistSq g j x :=
    fun j => (continuous_coreDistSq j).comp continuous_subtype_val
  have hA : IsClosed A := (isClosed_le continuous_const hz).and (isClosed_le (hd i) continuous_const)
  have hB : IsClosed B := (isClosed_le hz continuous_const).union
    (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
      isClosed_le (hd j) continuous_const)
  have hcov : A ∪ B = univ := eq_univ_of_forall fun x => by
    rcases x.2.2.2 with h | ⟨h, j, hj⟩
    · exact Or.inr (Or.inl h.2)
    · rcases eq_or_ne j i with rfl | hji
      · exact Or.inl ⟨h, hj⟩
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩))
  let F : standardHandlebody g → Circle := fun x =>
    if 0 ≤ (x : Space) 2 ∧ coreDistSq g i x ≤ (1 / 12) ^ 2 then Circle.exp (angle i x) else 1
  have hone : ∀ x ∈ B, F x = 1 := fun x hx => by
    simp only [F]
    split_ifs with h
    · rcases hx with hx | hx
      · have hr : radius i (x : Space) = |handleCoord g i x| := by
          rw [radius, le_antisymm (show (x : Space) 2 ≤ 0 from hx) h.1, zero_pow two_ne_zero,
            add_zero, Real.sqrt_sq_eq_abs]
        have hpos : 0 < radius i (x : Space) :=
          lt_of_lt_of_le (by norm_num) (bounds_of_coreDistSq_le h.2).1
        rw [hr] at hpos
        rw [angle, hr]
        rcases le_total 0 (handleCoord g i x) with h0 | h0
        · rw [abs_of_nonneg h0] at hpos ⊢
          rw [div_self hpos.ne', show Real.pi * (1 + 1) = 2 * Real.pi by ring, Circle.exp_two_pi]
        · rw [abs_of_nonpos h0] at hpos ⊢
          rw [div_neg, div_self (by linarith), add_neg_cancel, mul_zero, Circle.exp_zero]
      · obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hx
        refine absurd hj (not_le.2 (lt_coreDistSq_of_ne hji ?_))
        linarith [abs_handleCoord_le_of_coreDistSq_le h.2]
    · rfl
  have hF : Continuous F := by
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_const.congr hone) hA hB
    refine ContinuousOn.congr (f := fun x : standardHandlebody g => Circle.exp (angle i x)) ?_
      fun x hx => if_pos hx
    refine Circle.exp.continuous.comp_continuousOn ?_
    refine continuousOn_const.mul (continuousOn_const.add (ContinuousOn.div ?_ ?_ ?_))
    · exact ((continuous_handleCoord i).comp continuous_subtype_val).continuousOn
    · exact ((((continuous_handleCoord i).comp continuous_subtype_val).pow 2).add
        (hz.pow 2)).sqrt.continuousOn
    · exact fun x hx => (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 6)
        (bounds_of_coreDistSq_le hx.2).1).ne'
  refine ⟨⟨F, hF⟩, ContinuousMap.ext fun x => ?_⟩
  show F (handlebodyInclusion g x) =
    if coreDistSq g i x = (1 / 12) ^ 2 then Circle.exp (angle i x) else 1
  by_cases h : coreDistSq g i x = (1 / 12) ^ 2
  · rw [if_pos h]
    exact if_pos ⟨x.2.2.2.1, h.le⟩
  · rw [if_neg h]
    refine if_neg fun hc => ?_
    rcases x.2.2.2.2 with ⟨-, hall⟩ | ⟨j, hj⟩
    · exact h (le_antisymm hc.2 (hall i))
    · rcases eq_or_ne j i with rfl | hji
      · exact h hj
      · have hX : |handleCoord g i x| ≤ 1 / 3 := abs_handleCoord_le_of_coreDistSq_le hc.2
        exact absurd hj (lt_coreDistSq_of_ne (q := (x : Space)) hji (by linarith)).ne'

/-- The winding along a handle vanishes on the classes which die in the handlebody. -/
theorem winding_alongMap_eq_zero (i : Fin g) {x : firstHomology (standardSurface g)}
    (hx : x ∈ surfaceLagrangian g) : winding (alongMap i) x = 0 := by
  obtain ⟨G, hG⟩ := exists_extension_alongMap i
  have hx0 : firstHomologyMap (handlebodyInclusion g) x = 0 := hx
  have e : firstHomologyMap (alongMap i) x =
      firstHomologyMap G (firstHomologyMap (handlebodyInclusion g) x) :=
    hG ▸ congrArg (fun m => m.hom x) ((singularHomologyB ℤ 1).map_comp
      (TopCat.ofHom (handlebodyInclusion g)) (TopCat.ofHom G))
  show (Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ)))
    (firstHomologyMap (alongMap i) x) = 0
  rw [e, hx0, map_zero]
  exact map_zero _

end FiniteTypeFoundations.Windings

end
