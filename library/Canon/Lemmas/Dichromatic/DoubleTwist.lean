import Canon.Lemmas.DrinfeldCenter.TwistKink
import Canon.Lemmas.TensorCat.MignardSchauenburg.CenterTraces
import Canon.QuantumInvariant.Dichromatic.DoubleTwist

/-!
# The twist of the centre of graded vector spaces

An object of the Drinfeld centre of `Vec_G^ω` is a graded vector space with a half-braiding.  The
half-braiding with the line of degree `g` is the action of `g`, up to the scalars of `ω`.  The twist
acts on the vectors of degree `g` as `g` does.

## Main results

* `TensorCat.VecG.centerMat_centerTwist`: the twist of the centre of `Vec_G^ω`.
* `Dichromatic.centerMat_doubleTwist`: the twist of the centre of `Vec_G`.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat.VecG

section Trace

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}

/-- A partial trace of graded vector spaces is the trace of the matrix over the second factor. -/
theorem mat_rightPartialTrace {V W X : VecG k ω} (h : V ⊗ X ⟶ W ⊗ X) (v : V.ι) (w : W.ι) :
    mat ((ρ_ V).inv ≫ V ◁ η_ X (Xᘁ : VecG k ω) ≫ (α_ V X (Xᘁ : VecG k ω)).inv ≫
      h ▷ (Xᘁ : VecG k ω) ≫ (α_ W X (Xᘁ : VecG k ω)).hom ≫ W ◁ pivotalEv X ≫ (ρ_ W).hom) v w =
        ∑ x : X.ι, mat h (v, x) (w, x) := by
  have h₁ (a : W.ι) (b c : X.ι) : mat (W ◁ pivotalEv X ≫ (ρ_ W).hom) (a, b, c) w =
      if a = w ∧ b = c then (ω.1 (W.deg w) 1 1 : k) else 0 := by
    rw [mat_comp_rightUnitor_hom, mat_whiskerLeft]
    simp only [mat_pivotalEv, ite_and, ite_mul, one_mul, zero_mul]
  have h₂ (x x' : X.ι) : mat (h ▷ (Xᘁ : VecG k ω) ≫ (α_ W X (Xᘁ : VecG k ω)).hom ≫
      W ◁ pivotalEv X ≫ (ρ_ W).hom) ((v, x), x') w = mat h (v, x) (w, x') *
        (ω.1 (W.deg w) (X.deg x') (X.deg x')⁻¹ * ω.1 (W.deg w) 1 1 : k) := by
    rw [mat_whiskerRight_comp]
    refine (Fintype.sum_eq_single (w, x') fun q hq => ?_).trans ?_
    · rw [mat_associator_hom_comp, h₁, if_neg fun e => hq (Prod.ext e.1 e.2), mul_zero, mul_zero]
    · rw [mat_associator_hom_comp, h₁, if_pos ⟨rfl, rfl⟩]
      rfl
  rw [mat_rightUnitor_inv_comp, mat_whiskerLeft_comp]
  simp only [mat_rightCoev, mat_associator_inv_comp, h₂, Finset.mul_sum]
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun x _ =>
    (Fintype.sum_eq_single x fun x' hx => ?_).trans ?_)
  · rw [if_neg (Ne.symm hx), zero_mul, mul_zero]
  · rw [if_pos rfl, one_mul]
    by_cases hd : V.deg v = W.deg w
    · have (a b : kˣ) (m : k) : ((a⁻¹ : kˣ) : k) * (((b⁻¹ : kˣ) : k) * (m * (b * a))) = m := by
        rw [mul_left_comm _ m, mul_left_comm _ m, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
      exact hd ▸ this _ _ _
    · rw [mat_eq_zero h (i := (v, x)) (j := (w, x)) fun e => hd (mul_right_cancel e)]
      simp

end Trace

/-- **The twist of the centre of `Vec_G^ω`.**  On the vectors of degree `g` it is the half-braiding
with the line of degree `g`. -/
theorem centerMat_centerTwist {k : Type u} [Field k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}
    (X : DrinfeldCenter (VecG k ω)) (i j : centerι X) :
    centerMat ((centerTwist k ω).hom.app X) i j = centerLineMat X (centerDeg X i) i j := by
  have h := DrinfeldCenter.forget_map_pivotalTwist_hom_app X
  rw [Pivotal.rightPartialTrace, PivotalCategoryB.leftDualPairing_evaluation,
    pivotalIso_hom_whiskerRight_comp_evaluation] at h
  refine (congrFun₂ (congrArg mat h) i j).trans ((mat_rightPartialTrace _ i j).trans ?_)
  refine (Fintype.sum_eq_single j fun y hy => ?_).trans ?_
  · exact (centerMat_braiding X X i y j y).trans (if_neg hy)
  refine (centerMat_braiding X X i j j j).trans ((if_pos rfl).trans ?_)
  by_cases hd : centerDeg X i = centerDeg X j
  · rw [hd]
  · exact (mat_eq_zero _ fun e => hd (mul_right_cancel e)).trans
      (mat_eq_zero _ fun e => hd (mul_left_cancel e)).symm

end TensorCat.VecG

namespace Dichromatic

open TensorCat TensorCat.VecG

/-- **The twist of the quantum double of a group.**  An object of the centre of the graded vector
spaces is a graded representation, on which `g` acts as the half-braiding with the line of degree
`g`.  The twist acts on the vectors of degree `g` as `g` does. -/
theorem centerMat_doubleTwist {k : Type} [Field k] {G : Type v} [Group G]
    (X : DrinfeldCenter (VecG k (1 : mulCocycles₃ G kˣ))) (i j : centerι X) :
    centerMat ((doubleTwist k G).hom.app X) i j = centerLineMat X (centerDeg X i) i j :=
  centerMat_centerTwist X i j

end Dichromatic
