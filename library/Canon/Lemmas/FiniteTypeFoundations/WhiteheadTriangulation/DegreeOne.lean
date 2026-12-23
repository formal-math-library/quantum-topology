/-
The signs, the flattenings and the local degree of the triangulation of the Whitehead link.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.LocalDegreeOne
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.SmallSimplex
import Canon.Lemmas.FiniteTypeFoundations.BlochWignerHom
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Triangulation

/-!
# Signs and values for the triangulation of the Whitehead link

The signs of the four lifted tetrahedra are `1, -1, -1, 1` or their negatives, the flattenings
`octFlattening` are strong for them, the class of the shapes is `±(2 [i] - 2 [-i])`, and at some
point the class of the signed tetrahedra is not the negative of the standard one.

## Main results

* `FiniteTypeFoundations.Whitehead.exists_sign_octData`
* `FiniteTypeFoundations.Whitehead.sum_sign_symbol`, `sum_sign_symbol_ne`
* `FiniteTypeFoundations.Whitehead.exists_localClass_ne_neg`
-/

noncomputable section

open Complex AlgebraicTopology
open Hyperbolic hiding translation

namespace FiniteTypeFoundations.Whitehead

/-- The signs orient the gluing. -/
theorem isOrientation_sign_octData : octGluing.IsOrientation octData.sign :=
  octData.isOrientation_sign

/-- The signs are `1, -1, -1, 1` or their negatives. -/
theorem exists_sign_octData :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ t : Fin 4, octData.sign t = d * octSign t :=
  eq_or_eq_neg_of_isOrientation isOrientation_sign_octData

/-- Strong flattenings for signs are strong for the opposite signs. -/
theorem isStrongFlattening_neg {K : OrderedGluing} {ε : Fin K.numTet → ℤ}
    {F : Fin K.numTet → FlattenedBloch.Flattening} (h : FlattenedBloch.IsStrongFlattening K ε F) :
    FlattenedBloch.IsStrongFlattening K (fun t => -ε t) F := by
  refine ⟨⟨fun t => (h.1.1 t).symm.imp (fun e => by simp [e]) (fun e => by simp [e]), fun f => ?_⟩,
    fun e he => ?_, fun m γ a ha => ?_, h.2.2.2⟩
  · rw [neg_mul, neg_mul, h.1.2 f]
  · simp only [neg_smul, Finset.sum_neg_distrib, h.2.1 e he, neg_zero]
  · refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (h.2.2.1 m γ a ha)
    simp only [OrderedGluing.cornerSign, neg_mul, neg_smul, smul_neg, neg_neg]

/-- The flattenings `octFlattening` are strong for the signs of the lifts. -/
theorem isStrongFlattening_sign_octData :
    FlattenedBloch.IsStrongFlattening octGluing octData.sign octFlattening := by
  obtain ⟨d, hd | hd, h⟩ := exists_sign_octData
  · rw [show octData.sign = octSign from funext fun t => (h t).trans (by rw [hd]; exact one_mul _)]
    exact isStrongFlattening_octFlattening
  · rw [show octData.sign = fun t => -octSign t from
      funext fun t => (h t).trans (by rw [hd]; exact neg_one_mul _)]
    exact isStrongFlattening_neg isStrongFlattening_octFlattening

/-- With all first integers zero no flattenings of the shapes are strong for them. -/
theorem not_isStrongFlattening_sign_octData (F : Fin 4 → FlattenedBloch.Flattening)
    (hz : ∀ t, (F t).z = octData.idealization.shape t) (hp : ∀ t, (F t).p = 0) :
    ¬ FlattenedBloch.IsStrongFlattening octGluing octData.sign F := by
  intro hF
  refine not_isStrongFlattening_principal F (fun t => ?_) hp ?_
  · rw [hz, shape_octData]
    rfl
  obtain ⟨d, hd | hd, h⟩ := exists_sign_octData
  · rwa [show octData.sign = octSign from
      funext fun t => (h t).trans (by rw [hd]; exact one_mul _)] at hF
  · have e : (fun t : Fin octGluing.numTet => -octData.sign t) = octSign :=
      funext fun t => (congrArg Neg.neg (h t)).trans (by rw [hd, neg_one_mul]; exact neg_neg _)
    exact e ▸ isStrongFlattening_neg hF

/-- The shape `i`. -/
def shapeI : PreBloch.Shape :=
  ⟨I, I_ne_zero, fun h => by simpa using congrArg Complex.re h⟩

/-- The shape `-i`. -/
def shapeNegI : PreBloch.Shape :=
  ⟨-I, neg_ne_zero.2 I_ne_zero, fun h => by simpa using congrArg Complex.re h⟩

/-- The shapes in this notation. -/
theorem shape_octData_eq (t : Fin 4) :
    octData.idealization.shape t = ![shapeI, shapeNegI, shapeNegI, shapeI] t := by
  refine Subtype.ext ((shape_octData t).trans ?_)
  fin_cases t <;> rfl

/-- The class of the shapes with the signs of the lifts. -/
theorem sum_sign_symbol :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      ∑ t : Fin 4, octData.sign t • PreBloch.Group.symbol (octData.idealization.shape t) =
        d • ((2 : ℤ) • PreBloch.Group.symbol shapeI - (2 : ℤ) • PreBloch.Group.symbol shapeNegI) := by
  obtain ⟨d, hd, h⟩ := exists_sign_octData
  refine ⟨d, hd, ?_⟩
  simp [Fin.sum_univ_four, h, shape_octData_eq, octSign]
  module

/-- It is not zero, nor the sum of the symbols without signs. -/
theorem sum_sign_symbol_ne :
    ∑ t : Fin 4, octData.sign t • PreBloch.Group.symbol (octData.idealization.shape t) ≠ 0 ∧
      ∑ t : Fin 4, octData.sign t • PreBloch.Group.symbol (octData.idealization.shape t) ≠
        ∑ t : Fin 4, PreBloch.Group.symbol (octData.idealization.shape t) := by
  obtain ⟨d, hd, h⟩ := sum_sign_symbol
  rw [h, Fin.sum_univ_four]
  simp only [shape_octData_eq]
  have hI := blochWignerHom_symbol_I shapeI rfl
  have hJ := blochWignerHom_symbol_neg_I shapeNegI rfl
  have hpos := Hyperbolic.lt_lobachevsky_pi_div_four
  constructor <;> intro e <;> have e' := congrArg blochWignerHom e <;>
    rcases hd with rfl | rfl <;>
    simp [hI, hJ] at e' <;>
    linarith

/-- **At some point the signed tetrahedra do not have minus the standard class.** -/
theorem exists_localClass_ne_neg :
    ∃ (s : C(stdSimplex ℝ (Fin 4), UpperHalfSpace)) (v : stdSimplex ℝ (Fin 4))
      (P : C(stdSimplex ℝ (Fin 4), CuspCompactification Hyperbolic.Whitehead.group)),
      (∀ u, P u = CuspCompactification.mk (CuspidalHalfSpace.ofPoint (s u))) ∧
      Function.Injective P ∧ (∀ i, 0 < v.1 i) ∧
      octGluing.localClass octData.sign ⟨octHomeo, octHomeo.continuous⟩ (P v) ≠
        -simplexSign (fun u => (s u).coordinates) •
          relativeHomology.ofSimplex ℤ Set.univ {P v}ᶜ (Set.subset_univ _) 3 P := by
  obtain ⟨s, v, P, hv, -, hP, hinj, hbij⟩ :=
    Hyperbolic.Whitehead.model.exists_smallSimplex isOriented_model
      (UpperHalfSpace.mk 0 1 one_pos)
  refine ⟨s, v, P, hP, hinj, hv, fun h => ?_⟩
  have e : simplexSign (fun u => (s u).coordinates) • _ = _ :=
    (AdmissibleData.localClass_sign_eq (S := Hyperbolic.Whitehead.model) isOriented_model
      isCuspCoordinates octData s P hP hinj v hv).symm.trans h
  have := hbij.1 e
  unfold simplexSign at this
  split_ifs at this; all_goals norm_num at this

end FiniteTypeFoundations.Whitehead

end
