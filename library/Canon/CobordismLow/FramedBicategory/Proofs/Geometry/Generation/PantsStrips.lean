import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.PantsValues
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.SlideCells
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.TurnedLines

/-!
# Pairs of pants from chosen isomorphisms of states

Isomorphisms into turned coevaluations are unique and fix the numbers of turns. So a property of
closed framed cells kept by composition and juxtaposition holds of all cells over the pairs of
pants once it holds of rotations and, for each number of turns of the middle line, of one cell of
a pair of pants with given first circle. The middle lines are turned lines side by side.

## Main results

* `CobordismLow.FramedModel.nonempty_pairLine_iso`: the middle lines.
* `CobordismLow.FramedModel.of_chosen_productCell`,
  `CobordismLow.FramedModel.of_chosen_coproductCell`.
-/

open CategoryTheory Bicategory
open Canon Canon.Bord2 SymmetricMonoidalBicategoryData
open scoped MonObj ComonObj

noncomputable section

namespace CobordismLow.FramedModel

open FramedBordism
open FramedPoints (positive negative)

/-- The middle line with `n` turns is two turned lines side by side. -/
theorem nonempty_pairLine_iso (n : ℤ) :
    Nonempty (pairLine n ≅ (turnedLine positive n).disjUnion (turnedLine negative 0)) := by
  rw [turnedLine_disjUnion_eq]
  obtain ⟨i⟩ := nonempty_rotate_iso_rotate (M := pairSheet) (contDiff_stateAngle n).contDiffOn
    (isWholeNearEnds_pairLine n) (χ' := pairTurn n 0) (contDiff_pairTurn n 0).contDiffOn
    ⟨1 / 3, 2 / 3, by norm_num, show (2 / 3 : ℝ) < 2 by norm_num,
      fun _ hx h ↦ isWholeTurn_pairTurn hx h⟩ (a := 1 / 3) (b := 7 / 8) (by norm_num)
    fun x _ h ↦ by
      rcases h with h | h
      · simp [pairTurn, lineTurn, arcsProgress_of_le h.le, stateAngle_of_le (show x.1 ≤ 3 / 4 by
          linarith)]
      · simp [pairTurn, lineTurn, arcsProgress_of_ge (show 2 / 3 ≤ x.1 by linarith),
          stateAngle_of_ge h.le]
  exact ⟨i ≪≫ FramedTwoCell.shapeIso _ _ rfl⟩

/-- Isomorphisms into a turned coevaluation are unique. -/
theorem eq_of_iso_stateArrow {M : FramedPoints.empty ⟶ pairEnd} {n : ℤ}
    (e e' : M ≅ stateArrow n) : e = e' :=
  Iso.ext (eq_of_isIso_oriented_stateArrow e.hom e'.hom
    ((orientedFunctor _ _).mapIso e).isIso_hom)

attribute [local instance] orientedCircleMonObj orientedCircleComonObj

section

variable (G : ∀ {P Q : FramedBordism FramedPoints.empty FramedPoints.empty}, (P ⟶ Q) → Prop)
  (hvcomp : ∀ {P Q R : FramedBordism FramedPoints.empty FramedPoints.empty} (x : P ⟶ Q)
    (y : Q ⟶ R), G x → G y → G (x ≫ y))
  (hhcomp : ∀ {P P' Q Q' : FramedBordism FramedPoints.empty FramedPoints.empty} (x : P ⟶ P')
    (y : Q ⟶ Q'), G x → G y →
      G ((FramedTwoCell.whiskerRight x Q).vcomp (FramedTwoCell.whiskerLeft P' y) :
        P.comp Q ⟶ P'.comp Q'))
  (hrot : ∀ n k, G (FramedBordism.rotationHom rfl rfl (circleTurn n) k))

include hvcomp hhcomp hrot

/-- The cells over the product of the circle have the property once one cell of a pair of pants
for each first circle and each middle line has it. -/
theorem of_chosen_productCell
    (hcell : ∀ x n, ∃ (y z : ℤ) (J : stateArrow y ≅ coevFoldArrow 1 ≫ lineArrow n)
      (I : stateArrow x ≫ lineArrow n ≅ stateArrow z), G (productCell J.hom I.hom))
    (x y z : ℤ) (θ : (circleTurn x).comp (circleTurn y) ⟶ circleTurn z)
    (hθ : closedOriented.map θ =
      eqToHom (by rw [closedOriented_obj_comp, closedOriented_obj_circleTurn_eq,
        closedOriented_obj_circleTurn_eq]) ≫ μ[orientedCircle] ≫
        eqToHom (closedOriented_obj_circleTurn_eq z).symm) : G θ := by
  refine of_productCell G hvcomp hhcomp hrot (fun x y z n j i hj ↦ ?_) x y z θ hθ
  obtain ⟨y', z', J, I, h⟩ := hcell x n
  obtain rfl := eq_of_iso_stateTurn (asIso j ≪≫ J.symm)
  obtain rfl := eq_of_iso_stateTurn (i.symm ≪≫ I)
  have hJ : j = J.hom := congrArg Iso.inv (eq_of_iso_stateArrow (asIso j).symm J.symm)
  rwa [hJ, eq_of_iso_stateArrow i I]

/-- The cells over the coproduct of the circle have the property once one cell of a pair of pants
for each second circle and each middle line has it. -/
theorem of_chosen_coproductCell
    (hcell : ∀ y n, ∃ (x z : ℤ) (J : coevFoldArrow (-1) ≫ lineArrow n ≅ stateArrow z)
      (I : stateArrow x ≅ stateArrow y ≫ lineArrow n), G (coproductCell I.hom J.hom))
    (x y z : ℤ) (θ : circleTurn x ⟶ (circleTurn y).comp (circleTurn z))
    (hθ : closedOriented.map θ =
      eqToHom (closedOriented_obj_circleTurn_eq x) ≫ Δ[orientedCircle] ≫
        eqToHom (by rw [closedOriented_obj_comp, closedOriented_obj_circleTurn_eq,
          closedOriented_obj_circleTurn_eq])) : G θ := by
  refine of_coproductCell G hvcomp hhcomp hrot (fun x y z n i j hj ↦ ?_) x y z θ hθ
  obtain ⟨x', z', J, I, h⟩ := hcell y n
  obtain rfl := eq_of_iso_stateTurn (I ≪≫ i)
  obtain rfl := eq_of_iso_stateTurn (J.symm ≪≫ asIso j)
  have hJ : j = J.hom := congrArg Iso.hom (eq_of_iso_stateArrow (asIso j) J)
  have hI : i.inv = I.hom := congrArg Iso.inv (eq_of_iso_stateArrow i I.symm)
  rwa [hJ, hI]

end

end CobordismLow.FramedModel
