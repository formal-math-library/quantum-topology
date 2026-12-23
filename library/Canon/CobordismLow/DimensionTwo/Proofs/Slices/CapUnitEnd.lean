import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapElbows
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CircleSides

/-!
# The outer ends of the two elbows

The upper elbow ends and the lower one starts in points read from no label.  The values over no
label are connected, so the two ends differ by an invertible 1-morphism.

## Main results

* `CobordismLow.Slices.map_lowerElbow_start`: the lower elbow starts without points.
* `CobordismLow.Slices.exists_invertible_endOf_upper`: the invertible 1-morphism.
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherCat.Bridge Canon.Bordism
open CobordismLow.DimensionTwo CobordismLow.DimensionTwo.DualPart
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismLow.Slices

/-- **The lower elbow starts without points**: its start is read from no label. -/
theorem map_lowerElbow_start :
    ((fieldBord (colouredFrameType ℝ)).map (DimensionOne.endArrow 1)).app (op ⦋0⦌)
        openLowerVertex.1 =
      ((fieldBord (colouredFrameType ℝ)).map DimensionOne.unitArrow).app (op ⦋0⦌)
        (((fieldBord (colouredFrameType ℝ)).map (DimensionOne.endArrow 1 ≫
          ((SegalGamma.ofFun (m' := 0) ![0], 𝟙 _) :
            DimensionOne.Index.mk 1 0 ⟶ DimensionOne.Index.mk 0 0))).app (op ⦋0⦌)
              openLowerVertex.1) := by
  rw [← NatTrans.comp_app_apply, ← Functor.map_comp]
  refine fieldBord_map_eq (D := colouredFrameType ℝ) openLowerVertex.1 ?_ fun p hp hb ↦ ?_
  · exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id (𝟙 _)).symm)
  · obtain ⟨-, hc⟩ := mem_total_shortEdge.1 hp
    obtain ⟨-, ht⟩ := abs_le_one_of_mem_circlePart hc
    obtain ⟨-, hh⟩ := hb 0
    change p.1.2 0 < 5 / 2 * ((0 : ℕ) : ℝ) - 2 at hh
    norm_num at hh
    linarith [(abs_le.1 ht).1]

variable {Y : Type} [TopologicalSpace Y] {Z : Local.Diagram 2}
  (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
  (u : forgetLast ⋙ fieldBord (colouredFrameType Y) ⟶ Z)

/-- **The upper elbow ends where the lower one starts**, up to an invertible 1-morphism: both are
images of an object over no label. -/
theorem exists_invertible_endOf_upper (f g : C(ℝ, Y)) :
    ∃ j : (⟨endOf (upperCell u g)⟩ : LabelBicat hZ oneLabel) ⟶ ⟨startOf (lowerCell u f)⟩,
      IsInvertible j := by
  refine exists_invertible_of_π₀_eq (hC := hZ) ?_
  let T := Bridge.cellsMap 1 ((Functor.curry.obj Z).map
    (SegalGamma.ofFun (m' := 1) ![] : @Quiver.Hom SegalGamma _ (0 : ℕ) (1 : ℕ)))
  have key : ∀ (h : C(ℝ, Y)) (i : Fin 2)
      (c : ((DimensionOne.openFieldBord (colouredFrameType ℝ)).obj
        (DimensionOne.Index.mk 1 1)) _⦋0⦌)
      (q : ((fieldBord (colouredFrameType ℝ)).obj (DimensionOne.Index.mk 0 0)) _⦋0⦌),
      ((fieldBord (colouredFrameType ℝ)).map (DimensionOne.endArrow i)).app (op ⦋0⦌) c.1 =
          ((fieldBord (colouredFrameType ℝ)).map DimensionOne.unitArrow).app (op ⦋0⦌) q →
        Bridge.levelMap (SimplexCategory.δ i)
            (curveCell u (((recolour h).app _).app (op ⦋0⦌) c.1)) =
          Bridge.mapPoint T (curveCell u (((recolour h).app _).app (op ⦋0⦌) q)) := by
    intro h i c q e
    rw [levelMap_curveCell, mapPoint_curveCell]
    exact congrArg (curveCell u) ((ConcreteCategory.congr_hom (NatTrans.congr_app
        ((recolour h).naturality (DimensionOne.endArrow i)) (op ⦋0⦌)) c.1).symm.trans
      ((congrArg (((recolour h).app _).app (op ⦋0⦌)) e).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((recolour h).naturality DimensionOne.unitArrow) (op ⦋0⦌)) q)))
  have h₁ := key g 0 openArrowVertex _ map_lineElbow_target
  have h₀ := key f 1 openLowerVertex _ map_lowerElbow_start
  have := subsingleton_π₀_gammaZero hZ (op (cellIndex 0 0))
  refine (congrArg SSet.π₀.mk h₁).trans (Eq.trans ?_ (congrArg SSet.π₀.mk h₀).symm)
  exact (SSet.mapπ₀_mk ((T.app (op ⦋0⦌)).app (op ⦋0⦌)) _).symm.trans ((congrArg
    (SSet.mapπ₀ ((T.app (op ⦋0⦌)).app (op ⦋0⦌))) (Subsingleton.elim (α := SSet.π₀
      (((Functor.curry.obj Z).obj (0 : ℕ)).obj (op (cellIndex 0 0)))) _ _)).trans
        (SSet.mapπ₀_mk _ _))

end CobordismLow.Slices
