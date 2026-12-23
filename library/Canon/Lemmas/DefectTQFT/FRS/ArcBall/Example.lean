/-
The ball with one arc is one arc ball.
-/
import Canon.DefectTQFT.FRS.TwoPointSheets
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Ball

/-!
# The ball with one arc as an example of arc balls

The sphere with two negative points at the ends of a diameter, filled by the unit ball with two
bands along that diameter that end at one coupon, is one arc ball.

## Main results

* `DefectTQFT.ArcBall.isArcBalls_ball`: the unit ball with the arc is one arc ball.
* `DefectTQFT.ArcBall.exists_isArcBalls`: for all colours and every morphism there is one.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter
open DefectTQFT.FRS CGP.UnitBall
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.ArcBall

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The unit ball with the arc and the coupon is one arc ball of its boundary sphere. -/
theorem isArcBalls_ball (B : CGP.UnitBall.Model) (c : Bool → C) (e : c true ⟶ (c false)ᘁ) :
    IsArcBalls (fun s => ((0 : Fin 1), ballPoint B (B.W.outEnd s))) (fun _ => c) (fun _ => e)
      (⟨B.W, arcInBall B ![c true, c false] e, 0⟩ :
        DecoratedCobordism DecoratedSurface.empty (arcSphere ![c true, c false])) := by
  refine ⟨rfl, fun x => (0, ballPoint B x), fun i => ?_,
    fun x y h => ballPoint_injective B (congrArg Prod.snd h :), range_arcPoint B,
    contMDiff_ballPoint B, preserves_ballPoint B, fun _ => rfl, ribbon_figure B c e, 1 / 16,
    by norm_num, coupon_figure B ![c true, c false] e⟩
  convert isOpen_univ
  exact eq_univ_of_forall fun x => Subsingleton.elim _ _

/-- For all colours and every morphism some sphere with two points is filled by a ball with an
arc. -/
theorem exists_isArcBalls (c : Bool → C) (e : c true ⟶ (c false)ᘁ) :
    ∃ (S : DecoratedSurface C) (coord : S.surface.carrier → Fin 1 × (ℝ × ℝ × ℝ))
      (M : DecoratedCobordism DecoratedSurface.empty S),
      IsArcBalls coord (fun _ => c) (fun _ => e) M := by
  obtain ⟨W, i, s, h1, h2, h3, h4, h5⟩ := exists_ballBordism
  have B : CGP.UnitBall.Model := ⟨W, i, s, h1, h2, h3, h4, h5⟩
  exact ⟨_, _, _, isArcBalls_ball B c e⟩

end DefectTQFT.ArcBall

end
