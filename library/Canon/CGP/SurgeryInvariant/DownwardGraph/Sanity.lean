/-
Tests for `Canon.CGP.SurgeryInvariant.DownwardGraph`.
-/
import Canon.Lemmas.RefinedNotions.DownwardGraphs.Reversed

/-!
# Tests for ribbon graphs whose downward bands stand for their colours

* Coupons: a coupon with one band below and one band above, both directed downwards and coloured
  `V` and `W`, is coloured by a morphism from `V` to `W`; with both bands directed upwards it is
  coloured by a morphism from the dual of `V` to the dual of `W`.
* Graphs in a manifold: when the directions of all bands are reversed, they become the ribbon graphs
  of `RibbonGraphB.InManifold`, where upward bands stand for their colours, each of them once.
-/

namespace RefinedNotions.DownwardTest

open CategoryTheory MonoidalCategory RibbonGraphB
open scoped Manifold ContDiff

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A coupon with a band that hangs below it and a band that stands above it, both directed upwards,
or both directed downwards. -/
def straightBands (up : Bool) : RibbonGraphB where
  ribbons := 2
  coupons := 1
  dir _ := up
  annular _ := false
  legs _ top := if top then [(1, false)] else [(0, true)]
  legs_nodup := by decide
  legs_disjoint c top c' top' h := by
    obtain rfl : c = c' := Subsingleton.elim _ _
    cases top <;> cases top' <;> simp_all
  annular_not_leg := by decide

/-- Value: a coupon with a band of colour `V` below and a band of colour `W` above, both directed
downwards, is coloured by a morphism from `V` to `W`, and from the dual of `V` to the dual of `W`
when both are directed upwards. -/
theorem downwardColour_straightBands (col : Fin 2 → C) (k : Fin 1) :
    tensorList (((straightBands false).legs k false).map (downwardColour _ col true)) = col 0 ∧
      tensorList (((straightBands false).legs k true).map (downwardColour _ col false)) = col 1 ∧
      tensorList (((straightBands true).legs k false).map (downwardColour _ col true)) = (col 0)ᘁ ∧
      tensorList (((straightBands true).legs k true).map (downwardColour _ col false)) = (col 1)ᘁ :=
  ⟨rfl, rfl, rfl, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- Property: the graphs in which upward bands stand for their colours are these graphs with all
their bands directed the other way. Each of them comes from exactly one of these graphs, with the
same points, framings, colours and coupons. -/
theorem existsUnique_reversed (T : InManifold C o) : ∃! S : DownwardGraph C o,
    S.carrier = T.carrier ∧ S.coupons = T.coupons ∧
      S.strands = (fun z => ⟨z.1, -z.2.1, z.2.2⟩) '' T.strands := by
  refine ⟨.ofReversed T, ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨X, S, K, h⟩ ⟨rfl, rfl, rfl⟩
  rfl

end RefinedNotions.DownwardTest
