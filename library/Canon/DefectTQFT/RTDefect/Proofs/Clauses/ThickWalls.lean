/-
Middles of tubes have the values of their dual graphs.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Clauses.Evaluation

/-!
# The values of middles of tubes

If dual graphs on the sheets of a model without rims have the map of one of its pictures, then the
value read from pictures evaluates middles of tubes by graphs.

## Main results

* `FieldTheoryResults.RTDefect.evaluatesThickWalls_wallValue`.
-/

open Set Function CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsWallGraph)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} {Z : RTTheory k θ D}

/-- Dual graphs on the sheets of a model without rims have the map of one of its pictures. -/
def GraphsHavePictures (Z : RTTheory k θ D) : Prop :=
  ∀ {S S' : BordismB.ExtendedSurface} {P : CircleModel θ S} {P' : CircleModel θ S'}
    {V : BordismB S.surface S'.surface} {F : BordismB.ClosedOrientedManifold 2}
    {T : TriangulationB F.carrier}, P.count = 0 → P'.count = 0 → T.IsOfClass (𝓡 2) 1 →
    ∀ (M : DefectTQFT.RTDefect.WallModel k P P' V) {A : WallAlgebra θ}
      {Ψ : F.carrier × ℝ → V.carrier} {incl : ∀ i, (M.sheet i).carrier → F.carrier},
      IsSheeting M A Ψ incl →
      ∀ G : CobordismGraph (S := P.marked true) (S' := P'.marked false) V,
        IsWallGraph A.obj V.orientation Ψ T G.figure →
        ∀ n : ℤ, ∃ G₂, M.IsPicture G₂ ∧
          Z.map (S := P.marked true) (T := P'.marked false) ⟨V, G₂, n⟩ =
            Z.map (S := P.marked true) (T := P'.marked false) ⟨V, G, n⟩

/-- **Middles of tubes are evaluated by graphs** in the value read from pictures. -/
theorem evaluatesThickWalls_wallValue (hp : PicturesDetermine Z) (hpic : GraphsHavePictures Z) :
    EvaluatesThickWalls (wallValue Z fun _ P => flipMap Z P) := by
  intro S S' Wᵢ Wₒ V F Φ ε A hΦ hε hinj hloc hW hi ho T hT a b ha hb G hG
  have ha0 := CircleMarks.count_eq_zero hi a
  have hb0 := CircleMarks.count_eq_zero ho b
  obtain ⟨G₁, hfig, hmap⟩ := exists_graph_eqToHom Z.map (a := a.model.marked true)
    (b := b.model.marked true) ha hb HEq.rfl G
  have hG₁ : IsWallGraph A.obj V.toBordismB.orientation Φ T G₁.figure := by
    rw [eq_of_heq hfig]
    exact hG
  rw [wallValue_thickenedMiddle hp hΦ hε hinj hloc a b ha0 hb0 hW
    (fun M Ψ incl hM G' hG' => hpic ha0 hb0 hT M hM G' hG' V.weight) G₁ hG₁, hmap]
  simp

end FieldTheoryResults.RTDefect

end
