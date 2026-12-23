/-
Pictures of two models and the flip between them as a graph on the glued model.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.PictureExists
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.FlipComposite
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SeamCoords
import Canon.DefectTQFT.RTDefect.Proofs.Value.PicturesDetermine

/-!
# Two pictures and the flip between them

Straight networks on two models glue, with the bubbles of the flip between them, to nearly
prescribed networks on the glued model.  The graph of these networks has the map of the two
pictures and the flip.

## Main definitions and results

* `FieldTheoryResults.RTDefect.GluesStraightNetworks`: straight networks glue with bubbles at the seam.
* `FieldTheoryResults.RTDefect.exists_composedPicture`: the composite of two pictures and the flip.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
  DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe v

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}
  {S S' S'' : BordismB.ExtendedSurface} {P : CircleModel θ S} {Q : CircleModel θ S'}
  {R : CircleModel θ S''}

/-- For all small depths `η` and all profiles onto `[0, η]` the straight networks of two models
and the bubbles squeezed into the collar between the seam and the depth `η` form, off finitely
many marks, nearly prescribed networks of the glued model which are straight at the ends. -/
def GluesStraightNetworks {V : BordismB S.surface S'.surface}
    {V' : BordismB S'.surface S''.surface} {X : BordismB S.surface S''.surface}
    (j₁ : V.carrier → X.carrier) (j₂ : V'.carrier → X.carrier) (M : WallModel k P Q V)
    (M' : WallModel k Q R V') (N : WallModel k P R X) : Prop :=
  ∀ {G : CobordismGraph (S := P.marked true) (S' := Q.marked false) V}
    {G' : CobordismGraph (S := Q.marked true) (S' := R.marked false) V'}
    {D₁ : ∀ a, Double (M.sheet a)} {N₁ : ∀ a, Network (M.sheet a)}
    {D₂ : ∀ a, Double (M'.sheet a)} {N₂ : ∀ a, Network (M'.sheet a)} {c₁ c₂ : ℝ},
    (∀ a, (N₁ a).IsFRS (D₁ a)) → (∀ a, (N₂ a).IsFRS (D₂ a)) →
    IsPictureBy M G.figure D₁ N₁ → IsPictureBy M' G'.figure D₂ N₂ →
    IsStraightAtEnds M G.figure c₁ → IsStraightAtEnds M' G'.figure c₂ →
    ∃ δ > (0 : ℝ), ∀ (η : ℝ) (φ : ℝ → ℝ), 0 < η → η < δ → ContDiff ℝ ∞ φ → φ 0 = 0 → φ 1 = η →
      (∀ t, 0 < deriv φ t) →
      ∃ (D : ∀ a, Double (N.sheet a)) (H : ∀ a, Network (N.sheet a)) (c : ℝ),
        (∀ a, IsNearlyFRS (H a)) ∧
        IsStraightAtEnds N (⨆ a, placedFigure (N.band a) (D a).height (H a)) c ∧
        {z ∈ (⨆ a, placedFigure (N.band a) (D a).height (H a)).1 |
            z.1 ∉ flipMarks Q j₁ j₂ η} = (flipPieces Q j₁ j₂ G G' η φ).1 ∧
        (⨆ a, placedFigure (N.band a) (D a).height (H a)).2 =
          (flipPieces Q j₁ j₂ G G' η φ).2 ∧
        flipMarks Q j₁ j₂ η ⊆
          Sigma.fst '' (⨆ a, placedFigure (N.band a) (D a).height (H a)).1

/-- **The composite of two pictures and the flip** is the map of a graph of nearly prescribed
networks on the glued model. -/
theorem exists_composedPicture (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ d)
    {V : ExtendedBordismB S S'} {V' : ExtendedBordismB S' S''} {X : ExtendedBordismB S S''}
    {j₁ : V.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : V'.toBordismB.carrier → X.toBordismB.carrier} (hgl : V.IsGluing V' X j₁ j₂)
    {M : WallModel k P Q V.toBordismB} {M' : WallModel k Q R V'.toBordismB}
    {N : WallModel k P R X.toBordismB} (hunion : GluesStraightNetworks j₁ j₂ M M' N)
    {G : CobordismGraph (S := P.marked true) (S' := Q.marked false) V.toBordismB}
    {G' : CobordismGraph (S := Q.marked true) (S' := R.marked false) V'.toBordismB}
    (hG : M.IsPicture G) (hG' : M'.IsPicture G') :
    ∃ (T : CobordismGraph (S := P.marked true) (S' := R.marked false) X.toBordismB)
      (D : ∀ a, Double (N.sheet a)) (H : ∀ a, Network (N.sheet a)),
      (∀ a, IsNearlyFRS (H a)) ∧
      T.figure = ⨆ a, placedFigure (N.band a) (D a).height (H a) ∧
      Z.map (S := P.marked true) (T := Q.marked false) ⟨V.toBordismB, G, V.weight⟩ ≫
          flipMap Z Q ≫
          Z.map (S := Q.marked true) (T := R.marked false) ⟨V'.toBordismB, G', V'.weight⟩ =
        Z.map (S := P.marked true) (T := R.marked false) ⟨X.toBordismB, T, X.weight⟩ := by
  obtain ⟨D₁, N₁, c₁, hF₁, hP₁, hs₁⟩ := exists_straightNetworks M
  obtain ⟨D₂, N₂, c₂, hF₂, hP₂, hs₂⟩ := exists_straightNetworks M'
  obtain ⟨G₁, hG₁⟩ := exists_graph_of_isPictureBy hP₁ hs₁
  obtain ⟨G₂, hG₂⟩ := exists_graph_of_isPictureBy hP₂ hs₂
  rw [← hG₁] at hP₁ hs₁
  rw [← hG₂] at hP₂ hs₂
  obtain ⟨δ, hδ, hu⟩ := hunion (fun a => (hF₁ a).1) (fun a => (hF₂ a).1) hP₁ hP₂ hs₁ hs₂
  obtain ⟨η, φ, hη, hηδ, hφ, -, hφ0, hφ1, hφd, -, hcomp⟩ :=
    exists_flipComposite Z hθ hd hgl G₁ G₂ hδ
  obtain ⟨D, H, c, hH, hs, hfst, hsnd, hmarks⟩ := hu η φ hη hηδ hφ hφ0 hφ1 hφd
  obtain ⟨T, hT⟩ := exists_graph_of_isPictureBy ⟨hH, rfl⟩ hs
  refine ⟨T, D, H, hH, hT, ?_⟩
  rw [← hT] at hfst hsnd hmarks
  rw [← hcomp T hfst hsnd hmarks,
    IsPicture.map_eq hθ hd Z hG ⟨D₁, N₁, hF₁, hG₁⟩ V.weight,
    IsPicture.map_eq hθ hd Z hG' ⟨D₂, N₂, hF₂, hG₂⟩ V'.weight]

end FieldTheoryResults.RTDefect

end
