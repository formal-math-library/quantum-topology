/-
Graphs of nearly prescribed networks have the maps of pictures.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.PictureMap

/-!
# Maps of nearly prescribed networks

A graph which is made of networks that nearly follow the prescription is cut as a picture is.
So it has the map of every picture of its model as soon as each of its networks which is carried
by a filling has the vectors of some prescribed network.

## Main results

* `FieldTheoryResults.RTDefect.map_eq_of_haveEqualVectors`.
-/

open Set Function CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT DefectTQFT.RTDefect
  DefectTQFT.FRS

noncomputable section

universe v

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k}
  {S S' : BordismB.ExtendedSurface} {P : CircleModel θ S} {P' : CircleModel θ S'}
  {V : BordismB S.surface S'.surface}

/-- **A graph of nearly prescribed networks has the map of a picture**, if each of its carried
networks has the vectors of a prescribed one. -/
theorem map_eq_of_haveEqualVectors (hθ : TensorCat.IsModular k θ)
    (hd : d ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ d) {M : WallModel k P P' V}
    {T G : CobordismGraph (S := P.marked true) (S' := P'.marked false) V}
    {D : ∀ a, Double (M.sheet a)} {H : ∀ a, Network (M.sheet a)}
    (hH : ∀ a, IsNearlyFRS (H a))
    (hfig : T.figure = ⨆ a, placedFigure (M.band a) (D a).height (H a))
    (hsub : ∀ a B, FRS.IsCarried (D a) (H a) B → ∃ K : Network (M.sheet a), K.IsFRS (D a) ∧
      HaveEqualVectors Z.map Z.unit (D a) (H a) K)
    (hG : M.IsPicture G) (n : ℤ) :
    Z.map (⟨V, T, n⟩ : DecoratedCobordism (P.marked true) (P'.marked false)) =
      Z.map (⟨V, G, n⟩ : DecoratedCobordism (P.marked true) (P'.marked false)) := by
  obtain ⟨D', N', hN', hfig'⟩ := hG
  obtain ⟨c₁, hc₁, h₁⟩ := exists_isStraightAtEnds M T
  obtain ⟨c₂, hc₂, h₂⟩ := exists_isStraightAtEnds M G
  have : ∀ a, IsEmpty (M.sheet a).Bulk := fun a => (M.isWallSheet a).isEmpty_bulk
  refine map_eq_of_fillingVector_eq Z (D := D) (D' := D') (N := H) (N' := N') ⟨hH, hfig⟩
    ⟨fun a => isNearlyFRS_of_isFRS (hN' a).1 (M.isWallSheet a).positive, hfig'⟩
    (h₁ (min c₁ c₂) ⟨lt_min hc₁ hc₂, min_le_left _ _⟩)
    (h₂ (min c₁ c₂) ⟨lt_min hc₁ hc₂, min_le_right _ _⟩) (fun a B B' hB hB' => ?_) n
  obtain ⟨K, hK, heq⟩ := hsub a B hB
  obtain ⟨B₀, hB₀⟩ := heq.carried_iff.1 ⟨B, hB⟩
  obtain ⟨Q, hQ⟩ := exists_normalModel_of_wideLoops Z hθ hd (D a)
    fun _ _ _ _ b => isEmptyElim b
  exact (heq.vector_eq B B₀ hB hB₀).trans <|
    hQ.fillingVector_eq Z hθ hd (M.algebra a).symmetric (M.algebra a).separable
      (isFRSCobordism_iff.2 ⟨_, hK, hB₀⟩)
      (isFRSCobordism_iff.2 ⟨_, isFRS_of_isEmpty_bulk (hN' a).1 (D a), hB'⟩)

end FieldTheoryResults.RTDefect

end
