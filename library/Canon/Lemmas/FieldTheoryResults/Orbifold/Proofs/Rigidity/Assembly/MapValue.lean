/-
The map of a system read from a graph that shows its pieces moved.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.TetrahedraChange

/-!
# Graphs that show moved pieces

A graph whose figure consists of the pieces of a system, moved by diffeomorphisms of the open
tetrahedra with compact support, and of the crossings of the common faces has the map of the
system, when the tetrahedra are smooth with their signs at the moved pieces and regular at the
faces, after a homeomorphism that is the last map of a smoothing track on each end.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.isGraphMap_of_movedPieces`: the graph has the map of the system.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB DGGPR

noncomputable section

universe w w' v u

namespace FieldTheoryResults.Orbifold.Rigidity

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {L : Type w} [Category.{w'} L] {obj : DecoratedSurface C → L}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d : T.DualData C}

/-- **A graph that shows the pieces moved has the map of the system.** -/
theorem isGraphMap_of_movedPieces {n : ℤ} {e : V.carrier ≃ₜ V.carrier}
    {hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    {q : ℝ → S.surface.carrier → S.surface.carrier}
    {q' : ℝ → S'.surface.carrier → S'.surface.carrier}
    (hq : IsSmoothingTrack S q) (hq' : IsSmoothingTrack S' q')
    (hin : ∀ y, e (V.inEnd y) = V.inEnd (q 1 y))
    (hout : ∀ y, e (V.outEnd y) = V.outEnd (q' 1 y))
    (hd : (d.map e hB).MarksMatch)
    (hsew : ∀ a b, T.mate a = some b →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ ((T.map e hB).sew a b) 0)
    (hcol : ∀ a, T.mate a = none → ∃ δ > 0,
      (∃ g : ℝ × ℝ → S.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          (T.map e hB).chart a.1 (inward a.2 u v s) =
            V.inCollar (Manifold.halfLineMk s, g (u, v))) ∨
      ∃ g : ℝ × ℝ → S'.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
        ∀ u v s : ℝ, |u| < δ → |v| < δ → 0 ≤ s → s < δ →
          (T.map e hB).chart a.1 (inward a.2 u v s) =
            V.outCollar (Manifold.halfLineMk s, g (u, v)))
    (H : Fin T.card → (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKo : K ⊆ openTetrahedron)
    (hH : ∀ t, ∀ p ∉ K, H t p = p) (hdet : ∀ t x, 0 < (fderiv ℝ (H t) x).det)
    (hreg : ∀ t, ∀ p ∈ square '' unitSquare ∪ ⋃ j, leg j '' Ico (0 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ ((T.map e hB).chart t) (H t p) ∧
        (if T.positive t then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
          else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
            V.orientation ((T.map e hB).chart t) (H t p))
    (G : CobordismGraph (S := S) (S' := S') V)
    (hG : G.figure =
      (⨆ t, Figure.image (𝓡∂ (2 + 1)) ((T.map e hB).chart t) (Figure.map (H t)
        (pieceFigure (T.positive t) (fun j => d.obj (t, j)) (Arrow.mk (d.coupon t))))) ⊔
      ⨆ (a) (b) (_ : T.mate a = some b ∧ T.outgoing a = true),
        Figure.image (𝓡∂ (2 + 1)) ((T.map e hB).sew a b) (crossFigure (d.obj a))) :
    d.IsGraphMap map n (map ⟨V, G, n⟩) := by
  obtain ⟨h, hhB, hfix, hh⟩ := exists_tetrahedraChange (T.map e hB) (fun t => (H t).toHomeomorph)
    hK hKo hH
  have hT : ((T.map e hB).map h hhB).IsRegular :=
    isRegular_map_of_change (T := T.map e hB) (H := H) hh hK hKo hH hdet hreg hsew hcol
  have hd' : ((d.map e hB).map h hhB).MarksMatch :=
    marksMatch_map_of_change (T := T.map e hB) (H := H) hh hK hKo hH hd
  have hB' : e.trans h '' (𝓡∂ (2 + 1)).boundary V.carrier =
      (𝓡∂ (2 + 1)).boundary V.carrier := by
    show (h ∘ e) '' _ = _
    rw [image_comp, hB, hhB]
  refine ⟨e.trans h, hB', q, q', hT, hd', G, hq, hq', fun y => ?_, fun y => ?_, ?_, rfl⟩
  · show h (e _) = _
    rw [hin, hfix _ (BordismB.inEnd_mem_boundary V _)]
  · show h (e _) = _
    rw [hout, hfix _ (BordismB.outEnd_mem_boundary V _)]
  · exact (hG.trans (innerFigure_map_of_change (T := T.map e hB) (H := H) hh hK hKo hH (d.map e hB)
      fun t p hp => (hreg t p hp).1.mdifferentiableAt (by simp)).symm).trans
        (DualData.figure_ribbons _ hT hd').symm

end FieldTheoryResults.Orbifold.Rigidity

end
