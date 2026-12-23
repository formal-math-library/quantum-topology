/-
The map of a system read from a graph that shows movable pieces.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.Assembly.MapValue
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.Moved

/-!
# Graphs that show movable pieces

A square with four framed legs in the model tetrahedron has a figure, which is that of the piece
of the model moved when the piece of the model is moved to it.  A graph that shows such figures in
the tetrahedra of a system, and the crossings at the common faces, has the map of the system.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.shownFigure`: the figure of a square with four framed legs.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.map_pieceFigure_of_moved`: it is that of the moved piece.
* `FieldTheoryResults.Orbifold.Rigidity.isGraphMap_of_shownPieces`: the graph has the map of the system.
-/

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB DGGPR

noncomputable section

universe w w' v u

namespace FieldTheoryResults.Orbifold.Rigidity

variable {C : Type u} [Category.{v} C]

/-- The figure of the square `β` with the legs `γ`, framed by `f`, in a tetrahedron of the sign
`pos`: the legs before their ends, directed as those of the model, and the coupon, read upside
down in a negative tetrahedron. -/
def shownFigure (pos : Bool) (obj : Fin 4 → C) (cpn : Arrow C) (β : ℝ × ℝ → ℝ × ℝ × ℝ)
    (γ f : Fin 4 → ℝ → ℝ × ℝ × ℝ) : Figure C :=
  ({z | ∃ j, ∃ t ∈ Ico (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (γ j t, (a * outward (pos == isUpper j)) • deriv (γ j) t,
        b • f j t + c • deriv (γ j) t, obj j)},
    {(unitSquare.domRestrict fun q => β (q.1, if pos then q.2 else 1 - q.2), cpn)})

/-- The model shows its own piece. -/
theorem shownFigure_model (pos : Bool) (obj : Fin 4 → C) (cpn : Arrow C) :
    shownFigure pos obj cpn square leg legFraming = pieceFigure pos obj cpn :=
  rfl

/-- A moved piece has the moved figure. -/
theorem map_shownFigure {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {pos : Bool} {obj : Fin 4 → C} {cpn : Arrow C}
    {β β' : ℝ × ℝ → ℝ × ℝ × ℝ} {γ f γ' f' : Fin 4 → ℝ → ℝ × ℝ × ℝ}
    (hb : ∀ q ∈ unitSquare, F (β q) = β' q)
    (hl : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, F (γ j u) = γ' j u ∧
      fderiv ℝ F (γ j u) (deriv (γ j) u) = deriv (γ' j) u ∧
      fderiv ℝ F (γ j u) (f j u) = f' j u) :
    Figure.map F (shownFigure pos obj cpn β γ f) = shownFigure pos obj cpn β' γ' f' := by
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · have key : ∀ j, ∀ t ∈ Ico (0 : ℝ) 1, ∀ a b c : ℝ,
        (F (γ j t), fderiv ℝ F (γ j t) ((a * outward (pos == isUpper j)) • deriv (γ j) t),
          fderiv ℝ F (γ j t) (b • f j t + c • deriv (γ j) t), obj j) =
        (γ' j t, (a * outward (pos == isUpper j)) • deriv (γ' j) t,
          b • f' j t + c • deriv (γ' j) t, obj j) := fun j t ht a b c => by
      obtain ⟨h1, h2, h3⟩ := hl j t (Ico_subset_Icc_self ht)
      rw [map_smul, map_add, map_smul, map_smul, h1, h2, h3]
    constructor
    · rintro ⟨_, ⟨j, t, ht, a, ha, b, hb', c, rfl⟩, rfl⟩
      exact ⟨j, t, ht, a, ha, b, hb', c, key j t ht a b c⟩
    · rintro ⟨j, t, ht, a, ha, b, hb', c, rfl⟩
      exact ⟨_, ⟨j, t, ht, a, ha, b, hb', c, rfl⟩, key j t ht a b c⟩
  · show _ '' {_} = {_}
    rw [image_singleton]
    refine congrArg (fun w => ({(w, cpn)} : Set _)) (funext fun q => hb _ ⟨q.2.1, ?_⟩)
    show (if pos then (q : ℝ × ℝ).2 else 1 - (q : ℝ × ℝ).2) ∈ Icc (0 : ℝ) 1
    split
    · exact q.2.2
    · exact ⟨by linarith [q.2.2.2], by linarith [q.2.2.1]⟩

/-- **The piece of the model moved to a piece has the figure of that piece.** -/
theorem map_pieceFigure_of_moved {F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (pos : Bool) (obj : Fin 4 → C)
    (cpn : Arrow C) {β : ℝ × ℝ → ℝ × ℝ × ℝ} {γ f : Fin 4 → ℝ → ℝ × ℝ × ℝ}
    (hb : ∀ q ∈ unitSquare, F (square q) = β q)
    (hl : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, F (leg j u) = γ j u ∧
      fderiv ℝ F (leg j u) (deriv (leg j) u) = deriv (γ j) u ∧
      fderiv ℝ F (leg j u) (legFraming j u) = f j u) :
    Figure.map F (pieceFigure pos obj cpn) = shownFigure pos obj cpn β γ f :=
  map_shownFigure hb hl

variable [MonoidalCategory C] [RightRigidCategory C] {L : Type w} [Category.{w'} L]
  {obj : DecoratedSurface C → L}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {S S' : DecoratedSurface C} {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d : T.DualData C}

/-- **A graph that shows pieces to which the piece of the model moves has the map of the
system.** -/
theorem isGraphMap_of_shownPieces {n : ℤ} {e : V.carrier ≃ₜ V.carrier}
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
    {β : Fin T.card → ℝ × ℝ → ℝ × ℝ × ℝ} {γ f : Fin T.card → Fin 4 → ℝ → ℝ × ℝ × ℝ}
    (hmove : ∀ t, IsMovedTo square leg legFraming (β t) (γ t) (f t))
    (hreg : ∀ t, ∀ p ∈ β t '' unitSquare ∪ ⋃ j, γ t j '' Ico (0 : ℝ) 1,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ ((T.map e hB).chart t) p ∧
        (if T.positive t then Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation
          else -Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
            V.orientation ((T.map e hB).chart t) p)
    (G : CobordismGraph (S := S) (S' := S') V)
    (hG : G.figure =
      (⨆ t, Figure.image (𝓡∂ (2 + 1)) ((T.map e hB).chart t) (shownFigure (T.positive t)
        (fun j => d.obj (t, j)) (Arrow.mk (d.coupon t)) (β t) (γ t) (f t))) ⊔
      ⨆ (a) (b) (_ : T.mate a = some b ∧ T.outgoing a = true),
        Figure.image (𝓡∂ (2 + 1)) ((T.map e hB).sew a b) (crossFigure (d.obj a))) :
    d.IsGraphMap map n (map ⟨V, G, n⟩) := by
  choose F K hK hKo hid hdet hb hl using hmove
  refine isGraphMap_of_movedPieces hq hq' hin hout hd hsew hcol F
    (K := ⋃ t, K t) (isCompact_iUnion hK) (iUnion_subset hKo)
    (fun t p hp => hid t p fun h => hp (mem_iUnion.2 ⟨t, h⟩)) hdet (fun t p hp => hreg t _ ?_) G
    (hG.trans (congrArg (· ⊔ _) (iSup_congr fun t => congrArg _
      (map_pieceFigure_of_moved (F := F t) _ _ _ (fun q hq => (hb t q hq).1) (hl t)).symm)))
  rcases hp with ⟨q, hq, rfl⟩ | hp
  · exact Or.inl ⟨q, hq, ((hb t q hq).1).symm⟩
  · obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hp
    exact Or.inr (mem_iUnion.2 ⟨j, u, hu, (hl t j u (Ico_subset_Icc_self hu)).1.symm⟩)

end FieldTheoryResults.Orbifold.Rigidity

end
