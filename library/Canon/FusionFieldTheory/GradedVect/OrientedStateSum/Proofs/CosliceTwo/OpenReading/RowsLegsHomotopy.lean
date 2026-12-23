/-
One homotopy from sides of values to the rows of lines on the leg of units.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubHeads
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubHomotopy
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubProducer

/-!
# From sides of values to rows on the leg

Let a family of values of length one in a hub come, relative to strict lines of lines, from values
of lines which carry units into units and are homotopic to the rows of given lines.  Let edges of
the hub with ends on the leg of units have as paths those of a head of the diagram of these
values, as arrows on pinned sides do (`toLegsHom_of_pins`).  Then one homotopy of edges with ends
on the leg moves them to the given lines, and on strict lines of lines its edges are those of one
homotopy natural in the length.  That homotopy gives the
paths of values over longer lines, by `exists_rowValuesPath`.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_rowsLegsHomotopy`: **the homotopy.**
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace HomotopicalAlgebra
open CartesianMonoidalCategory (lift fst snd toUnit)
open FusionFieldTheory.Codiagonal (IsBelow)
open FusionFieldTheory.Converse (LoopsConnected)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Up Xp : NUpleSimplicialSpace.{0} 2} {uP : Up ⟶ Xp} [IsSplitMono uP]
  {U X : NUpleSimplicialSpace.{0} 3} (u : U ⟶ X)

/-- **The homotopy from sides of values to rows.** See the module's doc. -/
theorem exists_rowsLegsHomotopy (kU : ∀ K, SSet.KanComplex (U.obj K))
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (hY : Canon.IsInjectivelyFibrant (hubPairs u))
    [Fibration (valueEnds (lineDiagram (truncatedMap u)))]
    (hL : ∀ w : (U.curry _⦋1⦌).Obj, LoopsConnected (relHom u).core (objMap (relUnit u) w))
    (hu : HigherCat.IsWeakEquivalence (hubDegenerate u))
    (hV : Canon.IsInjectivelyFibrant (unitLineDiagram (truncated U)))
    (cV : ∀ a, HigherCat.IsWeakEquivalence
      (toUnit (((truncated U).curry _⦋1⦌).obj (op (lineLevel a)))))
    (cP : ∀ a, HigherCat.IsWeakEquivalence (toUnit ((Up.curry _⦋1⦌).obj (op (lineLevel a)))))
    (w₀ : ((Up.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌)
    -- values of lines in the class of rows
    {R : lineDiagram uP ⟶ values (hubPairs u)}
    {r : unitLineDiagram Up ⟶ unitLineDiagram (truncated U)}
    (hR : unitLines uP ≫ R = r ≫ unitLines (truncatedMap u) ≫ hubRows u)
    {Λ : lineDiagram uP ⟶ lineDiagram (truncatedMap u)}
    {b : unitLineDiagram Up ⟶ unitLineDiagram (truncated U)}
    (hΛ : unitLines uP ≫ Λ = b ≫ unitLines (truncatedMap u))
    (hsame : SameClass R (Λ ≫ hubRows u))
    -- lines of lines, strict on a part
    {P W : SSet.{0}} (i : P ⟶ W) [Mono i] (c : W ⟶ relTwo uP)
    {x : P ⟶ (relHom uP).obj (op (lineLevel ⦋1⦌))}
    {a : P ⟶ (Up.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗ (Up.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))}
    (hx : x ≫ lineEnds uP = a ≫ ((relUnit uP).app (op (lineLevel ⦋0⦌)) ⊗ₘ
      (relUnit uP).app (op (lineLevel ⦋0⦌))))
    (hi : i ≫ c = hoPullback.lift hx)
    -- their values of length one
    {j : W ⟶ (values (hubPairs u)).obj (op ⦋1⦌)}
    {k : W ⟶ (unitLineDiagram (truncated U)).obj (op ⦋0⦌) ⊗
      (unitLineDiagram (truncated U)).obj (op ⦋0⦌)}
    (hj : j ≫ valueEnds (values (hubPairs u)) =
      k ≫ ((unitLines (truncatedMap u) ≫ hubRows u).app (op ⦋0⦌) ⊗ₘ
        (unitLines (truncatedMap u) ≫ hubRows u).app (op ⦋0⦌)))
    (D : W ⊗ Δ[1] ⟶ hoPullback (valueEnds (values (hubPairs u)))
      ((unitLines (truncatedMap u) ≫ hubRows u).app (op ⦋0⦌) ⊗ₘ
        (unitLines (truncatedMap u) ≫ hubRows u).app (op ⦋0⦌)))
    (hD₀ : SSet.ι₀ ≫ D = c ≫ relTwoRead R r hR) (hD₁ : SSet.ι₁ ≫ D = hoPullback.lift hj)
    (hDi : i ▷ Δ[1] ≫ D = fst _ _ ≫ i ≫ c ≫ relTwoRead R r hR)
    -- the values as those of a diagram read in the hub, and arrows on their sides
    {C : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (ψ : C ⟶ hubPairs u)
    (hC : HigherCat.IsWeakEquivalence
      ((firstLine.op ⋙ C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op))
    {H : HigherCat.decalage (firstLine.op ⋙ C) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      firstLine.op ⋙ C} (hH : IsHead H)
    (hc : ∀ a : SimplexCategoryᵒᵖ, (firstLine.op ⋙ C).map
        (SimplexCategory.const (shiftUp.obj a.unop) ⦋0⦌ 0).op ▷ Δ[1] ≫ H.app a =
      fst _ _ ≫ (firstLine.op ⋙ C).map (SimplexCategory.const a.unop ⦋0⦌ 0).op)
    {S : RectangleMaps C W ⦋1⦌}
    (hS : ∀ {p q : SimplexCategory} (f : p ⟶ ⦋1⦌) (g : q ⟶ ⦋1⦌) (h : IsBelow f g),
      j ≫ valueRect (hubPairs u) f g h = S.map f g h ≫ ψ.app _)
    (a₀ : W ⟶ hubLegEdges u)
    (hfst : a₀ ≫ hoPullback.fst _ _ =
      S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌) (isBelow_lastVertex _) ≫
        levelReading (hubReading ψ) ⦋1⦌)
    (hsnd : a₀ ≫ hoPullback.snd _ _ = k ≫ (unitLeg U ⊗ₘ unitLeg U))
    (hpath : a₀ ≫ hoPullback.path _ _ = pairPaths fun v ↦
      S.map (headRect v) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (isBelow_headRect v) ≫
        MonoidalClosed.curry ((β_ _ _).hom ≫ H.app (op ⦋0⦌) ≫
          levelReading (hubReading ψ) ⦋0⦌)) :
    ∃ (H' : lineDiagram uP ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ values (hubPairs u))
      (K : unitLineDiagram Up ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ unitLineDiagram (truncated U)),
      Functor.whiskerRight (unitLines uP) (tensorRight (Δ[1] : SSet.{0})) ≫ H' =
          K ≫ unitLines (truncatedMap u) ≫ hubRows u ∧
        (∀ n, SSet.ι₀ ≫ H'.app n = R.app n) ∧
        (∀ n, SSet.ι₁ ≫ H'.app n = (Λ ≫ hubRows u).app n) ∧
        (∀ n, SSet.ι₀ ≫ K.app n = r.app n) ∧ (∀ n, SSet.ι₁ ≫ K.app n = b.app n) ∧
        ∃ G : W ⊗ Δ[1] ⟶ hubLegEdges u,
          SSet.ι₀ ≫ G = a₀ ∧
          SSet.ι₁ ≫ G = c ≫ relTwoRead Λ b hΛ ≫ lineLeg u ∧
          i ▷ Δ[1] ≫ G ≫ hoPullback.fst _ _ = x ▷ Δ[1] ≫ H'.app (op ⦋1⦌) ≫ valueEdge u := by
  obtain ⟨H', K, hHK, hH₀, hH₁, hK₀, hK₁⟩ := exists_hubRowsHomotopy u kU kX hY hL hV cV cP w₀ hR
    (show unitLines uP ≫ Λ ≫ hubRows u = b ≫ unitLines (truncatedMap u) ≫ hubRows u by
      rw [reassoc_of% hΛ]) hsame
  refine ⟨H', K, hHK, hH₀, hH₁, hK₀, hK₁, ?_⟩
  obtain ⟨h, hh, hhs, M, hM₀, hM₁, hM⟩ := exists_hubHeadHomotopy u ψ kU kX hu hC hH hc
  let y : Fin 2 → (W ⟶ C.obj (op (Codiagonal.pairIndex ⦋1⦌ ⦋0⦌))) := fun v ↦
    S.map (headRect v) (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) (isBelow_headRect v)
  obtain ⟨G, hG₀, hG₁, hGi, -⟩ := exists_hubLegsHomotopy u kU kX hY i c hx hi H' K hHK hR hH₀ hK₀
    hΛ hH₁ hK₁ hj D hD₀ hD₁ hDi hh hhs hM₀ hM₁ hM y
    (fun v ↦ (hS _ _ _).symm)
    a₀
    (hfst.trans (Eq.trans ((congrArg (_ ≫ ·) (levelReading_hubReading ψ ⦋1⦌)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ hubCell u ⦋1⦌) (hS _ _ _).symm)))
        (Category.assoc _ _ _)))
    hsnd
    hpath
  exact ⟨G, hG₀, hG₁, hGi⟩

end FusionFieldTheory.CosliceTwo
