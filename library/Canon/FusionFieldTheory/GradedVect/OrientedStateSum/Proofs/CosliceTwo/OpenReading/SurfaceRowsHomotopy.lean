/-
The homotopy from sides of values of natural surfaces to the rows of lines on the leg of units.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowsLegsHomotopy
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ValuesOnUnits

/-!
# Natural surfaces and rows on the leg

Let natural surfaces of lines lie, in the base, in the class of given lines moved by the unit, and
let values at the rectangles be strict at the point of these surfaces and in the class of the base
values.  Read in a hub below that of the target, the surfaces then send units to one unit line and
their values are in the class of the rows of the given lines.  So one homotopy moves edges on the
sides of these values to any lines whose rows are in that class, naturally in the length on strict
lines of lines.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_surfaceRowsHomotopy`: **the homotopy.**
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace HomotopicalAlgebra
open CartesianMonoidalCategory (lift fst snd toUnit)
open FusionFieldTheory.Codiagonal (IsBelow)
open FusionFieldTheory.Converse (LoopsConnected)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Up Xp : NUpleSimplicialSpace.{0} 2} {uP : Up ⟶ Xp} [IsSplitMono uP]
  {U X : NUpleSimplicialSpace.{0} 3} (u : U ⟶ X)

/-- **The homotopy of natural surfaces to rows on the leg.** See the module's doc. -/
theorem exists_surfaceRowsHomotopy (kU : ∀ K, SSet.KanComplex (U.obj K))
    (kX : ∀ K, SSet.KanComplex (X.obj K)) (hY : Canon.IsInjectivelyFibrant (hubPairs u))
    [Fibration (valueEnds (lineDiagram (truncatedMap u)))]
    (hL : ∀ w : (U.curry _⦋1⦌).Obj, LoopsConnected (relHom u).core (objMap (relUnit u) w))
    (hu : HigherCat.IsWeakEquivalence (hubDegenerate u))
    (hV : Canon.IsInjectivelyFibrant (unitLineDiagram (truncated U)))
    (cV : ∀ a, HigherCat.IsWeakEquivalence
      (toUnit (((truncated U).curry _⦋1⦌).obj (op (lineLevel a)))))
    (cP : ∀ a, HigherCat.IsWeakEquivalence (toUnit ((Up.curry _⦋1⦌).obj (op (lineLevel a)))))
    (w₀ : ((Up.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌)
    -- the map of the base to the target and the base values
    (α : (HigherCat.Bridge.ofGammaSpace Z).obj ((0 : ℕ) : SegalGamma) ⟶ U)
    (β : (HigherCat.Bridge.ofGammaSpace Z).obj ((1 : ℕ) : SegalGamma) ⟶ X)
    (hαβ : (HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (1 : ℕ)) ≫ β = α ≫ u)
    (hαβ' : truncatedMap ((HigherCat.Bridge.ofGammaSpace Z).map (SegalGamma.unitHom (1 : ℕ))) ≫
      truncatedMap β = truncatedMap α ≫ truncatedMap u)
    {C : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (val : endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ⟶ C) (ψ₀ : C ⟶ hubCells Z 1)
    {rd : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ hubCells Z 1}
    (hrd : SameClass
      (baseClosedUnit Z ≫ familyEdgesMap (modelFamilyUnit (baseFamily (firstTwo.obj Z))) ≫ rd)
      (baseClosedHub Z))
    (hval : SameClass (val ≫ ψ₀) (endsBase z₀ ≫ rd))
    -- natural surfaces, strict at a point
    {g : lineDiagram uP ⟶ surfaces Z 1 (totalUnitPoint z₀)}
    {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
    (hgU : unitLines uP ≫ g = toUnit _ ≫ pointFromZero p)
    (v : ((U.curry _⦋1⦌).obj (hubPlace.op.obj (op (zeroIndex 2)))) _⦋0⦌)
    (hp : ((surfacePointOf p ≫ val) ≫ ψ₀ ≫ Functor.whiskerLeft hubPlace.op
        (relHomMap α β hαβ)).app (op (zeroIndex 2)) =
      SSet.const (((relUnit u).app (hubPlace.op.obj (op (zeroIndex 2)))).app (op ⦋0⦌) v))
    {s : lineDiagram uP ⟶ lineDiagram (gammaUnit (firstTwo.obj Z))}
    (hs : SameClass (g ≫ baseLines z₀) (s ≫ baseUnitLines Z))
    {Λ : lineDiagram uP ⟶ lineDiagram (truncatedMap u)}
    {b : unitLineDiagram Up ⟶ unitLineDiagram (truncated U)}
    (hΛ : unitLines uP ≫ Λ = b ≫ unitLines (truncatedMap u))
    (hsame : SameClass (s ≫ lineDiagramMap (truncatedMap α) (truncatedMap β) hαβ' ≫ hubRows u)
      (Λ ≫ hubRows u))
    -- lines of lines, strict on a part, and their strict surfaces
    {P W : SSet.{0}} (i : P ⟶ W) [Mono i] (c : W ⟶ relTwo uP)
    {x : P ⟶ (relHom uP).obj (op (lineLevel ⦋1⦌))}
    {a : P ⟶ (Up.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗ (Up.curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))}
    (hx : x ≫ lineEnds uP = a ≫ ((relUnit uP).app (op (lineLevel ⦋0⦌)) ⊗ₘ
      (relUnit uP).app (op (lineLevel ⦋0⦌))))
    (hi : i ≫ c = hoPullback.lift hx)
    {js : W ⟶ (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌)}
    {ks : W ⟶ (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌) ⊗
      (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌)}
    (hks : js ≫ valueEnds (surfaces Z 1 (totalUnitPoint z₀)) =
      ks ≫ ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌)))
    (D : W ⊗ Δ[1] ⟶ hoPullback (valueEnds (surfaces Z 1 (totalUnitPoint z₀)))
      ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌)))
    (hD₀ : SSet.ι₀ ≫ D = c ≫ relTwoRead g (toUnit _) hgU)
    (hD₁ : SSet.ι₁ ≫ D = hoPullback.lift hks)
    (hDi : i ▷ Δ[1] ≫ D = fst _ _ ≫ i ≫ c ≫ relTwoRead g (toUnit _) hgU)
    -- edges on the sides of their values
    (hC : HigherCat.IsWeakEquivalence
      ((firstLine.op ⋙ C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op))
    {H : HigherCat.decalage (firstLine.op ⋙ C) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      firstLine.op ⋙ C} (hH : IsHead H)
    (hc : ∀ a : SimplexCategoryᵒᵖ, (firstLine.op ⋙ C).map
        (SimplexCategory.const (shiftUp.obj a.unop) ⦋0⦌ 0).op ▷ Δ[1] ≫ H.app a =
      fst _ _ ≫ (firstLine.op ⋙ C).map (SimplexCategory.const a.unop ⦋0⦌ 0).op)
    (a₀ : W ⟶ hubLegEdges u)
    (hfst : a₀ ≫ hoPullback.fst _ _ =
      ((surfaceMaps js).postcomp val).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)
          (isBelow_lastVertex _) ≫
        levelReading (hubReading (ψ₀ ≫ Functor.whiskerLeft hubPlace.op (relHomMap α β hαβ))) ⦋1⦌)
    (hsnd : ∀ q : (consFunctor 1).obj (⦋0⦌, zeroIndex 1) ⟶ hubPlace.obj (zeroIndex 2),
      a₀ ≫ hoPullback.snd _ _ =
        lift (SSet.const (((U.curry.obj (op ⦋1⦌)).map q.op).app (op ⦋0⦌) v))
          (SSet.const (((U.curry.obj (op ⦋1⦌)).map q.op).app (op ⦋0⦌) v)))
    (hpath : a₀ ≫ hoPullback.path _ _ = pairPaths fun l ↦
      ((surfaceMaps js).postcomp val).map (headRect l) (SimplexCategory.const ⦋0⦌ ⦋1⦌ l)
          (isBelow_headRect l) ≫
        MonoidalClosed.curry ((β_ _ _).hom ≫ H.app (op ⦋0⦌) ≫
          levelReading (hubReading (ψ₀ ≫ Functor.whiskerLeft hubPlace.op (relHomMap α β hαβ)))
            ⦋0⦌)) :
    ∃ (H' : lineDiagram uP ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ values (hubPairs u))
      (G : W ⊗ Δ[1] ⟶ hubLegEdges u),
      (∀ n, SSet.ι₀ ≫ H'.app n = (g ≫ surfaceValues ((val ≫ ψ₀) ≫
        Functor.whiskerLeft hubPlace.op (relHomMap α β hαβ))).app n) ∧
      (∀ n, SSet.ι₁ ≫ H'.app n = (Λ ≫ hubRows u).app n) ∧
      SSet.ι₀ ≫ G = a₀ ∧
      SSet.ι₁ ≫ G = c ≫ relTwoRead Λ b hΛ ≫ lineLeg u ∧
      i ▷ Δ[1] ≫ G ≫ hoPullback.fst _ _ = x ▷ Δ[1] ≫ H'.app (op ⦋1⦌) ≫ valueEdge u := by
  let φ := Functor.whiskerLeft hubPlace.op (relHomMap α β hαβ)
  let w : endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ⟶ hubPairs u := (val ≫ ψ₀) ≫ φ
  let sv := surfaceValues w
  have hw : surfacePointOf p ≫ w = (surfacePointOf p ≫ val) ≫ ψ₀ ≫ φ := by
    simp only [w, φ, Category.assoc]
  obtain ⟨ze, hze, hleg⟩ := exists_unitLine_of_strictPoint u w p v
    ((NatTrans.congr_app hw (op (zeroIndex 2))).trans hp)
  let R : lineDiagram uP ⟶ values (hubPairs u) := g ≫ sv
  let r : unitLineDiagram Up ⟶ unitLineDiagram (truncated U) := toUnit _ ≫ pointFromZero ze
  have hR : unitLines uP ≫ R = r ≫ unitLines (truncatedMap u) ≫ hubRows u := by
    simp only [R, r, sv]
    rw [← Category.assoc, hgU, Category.assoc, hze, Category.assoc]
  let k := ks ≫ ((pointFromZero ze).app (op ⦋0⦌) ⊗ₘ (pointFromZero ze).app (op ⦋0⦌))
  have hze₀ : (pointFromZero p).app (op ⦋0⦌) ≫ sv.app (op ⦋0⦌) =
      (pointFromZero ze).app (op ⦋0⦌) ≫ (unitLines (truncatedMap u) ≫ hubRows u).app (op ⦋0⦌) :=
    NatTrans.congr_app hze (op ⦋0⦌)
  have hj : (js ≫ sv.app (op ⦋1⦌)) ≫ valueEnds (values (hubPairs u)) =
      k ≫ ((unitLines (truncatedMap u) ≫ hubRows u).app (op ⦋0⦌) ⊗ₘ
        (unitLines (truncatedMap u) ≫ hubRows u).app (op ⦋0⦌)) :=
    strict_square hks (lift_comp_tensorHom (sv.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (sv.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) (tensorHom_comp_congr hze₀)
  let vr := valueRead sv (pointFromZero ze) hze
  have hread : relTwoRead g (toUnit _) hgU ≫ vr = relTwoRead R r hR :=
    relTwoRead_valueRead g _ hgU sv (pointFromZero ze) hze hR
  have hD₀' : SSet.ι₀ ≫ D ≫ vr = c ≫ relTwoRead R r hR := by
    rw [reassoc_of% hD₀, hread]
  have hD₁' : SSet.ι₁ ≫ D ≫ vr = hoPullback.lift hj := by
    rw [reassoc_of% hD₁]
    exact hoPullback.lift_map _ _ _ _ _ _
  have hDi' : i ▷ Δ[1] ≫ D ≫ vr = fst _ _ ≫ i ≫ c ≫ relTwoRead R r hR := by
    rw [reassoc_of% hDi, hread]
  obtain ⟨H', -, -, hH₀, hH₁, -, -, G, hG₀, hG₁, hGi⟩ := exists_rowsLegsHomotopy u kU kX hY hL hu hV
    cV cP w₀ hR hΛ
    ((sameClass_surfaceValues_hubRows z₀ α β hαβ hαβ' hY hrd hval hs).trans hsame)
    i c hx hi hj (D ≫ vr) hD₀' hD₁' hDi' (ψ₀ ≫ φ) hC hH hc (S := (surfaceMaps js).postcomp val)
    (fun {m n} f e he ↦ by
      rw [comp_valueRect, rectangleValues_surfaceValues]
      simp [RectangleMaps.postcomp, w])
    a₀ hfst (by
      let q : (consFunctor 1).obj (⦋0⦌, zeroIndex 1) ⟶ hubPlace.obj (zeroIndex 2) :=
        fun l ↦ SimplexCategory.const _ _ 0 ≫ eqToHom (by fin_cases l <;> rfl)
      rw [hsnd q, ← hleg q]
      simp only [k, Category.assoc, tensorHom_comp_tensorHom, pointFromZero_app]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
        simp only [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_snd,
          SSet.const_comp]
      · erw [Category.assoc, CartesianMonoidalCategory.tensorHom_fst, ← Category.assoc,
          SSet.comp_const]
      · erw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd, ← Category.assoc,
          SSet.comp_const])
    hpath
  exact ⟨H', G, hH₀, hH₁, hG₀, hG₁, hGi⟩

end FusionFieldTheory.CosliceTwo
