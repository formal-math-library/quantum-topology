/-
The chain of closed surfaces whose join is among the values at rectangles.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedTheta
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ValuesJoins

/-!
# The chain of a join among the values

Closed surfaces joined to their retracts by the natural paths of values have the chain whose paths
are constant and whose rows are the values of the surfaces of the retracts.  The cell of this chain
at a member has the class of the path of its join, and at a closed cell with strict ends that path
is the side of the values over the interval of the line of the cell, so on the long face of a cut
member it is that of the member.

## Main results

* `FusionFieldTheory.CosliceTwo.ChainData.arrow_chainCell`: **chains with constant paths.**
* `FusionFieldTheory.CosliceTwo.exists_valuesChain`: **the chain of the join.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CartesianMonoidalCategory (lift fst snd toUnit toUnit_unique)
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)
open FusionFieldTheory.Handles (moveCell memberPath)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

namespace ChainData

variable {Y E G U : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {W W₀ : SSet.{0}}
  {T : RectangleMaps E W ⦋1⦌} {w : E ⟶ Y} {x : 𝟙_ _ ⟶ E} {i : U ⟶ G} {c : E ⟶ G} {p₀ : W ⟶ W₀}
  {S₀ : RectangleMaps G W₀ ⦋1⦌} (D : ChainData T w x i c p₀ S₀)
  {H : HigherCat.decalage (firstLine.op ⋙ Y) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    firstLine.op ⋙ Y} (hH : IsHead H) {μ : levelPoint (stepSpace Y) 0}
  (hμ : markOfMap (x ≫ w) = μ) {hW : IsMarked (pinnedMark (stepSpace Y))} {a : MarkedBicat hW}
  (ha : μ = a.mark)

/-- **With constant paths the cell of the chain has the class of the path of the join.** -/
theorem arrow_chainCell (hp : D.path = w ≫ constPaths Y) {d : W _⦋0⦌} {f : a ⟶ a}
    (hf : f.edge = (pinnedSide hH (D.hasVertices_values hμ)).app (op ⦋0⦌) d) :
    HoPoint.arrow (hZ := hW.isPinned.segal 1) (D.chainCell hH hμ ha hf) =
      (pathArrow (memberPath (D.joinHomotopy hH hμ) d)).map (constMap _) := by
  have key : ∀ {p q r : HoPoint (hW.isPinned.segal 1)} (e : p = q) (u : p ⟶ q) (v : q ⟶ r),
      u = eqToHom e → HoPoint.arrow (u ≫ v) = HoPoint.arrow v := by
    rintro p q r rfl u v rfl
    simp
  have hread : pinnedSide hH (D.hasVertices_read hμ) = pinnedSide hH (D.hasVertices_values hμ) := by
    refine pinnedSide_congr hH _ _ fun f g h ↦ congrArg (T.map f g h ≫ ·) ?_
    rw [← D.path_end, hp, Category.assoc, constPaths_eval, Category.comp_id]
  have hconst : memberPath (D.pathHomotopy hH hμ) d =
      SSet.const ((pinnedSide hH (D.hasVertices_values hμ)).app (op ⦋0⦌) d) := by
    refine Eq.trans ?_ (SSet.const_comp (X := Δ[1]) d _)
    refine (comp_pinnedSide hH _ _).trans (Eq.trans ?_ (comp_pinnedSide hH _ _).symm)
    refine pinnedSide_congr hH _ _ fun f g h ↦ ?_
    change lift _ _ ≫ MonoidalClosed.uncurry (T.map f g h ≫ D.path.app _) = _ ≫ _
    rw [hp, NatTrans.comp_app, ← Category.assoc (T.map f g h), MonoidalClosed.uncurry_natural_left]
    change lift _ _ ≫ _ ◁ _ ≫ MonoidalClosed.uncurry (MonoidalClosed.curry (snd _ _)) = _
    rw [MonoidalClosed.uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd_assoc]
    rfl
  refine (key ?_ _ _ ?_).trans (HoPoint.arrow_pathCell _ _ _)
  · exact congrArg HoPoint.mk (hf.trans
      (congrArg (fun t ↦ t.app (op ⦋0⦌) d) hread).symm)
  · exact HoPoint.pathCell_eq_eqToHom hconst _ _ _

end ChainData

section Values

variable {Z : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}

/-- **The chain of the join among the values**: constant paths, rows the values of the surfaces
of the retracts, and on a closed cell with strict ends the join of the natural paths at its line. -/
theorem exists_valuesChain (hY : Canon.IsInjectivelyFibrant Y)
    {w : endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀)) ⟶ Y}
    {r : familyEdges (modelFamily (baseFamily (firstTwo.obj Z))) ⟶ Y}
    (hw : SameClass w (endsBase z₀ ≫ r))
    {P P' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} {F : P ⟶ P'} {s : P' ⟶ P}
    (hs : s ≫ F = 𝟙 P')
    (hs₀ : F.app ((0 : ℕ) : SegalGamma) ≫ s.app ((0 : ℕ) : SegalGamma) = 𝟙 _)
    {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
    {x : 𝟙_ _ ⟶ endsDomain Z 1 (totalPoint Z 1 (totalUnitPoint z₀))}
    (hx : markOfMap x = (surfaceData p).point (𝟙 ⦋0⦌) (𝟙 ⦋0⦌) (isBelow_self _))
    {g : lineDiagram (gammaUnit P) ⟶ surfaces Z 1 (totalUnitPoint z₀)}
    (hgU : unitLines (gammaUnit P) ≫ g = toUnit _ ≫ pointFromZero p)
    {j : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
      (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌)}
    (hj : ∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z 1 (totalUnitPoint z₀)).map i.op = SSet.const p)
    {k : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
      (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌) ⊗
        (𝟙_ (SimplexCategoryᵒᵖ ⥤ SSet.{0})).obj (op ⦋0⦌)}
    (hk : j ≫ valueEnds (surfaces Z 1 (totalUnitPoint z₀)) =
      k ≫ ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌)))
    {D : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⊗ Δ[1] ⟶
      hoPullback (valueEnds (surfaces Z 1 (totalUnitPoint z₀)))
        ((pointFromZero p).app (op ⦋0⦌) ⊗ₘ (pointFromZero p).app (op ⦋0⦌))}
    (hD₀ : SSet.ι₀ ≫ D = toRelTwo (gammaUnit P) ≫ relTwoRead g (toUnit _) hgU)
    (hD₁ : SSet.ι₁ ≫ D = hoPullback.lift hk)
    (hD : ∀ {W : SSet.{0}} (c : W ⟶ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)))
      (y : W ⟶ (relHom (gammaUnit P)).obj (op (lineLevel ⦋1⦌)))
      (a : W ⟶ ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
        ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
      (ha : y ≫ lineEnds (gammaUnit P) = a ≫ ((relUnit (gammaUnit P)).app
        (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit P)).app (op (lineLevel ⦋0⦌)))),
      c ≫ toRelTwo (gammaUnit P) = hoPullback.lift ha →
        c ▷ Δ[1] ≫ D = fst _ _ ≫ c ≫ toRelTwo (gammaUnit P) ≫ relTwoRead g (toUnit _) hgU)
    (h : SameClass (g ≫ baseLines z₀) (gammaLines F ≫ gammaLines s ≫ g ≫ baseLines z₀)) :
    ∃ (q : lineDiagram (gammaUnit P) ⟶ Canon.pathDiagram (values Y))
      (K : ChainData (surfaceMaps j) w x (x ≫ w) w
        ((closedCellsMap 2 (n := 0) F).app (op (zeroIndex 0)))
        ((surfaceMaps ((closedCellsMap 2 (n := 0) s).app (op (zeroIndex 0)) ≫ j)).postcomp w)),
      q ≫ Canon.pathDiagram.eval _ 0 = g ≫ surfaceValues w ∧
        q ≫ Canon.pathDiagram.eval _ 1 = (gammaLines (F ≫ s) ≫ g) ≫ surfaceValues w ∧
        gammaLines s ≫ q = (gammaLines s ≫ g ≫ surfaceValues w) ≫ constPaths _ ∧
        K.read = 𝟙 Y ∧ K.path = w ≫ constPaths Y ∧
        ∀ (c : ((closedCells 2 (n := 0) P).obj (op (zeroIndex 0))) _⦋0⦌)
          (y : ((relHom (gammaUnit P)).obj (op (lineLevel ⦋1⦌))) _⦋0⦌)
          (a : Δ[0] ⟶ ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
            ((P.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
          (ha : SSet.const y ≫ lineEnds (gammaUnit P) = a ≫ ((relUnit (gammaUnit P)).app
            (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit P)).app (op (lineLevel ⦋0⦌)))),
          (SSet.const c : Δ[0] ⟶ _) ≫ toRelTwo (gammaUnit P) = hoPullback.lift ha →
            ∀ {H : HigherCat.decalage (firstLine.op ⋙ Y) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
                firstLine.op ⋙ Y} (hH : IsHead H) {μ : levelPoint (stepSpace Y) 0}
              (hμ : markOfMap (x ≫ w) = μ) (hR : (pathMaps q y).HasVertices fun _ ↦ μ),
              memberPath (K.joinHomotopy hH hμ) c = pinnedSide hH hR := by
  obtain ⟨q, L, hq₀, hq₁, hqs, -, hL₀, hL₁, hLv, hL⟩ :=
    exists_valuesJoin hY hw hs hs₀ hgU hk hD₀ hD₁ hD h
  have hm : ∀ {W : SSet.{0}}, (SSet.const ((w.app _).app (op ⦋0⦌)
      ((surfaceData p).point (𝟙 _) (𝟙 _) (isBelow_self _))) : W ⟶ _) =
        toUnit W ≫ (x ≫ w).app (op (pairIndex ⦋0⦌ ⦋0⦌)) := fun {W} ↦ by
    rw [toUnit_comp_point, ← hx]
    rfl
  let K : ChainData (surfaceMaps j) w x (x ≫ w) w
      ((closedCellsMap 2 (n := 0) F).app (op (zeroIndex 0)))
      ((surfaceMaps ((closedCellsMap 2 (n := 0) s).app (op (zeroIndex 0)) ≫ j)).postcomp w) :=
    { point_vertex := fun v ↦ (surfaceMaps_self hj v).trans (by rw [toUnit_comp_point, ← hx])
      read := 𝟙 Y
      read_unit := by
        rw [Category.comp_id, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
      path := w ≫ constPaths Y
      path_start := by rw [Category.assoc, constPaths_eval, Category.comp_id]
      path_end := by rw [Category.assoc, constPaths_eval]
      path_point := (Category.assoc _ _ _).symm
      join := L
      join_start := fun f g h ↦ hL₀ f g h
      join_end := fun f g h ↦ hL₁ f g h
      join_vertex := fun v ↦ ⟨toUnit _, (hLv v).trans hm⟩
      rows_vertex := fun v ↦ ⟨toUnit _, by
        refine Eq.trans ?_ hm
        refine (congrArg (· ≫ w.app _) (surfaceMaps_self (j := _ ≫ j) (p := p)
          (fun i ↦ by rw [Category.assoc, hj, SSet.comp_const]) v)).trans (SSet.const_comp _ _)⟩ }
  refine ⟨q, K, hq₀, hq₁, hqs, rfl, rfl, fun c y a ha hc H hH μ hμ hR ↦ ?_⟩
  refine (comp_pinnedSide hH _ _).trans (pinnedSide_congr hH _ _ fun f f' hb ↦ ?_)
  change lift _ _ ≫ L.map f f' hb ≫ 𝟙 _ = _
  rw [Category.comp_id]
  exact hL c y a ha hc f f' hb

end Values

end FusionFieldTheory.CosliceTwo
