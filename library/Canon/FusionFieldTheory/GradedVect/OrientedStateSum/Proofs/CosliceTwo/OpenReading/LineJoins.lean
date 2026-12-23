/-
Joins of lines with ends at units, as values at the rectangles over a cylinder.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SideFamily

/-!
# Joins of lines

Lines with ends at units which agree as lines of lines are joined, as a whole, by values at the
rectangles over a cylinder of parameters, which stay within the units at the vertices.  When the
second lines come from a space of parameters of fewer data, so do the values at that end.  Strict
surfaces of the levels give such lines of the base family, with the values of the surfaces.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_lineMaps_unit`: the vertices are within the units.
* `FusionFieldTheory.CosliceTwo.exists_lineJoin`: **the join.**
* `FusionFieldTheory.CosliceTwo.exists_surfaceJoin`: **surfaces joined to lines of the base.**
* `FusionFieldTheory.CosliceTwo.exists_closedJoin`: **closed cells joined to strict lines.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace HigherCat.Bridge
open CobordismLow.Local (IsTarget)
open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} {W : SSet.{0}}

/-- When the ends of lines are units, their values at the vertices are within the units. -/
theorem exists_lineMaps_unit {x : W ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel ⦋1⦌))}
    {a : W ⟶ (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
      (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))}
    (ha : x ≫ lineEnds (familyObjUnit T) =
      a ≫ ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)))) (v : ⦋0⦌ ⟶ ⦋1⦌) :
    ∃ l, (lineMaps x).map v v (isBelow_self v) = l ≫ (familyUnit (modelFamily T)).app _ := by
  obtain ⟨b, hb⟩ := exists_lineMaps_self ha v
  exact ⟨_, hb.trans ((Category.assoc _ _ _).trans
    ((congrArg (b ≫ ·) relUnit_pointRestrict).trans (Category.assoc _ _ _).symm))⟩

/-- **The join of lines with ends at units**: values at the rectangles over the cylinder from the
first lines to the second, pulled back from their parameters, within units at the vertices. -/
theorem exists_lineJoin (hT : ∀ n, IsTarget (T.obj n)) {W₀ : SSet.{0}} (p₀ : W ⟶ W₀)
    {x : W ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel ⦋1⦌))}
    {x₀ : W₀ ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel ⦋1⦌))}
    {a a' : W ⟶ (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
      (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))}
    (ha : x ≫ lineEnds (familyObjUnit T) =
      a ≫ ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))))
    (ha' : (p₀ ≫ x₀) ≫ lineEnds (familyObjUnit T) =
      a' ≫ ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))))
    (h : HomotopyClass.mk (hoPullback.lift ha : W ⟶ relTwo (familyObjUnit T)) =
      HomotopyClass.mk (hoPullback.lift ha')) :
    ∃ L : RectangleMaps (familyEdges (modelFamily T)) (Δ[1] ⊗ W) ⦋1⦌,
      (∀ {k l : SimplexCategory} (f : k ⟶ ⦋1⦌) (g : l ⟶ ⦋1⦌) (hb : IsBelow f g),
        pathSpace.incl W 0 ≫ L.map f g hb = (lineMaps x).map f g hb) ∧
      (∀ {k l : SimplexCategory} (f : k ⟶ ⦋1⦌) (g : l ⟶ ⦋1⦌) (hb : IsBelow f g),
        pathSpace.incl W 1 ≫ L.map f g hb = ((lineMaps x₀).precomp p₀).map f g hb) ∧
      ∀ v, ∃ l, L.map v v (isBelow_self v) = l ≫ (familyUnit (modelFamily T)).app _ := by
  obtain ⟨G, d, hG₀, hG₁, hG, -, -⟩ := exists_lineHomotopy hT ha ha' h
  let B : (Δ[1] : SSet.{0}) ⊗ W ⟶ W ⊗ Δ[1] := (β_ _ _).hom
  have h₀ : pathSpace.incl W 0 ≫ B = SSet.ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [B, SSet.ι₀, pathSpace.incl]
  have h₁ : pathSpace.incl W 1 ≫ B = SSet.ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [B, SSet.ι₁, pathSpace.incl]
  refine ⟨lineMaps (B ≫ G), fun f g hb ↦ ?_, fun f g hb ↦ ?_,
    exists_lineMaps_unit (a := B ≫ d) ((Category.assoc _ _ _).trans
      ((congrArg (B ≫ ·) hG).trans (Category.assoc _ _ _).symm))⟩
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) h₀).trans hG₀)))
  · exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) h₁).trans hG₁)))).trans
        (Category.assoc _ _ _)

section Moves

variable {T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} (φ : T ⟶ T')

/-- The lines with ends at units move along a map of families. -/
abbrev linesMap (n : SimplexCategory) :
    (relHom (familyObjUnit T)).obj (op (lineLevel n)) ⟶
      (relHom (familyObjUnit T')).obj (op (lineLevel n)) :=
  (relHomMap ((familyObjMap φ).app ((0 : ℕ) : SegalGamma))
    ((familyObjMap φ).app ((1 : ℕ) : SegalGamma))
    ((familyObjMap φ).naturality (SegalGamma.unitHom (1 : ℕ)))).app (op (lineLevel n))

/-- The units of lines move along. -/
abbrev lineUnitsMap :
    (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⟶
      (((familyObj T').obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) :=
  ((curryMap ((familyObjMap φ).app ((0 : ℕ) : SegalGamma))).app (op ⦋1⦌)).app
    (op (lineLevel ⦋0⦌))

/-- The ends of lines move along. -/
theorem lineEnds_linesMap :
    lineEnds (familyObjUnit T) ≫ (linesMap φ ⦋0⦌ ⊗ₘ linesMap φ ⦋0⦌) =
      linesMap φ ⦋1⦌ ≫ lineEnds (familyObjUnit T') :=
  have hA := (relHomMap ((familyObjMap φ).app ((0 : ℕ) : SegalGamma))
    ((familyObjMap φ).app ((1 : ℕ) : SegalGamma))
    ((familyObjMap φ).naturality (SegalGamma.unitHom (1 : ℕ)))).naturality
  lift_comp_tensorHom (hA (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op)
    (hA (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op)

/-- The pairs of units move along. -/
theorem unitPairs_linesMap :
    ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))) ≫
        (linesMap φ ⦋0⦌ ⊗ₘ linesMap φ ⦋0⦌) =
      (lineUnitsMap φ ⊗ₘ lineUnitsMap φ) ≫
        ((relUnit (familyObjUnit T')).app (op (lineLevel ⦋0⦌)) ⊗ₘ
          (relUnit (familyObjUnit T')).app (op (lineLevel ⦋0⦌))) :=
  tensorHom_comp_congr (relUnit_app_map ((familyObjMap φ).app ((0 : ℕ) : SegalGamma))
    ((familyObjMap φ).app ((1 : ℕ) : SegalGamma))
    ((familyObjMap φ).naturality (SegalGamma.unitHom (1 : ℕ))) (op (lineLevel ⦋0⦌)))

/-- The lines of lines move along. -/
def relTwoLines : relTwo (familyObjUnit T) ⟶ relTwo (familyObjUnit T') :=
  hoPullback.map (linesMap φ ⦋1⦌) (lineUnitsMap φ ⊗ₘ lineUnitsMap φ)
    (linesMap φ ⦋0⦌ ⊗ₘ linesMap φ ⦋0⦌) (lineEnds_linesMap φ) (unitPairs_linesMap φ)

variable {φ}

/-- Lines with ends at units keep such ends. -/
theorem ends_linesMap {x : W ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel ⦋1⦌))}
    {a : W ⟶ (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
      (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))}
    (ha : x ≫ lineEnds (familyObjUnit T) =
      a ≫ ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)))) :
    (x ≫ linesMap φ ⦋1⦌) ≫ lineEnds (familyObjUnit T') =
      (a ≫ (lineUnitsMap φ ⊗ₘ lineUnitsMap φ)) ≫
        ((relUnit (familyObjUnit T')).app (op (lineLevel ⦋0⦌)) ⊗ₘ
          (relUnit (familyObjUnit T')).app (op (lineLevel ⦋0⦌))) := by
  rw [Category.assoc, Category.assoc, ← lineEnds_linesMap, ← unitPairs_linesMap, ← Category.assoc,
    ha, Category.assoc]

/-- Their lines of lines move to those of the moved lines. -/
theorem lift_relTwoLines {x : W ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel ⦋1⦌))}
    {a : W ⟶ (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
      (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))}
    (ha : x ≫ lineEnds (familyObjUnit T) =
      a ≫ ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)))) :
    hoPullback.lift ha ≫ relTwoLines φ = hoPullback.lift (ends_linesMap (φ := φ) ha) :=
  hoPullback.lift_map _ _ _ _ _ _

end Moves

section Closed

variable {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (α : A ⟶ A')

/-- The map of lines of a map of functors out of `Γ`. -/
abbrev closedLinesMap :
    relHom (A.map (SegalGamma.unitHom (1 : ℕ))) ⟶ relHom (A'.map (SegalGamma.unitHom (1 : ℕ))) :=
  relHomMap (α.app ((0 : ℕ) : SegalGamma)) (α.app ((1 : ℕ) : SegalGamma)) (α.naturality _)

/-- The map of units of lines of a map of functors out of `Γ`. -/
abbrev closedUnitsMap :=
  ((curryMap (α.app ((0 : ℕ) : SegalGamma))).app (op ⦋1⦌)).app (op (lineLevel ⦋0⦌))

/-- Closed cells of dimension two as lines of lines move along a map of functors out of `Γ`. -/
theorem closedCellsMap_app_toRelTwo
    (hf : lineEnds (A.map (SegalGamma.unitHom (1 : ℕ))) ≫
        ((closedLinesMap α).app (op (lineLevel ⦋0⦌)) ⊗ₘ
          (closedLinesMap α).app (op (lineLevel ⦋0⦌))) =
      (closedLinesMap α).app (op (lineLevel ⦋1⦌)) ≫
        lineEnds (A'.map (SegalGamma.unitHom (1 : ℕ))))
    (hg : ((relUnit (A.map (SegalGamma.unitHom (1 : ℕ)))).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit (A.map (SegalGamma.unitHom (1 : ℕ)))).app (op (lineLevel ⦋0⦌))) ≫
        ((closedLinesMap α).app (op (lineLevel ⦋0⦌)) ⊗ₘ
          (closedLinesMap α).app (op (lineLevel ⦋0⦌))) =
      (closedUnitsMap α ⊗ₘ closedUnitsMap α) ≫
        ((relUnit (A'.map (SegalGamma.unitHom (1 : ℕ)))).app (op (lineLevel ⦋0⦌)) ⊗ₘ
          (relUnit (A'.map (SegalGamma.unitHom (1 : ℕ)))).app (op (lineLevel ⦋0⦌)))) :
    (closedCellsMap 2 (n := 0) α).app (op (zeroIndex 0)) ≫
        toRelTwo (A'.map (SegalGamma.unitHom (1 : ℕ))) =
      toRelTwo (A.map (SegalGamma.unitHom (1 : ℕ))) ≫ hoPullback.map _ _ _ hf hg := by
  rw [closedCellsMap]
  exact toRelTwo_map _ _ _ hf hg

end Closed

variable (T) in
/-- The closed cells of a family as lines of lines. -/
def closedRelTwo :
    (closedCells 2 (n := 0) (familyObj T)).obj (op (zeroIndex 0)) ⟶ relTwo (familyObjUnit T) :=
  toRelTwo (familyObjUnit T)

/-- **The lines of lines of closed cells move along a map of families.** -/
theorem closedCellsMap_closedRelTwo
    {T' : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)} (φ : T ⟶ T') :
    (closedCellsMap 2 (n := 0) (familyObjMap φ)).app (op (zeroIndex 0)) ≫ closedRelTwo T' =
      closedRelTwo T ≫ relTwoLines φ :=
  closedCellsMap_app_toRelTwo (familyObjMap φ) (lineEnds_linesMap φ) (unitPairs_linesMap φ)


/-- **Strict lines**: every map into lines of lines of a family of targets is homotopic to lines
with ends at units. -/
theorem exists_strictLines (hT : ∀ n, IsTarget (T.obj n)) (y : W ⟶ relTwo (familyObjUnit T)) :
    ∃ (x : W ⟶ (relHom (familyObjUnit T)).obj (op (lineLevel ⦋1⦌)))
      (a : W ⟶ (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
        (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
      (ha : x ≫ lineEnds (familyObjUnit T) =
        a ≫ ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
          (relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌)))),
      HomotopyClass.mk (hoPullback.lift ha) = HomotopyClass.mk y := by
  have := kanComplex_lines hT ⦋1⦌
  have := kanComplex_lines hT ⦋0⦌
  have := kanComplex_tensor ((relHom (familyObjUnit T)).obj (op (lineLevel ⦋0⦌)))
    ((relHom (familyObjUnit T)).obj (op (lineLevel ⦋0⦌)))
  have := kanComplex_unitPairs (T := T) hT
  have := fibration_lineEnds hT
  exact exists_strict_lift y

section Surfaces

variable {Z : Canon.GammaSpace.{0} 3} (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)

/-- The lines of the base family of surfaces. -/
abbrev baseLine (n : SimplexCategory) :
    (surfaces Z 1 (totalUnitPoint z₀)).obj (op n) ⟶
      (relHom (familyObjUnit (baseFamily (firstTwo.obj Z)))).obj (op (lineLevel n)) :=
  lineOfSurface z₀ n ≫ linesMap (levelsBase Z) n

/-- The values of surfaces among the edges of the base are those of their lines. -/
theorem surfaceMaps_endsBase (j : W ⟶ (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌))
    {k l : SimplexCategory} (f : k ⟶ ⦋1⦌) (g : l ⟶ ⦋1⦌) (h : IsBelow f g) :
    ((surfaceMaps j).postcomp (endsBase z₀)).map f g h =
      (lineMaps (j ≫ baseLine z₀ ⦋1⦌)).map f g h :=
  (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (surfaceRestrict_endsBase z₀ f g h)).trans
    (Category.assoc _ _ _).symm)

/-- **Strict surfaces joined to lines of the base**: when their lines of lines agree in the base
with those of given lines at their parameters, one natural join connects the values of the
surfaces to those of the lines, within units at the vertices. -/
theorem exists_surfaceJoin (hT : ∀ n, IsTarget ((baseFamily (firstTwo.obj Z)).obj n))
    {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
    {w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
    (hpw : (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
      ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)
    {j : W ⟶ (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌)}
    (hj : j ≫ surfaceVertices z₀ = SSet.const (p, p)) {W₀ : SSet.{0}} (p₀ : W ⟶ W₀)
    {x₀ : W₀ ⟶ (relHom (familyObjUnit (baseFamily (firstTwo.obj Z)))).obj (op (lineLevel ⦋1⦌))}
    {a₀ : W₀ ⟶ (((familyObj (baseFamily (firstTwo.obj Z))).obj (0 : ℕ)).curry _⦋1⦌).obj
        (op (lineLevel ⦋0⦌)) ⊗
      (((familyObj (baseFamily (firstTwo.obj Z))).obj (0 : ℕ)).curry _⦋1⦌).obj
        (op (lineLevel ⦋0⦌))}
    (ha₀ : x₀ ≫ lineEnds (familyObjUnit (baseFamily (firstTwo.obj Z))) =
      a₀ ≫ ((relUnit (familyObjUnit (baseFamily (firstTwo.obj Z)))).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit (familyObjUnit (baseFamily (firstTwo.obj Z)))).app (op (lineLevel ⦋0⦌))))
    (h : HomotopyClass.mk (strictRelTwo z₀ hpw hj ≫ relTwoLines (levelsBase Z)) =
      HomotopyClass.mk (p₀ ≫ hoPullback.lift ha₀)) :
    ∃ L : RectangleMaps (familyEdges (modelFamily (baseFamily (firstTwo.obj Z))))
        (Δ[1] ⊗ W) ⦋1⦌,
      (∀ {k l : SimplexCategory} (f : k ⟶ ⦋1⦌) (g : l ⟶ ⦋1⦌) (hb : IsBelow f g),
        pathSpace.incl W 0 ≫ L.map f g hb =
          ((surfaceMaps j).postcomp (endsBase z₀)).map f g hb) ∧
      (∀ {k l : SimplexCategory} (f : k ⟶ ⦋1⦌) (g : l ⟶ ⦋1⦌) (hb : IsBelow f g),
        pathSpace.incl W 1 ≫ L.map f g hb = ((lineMaps x₀).precomp p₀).map f g hb) ∧
      ∀ v, ∃ l, L.map v v (isBelow_self v) =
        l ≫ (familyUnit (modelFamily (baseFamily (firstTwo.obj Z)))).app _ := by
  have hx : (j ≫ lineOfSurface z₀ ⦋1⦌) ≫ lineEnds (familyObjUnit (levels Z)) =
      SSet.const (w, w) ≫ ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))) :=
    const_comp_point (surfaceVertices_lineOfSurface z₀) (pair_lineOfSurface z₀ hpw) hj
  obtain ⟨L, h₀, h₁, h₂⟩ := exists_lineJoin hT p₀ (ends_linesMap (φ := levelsBase Z) hx)
    ((Category.assoc _ _ _).trans ((congrArg (p₀ ≫ ·) ha₀).trans (Category.assoc _ _ _).symm))
    ((congrArg HomotopyClass.mk (lift_relTwoLines hx).symm).trans
      (h.trans (congrArg HomotopyClass.mk (hoPullback.comp_lift ha₀ p₀))))
  refine ⟨L, fun f g hb ↦ (h₀ f g hb).trans ((congrArg (fun t ↦ (lineMaps t).map f g hb)
    (Category.assoc _ _ _)).trans (surfaceMaps_endsBase z₀ j f g hb).symm), h₁, h₂⟩

/-- **Closed cells joined to strict lines**: when the closed cells of strict surfaces, forgotten to
the base, are those of given closed cells at their parameters, the latter have strict lines to
which one natural join connects the values of the surfaces, within units at the vertices. -/
theorem exists_closedJoin (hT : ∀ n, IsTarget ((baseFamily (firstTwo.obj Z)).obj n))
    {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
    {w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
    (hpw : (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
      ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)
    {j : W ⟶ (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌)}
    (hj : j ≫ surfaceVertices z₀ = SSet.const (p, p))
    {m : W ⟶ (closedCells 2 (n := 0) (familyObj (levels Z))).obj (op (zeroIndex 0))}
    (hm : HomotopyClass.mk (strictRelTwo z₀ hpw hj) =
      HomotopyClass.mk (m ≫ closedRelTwo (levels Z)))
    {W₀ : SSet.{0}} (p₀ : W ⟶ W₀)
    {m₀ : W₀ ⟶
      (closedCells 2 (n := 0) (familyObj (baseFamily (firstTwo.obj Z)))).obj (op (zeroIndex 0))}
    (h : HomotopyClass.mk (m ≫ (closedCellsMap 2 (n := 0) (familyObjMap (levelsBase Z))).app
      (op (zeroIndex 0))) = HomotopyClass.mk (p₀ ≫ m₀)) :
    ∃ (x₀ : W₀ ⟶ (relHom (familyObjUnit (baseFamily (firstTwo.obj Z)))).obj (op (lineLevel ⦋1⦌)))
      (a₀ : W₀ ⟶ (((familyObj (baseFamily (firstTwo.obj Z))).obj (0 : ℕ)).curry _⦋1⦌).obj
          (op (lineLevel ⦋0⦌)) ⊗
        (((familyObj (baseFamily (firstTwo.obj Z))).obj (0 : ℕ)).curry _⦋1⦌).obj
          (op (lineLevel ⦋0⦌)))
      (ha₀ : x₀ ≫ lineEnds (familyObjUnit (baseFamily (firstTwo.obj Z))) =
        a₀ ≫ ((relUnit (familyObjUnit (baseFamily (firstTwo.obj Z)))).app (op (lineLevel ⦋0⦌)) ⊗ₘ
          (relUnit (familyObjUnit (baseFamily (firstTwo.obj Z)))).app (op (lineLevel ⦋0⦌)))),
      HomotopyClass.mk (hoPullback.lift ha₀) =
          HomotopyClass.mk (m₀ ≫ closedRelTwo (baseFamily (firstTwo.obj Z))) ∧
        ∃ L : RectangleMaps (familyEdges (modelFamily (baseFamily (firstTwo.obj Z))))
            (Δ[1] ⊗ W) ⦋1⦌,
          (∀ {k l : SimplexCategory} (f : k ⟶ ⦋1⦌) (g : l ⟶ ⦋1⦌) (hb : IsBelow f g),
            pathSpace.incl W 0 ≫ L.map f g hb =
              ((surfaceMaps j).postcomp (endsBase z₀)).map f g hb) ∧
          (∀ {k l : SimplexCategory} (f : k ⟶ ⦋1⦌) (g : l ⟶ ⦋1⦌) (hb : IsBelow f g),
            pathSpace.incl W 1 ≫ L.map f g hb = ((lineMaps x₀).precomp p₀).map f g hb) ∧
          ∀ v, ∃ l, L.map v v (isBelow_self v) =
            l ≫ (familyUnit (modelFamily (baseFamily (firstTwo.obj Z)))).app _ := by
  obtain ⟨x₀, a₀, ha₀, hx₀⟩ := exists_strictLines hT
    (m₀ ≫ closedRelTwo (baseFamily (firstTwo.obj Z)))
  refine ⟨x₀, a₀, ha₀, hx₀, exists_surfaceJoin z₀ hT hpw hj p₀ ha₀ ?_⟩
  refine (HomotopyClass.mk_comp_congr_left hm _).trans ?_
  refine ((congrArg HomotopyClass.mk ((Category.assoc _ _ _).trans
    ((congrArg (m ≫ ·) (closedCellsMap_closedRelTwo (levelsBase Z)).symm).trans
      (Category.assoc _ _ _).symm))).trans (HomotopyClass.mk_comp_congr_left h _)).trans ?_
  exact (congrArg HomotopyClass.mk (Category.assoc _ _ _)).trans
    (HomotopyClass.mk_comp_congr_right p₀ hx₀.symm)

end Surfaces

end FusionFieldTheory.CosliceTwo
