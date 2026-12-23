/-
Closed cells as strict lines with unit ends.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedSurfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StrictFibre
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceFibration

/-!
# Strict lines

For a family of targets the lines with ends at units, with one unit at both vertices, are the
lines of lines.  So a map into lines of lines, at the levels for instance the one of all closed
cells, is homotopic to a map whose vertices are exactly one surface over a unit, with that unit
as ends and constant paths, and two such maps are homotopic with these vertices held fixed.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_unitPoint`: a pair over a unit.
* `FusionFieldTheory.CosliceTwo.strictRelTwo`, `exists_strictSurface`: **strict surfaces of
  lines of lines.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HomotopicalAlgebra
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd toUnit lift_fst lift_snd)
open CobordismLow.Local (IsTarget)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Family

variable {T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)}
  {k : 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) 1}
  {k₀ : 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) 0} (hk : k₀ ≫ familyTotalUnit T = k)

/-- **A pair of length zero over a unit.** -/
theorem exists_unitPoint :
    ∃ (x : ((hoPullbackFunctor (lift (familyTotalEnd T 0) (familyTotalEnd T 1))
        (lift k k)).obj (op ⦋0⦌)) _⦋0⦌)
      (w : ((((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌),
      (lineOfPair hk ⦋0⦌).app (op ⦋0⦌) x =
        ((relUnit (familyObjUnit T)).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w := by
  let U := (familyObj T).obj ((0 : ℕ) : SegalGamma)
  let K := op (lineLevel ⦋0⦌)
  let v : (𝟙_ (SimplicialObject SSet.{0})).obj (op ⦋0⦌) ⟶ (U.curry _⦋1⦌).obj K :=
    k₀.app (op ⦋0⦌) ≫ (U.curry.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app K
  have he : ∀ e : Fin 2,
      v ≫ (U.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op).app K = k₀.app (op ⦋0⦌) := fun e ↦ by
    have h : (U.curry.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op).app K ≫
        (U.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op).app K = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← U.curry.map_comp, ← op_comp,
        SimplexCategory.isTerminalZero.hom_ext
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ e ≫ SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌),
        op_id, U.curry.map_id, NatTrans.id_app]
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.comp_id _))
  have hv : v ≫ U.ends.app K = lift (k₀.app (op ⦋0⦌)) (k₀.app (op ⦋0⦌)) :=
    (congrArg (v ≫ ·) (ends_app U K)).trans
      ((CartesianMonoidalCategory.comp_lift _ _ _).trans (congrArg₂ lift (he 0) (he 1)))
  have hf : (v ≫ ((curryMap (familyObjUnit T)).app (op ⦋1⦌)).app K) ≫
      (lift (familyTotalEnd T 0) (familyTotalEnd T 1)).app (op ⦋0⦌) =
      𝟙 _ ≫ (lift k k).app (op ⦋0⦌) := by
    refine (congrArg (_ ≫ ·) (ends_total T ⦋0⦌).symm).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (v ≫ ·) (NatTrans.congr_app
      (ends_comp_tensorHom (familyObjUnit T)).symm K)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hv).trans ?_)
    exact (pair_unit hk ⦋0⦌).trans (Category.id_comp _).symm
  refine ⟨(hoPullback.lift hf).app (op ⦋0⦌) PUnit.unit, v.app (op ⦋0⦌) PUnit.unit, ?_⟩
  have e : hoPullback.lift hf ≫ lineOfPair hk ⦋0⦌ = v ≫ (relUnit (familyObjUnit T)).app K := by
    refine (hoPullback.lift_map _ _ _ _ _ _).trans ((hoPullback.lift_congr _ (Category.comp_id _)
      ((Category.id_comp _).trans hv.symm)).trans (hoPullback.comp_lift
        (NatTrans.congr_app (ends_comp_tensorHom (familyObjUnit T)).symm K) v).symm)
  exact congrArg (fun t ↦ t.app (op ⦋0⦌) PUnit.unit) e

/-- The pairs of units of lines form a Kan complex. -/
theorem kanComplex_unitPairs (hT : ∀ n, IsTarget (T.obj n)) :
    SSet.KanComplex ((((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
      (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) :=
  have : SSet.KanComplex ((((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj
      (op (lineLevel ⦋0⦌))) := Codiagonal.kanComplex_obj (hT (op ⦋1⦌)) (Codiagonal.lineIndex 0 ⦋0⦌)
  kanComplex_tensor _ _

/-- The pairs of units of lines are weakly contractible. -/
theorem isWeakEquivalence_toUnit_unitPairs (hT : ∀ n, IsTarget (T.obj n)) :
    HigherCat.IsWeakEquivalence (toUnit
      ((((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
        (((familyObj T).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))) := by
  have hU := isWeakEquivalence_toUnit_totalEval_zero (hT (op ⦋1⦌)) ⦋0⦌
  rw [CartesianMonoidalCategory.toUnit_unique (toUnit _)
    ((toUnit _ ⊗ₘ toUnit _) ≫ (λ_ (𝟙_ SSet.{0})).hom)]
  exact ((Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.tensorHom
    ((Bridge.isWeakEquivalence_iff _).2 hU) ((Bridge.isWeakEquivalence_iff _).2 hU))).comp
    (isWeakEquivalence_of_isIso _)

end Family

variable {Z : Canon.GammaSpace.{0} 3} (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)

/-- The two vertices of a surface of length one. -/
abbrev surfaceVertices :
    (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌) ⟶
      (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌) ⊗
        (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌) :=
  lift ((surfaces Z 1 (totalUnitPoint z₀)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    ((surfaces Z 1 (totalUnitPoint z₀)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)

/-- The vertices of the line of a surface are the lines of its vertices. -/
theorem surfaceVertices_lineOfSurface :
    surfaceVertices z₀ ≫ (lineOfSurface z₀ ⦋0⦌ ⊗ₘ lineOfSurface z₀ ⦋0⦌) =
      lineOfSurface z₀ ⦋1⦌ ≫ lineEnds (familyObjUnit (levels Z)) :=
  lift_comp_tensorHom (lineOfPair_map _ _) (lineOfPair_map _ _)

/-- A surface over a unit at both vertices lies over a pair of units. -/
theorem pair_lineOfSurface {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
    {w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
    (hpw : (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
      ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w) :
    (lineOfSurface z₀ ⦋0⦌ ⊗ₘ lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) (p, p) =
      ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) (w, w) :=
  Prod.ext hpw hpw

/-- A map into surfaces with vertices exactly a surface over a unit, as a line of lines. -/
abbrev strictRelTwo {W : SSet.{0}} {j : W ⟶ (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌)}
    {p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌}
    {w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌}
    (hpw : (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
      ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w)
    (hj : j ≫ surfaceVertices z₀ = SSet.const (p, p)) : W ⟶ relTwo (familyObjUnit (levels Z)) :=
  hoPullback.lift (const_comp_point (surfaceVertices_lineOfSurface z₀)
    (pair_lineOfSurface z₀ hpw) hj)

/-- **Strict surfaces of lines of lines.**  One surface over a unit serves as both vertices:
every map into lines of lines of the levels has a strict representative, and two representatives
of one class are homotopic with their vertices held fixed. -/
theorem exists_strictSurface (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) :
    ∃ (p : ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) _⦋0⦌)
      (w : ((((familyObj (levels Z)).obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌)
      (hpw : (lineOfSurface z₀ ⦋0⦌).app (op ⦋0⦌) p =
        ((relUnit (familyObjUnit (levels Z))).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w),
      (∀ {W : SSet.{0}} (x : W ⟶ relTwo (familyObjUnit (levels Z))),
        ∃ (j : W ⟶ (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌))
          (hj : j ≫ surfaceVertices z₀ = SSet.const (p, p)),
          (∀ i : ⦋0⦌ ⟶ ⦋1⦌, j ≫ (surfaces Z 1 (totalUnitPoint z₀)).map i.op = SSet.const p) ∧
            HomotopyClass.mk (strictRelTwo z₀ hpw hj) = HomotopyClass.mk x) ∧
      ∀ {W : SSet.{0}} {j j' : W ⟶ (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌)}
        (hj : j ≫ surfaceVertices z₀ = SSet.const (p, p))
        (hj' : j' ≫ surfaceVertices z₀ = SSet.const (p, p)),
        HomotopyClass.mk (strictRelTwo z₀ hpw hj) = HomotopyClass.mk (strictRelTwo z₀ hpw hj') →
        ∃ G : W ⊗ Δ[1] ⟶ (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌),
          SSet.ι₀ ≫ G = j ∧ SSet.ι₁ ≫ G = j' ∧ G ≫ surfaceVertices z₀ = SSet.const (p, p) := by
  have hT : ∀ n, IsTarget ((levels Z).obj n) := fun n ↦ isTarget_levels hZ hZ' n
  have hk := constantSimplex_unit (Z := Z) z₀
  obtain ⟨p, w, hpw⟩ := exists_unitPoint hk
  have : SSet.KanComplex ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌)) :=
    kanComplex_pairs hT ⦋1⦌
  have : SSet.KanComplex ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌)) :=
    kanComplex_pairs hT ⦋0⦌
  have := kanComplex_tensor ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌))
    ((surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋0⦌))
  have := kanComplex_lines hT ⦋1⦌
  have := kanComplex_lines hT ⦋0⦌
  have := kanComplex_tensor ((relHom (familyObjUnit (levels Z))).obj (op (lineLevel ⦋0⦌)))
    ((relHom (familyObjUnit (levels Z))).obj (op (lineLevel ⦋0⦌)))
  have := kanComplex_unitPairs (T := levels Z) hT
  have : Fibration (surfaceVertices z₀) := fibration_lift_surfaces_vertices hT _
  have h₁ : HigherCat.IsWeakEquivalence (lineOfSurface z₀ ⦋1⦌) :=
    isWeakEquivalence_lineOfPair hk hT ⦋1⦌
  have h₀ : HigherCat.IsWeakEquivalence (lineOfSurface z₀ ⦋0⦌ ⊗ₘ lineOfSurface z₀ ⦋0⦌) :=
    (Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.tensorHom
      ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_lineOfPair hk hT ⦋0⦌))
      ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_lineOfPair hk hT ⦋0⦌)))
  have hU := isWeakEquivalence_toUnit_unitPairs (T := levels Z) hT
  have hc := surfaceVertices_lineOfSurface z₀
  have hpw₂ := pair_lineOfSurface z₀ hpw
  refine ⟨p, w, hpw, fun {W} x ↦ ?_, fun {W j j'} hj hj' h ↦
    exists_fibre_homotopy h₁ h₀ hc hU hpw₂ hj hj' h⟩
  obtain ⟨j, hj, hx⟩ := exists_fibre_lift h₁ h₀ hc hU hpw₂ x
  refine ⟨j, hj, fun i ↦ ?_, hx⟩
  obtain ⟨e, rfl⟩ : ∃ e, i = SimplexCategory.const ⦋0⦌ ⦋1⦌ e :=
    ⟨i.toOrderHom 0, SimplexCategory.eq_const_of_zero i⟩
  fin_cases e
  · exact ((congrArg (j ≫ ·) (lift_fst _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fst _ _) hj).trans (SSet.const_comp _ _))))
  · exact ((congrArg (j ≫ ·) (lift_snd _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd _ _) hj).trans (SSet.const_comp _ _))))

end FusionFieldTheory.CosliceTwo
