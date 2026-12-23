import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.Crystal
import Canon.LanglandsStatement.ExponentialCrystal.Witnesses.PairTransports

/-!
# Pairs of lines are sections

The maps of the pairs of lines over the points of the plane are coCartesian, because those of their
members are.

## Main results

* `LanglandsStatement.PlanePoint.isCoCartesianEdge_pair`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory MonoidalCategory SSet
open DerivedGeometry CommDGAlgCat CoherentNerve InfinityCat

namespace LanglandsStatement.PlanePoint

variable {k : Type u} [CommRing k] {n : ℕ} (β : FinPtd.of.{u} 2 ⟶ FinPtd.of n)

/-- The maps of pairs of lines and of their products commute. -/
theorem map_comp_pairMap {X Y : ForgetEnrichment SSet.{u} (PlanePoint k)} (f : X ⟶ Y) :
    (CoherentNerve.underlying (toLines (k := k) (𝟙 (FinPtd.of.{u} 2)))).map f ≫
        pairMap β (ForgetEnrichment.to SSet.{u} Y).alg =
      pairMap β (ForgetEnrichment.to SSet.{u} X).alg ≫ (CoherentNerve.underlying (toLines β)).map f
        := by
  have e {n : ℕ} (γ : FinPtd.of.{u} 2 ⟶ FinPtd.of n) :
      homEquiv' (C := (moduleTuples k).Obj) _ _ ((CoherentNerve.underlying (toLines γ)).map f) =
        ((toLines γ).map X Y).app (op ⦋0⦌) (homEquiv' X Y f) :=
    (congrArg _ (underlying_map (toLines γ) f)).trans (Equiv.apply_symm_apply _ _)
  have h₀ (X : ForgetEnrichment SSet.{u} (PlanePoint k)) := constSimplex_zero
    (pairMap β (ForgetEnrichment.to SSet.{u} X).alg)
  refine (homEquiv' (C := (moduleTuples k).Obj) _ _).injective ((homEquiv'_comp _ _).trans
    (Eq.trans ?_ (homEquiv'_comp _ _).symm))
  exact (congrArg₂ (sComp (C := (moduleTuples k).Obj)) (e _) (h₀ Y).symm).trans
    ((isNatural_pairMap (k := k) β X Y (op ⦋0⦌) (homEquiv' X Y f)).symm.trans
      (congrArg₂ (sComp (C := (moduleTuples k).Obj)) (h₀ X) (e β).symm))

variable [Algebra ℚ k]

/-- The edges of pairs of lines are coCartesian. -/
theorem isCoCartesianEdge_pair
    (x : (SimplicialNerve (ForgetEnrichment SSet.{u} (PlanePoint k))) _⦋1⦌) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((mapOfEnriched (toLines (k := k) (𝟙 (FinPtd.of.{u} 2)))).app _ x) := by
  have hL (i : Fin 2) : IsCoCartesianEdge (moduleFamilyProj k)
      ((mapOfEnriched (toLines (k := k) (FinPtd.rho.{u} 2 i))).app _ x) := by
    fin_cases i
    · exact (congrArg (fun F => IsCoCartesianEdge (moduleFamilyProj k)
        ((mapOfEnriched F).app _ x)) toLines_rho_zero).mpr
          (CyclePoint.isCoCartesianEdge_path ((mapOfEnriched (toLeft k)).app _ x))
    · exact (congrArg (fun F => IsCoCartesianEdge (moduleFamilyProj k)
        ((mapOfEnriched F).app _ x)) toLines_rho_one).mpr
          (CyclePoint.isCoCartesianEdge_path ((mapOfEnriched (toRight k)).app _ x))
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : ForgetEnrichment SSet.{u} (PlanePoint k)) (f : X ⟶ Y),
      (ofNerve _).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = x :=
    ⟨_, _, _, (eq_ofOrderFunctor_mk₁ x).symm⟩
  let q : (paths (ForgetEnrichment.to SSet.{u} X) (ForgetEnrichment.to SSet.{u} Y) : SSet.{u}) _⦋0⦌
    :=
    homEquiv' X Y f
  let v (l : Fin 2) : levelCycles (ForgetEnrichment.to SSet.{u} Y).alg (op ⦋0⦌) :=
    ∏ j ∈ Koszul.fibre (𝟙 (FinPtd.of.{u} 2)) l, values q j
  let F := (CoherentNerve.underlying (toLines (k := k) (𝟙 (FinPtd.of.{u} 2)))).map f
  let G := lineMap q.1.1.1.1 (𝟙 (FinPtd.of.{u} 2)) fun _ => 1
  let V := lineMap (sId (ForgetEnrichment.to SSet.{u} Y).alg (op ⦋0⦌)) (𝟙 (FinPtd.of.{u} 2)) v
  have hF : G ≫ V = F := by
    refine (lineMap_comp _ _ _ _ _ _).trans (Eq.trans ?_ (underlying_map (toLines _) f).symm)
    refine congrArg (homEquiv' (C := (moduleTuples k).Obj) _ _).symm (lineSimplex_congr
      (sComp_id _) (Category.comp_id _) (funext fun l => ?_))
    rw [Finset.prod_const_one, map_one, one_mul]
  have hG : IsCoCartesianMap G := isCoCartesianMap_lineMap_one _ _
  refine (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (Frame.mapOfEnriched_edge (toLines _)
    f)).mpr ?_
  change IsCoCartesianMap F
  refine hF ▸ hG.comp (isCoCartesianMap_of_positions v fun i => hG.of_comp ?_)
  refine (congrArg IsCoCartesianMap ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pairMap (FinPtd.rho.{u} 2 i) _) hF).trans
      (map_comp_pairMap (FinPtd.rho.{u} 2 i) f)))).mpr ?_
  refine IsCoCartesianMap.comp (isCoCartesianMap_lineMap_one _ _) ?_
  exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k)) (Frame.mapOfEnriched_edge (toLines _)
    f)).mp
    (hL i)

end LanglandsStatement.PlanePoint
