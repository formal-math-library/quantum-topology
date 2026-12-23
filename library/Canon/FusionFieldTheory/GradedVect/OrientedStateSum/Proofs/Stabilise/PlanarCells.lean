/-
The planar cells under the cells of the theory with colours.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ConstantSection
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.InclusionCells
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.ColouredCells

/-!
# Planar cells under coloured ones

When the part of the target is a union of components, the closed cells of a theory with colours
read in the base depend, up to one homotopy of families, only on the surfaces without colours:
they are those of planar closed cells of the part, which lie over the stabilised theory.

## Main results

* `FusionFieldTheory.Stabilise.exists_planarCells`: **the planar cells.**
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherCat.NUpleSimplicialSpace Bundle
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace FusionFieldTheory.Stabilise

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {B : Type} [TopologicalSpace B]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {L M Bse : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
  {D F A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2)}

-- the closed cells of the truncations are unfolded in comparing the families
set_option maxHeartbeats 800000 in
/-- **The planar cells of the part under the cells of the theory with colours.** -/
theorem exists_planarCells (b : B) {Φ : D ⟶ F} {ι : D ⟶ A} {d : F ⋙ truncation 2 1 ⟶ Bse}
    {p : L ⟶ Bse} {r : Bse ⟶ M} {μ : A ⋙ truncation 2 1 ⟶ M}
    (kD : ∀ (m : SegalGamma) K, SSet.KanComplex ((D.obj m).obj K))
    (kF : ∀ (m : SegalGamma) K, SSet.KanComplex ((F.obj m).obj K))
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K))
    (kL : ∀ (m : SegalGamma) K, SSet.KanComplex ((L.obj m).obj K))
    (kB : ∀ (m : SegalGamma) K, SSet.KanComplex ((Bse.obj m).obj K))
    (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
    (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K))
    (hd₁ : ∀ m K, HigherCat.IsWeakEquivalence ((d.app m).app K))
    (hμ : ∀ m K, HigherCat.IsWeakEquivalence ((μ.app m).app K))
    (hd : Functor.whiskerRight Φ (truncation 2 1) ≫ d ≫ r =
      Functor.whiskerRight ι (truncation 2 1) ≫ μ)
    {Ξ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ →
      TotalSpace (EuclideanSpace ℝ (Fin 3)) E'} (hΞ : IsStabilisingIso Ξ)
    (T : (symmMonoidalFun (colouredPlanar E B) L).Obj)
    (Z : (symmMonoidalFun (oriented E') A).Obj)
    (hT : SSet.π₀.mk (X := (symmMonoidalFun (colouredPlanar E B) M).core)
        (symmMonoidalFun.postcompObj (p ≫ r) T) =
      SSet.π₀.mk (symmMonoidalFun.postcompObj μ ((truncationPrecomp (stabiliseTruncated 2 2
        (colourStabilisation B Ξ) (isStabilisingIso_colourStabilisation B hΞ)) A).app
          (op ⦋0⦌) Z))) :
    ∃ (m : (closedCells 2 (n := 0) (colouredPlanar E B)).obj (op (zeroIndex 0)) ⟶
        (closedCells 2 (n := 0) L).obj (op (zeroIndex 0)))
      (ψ : (closedCells 2 (n := 0) (planar E)).obj (op (zeroIndex 0)) ⟶
        (closedCells 2 (n := 0) (Functor.comp (E := NUpleSimplicialSpace.{0} 2) F
          (truncation 2 1))).obj (op (zeroIndex 0)))
      (φ : (closedCells 2 (n := 0) (planar E)).obj (op (zeroIndex 0)) ⟶
        (closedCells 2 (n := 1) D).obj (op (zeroIndex 1))),
      HomotopyClass.mk (m ≫ (closedCellsMap 2 (n := 0)
          (symmMonoidalFun.resolutionUnit L)).app (op (zeroIndex 0))) =
        HomotopyClass.mk ((closedCellsMap 2 (n := 0) (symmMonoidalFun.strictify T)).app
          (op (zeroIndex 0))) ∧
      HomotopyClass.mk (m ≫ (closedCellsMap 2 (n := 0) p).app (op (zeroIndex 0))) =
        HomotopyClass.mk ((closedCellsMap 2 (planarForget E B)).app (op (zeroIndex 0)) ≫
          ψ ≫ (closedCellsMap 2 (n := 0) d).app (op (zeroIndex 0))) ∧
      HomotopyClass.mk (φ ≫ (closedCellsMap 2 (n := 1) Φ).app (op (zeroIndex 1))) =
        HomotopyClass.mk (ψ ≫ truncationCells F rfl) ∧
      HomotopyClass.mk (φ ≫ (closedCellsMap 2 (n := 1)
          (ι ≫ symmMonoidalFun.resolutionUnit A)).app (op (zeroIndex 1))) =
        HomotopyClass.mk (stabilisedCells hΞ ≫ (closedCellsMap 2 (n := 1)
          (symmMonoidalFun.strictify Z)).app (op (zeroIndex 1))) := by
  obtain ⟨m, hm, hφ⟩ := exists_colouredCells kD kF kL hΦ hμ hd hΞ T Z hT
  have := kanComplex_closedCells_obj 2 (n := 0) _ kB (op (zeroIndex 0))
  have kFt : ∀ (m : SegalGamma) K, SSet.KanComplex (((F ⋙ truncation 2 1).obj m).obj K) :=
    fun m _ => kF m _
  have := kanComplex_closedCells_obj 2 (n := 0) _ kFt (op (zeroIndex 0))
  obtain ⟨q, -, hq⟩ := (isWeakEquivalence_closedCellsMap_app 2 (n := 0) d kFt kB hd₁
    (op (zeroIndex 0))).exists_homotopyInverse
  let t := m ≫ (closedCellsMap 2 (n := 0) p).app (op (zeroIndex 0))
  have hψ : HomotopyClass.mk ((t ≫ q) ≫ (closedCellsMap 2 (n := 0) d).app (op (zeroIndex 0))) =
      HomotopyClass.mk t := by
    rw [Category.assoc, HomotopyClass.mk_comp_congr_right t hq, Category.comp_id]
  obtain ⟨f, hf₁, hf₂⟩ := hφ _ hψ
  let fgt := (closedCellsMap 2 (planarForget E B)).app (op (zeroIndex 0))
  let s := (closedCellsMap 2 (PBordStrGamma.oneColour b (EuclideanSpace ℝ (Fin 2)) E 2 2)).app
    (op (zeroIndex 0))
  let X₀ := stabilisedCells hΞ ≫ (closedCellsMap 2 (n := 1)
    (symmMonoidalFun.strictify Z)).app (op (zeroIndex 1))
  have hs : s ≫ fgt = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← closedCellsMap_comp,
      PBordStrGamma.oneColour_comp_forgetColour, closedCellsMap_id, NatTrans.id_app]
  have h₂ : HomotopyClass.mk ((s ≫ f) ≫ (closedCellsMap 2 (n := 1)
      (ι ≫ symmMonoidalFun.resolutionUnit A)).app (op (zeroIndex 1))) = HomotopyClass.mk X₀ := by
    rw [Category.assoc, HomotopyClass.mk_comp_congr_right s hf₂]
    exact congrArg HomotopyClass.mk ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ X₀) hs).trans (Category.id_comp _)))
  have hc : HomotopyClass.mk f = HomotopyClass.mk (fgt ≫ s ≫ f) := by
    refine eq_of_comp_closedCellsMap ι (symmMonoidalFun.resolutionUnit A) hι kA
      (fun m K => symmMonoidalFun.kanComplex_resolution_obj_obj A m K)
      (fun m K => symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A m K) ?_
    rw [Category.assoc, HomotopyClass.mk_comp_congr_right fgt h₂, hf₂]
  have := kanComplex_closedCells_obj 2 (n := 1) _ kF (op (zeroIndex 1))
  have h₁ : HomotopyClass.mk ((s ≫ f) ≫ (closedCellsMap 2 (n := 1) Φ).app (op (zeroIndex 1))) =
      HomotopyClass.mk (s ≫ (t ≫ q) ≫ truncationCells F rfl) := by
    rw [Category.assoc, HomotopyClass.mk_comp_congr_right s hf₁]
  refine ⟨m, s ≫ t ≫ q, s ≫ f, hm, ?_, h₁.trans (congrArg HomotopyClass.mk ?_), h₂⟩
  · obtain ⟨i, hi, -⟩ := (isIso_truncationCells F).out
    have h := HomotopyClass.mk_comp_congr_left hc
      ((closedCellsMap 2 (n := 1) Φ).app (op (zeroIndex 1)))
    rw [hf₁, Category.assoc fgt (s ≫ f), HomotopyClass.mk_comp_congr_right fgt h₁] at h
    have h' := HomotopyClass.mk_comp_congr_left h i
    simp only [Category.assoc, hi, Category.comp_id] at h'
    refine hψ.symm.trans ((HomotopyClass.mk_comp_congr_left h' _).trans ?_)
    exact congrArg HomotopyClass.mk (by simp only [fgt, Category.assoc])
  · exact (Category.assoc _ _ _).symm

end FusionFieldTheory.Stabilise
