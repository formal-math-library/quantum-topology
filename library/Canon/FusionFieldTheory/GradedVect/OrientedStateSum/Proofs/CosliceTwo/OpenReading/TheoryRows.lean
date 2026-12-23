/-
Rows of planar lines of a coloured theory below a stabilised theory.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowClasses
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.TheoryChains
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.RowValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.BaseTarget

/-!
# Rows of a theory below a stabilised one

The natural surfaces of a theory with colours, restricted to one colour, have in the base the class
of lines of the first directions of the target moved by the unit, and in a fibrant model of the
stabilised theory those lines have the rows of the stabilised lines.

## Main results

* `FusionFieldTheory.CosliceTwo.isInjectivelyFibrant_lineDiagram_gammaUnit`: lines are fibrant.
* `FusionFieldTheory.CosliceTwo.exists_theoryRows`: **the rows of a theory.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord Bundle
open HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Extension (modelUnit modelHom)
open FusionFieldTheory.Stabilise
open CobordismLow.Local (IsTarget model)
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- An index of two directions as two lengths. -/
def lengthsEquivalence :
    SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ≌ (Fin 2 → SimplexCategory)ᵒᵖ :=
  CategoryTheory.Equivalence.mk
    ((prodOpEquiv SimplexCategory).inverse ⋙
      ((Functor.prod (𝟭 SimplexCategory) lineLevelFunctor) ⋙ consFunctor 1).op)
    ((Functor.prod' (Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 0)
      (Pi.eval (fun _ : Fin 2 ↦ SimplexCategory) 1)).op ⋙ (prodOpEquiv SimplexCategory).functor)
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)
    (NatIso.ofComponents (fun k ↦ Iso.op (Pi.isoMk fun i ↦ match i with
        | 0 => Iso.refl _
        | 1 => Iso.refl _)) fun f ↦ Quiver.Hom.unop_inj (funext fun i ↦ by
      fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))

/-- **The lines of a functor with fibrant diagram are fibrant.** -/
theorem isInjectivelyFibrant_lineDiagram_gammaUnit
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (hC : IsFibrantFamily C) :
    Canon.IsInjectivelyFibrant (lineDiagram (gammaUnit C)) := by
  have h : ∀ (m : ℕ) a, Canon.IsInjectivelyFibrant
      (lineLevelFunctor.op ⋙ (C.obj (m : SegalGamma)).curry.obj (op a)) := fun m a ↦
    (((hC.obj (m : SegalGamma)).comp_equivalence lengthsEquivalence).sectR (op a)).of_diagramIso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {k k'} v ↦
        (Category.comp_id _).trans (Category.id_comp _).symm)
  exact isInjectivelyFibrant_whiskered_hoPullback lineLevelFunctor.op _ _ (h 1 ⦋1⦌)
    (isInjectivelyFibrant_whiskered_tensor _ (h 0 ⦋0⦌) (h 0 ⦋0⦌))
    (isInjectivelyFibrant_whiskered_tensor _ (h 1 ⦋0⦌) (h 1 ⦋0⦌))

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {B : Type} [TopologicalSpace B]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {GZ : Canon.GammaSpace.{0} 3} (hGZ : GZ.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hGZ' : Canon.IsInjectivelyFibrant GZ)
  {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2)}
  (kD : ∀ (m : SegalGamma) K, SSet.KanComplex ((D.obj m).obj K))
  {ι : D ⟶ A} (Φ : D ⟶ ofGammaSpace GZ)
  (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
  (hB : ∀ n, IsTarget ((baseFamily (firstTwo.obj GZ)).obj n))
  {r : doubleBase (firstTwo.obj GZ) ⟶ Functor.curry.obj (model (D ⋙ truncation 2 1))}
  (hr : Functor.whiskerRight Φ (truncation 2 1) ≫ doubleUnit (firstTwo.obj GZ) ≫ r =
    modelUnit (D ⋙ truncation 2 1))
  {FZ : Canon.GammaSpace.{0} 3} (hFZ : Canon.IsInjectivelyFibrant FZ)
  (α : symmMonoidalFun.resolution A ⟶ ofGammaSpace FZ) (ω : ofGammaSpace GZ ⟶ ofGammaSpace FZ)
  (hω : Φ ≫ ω = ι ≫ symmMonoidalFun.resolutionUnit A ≫ α)
  {Ξ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ →
    TotalSpace (EuclideanSpace ℝ (Fin 3)) E'} (hΞ : IsStabilisingIso Ξ)

include hGZ hGZ' kD hΦ hB hr hFZ hω in
/-- **The rows of a coloured theory below a stabilised one.** See the module's doc. -/
theorem exists_theoryRows (b : B)
    (T : (symmMonoidalFun (colouredPlanar E B) (familyObj (levels GZ))).Obj)
    (Z₃ : (symmMonoidalFun (oriented E') A).Obj)
    (hT : SSet.π₀.mk (X := (symmMonoidalFun (colouredPlanar E B)
          (Functor.curry.obj (model (A ⋙ truncation 2 1)))).core)
        (symmMonoidalFun.postcompObj
          ((forget GZ ≫ r) ≫ modelHom (Functor.whiskerRight ι (truncation 2 1))) T) =
      SSet.π₀.mk (symmMonoidalFun.postcompObj (modelUnit (A ⋙ truncation 2 1))
        ((truncationPrecomp (stabiliseTruncated 2 2 (colourStabilisation B Ξ)
          (isStabilisingIso_colourStabilisation B hΞ)) A).app (op ⦋0⦌) Z₃)))
    {z₀ : ((levelsTotal GZ 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
    {g : lineDiagram (gammaUnit (colouredPlanar E B)) ⟶ surfaces GZ 1 (totalUnitPoint z₀)}
    (hg : SameClass (g ≫ surfaceLines z₀ ≫
        gammaLines (symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels GZ))) ≫
          Canon.InjectiveReplacement.unit _)
      (gammaLines (symmMonoidalFun.strictify T) ≫ Canon.InjectiveReplacement.unit _)) :
    let t := PBordStrGamma.oneColour b (EuclideanSpace ℝ (Fin 2)) E 2 2 ≫
      stabiliseTruncated 2 2 (colourStabilisation B Ξ)
        (isStabilisingIso_colourStabilisation B hΞ) ≫
      Functor.whiskerRight (symmMonoidalFun.strictify Z₃ ≫ α) (truncation 2 1)
    let u := (ofGammaSpace FZ).map (SegalGamma.unitHom (1 : ℕ))
    let Λ : lineDiagram (gammaUnit (planar E)) ⟶ lineDiagram (truncatedMap u) :=
      gammaLines (A := planar E) (B := ofGammaSpace FZ ⋙ truncation 2 1) t
    let β : unitLineDiagram ((planar E).obj ((0 : ℕ) : SegalGamma)) ⟶
        unitLineDiagram (truncated ((ofGammaSpace FZ).obj ((0 : ℕ) : SegalGamma))) :=
      unitLineMap (t.app ((0 : ℕ) : SegalGamma))
    unitLines (gammaUnit (planar E)) ≫ Λ = β ≫ unitLines (truncatedMap u) ∧
      ∃ s : lineDiagram (gammaUnit (planar E)) ⟶ lineDiagram (gammaUnit (firstTwo.obj GZ)),
        SameClass ((gammaLines (PBordStrGamma.oneColour b (EuclideanSpace ℝ (Fin 2)) E 2 2) ≫ g) ≫
            baseLines z₀) (s ≫ baseUnitLines GZ) ∧
          SameClass (s ≫ lineDiagramMap (u := gammaUnit (firstTwo.obj GZ)) (u' := truncatedMap u)
              (truncatedMap (ω.app ((0 : ℕ) : SegalGamma)))
              (truncatedMap (ω.app ((1 : ℕ) : SegalGamma)))
              ((Functor.whiskerRight ω (truncation 2 1)).naturality (SegalGamma.unitHom (1 : ℕ))) ≫
              hubRows u)
            (Λ ≫ hubRows u) := by
  intro t u Λ β
  refine ⟨unitLines_map _ _ _, ?_⟩
  have hF : IsTarget (firstTwo.obj GZ) :=
    CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete
      (CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation
        (HigherCat.Bridge.isSymmetricMonoidalComplete_ofGammaSpace hGZ))
  obtain ⟨s, hs, hsame⟩ := exists_sameClass_rowLines (Φ := Φ) (ι := ι)
    (d := doubleUnit (firstTwo.obj GZ)) (p := forget GZ)
    (r := r ≫ modelHom (Functor.whiskerRight ι (truncation 2 1)))
    (μ := modelUnit (A ⋙ truncation 2 1)) kD (fun m K ↦ hGZ'.kanComplex_obj _)
    (fun m K ↦ Codiagonal.kanComplex_obj (hB _) _) hΦ
    (fun m K ↦ isWeakEquivalence_doubleUnit hF m K)
    (fun m K ↦ Extension.isWeakEquivalence_modelUnit _ m K)
    ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun t ↦ CategoryStruct.comp t _) ((Category.assoc _ _ _).trans hr)).trans
        (Extension.modelUnit_naturality _))))
    hω
    (isInjectivelyFibrant_lineDiagram_gammaUnit
      (Colour.isInjectivelyFibrant_uncurry_firstTwo hGZ'))
    (isInjectivelyFibrant_lineDiagram_familyObjUnit hB)
    (isInjectivelyFibrant_lineDiagram_gammaUnit
      (Colour.isInjectivelyFibrant_uncurry_firstTwo hFZ))
    (stabiliseTruncated 2 2 (colourStabilisation B Ξ) (isStabilisingIso_colourStabilisation B hΞ))
    T Z₃
    ((congrArg (fun t ↦ SSet.π₀.mk (symmMonoidalFun.postcompObj t T))
      (Category.assoc _ _ _)).symm.trans hT)
    (x := g ≫ surfaceLines z₀)
    (by simpa only [Category.assoc] using hg)
    (PBordStrGamma.oneColour b (EuclideanSpace ℝ (Fin 2)) E 2 2)
  refine ⟨s, ?_, ?_⟩
  · refine Eq.trans ?_ hs.symm
    exact congrArg (fun f ↦ SSet.π₀.mk (Canon.mapSpace.ofHom f))
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm))
  · exact (congrArg (fun f ↦ SSet.π₀.mk (Canon.mapSpace.ofHom f)) (Category.assoc _ _ _).symm).trans
      (Canon.mapSpace.π₀_mk_ofHom_comp_right hsame (hubRows u))

end FusionFieldTheory.CosliceTwo
