/-
The nerve of a finite group into the lifts at the regular boundary.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PairAdjoints
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ColourLift
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.ConjugateEdges
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.LiftEdges
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.SelectedFamily

/-!
# The nerve of a group into the lifts at the regular boundary

The lifts of a theory at a point, where their pinned values are a component equivalence, are a
component of the pinned edges of the model of the target into which the given one includes. A lift
whose pinned edge is up to invertible ends the image of a 1-morphism that is in turn conjugate to
the regular boundary of a finite tensor category lies in the component of that boundary. So when
the category has a fibre functor, loops of lifts composing as a finite group come from a map of
the nerve of the group.

## Main results

* `FusionFieldTheory.Colour.exists_map_nerve_lifts`: **the map of the nerve into the lifts.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherBord CobordismLow
open HigherCat hiding cellIndex pinned decalage
open HigherCat.Bridge (mapPoint pinned pinnedι mapPoint_pinnedι_pinnedMap)
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.Local (model)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DualLink (IsComponentInclusion)
open FusionFieldTheory.Extension (toModel modelMap targetMap targetHom)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels pointIndex unitLabel edgePins sourceMark
  targetMark)
open FusionFieldTheory.CircleValue (joinCurves headRestrict tailRestrict pointFrom unitVertices
  modelUnit rowPoint pinnedValue)
open FusionFieldTheory.Dualizable (labelReading truncationCells oneArr)
open TensorCat
open TensorCat.FinTensorCat (vect)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Colour

/-- The maps of cells compose on points. -/
private theorem mapPoint_cellsMap_comp {X Y Z : NUpleSimplicialSpace.{0} 2} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    {N : ℕ} (x : HigherCat.Bridge.levelPoint (X.cells 1) N) :
    mapPoint (Bridge.cellsMap 1 ψ) (mapPoint (Bridge.cellsMap 1 φ) x) =
      mapPoint (Bridge.cellsMap 1 (φ ≫ ψ)) x :=
  rfl

variable {k : Type} [Field k] [IsAlgClosed k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1))
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {F : C ⟶ A ⋙ truncation 2 1} (hF : ∀ n K, IsComponentInclusion ((F.app n).app K))

include hF in
/-- **The map of the nerve into the lifts.** At a lift whose pinned edge is conjugate to a
1-morphism over the regular boundary of a category with a fibre functor, loops composing as a
finite group are the edges of a map of the nerve of the group. -/
theorem exists_map_nerve_lifts {E : FinTensorCat.{0, 0, 1} k}
    (hE : Simple (𝟙_ E.carrier))
    (hs : ∀ x : 𝟙_ E.carrier ⟶ 𝟙_ E.carrier, ∃ c : k, x = c • 𝟙 (𝟙_ E.carrier))
    {N : FinBimodCat k E (vect k)}
    (c : FinBimodCat.Composite (vectRegular E) N (FinBimodCat.regular (vect k)))
    {p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌} {K : SSet.{0}} [SSet.KanComplex K]
    {W : joinCurves ⋙ tensorRight K ⟶ onLevels shiftLevels ⋙ model C} {φ : joinCurves ⟶ model C}
    {hh : W ≫ headRestrict (model C) = pointFrom _ ≫ unitVertices C p}
    {ht : W ≫ tailRestrict (model C) = Canon.mapSpace.proj joinCurves K ≫ φ}
    (hτ : IsComponentEquivalence (pinnedValue W hh ht))
    {a : LabelBicat hC oneLabel} {fl : unitLabel p hC oneLabel ⟶ a} {s : K _⦋0⦌}
    {f : (⟨sourceMark (Functor.curry.obj (model C)) (modelUnit p)⟩ :
        LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) ((1 : ℕ) : SegalGamma)) ⟶
      ⟨targetMark (Functor.curry.obj (model C)) (rowPoint φ)⟩}
    (hf : f.edge = (pinnedValue W hh ht ≫ edgePins _ _ _).app (op ⦋0⦌) s)
    {D₀ : (targetMap hC (Local.isSymmetricMonoidalComplete_curry_model hC) (toModel C)
        ((1 : ℕ) : SegalGamma)).obj (unitLabel p hC ((1 : ℕ) : SegalGamma)) ⟶ _}
    {D₁ : (targetMap hC (Local.isSymmetricMonoidalComplete_curry_model hC) (toModel C)
        ((1 : ℕ) : SegalGamma)).obj a ⟶ _}
    (hD₀ : IsInvertible D₀) (hD₁ : IsInvertible D₁)
    (hD : Nonempty ((targetHom (toModel C) rfl rfl).obj fl ≫ D₁ ≅ D₀ ≫ f))
    {il : (targetMap hC hA₂ F oneLabel).obj (unitLabel p hC oneLabel) ⟶
      (labelReading P hA₂).pt (vect k)}
    {jl : (labelReading P hA₂).pt E ⟶ (targetMap hC hA₂ F oneLabel).obj a}
    (hil : IsInvertible il) (hjl : IsInvertible jl)
    (hfl : Nonempty ((targetMap hC hA₂ F oneLabel).map fl ≅
      il ≫ (labelReading P hA₂).one (vectRegular E) ≫ jl))
    {G : Type} [Group G] [Finite G] (l : G → (Δ[1] ⟶ K))
    (hl : ∀ γ i, intervalVertex i ≫ l γ = SSet.const s)
    (hmul : ∀ γ δ, HoArrow.IsComposite (pathArrow (l γ)) (pathArrow (l δ))
      (pathArrow (l (γ * δ)))) :
    ∃ f : nerve (SingleObj G) ⟶ K,
      f.app (op ⦋0⦌) ((CategoryTheory.Functor.const (Fin 1)).obj (SingleObj.star G)) = s ∧
      ∀ γ : G, pathArrow (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (show SingleObj.star G ⟶ SingleObj.star G from γ)))) =
          pathArrow (l γ⁻¹) := by
  let A' := A ⋙ truncation 2 1
  have hN := Local.isSymmetricMonoidalComplete_curry_model hA₂
  let ψ : (A.obj (1 : ℕ)).cells 1 ⟶
      NUpleSimplicialSpace.cells 1 ((Functor.curry.obj (model A')).obj (1 : ℕ)) :=
    (truncationCells (A.obj (1 : ℕ))).hom ≫ Bridge.cellsMap 1 ((toModel A').app (1 : ℕ))
  refine exists_map_nerve_of_edges P (ψ := ψ) hE hs c (fun a b => (hN.2 (1 : ℕ)).2.1 _)
    (fun a b => (isWeakEquivalence_of_isIso
      (((truncationCells (A.obj (1 : ℕ))).hom.app a).app b)).comp
        (Extension.isWeakEquivalence_toModel _ _))
    (CircleValue.isComponentEquivalence_liftEdges hF hτ) ?_ l hl hmul
  obtain ⟨iD⟩ := hD
  obtain ⟨ifl⟩ := hfl
  have e₁ := (π₀_pinnedι_eq_of_conj hD₀ hD₁ iD).symm
  have e₂ := (π₀_pinnedι_eq_of_iso ifl).trans
    ((π₀_pinnedι_comp_left hil _).trans (π₀_pinnedι_comp_right _ hjl))
  let cM := Bridge.cellsMap 1 ((modelMap F).app (1 : ℕ))
  let cT := Bridge.cellsMap 1 ((toModel C).app (1 : ℕ))
  let cT' := Bridge.cellsMap 1 ((toModel A').app (1 : ℕ))
  let cF := Bridge.cellsMap 1 (F.app (1 : ℕ))
  have eT : (toModel C).app (1 : ℕ) ≫ (modelMap F).app (1 : ℕ) =
      F.app (1 : ℕ) ≫ (toModel A').app (1 : ℕ) :=
    ((NatTrans.comp_app (toModel C) (modelMap F) _).symm.trans
      (congrArg (fun t : C ⟶ Functor.curry.obj (model A') => t.app (1 : ℕ))
        (Extension.toModel_modelMap F))).trans (NatTrans.comp_app F (toModel A') _)
  have sq : ∀ x : HigherCat.Bridge.levelPoint ((C.obj (1 : ℕ)).cells 1) 1,
      mapPoint cM (mapPoint cT x) = mapPoint cT' (mapPoint cF x) := fun x =>
    (mapPoint_cellsMap_comp _ _ x).trans
      ((congrArg (fun t => mapPoint (Bridge.cellsMap 1 t) x) eT).trans
        (mapPoint_cellsMap_comp _ _ x).symm)
  have imageπ : ∀ {V V' : SimplicialObject (SimplicialObject SSet.{0})} (χ : V ⟶ V')
      {x y : HigherCat.Bridge.levelPoint V 1}, SSet.π₀.mk x = SSet.π₀.mk y →
      SSet.π₀.mk (mapPoint χ x) = SSet.π₀.mk (mapPoint χ y) := fun {_ _} χ {_ _} h =>
    HigherCat.Bridge.π₀_mk_app_eq ((χ.app (op ⦋1⦌)).app (op ⦋0⦌)) h
  refine (congrArg SSet.π₀.mk ((congrArg (fun z => mapPoint (pinnedι _)
    (mapPoint (HigherCat.Bridge.pinnedMap cM) z)) hf.symm).trans
      (mapPoint_pinnedι_pinnedMap cM f.edge))).trans ?_
  refine (imageπ cM e₁).trans ?_
  refine (congrArg SSet.π₀.mk ((congrArg (mapPoint cM)
    (mapPoint_pinnedι_pinnedMap cT fl.edge)).trans (sq _))).trans ?_
  refine (congrArg (fun z => SSet.π₀.mk (mapPoint cT' z))
    (mapPoint_pinnedι_pinnedMap cF fl.edge).symm).trans ?_
  refine (imageπ cT' e₂).trans ?_
  exact congrArg (fun z => SSet.π₀.mk (mapPoint cT' z))
    (mapPoint_pinnedι_pinnedMap (truncationCells (A.obj (1 : ℕ))).hom
      (oneArr P (vectRegular E)).edge)

end FusionFieldTheory.Colour
