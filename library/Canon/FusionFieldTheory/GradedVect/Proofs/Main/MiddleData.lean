/-
The loops of the middle at a selected lift of the regular boundary.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.MiddleRealisers
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.PinnedLoops
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SecondRegular
import Canon.FusionFieldTheory.Proofs.Boundary.RegularAction
import Canon.FusionFieldTheory.Proofs.Extension.ModelInclusion
import Canon.FusionFieldTheory.Proofs.Powers.CircleLoop

/-!
# The loops at the middle

For shifted cells of a family of lifts with a member over the realised lift of the regular
boundary of `Vec_G^ω`, whose actions come from loops of parameters, there are maps out of the
circle composing as `G` along which every lift of the values at the middle of a cut circle with
constant pins has loops of distinct classes.

## Main results

* `FusionFieldTheory.exists_middleLoops`: **the loops, separated at the middle.**
-/

open CategoryTheory Simplicial Opposite CobordismLow
open MonoidalCategory (tensorRight)
open HigherCat hiding cellIndex pinned decalage
open HigherCat.Bridge (pinned pinnedι levelPoint vertexApp)
open HigherCat.NUpleSimplicialSpace (truncation)
open TensorCat hiding IsInvertible
open CobordismLow.DimensionOne (openBord toListBord)
open CobordismLow.DimensionOne.Lists (familyVertex singlePoint)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.DualLink (IsComponentInclusion)
open CobordismLow.Slices (circleVertex UnitCircle)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Extension (targetMap modelMap toModel forgetColour)
open FusionFieldTheory.Codiagonal (pointIndex unitLabel decalage joinIndex joinRestrict onLevels
  shiftLevels realiseUnder edgePins)
open FusionFieldTheory.CircleValue (curves joinCurves fromTotal IsShiftedUpToPath familyAt
  pointAt headRestrict tailRestrict pointFrom unitVertices pinnedValue rowPoint modelUnit)
open FusionFieldTheory.Dualizable (TCReading)
open FusionFieldTheory.Boundary
open FusionFieldTheory.BicatCoslice (homMk)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory

open TensorCat.FinTensorCat (vect)

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  {C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
  {hC' : IsSymmetricMonoidalComplete C'}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model C'))}
  {k : Type} [Field k] (F : D ⋙ truncation 2 1 ⟶ C')
  (hF : ∀ n K, IsComponentInclusion ((F.app n).app K))
  (harr : ∀ a, ContainsArrows ((HigherCat.Bridge.cellsMap 1 (F.app oneLabel)).app a))
  (R : TCReading k (LabelBicat hC' oneLabel))
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)

set_option maxHeartbeats 600000 in
-- The statement carries every binder of the squares and of the selected member.
include hF harr in
/-- **The loops, separated at the middle.** For shifted cells of lifts over the realised lift of the
regular boundary, whose actions come from loops of parameters, some maps `l g` out of the circle
compose as `G`, and along them every lift of the values at the middle with constant pins has loops
with different classes for different elements. -/
theorem exists_middleLoops (hd : HasDuals (D ⋙ truncation 2 1))
    -- the member over the lift of the regular boundary
    (p : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌)
    {a' : LabelBicat hC oneLabel} {f : unitLabel p hC oneLabel ⟶ a'}
    {x₀ : ((Codiagonal.obj (decalage (D ⋙ truncation 2 1))).obj (1 : ℕ)).Obj}
    (hx₀ : hoCat.mk x₀ = (realiseUnder p hC oneLabel).obj ⟨a', f⟩) {S : SSet.{0}}
    (φ : S ⟶ coherentNat curves
      (Functor.uncurry.obj (Codiagonal.obj (decalage (D ⋙ truncation 2 1)))))
    (s : S _⦋0⦌)
    (hval : SSet.π₀.mk ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌)
      (φ.app (op ⦋0⦌) s)) = SSet.π₀.mk x₀)
    {ej : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj (decalage (D ⋙ truncation 2 1)))) ⟶
        model (decalage (D ⋙ truncation 2 1))}
    (hej : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ ej =
      Functor.whiskerLeft joinIndex (fromTotal (decalage (D ⋙ truncation 2 1))) ≫
        joinRestrict (decalage (D ⋙ truncation 2 1)))
    {gj : model (decalage (D ⋙ truncation 2 1)) ⟶
      onLevels shiftLevels ⋙ model (D ⋙ truncation 2 1)}
    (hgs : IsShiftedUpToPath gj)
    {W : joinCurves ⋙ tensorRight S ⟶ onLevels shiftLevels ⋙ model (D ⋙ truncation 2 1)}
    {H : (joinCurves ⋙ tensorRight S) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      onLevels shiftLevels ⋙ model (D ⋙ truncation 2 1)}
    (hH₀ : ∀ d, SSet.ι₀ ≫ H.app d =
      (Functor.whiskerLeft joinIndex (strictHom (familyTheory φ)) ≫ ej ≫ gj).app d)
    (hH₁ : ∀ d, SSet.ι₁ ≫ H.app d = W.app d)
    (hh : W ≫ headRestrict (model (D ⋙ truncation 2 1)) = pointFrom _ ≫ unitVertices _ p)
    {φt : joinCurves ⟶ model (D ⋙ truncation 2 1)}
    (htl : W ≫ tailRestrict (model (D ⋙ truncation 2 1)) =
      Canon.mapSpace.proj joinCurves S ≫ φt)
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel} {g : a ⟶ b}
    (hge : g.edge = (pinnedValue W hh htl ≫
      edgePins (Functor.curry.obj (model (D ⋙ truncation 2 1))) (rowPoint φt)
        (modelUnit p)).app (op ⦋0⦌) s)
    {D₀ : (targetMap hC (Local.isSymmetricMonoidalComplete_curry_model hC) (toModel _)
      oneLabel).obj (unitLabel p hC oneLabel) ⟶ a}
    {D₁ : (targetMap hC (Local.isSymmetricMonoidalComplete_curry_model hC) (toModel _)
      oneLabel).obj a' ⟶ b}
    (hD₀ : IsInvertible D₀) (hD₁ : IsInvertible D₁)
    (hg : Nonempty ((targetMap hC (Local.isSymmetricMonoidalComplete_curry_model hC) (toModel _)
      oneLabel).map f ≫ D₁ ≅ D₀ ≫ g))
    (hloops : ∀ ρ : G → (g ⟶ g), (∀ γ, IsIso (ρ γ)) → (∀ γ δ, ρ γ ≫ ρ δ = ρ (γ * δ)) →
      ∃ l : G → (Δ[1] ⟶ S),
        (∀ γ i, intervalVertex i ≫ l γ = SSet.const s) ∧
        (∀ γ, IsPathCell (ρ γ) (l γ ≫ pinnedValue W hh htl ≫
          edgePins (Functor.curry.obj (model (D ⋙ truncation 2 1))) (rowPoint φt)
            (modelUnit p))) ∧
        ∀ γ δ, HoArrow.IsComposite (pathArrow (l γ)) (pathArrow (l δ)) (pathArrow (l (γ * δ))))
    -- the lift of the regular boundary
    {i : (targetMap hC hC' F oneLabel).obj (unitLabel p hC oneLabel) ⟶ R.pt (vect k)}
    {j : R.pt (VecG.finTensorCat k ω) ⟶ (targetMap hC hC' F oneLabel).obj a'}
    (hi : IsInvertible i) (hj : IsInvertible j)
    (hf : Nonempty ((targetMap hC hC' F oneLabel).map f ≅
      i ≫ R.one (vectRegular (VecG.finTensorCat k ω)) ≫ j))
    -- the squares at the regular boundary
    {x : FinTensorCat.{0, 0, 1} k → LabelBicat hN oneLabel}
    {e : ∀ B, Bicategory.Equivalence ((toModelReading hN R).pt B) (x B)}
    {o : LabelBicat hN noLabel} (ux : ∀ B, TensorObj hN (x B) (x (vect k)) (x B))
    {zu : TripleObj hN (x (vect k)) (x (vect k)) (x (vect k))} {t : LabelBicat hN oneLabel}
    {wm : TensorObj hN (x (VecG.finTensorCat k ω)) (x (VecG.finTensorCat k ω).mop) (x E)}
    {wt : TensorObj hN (x E) (x (VecG.finTensorCat k ω)) t}
    {wt' : TensorObj hN (x (VecG.finTensorCat k ω)) (x E) t}
    {zt : TripleObj hN (x (VecG.finTensorCat k ω)) (x (VecG.finTensorCat k ω).mop)
      (x (VecG.finTensorCat k ω))}
    (hu : TripleObj.Bracketing zu (ux (vect k)) (ux (vect k)) (ux (vect k)) (ux (vect k)))
    (ht : TripleObj.Bracketing zt wm wt wm.swap wt')
    (hv : (labelMap hN (SegalGamma.unitHom oneLabel)).obj o = x (vect k))
    (hue : (labelMap hN (SegalGamma.unitHom twoLabel)).obj o = (ux (vect k)).pair)
    (hzu : (labelMap hN (SegalGamma.unitHom threeLabel)).obj o = zu.triple)
    (hx : ∀ B, (labelMap hN (gammaToZero 1)).obj (x B) = o ∧
      (labelMap hN inlLabel).obj (x B) = (ux B).pair ∧
      (labelMap hN inrLabel).obj (x B) = (ux B).swap.pair)
    {u₀ : x (vect k) ⟶ x (VecG.finTensorCat k ω)}
    (hu₁ : u₀ = ((toModelReading hN R).conj e).one (vectRegular (VecG.finTensorCat k ω)))
    {v₀ : x (vect k) ⟶ x (VecG.finTensorCat k ω).mop}
    (hv₁ : v₀ = ((toModelReading hN R).conj e).one (vectRegular (VecG.finTensorCat k ω).mop))
    (ju : (TensorObj.tensor (ux (vect k)) wm).obj (u₀, v₀) ≅
      ((toModelReading hN R).conj e).one (vectRegular E))
    (hju : ∀ (h : vectRegular (VecG.finTensorCat k ω) ⟶ vectRegular (VecG.finTensorCat k ω))
      (a : (VecG.finTensorCat k ω).carrier),
      Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
        (VecG.finTensorCat k ω).carrier) ≅ a) →
        ∃ T : vectRegular E ⟶ vectRegular E,
          (TensorObj.tensor (ux (vect k)) wm).map (Prod.mkHom (eqToHom hu₁ ≫
              ((toModelReading hN R).conj e).two h ≫ eqToHom hu₁.symm) (𝟙 v₀)) ≫ ju.hom =
            ju.hom ≫ ((toModelReading hN R).conj e).two T ∧
          Nonempty (T.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
            P.functor.obj (a, MonoidalCategoryStruct.tensorUnit _)))
    (jv : (TensorObj.tensor (ux (vect k)) wm).obj (u₀, v₀) ≅
      ((toModelReading hN R).conj e).one (vectRegular E))
    (hjv : ∀ (h : vectRegular (VecG.finTensorCat k ω).mop ⟶
        vectRegular (VecG.finTensorCat k ω).mop) (b : (VecG.finTensorCat k ω).mop.carrier),
      Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
        (VecG.finTensorCat k ω).mop.carrier) ≅ b) →
        ∃ T : vectRegular E ⟶ vectRegular E,
          (TensorObj.tensor (ux (vect k)) wm).map (Prod.mkHom (𝟙 u₀) (eqToHom hv₁ ≫
              ((toModelReading hN R).conj e).two h ≫ eqToHom hv₁.symm)) ≫ jv.hom =
            jv.hom ≫ ((toModelReading hN R).conj e).two T ∧
          Nonempty (T.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
            P.functor.obj (MonoidalCategoryStruct.tensorUnit _, b)))
    {c : x (vect k) ⟶ x E} {ev : x E ⟶ x (vect k)} (hev : IsEvaluation wm.swap ev)
    (adjb : Bicategory.Adjunction
      ((TensorObj.bendBefore (ux (VecG.finTensorCat k ω)).swap wm.swap ev).obj v₀) u₀)
    (β : c ⟶ (TensorObj.tensor (ux (vect k)) wm.swap).obj (v₀, u₀))
    (ε₀ : (TensorObj.tensor (ux (vect k)) wm).obj (u₀, v₀) ≫ ev ⟶ 𝟙 (x (vect k)))
    (hzig : homMk (X := (⟨x (VecG.finTensorCat k ω), u₀⟩ : BicatCoslice (x (vect k))))
        (Y := ⟨t, (TensorObj.tensor (ux (vect k)) wt).obj
          ((TensorObj.tensor (ux (vect k)) wm).obj (u₀, v₀), u₀)⟩)
        ((TensorObj.tensor (ux (VecG.finTensorCat k ω)) wt').obj (𝟙 _, c))
        (bracketedCell hu ht (TensorObj.unitRightIso (ux (vect k)) (ux (VecG.finTensorCat k ω))
          (hx _).2.1 (hx _).2.1 (hx _).1 (hx _).1 hv) β u₀) ≫
      homMk (Y := ⟨x (VecG.finTensorCat k ω), u₀⟩)
        (evBesideSelf wt (ux (VecG.finTensorCat k ω)).swap ev)
        (closedCell wt (TensorObj.unitLeftIso (ux (vect k)) (ux (VecG.finTensorCat k ω)).swap
          ((hx _).2.2.trans (congrArg TensorObj.pair (swap_eq_self (ux (vect k)) o hue)))
          (hx _).2.2 (hx _).1 (hx _).1 hv) ε₀ u₀) =
      𝟙 (⟨x (VecG.finTensorCat k ω), u₀⟩ : BicatCoslice (x (vect k))))
    (hunit : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN (modelMap F)
        oneLabel).obj ((targetMap hC (Local.isSymmetricMonoidalComplete_curry_model hC) (toModel _)
          oneLabel).obj (unitLabel p hC oneLabel)) = x (vect k))
    -- the cut circle
    {Y : Type} [TopologicalSpace Y] (cc : C(UnitCircle, Y))
    {σ : (curves.obj (DimensionOne.Index.mk 1 2)) _⦋0⦌}
    (hσ : ((forgetColour Y).app _).app (op ⦋0⦌) (circleVertex cc) = σ) :
    ∃ l : G → (circle ⟶ S),
      ((∀ γ, (l γ).app (op ⦋0⦌) circleBase = s) ∧
        (∀ γ i, intervalVertex i ≫ circleProj ≫ l γ = SSet.const s) ∧
        (∀ γ δ, HoArrow.IsComposite (pathArrow (circleProj ≫ l γ)) (pathArrow (circleProj ≫ l δ))
          (pathArrow (circleProj ≫ l (γ * δ)))) ∧
        Function.Injective fun γ => pathArrow (circleProj ≫ l γ)) ∧
      ∀ (T : S ⟶ (pinned (labelCells (model (D ⋙ truncation 2 1)) 1) _⦋1⦌) _⦋0⦌)
        (q : Fin 2 → levelPoint (pinned (labelCells (model (D ⋙ truncation 2 1)) 1)) 0),
        T ≫ ((pinnedι (labelCells (model (D ⋙ truncation 2 1)) 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
          familyAt W 1 (pointAt ((curves.map (CircleValue.corner 1)).app (op ⦋0⦌) σ)) →
        (∀ v : Fin 2, T ≫ vertexApp (pinned (labelCells (model (D ⋙ truncation 2 1)) 1))
          (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (q v)) →
        ∀ γ δ, (pathArrow ((circleProj ≫ l γ) ≫ T)).map
            (constMap (pinned (labelCells (model (D ⋙ truncation 2 1)) 1) _⦋1⦌)) =
          (pathArrow ((circleProj ≫ l δ) ≫ T)).map
            (constMap (pinned (labelCells (model (D ⋙ truncation 2 1)) 1) _⦋1⦌)) → γ = δ := by
  subst hu₁ hv₁
  have hM := Local.isSymmetricMonoidalComplete_curry_model hC
  have hff := fun a b : LabelBicat hM oneLabel ↦
    Extension.full_faithful_modelMap (hM' := hN) hF harr a b
  have := (hff a b).1
  have := (hff a b).2
  -- the action and its loops
  obtain ⟨U₀, U₁, hU₀, hU₁, ⟨iu⟩⟩ := exists_firstRegular hC F R hi hj hf e hD₀ hD₁ hg
  obtain ⟨ρ, hρi, hρ, hρ', -⟩ := Boundary.exists_regularAction ((toModelReading hN R).conj e)
    (targetMap hM hN (modelMap F) oneLabel) ω hU₀ hU₁ iu
  obtain ⟨l₁, hl₁, hlρ, hmul⟩ := hloops ρ hρi hρ
  choose l hl hlb using fun γ ↦ exists_circle_desc (l₁ γ) (hl₁ γ)
  obtain rfl : l₁ = fun γ ↦ circleProj ≫ l γ := funext fun γ ↦ (hl γ).symm
  -- the lifts at the framed point and at the middle
  obtain ⟨y, hy⟩ := CircleValue.exists_pins_pinnedValue W hh htl s
  refine ⟨l, ⟨hlb, hl₁, hmul, fun γ δ e ↦ hρ' ((hlρ γ).eq ((hlρ δ).trans ?_))⟩,
    fun T q hT hTv γ δ he ↦ ?_⟩
  · exact congrArg (HoArrow.map _) (((pathArrow_map _ _).symm.trans
      (congrArg (HoArrow.map _) e.symm)).trans (pathArrow_map _ _))
  exact CircleValue.eq_of_middlePathArrow_eq W hh htl P
    (Canon.InjectiveReplacement.map (Functor.uncurry.map F)) ((toModelReading hN R).conj e)
    (ux (vect k)) wm ju (fun h c hc ↦ (hju h c hc).imp fun _ hT ↦ ⟨(congrArg
      (fun q ↦ (TensorObj.tensor (ux (vect k)) wm).map (Prod.mkHom q (𝟙 _)) ≫ ju.hom)
        ((Category.id_comp _).trans (Category.comp_id _))).symm.trans hT.1, hT.2⟩)
    jv (fun h c hc ↦ (hjv h c hc).imp fun _ hT ↦ ⟨(congrArg
      (fun q ↦ (TensorObj.tensor (ux (vect k)) wm).map (Prod.mkHom (𝟙 _) q) ≫ jv.hom)
        ((Category.id_comp _).trans (Category.comp_id _))).symm.trans hT.1, hT.2⟩)
    cc hσ (CircleValue.pinnedValue_edgePins_pinnedι W hh htl) hy
    (fun n o ho Φ y₃ hΦ _ p₂ q₂ v hv₂ ↦ exists_secondRegular hC F R hd p hx₀ φ s hval hej hgs
      hH₀ hH₁ ho hi hj hf ux hu ht hv hue hzu hx rfl rfl hev adjb β ε₀ hzig hunit
      (congrArg SSet.π₀.mk ((congrArg _ hv₂).trans
        (congrArg (fun t ↦ t.app (op ⦋0⦌) s) hΦ))))
    hge hU₀ hU₁ iu ρ hρ hρ' l hl₁ hlρ hT hTv he

end FusionFieldTheory
