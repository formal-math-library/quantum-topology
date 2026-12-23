/-
The values at the framed point and at a downward point at the regular boundaries.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.MiddleRealisers
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.PointReading
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.SecondPoint
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedArcSquares

/-!
# The values at the two points of the middle

A 1-morphism joined by invertible ends to the image of a lift of the regular boundary of
`Vec_G^ω` is carried to that boundary between invertible 1-morphisms. For shifted cells of
theories of curves over a realised such lift the value at a curve whose list is one downward
point is likewise the regular boundary of the opposite category: the class of this value is
realised from the partner of the lift, which the squares at the regular boundaries carry to that
boundary.

## Main results

* `FusionFieldTheory.exists_firstRegular`: the boundary at the framed point.
* `FusionFieldTheory.exists_secondRegular`: **the boundary at the second point.**
-/

open CategoryTheory Simplicial Opposite CobordismLow
open MonoidalCategory (tensorRight)
open HigherCat hiding cellIndex pinned decalage
open HigherCat.Bridge (pinnedι mapPoint levelPoint pinnedMap_comp_pinnedι)
open TensorCat hiding IsInvertible
open CobordismLow.DimensionOne (openBord toListBord)
open CobordismLow.DimensionOne.Lists (familyVertex singlePoint)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Extension (targetMap modelMap toModel)
open FusionFieldTheory.Codiagonal (pointIndex unitLabel unitPoint labelMap_unitPoint decalage
  joinIndex joinRestrict onLevels shiftLevels realiseUnder)
open FusionFieldTheory.CircleValue (curves openCurves joinCurves fromTotal IsShiftedUpToPath
  familyAt pointAt)
open FusionFieldTheory.Dualizable FusionFieldTheory.Boundary
open FusionFieldTheory.BicatCoslice (homMk)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory

open TensorCat.FinTensorCat (vect)

universe w v u

/-- An isomorphism of a named image in a coslice, on the underlying 1-morphisms. -/
theorem exists_ends_of_map_iso {B : Type*} [Bicategory B] {D : Type u} [Bicategory.{w, v} D]
    (Φ : Pseudofunctor B D) {o : B} {o' : D} (h : Φ.obj o = o') (Z : BicatCoslice o) {y : D}
    {v : o' ⟶ y} (i : (BicatCoslice.map Φ h).obj Z ≅ (⟨y, v⟩ : BicatCoslice o')) :
    ∃ (P : o' ⟶ Φ.obj o) (Q : Φ.obj Z.obj ⟶ y), IsInvertible P ∧ IsInvertible Q ∧
      Nonempty (P ≫ Φ.map Z.hom ≫ Q ≅ v) := by
  subst h
  obtain ⟨Q, a, -, hQ, ha⟩ := BicatCoslice.isStrong_of_isIso i.hom
  exact ⟨𝟙 _, Q, ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩, hQ, ⟨λ_ _ ≪≫ @asIso _ _ _ _ a ha⟩⟩

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {hC' : IsSymmetricMonoidalComplete C'}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model C'))}
  {k : Type} [Field k] (F : C ⟶ C') (R : TCReading k (LabelBicat hC' oneLabel))
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}

omit [Finite G] in
/-- **The boundary at the framed point.** A 1-morphism in the models joined by invertible ends to
the image of a lift of a read boundary is, in the models of the target and between invertible
1-morphisms, the conjugated boundary. -/
theorem exists_firstRegular {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C))}
    {a a' : LabelBicat hC oneLabel} {f : a ⟶ a'} {S B : FinTensorCat.{0, 0, 1} k}
    {M : FinBimodCat k S B} {i : (targetMap hC hC' F oneLabel).obj a ⟶ R.pt S}
    {j : R.pt B ⟶ (targetMap hC hC' F oneLabel).obj a'} (hi : IsInvertible i) (hj : IsInvertible j)
    (hf : Nonempty ((targetMap hC hC' F oneLabel).map f ≅ i ≫ R.one M ≫ j))
    {x : FinTensorCat.{0, 0, 1} k → LabelBicat hN oneLabel}
    (e : ∀ D, Bicategory.Equivalence ((toModelReading hN R).pt D) (x D))
    {b b' : LabelBicat hM oneLabel} {g : b ⟶ b'}
    {D₀ : (targetMap hC hM (toModel C) oneLabel).obj a ⟶ b}
    {D₁ : (targetMap hC hM (toModel C) oneLabel).obj a' ⟶ b'}
    (hD₀ : IsInvertible D₀) (hD₁ : IsInvertible D₁)
    (hg : Nonempty ((targetMap hC hM (toModel C) oneLabel).map f ≫ D₁ ≅ D₀ ≫ g)) :
    ∃ (U₀ : x S ⟶ (targetMap hM hN (modelMap F) oneLabel).obj b)
      (U₁ : (targetMap hM hN (modelMap F) oneLabel).obj b' ⟶ x B),
      IsInvertible U₀ ∧ IsInvertible U₁ ∧
        Nonempty (U₀ ≫ (targetMap hM hN (modelMap F) oneLabel).map g ≫ U₁ ≅
          ((toModelReading hN R).conj e).one M) := by
  obtain ⟨H, hH, ⟨κ⟩⟩ := exists_regularImage (hM := hM) F R hi hj hf e rfl
  obtain ⟨P, Q, hP, hQ, ⟨m⟩⟩ := exists_ends_of_map_iso _ rfl _ κ
  obtain ⟨H', ⟨η⟩, ⟨η'⟩⟩ := hH
  obtain ⟨D₁', ⟨ζ⟩, ⟨ζ'⟩⟩ := hD₁
  obtain ⟨κg⟩ := hg
  let Φ := targetMap hM hN (modelMap F) oneLabel
  refine ⟨H' ≫ P ≫ Φ.map D₀, Φ.map D₁' ≫ Q,
    IsInvertible.comp ⟨H, ⟨η'.symm⟩, ⟨η.symm⟩⟩ (hP.comp (isInvertible_map Φ hD₀)),
    (isInvertible_map Φ ⟨D₁, ⟨ζ'.symm⟩, ⟨ζ.symm⟩⟩).comp hQ, ⟨?_⟩⟩
  let c : D₀ ≫ g ≫ D₁' ≅ (targetMap hC hM (toModel C) oneLabel).map f :=
    (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso κg.symm _ ≪≫ α_ _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ ζ.symm ≪≫ ρ_ _
  let c' : (Φ.map D₀ ≫ Φ.map g) ≫ Φ.map D₁' ≅
      Φ.map ((targetMap hC hM (toModel C) oneLabel).map f) :=
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ (Φ.mapComp g D₁').symm ≪≫
      (Φ.mapComp D₀ (g ≫ D₁')).symm ≪≫ Φ.map₂Iso c
  exact α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso H' (α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso P
    ((α_ _ _ _).symm ≪≫ (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso c' Q) ≪≫ m) ≪≫
      (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso η' _ ≪≫ λ_ _

/-- **The boundary at the second point.** For shifted cells of a family of lifts whose member at
`s` has the realised lift of the regular boundary at the point, every 1-morphism in the models of
the target over the image of the value at a downward point is, between invertible 1-morphisms, the
regular boundary of the opposite category. -/
theorem exists_secondRegular (hd : HasDuals C)
    (p : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) {a' : LabelBicat hC oneLabel}
    {f : unitLabel p hC oneLabel ⟶ a'} {x₀ : ((Codiagonal.obj (decalage C)).obj (1 : ℕ)).Obj}
    (hx₀ : hoCat.mk x₀ = (realiseUnder p hC oneLabel).obj ⟨a', f⟩)
    {S : SSet.{0}}
    (φ : S ⟶ coherentNat curves (Functor.uncurry.obj (Codiagonal.obj (decalage C)))) (s : S _⦋0⦌)
    (hval : SSet.π₀.mk ((coherentNat.evalAt (objectIndex 1) (framesPoint 1)).app (op ⦋0⦌)
      (φ.app (op ⦋0⦌) s)) = SSet.π₀.mk x₀)
    {ej : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj (decalage C))) ⟶ model (decalage C)}
    (hej : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ ej =
      Functor.whiskerLeft joinIndex (fromTotal (decalage C)) ≫ joinRestrict (decalage C))
    {gj : model (decalage C) ⟶ onLevels shiftLevels ⋙ model C} (hgs : IsShiftedUpToPath gj)
    {W : joinCurves ⋙ tensorRight S ⟶ onLevels shiftLevels ⋙ model C}
    {H : (joinCurves ⋙ tensorRight S) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      onLevels shiftLevels ⋙ model C}
    (hH₀ : ∀ d, SSet.ι₀ ≫ H.app d =
      (Functor.whiskerLeft joinIndex (strictHom (familyTheory φ)) ≫ ej ≫ gj).app d)
    (hH₁ : ∀ d, SSet.ι₁ ≫ H.app d = W.app d)
    -- the downward point
    {n : DimensionOne.Lists.Name} {d : (openBord.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌}
    (hd' : (toListBord.app _).app (op ⦋0⦌) d = familyVertex (singlePoint false n))
    -- the lift of the regular boundary
    {i : (targetMap hC hC' F oneLabel).obj (unitLabel p hC oneLabel) ⟶ R.pt (vect k)}
    {j : R.pt (VecG.finTensorCat k ω) ⟶ (targetMap hC hC' F oneLabel).obj a'}
    (hi : IsInvertible i) (hj : IsInvertible j)
    (hf : Nonempty ((targetMap hC hC' F oneLabel).map f ≅
      i ≫ R.one (vectRegular (VecG.finTensorCat k ω)) ≫ j))
    -- the squares at the regular boundary
    {x : FinTensorCat.{0, 0, 1} k → LabelBicat hN oneLabel}
    {e : ∀ D, Bicategory.Equivalence ((toModelReading hN R).pt D) (x D)}
    {o : LabelBicat hN noLabel} (ux : ∀ D, TensorObj hN (x D) (x (vect k)) (x D))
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
    (hx : ∀ D, (labelMap hN (gammaToZero 1)).obj (x D) = o ∧
      (labelMap hN inlLabel).obj (x D) = (ux D).pair ∧
      (labelMap hN inrLabel).obj (x D) = (ux D).swap.pair)
    {u₀ : x (vect k) ⟶ x (VecG.finTensorCat k ω)}
    (hu₁ : u₀ = ((toModelReading hN R).conj e).one (vectRegular (VecG.finTensorCat k ω)))
    {v₀ : x (vect k) ⟶ x (VecG.finTensorCat k ω).mop}
    (hv₁ : v₀ = ((toModelReading hN R).conj e).one (vectRegular (VecG.finTensorCat k ω).mop))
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
        oneLabel).obj ((targetMap hC (Local.isSymmetricMonoidalComplete_curry_model hC) (toModel C)
          oneLabel).obj (unitLabel p hC oneLabel)) = x (vect k))
    -- a 1-morphism over the value
    {a b : LabelBicat hN oneLabel} {f₂ : a ⟶ b}
    (hf₂ : SSet.π₀.mk (mapPoint (pinnedι (labelCells (model C') 1)) f₂.edge) =
      SSet.π₀.mk ((familyAt (W ≫ Functor.whiskerLeft (onLevels shiftLevels)
          (Canon.InjectiveReplacement.map (Functor.uncurry.map F))) 1
        (pointAt ((openCurves.app _).app (op ⦋0⦌) d))).app (op ⦋0⦌) s)) :
    ∃ (V₀ : x (vect k) ⟶ a) (V₁ : b ⟶ x (VecG.finTensorCat k ω).mop),
      IsInvertible V₀ ∧ IsInvertible V₁ ∧ Nonempty (V₀ ≫ f₂ ≫ V₁ ≅ v₀) := by
  have hM := Local.isSymmetricMonoidalComplete_curry_model hC
  obtain ⟨pp, hpp⟩ : ∃ pp : (((Functor.curry.obj (model C)).obj (0 : ℕ)).obj
      (op pointIndex)) _⦋0⦌,
      (((toModel C).app (0 : ℕ)).app (op pointIndex)).app (op ⦋0⦌) p = pp := ⟨_, rfl⟩
  obtain ⟨U, hUl, hT, hU₁⟩ : ∃ (U : ∀ r, LabelBicat hM r)
      (_ : ∀ {r r' : SegalGamma} (g : r ⟶ r'), (labelMap hM g).obj (U r) = U r'),
      (∀ r, (targetMap hC hM (toModel C) r).obj (unitLabel p hC r) = U r) ∧
        U = fun r ↦ (⟨unitPoint _ pp r⟩ : LabelBicat hM r) :=
    ⟨_, labelMap_unitPoint pp hM,
      fun r ↦ congrArg MarkedBicat.mk (Codiagonal.mapPoint_unitPoint_target (toModel C) hpp r),
      rfl⟩
  subst hU₁
  obtain ⟨Y, ⟨P⟩⟩ := exists_pairing_at_units hC hd (toModel C) f hT (hC' := hM) hUl
  -- the class at the downward point
  obtain ⟨hpoint⟩ := CircleValue.nonempty_valueClass_iso hC (pp := pp) hpp hval hx₀ (hT oneLabel)
  obtain ⟨hsecond⟩ := CircleValue.nonempty_valueClass_downward hC pp
    (strictHom (φ.app (op ⦋0⦌) s) ≫ CircleValue.underModel C) hd' P hpoint
  have hedge := CircleValue.π₀_edge_eq_familyAt hej hgs φ hH₀ hH₁ hC s
    ((openCurves.app _).app (op ⦋0⦌) d) pp Y hsecond
  -- the partner at the regular boundaries
  have hs' := (hx (vect k)).2.2.trans (congrArg TensorObj.pair (swap_eq_self (ux (vect k)) o hue))
  have hunit' : (targetMap hM hN (modelMap F) oneLabel).obj
      (⟨unitPoint _ pp oneLabel⟩ : LabelBicat hM oneLabel) = x (vect k) :=
    (congrArg (targetMap hM hN (modelMap F) oneLabel).obj (hT oneLabel)).symm.trans hunit
  have himage : ∀ {q : LabelBicat hM oneLabel}
      (hq : (targetMap hC hM (toModel C) oneLabel).obj (unitLabel p hC oneLabel) = q)
      (hF : (targetMap hM hN (modelMap F) oneLabel).obj q = x (vect k)),
      Nonempty ((BicatCoslice.map (targetMap hM hN (modelMap F) oneLabel) hF).obj
          ((BicatCoslice.map (targetMap hC hM (toModel C) oneLabel) hq).obj ⟨a', f⟩) ≅
        ⟨x (VecG.finTensorCat k ω), u₀⟩) := by
    rintro _ rfl hF
    exact nonempty_regularImage_iso F R hi hj hf e hu₁ (ux _) (ux _).swap
      (TensorObj.unitRightIso (ux _) (ux _) (hx _).2.1 (hx _).2.1 (hx _).1 (hx _).1 hv)
      (TensorObj.unitLeftIso (ux (vect k)) (ux (VecG.finTensorCat k ω)).swap hs' (hx _).2.2
        (hx _).1 (hx _).1 hv) hF
  obtain ⟨κ⟩ := himage (hT oneLabel) hunit'
  obtain ⟨κ'⟩ := nonempty_pairingPartner_iso (modelMap F) hUl hv (hx _).1 hue hzu (hx _).2.1
    (hx _).2.2 hu ht (hx _).2.1 hs' (hx _).1 (swap_eq_self (ux (vect k)) o hue) hev adjb
    (fun s r hs hsr ↦ triangle_comp_eq_id_symm ((toModelReading hN R).conj e)
      (fun {X Y} t ↦ nonempty_tensor_iso_unit_swap_mop t) (eqToIso hv₁) hs hsr)
    β ε₀ hzig hunit' P κ
  obtain ⟨P₀, Q, hP₀, hQ, ⟨m⟩⟩ := exists_ends_of_map_iso _ hunit' Y κ'
  -- pinned edges over one value
  let Φ := targetMap hM hN (modelMap F) oneLabel
  have hπ : SSet.π₀.mk (mapPoint (pinnedι (labelCells (model C') 1)) (Φ.map Y.hom).edge) =
      SSet.π₀.mk (mapPoint (pinnedι (labelCells (model C') 1)) f₂.edge) := by
    refine Eq.trans ?_ hf₂.symm
    rw [CircleValue.familyAt_comp_whiskerLeft]
    refine Eq.trans (congrArg SSet.π₀.mk ?_) (HigherCat.Bridge.π₀_mk_app_eq
      ((Canon.InjectiveReplacement.map (Functor.uncurry.map F)).app
        (Local.Index.mk 1 (cellIndex 1 0))) hedge)
    exact congrArg (fun t ↦ ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) Y.hom.edge)
      (pinnedMap_comp_pinnedι (HigherCat.Bridge.cellsMap 1 ((modelMap F).app oneLabel)))
  obtain ⟨D₀, D₁, hD₀, ⟨D₁', ⟨η⟩, ⟨η'⟩⟩, ⟨κ₂⟩⟩ := Boundary.exists_ends_of_π₀_underlying
    (hrows := isSegalSpace_cells_row hN oneLabel)
    (hcols := isSegalSpace_cells_column hN oneLabel) (Φ.map Y.hom) f₂ hπ
  refine ⟨P₀ ≫ D₀, D₁' ≫ Q, hP₀.comp hD₀, IsInvertible.comp ⟨D₁, ⟨η'.symm⟩, ⟨η.symm⟩⟩ hQ,
    ⟨?_ ≪≫ m⟩⟩
  exact α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso P₀ ((α_ _ _ _).symm ≪≫
    Bicategory.whiskerRightIso κ₂.symm _ ≪≫ α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _
      ((α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso η.symm Q ≪≫ λ_ Q))

end FusionFieldTheory
