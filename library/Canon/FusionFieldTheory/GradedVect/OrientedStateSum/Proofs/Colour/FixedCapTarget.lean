/-
Fixed caps after a map of targets.
-/
import Canon.CobordismLow.Powers.Proofs.Transfer
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FamilyTarget
import Canon.FusionFieldTheory.Proofs.Components.StrictHom
import Canon.Lemmas.FusionFieldTheory.FixedPoints.StrictVertex

/-!
# Fixed caps after a map of targets

A map of targets carries the fibres of planar theories over a theory of curves to those over its
image, equivariantly for the rotations, so it carries fixed caps to fixed caps and their fixed
theories to fixed theories. A map out of the model which extends it gives the same point of the
homotopy fibre product at a strict planar theory with strict curves, up to a path.

## Main definitions and results

* `FusionFieldTheory.Colour.fieldsFibreMap`, `constantFibreMap`: the maps of the fibres.
* `FusionFieldTheory.Colour.exists_fixedCap_postcomp`: **fixed caps after a map of targets.**
* `FusionFieldTheory.Colour.strictCapPush`: a strict cap pushed along maps out of the model.
* `FusionFieldTheory.Colour.π₀_mk_strictCapPush`: **the push is the image of the cap.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism
open Canon (mapSpace)
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions forgetLast colouredFields)
open FusionFieldTheory.RotationSphere (restrictFields forgetColourTheory fieldsFibre
  fibreComparison smoothTheory toSmoothTheory fieldProduct forgetColour)
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.Colour

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom curveSourceModObj curveSourceIsModHom

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (Ψ : C ⟶ C')
  (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)

/-- Two composites of maps of homotopy fibre products agree when their components do. -/
theorem map_comp_map_eq {X Y W X₁ Y₁ W₁ X₂ Y₂ W₂ X' Y' W' : SSet.{0}} {f : X ⟶ W} {g : Y ⟶ W}
    {f₁ : X₁ ⟶ W₁} {g₁ : Y₁ ⟶ W₁} {f₂ : X₂ ⟶ W₂} {g₂ : Y₂ ⟶ W₂} {f' : X' ⟶ W'} {g' : Y' ⟶ W'}
    {α₁ : X ⟶ X₁} {β₁ : Y ⟶ Y₁} {γ₁ : W ⟶ W₁} {hf₁ : f ≫ γ₁ = α₁ ≫ f₁}
    {hg₁ : g ≫ γ₁ = β₁ ≫ g₁} {α₁' : X₁ ⟶ X'} {β₁' : Y₁ ⟶ Y'} {γ₁' : W₁ ⟶ W'}
    {hf₁' : f₁ ≫ γ₁' = α₁' ≫ f'} {hg₁' : g₁ ≫ γ₁' = β₁' ≫ g'}
    {α₂ : X ⟶ X₂} {β₂ : Y ⟶ Y₂} {γ₂ : W ⟶ W₂} {hf₂ : f ≫ γ₂ = α₂ ≫ f₂}
    {hg₂ : g ≫ γ₂ = β₂ ≫ g₂} {α₂' : X₂ ⟶ X'} {β₂' : Y₂ ⟶ Y'} {γ₂' : W₂ ⟶ W'}
    {hf₂' : f₂ ≫ γ₂' = α₂' ≫ f'} {hg₂' : g₂ ≫ γ₂' = β₂' ≫ g'}
    (ha : α₁ ≫ α₁' = α₂ ≫ α₂') (hb : β₁ ≫ β₁' = β₂ ≫ β₂') (hc : γ₁ ≫ γ₁' = γ₂ ≫ γ₂') :
    hoPullback.map α₁ β₁ γ₁ hf₁ hg₁ ≫ hoPullback.map α₁' β₁' γ₁' hf₁' hg₁' =
      hoPullback.map α₂ β₂ γ₂ hf₂ hg₂ ≫ hoPullback.map α₂' β₂' γ₂' hf₂' hg₂' :=
  hoPullback.hom_ext (by simp [ha]) (by simp [hb]) (by simp [← Functor.map_comp, hc])

/-- A point of a strict comparison map is the image of a strict point of the fibre when its
components are the images of those of that point. -/
theorem lift_app_eq_map_strictVertex {X Y W X' Y' W' V V₁ V₂ : SSet.{0}} {f : X ⟶ W} {g : Y ⟶ W}
    {f' : X' ⟶ W'} {g' : Y' ⟶ W'} {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : W ⟶ W'}
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') {a₁ : V ⟶ V₁} {a₂ : V₁ ⟶ X'} {b₁ : V ⟶ V₂}
    {b₂ : V₂ ⟶ Y'} (w : (a₁ ≫ a₂) ≫ f' = (b₁ ≫ b₂) ≫ g') (x : V _⦋0⦌) (y : X _⦋0⦌) (r : Y _⦋0⦌)
    (hy : f.app (op ⦋0⦌) y = g.app (op ⦋0⦌) r)
    (ha : a₂.app (op ⦋0⦌) (a₁.app (op ⦋0⦌) x) = α.app (op ⦋0⦌) y)
    (hb : b₂.app (op ⦋0⦌) (b₁.app (op ⦋0⦌) x) = β.app (op ⦋0⦌) r)
    (h₁ : f ≫ 𝟙 W = 𝟙 X ≫ f)
    (h₂ : (SSet.const (g.app (op ⦋0⦌) r) : Δ[0] ⟶ W) ≫ 𝟙 W = SSet.const r ≫ g) :
    (hoPullback.lift w).app (op ⦋0⦌) x = (hoPullback.map α β γ hf hg).app (op ⦋0⦌)
      ((hoPullback.map (𝟙 X) (SSet.const r) (𝟙 W) h₁ h₂).app (op ⦋0⦌) (strictVertex f y hy)) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
    strictVertex, Equiv.symm_apply_apply]
  simp only [hoPullback.comp_lift, hoPullback.lift_map, SSet.yonedaEquiv_symm_zero,
    SSet.const_comp, Category.id_comp, Category.comp_id]
  simp [ha, hb, hoPullback.lift_eq_mk]

/-- The values of two equal composites at a vertex. -/
theorem app_app_of_comp_eq {X₁ X₂ X₃ X₄ : SSet.{0}} {p : X₁ ⟶ X₂} {q : X₂ ⟶ X₄} {p' : X₁ ⟶ X₃}
    {q' : X₃ ⟶ X₄} (e : p ≫ q = p' ≫ q') (x : X₁ _⦋0⦌) :
    q.app (op ⦋0⦌) (p.app (op ⦋0⦌) x) = q'.app (op ⦋0⦌) (p'.app (op ⦋0⦌) x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌)) x

/-- An identification of spaces read back at a vertex. -/
theorem inv_app_hom_app {X₁ X₂ : SSet.{0}} (e : X₁ ≅ X₂) (x : X₁ _⦋0⦌) :
    e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x

/-- Composition of a strict map with a map of diagrams, as a coherent transformation. -/
theorem coherentNatIso_inv_postcomp {F G G' : CobordismLow.Local.Diagram 2} (β : G ⟶ G')
    (f : F ⟶ Canon.InjectiveReplacement.obj G) :
    (coherentNat.postcomp F β).app (op ⦋0⦌) ((Bridge.coherentNatIso F G).inv.app (op ⦋0⦌)
        (mapSpace.ofHom f)) =
      (Bridge.coherentNatIso F G').inv.app (op ⦋0⦌) ((mapSpace.precomp f _).app (op ⦋0⦌)
        (mapSpace.ofHom (Canon.InjectiveReplacement.map β))) := by
  have e : (Bridge.coherentNatIso F G).inv ≫ coherentNat.postcomp F β =
      mapSpace.postcomp F (Canon.InjectiveReplacement.map β) ≫
        (Bridge.coherentNatIso F G').inv := by
    rw [Bridge.postcomp_eq, Iso.inv_hom_id_assoc]
  exact (app_app_of_comp_eq e (mapSpace.ofHom f)).trans
    (congrArg ((Bridge.coherentNatIso F G').inv.app (op ⦋0⦌))
      ((mapSpace.postcomp_ofHom f _).trans (mapSpace.precomp_ofHom f _).symm))

/-- The image of a theory of curves. -/
abbrev curveImage :
    (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C')) _⦋0⦌ :=
  (coherentNat.postcomp _ (Functor.uncurry.map Ψ)).app (op ⦋0⦌) u

/-- A map of targets on the fibres over a theory of curves. -/
def fieldsFibreMap : fieldsFibre C u ⟶ fieldsFibre C' (curveImage Ψ u) :=
  hoPullback.map (coherentNat.postcomp _ (Functor.uncurry.map Ψ)) (𝟙 _)
    (coherentNat.postcomp _ (Functor.uncurry.map Ψ)) (coherentNat.precomp_postcomp _ _).symm
    (by
      rw [SSet.const_comp, Category.id_comp]
      exact congrArg SSet.const (ConcreteCategory.congr_hom (NatTrans.congr_app
        (coherentNat.precomp_postcomp forgetColour (Functor.uncurry.map Ψ)) (op ⦋0⦌)) u).symm)

/-- A map of targets on the fibres in the smooth model. -/
def constantFibreMap : constantFibre C ((smoothTheory C).app (op ⦋0⦌) u) ⟶
    constantFibre C' ((smoothTheory C').app (op ⦋0⦌) (curveImage Ψ u)) :=
  hoPullback.map (coherentNat.postcomp _ (Functor.uncurry.map Ψ)) (𝟙 _)
    (coherentNat.postcomp _ (Functor.uncurry.map Ψ)) (coherentNat.precomp_postcomp _ _).symm
    (by
      rw [SSet.const_comp, Category.id_comp]
      refine congrArg SSet.const ?_
      exact ((ConcreteCategory.congr_hom (NatTrans.congr_app
          (coherentNat.precomp_postcomp _ (Functor.uncurry.map Ψ)) (op ⦋0⦌))
            ((smoothTheory C).app (op ⦋0⦌) u)).symm).trans
        (congrArg ((constantColour C').app (op ⦋0⦌)) (ConcreteCategory.congr_hom (NatTrans.congr_app
          (coherentNat.precomp_postcomp RotationSphere.continuousCurves
            (Functor.uncurry.map Ψ)) (op ⦋0⦌)) u).symm))

/-- The maps of the fibres commute with the comparison. -/
theorem fieldsFibreMap_comp_fibreComparison :
    fieldsFibreMap Ψ u ≫ fibreComparison C' (curveImage Ψ u) =
      fibreComparison C u ≫ constantFibreMap Ψ u :=
  map_comp_map_eq ((Category.comp_id _).trans (Category.id_comp _).symm) rfl
    (coherentNat.precomp_postcomp _ _)

/-- The maps of the fibres lie over the map of the homotopy fibre products. -/
theorem fieldsFibreMap_comp_fibreInclusion :
    fieldsFibreMap Ψ u ≫ fibreInclusion C' (curveImage Ψ u) =
      fibreInclusion C u ≫ capFamiliesMap Ψ :=
  map_comp_map_eq ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans (SSet.const_comp u
      (coherentNat.postcomp _ (Functor.uncurry.map Ψ))).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The map of the fibres in the smooth model is equivariant. -/
theorem isModHom_constantFibreMap :
    letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
    letI := constantFibreModObj C' ((smoothTheory C').app (op ⦋0⦌) (curveImage Ψ u))
    IsModHom planeRotations (constantFibreMap Ψ u) := by
  let _ := planeTheoryModObj C
  let _ := planeTheoryModObj C'
  let _ := curveTheoryModObj C
  let _ := curveTheoryModObj C'
  let _ := pointModObj planeRotations
  have := isModHom_restrictCurves C
  have := isModHom_restrictCurves C'
  have := isModHom_const_of_fixed _
    (smulApp_constantColour_vertex C ((smoothTheory C).app (op ⦋0⦌) u))
  have := isModHom_const_of_fixed _
    (smulApp_constantColour_vertex C' ((smoothTheory C').app (op ⦋0⦌) (curveImage Ψ u)))
  have := CobordismLow.isModHom_id (G := planeRotations) (P := (Δ[0] : SSet.{0}))
  have : IsModHom planeRotations (coherentNat.postcomp (fieldBord (frameType 2 2))
      (Functor.uncurry.map Ψ)) := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ =>
    Subtype.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)
  have : IsModHom planeRotations (coherentNat.postcomp curveSource
      (Functor.uncurry.map Ψ)) := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ =>
    Subtype.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)
  exact Rotation.isModHom_hoPullback_map (G := planeRotations) _ _ _ _ _

/-- The framed theory of a point of a fibre commutes with maps of targets. -/
theorem constantFibreMap_comp_fibreTheory :
    constantFibreMap Ψ u ≫ fibreTheory C' _ =
      fibreTheory C ((smoothTheory C).app (op ⦋0⦌) u) ≫ postcompTheories 2 Ψ := by
  have e : constantFibreMap Ψ u ≫ hoPullback.fst (restrictCurves C') (SSet.const _) =
      hoPullback.fst _ _ ≫ coherentNat.postcomp _ (Functor.uncurry.map Ψ) :=
    hoPullback.map_fst _ _ _ _ _
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fromFieldModel C') e).trans
    ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))))
  exact congrArg (hoPullback.fst _ _ ≫ ·) (coherentNat.precomp_postcomp _ _).symm

/-- **Fixed caps after a map of targets.** A fixed cap over a point of a fibre gives one over
the image of the point, and their fixed theories correspond. -/
theorem exists_fixedCap_postcomp (v : (fieldsFibre C u) _⦋0⦌)
    (h : letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
      (homotopyFixedPoints planeRotations
        (constantFibre C ((smoothTheory C).app (op ⦋0⦌) u))) _⦋0⦌)
    (hh : letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
      SSet.π₀.mk ((homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) h) =
        SSet.π₀.mk ((fibreComparison C u).app (op ⦋0⦌) v)) :
    letI := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
    letI := constantFibreModObj C' ((smoothTheory C').app (op ⦋0⦌) (curveImage Ψ u))
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C' (Matrix.rotationGroup.inclusion 2)
    ∃ h' : (homotopyFixedPoints planeRotations
        (constantFibre C' ((smoothTheory C').app (op ⦋0⦌) (curveImage Ψ u)))) _⦋0⦌,
      SSet.π₀.mk ((homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) h') =
        SSet.π₀.mk ((fibreComparison C' (curveImage Ψ u)).app (op ⦋0⦌)
          ((fieldsFibreMap Ψ u).app (op ⦋0⦌) v)) ∧
      (Stabilise.postcompFixedPoints (Matrix.rotationGroup.inclusion 2) Ψ).app (op ⦋0⦌)
          ((fixedTheories C ((smoothTheory C).app (op ⦋0⦌) u)).app (op ⦋0⦌) h) =
        (fixedTheories C' ((smoothTheory C').app (op ⦋0⦌) (curveImage Ψ u))).app (op ⦋0⦌) h' := by
  let _ := constantFibreModObj C ((smoothTheory C).app (op ⦋0⦌) u)
  let _ := constantFibreModObj C' ((smoothTheory C').app (op ⦋0⦌) (curveImage Ψ u))
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C (Matrix.rotationGroup.inclusion 2)
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C' (Matrix.rotationGroup.inclusion 2)
  have := isModHom_constantFibreMap Ψ u
  refine ⟨(mapFixedPoints (constantFibreMap Ψ u)).app (op ⦋0⦌) h, ?_, ?_⟩
  · rw [forget_app_mapFixedPoints, ← SSet.mapπ₀_mk, hh, SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
      (fieldsFibreMap_comp_fibreComparison Ψ u) (op ⦋0⦌)) v).symm
  · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext e
    exact (congrArg (fun t => t.app c (h.1.app c b e))
      (constantFibreMap_comp_fibreTheory Ψ u)).symm

section Strict

variable {t : fieldBord (frameType 2 2) ⟶ model C}
  (ht : (restrictFields C).app (op ⦋0⦌) ((Bridge.coherentNatIso _
      (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)) =
    (forgetColourTheory C).app (op ⦋0⦌) u)

include ht in
/-- A strict planar theory with strict curves restricts strictly to them. -/
theorem fieldProduct_comp_eq : fieldProduct ≫ t = forgetColour ≫ strictHom u := by
  refine mapSpace.ofHom_injective ?_
  rw [← mapSpace.precomp_ofHom, ← mapSpace.precomp_ofHom, ofHom_strictHom]
  have h₁ := congrArg ((Bridge.coherentNatIso _ (Functor.uncurry.obj C)).hom.app (op ⦋0⦌)) ht
  refine Eq.trans ?_ (h₁.trans (congrArg (fun ψ => ψ.app (op ⦋0⦌) u)
    (Bridge.precomp_coherentNatIso forgetColour (Functor.uncurry.obj C))))
  refine Eq.symm ((congrArg (fun ψ => ψ.app (op ⦋0⦌) ((Bridge.coherentNatIso _
      (Functor.uncurry.obj C)).inv.app (op ⦋0⦌) (mapSpace.ofHom t)))
    (Bridge.precomp_coherentNatIso fieldProduct (Functor.uncurry.obj C))).trans ?_)
  exact congrArg ((mapSpace.precomp fieldProduct _).app (op ⦋0⦌))
    (congrArg (fun ψ => ψ.app (op ⦋0⦌) (mapSpace.ofHom t))
      (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).inv_hom_id)

variable (C') in
/-- **A strict cap pushed along maps out of the model.** -/
def strictCapPush : mapSpace (model C) (model C') ⟶
    hoPullback (restrictFields C') (forgetColourTheory C') :=
  hoPullback.lift (a := mapSpace.precomp t _ ≫ (Bridge.coherentNatIso _ _).inv)
    (b := mapSpace.precomp (strictHom u) _ ≫ (Bridge.coherentNatIso _ _).inv) (by
      have key : mapSpace.precomp t (model C') ≫ mapSpace.precomp fieldProduct (model C') =
          mapSpace.precomp (strictHom u) (model C') ≫ mapSpace.precomp forgetColour (model C') := by
        rw [← mapSpace.precomp_comp, ← mapSpace.precomp_comp, fieldProduct_comp_eq u ht]
      rw [restrictFields, forgetColourTheory, Bridge.precomp_eq, Bridge.precomp_eq]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc, key, Category.assoc])

/-- The map of the models pushes a strict cap to its image. -/
theorem strictCapPush_map :
    (strictCapPush C' u ht).app (op ⦋0⦌)
        (mapSpace.ofHom (Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ))) =
      (capFamiliesMap Ψ).app (op ⦋0⦌)
        ((fibreInclusion C u).app (op ⦋0⦌) (strictVertex (restrictFields C) _ ht)) := by
  have post := fun {F : CobordismLow.Local.Diagram 2} (f : F ⟶ model C) =>
    (coherentNatIso_inv_postcomp (Functor.uncurry.map Ψ) f).symm
  have hu : (Bridge.coherentNatIso _ (Functor.uncurry.obj C)).inv.app (op ⦋0⦌)
      (mapSpace.ofHom (strictHom u)) = u := by
    rw [ofHom_strictHom]
    exact inv_app_hom_app (Bridge.coherentNatIso _ (Functor.uncurry.obj C)) u
  unfold strictCapPush capFamiliesMap fibreInclusion
  exact lift_app_eq_map_strictVertex _ _ _ _ _ u ht (post t) ((post (strictHom u)).trans
    (congrArg ((coherentNat.postcomp _ (Functor.uncurry.map Ψ)).app (op ⦋0⦌)) hu)) _ _

/-- **The push along any map extending a map of targets is the image of the cap.** -/
theorem π₀_mk_strictCapPush (hC' : CobordismLow.Local.IsTarget C') (a : model C ⟶ model C')
    (ha : Canon.InjectiveReplacement.unit (Functor.uncurry.obj C) ≫ a =
      Functor.uncurry.map Ψ ≫ Canon.InjectiveReplacement.unit (Functor.uncurry.obj C')) :
    SSet.π₀.mk ((strictCapPush C' u ht).app (op ⦋0⦌) (mapSpace.ofHom a)) =
      SSet.π₀.mk ((fibreInclusion C' (curveImage Ψ u)).app (op ⦋0⦌)
        ((fieldsFibreMap Ψ u).app (op ⦋0⦌) (strictVertex (restrictFields C) _ ht))) := by
  have h : SSet.π₀.mk (mapSpace.ofHom a) =
      SSet.π₀.mk (mapSpace.ofHom (Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ))) := by
    refine ((mapSpace.isWeakEquivalence_precomp_of_levelwise
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit (Functor.uncurry.obj C))
      (CobordismLow.Local.isInjectivelyFibrant_model hC')).bijective_mapπ₀).1 ?_
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom, ha,
      Canon.InjectiveReplacement.unit_map]
  rw [← SSet.mapπ₀_mk, h, SSet.mapπ₀_mk, strictCapPush_map]
  exact congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    (fieldsFibreMap_comp_fibreInclusion Ψ u) (op ⦋0⦌)) _).symm

end Strict

end FusionFieldTheory.Colour
