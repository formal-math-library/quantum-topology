/-
The fibres over theories of curves of a map of targets have no loops.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FamilyTarget
import Canon.FusionFieldTheory.GradedVect.Proofs.TwoDim.Fillers
import Canon.FusionFieldTheory.Proofs.FixedPoints.EvaluationGap
import Canon.FusionFieldTheory.Proofs.FixedPoints.FamilyCurry
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Postcomp

/-!
# Caps over a map of targets

Let a map of targets with duals have homotopy fibres on objects filling the boundaries of
dimension at least four, as when it forgets a colour from a truncated coslice. Theories of
coloured curves are families of objects over the connected space of directions and theories of
the plane are objects, so a triangle of caps over a family of theories of curves fills as soon as
its image fills, and the loop of one turn at a cap is null as soon as that at its image is.

## Main definitions and results

* `FusionFieldTheory.Colour.directionFamilies`: theories of coloured curves as families.
* `FusionFieldTheory.Colour.exists_filler_restrictFields`: fillers along the map of fibres.
* `FusionFieldTheory.Colour.exists_triangle_capFamilies`: **the triangles.**
* `FusionFieldTheory.Colour.isNullTurn_of_capFamiliesMap`: **null turns.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions directionSimplices forgetLast colouredFields colourPoints
  pointCurves baseDirection)
open FusionFieldTheory.RotationSphere (restrictFields forgetColourTheory fieldsFibre
  fieldsFibreModObj toSmoothTheory isWeakEquivalence_toSmoothTheory IsNullTurn
  restrictFields_toSmoothTheory colouredFieldsModObj colouredFieldsIsModHom)
open FusionFieldTheory.TwoDim
open Canon (mapSpace)

noncomputable section

namespace FusionFieldTheory.Colour

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom curveSourceModObj curveSourceIsModHom colouredFieldsModObj
  colouredFieldsIsModHom

/-- The diagram whose maps into a target are its objects. -/
abbrev objectShape : CobordismLow.Local.Diagram 2 :=
  forgetLast ⋙ CobordismLow.Local.corep (CobordismLow.objectIndex 1)

/-- The base direction, as a vertex of the simplices of directions. -/
abbrev baseVertex : directionSimplices _⦋0⦌ := ContinuousMap.const (ExtSimplex 0) baseDirection

/-- A theory of coloured curves as the family of its values over the directions. -/
def directionFamilies (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) :
    coherentNat (colouredFields Directions) (Functor.uncurry.obj C) ⟶
      (ihom directionSimplices).obj (mapSpace objectShape (CobordismLow.Local.model C)) :=
  toSmoothTheory C ≫ ((Bridge.coherentNatIso curveSource (Functor.uncurry.obj C)).hom ≫
    Canon.mapSpace.precomp (colourPoints Directions) (CobordismLow.Local.model C)) ≫
    familyCurry objectShape (CobordismLow.Local.model C) directionSimplices

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (Ψ : C ⟶ C')

/-- The map of the objects of the cobar constructions. -/
abbrev objectsMap : mapSpace objectShape (CobordismLow.Local.model C) ⟶
    mapSpace objectShape (CobordismLow.Local.model C') :=
  Canon.mapSpace.postcomp objectShape (Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ))

/-- The families of values are natural in the target. -/
theorem directionFamilies_objectsMap :
    directionFamilies C ≫ (ihom directionSimplices).map (objectsMap Ψ) =
      coherentNat.postcomp _ (Functor.uncurry.map Ψ) ≫ directionFamilies C' := by
  let M := CobordismLow.Local.model C
  let M' := CobordismLow.Local.model C'
  let g := Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ)
  have h₁ : toSmoothTheory C ≫ coherentNat.postcomp curveSource (Functor.uncurry.map Ψ) =
      coherentNat.postcomp _ (Functor.uncurry.map Ψ) ≫ toSmoothTheory C' :=
    coherentNat.precomp_postcomp _ _
  have h₂ : ((Bridge.coherentNatIso curveSource (Functor.uncurry.obj C)).hom ≫
      Canon.mapSpace.precomp (colourPoints Directions) M) ≫ Canon.mapSpace.postcomp _ g =
      coherentNat.postcomp curveSource (Functor.uncurry.map Ψ) ≫
        (Bridge.coherentNatIso curveSource (Functor.uncurry.obj C')).hom ≫
        Canon.mapSpace.precomp (colourPoints Directions) M' := by
    refine Eq.trans ?_ (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Canon.mapSpace.precomp (colourPoints Directions) M')
        (Bridge.postcomp_coherentNatIso curveSource (Functor.uncurry.map Ψ)))).trans
      (Category.assoc _ _ _)).symm
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) rfl)
  rw [directionFamilies, directionFamilies, Category.assoc, Category.assoc,
    familyCurry_postcomp]
  refine (congrArg (toSmoothTheory C ≫ ·)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₂))).trans ?_
  simp only [Category.assoc]
  exact (reassoc_of% h₁) _

/-- For a target with duals the families of values are a weak equivalence. -/
theorem isWeakEquivalence_directionFamilies (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) : HigherCat.IsWeakEquivalence (directionFamilies C) := by
  have := isIso_familyCurry objectShape (CobordismLow.Local.model C) directionSimplices
  exact (isWeakEquivalence_toSmoothTheory hC).comp (((isWeakEquivalence_of_isIso _).comp
    ((Bridge.isWeakEquivalence_iff _).1
      (CobordismLow.Slices.isWeakEquivalence_precomp_colourPoints Directions hC hD))).comp
    (isWeakEquivalence_of_isIso _))

/-- The homotopy fibres of the map of objects of the cobar constructions are those of the map of
objects. -/
theorem liftsFrom_objectsMap (hC : IsSymmetricMonoidalComplete C)
    (hC' : IsSymmetricMonoidalComplete C') {N : ℕ}
    (hΨ : LiftsFrom (hoPullback.snd
      ((Functor.uncurry.map Ψ).app (CobordismLow.objectIndex 2)) (𝟙 _)) N) :
    LiftsFrom (hoPullback.snd (objectsMap Ψ) (𝟙 _)) N := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hT' := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC'
  have : ∀ X, SSet.KanComplex (mapSpace X (CobordismLow.Local.model C)) := fun X =>
    Canon.mapSpace.kanComplex (CobordismLow.Local.isInjectivelyFibrant_model hT)
  have : ∀ X, SSet.KanComplex (mapSpace X (CobordismLow.Local.model C')) := fun X =>
    Canon.mapSpace.kanComplex (CobordismLow.Local.isInjectivelyFibrant_model hT')
  have : SSet.KanComplex ((Functor.uncurry.obj C).obj (CobordismLow.objectIndex 2)) :=
    (hC.2 _).2.1 _
  have : SSet.KanComplex ((Functor.uncurry.obj C').obj (CobordismLow.objectIndex 2)) :=
    (hC'.2 _).2.1 _
  let g := Canon.InjectiveReplacement.map (Functor.uncurry.map Ψ)
  let d := CobordismLow.objectIndex 2
  have hg : LiftsFrom (hoPullback.snd
      (Canon.mapSpace.postcomp (CobordismLow.Local.corep d) g) (𝟙 _)) N := by
    refine (liftsFrom_hoPullback_snd_iff (α := CobordismLow.Local.levelMap C d)
      (k := CobordismLow.Local.levelMap C' d) ?_
      ((Bridge.isWeakEquivalence_iff _).1 (CobordismLow.Local.isWeakEquivalence_levelMap C d))
      ((Bridge.isWeakEquivalence_iff _).1
        (CobordismLow.Local.isWeakEquivalence_levelMap C' d))).1 hΨ
    refine (cancel_mono (CobordismLow.Local.evalModel C' d).hom).1 ?_
    simp only [CobordismLow.Local.levelMap, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (congrArg (fun t => t.app d)
      (Canon.InjectiveReplacement.unit_map (Functor.uncurry.map Ψ))).symm.trans
      (congrArg (_ ≫ ·) ((Iso.inv_comp_eq _).2 (Canon.mapSpace.postcomp_evalCorep d g)).symm)
  have : IsIso pointCurves := CobordismLow.Slices.isIso_pointCurves
  refine (liftsFrom_hoPullback_snd_iff
    (α := Canon.mapSpace.precomp pointCurves (CobordismLow.Local.model C))
    (k := Canon.mapSpace.precomp pointCurves (CobordismLow.Local.model C')) rfl
    ((Bridge.isWeakEquivalence_iff _).1
      ((CobordismLow.Local.isLocal_of_isIso pointCurves).isWeakEquivalence hT))
    ((Bridge.isWeakEquivalence_iff _).1
      ((CobordismLow.Local.isLocal_of_isIso pointCurves).isWeakEquivalence hT'))).2 hg

/-- Restriction to coloured curves, then the value at the base direction, is a weak
equivalence. -/
theorem isWeakEquivalence_restrictFields_directionFamilies (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    HigherCat.IsWeakEquivalence (restrictFields C ≫ directionFamilies C ≫
      Canon.evalVertex baseVertex _) := by
  rw [directionFamilies, Category.assoc, Category.assoc, familyCurry_evalVertex,
    ← Category.assoc (restrictFields C), restrictFields_toSmoothTheory]
  exact isWeakEquivalence_restrictCurves_insertParam hC hD

/-- **Fillers along the map of fibres.** A boundary of dimension at least two in a homotopy fibre
product of restriction to coloured curves fills over a simplex of the other factor as soon as its
image does. -/
theorem exists_filler_restrictFields (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hC' : IsSymmetricMonoidalComplete C') (hD' : HasDuals C')
    (hΨ : LiftsFrom (hoPullback.snd
      ((Functor.uncurry.map Ψ).app (CobordismLow.objectIndex 2)) (𝟙 _)) 4)
    {B B' : SSet.{0}} [SSet.KanComplex B]
    {φ : B ⟶ coherentNat (colouredFields Directions) (Functor.uncurry.obj C)}
    {φ' : B' ⟶ coherentNat (colouredFields Directions) (Functor.uncurry.obj C')} {Q : B ⟶ B'}
    (wφ : φ ≫ coherentNat.postcomp _ (Functor.uncurry.map Ψ) = Q ≫ φ')
    {m : ℕ} (hm : 2 ≤ m) (c : (∂Δ[m] : SSet.{0}) ⟶ hoPullback (restrictFields C) φ)
    (g : Δ[m] ⟶ B) (hc : c ≫ hoPullback.snd (restrictFields C) φ = ∂Δ[m].ι ≫ g)
    (σ : Δ[m] ⟶ hoPullback (restrictFields C') φ')
    (hσ : ∂Δ[m].ι ≫ σ = c ≫ hoPullback.map (coherentNat.postcomp _ (Functor.uncurry.map Ψ)) Q
      (coherentNat.postcomp _ (Functor.uncurry.map Ψ)) (coherentNat.precomp_postcomp _ _).symm wφ)
    (hσg : σ ≫ hoPullback.snd (restrictFields C') φ' = g ≫ Q) :
    ∃ τ : Δ[m] ⟶ hoPullback (restrictFields C) φ,
      ∂Δ[m].ι ≫ τ = c ∧ τ ≫ hoPullback.snd (restrictFields C) φ = g := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  have hK' : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C').obj d) :=
    fun d => (hC'.2 d.1).2.1 d.2.unop
  have := Bridge.kanComplex_coherentNat (fieldBord (frameType 2 2)) hK
  have := Bridge.kanComplex_coherentNat (fieldBord (frameType 2 2)) hK'
  have := Bridge.kanComplex_coherentNat (colouredFields Directions) hK
  have : SSet.KanComplex (mapSpace objectShape (CobordismLow.Local.model C)) :=
    Canon.mapSpace.kanComplex (CobordismLow.Local.isInjectivelyFibrant_model
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC))
  have : SSet.KanComplex (mapSpace objectShape (CobordismLow.Local.model C')) :=
    Canon.mapSpace.kanComplex (CobordismLow.Local.isInjectivelyFibrant_model
      (CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC'))
  refine exists_filler_hoPullback_of_families
    baseVertex (objectsMap Ψ)
    (liftsFrom_objectsMap Ψ hC hC' hΨ) (fun x => ?_)
    (isWeakEquivalence_directionFamilies hC hD) (coherentNat.precomp_postcomp _ _).symm
    (directionFamilies_objectsMap Ψ) (isWeakEquivalence_restrictFields_directionFamilies hC hD)
    (isWeakEquivalence_restrictFields_directionFamilies hC' hD') hm wφ c g hc σ hσ hσg
  have := extSing.kanComplex Directions
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq directionSimplices
    (CobordismLow.Slices.π₀_mk_directionSimplices_eq
      baseVertex x)
  exact ⟨e.edge, e.src_eq, e.tgt_eq⟩

/-- **Triangles of caps.** A triangle boundary of caps over a simplex of theories of curves fills
over it as soon as its image fills over the image. -/
theorem exists_triangle_capFamilies (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hC' : IsSymmetricMonoidalComplete C') (hD' : HasDuals C')
    (hΨ : LiftsFrom (hoPullback.snd
      ((Functor.uncurry.map Ψ).app (CobordismLow.objectIndex 2)) (𝟙 _)) 4)
    (f : (∂Δ[2] : SSet.{0}) ⟶ hoPullback (restrictFields C) (forgetColourTheory C))
    (g : Δ[2] ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C))
    (hf : f ≫ hoPullback.snd _ _ = ∂Δ[2].ι ≫ g)
    (h : ∃ τ₁, ∂Δ[2].ι ≫ τ₁ = f ≫ capFamiliesMap Ψ ∧
      τ₁ ≫ hoPullback.snd _ _ = g ≫ coherentNat.postcomp _ (Functor.uncurry.map Ψ)) :
    ∃ τ, ∂Δ[2].ι ≫ τ = f ∧ τ ≫ hoPullback.snd _ _ = g := by
  have := Bridge.kanComplex_coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
    (G := Functor.uncurry.obj C) fun d => (hC.2 d.1).2.1 d.2.unop
  obtain ⟨τ₁, hτ₁, hτ₁g⟩ := h
  exact exists_filler_restrictFields Ψ hC hD hC' hD' hΨ (coherentNat.precomp_postcomp _ _).symm
    le_rfl f g hf τ₁ hτ₁ hτ₁g

/-- **Null turns.** The loop of one turn at a cap is null when it is null at some cap in the
component of its image. -/
theorem isNullTurn_of_capFamiliesMap (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (hC' : IsSymmetricMonoidalComplete C') (hD' : HasDuals C')
    (hΨ : LiftsFrom (hoPullback.snd
      ((Functor.uncurry.map Ψ).app (CobordismLow.objectIndex 2)) (𝟙 _)) 4)
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)
    (v : (fieldsFibre C u) _⦋0⦌)
    (u' : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C')) _⦋0⦌)
    (v' : (fieldsFibre C' u') _⦋0⦌)
    (hv : SSet.π₀.mk ((capFamiliesMap Ψ).app (op ⦋0⦌) ((fibreInclusion C u).app (op ⦋0⦌) v)) =
      SSet.π₀.mk ((fibreInclusion C' u').app (op ⦋0⦌) v'))
    (hv' : letI := fieldsFibreModObj C' u'; IsNullTurn (orbitAt planeRotations v')) :
    letI := fieldsFibreModObj C u
    IsNullTurn (orbitAt planeRotations v) := by
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C).obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  have hK' : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C').obj d) :=
    fun d => (hC'.2 d.1).2.1 d.2.unop
  have := Bridge.kanComplex_coherentNat (fieldBord (frameType 2 2)) hK'
  have := Bridge.kanComplex_coherentNat (colouredFields Directions) hK'
  have := Bridge.kanComplex_coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) hK'
  have := Bridge.kanComplex_coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) hK
  let E := hoPullback (restrictFields C') (forgetColourTheory C')
  have : SSet.KanComplex E := kanComplex_hoPullback _ _
  let p : E ⟶ _ := hoPullback.snd (restrictFields C') (forgetColourTheory C')
  have : Fibration p := fibration_hoPullback_snd _ _
  let _ := capFamiliesModObj C
  let _ := capFamiliesModObj C'
  let _ := fieldsFibreModObj C u
  let _ := fieldsFibreModObj C' u'
  have hi := isModHom_fibreInclusion C u
  have hi' := isModHom_fibreInclusion C' u'
  have hΦ := isModHom_capFamiliesMap Ψ
  let x := (fibreInclusion C u).app (op ⦋0⦌) v
  let y := (capFamiliesMap Ψ).app (op ⦋0⦌) x
  obtain ⟨τ', hτ'⟩ := hv'
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq E hv
  -- the turn moves along the edge without moving the theory of curves
  let σe : Δ[1] ⟶ E := SSet.yonedaEquiv.symm e.edge
  let top : (∂Δ[2] : SSet.{0}) ⊗ Δ[1] ⟶ E :=
    lift (fst _ _ ≫ turnBoundary 1) (snd _ _ ≫ σe) ≫ ModObj.smul (M := planeRotations) (X := E)
  have hend : ∀ (i : Fin 2) (z : E _⦋0⦌), SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ σe =
      (SSet.const z : Δ[2] ⟶ E) →
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ top =
        turnBoundary 1 ≫ orbitAt planeRotations z := fun i z hz => by
    ext c t
    refine congrArg (smulApp planeRotations E ((turnBoundary 1).app c t)) ?_
    exact congrArg (fun φ : Δ[2] ⟶ E => φ.app c t.1) hz
  have h₀ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ σe =
      (SSet.const y : Δ[2] ⟶ E) := by
    have k : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : Δ[0] ⟶ Δ[1]) ≫ σe =
        SSet.const y := by
      rw [← SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq,
        SSet.yonedaEquiv_symm_zero]
    rw [SSet.const_comp] at k ⊢
    have k' := congrArg SSet.yonedaEquiv k
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at k'
    exact congrArg SSet.const k'
  have h₁ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ σe =
      (SSet.const ((fibreInclusion C' u').app (op ⦋0⦌) v') : Δ[2] ⟶ E) := by
    have k : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : Δ[0] ⟶ Δ[1]) ≫ σe =
        SSet.const ((fibreInclusion C' u').app (op ⦋0⦌) v') := by
      rw [← SSet.stdSimplex.δ_zero_eq_const, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq,
        SSet.yonedaEquiv_symm_zero]
    rw [SSet.const_comp] at k ⊢
    have k' := congrArg SSet.yonedaEquiv k
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at k'
    exact congrArg SSet.const k'
  have hi₂ : fibreInclusion C' u' ≫ p = SSet.const u' :=
    (hoPullback.map_snd _ _ _ _ _).trans (SSet.comp_const _ _)
  have hp' : p.app (op ⦋0⦌) ((fibreInclusion C' u').app (op ⦋0⦌) v') = u' :=
    (congrArg (fun t => t.app (op ⦋0⦌) v') hi₂).trans (const_app_vertex _ _)
  obtain ⟨G, hG, hGtop, -⟩ := exists_lift_cylinder_of_mono ∂Δ[2].ι (p := p)
    (snd _ _ ≫ σe ≫ p) top 1 (τ' ≫ fibreInclusion C' u')
    (by
      ext c ⟨t, s⟩
      exact snd_smulApp_capFamilies C' c _ _)
    (by
      rw [Category.assoc, hi₂, SSet.comp_const, lift_snd_assoc, reassoc_of% h₁,
        SSet.const_comp, hp'])
    (by
      rw [reassoc_of% hτ', hend 1 _ h₁]
      refine congrArg (turnBoundary 1 ≫ ·) ?_
      ext c g
      refine ((isModHom_iff_smulApp _ _ _ _).1 hi' c g _).trans ?_
      exact congrArg (smulApp planeRotations E g)
        (NatTrans.naturality_apply (fibreInclusion C' u') (c.unop.const ⦋0⦌ 0).op v'))
  have hxu : (hoPullback.snd _ _).app (op ⦋0⦌) x = u := by
    have h : fibreInclusion C u ≫ hoPullback.snd _ _ = SSet.const u :=
      (hoPullback.map_snd _ _ _ _ _).trans (SSet.comp_const _ _)
    exact (congrArg (fun t => t.app (op ⦋0⦌) v) h).trans (const_app_vertex _ _)
  obtain ⟨τ, hτ, hτu⟩ := exists_triangle_capFamilies Ψ hC hD hC' hD' hΨ
    (turnBoundary 1 ≫ orbitAt planeRotations x) (SSet.const u)
    (by
      ext c t
      refine (snd_smulApp_capFamilies C c _ _).trans ?_
      exact (NatTrans.naturality_apply (hoPullback.snd _ _) _ x).trans (by rw [hxu]))
    ⟨lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ G, by
      rw [← Category.assoc, lift_id_const_whiskerRight, Category.assoc, hGtop, hend 0 _ h₀,
        Category.assoc]
      refine congrArg (turnBoundary 1 ≫ ·) ?_
      ext c g
      refine Eq.trans ?_ ((isModHom_iff_smulApp _ _ _ _).1 hΦ c g _).symm
      exact congrArg (smulApp planeRotations E g)
        (NatTrans.naturality_apply (capFamiliesMap Ψ) (c.unop.const ⦋0⦌ 0).op x).symm, by
      rw [Category.assoc, hG, lift_snd_assoc, reassoc_of% h₀, SSet.const_comp, SSet.const_comp]
      refine congrArg SSet.const ?_
      rw [← hxu]
      exact congrArg (fun t => t.app (op ⦋0⦌) x) (show capFamiliesMap Ψ ≫ p =
        hoPullback.snd _ _ ≫ coherentNat.postcomp _ (Functor.uncurry.map Ψ) from
          hoPullback.map_snd _ _ _ _ _)⟩
  refine ⟨hoPullback.mk (τ ≫ hoPullback.fst _ _) (SSet.stdSimplex.isTerminalObj₀.from _)
    (τ ≫ hoPullback.path _ _)
    (by rw [Category.assoc, hoPullback.condition₀, Category.assoc])
    (by
      rw [Category.assoc, ← hoPullback.condition₁, reassoc_of% hτu, SSet.const_comp,
        SSet.comp_const]), ?_⟩
  have := mono_fibreInclusion C u
  refine (cancel_mono (fibreInclusion C u)).1 (Eq.trans ?_ (hτ.trans ?_))
  · rw [Category.assoc]
    refine congrArg (∂Δ[2].ι ≫ ·) (hoPullback.hom_ext ?_ ?_ ?_)
    · simp [fibreInclusion]
    · simp [fibreInclusion, hτu, SSet.comp_const]
    · simp [fibreInclusion]
  · rw [Category.assoc]
    refine congrArg (turnBoundary 1 ≫ ·) ?_
    ext c g
    refine Eq.trans ?_ ((isModHom_iff_smulApp _ _ _ _).1 hi c g _).symm
    exact congrArg (smulApp planeRotations _ g)
      (NatTrans.naturality_apply (fibreInclusion C u) (c.unop.const ⦋0⦌ 0).op v).symm

end FusionFieldTheory.Colour
