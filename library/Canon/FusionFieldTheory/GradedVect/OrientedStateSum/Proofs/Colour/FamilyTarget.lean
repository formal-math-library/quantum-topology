/-
Families of fixed planar theories after a map of targets.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.FamilyHomotopy
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Colour.PlaneFamily
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.Agreement
import Canon.Lemmas.FusionFieldTheory.FixedPoints.LiftOver
import Canon.Lemmas.HigherCat.HomotopyOverInterval

/-!
# Families of fixed theories after a map of targets

A map of targets carries families of planar theories with their paths to such families, and the
fixed theories of a family of fixed points to those of the image. If the image of the underlying
family is homotopic to a constant one over a path of theories of curves, the image of the family
of fixed caps is homotopic over a path to a constant family, whose fixed theory is that of any
fixed cap over that point.

## Main definitions and results

* `FusionFieldTheory.Colour.capFamiliesMap`: the map of the homotopy fibre products.
* `FusionFieldTheory.Colour.exists_homotopy_const_fixedCap`: **the constant family.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherBord Canon.Bordism HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions forgetLast colouredFields)
open FusionFieldTheory.RotationSphere (restrictFields forgetColourTheory fieldsFibre
  fieldsFibreModObj fieldTheoryModObj fibreComparison smoothTheory isModHom_restrictFields
  isModHom_fibreComparison isWeakEquivalence_fibreComparison smulApp_forgetColourTheory
  colouredFieldsModObj colouredFieldsIsModHom)
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.Colour

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom curveSourceModObj curveSourceIsModHom colouredFieldsModObj
  colouredFieldsIsModHom

/-- Vertices in one component give homotopic constant maps. -/
theorem homotopyClass_mk_const_eq {K X : SSet.{0}} {x y : X _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) :
    HomotopyClass.mk (SSet.const x : K ⟶ X) = HomotopyClass.mk (SSet.const y) := by
  refine congrArg (SSet.π₀.lift (fun a => HomotopyClass.mk (SSet.const a : K ⟶ X))
    fun x₀ x₁ ed => HomotopyClass.mk_eq_of_homotopy
      { h := snd K _ ≫ SSet.yonedaEquiv.symm ed.edge, h₀ := ?_, h₁ := ?_, rel := ?_ }) h
  · refine Eq.trans ?_ (congrArg SSet.const ed.src_eq)
    rw [SSet.ι₀, lift_snd_assoc, SSet.const_comp, SimplicialObject.δ,
      SimplexCategory.δ_one_eq_const]
    rfl
  · refine Eq.trans ?_ (congrArg SSet.const ed.tgt_eq)
    rw [SSet.ι₁, lift_snd_assoc, SSet.const_comp, SimplicialObject.δ,
      SimplexCategory.δ_zero_eq_const]
    rfl
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (Ψ : C ⟶ C')

/-- A map of targets on the homotopy fibre product over the theories of coloured curves. -/
def capFamiliesMap : hoPullback (restrictFields C) (forgetColourTheory C) ⟶
    hoPullback (restrictFields C') (forgetColourTheory C') :=
  hoPullback.map (coherentNat.postcomp _ (Functor.uncurry.map Ψ))
    (coherentNat.postcomp _ (Functor.uncurry.map Ψ))
    (coherentNat.postcomp _ (Functor.uncurry.map Ψ))
    (coherentNat.precomp_postcomp _ _).symm (coherentNat.precomp_postcomp _ _).symm

/-- The map is equivariant. -/
theorem isModHom_capFamiliesMap :
    letI := capFamiliesModObj C
    letI := capFamiliesModObj C'
    IsModHom planeRotations (capFamiliesMap Ψ) := by
  let _ := planeTheoryModObj C
  let _ := planeTheoryModObj C'
  let _ := fieldTheoryModObj C
  let _ := fieldTheoryModObj C'
  let _ := ModObj.trivialAction planeRotations
    (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C))
  let _ := ModObj.trivialAction planeRotations
    (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C'))
  have := isModHom_restrictFields C
  have := isModHom_restrictFields C'
  have : IsModHom planeRotations (forgetColourTheory C) :=
    (isModHom_iff_smulApp _ _ _ _).2 fun _ g φ => (smulApp_forgetColourTheory C g φ).symm
  have : IsModHom planeRotations (forgetColourTheory C') :=
    (isModHom_iff_smulApp _ _ _ _).2 fun _ g φ => (smulApp_forgetColourTheory C' g φ).symm
  have : IsModHom planeRotations (coherentNat.postcomp (forgetLast ⋙ fieldBord (frameType 1 1))
      (Functor.uncurry.map Ψ)) := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ => rfl
  have : IsModHom planeRotations (coherentNat.postcomp (fieldBord (frameType 2 2))
      (Functor.uncurry.map Ψ)) := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ =>
    Subtype.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)
  have : IsModHom planeRotations (coherentNat.postcomp (colouredFields Directions)
      (Functor.uncurry.map Ψ)) := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ =>
    Subtype.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)
  exact Rotation.isModHom_hoPullback_map (G := planeRotations) _ _ _ _ _

/-- The fixed theories commute with maps of targets. -/
theorem planeTheories_postcompFixedPoints :
    letI := capFamiliesModObj C
    letI := capFamiliesModObj C'
    haveI := isModHom_capFamiliesMap Ψ
    planeTheories C ≫
        Stabilise.postcompFixedPoints (Matrix.rotationGroup.inclusion 2) Ψ =
      mapFixedPoints (capFamiliesMap Ψ) ≫ planeTheories C' := by
  let _ := capFamiliesModObj C
  let _ := capFamiliesModObj C'
  have := isModHom_capFamiliesMap Ψ
  have h : (hoPullback.fst (restrictFields C) (forgetColourTheory C) ≫ fromFieldModel C) ≫
      postcompTheories 2 Ψ =
      capFamiliesMap Ψ ≫
        hoPullback.fst (restrictFields C') (forgetColourTheory C') ≫ fromFieldModel C' := by
    have e : capFamiliesMap Ψ ≫ hoPullback.fst (restrictFields C') (forgetColourTheory C') =
        hoPullback.fst _ _ ≫ coherentNat.postcomp _ (Functor.uncurry.map Ψ) :=
      hoPullback.map_fst _ _ _ _ _
    refine Eq.trans ((Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm))
      ((congrArg (· ≫ fromFieldModel C') e).symm.trans (Category.assoc _ _ _))
    exact congrArg (hoPullback.fst _ _ ≫ ·) (coherentNat.precomp_postcomp _ _).symm
  ext n H
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext e
  exact congrArg (fun t => t.app c (H.1.app c b e)) h

/-- **The constant family.** Let a map of targets carry the underlying family of a family of
fixed points, constant over the theories of curves along the universal space, to the constant
family at a point `x` by a homotopy over a path of theories of curves. Then it carries the family
to a constant family of fixed caps by a homotopy over a path, the same for all parameters, and
the fixed theory of that cap is in the component of that of any fixed cap over `x`. -/
theorem exists_homotopy_const_fixedCap (hC : IsSymmetricMonoidalComplete C')
    (hD : HasDuals C')
    (hObj : ∀ n, 5 ≤ n → ∀ F : (∂Δ[n] : SSet.{0}) ⟶
        (Functor.uncurry.obj C').obj (CobordismLow.objectIndex 2),
      ∃ s, ∂Δ[n].ι ≫ s = F)
    {K : SSet.{0}} (s : K _⦋0⦌)
    (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C')) _⦋0⦌)
    (v : (fieldsFibre C' u) _⦋0⦌)
    (h : letI := constantFibreModObj C' ((smoothTheory C').app (op ⦋0⦌) u)
      (homotopyFixedPoints planeRotations
        (constantFibre C' ((smoothTheory C').app (op ⦋0⦌) u))) _⦋0⦌)
    (hh : letI := constantFibreModObj C' ((smoothTheory C').app (op ⦋0⦌) u)
      SSet.π₀.mk ((homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) h) =
        SSet.π₀.mk ((fibreComparison C' u).app (op ⦋0⦌) v))
    (x : (hoPullback (restrictFields C') (forgetColourTheory C')) _⦋0⦌)
    (hx : SSet.π₀.mk x = SSet.π₀.mk ((fibreInclusion C' u).app (op ⦋0⦌) v))
    (H : letI := capFamiliesModObj C
      K ⟶ homotopyFixedPoints planeRotations
        (hoPullback (restrictFields C) (forgetColourTheory C)))
    (hH : letI := capFamiliesModObj C
      IsFamilyOver (hoPullback.snd _ _)
        ((H ≫ homotopyFixedPoints.forget _ _) ≫ hoPullback.snd _ _) H)
    (w : letI := capFamiliesModObj C
      SSet.Homotopy ((H ≫ homotopyFixedPoints.forget _ _) ≫ capFamiliesMap Ψ) (SSet.const x))
    (γ : Δ[1] ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C'))
    (hw : w.h ≫ hoPullback.snd _ _ = snd _ _ ≫ γ) :
    letI := capFamiliesModObj C
    letI := capFamiliesModObj C'
    haveI := isModHom_capFamiliesMap Ψ
    letI := constantFibreModObj C' ((smoothTheory C').app (op ⦋0⦌) u)
    letI := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C' (Matrix.rotationGroup.inclusion 2)
    ∃ (a : (homotopyFixedPoints planeRotations
        (hoPullback (restrictFields C') (forgetColourTheory C'))) _⦋0⦌)
      (W : SSet.Homotopy (H ≫ mapFixedPoints (capFamiliesMap Ψ)) (SSet.const a))
      (γ' : Δ[1] ⟶ coherentNat (forgetLast ⋙ fieldBord (frameType 1 1))
        (Functor.uncurry.obj C')),
      IsFamilyOver (hoPullback.snd _ _) (snd _ _ ≫ γ') W.h ∧
        SSet.π₀.mk ((planeTheories C').app (op ⦋0⦌) a) =
          SSet.π₀.mk ((fixedTheories C' ((smoothTheory C').app (op ⦋0⦌) u)).app (op ⦋0⦌) h) := by
  let z := (smoothTheory C').app (op ⦋0⦌) u
  have hK : ∀ d, SSet.KanComplex ((Functor.uncurry.obj C').obj d) :=
    fun d => (hC.2 d.1).2.1 d.2.unop
  have := Bridge.kanComplex_coherentNat (fieldBord (frameType 2 2)) hK
  have := Bridge.kanComplex_coherentNat (colouredFields Directions) hK
  have := Bridge.kanComplex_coherentNat curveSource hK
  have := Bridge.kanComplex_coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) hK
  have := kanComplex_stdSimplex_zero.{0}
  let E := hoPullback (restrictFields C') (forgetColourTheory C')
  have : SSet.KanComplex E := kanComplex_hoPullback _ _
  have : SSet.KanComplex (fieldsFibre C' u) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (constantFibre C' z) := kanComplex_hoPullback _ _
  have : Fibration (hoPullback.snd (restrictFields C') (forgetColourTheory C')) :=
    fibration_hoPullback_snd _ _
  let _ := capFamiliesModObj C
  let _ := capFamiliesModObj C'
  let _ := fieldsFibreModObj C' u
  let _ := constantFibreModObj C' z
  let _ := PBordFrGamma.symmMonoidalFunModObj.compHom 2 C' (Matrix.rotationGroup.inclusion 2)
  have := isModHom_capFamiliesMap Ψ
  have := isModHom_fibreComparison C' u
  have hweq : HigherCat.IsWeakEquivalence (hoPullback.snd (fibreComparison C' u) (𝟙 _)) :=
    IsWeakEquivalence.of_comp_left
      (isWeakEquivalence_hoPullback_lift_id (fibreComparison C' u))
      (by rw [hoPullback.lift_snd]; exact isWeakEquivalence_fibreComparison C' hC u)
  obtain ⟨hf, hf₀, hf₁⟩ := exists_fixedPoint_lift_over_of_π₀ (fibreComparison C' u)
    (exists_edge_from_one_rotationGroup 2)
    (fun n _ => by
      have := fibration_hoPullback_snd (fibreComparison C' u) (𝟙 _)
      have := kanComplex_hoPullback (fibreComparison C' u) (𝟙 _)
      exact hasLiftingProperty_of_fibration_of_isWeakEquivalence hweq _)
    v h hh
  have hi := isModHom_fibreInclusion C' u
  let p := hoPullback.snd (restrictFields C') (forgetColourTheory C')
  have hi₂ : fibreInclusion C' u ≫ p = SSet.const u := by
    refine (hoPullback.map_snd _ _ _ _ _).trans ?_
    exact SSet.comp_const _ _
  let a := (mapFixedPoints (fibreInclusion C' u)).app (op ⦋0⦌) hf
  let H₁ : K ⟶ homotopyFixedPoints planeRotations E := SSet.const a
  let H₀ : K ⟶ homotopyFixedPoints planeRotations E := H ≫ mapFixedPoints (capFamiliesMap Ψ)
  have e₁ : H₁ ≫ homotopyFixedPoints.forget planeRotations E = SSet.const
      ((fibreInclusion C' u).app (op ⦋0⦌)
        ((homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) hf)) := by
    rw [SSet.const_comp]
    exact congrArg SSet.const (forget_app_mapFixedPoints _ hf)
  have e₀ : H₀ ≫ homotopyFixedPoints.forget planeRotations E =
      (H ≫ homotopyFixedPoints.forget _ _) ≫ capFamiliesMap Ψ := by
    rw [Category.assoc, mapFixedPoints_forget, Category.assoc]
  obtain ⟨ed⟩ := nonempty_edge_of_π₀_mk_eq E (hx.trans
    (((SSet.mapπ₀_mk (fibreInclusion C' u) _).symm.trans
      ((congrArg (SSet.mapπ₀ (fibreInclusion C' u)) hf₀).trans (SSet.mapπ₀_mk _ v))).symm))
  let w₂ : SSet.Homotopy (SSet.const x : K ⟶ E) (SSet.const
      ((fibreInclusion C' u).app (op ⦋0⦌)
        ((homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) hf))) :=
    { h := snd _ _ ≫ SSet.yonedaEquiv.symm ed.edge
      h₀ := by
        refine Eq.trans ?_ (congrArg SSet.const ed.src_eq)
        rw [SSet.ι₀, lift_snd_assoc, SSet.const_comp, SimplicialObject.δ,
          SimplexCategory.δ_one_eq_const]
        rfl
      h₁ := by
        refine Eq.trans ?_ (congrArg SSet.const ed.tgt_eq)
        rw [SSet.ι₁, lift_snd_assoc, SSet.const_comp, SimplicialObject.δ,
          SimplexCategory.δ_zero_eq_const]
        rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }
  let γ₂ := SSet.yonedaEquiv.symm ed.edge ≫ p
  have hγ : γ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) =
      γ₂.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) := by
    have e₁ := congrArg (fun t => t.app (op ⦋0⦌) s) w.h₁
    have e₀ := congrArg (fun t => t.app (op ⦋0⦌) s) w₂.h₀
    refine (congrArg (fun t => t.app (op ⦋0⦌) (s, SSet.stdSimplex.obj₀Equiv.symm 1)) hw).symm.trans ?_
    exact congrArg (p.app (op ⦋0⦌)) (e₁.trans e₀.symm)
  obtain ⟨w', γ', hw'⟩ := exists_homotopy_trans_over p w w₂ γ γ₂ hw (Category.assoc _ _ _) hγ
  have hsq : capFamiliesMap Ψ ≫ p = hoPullback.snd _ _ ≫
      coherentNat.postcomp _ (Functor.uncurry.map Ψ) := hoPullback.map_snd _ _ _ _ _
  obtain ⟨W, hW⟩ := exists_homotopy_of_forget p (snd_smulApp_capFamilies C')
    (exists_edge_from_one_rotationGroup 2)
    (liftsFrom_hoPullback_snd_forgetColourTheory hC hD hObj) w' H₀ H₁ e₀ e₁
    (fun n x c b e => by
      refine (congrArg (fun t => t.app c ((H.app n x).1.app c b e)) hsq).trans ?_
      refine (congrArg ((coherentNat.postcomp _ _).app c) (hH n x c b e)).trans ?_
      exact (congrArg (fun t => t.app c ((H ≫ homotopyFixedPoints.forget _ _).app c
        (K.map b x))) hsq).symm)
    (fun n x c b e => by
      change p.app c ((fibreInclusion C' u).app c _) = p.app c ((SSet.const _ : K ⟶ E).app c _)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hi₂ c) _).trans (Eq.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hi₂ c)
          ((fieldsFibre C' u).map (c.unop.const ⦋0⦌ 0).op
            ((homotopyFixedPoints.forget planeRotations _).app (op ⦋0⦌) hf))).symm ?_)
      exact congrArg (p.app c)
        (NatTrans.naturality_apply (fibreInclusion C' u) (c.unop.const ⦋0⦌ 0).op _))
  rw [hw'] at hW
  refine ⟨a, W, γ', hW, ?_⟩
  have e : (planeTheories C').app (op ⦋0⦌) a =
      (fixedTheories C' z).app (op ⦋0⦌) ((mapFixedPoints (fibreComparison C' u)).app _ hf) := by
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext x
    refine congrArg ((fromFieldModel C').app c) ?_
    refine Eq.trans (congrArg (fun t => t.app c (hf.1.app c b x))
      (hoPullback.map_fst _ _ _ _ _ :
        fibreInclusion C' u ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ 𝟙 _)) ?_
    exact (congrArg (fun t => t.app c (hf.1.app c b x))
      (hoPullback.map_fst _ _ _ _ _ :
        fibreComparison C' u ≫ hoPullback.fst _ _ = hoPullback.fst _ _ ≫ 𝟙 _)).symm
  rw [e, ← SSet.mapπ₀_mk, hf₁, SSet.mapπ₀_mk]

end FusionFieldTheory.Colour
