import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Sections
import Mathlib.Algebra.Homology.Single

/-!
# The crystals of the shifts of the operators at the universal point

Evaluation at the universal point sends a coCartesian section over the classical points to a
module over the model of `R`.  The crystal of the operators, placed in homological degree `n`,
takes there a value with unit cycles of degree `n`, those lying over the element `1`; they give
maps out of the shift by `n` of the model.  The crystals corepresent evaluation when precomposing
with these maps identifies the morphisms out of them in the homotopy category of sections with
those out of the shift.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.PointModels.evalUniversal`;
* `DerivedGeometry.SmoothCrystals.PointModels.evalUniversal_crystalSections`;
* `DerivedGeometry.SmoothCrystals.PointModels.IsUnitCycle`, with
  `DerivedGeometry.SmoothCrystals.PointModels.exists_isUnitCycle`;
* `DerivedGeometry.SmoothCrystals.PointModels.CorepresentsEvaluation`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace InfinityCat

/-- A map of simplicial sets on the morphisms of homotopy categories between the classes of two
vertices. -/
abbrev classesMap {X Y : SSet.{u}} (p : X ⟶ Y) {x y : X _⦋0⦌}
    (g : LeftClass.hoObj x ⟶ LeftClass.hoObj y) :
    LeftClass.hoObj (p.app _ x) ⟶ LeftClass.hoObj (p.app _ y) :=
  (Truncated.mapHomotopyCategory ((truncation 2).map p)).map g

end InfinityCat

namespace DerivedGeometry.SmoothCrystals.PointModels

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (Q : PointModels k R)

attribute [local instance] functionsModule

/-- The coCartesian sections of the modules over the models of the classical points. -/
abbrev sections : SSet.{u + 1} :=
  (underlying (coCartesianSectionsProj (moduleFamilyProj k)
    (Q.pointAlgebras ▷ NFin.{u + 1})) : SSet.{u + 1})

/-- The universal point as a vertex. -/
abbrev universalVertex : (nerve (ClassicalPoint k R)) _⦋0⦌ :=
  ComposableArrows.mk₀ (ClassicalPoint.universal k R)

/-- The model of `R`. -/
abbrev universalAlg : {A : CommDGAlgCat.{u} k // IsSemifree A} :=
  Q.alg.obj (ClassicalPoint.universal k R)

/-- The model of `R`, as the algebra of the universal point. -/
theorem pointAlgebras_universalVertex :
    Q.pointAlgebras.app _ (universalVertex (k := k) (R := R)) = algebraVertex Q.universalAlg :=
  congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- Evaluation at the universal point lies over the model of `R` and over `⟨1⟩`. -/
theorem range_le_evalUniversal :
    Subcomplex.range (((underlying (coCartesianSectionsProj (moduleFamilyProj k)
        (Q.pointAlgebras ▷ NFin.{u + 1}))).ι ≫ coCartesianSectionsEval (moduleFamilyProj k)
          (Q.pointAlgebras ▷ NFin.{u + 1}) universalVertex)) ≤ Mod (algebraVertex Q.universalAlg) :=
  range_le_fibre _ _ _ (by
    rw [← Q.pointAlgebras_universalVertex, Category.assoc,
      show moduleFamilyToAlgebra k = moduleFamilyProj k ≫ fst _ _ from (lift_fst _ _).symm,
      reassoc_of% (coCartesianSectionsEval_comp (moduleFamilyProj k)
        (Q.pointAlgebras ▷ NFin.{u + 1}) (universalVertex (k := k) (R := R))),
      whiskerRight_fst, lift_fst_assoc, SSet.const_comp, SSet.comp_const])

/-- Evaluation at the universal point. -/
def evalUniversal : Q.sections ⟶ moduleCategory Q.universalAlg :=
  Subcomplex.lift (Subcomplex.lift _ Q.range_le_evalUniversal)
    (range_le_fibre _ _ _ (by
      rw [modProj, Subcomplex.lift_ι_assoc, Category.assoc,
        show moduleFamilyToNFin k = moduleFamilyProj k ≫ snd _ _ from (lift_snd _ _).symm,
        reassoc_of% (coCartesianSectionsEval_comp (moduleFamilyProj k)
          (Q.pointAlgebras ▷ NFin.{u + 1}) (universalVertex (k := k) (R := R))),
        whiskerRight_snd, lift_snd]
      exact fibre_ι_comp _ _))

/-- Evaluation at the universal point is evaluation. -/
theorem evalUniversal_incl :
    Q.evalUniversal ≫ moduleCategoryIncl Q.universalAlg =
      (underlying (coCartesianSectionsProj (moduleFamilyProj k)
        (Q.pointAlgebras ▷ NFin.{u + 1}))).ι ≫ coCartesianSectionsEval (moduleFamilyProj k)
          (Q.pointAlgebras ▷ NFin.{u + 1}) universalVertex := by
  rw [evalUniversal, moduleCategoryIncl, Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]

/-- The operators, as a complex in cochain degree `-n`. -/
abbrev operatorsComplex (n : ℤ) :
    CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ :=
  (HomologicalComplex.single _ (ComplexShape.up ℤ) (-n)).obj
    (ModuleCat.of _ (differentialOperators k R))

variable [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

/-- The module over the model of `R` of the crystal of a complex. -/
abbrev universalModule (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    SemifreeModule Q.universalAlg.1.obj :=
  ((DGModulePair.resolution k).obj (Q.crystalObj (ClassicalPoint.universal k R,
    (CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj L))).module

variable [Algebra ℚ k]

/-- The value of a crystal at the universal point. -/
theorem evalUniversal_crystalSections (hQ : Q.IsResolved)
    (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    Q.evalUniversal.app _ ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ L)) =
      moduleObject Q.universalAlg (Q.universalModule L) := by
  let v : (nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)) _⦋0⦌ :=
    ComposableArrows.mk₀ L
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app Q.evalUniversal_incl (op ⦋0⦌))
    ((crystalSections hQ).app (op ⦋0⦌) v)
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (crystalSections_eval hQ
    (universalVertex (k := k) (R := R))) (op ⦋0⦌)) v
  rw [NatTrans.comp_app_apply] at h₁ h₂
  refine Subtype.ext (Subtype.ext (h₁.trans (h₂.trans ?_)))
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply]
  refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌)) ?_
  exact ComposableArrows.ext₀ rfl

/-- A map out of the shift by `n` of the model of `R` into the value of the crystal of the
operators in degree `n` is a unit cycle when its value at the generator goes to `1 ⊗ y` for a cycle
`y` of the resolution that goes to `1`. -/
def IsUnitCycle (n : ℤ)
    (f : ((SemifreeModule.unit Q.universalAlg.1.obj).shift n).toDGModule ⟶
      (Q.universalModule (operatorsComplex n)).toDGModule) : Prop :=
  ∃ y : ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
      (operatorsComplex n)).X (-n),
    (((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
      (operatorsComplex n)).d (-n) (-n + 1)).hom y = 0 ∧
    ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-n)
      (ModuleCat.of _ (differentialOperators k R))).hom).hom
        ((((CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app
          (operatorsComplex n)).f (-n)).hom y) = (1 : differentialOperators k R) ∧
    ∀ i, (DGModule.Resolution.totalMap (Q.crystalObj (ClassicalPoint.universal k R,
        (CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
          (operatorsComplex n))).module).toLinearMap
          (f.toLinearMap (((SemifreeModule.unit Q.universalAlg.1.obj).shift n).gen i).val) =
      DirectSum.of (fun m : ℤ => (fibreComplex (ClassicalPoint.universal k R)
        ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
          (operatorsComplex n))).X (-m)) n
        ((1 : (ClassicalPoint.universal k R).alg) ⊗ₜ[R] y)

omit [Algebra ℚ k] [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] in
/-- In every degree there is a unit cycle. -/
theorem exists_isUnitCycle (n : ℤ) :
    ∃ f : ((SemifreeModule.unit Q.universalAlg.1.obj).shift n).toDGModule ⟶
      (Q.universalModule (operatorsComplex n)).toDGModule, Q.IsUnitCycle n f := by
  let L := operatorsComplex (k := k) (R := R) n
  let K := (CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj L
  let w : L.X (-n) := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-n)
    (ModuleCat.of _ (differentialOperators k R))).inv.hom (1 : differentialOperators k R)
  have hw : L.d (-n) (-n + 1) w = 0 := by
    simp [L, operatorsComplex, HomologicalComplex.single_obj_d]
  let g : CochainComplex.SemifreeResolution.Gen L (-n) :=
    ⟨0, ⟨(0, w), map_zero _, (map_zero _).trans hw.symm⟩⟩
  let y : K.X (-n) :=
    (Finsupp.single g 1 : CochainComplex.SemifreeResolution.Gen L (-n) →₀ differentialOperators k R)
  have hd : (K.d (-n) (-n + 1)).hom y = 0 := by
    refine (ConcreteCategory.congr_hom
      (CochainComplex.SemifreeResolution.complex_d L (-n)) _).trans ?_
    change CochainComplex.SemifreeResolution.dTot L (-n) (Finsupp.single g 1) = 0
    exact (Finsupp.linearCombination_single _ _ _).trans ((one_smul _ _).trans (map_zero _))
  have hy : ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-n)
      (ModuleCat.of _ (differentialOperators k R))).hom).hom
        ((((CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app
          L).f (-n)).hom y) = (1 : differentialOperators k R) := by
    refine (congrArg _
      ((Finsupp.linearCombination_single (R := differentialOperators k R) _ _).trans
      (one_smul _ _))).trans ?_
    exact ConcreteCategory.congr_hom (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-n)
      (ModuleCat.of _ (differentialOperators k R))).inv_hom_id _
  let u := ClassicalPoint.universal k R
  let e : (Q.crystalObj (u, K)).module.carrier :=
    DirectSum.of (fun m : ℤ => (fibreComplex u K).X (-m)) n ((1 : u.alg) ⊗ₜ[R] y)
  have he : e ∈ (Q.crystalObj (u, K)).module.deg n := ⟨_, rfl⟩
  have hde : (Q.crystalObj (u, K)).module.d e = 0 := by
    refine (DGModule.sumDifferential_of (fibreComplex u K) n _).trans ?_
    rw [show ((fibreComplex u K).d (-n) (-(n - 1))).hom ((1 : u.alg) ⊗ₜ[R] y) = 0 from
      (fibreDifferential_tmul u K (-n) (-(n - 1)) 1 y).trans (by
        rw [show -(n - 1) = -n + 1 by ring, hd, TensorProduct.tmul_zero]; rfl)]
    exact map_zero _
  let N := (Q.crystalObj (u, K)).module
  let t := DGModule.Resolution.totalMap N
  obtain ⟨hs, hk⟩ := DGModule.Resolution.isAcyclicSurjection_totalMap N
  obtain ⟨x, hx, htx⟩ := hs n e he
  let T := (DGModule.Resolution.total N).toDGModule
  obtain ⟨v, hv, htv, hdv⟩ := hk (n - 1) (T.d x) (T.d_mem hx)
    ((t.map_d x).trans ((congrArg N.d htx).trans hde)) (T.d_d x)
  rw [sub_add_cancel] at hv
  have hxv : x - v ∈ T.deg n := sub_mem hx hv
  obtain ⟨f, hf⟩ := SemifreeModule.exists_hom_unitShift (N := T) (A := Q.universalAlg.1.obj)
    (z := x - v) (n := n) ⟨hxv, (map_sub T.d x v).trans (sub_eq_zero.2 hdv.symm)⟩
  refine ⟨f, y, hd, hy, fun i => ?_⟩
  refine (congrArg t.toLinearMap (hf i)).trans ((map_sub _ _ _).trans ?_)
  rw [htv, sub_zero, htx]

variable {Q}

/-- The crystals of the shifts of the operators corepresent evaluation at the universal point:
precomposition with a unit cycle is bijective on the morphisms out of them. -/
def CorepresentsEvaluation (hQ : Q.IsResolved) : Prop :=
  ∀ (n : ℤ) (f : ((SemifreeModule.unit Q.universalAlg.1.obj).shift n).toDGModule ⟶
      (Q.universalModule (operatorsComplex n)).toDGModule), Q.IsUnitCycle n f →
    ∀ b : Q.sections _⦋0⦌, Function.Bijective
      fun g : LeftClass.hoObj
          ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n))) ⟶
          LeftClass.hoObj b =>
        moduleClass (R := Q.universalAlg) f ≫
          eqToHom (congrArg LeftClass.hoObj
            (Q.evalUniversal_crystalSections hQ (operatorsComplex n)).symm) ≫
          InfinityCat.classesMap Q.evalUniversal g

end DerivedGeometry.SmoothCrystals.PointModels

end
