import Canon.Lemmas.ClassicalLanglands.SixOperations.PointPullback
import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# Inverse images of scalar endomorphisms

The componentwise shift is linear over the constants, and the inverse images along the map to the
point carry a scalar endomorphism of the structure module to the same scalar.

## Main results

* `ClassicalLanglands.componentShift_map_smul`
* `ClassicalLanglands.Point.shriekPullback_map_smul_id`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra HasFiniteBiproducts.of_hasFiniteProducts

/-- A sum of multiples of maps is the multiple of the sum. -/
theorem biproduct_map_smul {R : Type*} [Semiring R] {C : Type*} [Category C] [Preadditive C]
    [Linear R C] {ι : Type*} {F G : ι → C} [HasBiproduct F] [HasBiproduct G]
    (φ : ∀ i, F i ⟶ G i) (c : R) :
    biproduct.map (fun i => c • φ i) = c • biproduct.map φ :=
  biproduct.hom_ext _ _ fun i => by
    rw [Linear.smul_comp, biproduct.map_π, biproduct.map_π, Linear.comp_smul]

/-- The module in degree zero carries scalars to scalars. -/
theorem singleFunctor_map_smul_id {R : Type*} [Ring R] {C : Type*} [Category C] [Abelian C]
    [Linear R C] [HasDerivedCategory C] (c : R) (M : C) :
    (singleFunctor C 0).map (c • 𝟙 M) = c • 𝟙 ((singleFunctor C 0).obj M) := by
  rw [Functor.map_smul, CategoryTheory.Functor.map_id]

/-- A square of presheaves over a map of sheaves of modules gives a square of the associated
sheaves over that map. -/
private theorem sheafification_counit_naturality {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {P P' : PresheafOfModules.{u} R.obj}
    {M M' : SheafOfModules.{u} R} {a : P ⟶ P'} {t : P ⟶ M.val} {t' : P' ⟶ M'.val} {m : M ⟶ M'}
    (h : a ≫ t' = t ≫ m.val) :
    (PresheafOfModules.sheafification (𝟙 R.obj)).map a ≫
        (PresheafOfModules.sheafification (𝟙 R.obj)).map t' ≫
          (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app M' =
      ((PresheafOfModules.sheafification (𝟙 R.obj)).map t ≫
        (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).counit.app M) ≫ m :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).homEquiv_naturality_right_square
    a t' t m h

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

instance (D : X.left.Opens) :
    (extendFromOpen D (differentialOperatorSheaf X)).Linear k where
  map_smul {M N} f c := SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V =>
    ModuleCat.hom_ext <| LinearMap.ext fun (s : M.val.obj (op (D ⊓ V.unop))) => by
      change constantOperator X (op (D ⊓ V.unop)) c • f.val.app (op (D ⊓ V.unop)) s =
        (differentialOperatorSheaf X).obj.map (homOfLE (inf_le_right : D ⊓ V.unop ≤ V.unop)).op
          (constantOperator X V c) • f.val.app (op (D ⊓ V.unop)) s
      rw [map_constantOperator]

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Componentwise shifts are linear when the extensions from the parts are. -/
theorem componentShift_map_smul {T : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)] {ι : Type*} {W : ι → Opens T}
    [CompactSpace T] [∀ i, (extendFromOpen (W i) R).Linear k]
    (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤) (d : ι → ℤ)
    {A B : DerivedCategory (SheafOfModules.{u} R)} (f : A ⟶ B) (c : k) :
    (componentShift R hdisj hcov d).map (c • f) = c • (componentShift R hdisj hcov d).map f := by
  have := finite_nonempty_of_cover hdisj hcov
  let S := fun i : {i // W i ≠ ⊥} => shiftedPart R (isClosed_of_cover hdisj hcov i.1) (d i.1)
  have hS : ∀ i, (S i).map (c • f) = c • (S i).map f := fun i => by
    have := preservesHomology_extendFromOpen R (isClosed_of_cover hdisj hcov i.1)
    have := (extendFromOpen (W i.1) R).preservesFiniteLimits_of_preservesHomology
    have := (extendFromOpen (W i.1) R).preservesFiniteColimits_of_preservesHomology
    simp [S, shiftedPart, Functor.map_smul]
    rfl
  change biproduct.map (fun i => (S i).map (c • f)) = c • biproduct.map fun i => (S i).map f
  rw [funext hS]
  exact biproduct_map_smul _ c

variable [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (differentialOperatorSheaf (Point.point k)))]

namespace Point

variable (p : X ⟶ point k)

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf (point k)))] in
/-- Evaluating a scalar multiple of a function gives the multiple of the value. -/
theorem transferEvalHom_scalar (c : k) :
    (transferBimodule p).tensor.map (c • 𝟙 (structureModule (point k))).val ≫ transferEvalHom p =
      transferEvalHom p ≫ (c • 𝟙 (structureModule X)).val := by
  refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext <| LinearMap.ext fun x => ?_
  refine DFunLike.congr_fun ((transferBimodule p).tensor_ext (M := (structureModule (point k)).val)
    (φ := (((transferBimodule p).tensor.map (c • 𝟙 (structureModule (point k))).val ≫
      transferEvalHom p).app U).hom.toAddMonoidHom)
    (ψ := ((transferEvalHom p ≫ (c • 𝟙 (structureModule X)).val).app U).hom.toAddMonoidHom)
    fun V t m => ?_) x
  change transferEval p U.unop ((transferBimodule p).tensorMapApp _ U.unop
      ((transferBimodule p).tmul V t m)) =
    (c • 𝟙 (structureModule X)).val.app U (transferEval p U.unop
      ((transferBimodule p).tmul (M := (structureModule (point k)).val) V t m))
  rw [RelativeBimodule.tensorMapApp_tmul, transferEval_tmul, transferEval_tmul]
  let t' : (functionSetting p).operators U.unop := t
  exact map_smul (t'.1 ⟨(V.1, U.unop), le_rfl, V.2⟩) c (show Γ((point k).left, V.1) from m)

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf (point k)))] in
/-- `D_{X→pt} ⊗ O_pt ≅ O_X` respects scalars. -/
theorem sheafTensorStructureIso_hom_scalar (c : k) :
    (transferBimodule p).sheafTensorOnSheaves.map (c • 𝟙 (structureModule (point k))) ≫
        (sheafTensorStructureIso p).hom =
      (sheafTensorStructureIso p).hom ≫ (c • 𝟙 (structureModule X)) := by
  exact sheafification_counit_naturality (transferEvalHom_scalar p c)

/-- The comparison of the inverse image of a module in degree zero with its tensor product is
natural. -/
private theorem derivedInverseImage_single_naturality (hT : (transferBimodule p).IsStalkFlat)
    {M M' : SheafOfModules (differentialOperatorSheaf (point k))} {φ : M ⟶ M'}
    {N N' : SheafOfModules (differentialOperatorSheaf X)}
    {e : (transferBimodule p).sheafTensorOnSheaves.obj M ≅ N}
    {e' : (transferBimodule p).sheafTensorOnSheaves.obj M' ≅ N'} {ψ : N ⟶ N'}
    (w : (transferBimodule p).sheafTensorOnSheaves.map φ ≫ e'.hom = e.hom ≫ ψ) :
    (derivedInverseImage p).map ((singleFunctor _ 0).map φ) ≫
        (hT.derivedTensorSingleIso (constantsHom (point k)) e').hom =
      (hT.derivedTensorSingleIso (constantsHom (point k)) e).hom ≫ (singleFunctor _ 0).map ψ :=
  hT.derivedTensorSingleIso_hom_naturality (constantsHom (point k)) w

/-- The comparison `Lp^* O_pt ≅ O_X` respects scalars. -/
theorem derivedInverseImageStructureIso_hom_scalar (c : k) :
    (derivedInverseImage p).map ((singleFunctor _ 0).map (c • 𝟙 (structureModule (point k)))) ≫
        (derivedInverseImageStructureIso p).hom =
      (derivedInverseImageStructureIso p).hom ≫
        (singleFunctor _ 0).map (c • 𝟙 (structureModule X)) :=
  derivedInverseImage_single_naturality p _ (sheafTensorStructureIso_hom_scalar p c)

/-- The derived inverse image of a scalar is that scalar. -/
theorem derivedInverseImage_map_smul_id (c : k) :
    (derivedInverseImage p).map (c • 𝟙 ((singleFunctor _ 0).obj (structureModule (point k)))) =
      c • 𝟙 ((derivedInverseImage p).obj
        ((singleFunctor _ 0).obj (structureModule (point k)))) := by
  have h := derivedInverseImageStructureIso_hom_scalar p c
  rw [singleFunctor_map_smul_id, singleFunctor_map_smul_id] at h
  refine (cancel_mono (derivedInverseImageStructureIso p).hom).1 (h.trans ?_)
  exact ((Linear.comp_smul _ _ _ _ c _).trans (congrArg (c • ·) (Category.comp_id _))).trans
    ((Linear.smul_comp _ _ _ c _ _).trans (congrArg (c • ·) (Category.id_comp _))).symm

/-- The extraordinary inverse image of a scalar is that scalar. -/
theorem shriekPullback_map_smul_id [Smooth X.hom] [QuasiCompact X.hom] [Smooth (point k).hom]
    (c : k) :
    (shriekPullback p).map (c • 𝟙 ((singleFunctor _ 0).obj (structureModule (point k)))) =
      c • 𝟙 ((shriekPullback p).obj ((singleFunctor _ 0).obj (structureModule (point k)))) := by
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  let F := componentShift (differentialOperatorSheaf X) (pairwise_disjoint_dimensionPairLocus p)
    (iSup_dimensionPairLocus p) fun q => (q.1 : ℤ) - q.2
  exact ((congrArg F.map (derivedInverseImage_map_smul_id p c)).trans
    (componentShift_map_smul _ _ _ _ c)).trans (congrArg (c • ·) (F.map_id _))

end Point

end ClassicalLanglands
