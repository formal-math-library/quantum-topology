import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Associativity
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Derived
import Canon.Lemmas.ClassicalLanglands.SixOperations.IsoOnBounded

/-!
# The associativity transformation on derived categories

The associativity map of complexes gives a natural transformation between the composite of two
derived tensor products and the derived tensor product with the composite bimodule. It is
invertible on bounded objects with cohomology in a class of modules `M` for which `T` is acyclic
on the terms of `T' ⊗^L M`.

## Main results

* `ClassicalLanglands.RelativeBimodule.derivedAssociator`
* `ClassicalLanglands.RelativeBimodule.isIso_derivedAssociator_app_of_boundedHomologyIn`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe w₁ w₂ w₃ u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y Z : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y} {g : Y ⟶ Z}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {Q : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}
  (α : constRing Y k ⟶ R.obj) (β : constRing Z k ⟶ Q.obj)
  (T : RelativeBimodule f S.obj R.obj) (T' : RelativeBimodule g R.obj Q.obj)
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} Q)] [HasDerivedCategory.{w₂} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} S)]

/-- On complexes, the composite of the derived products is the composite of `tensorComplex`. -/
def derivedTensorCompFactors :
    DerivedCategory.Q ⋙ derivedTensor β T' ⋙ derivedTensor α T ≅
      (tensorComplex β T' ⋙ tensorComplex α T) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (derivedTensorFactors β T') _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (derivedTensorFactors α T) ≪≫
    (Functor.associator _ _ _).symm

instance : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} Q) (ComplexShape.up ℤ))
    ((tensorComplex β T' ⋙ tensorComplex α T) ⋙ DerivedCategory.Q)
    (derivedTensor β T' ⋙ derivedTensor α T) :=
  ⟨derivedTensorCompFactors α β T T'⟩

instance : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} Q) (ComplexShape.up ℤ))
    (tensorComplex β (T.comp T') ⋙ DerivedCategory.Q) (derivedTensor β (T.comp T')) :=
  ⟨derivedTensorFactors β (T.comp T')⟩

/-- The natural map `T ⊗^L (T' ⊗^L -) ⟶ (T ⊗ T') ⊗^L -` of derived categories. -/
def derivedAssociator :
    derivedTensor β T' ⋙ derivedTensor α T ⟶ derivedTensor β (T.comp T') :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} Q) (ComplexShape.up ℤ))
    ((tensorComplex β T' ⋙ tensorComplex α T) ⋙ DerivedCategory.Q)
    (tensorComplex β (T.comp T') ⋙ DerivedCategory.Q) _ _
    (Functor.whiskerRight (tensorComplexAssociator α β T T') DerivedCategory.Q)

/-- A transformation of derived functors lifted from a quasi-isomorphism is invertible. -/
theorem isIso_liftNatTrans_whiskerRight_app {C D : Type*} [Category C] [Category D] {A : Type*}
    [Category A] [Abelian A] [HasDerivedCategory.{w₁} A] (L : C ⥤ D) (W : MorphismProperty C)
    [L.IsLocalization W] {Φ Ψ : C ⥤ CochainComplex A ℤ} (τ : Φ ⟶ Ψ)
    (F₁ F₂ : D ⥤ DerivedCategory A) [Localization.Lifting L W (Φ ⋙ DerivedCategory.Q) F₁]
    [Localization.Lifting L W (Ψ ⋙ DerivedCategory.Q) F₂] (X : C) (h : QuasiIso (τ.app X)) :
    IsIso ((Localization.liftNatTrans L W (Φ ⋙ DerivedCategory.Q) (Ψ ⋙ DerivedCategory.Q) F₁ F₂
      (Functor.whiskerRight τ DerivedCategory.Q)).app (L.obj X)) := by
  rw [Localization.liftNatTrans_app, Functor.whiskerRight_app]
  infer_instance

/-- The associativity transformation is invertible at an object where it is a quasi-isomorphism of
complexes. -/
theorem isIso_derivedAssociator_app (K : CochainComplex (SheafOfModules.{u} Q) ℤ)
    (h : QuasiIso ((tensorComplexAssociator α β T T').app K)) :
    IsIso ((derivedAssociator α β T T').app (DerivedCategory.Q.obj K)) :=
  (congrArg (fun τ => IsIso (NatTrans.app τ (DerivedCategory.Q.obj K)))
      (derivedAssociator.eq_1 α β T T')).mpr <|
    isIso_liftNatTrans_whiskerRight_app DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{u} Q) (ComplexShape.up ℤ))
      (tensorComplexAssociator α β T T') _ _ K h

/-- The terms of `T' ⊗^L M` for a module `M` in degree `n` vanish above `n`. -/
theorem isZero_tensorComplex_single_X (n : ℤ) (M : SheafOfModules.{u} Q) (p : ℤ) (hp : n < p) :
    IsZero (((tensorComplex β T').obj ((HomologicalComplex.single _ _ n).obj M)).X p) := by
  rw [IsZero.iff_id_eq_zero]
  refine total.hom_ext _ fun i j hij => IsZero.eq_of_src ?_ _ _
  change i + j = p at hij
  by_cases hi : i = n
  · exact DerivedTensor.isZero_extendedResolution β T' j (by omega) _
  · exact (HomologicalComplex.eval _ _ j).map_isZero ((tensorResolution β T').map_isZero
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) n M i hi))

/-- A transformation invertible at the image of every single complex is invertible at every single
object. -/
theorem isIso_app_singleFunctor {A : Type*} [Category A] [Abelian A] [HasDerivedCategory.{w₁} A]
    {E : Type*} [Category E] {F F' : DerivedCategory A ⥤ E} (τ : F ⟶ F') (n : ℤ) (M : A)
    (h : IsIso (τ.app (DerivedCategory.Q.obj ((HomologicalComplex.single A _ n).obj M)))) :
    IsIso (τ.app ((DerivedCategory.singleFunctor A n).obj M)) :=
  (NatTrans.isIso_app_iff_of_iso τ ((DerivedCategory.singleFunctorIsoCompQ A n).app M)).2 h

/-- The associativity transformation is invertible at a module in one degree when `T` is acyclic
on the terms of its product with `T'`. -/
theorem isIso_derivedAssociator_app_single (n : ℤ) (M : SheafOfModules.{u} Q)
    (h : ∀ p, QuasiIso ((tensorResolutionAugmentation α T).app
        (((tensorComplex β T').obj ((HomologicalComplex.single _ _ n).obj M)).X p))) :
    IsIso ((derivedAssociator α β T T').app
      (DerivedCategory.Q.obj ((HomologicalComplex.single _ _ n).obj M))) :=
  isIso_derivedAssociator_app α β T T' ((HomologicalComplex.single _ _ n).obj M)
    (quasiIso_tensorComplexAssociator_app α β T T' ((HomologicalComplex.single _ _ n).obj M)
      (isZero_tensorComplex_single_X β T' n M) h)

/-- **Associativity of derived tensor products** on bounded objects with cohomology in a class
`P`, when `T` is acyclic on the terms of `T' ⊗^L M` for all `M` in `P`. -/
theorem isIso_derivedAssociator_app_of_boundedHomologyIn
    (P : ObjectProperty (SheafOfModules.{u} Q)) [P.IsClosedUnderIsomorphisms]
    (h : ∀ (n : ℤ) (M : SheafOfModules.{u} Q), P M → ∀ p,
      QuasiIso ((tensorResolutionAugmentation α T).app
        (((tensorComplex β T').obj ((HomologicalComplex.single _ _ n).obj M)).X p)))
    (K : DerivedCategory (SheafOfModules.{u} Q))
    (hK : DerivedCategory.boundedHomologyIn P K) :
    IsIso ((derivedAssociator α β T T').app K) :=
  DerivedCategory.isIso_app_of_boundedHomologyIn _ P (fun n M hM =>
    isIso_app_singleFunctor (derivedAssociator α β T T') n M
      (isIso_derivedAssociator_app_single α β T T' n M (h n M hM))) K hK

end ClassicalLanglands.RelativeBimodule
