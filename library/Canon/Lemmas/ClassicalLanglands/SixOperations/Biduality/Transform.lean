/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.DModule.Duality
import Canon.Lemmas.Algebra.Homology.DerivedCategory.RightDerivedKInjective
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.Evaluation
import Canon.Lemmas.ClassicalLanglands.SixOperations.Biduality.SwapTarget

/-!
# The biduality transformation

The exchange of the two actions on `D_X ⊗ ω⁻¹` extends to the K-injective resolution used by the
duality, uniquely up to homotopy, and evaluation then gives a natural transformation from the
identity to the square of the duality on the derived category.

## Main definitions

* `ClassicalLanglands.dualityResolutionSwap`: the exchange on the resolution.
* `ClassicalLanglands.biduality`: the transformation `𝟭 ⟶ D ∘ D`.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  LanglandsStatement

namespace CochainComplex

variable {C : Type*} [Category C] [Abelian C] {K L J : CochainComplex C ℤ} [J.IsKInjective]

open HomComplex in
/-- Maps into a K-injective complex extend along a quasi-isomorphism up to homotopy. -/
theorem exists_lift_of_quasiIso (f : K ⟶ L) [QuasiIso f] (g : K ⟶ J) :
    ∃ h : L ⟶ J, Nonempty (Homotopy (f ≫ h) g) := by
  obtain ⟨w, a, hw, e⟩ := exists_cocycle_of_quasiIso f (neg_add_cancel (1 : ℤ))
    (Cochain.ofHom g) (δ_ofHom g)
  refine ⟨Cocycle.homOf (Cocycle.mk w 1 rfl hw), ⟨(((Cochain.equivHomotopy _ _).symm
    ⟨a, ?_⟩).symm : Homotopy _ g)⟩⟩
  rw [Cochain.ofHom_comp, Cocycle.cochain_ofHom_homOf_eq_coe, ← e, add_comm]
  rfl

end CochainComplex

namespace CategoryTheory

/-- A contravariant functor computed through `F` has its square computed through the square of
`F`. -/
def squareIso {A B : Type*} [Category A] [Category B] (Q : A ⥤ B) (D : Bᵒᵖ ⥤ B) (F : Aᵒᵖ ⥤ A)
    (e : Q.op ⋙ D ≅ F ⋙ Q) : Q ⋙ D.rightOp ⋙ D ≅ (F.rightOp ⋙ F) ⋙ Q :=
  NatIso.ofComponents (fun K => D.mapIso (e.app (op K)).op.symm ≪≫ e.app (op (F.obj (op K))))
    fun {K L} f => by
      have h₁ := e.hom.naturality (F.map f.op).op
      have h₂ := congrArg Quiver.Hom.op (e.inv.naturality f.op)
      dsimp at h₁ h₂ ⊢
      simp only [Iso.op_inv, Iso.app_inv]
      rw [← Category.assoc, ← D.map_comp, ← h₂, D.map_comp, Category.assoc, Category.assoc]
      exact congrArg (D.map _ ≫ ·) h₁

end CategoryTheory

namespace ClassicalLanglands

section Semilinear

variable {T : TopCat.{u}} {E : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {τ : E ⟶ E}

/-- A semilinear map takes supported sections to supported sections. -/
theorem mem_supported_semilinear {M : SheafOfModules.{u} E}
    (f : M ⟶ (SheafOfModules.restrictScalars τ).obj M) (L : Opens T) {W : (Opens T)ᵒᵖ}
    (s : M.val.obj W) (hs : s ∈ (supportedInSubmodule M L).obj W) :
    (f.val.app W s : M.val.obj W) ∈ (supportedInSubmodule M L).obj W := fun x hx hxL => by
  obtain ⟨V, hV, hxV, hsV⟩ := hs x hx hxL
  exact ⟨V, hV, hxV, (restrictSection_app f hV s).trans
    ((congrArg (f.val.app (op V)) hsV).trans (map_zero _))⟩

/-- A semilinear endomorphism restricted to supported sections. -/
def supportedSemilinear {M : SheafOfModules.{u} E}
    (f : M ⟶ (SheafOfModules.restrictScalars τ).obj M) (L : Opens T) :
    sectionsSupportedIn M L ⟶
      (SheafOfModules.restrictScalars τ).obj (sectionsSupportedIn M L) :=
  ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun s : (supportedInSubmodule M L).obj W =>
          (⟨f.val.app W s.1, mem_supported_semilinear f L s.1 s.2⟩ :
            (supportedInSubmodule M L).obj W))
        fun s t => Subtype.ext ((f.val.app W).hom.map_add s.1 t.1))
      naturality := fun W W' g => AddCommGrpCat.hom_ext (AddMonoidHom.ext
        fun s => Subtype.ext (PresheafOfModules.naturality_apply f.val g s.1)) }
    fun W r s => Subtype.ext ((f.val.app W).hom.map_smul r s.1)⟩

/-- Restricting scalars twice along an involution changes nothing. -/
theorem involution_apply (hτ : τ ≫ τ = 𝟙 E) (U : (Opens T)ᵒᵖ) (r : E.obj.obj U) :
    τ.hom.app U (τ.hom.app U r) = r :=
  ConcreteCategory.congr_hom (congrArg (fun α : E ⟶ E => α.hom.app U) hτ) r

/-- The identity as a map into the module restricted twice along an involution. -/
def toRestrictTwice (hτ : τ ≫ τ = 𝟙 E) (M : SheafOfModules.{u} E) :
    M ⟶ (SheafOfModules.restrictScalars τ).obj ((SheafOfModules.restrictScalars τ).obj M) :=
  ⟨PresheafOfModules.homMk (𝟙 M.val.presheaf) fun U r m =>
    (congrArg (· • (show M.val.obj U from m)) (involution_apply hτ U r)).symm⟩

/-- The identity as a map out of the module restricted twice along an involution. -/
def fromRestrictTwice (hτ : τ ≫ τ = 𝟙 E) (M : SheafOfModules.{u} E) :
    (SheafOfModules.restrictScalars τ).obj ((SheafOfModules.restrictScalars τ).obj M) ⟶ M :=
  ⟨PresheafOfModules.homMk (𝟙 M.val.presheaf) fun U r m =>
    congrArg (· • (show M.val.obj U from m)) (involution_apply hτ U r)⟩

/-- Restriction of scalars along an involution is adjoint to itself. -/
def involutionAdjunction (hτ : τ ≫ τ = 𝟙 E) :
    SheafOfModules.restrictScalars.{u} τ ⊣ SheafOfModules.restrictScalars.{u} τ where
  unit := { app := toRestrictTwice hτ }
  counit := { app := fromRestrictTwice hτ }

theorem isKInjective_restrictScalars_involution (hτ : τ ≫ τ = 𝟙 E)
    (I : CochainComplex (SheafOfModules.{u} E) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective (((SheafOfModules.restrictScalars.{u} τ).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj I) := by
  have := (involutionAdjunction hτ).leftAdjoint_preservesColimits
  have := (involutionAdjunction hτ).rightAdjoint_preservesLimits
  exact (involutionAdjunction hτ).isKInjective_mapHomologicalComplex_obj I

end Semilinear

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- The exchange of the actions on `D_X ⊗ ω⁻¹[dim X]`. -/
def dualityComplexSwap : dualityComplex X ⟶
    ((SheafOfModules.restrictScalars (biOperatorSwap X)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (dualityComplex X) where
  f j := supportedSemilinear (dualityTargetSwap X) (dualityLocus X j)
  comm' i j _ := comp_zero.trans zero_comp.symm

/-- The exchange extends to the resolution. -/
theorem exists_dualityResolutionSwap :
    ∃ σ : dualityResolution X ⟶
        ((SheafOfModules.restrictScalars (biOperatorSwap X)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (dualityResolution X),
      Nonempty (Homotopy (dualityResolutionι X ≫ σ) (dualityComplexSwap X ≫
        ((SheafOfModules.restrictScalars (biOperatorSwap X)).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (dualityResolutionι X))) := by
  have := SheafOfModules.isGrothendieckAbelian (biOperatorSheaf X)
  have := isKInjective_restrictScalars_involution (biOperatorSwap_comp X) (dualityResolution X)
  exact CochainComplex.exists_lift_of_quasiIso _ _

/-- The exchange of the two actions on the resolution of `D_X ⊗ ω⁻¹[dim X]`. -/
def dualityResolutionSwap : dualityResolution X ⟶
    ((SheafOfModules.restrictScalars (biOperatorSwap X)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj (dualityResolution X) :=
  (exists_dualityResolutionSwap X).choose

/-- The exchange on the resolution restricts to the exchange on the bimodule up to homotopy. -/
def dualityResolutionSwapHomotopy :
    Homotopy (dualityResolutionι X ≫ dualityResolutionSwap X) (dualityComplexSwap X ≫
      ((SheafOfModules.restrictScalars (biOperatorSwap X)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (dualityResolutionι X)) :=
  (exists_dualityResolutionSwap X).choose_spec.some

/-- The evaluation of complexes of D-modules in the double complex of homomorphisms. -/
def dualityEvaluation :
    𝟭 (CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) ⟶
      (dualComplexFunctor X (dualityResolution X)).rightOp ⋙
        dualComplexFunctor X (dualityResolution X) :=
  SheafHomComplex.evaluationNatTrans (dualityResolution X) (dualityResolutionSwap X)
    (fun U => firstFactor_mul_secondFactor X U.unop) (firstFactor_biOperatorSwap X)
    (secondFactor_biOperatorSwap X)

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The square of the duality is computed by the double complex of homomorphisms. -/
def doubleDualityQIso : DerivedCategory.Q ⋙ (duality X).rightOp ⋙ duality X ≅
    ((dualComplexFunctor X (dualityResolution X)).rightOp ⋙
      dualComplexFunctor X (dualityResolution X)) ⋙ DerivedCategory.Q :=
  squareIso DerivedCategory.Q (duality X) (dualComplexFunctor X (dualityResolution X))
    (dualityQIso X)

instance : Localization.Lifting DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} (differentialOperatorSheaf X))
      (ComplexShape.up ℤ))
    (((dualComplexFunctor X (dualityResolution X)).rightOp ⋙
      dualComplexFunctor X (dualityResolution X)) ⋙ DerivedCategory.Q)
    ((duality X).rightOp ⋙ duality X) :=
  ⟨doubleDualityQIso X⟩

/-- **The biduality transformation** `𝟭 ⟶ D ∘ D` on the derived category of D-modules. -/
def biduality : 𝟭 (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) ⟶
    (duality X).rightOp ⋙ duality X :=
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u} (differentialOperatorSheaf X))
      (ComplexShape.up ℤ)) DerivedCategory.Q
    (((dualComplexFunctor X (dualityResolution X)).rightOp ⋙
      dualComplexFunctor X (dualityResolution X)) ⋙ DerivedCategory.Q) _ _
    (Functor.whiskerRight (dualityEvaluation X) DerivedCategory.Q)

/-- The biduality transformation of a complex is the evaluation. -/
theorem biduality_app_Q (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) :
    (biduality X).app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map ((dualityEvaluation X).app K) ≫ (doubleDualityQIso X).inv.app K := by
  refine (Localization.liftNatTrans_app _ _ _ _ _ _ _ K).trans ?_
  exact Category.id_comp _

end ClassicalLanglands

end
