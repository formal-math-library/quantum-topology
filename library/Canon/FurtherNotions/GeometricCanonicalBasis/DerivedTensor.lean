import Canon.Algebra.Homology.DerivedCategory.Perfect
import Canon.Lemmas.GeometricCanonicalBasis.LocallyBijectiveTensor
import Canon.FurtherNotions.GeometricCanonicalBasis.AdicSheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
import Mathlib.CategoryTheory.Localization.Monoidal.Braided

/-!
# Derived tensor products of complexes with `ℓ`-adic coefficients

Sheaves of modules over a sheaf of commutative rings form a symmetric monoidal category, in which
the tensor product of two sheaves is the sheaf associated with the tensor product of the underlying
presheaves. We use it for the sheaves of `ℚ̄_ℓ`-modules on a scheme and define the derived tensor
product of two complexes of such sheaves.

## Main definitions

* `AdicSheaf.monoidalCategory`: the tensor product of sheaves of `ℚ̄_ℓ`-modules.
* `AdicComplex.IsTensorProduct K L M`: `M` is the derived tensor product of `K` and `L`.
-/

universe u v₁ u₁

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard isMonoidal_inverseImage_W_toPresheaf
  monoidalPreadditive_presheafOfModules

section Modules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Cᵒᵖ ⥤ CommRingCat.{u}}
  (hR : Presheaf.IsSheaf J (R ⋙ forget₂ CommRingCat RingCat))
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasSheafify J AddCommGrpCat.{u}]

/-- The sheaf of modules associated with a presheaf of modules over a sheaf of commutative rings. -/
noncomputable abbrev moduleSheafification :
    PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat) ⥤
      SheafOfModules.{u} (⟨_, hR⟩ : Sheaf J RingCat.{u}) :=
  PresheafOfModules.sheafification.{u} (𝟙 (⟨_, hR⟩ : Sheaf J RingCat.{u}).obj)

/-- The sheaf associated with the sheaf of rings, as a presheaf of modules, is that sheaf. -/
noncomputable def moduleSheafificationUnitIso :
    (moduleSheafification hR).obj (𝟙_ _) ≅ SheafOfModules.unit ⟨_, hR⟩ :=
  (asIso (PresheafOfModules.sheafificationAdjunction
    (𝟙 (⟨_, hR⟩ : Sheaf J RingCat.{u}).obj)).counit).app (SheafOfModules.unit ⟨_, hR⟩)

/-- The tensor product of sheaves of modules over a sheaf of commutative rings, as a monoidal
structure: the one for which sheafification is a monoidal functor on presheaves of modules. So the
tensor product of two sheaves `F` and `G` is the sheaf associated with the presheaf
`U ↦ F(U) ⊗ G(U)`. -/
@[instance_reducible]
noncomputable def sheafOfModulesMonoidalCategory :
    MonoidalCategory (SheafOfModules.{u} (⟨_, hR⟩ : Sheaf J RingCat.{u})) :=
  inferInstanceAs (MonoidalCategory (LocalizedMonoidal (moduleSheafification hR)
    (J.W.inverseImage (PresheafOfModules.toPresheaf.{u} (R ⋙ forget₂ CommRingCat RingCat)))
    (moduleSheafificationUnitIso hR)))

attribute [local instance] sheafOfModulesMonoidalCategory

/-- The tensor product of sheaves of modules is symmetric. -/
@[instance_reducible]
noncomputable def sheafOfModulesSymmetricCategory :
    SymmetricCategory (SheafOfModules.{u} (⟨_, hR⟩ : Sheaf J RingCat.{u})) :=
  inferInstanceAs (SymmetricCategory (LocalizedMonoidal (moduleSheafification hR)
    (J.W.inverseImage (PresheafOfModules.toPresheaf.{u} (R ⋙ forget₂ CommRingCat RingCat)))
    (moduleSheafificationUnitIso hR)))

/-- Passing from presheaves of modules to the associated sheaves is an additive functor. -/
theorem additive_moduleSheafification : (moduleSheafification hR).Additive :=
  (moduleSheafification hR).additive_of_preserves_binary_products

/-- A functor on sheaves of modules is additive if it is so on the sheaves associated with
presheaves. -/
theorem additive_of_sheafification_comp {E : Type*} [Category E] [Preadditive E]
    {S : Sheaf J RingCat.{u}} (G : SheafOfModules.{u} S ⥤ E)
    [(PresheafOfModules.sheafification.{u} (𝟙 S.obj) ⋙ G).Additive] : G.Additive :=
  Functor.additive_of_iso
    (F := (SheafOfModules.forget.{u} S ⋙ PresheafOfModules.restrictScalars (𝟙 S.obj)) ⋙
      PresheafOfModules.sheafification.{u} (𝟙 S.obj) ⋙ G)
    (Functor.isoWhiskerRight
      (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 S.obj)).counit) G)

/-- The tensor product of sheaves of modules is additive in both factors. -/
theorem monoidalPreadditive_sheafOfModules :
    MonoidalPreadditive (SheafOfModules.{u} (⟨_, hR⟩ : Sheaf J RingCat.{u})) := by
  have := additive_moduleSheafification hR
  let L := moduleSheafification hR
  let ε := moduleSheafificationUnitIso hR
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (⟨_, hR⟩ : Sheaf J RingCat.{u}).obj)
  have h₁ (Z : SheafOfModules.{u} (⟨_, hR⟩ : Sheaf J RingCat.{u})) : (tensorLeft Z).Additive := by
    have : (L ⋙ tensorLeft Z).Additive := Functor.additive_of_iso
      ((NatIso.ofComponents (fun X => Localization.Monoidal.μ L _ ε _ X)
        fun f => Localization.Monoidal.μ_natural_right _ _ _ _ f :
          L ⋙ tensorLeft (L.obj _) ≅ tensorLeft _ ⋙ L).symm ≪≫
        Functor.isoWhiskerLeft L ((curriedTensor _).mapIso ((asIso adj.counit).app Z)))
    exact additive_of_sheafification_comp _
  have h₂ (Z : SheafOfModules.{u} (⟨_, hR⟩ : Sheaf J RingCat.{u})) : (tensorRight Z).Additive := by
    have : (L ⋙ tensorRight Z).Additive := Functor.additive_of_iso
      ((NatIso.ofComponents (fun X => Localization.Monoidal.μ L _ ε X _)
        fun f => Localization.Monoidal.μ_natural_left _ _ _ f _ :
          L ⋙ tensorRight (L.obj _) ≅ tensorRight _ ⋙ L).symm ≪≫
        Functor.isoWhiskerLeft L ((curriedTensor _).flip.mapIso ((asIso adj.counit).app Z)))
    exact additive_of_sheafification_comp _
  exact
    { whiskerLeft_zero := fun {X _ _} => (tensorLeft X).map_zero _ _
      zero_whiskerRight := fun {X _ _} => (tensorRight X).map_zero _ _
      whiskerLeft_add := fun {X _ _} _ _ => (tensorLeft X).map_add
      add_whiskerRight := fun {X _ _} _ _ => (tensorRight X).map_add }

end Modules

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})

/-- The tensor product of sheaves of `ℚ̄_ℓ`-modules on a scheme, as a monoidal structure. -/
@[instance_reducible]
noncomputable def AdicSheaf.monoidalCategory : MonoidalCategory (AdicSheaf ℓ X) :=
  sheafOfModulesMonoidalCategory (coefficientSheaf ℓ X).property

attribute [local instance] AdicSheaf.monoidalCategory

/-- The tensor product of sheaves of `ℚ̄_ℓ`-modules is symmetric. -/
@[instance_reducible]
noncomputable def AdicSheaf.symmetricCategory : SymmetricCategory (AdicSheaf ℓ X) :=
  sheafOfModulesSymmetricCategory (coefficientSheaf ℓ X).property

/-- The tensor product of sheaves of `ℚ̄_ℓ`-modules is additive in both factors. -/
theorem AdicSheaf.monoidalPreadditive : MonoidalPreadditive (AdicSheaf ℓ X) :=
  monoidalPreadditive_sheafOfModules (coefficientSheaf ℓ X).property

attribute [local instance] AdicSheaf.monoidalPreadditive

variable {ℓ X}

/-- The complex `M` is the derived tensor product of the complexes `K` and `L`: in the derived
category, `K` and `L` are represented by K-flat complexes `P` and `Q`, and `M` by the complex
`P ⊗ Q`.

See more: Bhatt and Scholze, The pro-étale topology for schemes, 6.7 -/
def AdicComplex.IsTensorProduct (K L M : AdicComplex ℓ X) : Prop :=
  ∃ P Q : CochainComplex (AdicSheaf ℓ X) ℤ, P.IsKFlat ∧ Q.IsKFlat ∧
    Nonempty (DerivedCategory.Q.obj P ≅ K.obj) ∧ Nonempty (DerivedCategory.Q.obj Q ≅ L.obj) ∧
      Nonempty (DerivedCategory.Q.obj (HomologicalComplex.tensorObj P Q) ≅ M.obj)

end ComparisonTheorems.GeometricCanonicalBasis
