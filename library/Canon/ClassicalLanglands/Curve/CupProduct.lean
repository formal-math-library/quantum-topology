import Canon.AlgebraicGeometry.Curve.ThetaCharacteristic
import Canon.ClassicalLanglands.CoherentCohomology
import Canon.Lemmas.ClassicalLanglands.FlasqueModules
import Canon.Lemmas.ClassicalLanglands.RightDerivedDegreeZero

/-!
# Cup products with classes of degree zero

For a scheme `X` over `Spec A` and sheaves of modules `E`, `F` on it, a class `a` in `H⁰(X, E)`
is a global section `s` of `E`, and `t ↦ s ⊗ t` is a morphism `F ⟶ E ⊗ F`. The cup product with
`a` is the map it induces on cohomology; likewise for a class of degree zero on the other side.
These are all the cup products that occur on a curve, where one of two complementary degrees is
zero.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.cohomologyZeroIso`: `Γ(X, F) ≅ H⁰(X, F)`, naturally in `F`.
* `AlgebraicGeometry.Scheme.Modules.cupLeft`, `AlgebraicGeometry.Scheme.Modules.cupRight`: the
  cup products `H⁰(X, E) × Hⁱ(X, F) → Hⁱ(X, E ⊗ F)` and
  `Hⁱ(X, F) × H⁰(X, E) → Hⁱ(X, F ⊗ E)`.
-/

universe w w' u

open CategoryTheory Limits Opposite TensorProduct

noncomputable section

namespace PresheafOfModules

variable {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ CommRingCat.{u}}

/-- The morphism `N ⟶ M ⊗ N`, `t ↦ s ⊗ t`, of a compatible family `s` of sections of `M`. -/
def sectionTensor {M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)} (s : M.sections)
    (N : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)) :
    N ⟶ MonoidalCategory.tensorObj M N where
  app U := ModuleCat.ofHom
    (Y := (MonoidalCategory.tensorObj M N).obj U)
    (TensorProduct.mk (R.obj U) (M.obj U) (N.obj U) (s.val U))
  naturality {U V} i := by
    ext t
    refine Eq.trans ?_ (Monoidal.tensorObj_map_tmul i (s.val U) t).symm
    exact congrArg (fun m : M.obj V => m ⊗ₜ[R.obj V] (N.map i t : N.obj V))
      (PresheafOfModules.sections_property s i).symm

/-- The morphism `N ⟶ N ⊗ M`, `t ↦ t ⊗ s`, of a compatible family `s` of sections of `M`. -/
def tensorSection (N : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat))
    {M : PresheafOfModules.{u} (R ⋙ forget₂ _ RingCat)} (s : M.sections) :
    N ⟶ MonoidalCategory.tensorObj N M where
  app U := ModuleCat.ofHom
    (Y := (MonoidalCategory.tensorObj N M).obj U)
    ((TensorProduct.mk (R.obj U) (N.obj U) (M.obj U)).flip (s.val U))
  naturality {U V} i := by
    ext t
    refine Eq.trans ?_ (Monoidal.tensorObj_map_tmul i t (s.val U)).symm
    exact congrArg (fun m : M.obj V => (N.map i t : N.obj V) ⊗ₜ[R.obj V] m)
      (PresheafOfModules.sections_property s i).symm

end PresheafOfModules

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- A global section, as the compatible family of its restrictions. -/
def globalSection {E : X.Modules} (s : Γ(E, ⊤)) : E.val.sections :=
  PresheafOfModules.sectionsMk (fun _ => E.presheaf.map (homOfLE le_top).op s)
    (fun _ _ i => by
      change (E.presheaf.map (homOfLE le_top).op ≫ E.presheaf.map i) s = _
      rw [← Functor.map_comp]
      rfl)

/-- The canonical map from the presheaf tensor product to the tensor product of sheaves. -/
def toTensorObj (E F : X.Modules) :
    MonoidalCategory.tensorObj
      (C := _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ _ _)) E.val F.val ⟶
    (tensorObj E F).val :=
  (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app _

/-- The morphism `F ⟶ E ⊗ F`, `t ↦ s ⊗ t`, of a global section `s` of `E`. -/
def sectionTensor {E : X.Modules} (s : Γ(E, ⊤)) (F : X.Modules) : F ⟶ tensorObj E F :=
  ⟨PresheafOfModules.sectionTensor (R := X.presheaf) (globalSection s) F.val ≫ toTensorObj E F⟩

/-- The morphism `F ⟶ F ⊗ E`, `t ↦ t ⊗ s`, of a global section `s` of `E`. -/
def tensorSection (F : X.Modules) {E : X.Modules} (s : Γ(E, ⊤)) : F ⟶ tensorObj F E :=
  ⟨PresheafOfModules.tensorSection (R := X.presheaf) F.val (globalSection s) ≫ toTensorObj F E⟩

variable {A : CommRingCat.{u}} (f : X ⟶ Spec A)
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- The natural map `Γ(X, F) ⟶ H⁰(X, F)`. -/
def sectionsToCohomology : sectionsFunctor f ⟶ cohomologyFunctor f 0 :=
  (Functor.rightUnitor _).inv ≫ Functor.whiskerLeft (sectionsFunctor f)
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).inv ≫
    Functor.whiskerRight (sectionsFunctor f).toRightDerivedPlusSingle
      (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) 0)

instance isIso_sectionsToCohomology : IsIso (sectionsToCohomology f) := by
  have (F : X.Modules) : IsIso ((sectionsToCohomology f).app F) := by
    have := (sectionsFunctor f).isIso_homology_map_toRightDerivedPlusSingle F
    change IsIso (_ ≫ (_ ≫ (DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) 0).map
      ((sectionsFunctor f).toRightDerivedPlusSingle.app F)))
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso'
      (inferInstanceAs (IsIso ((DerivedCategory.singleFunctorCompHomologyFunctorIso
        (ModuleCat.{u} A) 0).inv.app ((sectionsFunctor f).obj F)))) this)
  exact NatIso.isIso_of_isIso_app _

/-- The natural isomorphism `Γ(X, F) ≅ H⁰(X, F)`. -/
def cohomologyZeroIso : sectionsFunctor f ≅ cohomologyFunctor f 0 :=
  asIso (sectionsToCohomology f)

/-- The isomorphism `Γ(X, E) ≅ H⁰(X, E)` at one module. -/
def cohomologyZeroEquiv (E : X.Modules) : (sectionsFunctor f).obj E ≃ₗ[A] cohomologyModule f E 0 :=
  ((cohomologyZeroIso f).app E).toLinearEquiv

/-- The global section of `E` corresponding to a class in `H⁰(X, E)`. -/
def zeroClassSection {E : X.Modules} (a : cohomologyModule f E 0) : Γ(E, ⊤) :=
  (cohomologyZeroEquiv f E).symm a

/-- The cup product `Hⁱ(X, F) → Hⁱ(X, E ⊗ F)`, `b ↦ a ∪ b`, with a class `a ∈ H⁰(X, E)`: the
map on cohomology induced by `t ↦ s ⊗ t`, where `s` is the global section of `E` with class `a`.

Original citation: Godement, Topologie algébrique et théorie des faisceaux.
See more: standard notion (Stacks Project, Tag 0FKU and Tag 0FP2; Bauer, Characteristic classes in topology,
geometry, and algebra)
Convention: only the cup products with one factor of degree zero are defined. -/
def cupLeft {E : X.Modules} (a : cohomologyModule f E 0) (F : X.Modules) (i : ℤ) :
    cohomologyModule f F i →ₗ[A] cohomologyModule f (tensorObj E F) i :=
  ((cohomologyFunctor f i).map (sectionTensor (zeroClassSection f a) F)).hom

/-- The cup product `Hⁱ(X, F) → Hⁱ(X, F ⊗ E)`, `b ↦ b ∪ a`, with a class `a ∈ H⁰(X, E)`: the
map on cohomology induced by `t ↦ t ⊗ s`, where `s` is the global section of `E` with class `a`.

Original citation: Godement, Topologie algébrique et théorie des faisceaux.
See more: standard notion (Stacks Project, Tag 0FKU and Tag 0FP2; Bauer, Characteristic classes in topology,
geometry, and algebra)
Convention: only the cup products with one factor of degree zero are defined; in such degrees no sign occurs. -/
def cupRight {E : X.Modules} (F : X.Modules) (a : cohomologyModule f E 0) (i : ℤ) :
    cohomologyModule f F i →ₗ[A] cohomologyModule f (tensorObj F E) i :=
  ((cohomologyFunctor f i).map (tensorSection F (zeroClassSection f a))).hom

end AlgebraicGeometry.Scheme.Modules

end
