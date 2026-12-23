/-
Cup products with classes of degree zero are determined by naturality.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.FrameTensor

/-!
# Cup products with classes of degree zero are unique

Cup products `H⁰(X, E) × Hⁱ(X, F) → Hⁱ(X, E ⊗ F)` are natural in `E`, and the class of the function
`1` acts as the identity. Every class of degree zero is the image of the class of `1` under a map
from the structure sheaf, so these two properties determine the products; likewise on the other
side.

## Main results

* `AlgebraicGeometry.Scheme.Modules.eq_cupLeft_iff`
* `AlgebraicGeometry.Scheme.Modules.eq_cupRight_iff`
-/

universe w w' u

open CategoryTheory Opposite
open ClassicalLanglands.CurveBridge (tensorMap_app_tmul)

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {E E' : X.Modules}

/-- A map from the structure sheaf with a given value at the function `1`. -/
theorem exists_hom_one_eq (s : Γ(E, ⊤)) :
    ∃ φ : structureModule X ⟶ E, φ.app ⊤ (1 : Γ(X, ⊤)) = s := by
  refine ⟨(SheafOfModules.unitHomEquiv E).symm (globalSection s), ?_⟩
  refine (congrArg (fun t : E.sections => t.val (op ⊤))
    ((SheafOfModules.unitHomEquiv E).apply_symm_apply (globalSection s))).trans ?_
  exact ConcreteCategory.congr_hom (E.presheaf.map_id (op ⊤)) s

/-- The product with the image of a section. -/
theorem sectionTensor_map (φ : E ⟶ E') (s : Γ(E, ⊤)) (F : X.Modules) :
    sectionTensor (φ.app ⊤ s) F = sectionTensor s F ≫ tensorMap φ (𝟙 F) := by
  refine hom_ext _ _ fun U => ?_
  ext t
  refine Eq.trans ?_ (tensorMap_app_tmul φ (𝟙 F) (sectionRes E le_top s) t).symm
  exact congrArg (tmul · t)
    (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE le_top).op) s).symm

/-- The product with the function `1` is the canonical map. -/
theorem sectionTensor_one (F : X.Modules) :
    sectionTensor (E := structureModule X) (1 : Γ(X, ⊤)) F = (tensorUnitIso F).inv := by
  refine hom_ext _ _ fun U => ?_
  ext t
  exact congrArg (tmul (M := structureModule X) · t) (map_one (resRing le_top))

/-- The product with the image of a section, on the right. -/
theorem tensorSection_map (F : X.Modules) (φ : E ⟶ E') (s : Γ(E, ⊤)) :
    tensorSection F (φ.app ⊤ s) = tensorSection F s ≫ tensorMap (𝟙 F) φ := by
  refine hom_ext _ _ fun U => ?_
  ext t
  refine Eq.trans ?_ (tensorMap_app_tmul (𝟙 F) φ t (sectionRes E le_top s)).symm
  exact congrArg (tmul t)
    (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE le_top).op) s).symm

/-- The product with the function `1` on the right is the canonical map. -/
theorem tensorSection_one (F : X.Modules) :
    tensorSection F (E := structureModule X) (1 : Γ(X, ⊤)) =
      (tensorUnitIso F).inv ≫ (tensorSwap _ F).hom := by
  refine hom_ext _ _ fun U => ?_
  ext t
  refine Eq.trans ?_ (tensorSwapHom_tmul (M := structureModule X) (1 : Γ(X, U)) t).symm
  exact congrArg (tmul (N := structureModule X) t) (map_one (resRing le_top))

variable {A : CommRingCat.{u}} (f : X ⟶ Spec A)
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- The map on cohomology of a map of sheaves. -/
def cohomologyMap (i : ℤ) (φ : E ⟶ E') : cohomologyModule f E i →ₗ[A] cohomologyModule f E' i :=
  ((cohomologyFunctor f i).map φ).hom

theorem cohomologyMap_comp (i : ℤ) {E'' : X.Modules} (φ : E ⟶ E') (ψ : E' ⟶ E'')
    (a : cohomologyModule f E i) :
    cohomologyMap f i (φ ≫ ψ) a = cohomologyMap f i ψ (cohomologyMap f i φ a) :=
  ConcreteCategory.congr_hom ((cohomologyFunctor f i).map_comp φ ψ) a

/-- A class of degree zero moves along a map as its section does. -/
theorem zeroClassSection_map (φ : E ⟶ E') (a : cohomologyModule f E 0) :
    zeroClassSection f (cohomologyMap f 0 φ a) = φ.app ⊤ (zeroClassSection f a) :=
  (LinearEquiv.symm_apply_eq _).2 ((congrArg (cohomologyMap f 0 φ)
    ((cohomologyZeroEquiv f E).apply_symm_apply a).symm).trans
      (ConcreteCategory.congr_hom ((cohomologyZeroIso f).hom.naturality φ) _).symm)

/-- The class of degree zero of the function `1`. -/
def oneClass : cohomologyModule f (structureModule X) 0 :=
  cohomologyZeroEquiv f (structureModule X) (1 : Γ(X, ⊤))

theorem zeroClassSection_oneClass : zeroClassSection f (oneClass f) = (1 : Γ(X, ⊤)) :=
  (cohomologyZeroEquiv f (structureModule X)).symm_apply_apply _

/-- Every class of degree zero is the image of the class of `1`. -/
theorem exists_map_oneClass_eq (a : cohomologyModule f E 0) :
    ∃ φ : structureModule X ⟶ E, cohomologyMap f 0 φ (oneClass f) = a := by
  obtain ⟨φ, hφ⟩ := exists_hom_one_eq (zeroClassSection f a)
  refine ⟨φ, (cohomologyZeroEquiv f E).symm.injective ((zeroClassSection_map f φ _).trans ?_)⟩
  exact (congrArg (φ.app ⊤) (zeroClassSection_oneClass f)).trans hφ

/-- **Uniqueness of the cup product.** The products with classes of degree zero on the left are the
only ones that are natural in the sheaf of these classes and for which the class of `1` acts as the
identity. -/
theorem eq_cupLeft_iff (F : X.Modules) (i : ℤ)
    (c : ∀ E : X.Modules, cohomologyModule f E 0 → cohomologyModule f F i →
      cohomologyModule f (tensorObj E F) i) :
    (∀ E a b, c E a b = cupLeft f a F i b) ↔
      (∀ (E E' : X.Modules) (φ : E ⟶ E') a b, c E' (cohomologyMap f 0 φ a) b =
        cohomologyMap f i (tensorMap φ (𝟙 F)) (c E a b)) ∧
      ∀ b, c _ (oneClass f) b = cohomologyMap f i (tensorUnitIso F).inv b := by
  have h₁ : ∀ (E E' : X.Modules) (φ : E ⟶ E') a b, cupLeft f (cohomologyMap f 0 φ a) F i b =
      cohomologyMap f i (tensorMap φ (𝟙 F)) (cupLeft f a F i b) := fun E E' φ a b =>
    (congrArg (fun s => cohomologyMap f i (sectionTensor s F) b) (zeroClassSection_map f φ a)).trans
      ((congrArg (fun ψ => cohomologyMap f i ψ b) (sectionTensor_map φ _ F)).trans
        (cohomologyMap_comp f i _ _ b))
  have h₂ : ∀ b, cupLeft f (oneClass f) F i b =
      cohomologyMap f i (tensorUnitIso F).inv b := fun b =>
    (congrArg (fun s => cohomologyMap f i (sectionTensor (E := structureModule X) s F) b)
      (zeroClassSection_oneClass f)).trans
        (congrArg (fun φ => cohomologyMap f i φ b) (sectionTensor_one F))
  refine ⟨fun h => ⟨fun E E' φ a b => ?_, fun b => ?_⟩, fun ⟨h, h'⟩ E a b => ?_⟩
  · rw [h, h, h₁]
  · rw [h, h₂]
  · obtain ⟨φ, rfl⟩ := exists_map_oneClass_eq f a
    rw [h, h', h₁, h₂]

/-- **Uniqueness of the cup product**, for classes of degree zero on the right. -/
theorem eq_cupRight_iff (F : X.Modules) (i : ℤ)
    (c : ∀ E : X.Modules, cohomologyModule f F i → cohomologyModule f E 0 →
      cohomologyModule f (tensorObj F E) i) :
    (∀ E a b, c E b a = cupRight f F a i b) ↔
      (∀ (E E' : X.Modules) (φ : E ⟶ E') a b, c E' b (cohomologyMap f 0 φ a) =
        cohomologyMap f i (tensorMap (𝟙 F) φ) (c E b a)) ∧
      ∀ b, c _ b (oneClass f) =
        cohomologyMap f i ((tensorUnitIso F).inv ≫ (tensorSwap _ F).hom) b := by
  have h₁ : ∀ (E E' : X.Modules) (φ : E ⟶ E') a b, cupRight f F (cohomologyMap f 0 φ a) i b =
      cohomologyMap f i (tensorMap (𝟙 F) φ) (cupRight f F a i b) := fun E E' φ a b =>
    (congrArg (fun s => cohomologyMap f i (tensorSection F s) b) (zeroClassSection_map f φ a)).trans
      ((congrArg (fun ψ => cohomologyMap f i ψ b) (tensorSection_map F φ _)).trans
        (cohomologyMap_comp f i _ _ b))
  have h₂ : ∀ b, cupRight f F (oneClass f) i b =
      cohomologyMap f i ((tensorUnitIso F).inv ≫ (tensorSwap _ F).hom) b := fun b =>
    (congrArg (fun s => cohomologyMap f i (tensorSection F (E := structureModule X) s) b)
      (zeroClassSection_oneClass f)).trans
        (congrArg (fun φ => cohomologyMap f i φ b) (tensorSection_one F))
  refine ⟨fun h => ⟨fun E E' φ a b => ?_, fun b => ?_⟩, fun ⟨h, h'⟩ E a b => ?_⟩
  · rw [h, h, h₁]
  · rw [h, h₂]
  · obtain ⟨φ, rfl⟩ := exists_map_oneClass_eq f a
    rw [h, h', h₁, h₂]

end AlgebraicGeometry.Scheme.Modules

end
