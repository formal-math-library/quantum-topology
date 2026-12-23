import Canon.CategoryTheory.Monoidal.Braided.Centered.ModuleCategory
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.LinearAlgebra.Dimension.Constructions

universe w v u

noncomputable section

namespace CentralModulePrSanity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalCategory.MonoidalLeftAction
  CategoryTheory.MonoidalCategory.MonoidalRightAction CategoryTheory.Pr Opposite

section Regular

variable {k : Type w} [CommRing k] {A : Pr.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  [IsTensorCategory k A]

/-- The regular `A`-algebra: `A` is `A`-central through `Center.ofBraided`, the braiding of `A`
serving as half-braiding.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Example 3.4,
pdf p. 35.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
def regularCentralAlgebra : CentralAlgebraStructure A A where
  functor := Center.ofBraided A
  map_braiding a b := by
    ext
    change (β_ a b).hom = 𝟙 _ ≫ (β_ a b).hom ≫ 𝟙 _
    simp
  additive := inferInstanceAs (𝟭 A).Additive
  linear := inferInstanceAs ((𝟭 A).Linear k)
  preservesColimits := inferInstanceAs (PreservesColimitsOfSize.{v, v} (𝟭 A))

/-- The regular `A`-algebra `A` is a right `A`-module category in `Pr k` through its central
functor, by the module `Centered.ModuleCategory` alone (no binder asks it).
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Example 3.4,
pdf p. 35; Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem regular_isRightModuleCategory :
    IsRightModuleCategory k A (centralModule A (regularCentralAlgebra (A := A)).functor) :=
  (regularCentralAlgebra (A := A)).isRightModuleCategory

/-- The regular `A`-algebra `A` is a left `A`-module category in `Pr k` through its central functor.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Example 3.4,
pdf p. 35; Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem regular_isLeftModuleCategory :
    IsLeftModuleCategory k A (centralModule A (regularCentralAlgebra (A := A)).functor) :=
  (regularCentralAlgebra (A := A)).isLeftModuleCategory

end Regular

section Actions

variable {k : Type w} [CommRing k] {A C : Pr.{w, v, u} k} [MonoidalCategory A]
  [IsTensorCategory k A] [MonoidalCategory C] [IsTensorCategory k C]

/-- The right `A`-action `c ⊙ᵣ a = c ⊗ F a` on `centralModule C F`, named.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories,
Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
abbrev rightActionOfCentral (F : A ⥤ Center C) [F.Monoidal] :
    MonoidalRightAction A (centralModule C F) :=
  inferInstance

end Actions

section Balanced

variable {k : Type w} [CommRing k] {A C D : Pr.{w, v, u} k} [MonoidalCategory A]
  [BraidedCategory A] [IsTensorCategory k A] [MonoidalCategory C] [IsTensorCategory k C]
  [MonoidalCategory D] [IsTensorCategory k D]

/-- For any two `A`-central algebras `C`, `D`, the type of tensor structures on the balanced tensor
product `C ⊠_A D` is formed with the module-category binders supplied by the module
`Centered.ModuleCategory`: the composition of 1-morphisms of `BrTens` asks for no hypothesis
beyond the central structures.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories,
Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
abbrev balancedTensorStructureOf (σC : CentralAlgebraStructure A C)
    (σD : CentralAlgebraStructure A D) : Type _ :=
  haveI := σC.isRightModuleCategory
  haveI := σD.isLeftModuleCategory
  BalancedTensorStructure σC.functor σD.functor

/-- In a central module, acting by any `a` on an initial object gives an initial object: the left
action is cocontinuous in the module variable (a property of a module category in `Pr k` that a
bare `MonoidalLeftAction` does not have).
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.22,
pdf p. 25; Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem isInitial_leftAction (σ : CentralAlgebraStructure A C) (a : A)
    {m : centralModule C σ.functor} (hm : IsInitial m) : Nonempty (IsInitial (a ⊙ₗ m)) := by
  obtain ⟨⟨hl, _⟩⟩ := σ.isLeftModuleCategory
  obtain ⟨_, _, _⟩ := hl a
  exact ⟨hm.isInitialObj ((MonoidalLeftAction.curriedAction A (centralModule C σ.functor)).obj a)⟩

/-- In a central module, acting on any `m` by an initial object of `A` gives an initial object: the
right action is cocontinuous in the variable of `A` (it passes through `A → C`, a 1-morphism of
`Pr k`, and `m ⊗ -`).
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.22,
pdf p. 25; Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem isInitial_rightAction (σ : CentralAlgebraStructure A C) (m : centralModule C σ.functor)
    {a : A} (ha : IsInitial a) : Nonempty (IsInitial (m ⊙ᵣ a)) := by
  obtain ⟨⟨hl, _⟩⟩ := σ.isRightModuleCategory
  obtain ⟨_, _, _⟩ := hl m
  exact ⟨ha.isInitialObj
    ((MonoidalRightAction.curriedAction A (centralModule C σ.functor)).flip.obj m)⟩

end Balanced

section ModuleCatPresentable

variable (k : Type u) [CommRing k]

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- `Hom(k, -) ≅ forget` on `ModuleCat k`, as `Type`-valued functors.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
def coyonedaUnitIso :
    coyoneda.obj (op (ModuleCat.of k k)) ≅ forget (ModuleCat.{u} k) :=
  NatIso.ofComponents
    (fun M => (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k M)).toEquiv.toIso)
    (by intros; rfl)

/-- `k` is finitely presentable in `ModuleCat k`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem isFinitelyPresentable_self : IsFinitelyPresentable.{u} (ModuleCat.of k k) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (coyonedaUnitIso k).symm⟩

/-- `{k}` is separating in `ModuleCat k`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem isSeparating_singleton_self :
    (ObjectProperty.singleton (ModuleCat.of k k)).IsSeparating := by
  intro X Y f g hfg
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have h1 : f.hom (LinearMap.toSpanSingleton k X x 1) =
      g.hom (LinearMap.toSpanSingleton k X x 1) :=
    congrArg (fun h : ModuleCat.of k k ⟶ Y => h.hom 1)
      (hfg _ ((ObjectProperty.singleton_iff _ _).2 rfl)
        (ModuleCat.ofHom (LinearMap.toSpanSingleton k X x)))
  rwa [LinearMap.toSpanSingleton_apply_one] at h1

/-- `k` is a strong generator of `ModuleCat k`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem isStrongGenerator_singleton_self :
    (ObjectProperty.singleton (ModuleCat.of k k)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨isSeparating_singleton_self k, fun X Y i _ hi => ?_⟩
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(ModuleCat.mono_iff_injective i).1 inferInstance, fun y => ?_⟩
  obtain ⟨f, hf⟩ := hi _ ((ObjectProperty.singleton_iff _ _).2 rfl)
    (ModuleCat.ofHom (LinearMap.toSpanSingleton k Y y))
  refine ⟨f.hom 1, ?_⟩
  show i.hom (f.hom 1) = y
  exact (congrArg (fun g : ModuleCat.of k k ⟶ Y => g.hom 1) hf).trans
    (LinearMap.toSpanSingleton_apply_one k Y y)

/-- `ModuleCat k` is locally finitely presentable.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem moduleCat_isLocallyFinitelyPresentable :
    IsCardinalLocallyPresentable (ModuleCat.{u} k) Cardinal.aleph0.{u} :=
  (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (ModuleCat.{u} k)
    Cardinal.aleph0.{u}).2
    ⟨ObjectProperty.singleton (ModuleCat.of k k), inferInstance,
      isStrongGenerator_singleton_self k,
      ObjectProperty.singleton_le_iff.2 (isFinitelyPresentable_self k)⟩

/-- `ModuleCat k` is locally presentable, so `Vect_k` is an object of `Pr k`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
instance moduleCat_isLocallyPresentable : IsLocallyPresentable.{u} (ModuleCat.{u} k) where
  exists_cardinal :=
    ⟨_, Cardinal.fact_isRegular_aleph0, moduleCat_isLocallyFinitelyPresentable k⟩

/-- `Vect_k = ModuleCat k` as an object of `Pr k`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
abbrev vect : Pr.{u, u, u + 1} k := ⟨ModuleCat.{u} k⟩

/-- `Vect_k` with `⊗_k` is a tensor category in `Pr k`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
instance vect_isTensorCategory : IsTensorCategory k (vect k) where
  isBilinearCocontinuous_tensor :=
    ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩,
      fun Y => ⟨inferInstance, inferInstance,
        preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)⟩⟩

end ModuleCatPresentable

section Rat

/-- `Vect_ℚ` as an object of `Pr ℚ`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.7,
pdf p. 21.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
abbrev vectRat : Pr.{0, 0, 1} ℚ := vect ℚ

/-- The plane `ℚ²` in `Vect_ℚ`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Example 3.4,
pdf p. 35.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
abbrev plane : vectRat := ModuleCat.of ℚ (Fin 2 → ℚ)

/-- The central functor of the regular `Vect_ℚ`-algebra is monoidal (restated at `Vect_ℚ`).

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Example 3.4,
pdf p. 35.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
instance regularVectRat_functor_monoidal :
    (regularCentralAlgebra (A := vectRat)).functor.Monoidal :=
  (regularCentralAlgebra (A := vectRat)).monoidal

/-- The regular `Vect_ℚ`-module: `Vect_ℚ` through its central functor `Center.ofBraided`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Example 3.4,
pdf p. 35.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
abbrev ratModule : Pr.{0, 0, 1} ℚ :=
  centralModule vectRat (regularCentralAlgebra (A := vectRat)).functor

/-- The right `Vect_ℚ`-action on `ratModule`, restated at the concrete carrier.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories,
Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
instance ratModule_rightAction : MonoidalRightAction vectRat ratModule :=
  rightActionOfCentral (regularCentralAlgebra (A := vectRat)).functor

/-- `Vect_ℚ`, regular `Vect_ℚ`-algebra, is a right `Vect_ℚ`-module category in `Pr ℚ` through
`Center.ofBraided`, by the theorem of the module `Centered.ModuleCategory` (not by unfolding
to the tensor product).
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Example 3.4,
pdf p. 35.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem vectRat_isRightModuleCategory : IsRightModuleCategory ℚ vectRat ratModule :=
  regular_isRightModuleCategory

/-- In the regular `Vect_ℚ`-module, `ℚ² ⊙ᵣ ℚ²` is `ℚ² ⊗ ℚ²`, of dimension four: the action is the
tensor product through the central functor (a module structure through a zero or a constant
functor would give dimension zero or two).
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories,
Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem finrank_plane_rightAction :
    Module.finrank ℚ
      (ModuleCat.carrier (show ModuleCat ℚ from (plane : ratModule) ⊙ᵣ (plane : vectRat))) =
      4 := by
  change Module.finrank ℚ (TensorProduct ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)) = 4
  rw [Module.finrank_tensorProduct]
  simp

end Rat

end CentralModulePrSanity
