import Canon.CategoryTheory.Monoidal.Braided.Centered
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Monoidal.Discrete

universe w v u u₁ v₁

noncomputable section

namespace CategoryTheory.Pr.CenteredFreeWidening

open Limits MonoidalCategory MonoidalCategory.MonoidalLeftAction
  MonoidalCategory.MonoidalRightAction Functor.LaxMonoidal Functor.OplaxMonoidal Opposite

section ModuleCatPresentable

variable (k : Type u) [CommRing k]

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- `Hom(k, -) ≅ forget` on `ModuleCat k`, as `Type`-valued functors.


See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
def coyonedaUnitIso :
    coyoneda.obj (op (ModuleCat.of k k)) ≅ forget (ModuleCat.{u} k) :=
  NatIso.ofComponents
    (fun M => (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k M)).toEquiv.toIso)
    (by intros; rfl)

/-- `k` is finitely presentable in `ModuleCat k`.


See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
theorem isFinitelyPresentable_self : IsFinitelyPresentable.{u} (ModuleCat.of k k) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (coyonedaUnitIso k).symm⟩

/-- `{k}` is separating in `ModuleCat k`.


See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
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


See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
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


See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
theorem moduleCat_isLocallyFinitelyPresentable :
    IsCardinalLocallyPresentable (ModuleCat.{u} k) Cardinal.aleph0.{u} :=
  (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (ModuleCat.{u} k)
    Cardinal.aleph0.{u}).2
    ⟨ObjectProperty.singleton (ModuleCat.of k k), inferInstance,
      isStrongGenerator_singleton_self k,
      ObjectProperty.singleton_le_iff.2 (isFinitelyPresentable_self k)⟩

/-- `ModuleCat k` is locally presentable.


See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
instance moduleCat_isLocallyPresentable : IsLocallyPresentable.{u} (ModuleCat.{u} k) where
  exists_cardinal :=
    ⟨_, Cardinal.fact_isRegular_aleph0, moduleCat_isLocallyFinitelyPresentable k⟩

/-- `Vect_k = ModuleCat k` as an object of `Pr k`.


See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
abbrev vect : Pr.{u, u, u + 1} k := ⟨ModuleCat.{u} k⟩

/-- `Vect_k` with `⊗_k` is a tensor category in `Pr k`.


See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
instance vect_isTensorCategory : IsTensorCategory k (vect k) where
  isBilinearCocontinuous_tensor :=
    ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩,
      fun Y => ⟨inferInstance, inferInstance,
        preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)⟩⟩

end ModuleCatPresentable

section Regular

variable {k : Type w} [CommRing k] {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {C : Pr.{w, v, u} k} [MonoidalCategory C] [IsTensorCategory k C]

/-- The regular `C`-`C`-bimodule, with the associator as middle associativity.


See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
abbrev regularBimodule : BimoduleCategory C C C where
  isBilinearCocontinuous_leftAction := IsTensorCategory.isBilinearCocontinuous_tensor
  isBilinearCocontinuous_rightAction := IsTensorCategory.isBilinearCocontinuous_tensor
  middleAssoc := fun a m b => α_ a m b
  middleAssoc_naturality_left := by intros; simp
  middleAssoc_naturality_mid := by intros; simp
  middleAssoc_naturality_right := by intros; simp
  pentagon_left := by intros; simp
  pentagon_right := by intros; simp
  triangle_left := by intros; simp
  triangle_right := by intros; simp

attribute [local instance] regularBimodule

/-- The regular bimodule `C` is centred over any monoidal functor `F : X ⥤ Z(C)`, braided or
not, with centering the half-braidings `F x ⊗ c ≅ c ⊗ F x`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
def halfBraidingCentered (F : X ⥤ Center C) [F.Monoidal] : CenteredStructure F F C where
  η x c := (F.obj x).2.β c
  naturality_left f m := (F.map f).comm m
  naturality_right x _ _ g := (F.obj x).2.naturality g
  action_left x c m := (F.obj x).2.monoidal c m
  action_right x m d := (F.obj x).2.monoidal m d
  tensor x y c := by
    change ((F.obj (x ⊗ y)).2.β c).hom = (δ F x y).f ▷ c ≫
      (α_ (F.obj x).1 (F.obj y).1 c).hom ≫
      (F.obj x).1 ◁ ((F.obj y).2.β c).hom ≫
      (α_ (F.obj x).1 c (F.obj y).1).inv ≫
      ((F.obj x).2.β c).hom ▷ (F.obj y).1 ≫
      (α_ c (F.obj x).1 (F.obj y).1).hom ≫ c ◁ (μ F x y).f
    have h1 := (δ F x y).comm c
    have h2 : (δ F x y).f ≫ (μ F x y).f = 𝟙 _ := by
      rw [← Center.comp_f, Functor.Monoidal.δ_μ, Center.id_f]
    calc ((F.obj (x ⊗ y)).2.β c).hom
        = ((F.obj (x ⊗ y)).2.β c).hom ≫ c ◁ (δ F x y).f ≫ c ◁ (μ F x y).f := by
          rw [← whiskerLeft_comp, h2, whiskerLeft_id, Category.comp_id]
      _ = (δ F x y).f ▷ c ≫ ((F.obj x ⊗ F.obj y).2.β c).hom ≫ c ◁ (μ F x y).f := by
          rw [← reassoc_of% h1]
      _ = _ := by simp [Center.tensor_β]

end Regular

section Free

attribute [local instance] regularBimodule

/-- The plane `ℚ²` as an object of `Vect_ℚ`.


See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
abbrev plane : vect ℚ := ModuleCat.of ℚ (Fin 2 → ℚ)

/-- The monoidal functor from the free monoidal category on `Bool` to `Z(Vect_ℚ)` sending each
generator to `ℚ²` with its symmetric half-braiding (Mathlib's `FreeMonoidalCategory.project`).

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
abbrev freeCentral : FreeMonoidalCategory Bool ⥤ Center (vect ℚ) :=
  FreeMonoidalCategory.project (fun _ : Bool => (Center.ofBraided (vect ℚ)).obj plane)

/-- Witness: `Vect_ℚ`, as the regular bimodule, carries a centered structure indexed by the free
monoidal category on `Bool` through `freeCentral`: the declaration `CenteredStructure` (module
`BrTens`) at an index that is
no braided tensor category. Not degenerate: the centering at the generator `true` is the swap of
`ℚ²`
past `m` (`freeCentered_η_of`); at `m = ℚ²` it is not the identity (`freeCentered_η_ne_id`).

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
def freeCentered : CenteredStructure freeCentral freeCentral (vect ℚ) :=
  halfBraidingCentered freeCentral

/-- The centering of `freeCentered` at the generator `true` and an object `m` is the braiding
`ℚ² ⊗ m ≅ m ⊗ ℚ²` of `Vect_ℚ`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
theorem freeCentered_η_of (m : vect ℚ) :
    (freeCentered.η (FreeMonoidalCategory.of true) m).hom = (β_ plane m).hom :=
  rfl

/-- The plane `ℚ²` in `ModuleCat ℚ`.


See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
abbrev planeM : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin 2 → ℚ)

/-- The bilinear form `(x, y) ↦ x 1 · y 0` on the plane, as a linear map out of `ℚ² ⊗ ℚ²`; it
separates `e₀ ⊗ e₁` from `e₁ ⊗ e₀`.


See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
def planePairing : TensorProduct ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  TensorProduct.lift
    ((LinearMap.proj (1 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).smulRight (LinearMap.proj (0 : Fin 2)))

/-- The centering of `freeCentered` at the generator `true` and the plane is not the identity of
`ℚ² ⊗ ℚ²`: it swaps `e₀ ⊗ e₁` and `e₁ ⊗ e₀`, so the witness is not degenerate.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
theorem freeCentered_η_ne_id :
    (freeCentered.η (FreeMonoidalCategory.of true) plane).hom ≠ 𝟙 (planeM ⊗ planeM) := by
  intro h
  change (β_ planeM planeM).hom = 𝟙 (planeM ⊗ planeM) at h
  have h1 : planePairing ((β_ planeM planeM).hom.hom (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1)) =
      planePairing ((𝟙 (planeM ⊗ planeM) : planeM ⊗ planeM ⟶ planeM ⊗ planeM).hom
        (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1)) :=
    congrArg (fun f : planeM ⊗ planeM ⟶ planeM ⊗ planeM =>
      planePairing (f.hom (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1))) h
  have hb : (β_ planeM planeM).hom.hom (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1) =
      Pi.single 1 1 ⊗ₜ[ℚ] Pi.single 0 1 := rfl
  rw [hb] at h1
  simp [planePairing, ModuleCat.hom_id] at h1

/-- The source's hypothesis fails at the index of `freeCentered`: the free monoidal category on
`Bool` admits no braiding, since a braiding would give a morphism from `true ⊗ false` to
`false ⊗ true`, and projecting to the discrete category of the free monoid would give
`[true, false] = [false, true]`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 3.9,
p. 38.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
theorem not_nonempty_braided_free :
    ¬ Nonempty (BraidedCategory (FreeMonoidalCategory Bool)) := by
  rintro ⟨h⟩
  have e := Discrete.eq_of_hom
    ((FreeMonoidalCategory.project
      (fun b : Bool => (Discrete.mk (FreeMonoid.of b) : Discrete (FreeMonoid Bool)))).map
        (β_ (FreeMonoidalCategory.of true) (FreeMonoidalCategory.of false)).hom)
  change FreeMonoid.of true * FreeMonoid.of false =
    FreeMonoid.of false * FreeMonoid.of true at e
  have e' := congrArg FreeMonoid.toList e
  simp [FreeMonoid.toList_mul, FreeMonoid.toList_of] at e'

end Free

end CategoryTheory.Pr.CenteredFreeWidening
