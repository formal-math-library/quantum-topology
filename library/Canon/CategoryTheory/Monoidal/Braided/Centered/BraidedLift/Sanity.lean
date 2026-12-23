import Canon.CategoryTheory.Monoidal.Braided.Centered.BraidedLift
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.LinearAlgebra.Dimension.Constructions

universe w v u

noncomputable section

namespace BraidedCentralLiftSanity

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalCategory.MonoidalRightAction CategoryTheory.Pr Opposite
  Functor.LaxMonoidal Functor.OplaxMonoidal

section General

variable {k : Type w} [CommRing k] {A C : Pr.{w, v, u} k} [MonoidalCategory A]
  [BraidedCategory A] [IsTensorCategory k A] [MonoidalCategory C] [BraidedCategory C]
  [IsTensorCategory k C]

/-- The half-braiding of the lift of `F X` with `F Y` is the image of the braiding of `A`,
conjugated by the monoidal structure of `F`: the lift carries the braiding of `A` (fails if the
lift's half-braiding were not the braiding of `C`, or `F` only monoidal).
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Conventions (a)
after Definition-Proposition 3.2, pdf p. 35.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem ofBraided_halfBraiding_image (F : A ⥤ C) [F.Braided] [F.Additive] [F.Linear k]
    [PreservesColimitsOfSize.{v, v} F] (X Y : A) :
    μ F X Y ≫ F.map (β_ X Y).hom ≫ δ F Y X =
      (((CentralAlgebraStructure.ofBraided F).functor.obj X).2.β (F.obj Y)).hom := by
  rw [CentralAlgebraStructure.ofBraided_halfBraiding, Functor.map_braiding]
  simp

/-- The central functor of the lift is a braided functor `A ⥤ Z(C)` in Mathlib's sense.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories,
Definition-Proposition 3.2, pdf p. 34.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem ofBraided_functor_braided (F : A ⥤ C) [F.Braided] [F.Additive] [F.Linear k]
    [PreservesColimitsOfSize.{v, v} F] :
    Nonempty (CentralAlgebraStructure.ofBraided F).functor.Braided :=
  ⟨{ braided := fun a b => by
      rw [(CentralAlgebraStructure.ofBraided F).map_braiding, Functor.Monoidal.μ_δ_assoc] }⟩

/-- The right `A`-action `c ⊙ᵣ a = c ⊗ F a` on `centralModule C F`, named.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories,
Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
abbrev rightActionOf (F : A ⥤ Center C) [F.Monoidal] :
    MonoidalRightAction A (centralModule C F) :=
  inferInstance

/-- The left `A`-action `a ⊙ₗ c = F a ⊗ c` on `centralModule C F`, named.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories,
Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
abbrev leftActionOf (F : A ⥤ Center C) [F.Monoidal] :
    MonoidalLeftAction A (centralModule C F) :=
  inferInstance

end General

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

See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1, pdf p. 7.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
abbrev plane : vectRat := ModuleCat.of ℚ (Fin 2 → ℚ)

/-- `Vect_ℚ` as a `Vect_ℚ`-central algebra, lifted along the identity, a braided tensor functor
(the symmetric `Vect` over itself, as `Vect` is central over `Rep(G)`
through the fibre functor (the library's reading, unprinted)).

See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1, pdf p. 7.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
abbrev idLift : CentralAlgebraStructure vectRat vectRat :=
  CentralAlgebraStructure.ofBraided (𝟭 vectRat)

/-- The central functor of `idLift` is monoidal (restated at the concrete carrier).

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories,
Definition-Proposition 3.2, pdf p. 34.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
instance idLift_functor_monoidal : idLift.functor.Monoidal :=
  idLift.monoidal

/-- The printed sentence at `Vect_ℚ`: the half-braiding of the lift of `ℚ²` with `ℚ²` is the
switch of factors, `v ⊗ w ↦ w ⊗ v`.
See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1, pdf p. 7.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem idLift_halfBraiding_tmul (v w : Fin 2 → ℚ) :
    ((idLift.functor.obj plane).2.β plane).hom.hom (v ⊗ₜ[ℚ] w) = w ⊗ₜ[ℚ] v := by
  rw [CentralAlgebraStructure.ofBraided_halfBraiding]
  exact ModuleCat.MonoidalCategory.braiding_hom_apply (M := plane) (N := plane) v w

/-- The bilinear form `(v, w) ↦ v₀ w₁` on `ℚ² ⊗ ℚ²`, used to tell tensors apart.

See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1, pdf p. 7.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
def firstSecond : TensorProduct ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.proj 0) (LinearMap.proj 1))

/-- `firstSecond` is `1` at `e₀ ⊗ e₁` and `0` at `e₁ ⊗ e₀`.
See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1, pdf p. 7.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem firstSecond_values :
    firstSecond ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) = 1 ∧
      firstSecond ((Pi.single 1 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 0 1 : Fin 2 → ℚ)) = 0 := by
  simp [firstSecond]

/-- Non-example: the half-braiding of the lift of `ℚ²` with `ℚ²` is not the identity of
`ℚ² ⊗ ℚ²` (a lift with the trivial half-braiding, a plausible mis-reading, fails this): it moves
`e₀ ⊗ e₁`.
See more: Ganev–Jordan–Safronov, The quantum Frobenius for character varieties and multiplicative
quiver varieties, §1, pdf p. 7.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem idLift_halfBraiding_ne_id :
    ((idLift.functor.obj plane).2.β plane).hom.hom
        ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)) ≠
      (Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ) := by
  rw [idLift_halfBraiding_tmul]
  intro h
  have h' := congrArg firstSecond h
  rw [firstSecond_values.1, firstSecond_values.2] at h'
  exact zero_ne_one h'

/-- The module category induced by the lift: `Vect_ℚ` through `idLift`.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories,
Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
abbrev liftModule : Pr.{0, 0, 1} ℚ := centralModule vectRat idLift.functor

/-- The right `Vect_ℚ`-action on `liftModule`, restated at the concrete carrier.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories,
Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
instance liftModule_rightAction : MonoidalRightAction vectRat liftModule :=
  rightActionOf idLift.functor

/-- The left `Vect_ℚ`-action on `liftModule`, restated at the concrete carrier.

See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories,
Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
instance liftModule_leftAction : MonoidalLeftAction vectRat liftModule :=
  leftActionOf idLift.functor

/-- `Vect_ℚ` through the lift is a right `Vect_ℚ`-module category in `Pr ℚ`, by the module alone.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.22,
pdf p. 25; Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem liftModule_isRightModuleCategory : IsRightModuleCategory ℚ vectRat liftModule :=
  CentralAlgebraStructure.ofBraided_isRightModuleCategory (𝟭 vectRat)

/-- `Vect_ℚ` through the lift is a left `Vect_ℚ`-module category in `Pr ℚ`, by the module alone.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories, Definition 2.22,
pdf p. 25; Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem liftModule_isLeftModuleCategory : IsLeftModuleCategory ℚ vectRat liftModule :=
  CentralAlgebraStructure.ofBraided_isLeftModuleCategory (𝟭 vectRat)

/-- In the module induced by the lift, `ℚ² ⊙ᵣ ℚ²` is `ℚ² ⊗ ℚ²`, of dimension four (a lift through
a zero or a constant functor would give dimension zero or two).
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories,
Definition-Proposition 3.6, pdf p. 37.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
theorem finrank_plane_liftAction :
    Module.finrank ℚ
      (ModuleCat.carrier (show ModuleCat ℚ from (plane : liftModule) ⊙ᵣ (plane : vectRat))) =
      4 := by
  change Module.finrank ℚ (TensorProduct ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)) = 4
  rw [Module.finrank_tensorProduct]
  simp

/-- The type of tensor structures on `Vect_ℚ ⊠_{Vect_ℚ} Vect_ℚ`, both factors central through
lifts of braided functors (the shape of `Vect ⊗_{Rep(G)} Rep_q(G)`), formed with the binders of
`Pr.BalancedTensorStructure` supplied by the module.
See more: Brochier–Jordan–Snyder, On dualizability of braided tensor categories,
Definition-Proposition 3.6, pdf p. 37; Ganev–Jordan–Safronov, The quantum Frobenius for character
varieties and multiplicative quiver varieties, Theorem 3.2, pdf p. 18.
Catalogue: qt-not-relative-deligne-tensor-product-of-module-categories. -/
abbrev liftBalancedTensor : Type _ :=
  haveI := CentralAlgebraStructure.ofBraided_isRightModuleCategory (𝟭 vectRat)
  haveI := CentralAlgebraStructure.ofBraided_isLeftModuleCategory (𝟭 vectRat)
  BalancedTensorStructure idLift.functor idLift.functor

end Rat

end BraidedCentralLiftSanity
