import Canon.CategoryTheory.Monoidal.Braided.Centered
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Presentable.StrongGenerator

universe w v u u₁ v₁

namespace CategoryTheory.CenteredSanity

open Limits MonoidalCategory MonoidalCategory.MonoidalLeftAction Functor.LaxMonoidal
  MonoidalCategory.MonoidalRightAction Functor.OplaxMonoidal Functor.LaxLeftLinear
  Functor.OplaxLeftLinear Pr

section Central

variable {k : Type w} [CommRing k] {A C : Pr.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  [IsTensorCategory k A] [MonoidalCategory C] [IsTensorCategory k C]

/-- The half-braiding of `F a` with `F b` is the image of the braiding `β_{a,b}` of `A`, conjugated
by the monoidal structure (fails if the central functor is only monoidal).
Catalogue: qt-def-central-algebra-over-a-braided-tensor-category-a-algebra. -/
theorem centralAlgebraStructure_halfBraiding (σ : CentralAlgebraStructure A C) (a b : A) :
    ((σ.functor.obj a).2.β (σ.functor.obj b).1).hom =
      (μ σ.functor a b).f ≫ (σ.functor.map (β_ a b).hom).f ≫ (δ σ.functor b a).f := by
  have h : (β_ (σ.functor.obj a) (σ.functor.obj b)).hom =
      μ σ.functor a b ≫ σ.functor.map (β_ a b).hom ≫ δ σ.functor b a := by
    rw [σ.map_braiding]
    simp
  exact congrArg Center.Hom.f h

/-- Degenerate case: the central functor sends a zero object of `A` to a zero object of `C` (fails
if `A → Z(C) → C` is not required to be a 1-morphism of `Pr k`).
Catalogue: qt-def-central-algebra-over-a-braided-tensor-category-a-algebra. -/
theorem centralAlgebraStructure_isZero (σ : CentralAlgebraStructure A C) {a : A} (ha : IsZero a) :
    IsZero (σ.functor.obj a).1 :=
  Functor.map_isZero (σ.functor ⋙ Center.forget C) ha

/-- The regular `A`-algebra: `A` is `A`-central through `Center.ofBraided`, the braiding serving as
half-braiding (fails under a definition demanding more than a braided tensor functor to `Z(C)`).
Catalogue: qt-def-central-algebra-over-a-braided-tensor-category-a-algebra. -/
theorem exists_centralAlgebraStructure_self :
    ∃ σ : CentralAlgebraStructure A A, σ.functor = Center.ofBraided A :=
  ⟨{ functor := Center.ofBraided A
     map_braiding := fun a b => by
       ext
       change (β_ a b).hom = 𝟙 _ ≫ (β_ a b).hom ≫ 𝟙 _
       simp
     additive := inferInstanceAs (𝟭 A).Additive
     linear := inferInstanceAs ((𝟭 A).Linear k)
     preservesColimits := inferInstanceAs (PreservesColimitsOfSize.{v, v} (𝟭 A)) }, rfl⟩

/-- Agreement with Mathlib's `Functor.Braided`, first direction: the central functor of an
`A`-central structure is a braided functor `A ⥤ Z(C)` (fails if it is only monoidal).
Catalogue: qt-def-central-algebra-over-a-braided-tensor-category-a-algebra. -/
theorem centralAlgebraStructure_nonempty_braided (σ : CentralAlgebraStructure A C) :
    Nonempty σ.functor.Braided :=
  ⟨{ braided := fun a b => by
      rw [σ.map_braiding, Functor.Monoidal.μ_δ_assoc] }⟩

/-- Agreement with Mathlib's `Functor.Braided`, second direction: a braided functor `A ⥤ Z(C)`
whose composite with `Z(C) → C` is a 1-morphism of `Pr k` is an `A`-central structure (fails if
the definition asks for more than a braided tensor functor into the centre).
Catalogue: qt-def-central-algebra-over-a-braided-tensor-category-a-algebra. -/
theorem exists_centralAlgebraStructure_of_braided (F : A ⥤ Center C) [F.Braided]
    [(F ⋙ Center.forget C).Additive] [(F ⋙ Center.forget C).Linear k]
    [PreservesColimitsOfSize.{v, v} (F ⋙ Center.forget C)] :
    ∃ σ : CentralAlgebraStructure A C, σ.functor = F :=
  ⟨{ functor := F, map_braiding := fun a b => F.map_braiding a b }, rfl⟩

end Central

section Balanced

variable {k : Type w} [CommRing k] {A C D : Pr.{w, v, u} k} [MonoidalCategory A]
  [IsTensorCategory k A] [MonoidalCategory C] [MonoidalCategory D]
  {FC : A ⥤ Center C} [FC.Monoidal] {FD : A ⥤ Center D} [FD.Monoidal]

omit [IsTensorCategory k A] in
/-- The right `A`-action on `centralModule C F_C` is `c ⊙ a = c ⊗ F_C a`, with `F_C a` on the
right (fails if the sides of the induced right action are swapped).
Catalogue: qt-def-tensor-structure-on-the-balanced-tensor-product-c-a-d-of-cen. -/
theorem centralModule_right_actionObj (c : centralModule C FC) (a : A) :
    MonoidalRightActionStruct.actionObj c a = (show C from c) ⊗ (FC.obj a).1 :=
  rfl

omit [IsTensorCategory k A] in
/-- The left `A`-action on `centralModule D F_D` is `a ⊙ d = F_D a ⊗ d`, with `F_D a` on the
left (fails if the sides of the induced left action are swapped).
Catalogue: qt-def-tensor-structure-on-the-balanced-tensor-product-c-a-d-of-cen. -/
theorem centralModule_left_actionObj (a : A) (d : centralModule D FD) :
    MonoidalLeftActionStruct.actionObj a d = (FD.obj a).1 ⊗ (show D from d) :=
  rfl

variable [IsRightModuleCategory k A (centralModule C FC)]
  [IsLeftModuleCategory k A (centralModule D FD)]

/-- Two tensor structures on the same relative tensor product `C ⊠_A D` agree on tensor products
of `ι`-images up to isomorphism: `ι(c₁, d₁) ⊗ ι(c₂, d₂) ≅ ι(c₁ ⊗ c₂, d₁ ⊗ d₂)` in each (fails
if `ι` is not required to be monoidal, when the tensor structure is arbitrary on `C ⊠_A D`).
Catalogue: qt-def-tensor-structure-on-the-balanced-tensor-product-c-a-d-of-cen. -/
theorem balancedTensor_tensorObj_iso_of_tensor_eq (P Q : BalancedTensorStructure FC FD)
    (h : P.tensor = Q.tensor) (c₁ c₂ : centralModule C FC) (d₁ d₂ : centralModule D FD) :
    Nonempty ((P.tensor.ι.functor.obj c₁).obj d₁ ⊗ (P.tensor.ι.functor.obj c₂).obj d₂ ≅
      cast (congrArg (fun T : RelativeDeligneKellyTensor A (centralModule C FC)
        (centralModule D FD) => (T.pt : Type u)) h.symm)
        ((Q.tensor.ι.functor.obj c₁).obj d₁ ⊗ (Q.tensor.ι.functor.obj c₂).obj d₂)) := by
  cases P with | @mk T mP _ iP _ _ => ?_
  cases Q with | @mk T' mQ _ iQ _ _ => ?_
  rename_i h
  cases h
  exact ⟨@Functor.Monoidal.μIso _ _ _ _ _ mP _ iP (c₁, d₁) (c₂, d₂) ≪≫
    (@Functor.Monoidal.μIso _ _ _ _ _ mQ _ iQ (c₁, d₁) (c₂, d₂)).symm⟩

/-- The unit of `C ⊠_A D` is `ι(𝟙, 𝟙)` (fails if `ι` is not required to be monoidal).
Catalogue: qt-def-tensor-structure-on-the-balanced-tensor-product-c-a-d-of-cen. -/
theorem balancedTensor_unit (P : BalancedTensorStructure FC FD) :
    Nonempty (𝟙_ P.tensor.pt ≅ (P.tensor.ι.functor.obj (𝟙_ (centralModule C FC))).obj
      (𝟙_ (centralModule D FD))) :=
  ⟨Functor.Monoidal.εIso (Functor.uncurry.obj P.tensor.ι.functor)⟩

/-- The balancing `ι(c₁ ⊗ F_C a, d₁) ≅ ι(c₁, F_D a ⊗ d₁)`, tensored with `ι(c₂, d₂)`, is the
balancing of `ι` at `(c₁ ⊗ c₂, a, d₁ ⊗ d₂)` conjugated by `μ_ι` and the half-braiding of `F_C a`
with `c₂` (fails if `μ_ι` is not required to carry the balancings of `T̃` to that of `ι`).
Catalogue: qt-def-tensor-structure-on-the-balanced-tensor-product-c-a-d-of-cen. -/
theorem balancedTensor_balancing_left (P : BalancedTensorStructure FC FD)
    (c₁ : centralModule C FC) (a : A) (d₁ : centralModule D FD) (c₂ : centralModule C FC)
    (d₂ : centralModule D FD) :
    (P.tensor.ι.balancing c₁ a d₁).hom ▷ (P.tensor.ι.functor.obj c₂).obj d₂ =
      (μ (Functor.uncurry.obj P.tensor.ι.functor) (c₁ ⊙ᵣ a, d₁) (c₂, d₂) ≫
        (P.tensor.ι.functor.map ((α_ c₁ (FC.obj a).1 c₂).hom ≫ c₁ ◁ ((FC.obj a).2.β c₂).hom ≫
          (α_ c₁ c₂ (FC.obj a).1).inv)).app (d₁ ⊗ d₂) ≫
        (P.tensor.ι.balancing (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
          (P.tensor.ι.functor.obj (c₁ ⊗ c₂)).map (α_ (FD.obj a).1 d₁ d₂).inv) ≫
            δ (Functor.uncurry.obj P.tensor.ι.functor) (c₁, a ⊙ₗ d₁) (c₂, d₂) :=
  (Iso.eq_comp_inv (Functor.Monoidal.μIso (Functor.uncurry.obj P.tensor.ι.functor)
    (c₁, a ⊙ₗ d₁) (c₂, d₂))).mpr (P.μ_balancing_left c₁ a d₁ c₂ d₂)

end Balanced

section Shuffle

variable (A' : Type u₁) [Category.{v₁} A'] [MonoidalCategory A'] [BraidedCategory A']

/-- Degenerate case, one factor: the iterated tensor functor is evaluation at `0` and its
shuffle `μ` is the identity (fails if the recursion starts from the unit object).
Catalogue: qt-con-shuffle-braiding-making-the-iterated-tensor-functor-a-tensor. -/
theorem iteratedTensor_zero (a b : Fin 1 → A') :
    (iteratedTensor A' 0).obj a = a 0 ∧ μ (iteratedTensor A' 0) a b = 𝟙 _ :=
  ⟨rfl, rfl⟩

/-- Two factors: the shuffle is Mathlib's `tensorμ`, braiding `a₁` past `b₀` (fails for the
reversed braiding).
Catalogue: qt-con-shuffle-braiding-making-the-iterated-tensor-functor-a-tensor. -/
theorem iteratedTensor_μ_one (a b : Fin 2 → A') :
    μ (iteratedTensor A' 1) a b = tensorμ (a 0) (a 1) (b 0) (b 1) := by
  have h : μ (iteratedTensor A' 1) a b = μ (Functor.prod' (Pi.eval (fun _ => A') 0)
      (Functor.pi' fun i : Fin 1 => Pi.eval (fun _ => A') i.succ) ⋙
        (𝟭 A').prod (iteratedTensor A' 0) ⋙ tensor A') a b := rfl
  have h₀ (x y : Fin 1 → A') : μ (iteratedTensor A' 0) x y = 𝟙 _ := rfl
  have h₀' {x y : Fin 1 → A'} (f : x ⟶ y) : (iteratedTensor A' 0).map f = f 0 := rfl
  rw [h]
  simp [h₀, h₀']
  change tensorμ (a 0) (a 1) (b 0) (b 1) ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
  simp

/-- Three factors: formula (3.1), first `a₁ ⊗ a₂` is braided past `b₀`, then `a₂` past `b₁`
(fails for the reversed braiding or a shuffle that starts from the other end).
Catalogue: qt-con-shuffle-braiding-making-the-iterated-tensor-functor-a-tensor. -/
theorem iteratedTensor_μ_two (a b : Fin 3 → A') :
    μ (iteratedTensor A' 2) a b = tensorμ (a 0) (a 1 ⊗ a 2) (b 0) (b 1 ⊗ b 2) ≫
      (a 0 ⊗ b 0) ◁ tensorμ (a 1) (a 2) (b 1) (b 2) := by
  have h : μ (iteratedTensor A' 2) a b = μ (Functor.prod' (Pi.eval (fun _ => A') 0)
      (Functor.pi' fun i : Fin 2 => Pi.eval (fun _ => A') i.succ) ⋙
        (𝟭 A').prod (iteratedTensor A' 1) ⋙ tensor A') a b := rfl
  have h₁' {x y : Fin 2 → A'} (f : x ⟶ y) : (iteratedTensor A' 1).map f = f 0 ⊗ₘ f 1 := rfl
  rw [h]
  simp [iteratedTensor_μ_one, h₁']
  change tensorμ (a 0) (a 1 ⊗ a 2) (b 0) (b 1 ⊗ b 2) ≫
    (𝟙 _ ⊗ₘ tensorμ (a 1) (a 2) (b 1) (b 2)) ≫ (𝟙 _ ⊗ₘ 𝟙 _ ⊗ₘ 𝟙 _) = _
  simp

end Shuffle

section CenteredAgreement

variable {k : Type w} [CommRing k] {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {C D : Pr.{w, v, u} k} [MonoidalCategory C] [IsTensorCategory k C] [MonoidalCategory D]
  [IsTensorCategory k D] {F : X ⥤ Center C} [F.Monoidal] {G : X ⥤ Center D} [G.Monoidal]
  {M : Pr.{w, v, u} k} [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [BimoduleCategory C D M]

/-- Agreement of `Pr.CenteredStructure` with Brochier–Jordan–Snyder, Definition 3.9 (index
`X = A`): a family of isomorphisms `η_{a,m} : F_C(a) ⊗ m ≅ m ⊗ F_D(a)` underlies a centered
structure exactly when it is natural in `a` and in `m` and satisfies the three coherence
conditions: (1) compatibility with the `C`-action through the central structure of `C`,
(2) compatibility with the `D`-action through that of `D`, (3) `η_{a⊗b,m}` is `η_{b,m}` followed
by `η_{a,m}` (bimodule associators written out).
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
theorem centeredStructure_agreement
    (η : ∀ (x : X) (m : M), (F.obj x).1 ⊙ₗ m ≅ m ⊙ᵣ (G.obj x).1) :
    (∃ S : CenteredStructure F G M, S.η = η) ↔
      ((∀ {x x' : X} (f : x ⟶ x') (m : M),
          (F.map f).f ⊵ₗ m ≫ (η x' m).hom = (η x m).hom ≫ m ⊴ᵣ (G.map f).f) ∧
        (∀ (x : X) {m m' : M} (g : m ⟶ m'),
          (F.obj x).1 ⊴ₗ g ≫ (η x m').hom = (η x m).hom ≫ g ⊵ᵣ (G.obj x).1) ∧
        (∀ (x : X) (c : C) (m : M),
          (η x (c ⊙ₗ m)).hom = (αₗ _ c m).inv ≫ ((F.obj x).2.β c).hom ⊵ₗ m ≫
            (αₗ c _ m).hom ≫ c ⊴ₗ (η x m).hom ≫ (BimoduleAction.middleAssoc c m _).inv) ∧
        (∀ (x : X) (m : M) (d : D),
          (η x (m ⊙ᵣ d)).hom = (BimoduleAction.middleAssoc _ m d).inv ≫ (η x m).hom ⊵ᵣ d ≫
            (αᵣ m _ d).inv ≫ m ⊴ᵣ ((G.obj x).2.β d).hom ≫ (αᵣ m d _).hom) ∧
        (∀ (x y : X) (m : M),
          (η (x ⊗ y) m).hom = (δ F x y).f ⊵ₗ m ≫ (αₗ (F.obj x).1 (F.obj y).1 m).hom ≫
            (F.obj x).1 ⊴ₗ (η y m).hom ≫ (BimoduleAction.middleAssoc _ m _).inv ≫
            (η x m).hom ⊵ᵣ (G.obj y).1 ≫ (αᵣ m (G.obj x).1 (G.obj y).1).inv ≫
            m ⊴ᵣ (μ G x y).f)) := by
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨S.naturality_left, S.naturality_right, S.action_left, S.action_right, S.tensor⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨⟨η, h₁, h₂, h₃, h₄, h₅⟩, rfl⟩

end CenteredAgreement

end CategoryTheory.CenteredSanity

noncomputable section

namespace CategoryTheory.CenteredSanity.PrepWitness

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
  _root_.CategoryTheory.MonoidalCategory.MonoidalLeftAction
  _root_.CategoryTheory.MonoidalCategory.MonoidalRightAction
  _root_.CategoryTheory.Functor.LaxMonoidal _root_.CategoryTheory.Functor.OplaxMonoidal
  _root_.CategoryTheory.Functor.LaxLeftLinear _root_.CategoryTheory.Functor.LaxRightLinear
  _root_.CategoryTheory.Pr Opposite

section ModuleCatPresentable

variable (k : Type u) [CommRing k]

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- `Hom(k, -) ≅ forget` on `ModuleCat k`, as `Type`-valued functors. -/
def coyonedaUnitIso :
    coyoneda.obj (op (ModuleCat.of k k)) ≅ forget (ModuleCat.{u} k) :=
  NatIso.ofComponents
    (fun M => (ModuleCat.homLinearEquiv.trans (LinearMap.ringLmapEquivSelf k k M)).toEquiv.toIso)
    (by intros; rfl)

/-- `k` is finitely presentable in `ModuleCat k`: `Hom(k, -) ≅ forget` preserves filtered
colimits. -/
theorem isFinitelyPresentable_self : IsFinitelyPresentable.{u} (ModuleCat.of k k) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimitsOfSize]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (coyonedaUnitIso k).symm⟩

/-- `{k}` is separating in `ModuleCat k`. -/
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

/-- `k` is a strong generator of `ModuleCat k`. -/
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

/-- `ModuleCat k` is locally finitely presentable. -/
theorem moduleCat_isLocallyFinitelyPresentable :
    IsCardinalLocallyPresentable (ModuleCat.{u} k) Cardinal.aleph0.{u} :=
  (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator (ModuleCat.{u} k)
    Cardinal.aleph0.{u}).2
    ⟨ObjectProperty.singleton (ModuleCat.of k k), inferInstance,
      isStrongGenerator_singleton_self k,
      ObjectProperty.singleton_le_iff.2 (isFinitelyPresentable_self k)⟩

/-- `ModuleCat k` is locally presentable, so `Vect_k` is an object of `Pr k`. -/
instance moduleCat_isLocallyPresentable : IsLocallyPresentable.{u} (ModuleCat.{u} k) where
  exists_cardinal :=
    ⟨_, Cardinal.fact_isRegular_aleph0, moduleCat_isLocallyFinitelyPresentable k⟩

/-- `Vect_k = ModuleCat k` as an object of `Pr k`. -/
abbrev vect : Pr.{u, u, u + 1} k := ⟨ModuleCat.{u} k⟩

/-- `Vect_k` with `⊗_k` is a tensor category in `Pr k`. -/
instance vect_isTensorCategory : IsTensorCategory k (vect k) where
  isBilinearCocontinuous_tensor :=
    ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance⟩,
      fun Y => ⟨inferInstance, inferInstance,
        preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)⟩⟩

end ModuleCatPresentable

section Symmetric

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric monoidal category the tensor product functor `C × C ⥤ C` is braided:
`tensorμ ≫ (β ⊗ β) = β ≫ tensorμ`. -/
theorem tensorμ_braiding (a b a' b' : C) :
    tensorμ a b a' b' ≫ ((β_ a a').hom ⊗ₘ (β_ b b').hom) =
      (β_ (a ⊗ b) (a' ⊗ b')).hom ≫ tensorμ a' b' a b := by
  calc tensorμ a b a' b' ≫ ((β_ a a').hom ⊗ₘ (β_ b b').hom)
      = 𝟙 _ ⊗≫ a ◁ (β_ b a').hom ▷ b' ⊗≫ a ◁ a' ◁ (β_ b b').hom ⊗≫
          (β_ a a').hom ▷ b' ▷ b ⊗≫ 𝟙 _ := by
        rw [tensorHom_def']; dsimp only [tensorμ]; monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (β_ b a').hom ▷ b' ⊗≫ a ◁ a' ◁ (β_ b b').hom ⊗≫
          (β_ a a').hom ▷ b' ▷ b ⊗≫ (a' ◁ ((β_ a b').hom ≫ (β_ b' a).hom)) ▷ b ⊗≫ 𝟙 _ := by
        simp only [SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id,
          MonoidalCategory.id_whiskerRight]
        monoidal
    _ = (β_ (a ⊗ b) (a' ⊗ b')).hom ≫ tensorμ a' b' a b := by
        first
        | (rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
             BraidedCategory.braiding_tensor_right_hom]
           dsimp only [tensorμ]; monoidal)
        | (simp only [BraidedCategory.braiding_tensor_left_hom,
             BraidedCategory.braiding_tensor_right_hom, tensorμ]
           monoidal)
        | (simp only [BraidedCategory.braiding_tensor_left_hom,
             BraidedCategory.braiding_tensor_right_hom, tensorμ, Category.assoc,
             MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
             MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.comp_whiskerRight_assoc]
           monoidal)

/-- The form of `tensorμ_braiding` matching `CentralStructure.map_braiding`: the braiding of
`A × Bᵇᵒᵖ` on the second factor is `β_{b', b}⁻¹`, which at a symmetric `B` is `β_{b, b'}`. -/
theorem tensorμ_braiding_inv (a b a' b' : C) :
    ((β_ a a').hom ⊗ₘ (β_ b' b).inv) =
      tensorδ a b a' b' ≫ (β_ (a ⊗ b) (a' ⊗ b')).hom ≫ tensorμ a' b' a b := by
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding, ← tensorμ_braiding,
    tensorδ_tensorμ_assoc]

/-- The left `μ`-balancing identity of the tensor product functor. -/
theorem tensorμ_balancing_left (c₁ a d₁ c₂ d₂ : C) :
    (α_ c₁ a d₁).hom ▷ (c₂ ⊗ d₂) ≫ tensorμ c₁ (a ⊗ d₁) c₂ d₂ =
      tensorμ (c₁ ⊗ a) d₁ c₂ d₂ ≫
        ((α_ c₁ a c₂).hom ≫ c₁ ◁ (β_ a c₂).hom ≫ (α_ c₁ c₂ a).inv) ▷ (d₁ ⊗ d₂) ≫
        (α_ (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫ (c₁ ⊗ c₂) ◁ (α_ a d₁ d₂).inv := by
  simp only [tensorμ, BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- The right `μ`-balancing identity of the tensor product functor (here symmetry is
used: `β_{a, d₁} ∘ β_{d₁, a} = 𝟙`). -/
theorem tensorμ_balancing_right (c₁ d₁ c₂ a d₂ : C) :
    (c₁ ⊗ d₁) ◁ (α_ c₂ a d₂).hom ≫ tensorμ c₁ d₁ c₂ (a ⊗ d₂) =
      tensorμ c₁ d₁ (c₂ ⊗ a) d₂ ≫ (α_ c₁ c₂ a).inv ▷ (d₁ ⊗ d₂) ≫
        (α_ (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
        (c₁ ⊗ c₂) ◁ ((α_ a d₁ d₂).inv ≫ (β_ a d₁).hom ▷ d₂ ≫ (α_ d₁ a d₂).hom) := by
  simp only [tensorμ, BraidedCategory.braiding_tensor_right_hom]
  calc _ = 𝟙 _ ⊗≫ c₁ ◁ (β_ d₁ c₂).hom ▷ a ▷ d₂ ⊗≫
        c₁ ◁ c₂ ◁ ((β_ d₁ a).hom ≫ (β_ a d₁).hom) ▷ d₂ ⊗≫ 𝟙 _ := by
          simp only [SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id,
            MonoidalCategory.id_whiskerRight]
          monoidal
    _ = _ := by monoidal

end Symmetric

section CenterLemmas

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The braiding of `Z(C)` is `Center.braiding`. -/
theorem center_braiding_eq (X Y : Center C) : β_ X Y = Center.braiding X Y := rfl

/-- The underlying morphism of the braiding `β_{X, Y}` of `Z(C)` is the half-braiding of `X`
at `Y.1`. -/
theorem center_braiding_hom_f (X Y : Center C) : (β_ X Y).hom.f = (X.2.β Y.1).hom := by
  rw [center_braiding_eq]
  first
  | exact Center.braiding_hom_f X Y
  | simp only [Center.braiding, Center.isoMk]
  | rfl

end CenterLemmas

section Ladders

variable {E : Type u₁} [Category.{v₁} E]

/-- Three commuting squares compose. -/
theorem ladder3 {A₀ A₁ A₂ A₃ B₀ B₁ B₂ B₃ : E} {x : A₀ ⟶ B₀} {y₁ : B₀ ⟶ B₁} {y₂ : B₁ ⟶ B₂}
    {y₃ : B₂ ⟶ B₃} {z₁ : A₀ ⟶ A₁} {z₂ : A₁ ⟶ A₂} {z₃ : A₂ ⟶ A₃} {w : A₃ ⟶ B₃} {u : A₁ ⟶ B₁}
    {v : A₂ ⟶ B₂} (h₁ : x ≫ y₁ = z₁ ≫ u) (h₂ : u ≫ y₂ = z₂ ≫ v) (h₃ : v ≫ y₃ = z₃ ≫ w) :
    x ≫ y₁ ≫ y₂ ≫ y₃ = (z₁ ≫ z₂ ≫ z₃) ≫ w := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

/-- The factorisation step of the descent. -/
theorem descent_fac {P Q R S T U : E} {p : P ⟶ Q} {q : Q ⟶ R} {r : R ⟶ S} {t : P ⟶ S}
    {a : R ⟶ T} {b : T ⟶ S} {c : Q ⟶ U} {d : U ⟶ T} {e : U ⟶ P}
    (hr : r = a ≫ b) (hq : q ≫ a = c ≫ d) (ht : e ≫ t = d ≫ b) (hp : p ≫ c ≫ e = 𝟙 P) :
    p ≫ q ≫ r = t := by
  rw [hr, reassoc_of% hq, ← ht, reassoc_of% hp]

/-- The uniqueness step of the descent. -/
theorem descent_unique {P Q R S : E} {t : P ⟶ S} {p : P ⟶ Q} {q : Q ⟶ R} {r : R ⟶ S}
    {a : Q ⟶ P} (h : a ≫ t = q ≫ r) (hp : p ≫ a = 𝟙 P) : t = p ≫ q ≫ r := by
  rw [← h, reassoc_of% hp]

/-- A functor carries a commuting square to a commuting square. -/
theorem map_square {D : Type u} [Category.{v} D] (G : D ⥤ E) {W X Y Z : D} {f : W ⟶ X}
    {g : X ⟶ Z} {h : W ⟶ Y} {k : Y ⟶ Z} (w : f ≫ g = h ≫ k) :
    G.map f ≫ G.map g = G.map h ≫ G.map k := by
  rw [← G.map_comp, w, G.map_comp]

/-- A functor carries a factorisation to a factorisation. -/
theorem map_factor {D : Type u} [Category.{v} D] (G : D ⥤ E) {X Y Z : D} {f : X ⟶ Z}
    {g : X ⟶ Y} {h : Y ⟶ Z} (w : f = g ≫ h) : G.map f = G.map g ≫ G.map h := by
  rw [w, G.map_comp]

/-- A functor carries a three-step identity to a three-step identity. -/
theorem map_comp₃_eq_id {D : Type u} [Category.{v} D] (G : D ⥤ E) {W X Y : D} {f : W ⟶ X}
    {g : X ⟶ Y} {h : Y ⟶ W} (w : f ≫ g ≫ h = 𝟙 W) :
    G.map f ≫ G.map g ≫ G.map h = 𝟙 (G.obj W) := by
  rw [← G.map_comp, ← G.map_comp, w, G.map_id]

/-- A functor carries a two-step identity to a two-step identity. -/
theorem map_comp₂_eq_id {D : Type u} [Category.{v} D] (G : D ⥤ E) {W X : D} {f : W ⟶ X}
    {g : X ⟶ W} (w : f ≫ g = 𝟙 W) : G.map f ≫ G.map g = 𝟙 (G.obj W) := by
  rw [← G.map_comp, w, G.map_id]

/-- The compatibility square of the lifted balanced functor with the balancings. -/
theorem balancing_ladder {X₀ X₁ Y Y' Z W V : E} {A₁ : X₀ ⟶ X₁} {A₁' : X₁ ⟶ X₀} {B : X₁ ⟶ Y}
    {L : Y ⟶ Y'} {R : Y' ⟶ Z} {M : Y ⟶ Z} {C₁ : X₀ ⟶ W} {D : W ⟶ Y'} {K : W ⟶ V} {Bm : V ⟶ Z}
    (hM : M = L ≫ R) (hA : A₁ ≫ A₁' = 𝟙 X₀) (hassoc : B ≫ L = A₁' ≫ C₁ ≫ D)
    (hright : K ≫ Bm = D ≫ R) : A₁ ≫ B ≫ M = (C₁ ≫ K) ≫ Bm := by
  rw [hM, reassoc_of% hassoc, reassoc_of% hA, Category.assoc, hright]

/-- Two commuting squares compose. -/
theorem ladder2 {A₀ A₁ A₂ B₀ B₁ B₂ : E} {x : A₀ ⟶ B₀} {y₁ : B₀ ⟶ B₁} {y₂ : B₁ ⟶ B₂}
    {z₁ : A₀ ⟶ A₁} {z₂ : A₁ ⟶ A₂} {w : A₂ ⟶ B₂} {u : A₁ ⟶ B₁}
    (h₁ : x ≫ y₁ = z₁ ≫ u) (h₂ : u ≫ y₂ = z₂ ≫ w) : x ≫ y₁ ≫ y₂ = (z₁ ≫ z₂) ≫ w := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

/-- A bifunctor carries an inverse pair in its first variable to an inverse pair. -/
theorem app_map_inv_cancel {D D' : Type u} [Category.{v} D] [Category.{v} D'] (G : D ⥤ D' ⥤ E)
    {X Y : D} (i : X ≅ Y) (g : Y ⟶ X) (hg : g = i.inv) (u : D') :
    (G.map i.hom).app u ≫ (G.map g).app u = 𝟙 _ := by
  rw [hg, ← NatTrans.comp_app, ← G.map_comp, Iso.hom_inv_id, G.map_id, NatTrans.id_app]

end Ladders

/-- The pentagon in the form of `BalancedFunctor.balancing_assoc`. -/
theorem ratBalancing_assoc (m a a' n : ModuleCat.{0} ℚ) (x : m ⊗ (a ⊗ a') ⟶ (m ⊗ a) ⊗ a')
    (y : (a ⊗ a') ⊗ n ⟶ a ⊗ (a' ⊗ n)) (hx : x = (α_ m a a').inv) (hy : y = (α_ a a' n).hom) :
    (α_ m (a ⊗ a') n).hom ≫ m ◁ y = x ▷ n ≫ (α_ (m ⊗ a) a' n).hom ≫ (α_ m a (a' ⊗ n)).hom := by
  subst hx hy
  monoidal

/-- The triangle in the form of `BalancedFunctor.balancing_unit`. -/
theorem ratBalancing_unit (m n : ModuleCat.{0} ℚ) (x : m ⊗ 𝟙_ (ModuleCat.{0} ℚ) ⟶ m)
    (y : 𝟙_ (ModuleCat.{0} ℚ) ⊗ n ⟶ n) (hx : x = (ρ_ m).hom) (hy : y = (λ_ n).hom) :
    (α_ m (𝟙_ _) n).hom ≫ m ◁ y = x ▷ n := by
  subst hx hy
  monoidal

/-- The plane `ℚ²`, the rank-2 test object. -/
abbrev plane : ModuleCat.{0} ℚ := ModuleCat.of ℚ (Fin 2 → ℚ)

/-- The braiding of `Vect_ℚ` on the plane is the swap of tensor factors. -/
theorem plane_braiding_apply (x y : Fin 2 → ℚ) :
    (β_ plane plane).hom.hom (x ⊗ₜ[ℚ] y) = y ⊗ₜ[ℚ] x := by
  first
  | rfl
  | exact ModuleCat.MonoidalCategory.braiding_hom_apply x y
  | simp

/-- The bilinear form `(x, y) ↦ x 1 · y 0` on the plane, as a linear map out of
`ℚ² ⊗ ℚ²`; it separates `e₀ ⊗ e₁` from `e₁ ⊗ e₀`. -/
def planePairing : TensorProduct ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
  TensorProduct.lift
    ((LinearMap.proj (1 : Fin 2) : (Fin 2 → ℚ) →ₗ[ℚ] ℚ).smulRight (LinearMap.proj (0 : Fin 2)))

section Central

variable (k : Type u) [CommRing k]

/-- `(a, b) ↦ a ⊗ b` with the braiding as half-braiding: the restriction along `A × A → A ⊠ Aᵇᵒᵖ`
of the canonical braided tensor functor `A ⊠ Aᵇᵒᵖ → Z(A)` of BJS Example 3.4, at `A = Vect_k`. -/
abbrev centralFunctor : ModuleCat.{u} k × ModuleCat.{u} k ⥤ Center (ModuleCat.{u} k) :=
  tensor (ModuleCat.{u} k) ⋙ Center.ofBraided (ModuleCat.{u} k)

/-- Naturality of the identity comparison of `a ⊗ -` with the central functor. -/
theorem curryCentralIsoLeft_naturality (a : ModuleCat.{u} k) {X Y : ModuleCat.{u} k}
    (g : X ⟶ Y) :
    ((Functor.curryObj (centralFunctor k ⋙ Center.forget _)).obj a).map g ≫ 𝟙 (a ⊗ Y) =
      𝟙 (a ⊗ X) ≫ (tensorLeft a).map g := by
  first
  | (change (𝟙 a ⊗ₘ g) ≫ 𝟙 _ = 𝟙 _ ≫ a ◁ g; simp)
  | simp [Functor.curryObj, Center.forget]

/-- Naturality of the identity comparison of `- ⊗ b` with the central functor. -/
theorem curryCentralIsoRight_naturality (b : ModuleCat.{u} k) {X Y : ModuleCat.{u} k}
    (f : X ⟶ Y) :
    ((Functor.curryObj (centralFunctor k ⋙ Center.forget _)).flip.obj b).map f ≫ 𝟙 (Y ⊗ b) =
      𝟙 (X ⊗ b) ≫ (tensorRight b).map f := by
  first
  | (change (f ⊗ₘ 𝟙 b) ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ b; simp)
  | simp [Functor.curryObj, Center.forget]

/-- The partial functor `a ⊗ -` of the central functor is `tensorLeft a`. -/
def curryCentralIsoLeft (a : ModuleCat.{u} k) :
    (Functor.curryObj (centralFunctor k ⋙ Center.forget _)).obj a ≅ tensorLeft a :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {_ _} g => curryCentralIsoLeft_naturality k a g)

/-- The partial functor `- ⊗ b` of the central functor is `tensorRight b`. -/
def curryCentralIsoRight (b : ModuleCat.{u} k) :
    (Functor.curryObj (centralFunctor k ⋙ Center.forget _)).flip.obj b ≅ tensorRight b :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun {_ _} f => curryCentralIsoRight_naturality k b f)

/-- The central functor `(a, b) ↦ a ⊗ b` sends the braiding of `A × Aᵇᵒᵖ` to the braiding
of `Z(Vect_k)` (because `Vect_k` is symmetric). -/
theorem tensorCentral_map_braiding (x y : vect k × vect k) :
    (centralFunctor k).map (Prod.mk (β_ x.1 y.1).hom (β_ y.2 x.2).inv : x ⊗ y ⟶ y ⊗ x) =
      δ (centralFunctor k) x y ≫
        (β_ ((centralFunctor k).obj x) ((centralFunctor k).obj y)).hom ≫
          μ (centralFunctor k) y x := by
  ext
  first
  | simp only [Functor.comp_map, Center.comp_f, Functor.OplaxMonoidal.comp_δ,
      Functor.LaxMonoidal.comp_μ, Center.ofBraided_map_f, Center.ofBraided_δ_f,
      Center.ofBraided_μ_f, tensor_map, tensor_δ, tensor_μ, center_braiding_hom_f]
  | simp only [Functor.comp_map, Center.comp_f, Functor.OplaxMonoidal.comp_δ,
      Functor.LaxMonoidal.comp_μ, Center.ofBraided_δ_f, Center.ofBraided_μ_f, tensor_δ,
      tensor_μ, Category.comp_id, Category.id_comp, center_braiding_hom_f]
  first
  | exact tensorμ_braiding_inv x.1 x.2 y.1 y.2
  | (rw [tensorμ_braiding_inv x.1 x.2 y.1 y.2]; rfl)
  | (simp only [Functor.comp_obj, Center.ofBraided_obj, Center.ofBraidedObj_fst,
       Center.ofBraidedObj_snd_β, tensor_obj]
     exact tensorμ_braiding_inv x.1 x.2 y.1 y.2)

/-- The canonical `Vect_k`-`Vect_k`-central structure on `Vect_k` (BJS Example 3.4 at the
symmetric category `A = Vect_k`): the central functor is `(a, b) ↦ a ⊗ b` with the braiding as
half-braiding, `k`-linear and cocontinuous in each variable. -/
def tensorCentral : CentralStructure (vect k) (vect k) (vect k) where
  functor := centralFunctor k
  monoidal := inferInstance
  map_braiding x y := tensorCentral_map_braiding k x y
  isBilinearCocontinuous :=
    ⟨fun a => ⟨Functor.additive_of_iso (curryCentralIsoLeft k a).symm,
        Functor.linear_of_iso (R := k) (curryCentralIsoLeft k a).symm,
        preservesColimits_of_natIso (curryCentralIsoLeft k a).symm⟩,
      fun b => ⟨Functor.additive_of_iso (curryCentralIsoRight k b).symm,
        Functor.linear_of_iso (R := k) (curryCentralIsoRight k b).symm,
        preservesColimits_of_natIso ((BraidedCategory.tensorLeftIsoTensorRight b).trans
          (curryCentralIsoRight k b).symm)⟩⟩

/-- The central functor of `tensorCentral k` is monoidal (the projection instance, restated at the
concrete carrier). -/
instance tensorCentral_functor_monoidal : (tensorCentral k).functor.Monoidal :=
  (tensorCentral k).monoidal

end Central

section Regular

variable {k : Type w} [CommRing k] {A B C : Pr.{w, v, u} k} [MonoidalCategory A]
  [BraidedCategory A] [IsTensorCategory k A] [MonoidalCategory B] [BraidedCategory B]
  [IsTensorCategory k B] [MonoidalCategory C] [IsTensorCategory k C]

/-- The regular `C`-`C`-bimodule, with the associator as middle associativity. -/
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

/-- The regular bimodule `C` is centred over any `A`-`B`-central structure `σ` on `C`, with
centering the half-braidings `F x ⊗ c ≅ c ⊗ F x` (BJS p. 60). -/
def regularCentered (σ : CentralStructure A B C) : CenteredStructure σ.functor σ.functor C where
  η x c := (σ.functor.obj x).2.β c
  naturality_left f m := (σ.functor.map f).comm m
  naturality_right x _ _ g := (σ.functor.obj x).2.naturality g
  action_left x c m := (σ.functor.obj x).2.monoidal c m
  action_right x m d := (σ.functor.obj x).2.monoidal m d
  tensor x y c := by
    change ((σ.functor.obj (x ⊗ y)).2.β c).hom = (δ σ.functor x y).f ▷ c ≫
      (α_ (σ.functor.obj x).1 (σ.functor.obj y).1 c).hom ≫
      (σ.functor.obj x).1 ◁ ((σ.functor.obj y).2.β c).hom ≫
      (α_ (σ.functor.obj x).1 c (σ.functor.obj y).1).inv ≫
      ((σ.functor.obj x).2.β c).hom ▷ (σ.functor.obj y).1 ≫
      (α_ c (σ.functor.obj x).1 (σ.functor.obj y).1).hom ≫ c ◁ (μ σ.functor x y).f
    have h1 := (δ σ.functor x y).comm c
    have h2 : (δ σ.functor x y).f ≫ (μ σ.functor x y).f = 𝟙 _ := by
      rw [← Center.comp_f, Functor.Monoidal.δ_μ, Center.id_f]
    calc ((σ.functor.obj (x ⊗ y)).2.β c).hom
        = ((σ.functor.obj (x ⊗ y)).2.β c).hom ≫ c ◁ (δ σ.functor x y).f ≫
            c ◁ (μ σ.functor x y).f := by
          rw [← whiskerLeft_comp, h2, whiskerLeft_id, Category.comp_id]
      _ = (δ σ.functor x y).f ▷ c ≫ ((σ.functor.obj x ⊗ σ.functor.obj y).2.β c).hom ≫
            c ◁ (μ σ.functor x y).f := by
          rw [← reassoc_of% h1]
      _ = _ := by simp [Center.tensor_β]

end Regular

section CentralAlgebra

variable {k : Type w} [CommRing k] {A : Pr.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  [IsTensorCategory k A]

/-- The regular `A`-algebra: `A` is `A`-central through `Center.ofBraided`, the braiding serving
as half-braiding (BJS Definition-Proposition 3.2 with `C = A`). -/
def regularCentralAlgebra : CentralAlgebraStructure A A where
  functor := Center.ofBraided A
  map_braiding a b := by
    ext
    change (β_ a b).hom = 𝟙 _ ≫ (β_ a b).hom ≫ 𝟙 _
    simp
  additive := inferInstanceAs (𝟭 A).Additive
  linear := inferInstanceAs ((𝟭 A).Linear k)
  preservesColimits := inferInstanceAs (PreservesColimitsOfSize.{v, v} (𝟭 A))

end CentralAlgebra

section Rat

attribute [local instance] regularBimodule

/-- `Vect_ℚ` as an object of `Pr ℚ`. -/
abbrev vectRat : Pr.{0, 0, 1} ℚ := vect ℚ

/-- Witness: the regular `Vect_ℚ`-algebra `Vect_ℚ` (BJS Definition-Proposition 3.2 at
`A = C = Vect_ℚ`): the braided tensor functor `Vect_ℚ → Z(Vect_ℚ)` is `Center.ofBraided`, every
object carrying the braiding as its half-braiding; on `ℚ² ⊗ ℚ²` that half-braiding is the swap,
not the identity (`plane_halfBraiding_ne_id`).
Catalogue: qt-def-central-algebra-over-a-braided-tensor-category-a-algebra. -/
def vectCentralAlgebra_prepWitness : CentralAlgebraStructure vectRat vectRat :=
  regularCentralAlgebra

/-- The central functor of `vectCentralAlgebra_prepWitness` is monoidal (restated). -/
instance vectCentralAlgebra_prepWitness_functor_monoidal :
    vectCentralAlgebra_prepWitness.functor.Monoidal :=
  vectCentralAlgebra_prepWitness.monoidal

/-- The half-braiding of `ℚ²` with `ℚ²` in the regular `Vect_ℚ`-algebra is not the identity: it
swaps `e₀ ⊗ e₁` and `e₁ ⊗ e₀`.
Catalogue: qt-def-central-algebra-over-a-braided-tensor-category-a-algebra. -/
theorem plane_halfBraiding_ne_id :
    ((vectCentralAlgebra_prepWitness.functor.obj plane).2.β plane).hom ≠
      𝟙 (plane ⊗ plane) := by
  intro h
  have h1 : planePairing ((β_ plane plane).hom.hom (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1)) =
      planePairing ((𝟙 (plane ⊗ plane) : plane ⊗ plane ⟶ plane ⊗ plane).hom
        (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1)) :=
    congrArg (fun f : plane ⊗ plane ⟶ plane ⊗ plane =>
      planePairing (f.hom (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1))) h
  rw [plane_braiding_apply] at h1
  first
  | (simp [planePairing, ModuleCat.hom_id] at h1)
  | (norm_num [planePairing, Pi.single_apply, ModuleCat.hom_id] at h1)

/-- A functor that is not central: the constant functor at the unit object of the centre of
`Vect_ℚ` is braided monoidal, but it underlies no `Vect_ℚ`-central structure on `Vect_ℚ`, since
it sends the zero space to the line. -/
theorem not_exists_centralAlgebraStructure_const_unit :
    ¬ ∃ σ : CentralAlgebraStructure vectRat vectRat,
      σ.functor = (Functor.const vectRat).obj (𝟙_ (Center vectRat)) := by
  rintro ⟨σ, hσ⟩
  have h0 := centralAlgebraStructure_isZero σ (a := ModuleCat.of ℚ PUnit)
    (ModuleCat.isZero_of_subsingleton _)
  rw [hσ] at h0
  have hsub : Subsingleton ℚ := ModuleCat.isZero_iff_subsingleton.1 h0
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- The canonical `Vect_ℚ`-`Vect_ℚ`-central structure on `Vect_ℚ` (BJS Example 3.4). -/
def vectCentral : CentralStructure vectRat vectRat vectRat :=
  tensorCentral ℚ

/-- The central functor of `vectCentral` is monoidal (restated). -/
instance vectCentral_functor_monoidal : vectCentral.functor.Monoidal :=
  vectCentral.monoidal

end Rat

section CentralModuleActions

variable {k : Type w} [CommRing k] {A C : Pr.{w, v, u} k} [MonoidalCategory A]
  [IsTensorCategory k A] [MonoidalCategory C] [IsTensorCategory k C]

/-- The right `A`-action `c ⊙ᵣ a = c ⊗ F a` on `centralModule C F`. -/
abbrev rightActionOfCentral (F : A ⥤ Center C) [F.Monoidal] :
    MonoidalRightAction A (centralModule C F) :=
  inferInstance

/-- The left `A`-action `a ⊙ₗ c = F a ⊗ c` on `centralModule C F`. -/
abbrev leftActionOfCentral (F : A ⥤ Center C) [F.Monoidal] :
    MonoidalLeftAction A (centralModule C F) :=
  inferInstance

end CentralModuleActions

section RatModel

attribute [local instance] endofunctorMonoidalCategory

/-- The central functor `Vect_ℚ → Z(Vect_ℚ)` of the regular algebra (`Center.ofBraided`). -/
abbrev ratF : vectRat ⥤ Center vectRat := Center.ofBraided vectRat

/-- `Vect_ℚ` as a right and left `Vect_ℚ`-module through `ratF`. -/
abbrev ratModule : Pr.{0, 0, 1} ℚ := centralModule vectRat ratF

/-- The right `Vect_ℚ`-action `c ⊙ᵣ a = c ⊗ a`, restated at the concrete carrier. -/
instance ratModule_rightAction : MonoidalRightAction vectRat ratModule :=
  rightActionOfCentral ratF

/-- The left `Vect_ℚ`-action `a ⊙ₗ c = a ⊗ c`, restated at the concrete carrier. -/
instance ratModule_leftAction : MonoidalLeftAction vectRat ratModule :=
  leftActionOfCentral ratF

/-- The right unitor of the right action is the right unitor of `Vect_ℚ`. -/
theorem ratModule_rightUnitor (m : ratModule) :
    (MonoidalRightAction.actionUnitIso (C := vectRat) m).hom = (ρ_ (m : ModuleCat.{0} ℚ)).hom :=
  ModuleCat.MonoidalCategory.tensor_ext (fun _ _ => rfl)

/-- The left unitor of the left action is the left unitor of `Vect_ℚ`. -/
theorem ratModule_leftUnitor (m : ratModule) :
    (MonoidalLeftAction.actionUnitIso (C := vectRat) m).hom = (λ_ (m : ModuleCat.{0} ℚ)).hom :=
  ModuleCat.MonoidalCategory.tensor_ext (fun _ _ => rfl)

/-- The associator of the right action is the inverse associator of `Vect_ℚ`. -/
theorem ratModule_rightAssoc (m a a' : ratModule) :
    (MonoidalRightAction.actionAssocIso (C := vectRat) m a a').hom =
      (α_ (m : ModuleCat.{0} ℚ) a a').inv :=
  ModuleCat.MonoidalCategory.tensor_ext₃ (fun _ _ _ => rfl)

/-- The associator of the left action is the associator of `Vect_ℚ`. -/
theorem ratModule_leftAssoc (a a' m : ratModule) :
    (MonoidalLeftAction.actionAssocIso (C := vectRat) a a' m).hom =
      (α_ (a : ModuleCat.{0} ℚ) a' m).hom :=
  ModuleCat.MonoidalCategory.tensor_ext₃' (fun _ _ _ => rfl)

/-- The central module `Vect_ℚ` is a right `Vect_ℚ`-module category. -/
instance ratModule_isRightModuleCategory : IsRightModuleCategory ℚ vectRat ratModule :=
  ⟨(vect_isTensorCategory ℚ).isBilinearCocontinuous_tensor⟩

/-- The central module `Vect_ℚ` is a left `Vect_ℚ`-module category. -/
instance ratModule_isLeftModuleCategory : IsLeftModuleCategory ℚ vectRat ratModule :=
  ⟨(vect_isTensorCategory ℚ).isBilinearCocontinuous_tensor⟩

/-- `⊗ : Vect_ℚ ⊠ Vect_ℚ → Vect_ℚ` as a `Vect_ℚ`-balanced functor out of the central modules, the
balancing being the associator `(m ⊗ a) ⊗ n ≅ m ⊗ (a ⊗ n)`. -/
def ratBalanced : BalancedFunctor vectRat ratModule ratModule vectRat where
  functor := curriedTensor (ModuleCat.{0} ℚ)
  isBilinearCocontinuous := (vect_isTensorCategory ℚ).isBilinearCocontinuous_tensor
  balancing m a n :=
    α_ (show ModuleCat.{0} ℚ from m) (show ModuleCat.{0} ℚ from a) (show ModuleCat.{0} ℚ from n)
  naturality_left f a n := associator_naturality_left (C := ModuleCat.{0} ℚ) f a n
  naturality_mid m _ _ g n := associator_naturality_middle (C := ModuleCat.{0} ℚ) m g n
  naturality_right m a _ _ h := associator_naturality_right (C := ModuleCat.{0} ℚ) m a h
  balancing_assoc m a a' n :=
    ratBalancing_assoc m a a' n _ _ (ratModule_rightAssoc m a a') (ratModule_leftAssoc a a' n)
  balancing_unit m n :=
    ratBalancing_unit m n _ _ (ratModule_rightUnitor m) (ratModule_leftUnitor n)

section Universal

variable {E : Pr.{0, 0, 1} ℚ} (F F' : vectRat ⟶ E)

/-- Precomposition with `⊗ : Vect_ℚ ⊠ Vect_ℚ → Vect_ℚ`. -/
abbrev ratPrecomp (E : Pr.{0, 0, 1} ℚ) : (vectRat ⟶ E) ⥤ (vectRat ⥤ vectRat ⥤ E) :=
  precomp (C := vectRat) (D := vectRat) (T := vectRat) (curriedTensor (ModuleCat.{0} ℚ)) E

variable {F F'}

/-- A transformation `F (m ⊗ n) ⟶ F' (m ⊗ n)` restricted along `X ≅ X ⊗ 𝟙`. -/
def ratDesc (η : (ratPrecomp E).obj F ⟶ (ratPrecomp E).obj F') : F ⟶ F' where
  app X := F.functor.map (ρ_ (X : ModuleCat.{0} ℚ)).inv ≫ (η.app X).app (𝟙_ (ModuleCat.{0} ℚ)) ≫
    F'.functor.map (ρ_ X).hom
  naturality X Y f := by
    refine ladder3 (u := F.functor.map (f ▷ 𝟙_ (ModuleCat.{0} ℚ)))
      (v := F'.functor.map (f ▷ 𝟙_ (ModuleCat.{0} ℚ))) ?_
      (congr_app (η.naturality f) (𝟙_ (ModuleCat.{0} ℚ))) ?_
    · exact map_square F.functor (rightUnitor_inv_naturality (C := ModuleCat.{0} ℚ) f)
    · exact map_square F'.functor (rightUnitor_naturality (C := ModuleCat.{0} ℚ) f)

/-- The descended transformation restricts to `η` along `⊗` (uses that `η` is balanced). -/
theorem ratDesc_fac (η : (ratPrecomp E).obj F ⟶ (ratPrecomp E).obj F')
    (hη : ∀ m a n : ModuleCat.{0} ℚ, F.functor.map (α_ m a n).hom ≫ (η.app m).app (a ⊗ n) =
      (η.app (m ⊗ a)).app n ≫ F'.functor.map (α_ m a n).hom)
    (m n : ModuleCat.{0} ℚ) : (ratDesc η).app (m ⊗ n) = (η.app m).app n := by
  refine descent_fac (a := F'.functor.map (α_ m n (𝟙_ _)).hom)
    (b := F'.functor.map (m ◁ (ρ_ n).hom)) (c := F.functor.map (α_ m n (𝟙_ _)).hom)
    (d := (η.app m).app (n ⊗ 𝟙_ _)) (e := F.functor.map (m ◁ (ρ_ n).hom)) ?_
    (hη m n (𝟙_ _)).symm ((η.app m).naturality (ρ_ n).hom) ?_
  · exact map_factor F'.functor (rightUnitor_tensor_hom (C := ModuleCat.{0} ℚ) m n)
  · refine map_comp₃_eq_id F.functor ?_
    rw [← rightUnitor_tensor_hom (C := ModuleCat.{0} ℚ) m n]
    exact Iso.inv_hom_id _

/-- A transformation restricting to `η` along `⊗` is the descended one. -/
theorem ratDesc_unique (η : (ratPrecomp E).obj F ⟶ (ratPrecomp E).obj F') (θ : F ⟶ F')
    (hθ : (ratPrecomp E).map θ = η) : θ = ratDesc η := by
  subst hθ
  refine NatTrans.ext (funext fun X => ?_)
  refine descent_unique (a := F.functor.map (ρ_ (X : ModuleCat.{0} ℚ)).hom)
    (θ.naturality (ρ_ (X : ModuleCat.{0} ℚ)).hom) ?_
  exact map_comp₂_eq_id F.functor (Iso.inv_hom_id _)

end Universal

section Exists

variable {E : Pr.{0, 0, 1} ℚ} (G : BalancedFunctor vectRat ratModule ratModule E)

/-- The unit object of the central module. -/
abbrev ratUnit : ratModule := 𝟙_ (ModuleCat.{0} ℚ)

/-- The right unitor of `Vect_ℚ`, stated on `Vect_ℚ` to be read on the central module. -/
def ratRho (n : ModuleCat.{0} ℚ) : n ⊗ 𝟙_ (ModuleCat.{0} ℚ) ≅ n := ρ_ n

/-- The associator of `Vect_ℚ`, stated on `Vect_ℚ` to be read on the central modules. -/
def ratAlpha (m a n : ModuleCat.{0} ℚ) : (m ⊗ a) ⊗ n ≅ m ⊗ (a ⊗ n) := α_ m a n

/-- The 1-morphism `Vect_ℚ → E`, `X ↦ G(X, 𝟙)`, through which a balanced `G` factors. -/
def ratLift : vectRat ⟶ E :=
  @Hom.mk _ _ vectRat E (G.functor.flip.obj ratUnit) (G.isBilinearCocontinuous.2 ratUnit).fst
    (G.isBilinearCocontinuous.2 ratUnit).snd.1 (G.isBilinearCocontinuous.2 ratUnit).snd.2

/-- The comparison `G(m ⊗ n, 𝟙) ≅ G(m, n ⊗ 𝟙) ≅ G(m, n)`. -/
def ratLiftIso : (precomp ratBalanced.functor E).obj (ratLift G) ≅ G.functor :=
  NatIso.ofComponents
    (fun m => NatIso.ofComponents
      (fun n => G.balancing m n ratUnit ≪≫
        (G.functor.obj m).mapIso (ratRho n))
      (fun h => ladder2 (G.naturality_mid m h ratUnit)
        (map_square (G.functor.obj m) (rightUnitor_naturality (C := ModuleCat.{0} ℚ) h))))
    (fun f => NatTrans.ext (funext fun n => ladder2 (G.naturality_left f n ratUnit)
      ((G.functor.map f).naturality (ratRho n).hom).symm))

/-- The comparison `ratLiftIso` intertwines the balancings. -/
theorem ratLiftIso_balanced :
    IsBalancedNatTrans vectRat (ratLiftIso G).hom
      (fun m a n => (ratLift G).functor.mapIso (ratBalanced.balancing m a n)) G.balancing :=
  fun m a n => balancing_ladder
    (map_factor (G.functor.obj m)
      ((rightUnitor_tensor_hom (C := ModuleCat.{0} ℚ) a n).trans
        (eq_whisker (ratModule_leftAssoc a n ratUnit).symm _)))
    (app_map_inv_cancel G.functor (ratAlpha m a n) _ (ratModule_rightAssoc m a n) ratUnit)
    (G.balancing_assoc m a n ratUnit)
    (G.naturality_right m a (ratRho n).hom)

end Exists

/-- `Vect_ℚ ⊠_{Vect_ℚ} Vect_ℚ = Vect_ℚ` with `ι = ⊗` (BJS Definition-Proposition 3.6 at
`A = C = D = Vect_ℚ`): a 1-morphism out of `Vect_ℚ` is the same as a balanced functor out of
`Vect_ℚ ⊠ Vect_ℚ`, by restriction along `m ↦ m ⊗ 𝟙`. -/
def ratRelTensor : RelativeDeligneKellyTensor vectRat ratModule ratModule where
  pt := vectRat
  ι := ratBalanced
  existsUnique_hom _ _ _ η hη :=
    ⟨ratDesc η, NatTrans.ext (funext fun m => NatTrans.ext (funext fun n =>
        ratDesc_fac η (fun m a n => hη m a n) m n)),
      fun θ hθ => ratDesc_unique η θ hθ⟩
  exists_iso _ G := ⟨ratLift G, ratLiftIso G, ratLiftIso_balanced G⟩

/-- `⊗` uncurried is the tensor product functor `Vect_ℚ × Vect_ℚ ⥤ Vect_ℚ`. -/
def ratUncurryIso :
    tensor (ModuleCat.{0} ℚ) ≅ Functor.uncurry.obj (curriedTensor (ModuleCat.{0} ℚ)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by
    simp [tensorHom_def])

/-- The tensor structure on `ι = ⊗`: Mathlib's `tensorμ`, transported to the uncurried `⊗`. -/
instance ratUncurryMonoidal :
    (Functor.uncurry.obj (curriedTensor (ModuleCat.{0} ℚ))).Monoidal :=
  Functor.Monoidal.transport ratUncurryIso

/-- The `μ` of `ι = ⊗` is `tensorμ`. -/
theorem ratUncurry_μ (X Y : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ) :
    μ (Functor.uncurry.obj (curriedTensor (ModuleCat.{0} ℚ))) X Y = tensorμ X.1 X.2 Y.1 Y.2 := by
  change (ratUncurryIso.inv.app X ⊗ₘ ratUncurryIso.inv.app Y) ≫ μ (tensor _) X Y ≫
    ratUncurryIso.hom.app (X ⊗ Y) = _
  simp [ratUncurryIso]

/-- `tensorμ_balancing_left` with the two `μ`s named. -/
theorem ratμ_balancing_left (c₁ a d₁ c₂ d₂ : ModuleCat.{0} ℚ) (x y : _)
    (hx : x = tensorμ c₁ (a ⊗ d₁) c₂ d₂) (hy : y = tensorμ (c₁ ⊗ a) d₁ c₂ d₂) :
    (α_ c₁ a d₁).hom ▷ (c₂ ⊗ d₂) ≫ x =
      y ≫ ((α_ c₁ a c₂).hom ≫ c₁ ◁ (β_ a c₂).hom ≫ (α_ c₁ c₂ a).inv) ▷ (d₁ ⊗ d₂) ≫
        (α_ (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫ (c₁ ⊗ c₂) ◁ (α_ a d₁ d₂).inv := by
  subst hx hy
  exact tensorμ_balancing_left c₁ a d₁ c₂ d₂

/-- `tensorμ_balancing_right` with the two `μ`s named. -/
theorem ratμ_balancing_right (c₁ d₁ c₂ a d₂ : ModuleCat.{0} ℚ) (x y : _)
    (hx : x = tensorμ c₁ d₁ c₂ (a ⊗ d₂)) (hy : y = tensorμ c₁ d₁ (c₂ ⊗ a) d₂) :
    (c₁ ⊗ d₁) ◁ (α_ c₂ a d₂).hom ≫ x =
      y ≫ (α_ c₁ c₂ a).inv ▷ (d₁ ⊗ d₂) ≫ (α_ (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
        (c₁ ⊗ c₂) ◁ ((α_ a d₁ d₂).inv ≫ (β_ a d₁).hom ▷ d₂ ≫ (α_ d₁ a d₂).hom) := by
  subst hx hy
  exact tensorμ_balancing_right c₁ d₁ c₂ a d₂

/-- Witness: the tensor structure on `Vect_ℚ ⊠_{Vect_ℚ} Vect_ℚ = Vect_ℚ` (BJS
Definition-Proposition 3.6 at `A = C = D = Vect_ℚ`, `F_C = F_D = Center.ofBraided`): the relative
tensor product `ratRelTensor` with `ι = ⊗`, the tensor structure of `Vect_ℚ`, and `ι` monoidal
through `tensorμ`; both `μ`-balancings hold because `Vect_ℚ` is symmetric.
Catalogue: qt-def-tensor-structure-on-the-balanced-tensor-product-c-a-d-of-cen. -/
def ratBalancedTensorStructure_prepWitness : BalancedTensorStructure ratF ratF where
  tensor := ratRelTensor
  monoidal := inferInstanceAs (MonoidalCategory (ModuleCat.{0} ℚ))
  isTensorCategory := vect_isTensorCategory ℚ
  ιMonoidal := ratUncurryMonoidal
  μ_balancing_left c₁ a d₁ c₂ d₂ :=
    ratμ_balancing_left c₁ a d₁ c₂ d₂ _ _ (ratUncurry_μ _ _) (ratUncurry_μ _ _)
  μ_balancing_right c₁ d₁ c₂ a d₂ :=
    ratμ_balancing_right c₁ d₁ c₂ a d₂ _ _ (ratUncurry_μ _ _) (ratUncurry_μ _ _)

/-- In the witness `ratBalancedTensorStructure_prepWitness`, `ι` sends `(ℚ², ℚ²)` to the
four-dimensional `ℚ² ⊗ ℚ²`.
Catalogue: qt-def-tensor-structure-on-the-balanced-tensor-product-c-a-d-of-cen. -/
theorem ratBalancedTensorStructure_prepWitness_ι_plane :
    (ratBalancedTensorStructure_prepWitness.tensor.ι.functor.obj plane).obj plane =
      (plane ⊗ plane) :=
  rfl

end RatModel

end CategoryTheory.CenteredSanity.PrepWitness

end

attribute [local instance] CategoryTheory.CenteredSanity.PrepWitness.regularBimodule

open CategoryTheory CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalCategory.MonoidalLeftAction
  CategoryTheory.MonoidalCategory.MonoidalRightAction CategoryTheory.Functor.LaxMonoidal
  CategoryTheory.Functor.OplaxMonoidal CategoryTheory.Pr
  CategoryTheory.CenteredSanity.PrepWitness in
/-- On the regular `Vect_ℚ`-`Vect_ℚ`-bimodule `Vect_ℚ`, with `X = A = Vect_ℚ` and
`F_C = F_D = Center.ofBraided`, the braiding `β_{x, m} : x ⊗ m ≅ m ⊗ x` is a centered structure,
and at `x = m = ℚ²` it is not the identity of `ℚ² ⊗ ℚ²`.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
theorem CategoryTheory.CenteredSanity.centeredStructure_rat_braiding :
    ∃ S : CenteredStructure ratF ratF vectRat,
      (∀ x m : vectRat, (S.η x m).hom = (β_ x m).hom) ∧
        (S.η plane plane).hom ≠ 𝟙 (plane ⊗ plane) := by
  refine ⟨{ η := fun x c => (ratF.obj x).2.β c
            naturality_left := fun f m => (ratF.map f).comm m
            naturality_right := fun x _ _ g => (ratF.obj x).2.naturality g
            action_left := fun x c m => (ratF.obj x).2.monoidal c m
            action_right := fun x m d => (ratF.obj x).2.monoidal m d
            tensor := fun x y c => ?_ }, fun _ _ => rfl, plane_halfBraiding_ne_id⟩
  change ((ratF.obj (x ⊗ y)).2.β c).hom = (δ ratF x y).f ▷ c ≫
    (α_ (ratF.obj x).1 (ratF.obj y).1 c).hom ≫
    (ratF.obj x).1 ◁ ((ratF.obj y).2.β c).hom ≫
    (α_ (ratF.obj x).1 c (ratF.obj y).1).inv ≫
    ((ratF.obj x).2.β c).hom ▷ (ratF.obj y).1 ≫
    (α_ c (ratF.obj x).1 (ratF.obj y).1).hom ≫ c ◁ (μ ratF x y).f
  have h1 := (δ ratF x y).comm c
  have h2 : (δ ratF x y).f ≫ (μ ratF x y).f = 𝟙 _ := by
    rw [← Center.comp_f, Functor.Monoidal.δ_μ, Center.id_f]
  calc ((ratF.obj (x ⊗ y)).2.β c).hom
      = ((ratF.obj (x ⊗ y)).2.β c).hom ≫ c ◁ (δ ratF x y).f ≫
          c ◁ (μ ratF x y).f := by
        rw [← whiskerLeft_comp, h2, whiskerLeft_id, Category.comp_id]
    _ = (δ ratF x y).f ▷ c ≫ ((ratF.obj x ⊗ ratF.obj y).2.β c).hom ≫
          c ◁ (μ ratF x y).f := by
        rw [← reassoc_of% h1]
    _ = _ := by simp [Center.tensor_β]

open CategoryTheory CategoryTheory.MonoidalCategory
  CategoryTheory.MonoidalCategory.MonoidalLeftAction
  CategoryTheory.MonoidalCategory.MonoidalRightAction CategoryTheory.Pr
  CategoryTheory.CenteredSanity.PrepWitness in
/-- On the regular `Vect_ℚ`-`Vect_ℚ`-bimodule `Vect_ℚ`, with `X = A = Vect_ℚ` and
`F_C = F_D = Center.ofBraided`, minus the braiding, `-β_{x, m}`, is natural in `x` and in `m`
and meets both action conditions (written in the tensor form of the regular bimodule, whose
actions are `⊗` and whose middle associativity is `α`), but it is not a centered structure: at
`x = y = m = 𝟙` the tensor condition holds one `η` on its left and two on its right, so it
would give `-1 = 1` in `ℚ`.
Catalogue: qt-def-a-centered-structure-on-a-c-d-bimodule. -/
theorem CategoryTheory.CenteredSanity.centeredStructure_rat_neg_braiding_fails_tensor :
    ((∀ {x x' : ModuleCat.{0} ℚ} (f : x ⟶ x') (m : ModuleCat.{0} ℚ),
        f ▷ m ≫ (-(β_ x' m).hom) = (-(β_ x m).hom) ≫ m ◁ f) ∧
      (∀ (x : ModuleCat.{0} ℚ) {m m' : ModuleCat.{0} ℚ} (g : m ⟶ m'),
        x ◁ g ≫ (-(β_ x m').hom) = (-(β_ x m).hom) ≫ g ▷ x) ∧
      (∀ x c m : ModuleCat.{0} ℚ,
        -(β_ x (c ⊗ m)).hom = (α_ x c m).inv ≫ (β_ x c).hom ▷ m ≫ (α_ c x m).hom ≫
          c ◁ (-(β_ x m).hom) ≫ (α_ c m x).inv) ∧
      (∀ x m d : ModuleCat.{0} ℚ,
        -(β_ x (m ⊗ d)).hom = (α_ x m d).inv ≫ (-(β_ x m).hom) ▷ d ≫ (α_ m x d).hom ≫
          m ◁ (β_ x d).hom ≫ (α_ m d x).inv)) ∧
    ¬ ∃ S : CenteredStructure ratF ratF vectRat,
      ∀ x m : vectRat, (S.η x m).hom = -(β_ x m).hom := by
  refine ⟨⟨fun f m => ?_, fun x _ _ g => ?_, fun x c m => ?_, fun x m d => ?_⟩, ?_⟩
  · simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_inj]
    exact BraidedCategory.braiding_naturality_left f m
  · simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_inj]
    exact BraidedCategory.braiding_naturality_right x g
  · rw [show c ◁ (-(β_ x m).hom) = -(c ◁ (β_ x m).hom) from
      (tensorLeft (C := ModuleCat.{0} ℚ) c).map_neg]
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_inj]
    exact ((Center.ofBraided (ModuleCat.{0} ℚ)).obj x).2.monoidal c m
  · rw [show (-(β_ x m).hom) ▷ d = -((β_ x m).hom ▷ d) from
      (tensorRight (C := ModuleCat.{0} ℚ) d).map_neg]
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_inj]
    exact ((Center.ofBraided (ModuleCat.{0} ℚ)).obj x).2.monoidal m d
  rintro ⟨S, hS⟩
  obtain ⟨S₀, hS₀, -⟩ := CategoryTheory.CenteredSanity.centeredStructure_rat_braiding
  let u : vectRat := 𝟙_ (ModuleCat.{0} ℚ)
  have hL : (ratF.obj u).1 ⊴ₗ (S.η u u).hom = -((ratF.obj u).1 ⊴ₗ (S₀.η u u).hom) := by
    rw [hS, hS₀]
    exact (tensorLeft (C := ModuleCat.{0} ℚ) _).map_neg
  have hR : (S.η u u).hom ⊵ᵣ (ratF.obj u).1 = -((S₀.η u u).hom ⊵ᵣ (ratF.obj u).1) := by
    rw [hS, hS₀]
    exact (tensorRight (C := ModuleCat.{0} ℚ) _).map_neg
  have hT : (S.η (u ⊗ u) u).hom = -(S₀.η (u ⊗ u) u).hom := by
    rw [hS, hS₀]
    rfl
  have h := S.tensor u u u
  rw [hT, hL, hR] at h
  simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_neg] at h
  have e₁ := h.trans (S₀.tensor u u u).symm
  have e : -(β_ (u ⊗ u) u).hom = (β_ (u ⊗ u) u).hom := by
    rw [← hS₀]
    exact e₁
  have e₂ : -(𝟙 ((u ⊗ u) ⊗ u)) = 𝟙 ((u ⊗ u) ⊗ u) := by
    have := congrArg (· ≫ (β_ (u ⊗ u) u).inv) e
    simpa using this
  let j : ((u ⊗ u) ⊗ u : ModuleCat.{0} ℚ) ≅ 𝟙_ (ModuleCat.{0} ℚ) :=
    ρ_ (𝟙_ (ModuleCat.{0} ℚ) ⊗ 𝟙_ (ModuleCat.{0} ℚ)) ≪≫ λ_ (𝟙_ (ModuleCat.{0} ℚ))
  have e₃ : -(𝟙 (𝟙_ (ModuleCat.{0} ℚ))) = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
    have := congrArg (fun g => j.inv ≫ g ≫ j.hom) e₂
    simpa using this
  have e₄ := congrArg (fun g : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) => g.hom (1 : ℚ)) e₃
  norm_num [ModuleCat.hom_id] at e₄
  have e₅ : (-1 : ℚ) = 1 := e₄
  norm_num at e₅
