import Canon.CategoryTheory.Presentable.DGCategory.Conventions
import Canon.AlgebraicTopology.Quasicategory.CocartesianFibration
import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Correspondence
import Canon.CategoryTheory.Monoidal.Symmetric.Lax
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Canon.CategoryTheory.Presentable.DGCategory.Balancing

universe w u u₁ v₁ w₁ u₂ v₂ w₂

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  CategoricalPullback InfinityCat

namespace CategoryTheory

/-- `p : 𝒳 ⥤ 𝒮` is a Cartesian fibration in the iso-invariant (Street) sense: every
`f : R ⟶ p.obj b` has a strongly Cartesian lift `φ : a ⟶ b` up to an isomorphism in the arrow
category over `p.obj b`, i.e. an isomorphism `e : p.obj a ≅ R` with `e.hom ≫ f = p.map φ`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 11, §1.3.1.
Catalogue: rt-def-cocartesian-fibration-2. -/
def Functor.IsStreetFibered {𝒳 : Type u₁} [Category.{v₁} 𝒳] {𝒮 : Type u₂} [Category.{v₂} 𝒮]
    (p : 𝒳 ⥤ 𝒮) : Prop :=
  ∀ {R : 𝒮} {b : 𝒳} (f : R ⟶ p.obj b), ∃ (a : 𝒳) (φ : a ⟶ b),
    p.IsStronglyCartesian (p.map φ) φ ∧ ∃ e : p.obj a ≅ R, e.hom ≫ f = p.map φ

end CategoryTheory

namespace CategoryTheory.Pseudofunctor

open Bicategory

variable {T : Type u₁} [Bicategory.{w₁, v₁} T] {S : Type u₂} [Bicategory.{w₂, v₂} S]

/-- For `α : t ⟶ t'` and `t''`, the functor `g ↦ (α ≫ g, F g, F(α ≫ g) ≅ Fα ≫ Fg)` from
`Maps(t', t'')` to the pseudo-pullback `Maps(t, t'') ×_{Maps(Ft, Ft'')} Maps(Ft', Ft'')`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 11, §1.3.1.
Catalogue: rt-def-cocartesian-fibration-2. -/
@[simps]
def cocartesianComparison (F : T ⥤ᵖ S) {t t' : T} (α : t ⟶ t') (t'' : T) :
    (t' ⟶ t'') ⥤ (F.mapFunctor t t'') ⊡ (Bicategory.precomp (F.obj t'') (F.map α)) where
  obj g := ⟨α ≫ g, F.map g, F.mapComp α g⟩
  map η := ⟨Bicategory.whiskerLeft α η, F.map₂ η, by
    show F.map₂ (Bicategory.whiskerLeft α η) ≫ (F.mapComp α _).hom =
      (F.mapComp α _).hom ≫ Bicategory.whiskerLeft (F.map α) (F.map₂ η)
    simp only [Pseudofunctor.map₂_whisker_left, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]⟩
  map_id _ := by
    ext <;> simp only [Bicategory.whiskerLeft_id, id_fst, PrelaxFunctor.map₂_id, id_snd]
  map_comp _ _ := by
    ext <;> simp only [Bicategory.whiskerLeft_comp, comp_fst, PrelaxFunctor.map₂_comp, comp_snd]

/-- A 1-morphism `α : t ⟶ t'` is *2-coCartesian* for `F` (`F^{1&2-op}`-2-Cartesian): for every
`t''`, `Maps(t', t'') → Maps(t, t'') ×_{Maps(Ft, Ft'')} Maps(Ft', Ft'')` is an equivalence.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 11, §1.3.1.
Catalogue: rt-def-cocartesian-fibration-2. -/
def IsTwoCocartesian (F : T ⥤ᵖ S) {t t' : T} (α : t ⟶ t') : Prop :=
  ∀ t'', (F.cocartesianComparison α t'').IsEquivalence

/-- A 1-morphism `α : t ⟶ t'` is *1-coCartesian* for `F`: for every `t''` the comparison functor
`Maps(t', t'') → Maps(t, t'') ×_{Maps(Ft, Ft'')} Maps(Ft', Ft'')` is an equivalence on cores.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 11, §1.3.1.
Catalogue: rt-def-cocartesian-fibration-2. -/
def IsOneCocartesian (F : T ⥤ᵖ S) {t t' : T} (α : t ⟶ t') : Prop :=
  ∀ t'', (F.cocartesianComparison α t'').core.IsEquivalence

/-- A *2-coCartesian fibration* `F : T → S` (`F^{1&2-op}` is 2-Cartesian): every `β : F t → s'`
has, up to an equivalence `F t' ≃ s'`, a 2-coCartesian lift `α : t → t'` (`IsTwoCocartesian`);
every `Maps(t, t'') → Maps(Ft, Ft'')` is a Cartesian fibration in the iso-invariant sense
(`Functor.IsStreetFibered`); and whiskering on either side preserves Cartesian 2-morphisms.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 11, §1.3.1.
Catalogue: rt-def-cocartesian-fibration-2. -/
def IsTwoCocartesianFibration (F : T ⥤ᵖ S) : Prop :=
  (∀ (t : T) (s' : S) (β : F.obj t ⟶ s'), ∃ (t' : T) (α : t ⟶ t')
      (e : Bicategory.Equivalence (F.obj t') s'),
      F.IsTwoCocartesian α ∧ Nonempty (F.map α ≫ e.hom ≅ β)) ∧
    ∀ t t'' : T, (F.mapFunctor t t'').IsStreetFibered ∧ ∀ {g g' : t ⟶ t''} (η : g ⟶ g'),
      (F.mapFunctor t t'').IsStronglyCartesian ((F.mapFunctor t t'').map η) η →
        (∀ {t₀ : T} (f : t₀ ⟶ t), (F.mapFunctor t₀ t'').IsStronglyCartesian
          ((F.mapFunctor t₀ t'').map (Bicategory.whiskerLeft f η)) (Bicategory.whiskerLeft f η)) ∧
        ∀ {t₁ : T} (h : t'' ⟶ t₁), (F.mapFunctor t t₁).IsStronglyCartesian
          ((F.mapFunctor t t₁).map (Bicategory.whiskerRight η h)) (Bicategory.whiskerRight η h)

/-- A *1-coCartesian fibration* `F : T → S` (`F^{1&2-op}` is 1-Cartesian): the underlying
(∞,1)-functor is a coCartesian fibration (1-coCartesian lifts, `IsOneCocartesian`), and every
`Maps(t, t'') → Maps(Ft, Ft'')` is a Cartesian fibration in spaces (a Cartesian fibration in the
iso-invariant sense, `Functor.IsStreetFibered`, all of whose 2-morphisms are Cartesian).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 11, §1.3.1.
Catalogue: rt-def-cocartesian-fibration-2. -/
def IsOneCocartesianFibration (F : T ⥤ᵖ S) : Prop :=
  (∀ (t : T) (s' : S) (β : F.obj t ⟶ s'), ∃ (t' : T) (α : t ⟶ t')
      (e : Bicategory.Equivalence (F.obj t') s'),
      F.IsOneCocartesian α ∧ Nonempty (F.map α ≫ e.hom ≅ β)) ∧
    ∀ t t'' : T, (F.mapFunctor t t'').IsStreetFibered ∧ ∀ {g g' : t ⟶ t''} (η : g ⟶ g'),
      (F.mapFunctor t t'').IsStronglyCartesian ((F.mapFunctor t t'').map η) η

end CategoryTheory.Pseudofunctor

namespace SSet

namespace DGCatCont

variable {A : SSet.{u}} {μ : MonoidalData A}

/-- A *balanced functor* `G : C × D → E` over `A` (symmetric, with braiding `σ`): exact
and continuous in each variable, with a balancing `G(a · c, d) ≃ G(c, a · d)` (data).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 1, §8.3.4, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-2-category-module-categories. -/
structure BalancedFunctor (σ : μ.SymmetricData) (C D : DGCatCont.{w, u} A μ) (E : SSet.{u}) where
  /-- The functor `G : C × D → E`. -/
  functor : C.carrier ⊗ D.carrier ⟶ E
  continuousExact_left (d : D.carrier _⦋0⦌) :
    IsContinuousExact.{w} (lift (𝟙 C.carrier) (const d) ≫ functor)
  continuousExact_right (c : C.carrier _⦋0⦌) :
    IsContinuousExact.{w} (lift (const c) (𝟙 D.carrier) ≫ functor)
  /-- The balancing `G(a · c, d) → G(c, a · d)`. -/
  balancing : ComplementaryLemmas.Balancing σ C.action D.action functor

/-- An equivalence `H : (v · c) ⊠ d ≃ v · (c ⊠ d)`, natural in `v`, `c` and `d`, makes the
balanced functor `c ⊠ d` *linear* over `A`: it respects the unit and the tensor product of `A`, and
the balancing.  So it fixes the associativity of the action of `A` on the objects `c ⊠ d` of `P`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 1, §8.3.4, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-2-category-module-categories. -/
structure BalancedFunctor.IsLinear {σ : μ.SymmetricData} {C D P : DGCatCont.{w, u} A μ}
    (pair : BalancedFunctor σ C D P.carrier)
    (H : Homotopy ((α_ A C.carrier D.carrier).inv ≫ C.action.act ▷ D.carrier ≫ pair.functor)
      (A ◁ pair.functor ≫ P.action.act)) : Prop where
  /-- It is an equivalence. -/
  invertible : H.ComponentwiseInvertible
  /-- `(1 · c) ⊠ d → 1 · (c ⊠ d) → c ⊠ d` is the transformation given by `1 · c → c`. -/
  unit {K : SSet.{u}} (c : K ⟶ C.carrier) (d : K ⟶ D.carrier) :
    IsCompositeTransformation (lift (const μ.unit) (lift c d) ▷ Δ[1] ≫ H.h)
      ((lift c d ≫ pair.functor) ▷ Δ[1] ≫ P.action.unitor.h)
      (lift (c ▷ Δ[1] ≫ C.action.unitor.h) (fst K Δ[1] ≫ d) ≫ pair.functor)
  /-- `((v ⊗ w) · c) ⊠ d → (v · (w · c)) ⊠ d → v · ((w · c) ⊠ d) → v · (w · (c ⊠ d))` and
  `((v ⊗ w) · c) ⊠ d → (v ⊗ w) · (c ⊠ d) → v · (w · (c ⊠ d))` agree. -/
  tensor {K : SSet.{u}} (v w : K ⟶ A) (c : K ⟶ C.carrier) (d : K ⟶ D.carrier) :
    ∃ p r : K ⊗ Δ[1] ⟶ P.carrier,
      IsCompositeTransformation
        (lift (lift v (lift w c) ▷ Δ[1] ≫ C.action.associator.h) (fst K Δ[1] ≫ d) ≫ pair.functor)
        (lift v (lift (lift w c ≫ C.action.act) d) ▷ Δ[1] ≫ H.h) p ∧
      IsCompositeTransformation p
        (lift (fst K Δ[1] ≫ v) (lift w (lift c d) ▷ Δ[1] ≫ H.h) ≫ P.action.act) r ∧
      IsCompositeTransformation (lift (lift v w ≫ μ.tensor) (lift c d) ▷ Δ[1] ≫ H.h)
        (lift v (lift w (lift c d ≫ pair.functor)) ▷ Δ[1] ≫ P.action.associator.h) r
  /-- `((v ⊗ w) · c) ⊠ d → (v · (w · c)) ⊠ d → v · ((w · c) ⊠ d) → v · (c ⊠ (w · d))` and
  `((v ⊗ w) · c) ⊠ d → (w · (v · c)) ⊠ d → (v · c) ⊠ (w · d) → v · (c ⊠ (w · d))` agree. -/
  balancing {K : SSet.{u}} (v w : K ⟶ A) (c : K ⟶ C.carrier) (d : K ⟶ D.carrier) :
    ∃ p q r s : K ⊗ Δ[1] ⟶ P.carrier,
      IsCompositeTransformation
        (lift (lift v (lift w c) ▷ Δ[1] ≫ C.action.associator.h) (fst K Δ[1] ≫ d) ≫ pair.functor)
        (lift v (lift (lift w c ≫ C.action.act) d) ▷ Δ[1] ≫ H.h) p ∧
      IsCompositeTransformation p
        (lift (fst K Δ[1] ≫ v) (lift w (lift c d) ▷ Δ[1] ≫ pair.balancing.hom.h) ≫
          P.action.act) r ∧
      IsCompositeTransformation
        (lift (lift (lift w v ▷ Δ[1] ≫ σ.braiding.h) (fst K Δ[1] ≫ c) ≫ C.action.act)
          (fst K Δ[1] ≫ d) ≫ pair.functor)
        (lift (lift w (lift v c) ▷ Δ[1] ≫ C.action.associator.h) (fst K Δ[1] ≫ d) ≫ pair.functor)
        q ∧
      IsCompositeTransformation q
        (lift w (lift (lift v c ≫ C.action.act) d) ▷ Δ[1] ≫ pair.balancing.hom.h) s ∧
      IsCompositeTransformation s
        (lift v (lift c (lift w d ≫ D.action.act)) ▷ Δ[1] ≫ H.h) r

/-- The balanced functor `pair : C × D → P` exhibits the `A`-module category `P` as
`C ⊗_A D`: `pair` is `A`-linear, and it is universal among the balanced functors to stable
cocomplete ∞-categories.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 1, §8.3.4, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-2-category-module-categories. -/
structure IsRelativeTensorProduct (σ : μ.SymmetricData) (C D P : DGCatCont.{w, u} A μ)
    (pair : BalancedFunctor σ C D P.carrier) : Prop where
  linear : ∃ H, pair.IsLinear H
  universal : pair.balancing.IsUniversal (fun E => IsStable E ∧ IsCocomplete.{w} E)
    fun _ _ F => IsContinuousExact.{w} F

/-- `A` as a module over itself, by its regular action `a · b = a ⊗ b`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 1, §8.3.4, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-2-category-module-categories. -/
def regular (hA : CocompleteSymmetricMonoidal.{w} A) (hst : IsStable A) :
    DGCatCont.{w, u} A hA.monoidal where
  carrier := A
  isStable := hst
  isCocomplete := hA.isCocomplete
  action := ⟨hA.monoidal.tensor, hA.monoidal.associator, hA.monoidal.leftUnitor,
    ⟨hA.monoidal.invertible.1, hA.monoidal.invertible.2.1⟩⟩
  continuous_left c := hA.continuous_tensorRight c
  continuous_right v := hA.continuous_tensorLeft v

/-- The symmetric monoidal (∞,2)-category `(A-mod^{St,cocmpl}_cont)^{2-Cat}`, for `A` stable
symmetric monoidal: a Γ-object `S` of (∞,2)-categories (one universe up) whose objects over `⟨1⟩`
are labelled onto the `A`-module categories; whose 1-morphisms act by functors, compatibly with
composition (2-simplices) and identities (degeneracies) up to natural equivalence; whose mapping
categories are equivalent to the categories of continuous functors `functCont` between the
labelling module categories, compatibly with these functors; whose unit (the image of
`⟨0⟩ → ⟨1⟩`) is `A` with its regular action; and whose tensor (the image of `φ_⟨2⟩`) is the
relative tensor product `⊗_A`, by a chosen universal balanced functor at each object over `⟨2⟩`,
sending a 1-morphism over `⟨2⟩` to the functor its two components induce on `⊗_A` and the swap
of `⟨2⟩` to the swap of the two factors (up to natural equivalence).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Ch. 1, §8.3.4, unnumbered.
Catalogue: rt-con-symmetric-monoidal-structure-2-category-module-categories. -/
structure ModuleTwoCategory (hA : CocompleteSymmetricMonoidal.{w} A) extends
    SymmetricMonoidalInfinityTwoCategory.{u + 1} where
  isStable : IsStable A
  /-- The `A`-module category labelling an object over `⟨1⟩`. -/
  obj : ((toGammaObject.obj (FinPointed.of 1)) _⦋0⦌) _⦋0⦌ → DGCatCont.{w, u} A hA.monoidal
  obj_surjective : Function.Surjective obj
  /-- The equivalence from `Maps(x, y)` to the category of continuous functors
`functCont (obj x) (obj y)`. -/
  maps (x y) : (toGammaObject.obj (FinPointed.of 1)).homCategory x y ⟶
    SSet.uliftFunctor.{u + 1}.obj (functCont.{w} (obj x) (obj y)).toSSet
  isCategoricalEquivalence_maps (x y) : IsCategoricalEquivalence (maps x y)
  /-- The functor `obj x ⟶ obj y` of a 1-morphism `f : x → y`. -/
  functorOf {x y} (f : ((toGammaObject.obj (FinPointed.of 1)) _⦋1⦌) _⦋0⦌)
    (_ : ((toGammaObject.obj (FinPointed.of 1)).δ 1).app _ f = x)
    (_ : ((toGammaObject.obj (FinPointed.of 1)).δ 0).app _ f = y) :
    (obj x).carrier ⟶ (obj y).carrier
  maps_functorOf {x y} (v : ((toGammaObject.obj (FinPointed.of 1)).homCategory x y) _⦋0⦌)
    (h₁ : ((toGammaObject.obj (FinPointed.of 1)).δ 1).app _ ((comma.toProd _ _).app _ v).1 = x)
    (h₀ : ((toGammaObject.obj (FinPointed.of 1)).δ 0).app _ ((comma.toProd _ _).app _ v).1 = y) :
    ∃ H : Homotopy (oplaxLinearFunctors.functor ((maps x y).app _ v).down.1)
      (functorOf _ h₁ h₀), H.ComponentwiseInvertible
  functorOf_comp (τ : ((toGammaObject.obj (FinPointed.of 1)) _⦋2⦌) _⦋0⦌) {x y z}
    (h₂₁ : ((toGammaObject.obj (FinPointed.of 1)).δ 1).app _
      (((toGammaObject.obj (FinPointed.of 1)).δ 2).app _ τ) = x)
    (h₂₀ : ((toGammaObject.obj (FinPointed.of 1)).δ 0).app _
      (((toGammaObject.obj (FinPointed.of 1)).δ 2).app _ τ) = y)
    (h₀₁ : ((toGammaObject.obj (FinPointed.of 1)).δ 1).app _
      (((toGammaObject.obj (FinPointed.of 1)).δ 0).app _ τ) = y)
    (h₀₀ : ((toGammaObject.obj (FinPointed.of 1)).δ 0).app _
      (((toGammaObject.obj (FinPointed.of 1)).δ 0).app _ τ) = z)
    (h₁₁ : ((toGammaObject.obj (FinPointed.of 1)).δ 1).app _
      (((toGammaObject.obj (FinPointed.of 1)).δ 1).app _ τ) = x)
    (h₁₀ : ((toGammaObject.obj (FinPointed.of 1)).δ 0).app _
      (((toGammaObject.obj (FinPointed.of 1)).δ 1).app _ τ) = z) :
    ∃ H : Homotopy (functorOf _ h₂₁ h₂₀ ≫ functorOf _ h₀₁ h₀₀) (functorOf _ h₁₁ h₁₀),
      H.ComponentwiseInvertible
  functorOf_id (x : ((toGammaObject.obj (FinPointed.of 1)) _⦋0⦌) _⦋0⦌)
    (h₁ : ((toGammaObject.obj (FinPointed.of 1)).δ 1).app _
      (((toGammaObject.obj (FinPointed.of 1)).σ 0).app _ x) = x)
    (h₀ : ((toGammaObject.obj (FinPointed.of 1)).δ 0).app _
      (((toGammaObject.obj (FinPointed.of 1)).σ 0).app _ x) = x) :
    ∃ H : Homotopy (functorOf _ h₁ h₀) (𝟙 _), H.ComponentwiseInvertible
  unit (z : ((toGammaObject.obj (FinPointed.of 0)) _⦋0⦌) _⦋0⦌) :
    ∃ e : (functCont.{w} (obj (((toGammaObject.map (FinPointed.fold 0)).app (op ⦋0⦌)).app
      (op ⦋0⦌) z)) (regular hA isStable)).toSSet _⦋0⦌,
      IsCategoricalEquivalence (oplaxLinearFunctors.functor e.1)
  /-- The balanced functor `ρ¹z × ρ²z → φ_⟨2⟩ z` of an object `z` over `⟨2⟩`. -/
  pairOf (z : ((toGammaObject.obj (FinPointed.of 2)) _⦋0⦌) _⦋0⦌) : BalancedFunctor hA.symmetric
    (obj (((toGammaObject.map (FinPointed.proj 2 0)).app (op ⦋0⦌)).app (op ⦋0⦌) z))
    (obj (((toGammaObject.map (FinPointed.proj 2 1)).app (op ⦋0⦌)).app (op ⦋0⦌) z))
    (obj (((toGammaObject.map (FinPointed.fold 2)).app (op ⦋0⦌)).app (op ⦋0⦌) z)).carrier
  isRelativeTensorProduct (z : ((toGammaObject.obj (FinPointed.of 2)) _⦋0⦌) _⦋0⦌) :
    IsRelativeTensorProduct hA.symmetric _ _ _ (pairOf z)
  tensor_map (w : ((toGammaObject.obj (FinPointed.of 2)) _⦋1⦌) _⦋0⦌) {z z'}
    (_ : ((toGammaObject.obj (FinPointed.of 2)).δ 1).app _ w = z)
    (_ : ((toGammaObject.obj (FinPointed.of 2)).δ 0).app _ w = z')
    (hf₁ : ((toGammaObject.obj (FinPointed.of 1)).δ 1).app _
      (((toGammaObject.map (FinPointed.fold 2)).app (op ⦋1⦌)).app (op ⦋0⦌) w) =
        ((toGammaObject.map (FinPointed.fold 2)).app (op ⦋0⦌)).app (op ⦋0⦌) z)
    (hf₀ : ((toGammaObject.obj (FinPointed.of 1)).δ 0).app _
      (((toGammaObject.map (FinPointed.fold 2)).app (op ⦋1⦌)).app (op ⦋0⦌) w) =
        ((toGammaObject.map (FinPointed.fold 2)).app (op ⦋0⦌)).app (op ⦋0⦌) z')
    (ha₁ : ((toGammaObject.obj (FinPointed.of 1)).δ 1).app _
      (((toGammaObject.map (FinPointed.proj 2 0)).app (op ⦋1⦌)).app (op ⦋0⦌) w) =
        ((toGammaObject.map (FinPointed.proj 2 0)).app (op ⦋0⦌)).app (op ⦋0⦌) z)
    (ha₀ : ((toGammaObject.obj (FinPointed.of 1)).δ 0).app _
      (((toGammaObject.map (FinPointed.proj 2 0)).app (op ⦋1⦌)).app (op ⦋0⦌) w) =
        ((toGammaObject.map (FinPointed.proj 2 0)).app (op ⦋0⦌)).app (op ⦋0⦌) z')
    (hb₁ : ((toGammaObject.obj (FinPointed.of 1)).δ 1).app _
      (((toGammaObject.map (FinPointed.proj 2 1)).app (op ⦋1⦌)).app (op ⦋0⦌) w) =
        ((toGammaObject.map (FinPointed.proj 2 1)).app (op ⦋0⦌)).app (op ⦋0⦌) z)
    (hb₀ : ((toGammaObject.obj (FinPointed.of 1)).δ 0).app _
      (((toGammaObject.map (FinPointed.proj 2 1)).app (op ⦋1⦌)).app (op ⦋0⦌) w) =
        ((toGammaObject.map (FinPointed.proj 2 1)).app (op ⦋0⦌)).app (op ⦋0⦌) z') :
    ∃ H : Homotopy ((pairOf z).functor ≫ functorOf _ hf₁ hf₀)
      ((functorOf _ ha₁ ha₀ ⊗ₘ functorOf _ hb₁ hb₀) ≫ (pairOf z').functor),
      H.ComponentwiseInvertible
  tensor_symm (z : ((toGammaObject.obj (FinPointed.of 2)) _⦋0⦌) _⦋0⦌)
    (h₁ : ((toGammaObject.map (FinPointed.proj 2 0)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((toGammaObject.map (FinPointed.ofPartial fun i : Fin 2 => some i.rev)).app
        (op ⦋0⦌)).app (op ⦋0⦌) z) =
          ((toGammaObject.map (FinPointed.proj 2 1)).app (op ⦋0⦌)).app (op ⦋0⦌) z)
    (h₂ : ((toGammaObject.map (FinPointed.proj 2 1)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((toGammaObject.map (FinPointed.ofPartial fun i : Fin 2 => some i.rev)).app
        (op ⦋0⦌)).app (op ⦋0⦌) z) =
          ((toGammaObject.map (FinPointed.proj 2 0)).app (op ⦋0⦌)).app (op ⦋0⦌) z)
    (h₀ : ((toGammaObject.map (FinPointed.fold 2)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((toGammaObject.map (FinPointed.ofPartial fun i : Fin 2 => some i.rev)).app
        (op ⦋0⦌)).app (op ⦋0⦌) z) =
          ((toGammaObject.map (FinPointed.fold 2)).app (op ⦋0⦌)).app (op ⦋0⦌) z) :
    ∃ H : Homotopy (pairOf (((toGammaObject.map (FinPointed.ofPartial fun i : Fin 2 =>
        some i.rev)).app (op ⦋0⦌)).app (op ⦋0⦌) z)).functor
      (eqToHom (by rw [h₁, h₂]) ≫ (β_ _ _).hom ≫ (pairOf z).functor ≫ eqToHom (by rw [h₀])),
      H.ComponentwiseInvertible

end DGCatCont

end SSet
