import Canon.Lemmas.CategoryTheory.Monoidal.ConvolutionFunctor
import Canon.Lemmas.CategoryTheory.Monoidal.PulledExterior
import Canon.Lemmas.CategoryTheory.Monoidal.PushProducts

/-!
# Products of pushforwards as functors

Let `D` have the convolution product of the objects over a commutative monoid object `U`, and let
all objects over two bases have pushforwards in `D`.  Then the convolution product of two
pushforwards is the pushforward from any product of the bases, naturally in both objects.  The
bijections between morphisms that couniversal arrows give are natural as well.

## Main results

* `CategoryTheory.exists_pushFunctor_prodIso`: products of pushforwards.
* `CategoryTheory.couniversalEquiv_pushFunctor_map_comp`: couniversal arrows.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open Limits MonoidalCategory CartesianMonoidalCategory GradedSystem TensorPullback

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U A B V : S} {t : V ⟶ A} {t₁ : V ⟶ B} {m : V ⟶ U}

/-- Pullbacks of arrows from exterior products along identities. -/
theorem TensorPullback.pullExterior_id (ht : 𝟙 V ≫ t = t ≫ 𝟙 A) (ht₁ : 𝟙 V ≫ t₁ = t₁ ≫ 𝟙 B)
    {c c' : 𝒜 A} {a a' : 𝒜 B} (f : c ⟶ c') (f₁ : a ⟶ a') (w : 𝟙 V ≫ m = m) {z : 𝒜 U}
    (θ : (F.map t).obj c' ⊗ (F.map t₁).obj a' ⟶ (F.map m).obj z) :
    pullExterior ht ht₁ (f ≫ (F.idIso c').hom) (f₁ ≫ (F.idIso a').hom) θ ((F.comp w).hom.app z) =
      ((F.map t).map f ⊗ₘ (F.map t₁).map f₁) ≫ θ := by
  have h := F.idIso_tensorHom_μ ((F.map t).obj c') ((F.map t₁).obj a')
  rw [pullExterior, squareArrow_idIso, squareArrow_idIso, ← tensorHom_comp_tensorHom,
    Category.assoc, reassoc_of% h, ← Category.assoc (F.idIso _).hom, idIso_naturality,
    Category.assoc, idIso_comp, Category.comp_id]

attribute [local instance] Hom.monoid Hom.commMonoid

variable [CartesianMonoidalCategory S] [MonObj U] {D : Type*} [Category* D] {E : D ⥤ 𝒜 U}
  {d : A ⟶ U} {b : B ⟶ U}

theorem pushEquiv_pushFunctor_map_comp [E.Full] [E.Faithful] (hA : ∀ c : 𝒜 A, HasPush F d c E)
    {c c' : 𝒜 A} (f : c ⟶ c') {N : D} (g : (pushFunctor hA).obj c' ⟶ N) :
    (hA c).pushEquiv N ((pushFunctor hA).map f ≫ g) = f ≫ (hA c').pushEquiv N g :=
  ((hA c).pushEquiv_comp ((pushFunctor hA).map f) g).trans
    ((((hA c).pushEquiv _).apply_symm_apply _ =≫ _).trans ((Category.assoc _ _ _).trans
      (f ≫= ((hA c').pushEquiv_apply g).symm)))

variable [BraidedCategory S] [IsCommMonObj U] [E.IsEquivalence] [HasConvolution F U]
  (hA : ∀ c : 𝒜 A, HasPush F d c E) (hB : ∀ a : 𝒜 B, HasPush F b a E)
  (hV : IsLimit (BinaryFan.mk t t₁)) (hm : (t ≫ d) * (t₁ ≫ b) = m) {c c' : 𝒜 A} {a a' : 𝒜 B}
  (f : c ⟶ c') (f₁ : a ⟶ a')

/-- Morphisms from products of pushforwards are natural in both objects. -/
theorem prodEquiv_pushFunctor_map_comp {N : D} :
    letI := convolution F E
    ∀ g : (pushFunctor hA).obj c' ⊗ (pushFunctor hB).obj a' ⟶ N,
      (hA c).prodEquiv (hB a) hV hm N (((pushFunctor hA).map f ⊗ₘ (pushFunctor hB).map f₁) ≫ g) =
        ((F.map t).map f ⊗ₘ (F.map t₁).map f₁) ≫ (hA c').prodEquiv (hB a') hV hm N g := by
  let := convolution F E
  intro g
  rw [pushFunctor_map, pushFunctor_map]
  have ht : 𝟙 V ≫ t = t ≫ 𝟙 A := by simp
  have ht₁ : 𝟙 V ≫ t₁ = t₁ ≫ 𝟙 B := by simp
  exact ((hA c).prodEquiv_pushMap_comp (hB a) hV hm (hA c') (hB a') hV hm (Category.id_comp d) _
    (Category.id_comp b) _ ht ht₁ g).trans (pullExterior_id ht ht₁ f f₁ _ _)

/-- **The bijections given by couniversal arrows** are natural in both objects. -/
theorem couniversalEquiv_pushFunctor_map_comp {M M' N : D}
    {θ : (F.map t).obj c ⊗ (F.map t₁).obj ((F.map b).obj (E.obj M)) ⟶ (F.map m).obj (E.obj N)}
    (hθ : Function.Bijective fun g : a ⟶ (F.map b).obj (E.obj M) => _ ◁ (F.map t₁).map g ≫ θ)
    {θ' : (F.map t).obj c' ⊗ (F.map t₁).obj ((F.map b).obj (E.obj M')) ⟶ (F.map m).obj (E.obj N)}
    (hθ' : Function.Bijective fun g : a' ⟶ (F.map b).obj (E.obj M') => _ ◁ (F.map t₁).map g ≫ θ')
    {ρ : M' ⟶ M}
    (hρ : _ ◁ (F.map t₁).map ((F.map b).map (E.map ρ)) ≫ θ = (F.map t).map f ▷ _ ≫ θ')
    (g : (pushFunctor hB).obj a' ⟶ M') :
    letI := convolution F E
    (hA c).couniversalEquiv (hB a) hV hm θ hθ ((pushFunctor hB).map f₁ ≫ g ≫ ρ) =
      ((pushFunctor hA).map f ⊗ₘ (pushFunctor hB).map f₁) ≫
        (hA c').couniversalEquiv (hB a') hV hm θ' hθ' g := by
  let := convolution F E
  refine ((hA c).prodEquiv (hB a) hV hm N).injective ?_
  refine ((hA c).prodEquiv_couniversalEquiv (hB a) hV hm θ hθ _).trans (Eq.trans ?_
    (prodEquiv_pushFunctor_map_comp hA hB hV hm f f₁ _).symm)
  rw [(hA c').prodEquiv_couniversalEquiv (hB a') hV hm θ' hθ' g]
  have h := (pushEquiv_pushFunctor_map_comp hB f₁ (g ≫ ρ)).trans
    (f₁ ≫= (hB a').pushEquiv_comp g ρ)
  rw [h]
  simp only [Functor.map_comp, whiskerLeft_comp, Category.assoc, hρ, tensorHom_def]
  rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]

include hV hm in
/-- **Products of pushforwards** are pushforwards from any product of the bases, naturally. -/
theorem exists_pushFunctor_prodIso (hW : ∀ c : 𝒜 V, HasPush F m c E) :
    letI := convolution F E
    ∃ e : ∀ c a, (pushFunctor hW).obj ((F.map t).obj c ⊗ (F.map t₁).obj a) ≅
        (pushFunctor hA).obj c ⊗ (pushFunctor hB).obj a, ∀ {c c' a a'} (f : c ⟶ c') (f₁ : a ⟶ a'),
      (pushFunctor hW).map ((F.map t).map f ⊗ₘ (F.map t₁).map f₁) ≫ (e c' a').hom =
        (e c a).hom ≫ ((pushFunctor hA).map f ⊗ₘ (pushFunctor hB).map f₁) := by
  let := convolution F E
  let x (c : 𝒜 A) (a : 𝒜 B) : (pushFunctor hW).obj ((F.map t).obj c ⊗ (F.map t₁).obj a) ⟶
      (pushFunctor hA).obj c ⊗ (pushFunctor hB).obj a :=
    ((hW _).pushEquiv _).symm ((hA c).prodEquiv (hB a) hV hm _ (𝟙 _))
  have hx {c a N} (g : (pushFunctor hA).obj c ⊗ (pushFunctor hB).obj a ⟶ N) :
      (hW _).pushEquiv N (x c a ≫ g) = (hA c).prodEquiv (hB a) hV hm N g := by
    refine ((hW _).pushEquiv_comp (x c a) g).trans ?_
    rw [Equiv.apply_symm_apply]
    exact ((hA c).prodEquiv_comp (hB a) hV hm (𝟙 _) g).symm.trans (congrArg _ (Category.id_comp g))
  have hx' c a : IsIso (x c a) := (isIso_iff_coyoneda_map_bijective _).2 fun N =>
    (((hW _).pushEquiv N).comp_bijective _).1
      ((funext fun g => hx g : _ ∘ _ = _) ▸ ((hA c).prodEquiv (hB a) hV hm N).bijective)
  refine ⟨fun c a => asIso (x c a), fun {c c' a a'} f f₁ => ((hW _).pushEquiv _).injective ?_⟩
  refine (pushEquiv_pushFunctor_map_comp hW _ _).trans (Eq.trans ?_ (hx _).symm)
  refine (_ ≫= Equiv.apply_symm_apply _ _).trans ?_
  exact (prodEquiv_pushFunctor_map_comp hA hB hV hm f f₁ _).symm.trans
    (congrArg _ (Category.comp_id _))

end CategoryTheory

end
