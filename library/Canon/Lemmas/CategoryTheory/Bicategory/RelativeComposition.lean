/-
The idempotent of a pair of modules over a separable monad in a bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monad.Bimodule
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The idempotent of a pair of modules over a separable monad

For a section `Δ` of the multiplication of a monad `p`, a module `N` with `p` on the codomain
side and a module `M` with `p` on the domain side, the 2-morphism `relIdem Δ N M` of `N ≫ M` is
an idempotent that coequalises the two actions of `p` and fixes every 2-morphism that does. It
is natural in both modules and commutes with composition by 1-morphisms on either side. These
facts are what the composition of bimodules in the idempotent completion rests on.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {x y b : B} {p : b ⟶ b} [MonObj p]


/-- The section of a separable monad is determined by the 2-morphism `Δ · u : 1 ⇒ P ∘ P`: it
is that 2-morphism followed by the multiplication on the domain side. -/
theorem SeparabilitySection.whiskerLeft_unit_sec (Δ : SeparabilitySection p) :
    p ◁ monadUnit p ≫ p ◁ Δ.sec ≫ (α_ p p p).inv ≫ monadMul p ▷ p = (ρ_ p).hom ≫ Δ.sec := by
  have h : p ◁ monadUnit p ≫ monadMul p = (ρ_ p).hom := MonObj.mul_one p
  rw [← Δ.mul_sec_dom, reassoc_of% h]

/-- The same with the multiplication on the codomain side. -/
theorem SeparabilitySection.unit_whiskerRight_sec (Δ : SeparabilitySection p) :
    monadUnit p ▷ p ≫ Δ.sec ▷ p ≫ (α_ p p p).hom ≫ p ◁ monadMul p = (λ_ p).hom ≫ Δ.sec := by
  have h : monadUnit p ▷ p ≫ monadMul p = (λ_ p).hom := MonObj.one_mul p
  rw [← Δ.mul_sec_cod, reassoc_of% h]

/-- The idempotent `e` of a pair of modules does not see on which of the two modules the monad
acts: it coequalises the two actions `M ∘ P ∘ N ⇒ M ∘ N`. -/
theorem relIdem_coequalizes (Δ : SeparabilitySection p) (N : MonadLMod x p)
    (M : MonadRMod p y) :
    (α_ N.X p M.X).inv ≫ N.actCod ▷ M.X ≫ relIdem Δ N M = N.X ◁ M.actDom ≫ relIdem Δ N M := by
  have hL : (α_ N.X p M.X).inv ≫ N.actCod ▷ M.X ≫ relIdem Δ N M =
      N.X ◁ (Δ.sec ▷ M.X) ≫ N.X ◁ (α_ p p M.X).hom ≫ (α_ N.X p (p ≫ M.X)).inv ≫
        N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
    calc _ = (α_ N.X p M.X).inv ≫ N.actCod ▷ M.X ≫
          N.X ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
          (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
          rw [relIdem]; simp only [whiskerLeft_comp, Category.assoc]
      _ = (α_ N.X p M.X).inv ≫
          (N.X ≫ p) ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫
            (α_ p p M.X).hom) ≫ N.actCod ▷ (p ≫ (p ≫ M.X)) ≫
          (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
          rw [whisker_exchange_assoc]
      _ = (α_ N.X p M.X).inv ≫
          (N.X ≫ p) ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫
            (α_ p p M.X).hom) ≫ (α_ (N.X ≫ p) p (p ≫ M.X)).inv ≫
          ((α_ N.X p p).hom ≫ (α_ N.X p p).inv ≫ N.actCod ▷ p ≫ N.actCod) ▷ (p ≫ M.X) ≫
          N.X ◁ M.actDom := by bicategory
      _ = (α_ N.X p M.X).inv ≫
          (N.X ≫ p) ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫
            (α_ p p M.X).hom) ≫ (α_ (N.X ≫ p) p (p ≫ M.X)).inv ≫
          ((α_ N.X p p).hom ≫ N.X ◁ monadMul p ≫ N.actCod) ▷ (p ≫ M.X) ≫
          N.X ◁ M.actDom := by rw [← N.actCod_assoc]
      _ = N.X ◁ (((ρ_ p).inv ≫ p ◁ monadUnit p ≫ p ◁ Δ.sec ≫ (α_ p p p).inv ≫
          monadMul p ▷ p) ▷ M.X) ≫ N.X ◁ (α_ p p M.X).hom ≫ (α_ N.X p (p ≫ M.X)).inv ≫
          N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by bicategory
      _ = _ := by rw [Δ.whiskerLeft_unit_sec]; bicategory
  have hR : N.X ◁ M.actDom ≫ relIdem Δ N M =
      N.X ◁ (Δ.sec ▷ M.X) ≫ N.X ◁ (α_ p p M.X).hom ≫ (α_ N.X p (p ≫ M.X)).inv ≫
        N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
    calc _ = N.X ◁ (M.actDom ≫ (λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫
          (α_ p p M.X).hom) ≫
          (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
          rw [relIdem]; simp only [whiskerLeft_comp, Category.assoc]
      _ = N.X ◁ ((λ_ (p ≫ M.X)).inv ≫ monadUnit p ▷ (p ≫ M.X) ≫ Δ.sec ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom ≫ p ◁ p ◁ M.actDom) ≫
          (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
          rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
            whisker_exchange_assoc, associator_naturality_right]
      _ = N.X ◁ ((λ_ (p ≫ M.X)).inv ≫ monadUnit p ▷ (p ≫ M.X) ≫ Δ.sec ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom) ≫ (α_ N.X p (p ≫ (p ≫ M.X))).inv ≫
          (N.X ≫ p) ◁ (p ◁ M.actDom) ≫ N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
          bicategory
      _ = N.X ◁ ((λ_ (p ≫ M.X)).inv ≫ monadUnit p ▷ (p ≫ M.X) ≫ Δ.sec ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom) ≫ (α_ N.X p (p ≫ (p ≫ M.X))).inv ≫
          N.actCod ▷ (p ≫ (p ≫ M.X)) ≫ N.X ◁ (p ◁ M.actDom) ≫ N.X ◁ M.actDom := by
          rw [whisker_exchange_assoc]
      _ = N.X ◁ ((λ_ (p ≫ M.X)).inv ≫ monadUnit p ▷ (p ≫ M.X) ≫ Δ.sec ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom) ≫ (α_ N.X p (p ≫ (p ≫ M.X))).inv ≫
          N.actCod ▷ (p ≫ (p ≫ M.X)) ≫
          N.X ◁ ((α_ p p M.X).inv ≫ (α_ p p M.X).hom ≫ p ◁ M.actDom ≫ M.actDom) := by
          bicategory
      _ = N.X ◁ ((λ_ (p ≫ M.X)).inv ≫ monadUnit p ▷ (p ≫ M.X) ≫ Δ.sec ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom) ≫ (α_ N.X p (p ≫ (p ≫ M.X))).inv ≫
          N.actCod ▷ (p ≫ (p ≫ M.X)) ≫
          N.X ◁ ((α_ p p M.X).inv ≫ monadMul p ▷ M.X ≫ M.actDom) := by
          rw [← M.mul_actDom]
      _ = N.X ◁ ((λ_ (p ≫ M.X)).inv ≫ monadUnit p ▷ (p ≫ M.X) ≫ Δ.sec ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom) ≫ (α_ N.X p (p ≫ (p ≫ M.X))).inv ≫
          N.actCod ▷ (p ≫ (p ≫ M.X)) ≫
          N.X ◁ ((α_ p p M.X).inv ≫ monadMul p ▷ M.X) ≫ N.X ◁ M.actDom := by
          bicategory
      _ = N.X ◁ ((λ_ (p ≫ M.X)).inv ≫ monadUnit p ▷ (p ≫ M.X) ≫ Δ.sec ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom) ≫ (α_ N.X p (p ≫ (p ≫ M.X))).inv ≫
          (N.X ≫ p) ◁ ((α_ p p M.X).inv ≫ monadMul p ▷ M.X) ≫
          N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by
          rw [whisker_exchange_assoc]
      _ = N.X ◁ (((λ_ p).inv ≫ monadUnit p ▷ p ≫ Δ.sec ▷ p ≫ (α_ p p p).hom ≫
          p ◁ monadMul p) ▷ M.X) ≫ N.X ◁ (α_ p p M.X).hom ≫ (α_ N.X p (p ≫ M.X)).inv ≫
          N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ M.actDom := by bicategory
      _ = _ := by rw [Δ.unit_whiskerRight_sec]; bicategory
  rw [hL, hR]

/-- The idempotent `e` fixes every 2-morphism out of `M ∘ N` that coequalises the two actions
of the monad. -/
theorem relIdem_comp_eq_self (Δ : SeparabilitySection p) (N : MonadLMod x p)
    (M : MonadRMod p y) {Z : x ⟶ y} (g : N.X ≫ M.X ⟶ Z)
    (hg : (α_ N.X p M.X).inv ≫ N.actCod ▷ M.X ≫ g = N.X ◁ M.actDom ≫ g) :
    relIdem Δ N M ≫ g = g := by
  have inner : (λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom ≫
      p ◁ M.actDom ≫ M.actDom = 𝟙 M.X := by
    rw [← M.mul_actDom, ← comp_whiskerRight_assoc Δ.sec (monadMul p), Δ.sec_mul,
      id_whiskerRight, Category.id_comp, M.one_actDom]
  unfold relIdem
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc, hg]
  simp only [← whiskerLeft_comp_assoc]
  rw [inner, whiskerLeft_id, Category.id_comp]

/-- The 2-morphism `e` of the source is an idempotent. -/
theorem relIdem_idem (Δ : SeparabilitySection p) (N : MonadLMod x p)
    (M : MonadRMod p y) : relIdem Δ N M ≫ relIdem Δ N M = relIdem Δ N M :=
  relIdem_comp_eq_self Δ N M _ (relIdem_coequalizes Δ N M)


/-- The idempotent is natural in the module with the monad on the codomain side. -/
theorem relIdem_naturality_left (Δ : SeparabilitySection p) {N N' : MonadLMod x p} (θ : N ⟶ N')
    (M : MonadRMod p y) :
    relIdem Δ N M ≫ θ.hom ▷ M.X = θ.hom ▷ M.X ≫ relIdem Δ N' M := by
  symm
  calc θ.hom ▷ M.X ≫ relIdem Δ N' M
      = θ.hom ▷ M.X ≫
          N'.X ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
          (α_ N'.X p (p ≫ M.X)).inv ≫ N'.actCod ▷ (p ≫ M.X) ≫ N'.X ◁ M.actDom := by
        rw [relIdem]; simp only [whiskerLeft_comp, Category.assoc]
    _ = N.X ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
          θ.hom ▷ (p ≫ (p ≫ M.X)) ≫
          (α_ N'.X p (p ≫ M.X)).inv ≫ N'.actCod ▷ (p ≫ M.X) ≫ N'.X ◁ M.actDom := by
        rw [whisker_exchange_assoc]
    _ = N.X ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
          (α_ N.X p (p ≫ M.X)).inv ≫ (θ.hom ▷ p ≫ N'.actCod) ▷ (p ≫ M.X) ≫
          N'.X ◁ M.actDom := by bicategory
    _ = N.X ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
          (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X) ≫
          (θ.hom ▷ (p ≫ M.X) ≫ N'.X ◁ M.actDom) := by
        rw [← θ.comm]; simp only [comp_whiskerRight, Category.assoc]
    _ = relIdem Δ N M ≫ θ.hom ▷ M.X := by
        rw [← whisker_exchange, relIdem]; simp only [whiskerLeft_comp, Category.assoc]

/-- The idempotent is natural in the module with the monad on the domain side. -/
theorem relIdem_naturality_right (Δ : SeparabilitySection p) (N : MonadLMod x p)
    {M M' : MonadRMod p y} (θ : M ⟶ M') :
    relIdem Δ N M ≫ N.X ◁ θ.hom = N.X ◁ θ.hom ≫ relIdem Δ N M' := by
  calc relIdem Δ N M ≫ N.X ◁ θ.hom
      = N.X ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
          (α_ N.X p (p ≫ M.X)).inv ≫ N.actCod ▷ (p ≫ M.X) ≫
          N.X ◁ (M.actDom ≫ θ.hom) := by
        rw [relIdem]; simp only [whiskerLeft_comp, Category.assoc]
    _ = N.X ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
          (α_ N.X p (p ≫ M.X)).inv ≫ (N.actCod ▷ (p ≫ M.X) ≫ N.X ◁ p ◁ θ.hom) ≫
          N.X ◁ M'.actDom := by
        rw [θ.comm]; simp only [whiskerLeft_comp, Category.assoc]
    _ = N.X ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom ≫
          p ◁ p ◁ θ.hom) ≫
          (α_ N.X p (p ≫ M'.X)).inv ≫ N.actCod ▷ (p ≫ M'.X) ≫ N.X ◁ M'.actDom := by
        rw [← whisker_exchange]; bicategory
    _ = N.X ◁ (θ.hom ≫ (λ_ M'.X).inv ≫ monadUnit p ▷ M'.X ≫ Δ.sec ▷ M'.X ≫
          (α_ p p M'.X).hom) ≫
          (α_ N.X p (p ≫ M'.X)).inv ≫ N.actCod ▷ (p ≫ M'.X) ≫ N.X ◁ M'.actDom := by
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
          associator_naturality_right]
    _ = N.X ◁ θ.hom ≫ relIdem Δ N M' := by
        rw [relIdem]; simp only [whiskerLeft_comp, Category.assoc]

/-- Composing the first module with a 1-morphism before it whiskers the idempotent. -/
theorem relIdem_compFunctor_left (Δ : SeparabilitySection p) (N : MonadLMod x p)
    (M : MonadRMod p y) {z : B} (f : z ⟶ x) :
    relIdem Δ ((N.compFunctor z).obj f) M =
      (α_ f N.X M.X).hom ≫ f ◁ relIdem Δ N M ≫ (α_ f N.X M.X).inv := by
  simp only [relIdem, MonadLMod.compFunctor_obj_actCod]
  bicategory

/-- Composing the second module with a 1-morphism after it whiskers the idempotent. -/
theorem relIdem_compFunctor_right (Δ : SeparabilitySection p) (N : MonadLMod x p)
    (M : MonadRMod p y) {z : B} (f : y ⟶ z) :
    relIdem Δ N ((M.compFunctor z).obj f) =
      (α_ N.X M.X f).inv ≫ relIdem Δ N M ▷ f ≫ (α_ N.X M.X f).hom := by
  simp only [relIdem, MonadRMod.compFunctor_obj_actDom]
  bicategory

end CategoryTheory.Bicategory
