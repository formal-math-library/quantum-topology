/-
Horizontal composites of bimodule categories free of rank one over any middle category.
-/
import Canon.Lemmas.BraidedDualizability.FreeRelativeProduct
import Canon.Lemmas.PrTensor.BalancedExtension
import Canon.Lemmas.PrTensor.CentralTensorLinear
import Canon.Lemmas.PrTensor.CenteredUnit
import Canon.Lemmas.PrTensor.CompositeBalancedProduct
import Canon.Lemmas.TensorCat.KongZheng.EnvelopingAction
import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse
import Canon.PrTensor.HComposite

/-!
# Horizontal composites of free bimodule categories

A functor between two relative products that comes from module equivalences of the two factors
is an equivalence. So a horizontal composite, along any braided tensor category, of bimodule
categories with generators `m` and `n` has the generator `m ⊠ n`, on the left and on the right.

* `BraidedDualizability.isEquivalence_of_moduleEquivalences`
* `BraidedDualizability.hcomposite_left_generator_of_generators`,
  `hcomposite_right_generator_of_generators`
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u v

noncomputable section

namespace FreeHComposite

section Inverse

variable {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B]
variable {X : Type (u + 1)} [Category.{u} X] {M : Type (u + 1)} [Category.{u} M]

/-- The inverse of an equivalence that commutes with right actions commutes with them. -/
@[instance_reducible]
def invRightLinear [MonoidalRightAction B X] [MonoidalRightAction B M] (R : X ⥤ M)
    [R.Full] [R.Faithful] [R.RightLinear B] (S : M ⥤ X) (e : ∀ m, R.obj (S.obj m) ≅ m)
    (he : ∀ {m m' : M} (f : m ⟶ m'), R.map (S.map f) ≫ (e m').hom = (e m).hom ≫ f) :
    S.RightLinear B :=
  have he' : ∀ {m m' : M} (f : m ⟶ m'), f ≫ (e m').inv = (e m).inv ≫ R.map (S.map f) :=
    fun f => by simp [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, he f]
  TensorCat.rightLinearOfLineator S
    (fun m b => R.preimageIso (e (m ⊙ᵣ b) ≪≫
      { hom := (e m).inv ⊵ᵣ b
        inv := (e m).hom ⊵ᵣ b } ≪≫ Functor.RightLinear.μᵣIso R (S.obj m) b))
    (fun m b b' f => R.map_injective (by
      simp [reassoc_of% he, ← μᵣ_naturality_right, MonoidalRightAction.action_exchange_assoc]))
    (fun {m m'} f b => R.map_injective (by
      simp [reassoc_of% he, ← μᵣ_naturality_left]
      rw [← MonoidalRightAction.comp_actionHomLeft_assoc, he',
        MonoidalRightAction.comp_actionHomLeft_assoc]))
    (fun m b b' => R.map_injective (by
      simp [reassoc_of% he, ← μᵣ_naturality_left]))
    (fun m => R.map_injective (by
      simp [he']))

end Inverse

section Comparison

variable {k : Type u} [Field k] {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B]
variable {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
  [MonoidalRightAction B X]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction B Y]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

/-- Morphisms on both sides of a balancing that respect the actions commute with it. -/
theorem balancing_comparison (V : TensorCat.BalancedFunctor k B M N Q) {b : B}
    {x x₀ x₁ : M} {y y₀ y₁ : N} {a : x₀ ⟶ x} {a₁ : x₁ ⟶ x ⊙ᵣ b} {d : x₁ ⟶ x₀ ⊙ᵣ b}
    {a' : y₀ ⟶ y} {a₁' : y₁ ⟶ b ⊙ₗ y} {e : b ⊙ₗ y₀ ⟶ y₁} (hd : d ≫ a ⊵ᵣ b = a₁)
    (he : e ≫ a₁' = b ⊴ₗ a') :
    (V.functor.map d).app y₀ ≫ (V.balancing x₀ b y₀).hom ≫ (V.functor.obj x₀).map e ≫
        (V.functor.map a).app y₁ ≫ (V.functor.obj x).map a₁' =
      (V.functor.map a₁).app y₀ ≫ (V.functor.obj (x ⊙ᵣ b)).map a' ≫ (V.balancing x b y).hom := by
  have h := V.balancing_naturality a (𝟙 b) a'
  simp at h
  rw [(V.functor.map a).naturality_assoc, ← Functor.map_comp, he, ← h, ← hd, Functor.map_comp,
    NatTrans.comp_app, Category.assoc]

/-- A cocontinuous linear functor between two relative products that comes, compatibly with the
balancings, from equivalences of the factors that commute with the actions is an equivalence. -/
theorem _root_.BraidedDualizability.isEquivalence_of_moduleEquivalences
    {U : TensorCat.BalancedFunctor k B X Y P}
    (hU : IsRelativeDeligneKellyProduct k U) {V : TensorCat.BalancedFunctor k B M N Q}
    (hV : IsRelativeDeligneKellyProduct k V) (R : X ⥤ M) [R.IsEquivalence] [R.RightLinear B]
    (hR : IsCocontinuousLinear k R) (R' : Y ⥤ N) [R'.IsEquivalence] [R'.LeftLinear B]
    (hR' : IsCocontinuousLinear k R') {G : P ⥤ Q} (hG : IsCocontinuousLinear k G)
    (L : ∀ x y, G.obj ((U.functor.obj x).obj y) ≅ (V.functor.obj (R.obj x)).obj (R'.obj y))
    (hL₁ : ∀ x {y y'} (g : y ⟶ y'), G.map ((U.functor.obj x).map g) ≫ (L x y').hom =
      (L x y).hom ≫ (V.functor.obj (R.obj x)).map (R'.map g))
    (hL₂ : ∀ {x x'} (f : x ⟶ x') y, G.map ((U.functor.map f).app y) ≫ (L x' y).hom =
      (L x y).hom ≫ (V.functor.map (R.map f)).app (R'.obj y))
    (hL₃ : ∀ x b y, G.map (U.balancing x b y).hom ≫ (L x (b ⊙ₗ y)).hom =
      (L (x ⊙ᵣ b) y).hom ≫ (V.restrictBalancing R R' x b y).hom) :
    G.IsEquivalence := by
  let S : M ⥤ X := R.inv
  let S' : N ⥤ Y := R'.inv
  let ε : ∀ m, R.obj (S.obj m) ≅ m := fun m => R.asEquivalence.counitIso.app m
  let ε' : ∀ n, R'.obj (S'.obj n) ≅ n := fun n => R'.asEquivalence.counitIso.app n
  have hε : ∀ {m m'} (f : m ⟶ m'), R.map (S.map f) ≫ (ε m').hom = (ε m).hom ≫ f :=
    fun f => R.asEquivalence.counitIso.hom.naturality f
  have hε' : ∀ {n n'} (f : n ⟶ n'), R'.map (S'.map f) ≫ (ε' n').hom = (ε' n).hom ≫ f :=
    fun f => R'.asEquivalence.counitIso.hom.naturality f
  let η : ∀ x, S.obj (R.obj x) ≅ x := fun x => R.preimageIso (ε (R.obj x))
  let η' : ∀ y, S'.obj (R'.obj y) ≅ y := fun y => R'.preimageIso (ε' (R'.obj y))
  let := invRightLinear (B := B) R S ε hε
  let : R'.asEquivalence.functor.LeftLinear B := inferInstanceAs (R'.LeftLinear B)
  let : S'.LeftLinear B := TensorCat.inverseLeftLinear (C := B) R'.asEquivalence
  have εδ : ∀ (m : M) (b : B), (R.map (δᵣ S m b) ≫ δᵣ R (S.obj m) b) ≫ (ε m).hom ⊵ᵣ b =
      (ε (m ⊙ᵣ b)).hom := fun m b => by
    change (R.map (R.preimage ((ε (m ⊙ᵣ b)).hom ≫ (ε m).inv ⊵ᵣ b ≫ μᵣ R (S.obj m) b)) ≫ _) ≫ _ = _
    simp
  have εμ : ∀ (b : B) (n : N), (μₗ R' b (S'.obj n) ≫ R'.map (μₗ S' b n)) ≫ (ε' (b ⊙ₗ n)).hom =
      b ⊴ₗ (ε' n).hom := fun b n => by
    have h := TensorCat.map_δₗ_inverse_comp_counit R'.asEquivalence b n
    change R'.map (δₗ S' b n) ≫ δₗ R' b (S'.obj n) ≫ b ⊴ₗ (ε' n).hom = (ε' (b ⊙ₗ n)).hom at h
    simp only [← h, Category.assoc, ← Functor.map_comp_assoc, Functor.LeftLinear.μₗ_comp_δₗ]
    simp
  have ηδ : ∀ (x : X) (b : B), (S.map (δᵣ R x b) ≫ δᵣ S (R.obj x) b) ≫ (η x).hom ⊵ᵣ b =
      (η (x ⊙ᵣ b)).hom := fun x b => R.map_injective (by
    change R.map ((_ ≫ R.preimage ((ε (R.obj x ⊙ᵣ b)).hom ≫ (ε (R.obj x)).inv ⊵ᵣ b ≫
      μᵣ R (S.obj (R.obj x)) b)) ≫ R.preimage (ε (R.obj x)).hom ⊵ᵣ b) =
        R.map (R.preimage (ε (R.obj (x ⊙ᵣ b))).hom)
    simp [reassoc_of% hε, ← μᵣ_naturality_left])
  have ημ : ∀ (b : B) (y : Y), (μₗ S' b (R'.obj y) ≫ S'.map (μₗ R' b y)) ≫ (η' (b ⊙ₗ y)).hom =
      b ⊴ₗ (η' y).hom := fun b y => R'.map_injective (by
    have h := μₗ_naturality_right R' b (η' y).hom
    simp only [Functor.map_comp, η', Functor.preimageIso_hom, Functor.map_preimage, Category.assoc,
      hε'] at h ⊢
    rw [← cancel_epi (μₗ R' b (S'.obj (R'.obj y))), ← h, ← εμ]
    simp)
  have := hU.isLocallyPresentable
  have := hV.isLocallyPresentable
  let Φ := precompBalanced U hU.isCocontinuousBilinear S S' (isCocontinuousLinear_inv hR)
    (isCocontinuousLinear_inv hR')
  let H : Q ⥤ P := hV.extend.obj Φ
  have hH : IsCocontinuousLinear k H := hV.isCocontinuousLinear_extend Φ
  let ψ : ∀ m n, H.obj ((V.functor.obj m).obj n) ≅
      (U.functor.obj (S.obj m)).obj (S'.obj n) := fun m n => hV.extendIso Φ m n
  have hψ₁ : ∀ m {n n'} (g : n ⟶ n'), H.map ((V.functor.obj m).map g) ≫ (ψ m n').hom =
      (ψ m n).hom ≫ (U.functor.obj (S.obj m)).map (S'.map g) :=
    fun m _ _ g => hV.extendIso_naturality_right Φ m g
  have hψ₂ : ∀ {m m'} (f : m ⟶ m') n, H.map ((V.functor.map f).app n) ≫ (ψ m' n).hom =
      (ψ m n).hom ≫ (U.functor.map (S.map f)).app (S'.obj n) :=
    fun f n => hV.extendIso_naturality_left Φ f n
  have hψ₃ : ∀ (m : M) (b : B) (n : N), H.map (V.balancing m b n).hom ≫ (ψ m (b ⊙ₗ n)).hom =
      (ψ (m ⊙ᵣ b) n).hom ≫ (U.functor.map (δᵣ S m b)).app (S'.obj n) ≫
        (U.balancing (S.obj m) b (S'.obj n)).hom ≫ (U.functor.obj (S.obj m)).map (μₗ S' b n) :=
    fun m b n => hV.extendIso_balancing Φ m b n
  let θ : ∀ m n, (H ⋙ G).obj ((V.functor.obj m).obj n) ≅ (𝟭 Q).obj ((V.functor.obj m).obj n) :=
    fun m n => G.mapIso (ψ m n) ≪≫ L _ _ ≪≫ (V.functor.mapIso (ε m)).app _ ≪≫
      (V.functor.obj m).mapIso (ε' n)
  obtain ⟨e, -⟩ := PrTensorLemmas.exists_natIso_balanced hV (hH.comp k hG)
    (isCocontinuousLinear_id k) θ
    (fun m n n' g => by
      change G.map (H.map _) ≫ G.map _ ≫ (L _ _).hom ≫ (V.functor.map (ε m).hom).app _ ≫
          (V.functor.obj m).map (ε' n').hom =
        (G.map _ ≫ (L _ _).hom ≫ (V.functor.map (ε m).hom).app _ ≫
          (V.functor.obj m).map (ε' n).hom) ≫ (V.functor.obj m).map g
      rw [← G.map_comp_assoc, hψ₁, G.map_comp_assoc, reassoc_of% hL₁,
        (V.functor.map (ε m).hom).naturality_assoc, ← Functor.map_comp, hε']
      simp)
    (fun {m m'} f n => by
      change G.map (H.map _) ≫ G.map _ ≫ (L _ _).hom ≫ (V.functor.map (ε m').hom).app _ ≫
          (V.functor.obj m').map (ε' n).hom =
        (G.map _ ≫ (L _ _).hom ≫ (V.functor.map (ε m).hom).app _ ≫
          (V.functor.obj m).map (ε' n).hom) ≫ (V.functor.map f).app n
      rw [← G.map_comp_assoc, hψ₂, G.map_comp_assoc, reassoc_of% hL₂, ← NatTrans.comp_app_assoc,
        ← Functor.map_comp, hε]
      simp)
    (fun m b n => by
      change G.map (H.map _) ≫ G.map _ ≫ (L _ _).hom ≫ (V.functor.map (ε m).hom).app _ ≫
          (V.functor.obj m).map (ε' (b ⊙ₗ n)).hom =
        (G.map _ ≫ (L _ _).hom ≫ (V.functor.map (ε (m ⊙ᵣ b)).hom).app _ ≫
          (V.functor.obj (m ⊙ᵣ b)).map (ε' n).hom) ≫ (V.balancing m b n).hom
      rw [← G.map_comp_assoc, hψ₃, G.map_comp_assoc]
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% hL₁, reassoc_of% hL₃, TensorCat.BalancedFunctor.restrictBalancing_hom]
      simp only [Category.assoc]
      rw [reassoc_of% hL₂, ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← Functor.map_comp_assoc,
        balancing_comparison V (εδ m b) (εμ b n)])
  let ζ : ∀ x y, (G ⋙ H).obj ((U.functor.obj x).obj y) ≅ (𝟭 P).obj ((U.functor.obj x).obj y) :=
    fun x y => H.mapIso (L x y) ≪≫ ψ _ _ ≪≫ (U.functor.mapIso (η x)).app _ ≪≫
      (U.functor.obj x).mapIso (η' y)
  obtain ⟨e', -⟩ := PrTensorLemmas.exists_natIso_balanced hU (hG.comp k hH)
    (isCocontinuousLinear_id k) ζ
    (fun x y y' g => by
      change H.map (G.map _) ≫ H.map _ ≫ (ψ _ _).hom ≫ (U.functor.map (η x).hom).app _ ≫
          (U.functor.obj x).map (η' y').hom =
        (H.map _ ≫ (ψ _ _).hom ≫ (U.functor.map (η x).hom).app _ ≫
          (U.functor.obj x).map (η' y).hom) ≫ (U.functor.obj x).map g
      have h : S'.map (R'.map g) ≫ (η' y').hom = (η' y).hom ≫ g :=
        R'.map_injective (by simp [η', hε'])
      rw [← H.map_comp_assoc, hL₁, H.map_comp_assoc, reassoc_of% hψ₁,
        (U.functor.map (η x).hom).naturality_assoc, ← Functor.map_comp, h]
      simp)
    (fun {x x'} f y => by
      change H.map (G.map _) ≫ H.map _ ≫ (ψ _ _).hom ≫ (U.functor.map (η x').hom).app _ ≫
          (U.functor.obj x').map (η' y).hom =
        (H.map _ ≫ (ψ _ _).hom ≫ (U.functor.map (η x).hom).app _ ≫
          (U.functor.obj x).map (η' y).hom) ≫ (U.functor.map f).app y
      have h : S.map (R.map f) ≫ (η x').hom = (η x).hom ≫ f :=
        R.map_injective (by simp [η, hε])
      rw [← H.map_comp_assoc, hL₂, H.map_comp_assoc, reassoc_of% hψ₂, ← NatTrans.comp_app_assoc,
        ← Functor.map_comp, h]
      simp)
    (fun x b y => by
      change H.map (G.map _) ≫ H.map _ ≫ (ψ _ _).hom ≫ (U.functor.map (η x).hom).app _ ≫
          (U.functor.obj x).map (η' (b ⊙ₗ y)).hom =
        (H.map _ ≫ (ψ _ _).hom ≫ (U.functor.map (η (x ⊙ᵣ b)).hom).app _ ≫
          (U.functor.obj (x ⊙ᵣ b)).map (η' y).hom) ≫ (U.balancing x b y).hom
      rw [← H.map_comp_assoc, hL₃, H.map_comp_assoc,
        TensorCat.BalancedFunctor.restrictBalancing_hom]
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% hψ₁, reassoc_of% hψ₃]
      rw [reassoc_of% hψ₂, ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← Functor.map_comp_assoc,
        balancing_comparison U (ηδ x b) (ημ b y)])
  exact (CategoryTheory.Equivalence.mk G H e'.symm e).isEquivalence_functor

end Comparison

section Crossing

open TensorCat.BimoduleCategory MonoidalLeftAction MonoidalRightAction

variable {C D M : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D] [Category.{u} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [TensorCat.BimoduleCategory C D M]

/-- Passing a central object across `m` behind `c` is natural in that object. -/
theorem crossing_naturality (c : C) {x x' : C} {y y' : D} {m : M} {f : x ⟶ x'} {f' : y ⟶ y'}
    {e : x ⊙ₗ m ⟶ m ⊙ᵣ y} {e' : x' ⊙ₗ m ⟶ m ⊙ᵣ y'} (h : f ⊵ₗ m ≫ e' = e ≫ m ⊴ᵣ f') :
    (c ◁ f) ⊵ₗ m ≫ (αₗ c x' m).hom ≫ c ⊴ₗ e' ≫ (middleAssocIso c m y').inv =
      ((αₗ c x m).hom ≫ c ⊴ₗ e ≫ (middleAssocIso c m y).inv) ≫ (c ⊙ₗ m) ⊴ᵣ f' := by
  simp only [Category.assoc, PrTensorLemmas.middleAssocIso_inv_actionHomRight,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, ← h]
  simp

/-- Passing an object across `m` behind `c` is natural in `c`. -/
theorem crossing_naturality_left {c c' : C} (f : c ⟶ c') {x : C} {y : D} {m : M}
    (e : x ⊙ₗ m ⟶ m ⊙ᵣ y) :
    (f ▷ x) ⊵ₗ m ≫ (αₗ c' x m).hom ≫ c' ⊴ₗ e ≫ (middleAssocIso c' m y).inv =
      ((αₗ c x m).hom ≫ c ⊴ₗ e ≫ (middleAssocIso c m y).inv) ≫ (f ⊵ₗ m) ⊵ᵣ y := by
  simp only [Category.assoc, ← middle_inv_natural_left]
  rw [MonoidalLeftAction.action_exchange_assoc]
  simp

/-- Passing a product across `m` behind `c` is passing its factors one after the other. -/
theorem crossing_tensor (c : C) {x₁ x₂ x : C} {y₁ y₂ y : D} {m : M} {d : x ⟶ x₁ ⊗ x₂}
    {p : y₁ ⊗ y₂ ⟶ y} {q : y ⟶ y₁ ⊗ y₂} (hpq : p ≫ q = 𝟙 _) {e : x ⊙ₗ m ⟶ m ⊙ᵣ y}
    {e₁ : x₁ ⊙ₗ m ⟶ m ⊙ᵣ y₁} {e₂ : x₂ ⊙ₗ m ⟶ m ⊙ᵣ y₂}
    (he : e = d ⊵ₗ m ≫ (αₗ x₁ x₂ m).hom ≫ x₁ ⊴ₗ e₂ ≫ (middleAssocIso x₁ m y₂).inv ≫
      e₁ ⊵ᵣ y₂ ≫ (αᵣ m y₁ y₂).inv ≫ m ⊴ᵣ p) :
    ((αₗ c x m).hom ≫ c ⊴ₗ e ≫ (middleAssocIso c m y).inv) ≫
        (c ⊙ₗ m) ⊴ᵣ q ≫ (αᵣ (c ⊙ₗ m) y₁ y₂).hom =
      (c ◁ d ≫ (α_ c x₁ x₂).inv) ⊵ₗ m ≫
        ((αₗ (c ⊗ x₁) x₂ m).hom ≫ (c ⊗ x₁) ⊴ₗ e₂ ≫ (middleAssocIso (c ⊗ x₁) m y₂).inv) ≫
          ((αₗ c x₁ m).hom ≫ c ⊴ₗ e₁ ≫ (middleAssocIso c m y₁).inv) ⊵ᵣ y₂ := by
  have hp : c ⊴ₗ (m ⊴ᵣ p) ≫ c ⊴ₗ (m ⊴ᵣ q) = 𝟙 _ := by
    rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp, hpq]
    simp
  have h₅ : (middleAssocIso c m (y₁ ⊗ y₂)).inv ≫ (αᵣ (c ⊙ₗ m) y₁ y₂).hom =
      c ⊴ₗ (αᵣ m y₁ y₂).hom ≫ (middleAssocIso c (m ⊙ᵣ y₁) y₂).inv ≫
        (middleAssocIso c m y₁).inv ⊵ᵣ y₂ := by
    rw [Iso.inv_comp_eq, reassoc_of% (pentagon_right c m y₁ y₂)]
    simp
  have h₆ : (αₗ c x₁ (m ⊙ᵣ y₂)).inv ≫ (middleAssocIso (c ⊗ x₁) m y₂).inv ≫
      (αₗ c x₁ m).hom ⊵ᵣ y₂ =
        c ⊴ₗ (middleAssocIso x₁ m y₂).inv ≫ (middleAssocIso c (x₁ ⊙ₗ m) y₂).inv := by
    have h := pentagon_left c x₁ m y₂
    rw [Iso.inv_comp_eq, Iso.inv_comp_eq, ← reassoc_of% h]
    simp
  have h₇ : (αₗ c (x₁ ⊗ x₂) m).inv ≫ (α_ c x₁ x₂).inv ⊵ₗ m ≫ (αₗ (c ⊗ x₁) x₂ m).hom ≫
      (αₗ c x₁ (x₂ ⊙ₗ m)).hom = c ⊴ₗ (αₗ x₁ x₂ m).hom := by
    rw [Iso.inv_comp_eq, ← cancel_epi ((α_ c x₁ x₂).hom ⊵ₗ m),
      MonoidalLeftAction.associator_actionHom]
    simp [← MonoidalLeftAction.comp_actionHomLeft_assoc]
  subst he
  simp only [Category.assoc]
  rw [reassoc_of% (PrTensorLemmas.middleAssocIso_inv_actionHomRight c m q)]
  simp [reassoc_of% hp, h₅, reassoc_of% h₆, reassoc_of% h₇,
    reassoc_of% (middle_inv_natural c e₁ y₂)]

/-- Passing the unit across `m` behind `c` is the unit isomorphism. -/
theorem crossing_unit (c : C) {x : C} {y : D} {m : M} {u : x ⟶ 𝟙_ C} {w : 𝟙_ D ⟶ y}
    {w' : y ⟶ 𝟙_ D} (hw : w ≫ w' = 𝟙 _) {e : x ⊙ₗ m ⟶ m ⊙ᵣ y}
    (he : e = u ⊵ₗ m ≫ (λₗ m).hom ≫ (ρᵣ m).inv ≫ m ⊴ᵣ w) :
    ((αₗ c x m).hom ≫ c ⊴ₗ e ≫ (middleAssocIso c m y).inv) ≫
        (c ⊙ₗ m) ⊴ᵣ w' ≫ (ρᵣ (c ⊙ₗ m)).hom =
      (c ◁ u ≫ (ρ_ c).hom) ⊵ₗ m := by
  have hp : c ⊴ₗ (m ⊴ᵣ w) ≫ c ⊴ₗ (m ⊴ᵣ w') = 𝟙 _ := by
    rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp, hw]
    simp
  subst he
  simp only [Category.assoc]
  rw [reassoc_of% (PrTensorLemmas.middleAssocIso_inv_actionHomRight c m w'),
    ← triangle_right, Iso.inv_hom_id_assoc]
  simp [reassoc_of% hp]

/-- Acting through a morphism commutes with the associator. -/
theorem assoc_naturality_left {x x' : C} (f : x ⟶ x') (c : C) (m : M) :
    (f ▷ c) ⊵ₗ m ≫ (αₗ x' c m).hom = (αₗ x c m).hom ≫ f ⊵ₗ (c ⊙ₗ m) := by
  simp

/-- The associator is natural in the middle object. -/
theorem assoc_naturality_middle (x : C) {c c' : C} (g : c ⟶ c') (m : M) :
    (x ◁ g) ⊵ₗ m ≫ (αₗ x c' m).hom = (αₗ x c m).hom ≫ x ⊴ₗ (g ⊵ₗ m) := by
  simp

/-- Acting with a product is acting with its factors one after the other. -/
theorem assoc_tensor {x x₁ x₂ : C} (d : x ⟶ x₁ ⊗ x₂) (c : C) (m : M) :
    (αₗ x c m).hom ≫ d ⊵ₗ (c ⊙ₗ m) ≫ (αₗ x₁ x₂ (c ⊙ₗ m)).hom =
      (d ▷ c ≫ (α_ x₁ x₂ c).hom) ⊵ₗ m ≫ (αₗ x₁ (x₂ ⊗ c) m).hom ≫
        x₁ ⊴ₗ (αₗ x₂ c m).hom := by
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
    MonoidalLeftAction.associator_actionHom, ← reassoc_of% (assoc_naturality_left d c m)]

/-- Acting with the unit is the unit isomorphism. -/
theorem assoc_unit {x : C} (u : x ⟶ 𝟙_ C) (c : C) (m : M) :
    (αₗ x c m).hom ≫ u ⊵ₗ (c ⊙ₗ m) ≫ (λₗ (c ⊙ₗ m)).hom = (u ▷ c ≫ (λ_ c).hom) ⊵ₗ m := by
  rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.leftUnitor_actionHom,
    reassoc_of% (assoc_naturality_left u c m)]

/-- Passing a central object across `m` in front of `c` is natural in that object. -/
theorem back_naturality (c : D) {x x' : C} {y y' : D} {m : M} {f : x ⟶ x'} {f' : y ⟶ y'}
    {e : x ⊙ₗ m ≅ m ⊙ᵣ y} {e' : x' ⊙ₗ m ≅ m ⊙ᵣ y'} (h : f ⊵ₗ m ≫ e'.hom = e.hom ≫ m ⊴ᵣ f') :
    m ⊴ᵣ (f' ▷ c) ≫ (αᵣ m y' c).hom ≫ e'.inv ⊵ᵣ c ≫ (middleAssocIso x' m c).hom =
      ((αᵣ m y c).hom ≫ e.inv ⊵ᵣ c ≫ (middleAssocIso x m c).hom) ≫ f ⊵ₗ (m ⊙ᵣ c) := by
  have h' : m ⊴ᵣ f' ≫ e'.inv = e.inv ≫ f ⊵ₗ m := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, h]
  simp [← middle_natural_left]
  rw [← MonoidalRightAction.comp_actionHomLeft, h', MonoidalRightAction.comp_actionHomLeft]

/-- Passing an object across `m` in front of `c` is natural in `c`. -/
theorem back_naturality_right {c c' : D} (g : c ⟶ c') {x : C} {y : D} {m : M}
    (e : m ⊙ᵣ y ⟶ x ⊙ₗ m) :
    m ⊴ᵣ (y ◁ g) ≫ (αᵣ m y c').hom ≫ e ⊵ᵣ c' ≫ (middleAssocIso x m c').hom =
      ((αᵣ m y c).hom ≫ e ⊵ᵣ c ≫ (middleAssocIso x m c).hom) ≫ x ⊴ₗ (m ⊴ᵣ g) := by
  have h₁ : (x ⊙ₗ m) ⊴ᵣ g ≫ (middleAssocIso x m c').hom =
      (middleAssocIso x m c).hom ≫ x ⊴ₗ (m ⊴ᵣ g) := by
    simpa using middleAssocIso_hom_naturality (𝟙 x) (𝟙 m) g
  have h₂ : m ⊴ᵣ (y ◁ g) ≫ (αᵣ m y c').hom = (αᵣ m y c).hom ≫ (m ⊙ᵣ y) ⊴ᵣ g := by
    simp
  simp only [Category.assoc, ← h₁, reassoc_of% h₂]
  rw [MonoidalRightAction.action_exchange_assoc]

/-- Passing a product across `m` in front of `c` is passing its factors one after the other. -/
theorem back_tensor (c : D) {x₁ x₂ x : C} {y₁ y₂ y : D} {m : M} {d : x ⟶ x₁ ⊗ x₂}
    {p : y₁ ⊗ y₂ ⟶ y} {q : y ⟶ y₁ ⊗ y₂} (hpq : p ≫ q = 𝟙 _) {e : x ⊙ₗ m ≅ m ⊙ᵣ y}
    {e₁ : x₁ ⊙ₗ m ≅ m ⊙ᵣ y₁} {e₂ : x₂ ⊙ₗ m ≅ m ⊙ᵣ y₂}
    (he : e.hom = d ⊵ₗ m ≫ (αₗ x₁ x₂ m).hom ≫ x₁ ⊴ₗ e₂.hom ≫ (middleAssocIso x₁ m y₂).inv ≫
      e₁.hom ⊵ᵣ y₂ ≫ (αᵣ m y₁ y₂).inv ≫ m ⊴ᵣ p) :
    ((αᵣ m y c).hom ≫ e.inv ⊵ᵣ c ≫ (middleAssocIso x m c).hom) ≫
        d ⊵ₗ (m ⊙ᵣ c) ≫ (αₗ x₁ x₂ (m ⊙ᵣ c)).hom =
      m ⊴ᵣ (q ▷ c ≫ (α_ y₁ y₂ c).hom) ≫
        ((αᵣ m y₁ (y₂ ⊗ c)).hom ≫ e₁.inv ⊵ᵣ (y₂ ⊗ c) ≫ (middleAssocIso x₁ m (y₂ ⊗ c)).hom) ≫
          x₁ ⊴ₗ ((αᵣ m y₂ c).hom ≫ e₂.inv ⊵ᵣ c ≫ (middleAssocIso x₂ m c).hom) := by
  have hp : m ⊴ᵣ p ≫ m ⊴ᵣ q = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHomRight_comp, hpq, MonoidalRightAction.actionHomRight_id]
  have hX : e.inv ≫ d ⊵ₗ m ≫ (αₗ x₁ x₂ m).hom = m ⊴ᵣ q ≫ (αᵣ m y₁ y₂).hom ≫
      e₁.inv ⊵ᵣ y₂ ≫ (middleAssocIso x₁ m y₂).hom ≫ x₁ ⊴ₗ e₂.inv := by
    rw [Iso.inv_comp_eq, he]
    simp [reassoc_of% hp]
  have h₁ : (middleAssocIso x m c).hom ≫ d ⊵ₗ (m ⊙ᵣ c) ≫ (αₗ x₁ x₂ (m ⊙ᵣ c)).hom =
      (d ⊵ₗ m ≫ (αₗ x₁ x₂ m).hom) ⊵ᵣ c ≫ (middleAssocIso x₁ (x₂ ⊙ₗ m) c).hom ≫
        x₁ ⊴ₗ (middleAssocIso x₂ m c).hom := by
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, pentagon_left,
      reassoc_of% (middle_natural_left d m c)]
  have h₂ : (x₁ ⊴ₗ e₂.inv) ⊵ᵣ c ≫ (middleAssocIso x₁ (x₂ ⊙ₗ m) c).hom =
      (middleAssocIso x₁ (m ⊙ᵣ y₂) c).hom ≫ x₁ ⊴ₗ (e₂.inv ⊵ᵣ c) := by
    simpa using middleAssocIso_hom_naturality (𝟙 x₁) e₂.inv (𝟙 c)
  simp only [Category.assoc, h₁, ← MonoidalRightAction.comp_actionHomLeft_assoc, hX]
  simp [reassoc_of% h₂, reassoc_of% (pentagon_right x₁ m y₂ c)]

/-- Passing the unit across `m` in front of `c` is the unit isomorphism. -/
theorem back_unit (c : D) {x : C} {y : D} {m : M} {u : x ⟶ 𝟙_ C} {w : 𝟙_ D ⟶ y}
    {w' : y ⟶ 𝟙_ D} (hw : w ≫ w' = 𝟙 _) {e : x ⊙ₗ m ≅ m ⊙ᵣ y}
    (he : e.hom = u ⊵ₗ m ≫ (λₗ m).hom ≫ (ρᵣ m).inv ≫ m ⊴ᵣ w) :
    ((αᵣ m y c).hom ≫ e.inv ⊵ᵣ c ≫ (middleAssocIso x m c).hom) ≫
        u ⊵ₗ (m ⊙ᵣ c) ≫ (λₗ (m ⊙ᵣ c)).hom =
      m ⊴ᵣ (w' ▷ c ≫ (λ_ c).hom) := by
  have hp : m ⊴ᵣ w ≫ m ⊴ᵣ w' = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHomRight_comp, hw, MonoidalRightAction.actionHomRight_id]
  have hX : e.inv ≫ u ⊵ₗ m ≫ (λₗ m).hom = m ⊴ᵣ w' ≫ (ρᵣ m).hom := by
    rw [Iso.inv_comp_eq, he]
    simp [reassoc_of% hp]
  simp only [Category.assoc, ← reassoc_of% (middle_natural_left u m c), triangle_left,
    ← MonoidalRightAction.comp_actionHomLeft, hX]
  simp

/-- The right associator is natural in the last object. -/
theorem right_assoc_naturality (m : M) (c : D) {y y' : D} (f : y ⟶ y') :
    m ⊴ᵣ (c ◁ f) ≫ (αᵣ m c y').hom = (αᵣ m c y).hom ≫ (m ⊙ᵣ c) ⊴ᵣ f := by
  simp

/-- The right associator is natural in the middle object. -/
theorem right_assoc_naturality_middle (m : M) {c c' : D} (g : c ⟶ c') (y : D) :
    m ⊴ᵣ (g ▷ y) ≫ (αᵣ m c' y).hom = (αᵣ m c y).hom ≫ (m ⊴ᵣ g) ⊵ᵣ y := by
  simp

/-- Acting on the right with a product is acting with its factors one after the other. -/
theorem right_assoc_tensor {y y₁ y₂ : D} (q : y ⟶ y₁ ⊗ y₂) (c : D) (m : M) :
    (αᵣ m c y).hom ≫ (m ⊙ᵣ c) ⊴ᵣ q ≫ (αᵣ (m ⊙ᵣ c) y₁ y₂).hom =
      m ⊴ᵣ (c ◁ q ≫ (α_ c y₁ y₂).inv) ≫ (αᵣ m (c ⊗ y₁) y₂).hom ≫
        (αᵣ m c y₁).hom ⊵ᵣ y₂ := by
  have h := MonoidalRightAction.actionHom_associator c y₁ y₂ m
  rw [← reassoc_of% (right_assoc_naturality m c q), MonoidalRightAction.actionHomRight_comp,
    Category.assoc]
  congr 1
  rw [← cancel_epi (m ⊴ᵣ (α_ c y₁ y₂).hom), h]
  simp [← MonoidalRightAction.actionHomRight_comp_assoc]

/-- Acting on the right with the unit is the unit isomorphism. -/
theorem right_assoc_unit {y : D} (u : y ⟶ 𝟙_ D) (c : D) (m : M) :
    (αᵣ m c y).hom ≫ (m ⊙ᵣ c) ⊴ᵣ u ≫ (ρᵣ (m ⊙ᵣ c)).hom = m ⊴ᵣ (c ◁ u ≫ (ρ_ c).hom) := by
  simp

end Crossing

attribute [local instance] endofunctorMonoidalCategory sectLMonoidal sectRMonoidal
attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

section Actions

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B} (M : CenteredBimod C D)

/-- The associator of the action of the target through the central functor. -/
theorem rightAction_assoc_hom (m : M.carrier) (b b' : B.carrier) :
    (αᵣ m b b').hom =
      m ⊴ᵣ (δ D.right b b').f ≫ (αᵣ m (D.right.obj b).1 (D.right.obj b').1).hom := by
  exact congrArg (fun t => m ⊴ᵣ t ≫ (αᵣ m (D.right.obj b).1 (D.right.obj b').1).hom)
    (Category.comp_id (δ D.right b b').f)

/-- The associator of the action of the source through the central functor. -/
theorem leftAction_assoc_hom (a a' : A.carrier) (m : M.carrier) :
    (αₗ a a' m).hom =
      (δ C.left a a').f ⊵ₗ m ≫ (αₗ (C.left.obj a).1 (C.left.obj a').1 m).hom := by
  exact congrArg (fun t => t ⊵ₗ m ≫ (αₗ (C.left.obj a).1 (C.left.obj a').1 m).hom)
    (Category.comp_id (δ C.left a a').f)

/-- The unitor of the action of the target through the central functor. -/
theorem rightAction_unit_hom (m : M.carrier) :
    (ρᵣ m : m ⊙ᵣ 𝟙_ B.carrier ≅ m).hom = m ⊴ᵣ (η D.right).f ≫ (ρᵣ m).hom := by
  exact congrArg (fun t => m ⊴ᵣ t ≫ (ρᵣ m).hom) (Category.comp_id (η D.right).f)

/-- The unitor of the action of the source through the central functor. -/
theorem leftAction_unit_hom (m : M.carrier) :
    (λₗ m : 𝟙_ A.carrier ⊙ₗ m ≅ m).hom = (η C.left).f ⊵ₗ m ≫ (λₗ m).hom := by
  exact congrArg (fun t => t ⊵ₗ m ≫ (λₗ m).hom) (Category.comp_id (η C.left).f)

/-- The centered structure at an object identified with a product. -/
theorem centering_of_iso_tensor {r p q : A.carrier × B.bop.carrier} {i : r ⟶ p ⊗ q}
    {j : p ⊗ q ⟶ r} (hij : i ≫ j = 𝟙 r) (m : M.carrier) :
    (M.centering r m).hom =
      (C.functor.map i ≫ δ C.functor p q).f ⊵ₗ m ≫
        (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom ≫
          (C.functor.obj p).1 ⊴ₗ (M.centering q m).hom ≫
            (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj p).1 m
              (D.functor.obj q).1).inv ≫
              (M.centering p m).hom ⊵ᵣ (D.functor.obj q).1 ≫
                (αᵣ m (D.functor.obj p).1 (D.functor.obj q).1).inv ≫
                  m ⊴ᵣ (μ D.functor p q ≫ D.functor.map j).f := by
  have h := M.centering_naturality i (𝟙 m)
  rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h
  have hj : m ⊴ᵣ (D.functor.map i).f ≫ m ⊴ᵣ (D.functor.map j).f = 𝟙 _ := by
    rw [← MonoidalRightAction.actionHomRight_comp, ← Center.comp_f, ← Functor.map_comp, hij,
      CategoryTheory.Functor.map_id]
    simp
  have hc : (M.centering r m).hom =
      (C.functor.map i).f ⊵ₗ m ≫ (M.centering (p ⊗ q) m).hom ≫ m ⊴ᵣ (D.functor.map j).f := by
    rw [reassoc_of% h, hj, Category.comp_id]
  rw [hc, M.centering_tensor, Center.comp_f, Center.comp_f, MonoidalLeftAction.comp_actionHomLeft]
  erw [MonoidalRightAction.actionHomRight_comp]
  simp only [Category.assoc]
  repeat erw [Category.assoc]

/-- The centered structure at the products of objects of the target. -/
theorem centering_right_tensor (a b : B.carrier) (m : M.carrier) :
    (M.centering (𝟙_ A.carrier, a ⊗ b) m).hom =
      (δ C.right a b).f ⊵ₗ m ≫ (αₗ (C.right.obj a).1 (C.right.obj b).1 m).hom ≫
        (C.right.obj a).1 ⊴ₗ (M.centering (𝟙_ A.carrier, b) m).hom ≫
          (TensorCat.BimoduleCategory.middleAssocIso (C.right.obj a).1 m (D.right.obj b).1).inv ≫
            (M.centering (𝟙_ A.carrier, a) m).hom ⊵ᵣ (D.right.obj b).1 ≫
              (αᵣ m (D.right.obj a).1 (D.right.obj b).1).inv ≫ m ⊴ᵣ (μ D.right a b).f :=
  centering_of_iso_tensor M
    (Functor.Monoidal.δ_μ (Prod.sectR (𝟙_ A.carrier) B.bop.carrier) a b) m

/-- The centered structure at the products of objects of the source. -/
theorem centering_left_tensor (a b : A.carrier) (m : M.carrier) :
    (M.centering (a ⊗ b, 𝟙_ B.bop.carrier) m).hom =
      (δ C.left a b).f ⊵ₗ m ≫ (αₗ (C.left.obj a).1 (C.left.obj b).1 m).hom ≫
        (C.left.obj a).1 ⊴ₗ (M.centering (b, 𝟙_ B.bop.carrier) m).hom ≫
          (TensorCat.BimoduleCategory.middleAssocIso (C.left.obj a).1 m (D.left.obj b).1).inv ≫
            (M.centering (a, 𝟙_ B.bop.carrier) m).hom ⊵ᵣ (D.left.obj b).1 ≫
              (αᵣ m (D.left.obj a).1 (D.left.obj b).1).inv ≫ m ⊴ᵣ (μ D.left a b).f :=
  centering_of_iso_tensor M
    (Functor.Monoidal.δ_μ (Prod.sectL A.carrier (𝟙_ B.bop.carrier)) a b) m

/-- The centered structure at the unit of the source. -/
theorem centering_left_unit (m : M.carrier) :
    (M.centering (𝟙_ A.carrier, 𝟙_ B.bop.carrier) m).hom =
      (η C.left).f ⊵ₗ m ≫ (λₗ m).hom ≫ (ρᵣ m).inv ≫ m ⊴ᵣ (ε D.left).f := by
  refine (M.centering_unit m).trans ?_
  change _ = (C.functor.map (𝟙 _) ≫ η C.functor).f ⊵ₗ m ≫ _ ≫ _ ≫
    m ⊴ᵣ (ε D.functor ≫ D.functor.map (𝟙 _)).f
  simp
  rfl

/-- The centered structure at the unit of the target. -/
theorem centering_right_unit (m : M.carrier) :
    (M.centering (𝟙_ A.carrier, 𝟙_ B.bop.carrier) m).hom =
      (η C.right).f ⊵ₗ m ≫ (λₗ m).hom ≫ (ρᵣ m).inv ≫ m ⊴ᵣ (ε D.right).f := by
  refine (M.centering_unit m).trans ?_
  change _ = (C.functor.map (𝟙 _) ≫ η C.functor).f ⊵ₗ m ≫ _ ≫ _ ≫
    m ⊴ᵣ (ε D.functor ≫ D.functor.map (𝟙 _)).f
  simp
  rfl

/-- The multiples of an object commute with the actions of the target. -/
@[instance_reducible]
def leftMultiplesRightLinear (m : M.carrier) :
    ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m).RightLinear B.carrier :=
  TensorCat.rightLinearOfLineator _
    (fun c a => αₗ c (C.right.obj a).1 m ≪≫
      { hom := c ⊴ₗ (M.centering (𝟙_ A.carrier, a) m).hom
        inv := c ⊴ₗ (M.centering (𝟙_ A.carrier, a) m).inv
        hom_inv_id := ((MonoidalLeftAction.actionLeft M.carrier c).mapIso
          (M.centering (𝟙_ A.carrier, a) m)).hom_inv_id
        inv_hom_id := ((MonoidalLeftAction.actionLeft M.carrier c).mapIso
          (M.centering (𝟙_ A.carrier, a) m)).inv_hom_id } ≪≫
      (TensorCat.BimoduleCategory.middleAssocIso c m (D.right.obj a).1).symm)
    (fun c a a' f => crossing_naturality c (by
      have h := M.centering_naturality
        ((Prod.sectR (𝟙_ A.carrier) B.bop.carrier).map f) (𝟙 m)
      rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h
      exact h))
    (fun {c c'} f a => crossing_naturality_left f _)
    (fun c a a' => by
      rw [rightAction_assoc_hom, CentralAlg.rightAction_actionAssocIso_hom]
      exact crossing_tensor c (congrArg (·.f) (Functor.Monoidal.μ_δ D.right a a'))
        (centering_right_tensor M a a' m))
    (fun c => by
      rw [rightAction_unit_hom, CentralAlg.rightAction_actionUnitIso_hom]
      exact crossing_unit c (congrArg (·.f) (Functor.Monoidal.ε_η D.right))
        (centering_right_unit M m))

/-- The multiples of an object commute with the actions of the source. -/
@[instance_reducible]
def leftMultiplesLeftLinear (m : M.carrier) :
    ((MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj m).LeftLinear A.carrier :=
  TensorCat.leftLinearOfLineator _
    (fun a c => αₗ (C.left.obj a).1 c m)
    (fun f c => assoc_naturality_left _ c m)
    (fun a {c c'} g => assoc_naturality_middle _ g m)
    (fun a a' c => by
      rw [leftAction_assoc_hom, CentralAlg.leftAction_actionAssocIso_hom]
      exact assoc_tensor _ c m)
    (fun c => by
      rw [leftAction_unit_hom, CentralAlg.leftAction_actionUnitIso_hom]
      exact assoc_unit _ c m)

/-- The right multiples of an object commute with the actions of the target. -/
@[instance_reducible]
def rightMultiplesRightLinear (m : M.carrier) :
    ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m).RightLinear B.carrier :=
  TensorCat.rightLinearOfLineator _
    (fun d b => αᵣ m d (D.right.obj b).1)
    (fun d b b' f => right_assoc_naturality m d _)
    (fun {d d'} g b => right_assoc_naturality_middle m g _)
    (fun d b b' => by
      rw [rightAction_assoc_hom, CentralAlg.rightAction_actionAssocIso_hom]
      exact right_assoc_tensor _ d m)
    (fun d => by
      rw [rightAction_unit_hom, CentralAlg.rightAction_actionUnitIso_hom]
      exact right_assoc_unit _ d m)

/-- The right multiples of an object commute with the actions of the source. -/
@[instance_reducible]
def rightMultiplesLeftLinear (m : M.carrier) :
    ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj m).LeftLinear A.carrier :=
  TensorCat.leftLinearOfLineator _
    (fun a d => αᵣ m (D.left.obj a).1 d ≪≫
      { hom := (M.centering (a, 𝟙_ B.bop.carrier) m).inv ⊵ᵣ d
        inv := (M.centering (a, 𝟙_ B.bop.carrier) m).hom ⊵ᵣ d
        hom_inv_id := ((MonoidalRightAction.actionRight M.carrier d).mapIso
          (M.centering (a, 𝟙_ B.bop.carrier) m)).inv_hom_id
        inv_hom_id := ((MonoidalRightAction.actionRight M.carrier d).mapIso
          (M.centering (a, 𝟙_ B.bop.carrier) m)).hom_inv_id } ≪≫
      TensorCat.BimoduleCategory.middleAssocIso (C.left.obj a).1 m d)
    (fun {a a'} f d => back_naturality d (by
      have h := M.centering_naturality
        ((Prod.sectL A.carrier (𝟙_ B.bop.carrier)).map f) (𝟙 m)
      rw [MonoidalLeftAction.actionHom_id, MonoidalRightAction.id_actionHom] at h
      exact h))
    (fun a {d d'} g => back_naturality_right g _)
    (fun a a' d => by
      rw [leftAction_assoc_hom, CentralAlg.leftAction_actionAssocIso_hom]
      exact back_tensor d (congrArg (·.f) (Functor.Monoidal.μ_δ D.left a a'))
        (centering_left_tensor M a a' m))
    (fun d => by
      rw [leftAction_unit_hom, CentralAlg.leftAction_actionUnitIso_hom]
      exact back_unit d (congrArg (·.f) (Functor.Monoidal.ε_η D.left))
        (centering_left_unit M m))

end Actions

end FreeHComposite

open FreeHComposite

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction
  CentralAlg.Composite.monoidal

variable {k : Type u} [Field k] {A₁ A₂ A₃ : BrTensCat k} {C₁ D₁ : CentralAlg A₁ A₂}
  {C₂ D₂ : CentralAlg A₂ A₃} {CC DD : CentralAlg A₁ A₃} {cC : CentralAlg.Composite C₁ C₂ CC}
  {cD : CentralAlg.Composite D₁ D₂ DD} {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂}
  {Q : CenteredBimod CC DD}

/-- In a horizontal composite along any braided tensor category, left generators of the factors
give a left generator. -/
theorem hcomposite_left_generator_of_generators (c : CenteredBimod.HComposite M N cC cD Q)
    (m : M.carrier) (n : N.carrier)
    (hm : ((MonoidalLeftAction.curriedAction C₁.carrier M.carrier).flip.obj m).IsEquivalence)
    (hn : ((MonoidalLeftAction.curriedAction C₂.carrier N.carrier).flip.obj n).IsEquivalence) :
    ((MonoidalLeftAction.curriedAction CC.carrier Q.carrier).flip.obj
      ((c.functor.functor.obj m).obj n)).IsEquivalence := by
  let := leftMultiplesRightLinear M m
  let := leftMultiplesLeftLinear N n
  refine isEquivalence_of_moduleEquivalences (B := A₂.carrier) cC.isRelativeDeligneKellyProduct
    c.isRelativeDeligneKellyProduct _ (M.toBimodCatB.leftAction_bilinear.2 m) _
    (N.toBimodCatB.leftAction_bilinear.2 n) (Q.toBimodCatB.leftAction_bilinear.2 _)
    (fun c₁ c₂ => (c.leftIso c₁ c₂ m n).symm) ?_ ?_ ?_
  · intro c₁ c₂ c₂' f
    have h := c.leftIso_naturality (𝟙 c₁) f (𝟙 m) (𝟙 n)
    simp at h
    refine (Iso.comp_inv_eq _).2 ?_
    rw [Category.assoc]
    refine (Iso.eq_inv_comp _).2 ?_
    exact h.symm
  · intro c₁ c₁' f c₂
    have h := c.leftIso_naturality f (𝟙 c₂) (𝟙 m) (𝟙 n)
    simp at h
    refine (Iso.comp_inv_eq _).2 ?_
    rw [Category.assoc]
    refine (Iso.eq_inv_comp _).2 ?_
    exact h.symm
  · intro c₁ a c₂
    refine (Iso.comp_inv_eq _).2 ?_
    rw [Category.assoc]
    refine (Iso.eq_inv_comp _).2 ?_
    refine (c.leftIso_balancing c₁ a c₂ m n).trans ?_
    rw [TensorCat.BalancedFunctor.restrictBalancing_hom, Category.assoc, Category.assoc]
    rfl

/-- In a horizontal composite along any braided tensor category, right generators of the factors
give a right generator. -/
theorem hcomposite_right_generator_of_generators (c : CenteredBimod.HComposite M N cC cD Q)
    (m : M.carrier) (n : N.carrier)
    (hm : ((MonoidalRightAction.curriedAction D₁.carrier M.carrier).flip.obj m).IsEquivalence)
    (hn : ((MonoidalRightAction.curriedAction D₂.carrier N.carrier).flip.obj n).IsEquivalence) :
    ((MonoidalRightAction.curriedAction DD.carrier Q.carrier).flip.obj
      ((c.functor.functor.obj m).obj n)).IsEquivalence := by
  let := rightMultiplesRightLinear M m
  let := rightMultiplesLeftLinear N n
  refine isEquivalence_of_moduleEquivalences (B := A₂.carrier) cD.isRelativeDeligneKellyProduct
    c.isRelativeDeligneKellyProduct _ (M.toBimodCatB.rightAction_bilinear.2 m) _
    (N.toBimodCatB.rightAction_bilinear.2 n) (Q.toBimodCatB.rightAction_bilinear.2 _)
    (fun d₁ d₂ => (c.rightIso m n d₁ d₂).symm) ?_ ?_ ?_
  · intro d₁ d₂ d₂' f
    have h := c.rightIso_naturality (𝟙 m) (𝟙 n) (𝟙 d₁) f
    simp at h
    refine (Iso.comp_inv_eq _).2 ?_
    rw [Category.assoc]
    refine (Iso.eq_inv_comp _).2 ?_
    exact h.symm
  · intro d₁ d₁' f d₂
    have h := c.rightIso_naturality (𝟙 m) (𝟙 n) f (𝟙 d₂)
    simp at h
    refine (Iso.comp_inv_eq _).2 ?_
    rw [Category.assoc]
    refine (Iso.eq_inv_comp _).2 ?_
    exact h.symm
  · intro d₁ a d₂
    refine (Iso.comp_inv_eq _).2 ?_
    rw [Category.assoc]
    refine (Iso.eq_inv_comp _).2 ?_
    refine (c.rightIso_balancing m n d₁ a d₂).trans ?_
    rw [TensorCat.BalancedFunctor.restrictBalancing_hom, Category.assoc, Category.assoc]
    exact congrArg (fun t => (c.functor.functor.map (αᵣ m d₁ (D₁.right.obj a).1).hom).app
        (n ⊙ᵣ d₂) ≫ (c.functor.balancing (m ⊙ᵣ d₁) a (n ⊙ᵣ d₂)).hom ≫
        (c.functor.functor.obj (m ⊙ᵣ d₁)).map t ≫ (c.rightIso m n d₁ (a ⊙ₗ d₂)).hom)
      (Category.assoc _ _ _).symm

end

end BraidedDualizability
