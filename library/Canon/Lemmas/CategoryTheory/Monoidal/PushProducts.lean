import Canon.Lemmas.CategoryTheory.Monoidal.ConvolutionPush
import Canon.Lemmas.CategoryTheory.Monoidal.ExteriorValues

/-!
# Maps from convolution products of pushforwards

Let `D` have the convolution product of the objects over a commutative monoid object `U`.  Morphisms
in `D` from the product of two pushforwards are arrows from the exterior product, on any product of
the two bases.  If the arrows from exterior products with the first object are represented, then
morphisms from the product are morphisms from the second pushforward.

## Main definitions and results

* `CategoryTheory.HasPush.prodEquiv`: morphisms from a product, with naturality
  `CategoryTheory.HasPush.prodEquiv_comp` and `CategoryTheory.HasPush.prodEquiv_pushMap_comp`.
* `CategoryTheory.HasPush.couniversalEquiv`: the bijection given by a couniversal arrow, with
  naturality `CategoryTheory.HasPush.couniversalEquiv_comp` and
  `CategoryTheory.HasPush.couniversalEquiv_pushMap_comp`.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open Limits MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal GradedSystem
  TensorPullback

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}

theorem TensorPullback.map_comp_squareArrow {A B A' B' C' : S} {p : A ⟶ B} {q : A ⟶ A'}
    {p' : A' ⟶ B'} {r : B ⟶ B'} (e : q ≫ p' = p ≫ r) {g : B' ⟶ C'} {h : B ⟶ C'} (w : r ≫ g = h)
    {x : 𝒜 B} {y : 𝒜 B'} {z : 𝒜 C'} (f : x ⟶ (F.map r).obj y) (a : y ⟶ (F.map g).obj z) :
    (F.map p).map (f ≫ (F.map r).map a ≫ (F.comp w).hom.app z) ≫
        squareArrow e ((F.comp w).inv.app z) =
      squareArrow e f ≫ (F.map q).map ((F.map p').map a) := by
  have h₁ := (F.comp (f := p) (g := r) rfl).hom.naturality a
  have h₂ := (F.comp e).inv.naturality a
  have h₃ : (F.comp w).hom.app z ≫ (F.comp w).inv.app z = 𝟙 ((F.map r).obj ((F.map g).obj z)) :=
    (F.comp w).hom_inv_id_app z
  dsimp at h₁ h₂
  rw [squareArrow, squareArrow, ← Functor.map_comp_assoc, Category.assoc, Category.assoc, h₃,
    Category.comp_id, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
    reassoc_of% h₁, h₂]

namespace HasPush

attribute [local instance] Hom.monoid Hom.commMonoid

variable {U A B V : S} {d : A ⟶ U} {c : 𝒜 A} {d₁ : B ⟶ U} {c₁ : 𝒜 B} [CartesianMonoidalCategory S]
  [BraidedCategory S] [MonObj U] [IsCommMonObj U] {D : Type*} [Category* D] {E : D ⥤ 𝒜 U}
  [E.IsEquivalence] [HasConvolution F U] (h : HasPush F d c E) (h₁ : HasPush F d₁ c₁ E)
  {t : V ⟶ A} {t₁ : V ⟶ B} (hV : IsLimit (BinaryFan.mk t t₁)) {m : V ⟶ U}
  (hm : (t ≫ d) * (t₁ ≫ d₁) = m)

/-- **Morphisms from a product of pushforwards** are arrows from the exterior product. -/
def prodEquiv (N : D) :
    letI := convolution F E
    (h.push ⊗ h₁.push ⟶ N) ≃ ((F.map t).obj c ⊗ (F.map t₁).obj c₁ ⟶ (F.map m).obj (E.obj N)) :=
  letI := convolution F E
  (convolutionProdIso h.obj h₁.obj).homFromEquiv.symm.trans
    (((tensorReflectionAdjunction (E ⋙ overBase F U)).homEquiv (h.obj ⊗ h₁.obj) N).trans
      ((tensorReflected (E ⋙ overBase F U)).fullyFaithfulι.homEquiv.trans
        ((represented F U).fullyFaithfulι.homEquiv.trans
          (Equiv.ofBijective _ (bijective_exteriorValue hm hV c c₁ (E.obj N))))))

theorem prodEquiv_comp {N N' : D} :
    letI := convolution F E
    ∀ (f : h.push ⊗ h₁.push ⟶ N) (g : N ⟶ N'), h.prodEquiv h₁ hV hm N' (f ≫ g) =
      h.prodEquiv h₁ hV hm N f ≫ (F.map m).map (E.map g) := by
  let := convolution F E
  intro f g
  refine Eq.trans ?_ (exteriorValue_comp hm _ (E.map g))
  refine congrArg (exteriorValue hm) (congrArg (·.hom.hom) ((congrArg _
    (Category.assoc _ _ _).symm).trans ((tensorReflectionAdjunction
      (E ⋙ overBase F U)).homEquiv_naturality_right (X := h.obj ⊗ h₁.obj) _ g)))

variable {A' B' V' : S} {d' : A' ⟶ U} {c' : 𝒜 A'} {d₁' : B' ⟶ U} {c₁' : 𝒜 B'}
  (h' : HasPush F d' c' E) (h₁' : HasPush F d₁' c₁' E) {t' : V' ⟶ A'} {t₁' : V' ⟶ B'}
  (hV' : IsLimit (BinaryFan.mk t' t₁')) {m' : V' ⟶ U} (hm' : (t' ≫ d') * (t₁' ≫ d₁') = m')
  {r : A ⟶ A'} (w : r ≫ d' = d) (f : c ⟶ (F.map r).obj c') {r₁ : B ⟶ B'} (w₁ : r₁ ≫ d₁' = d₁)
  (f₁ : c₁ ⟶ (F.map r₁).obj c₁') {s : V ⟶ V'} (ht : s ≫ t' = t ≫ r) (ht₁ : s ≫ t₁' = t₁ ≫ r₁)

theorem prodEquiv_pushMap_comp {N : D} :
    letI := convolution F E
    ∀ g : h'.push ⊗ h₁'.push ⟶ N, h.prodEquiv h₁ hV hm N
      ((h.pushMap h' r w f ⊗ₘ h₁.pushMap h₁' r₁ w₁ f₁) ≫ g) =
        (squareArrow ht f ⊗ₘ squareArrow ht₁ f₁) ≫ μ (F.map s) _ _ ≫
          (F.map s).map (h'.prodEquiv h₁' hV' hm' N g) ≫
            (F.comp (comp_eq_of_mul_eq hm hm' w w₁ ht ht₁)).hom.app (E.obj N) := by
  let := convolution F E
  intro g
  refine Eq.trans ?_ (exteriorValue_tensorHom_comp hm hm' w f w₁ f₁ ht ht₁ _)
  have e := convolutionProdIso_naturality (h.map h' r w f) (h₁.map h₁' r₁ w₁ f₁)
  refine congrArg (exteriorValue hm) (congrArg (·.hom.hom) ((congrArg _
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) e.symm).trans
      (Category.assoc _ _ _)))).trans ((tensorReflectionAdjunction
        (E ⋙ overBase F U)).homEquiv_naturality_left (Y := N)
          (h.map h' r w f ⊗ₘ h₁.map h₁' r₁ w₁ f₁) _)))

section Couniversal

variable {M N : D} (θ : (F.map t).obj c ⊗ (F.map t₁).obj ((F.map d₁).obj (E.obj M)) ⟶
  (F.map m).obj (E.obj N))
  (hθ : Function.Bijective fun g : c₁ ⟶ (F.map d₁).obj (E.obj M) => _ ◁ (F.map t₁).map g ≫ θ)

/-- If there is a couniversal arrow, morphisms from a product of pushforwards are morphisms from the
second one. -/
def couniversalEquiv :
    letI := convolution F E
    (h₁.push ⟶ M) ≃ (h.push ⊗ h₁.push ⟶ N) :=
  (h₁.pushEquiv M).trans ((Equiv.ofBijective _ hθ).trans (h.prodEquiv h₁ hV hm N).symm)

theorem prodEquiv_couniversalEquiv (g : h₁.push ⟶ M) :
    h.prodEquiv h₁ hV hm N (h.couniversalEquiv h₁ hV hm θ hθ g) =
      _ ◁ (F.map t₁).map (h₁.pushEquiv M g) ≫ θ :=
  (h.prodEquiv h₁ hV hm N).apply_symm_apply _

variable {θ}

/-- **Naturality in the targets.** -/
theorem couniversalEquiv_comp {M' N' : D} {θ' : (F.map t).obj c ⊗
      (F.map t₁).obj ((F.map d₁).obj (E.obj M')) ⟶ (F.map m).obj (E.obj N')}
    (hθ' : Function.Bijective fun g : c₁ ⟶ (F.map d₁).obj (E.obj M') => _ ◁ (F.map t₁).map g ≫ θ')
    {x : M ⟶ M'} {y : N ⟶ N'} (hxy : _ ◁ (F.map t₁).map ((F.map d₁).map (E.map x)) ≫ θ' =
      θ ≫ (F.map m).map (E.map y)) (g : h₁.push ⟶ M) :
    letI := convolution F E
    h.couniversalEquiv h₁ hV hm θ' hθ' (g ≫ x) = h.couniversalEquiv h₁ hV hm θ hθ g ≫ y := by
  refine (h.prodEquiv h₁ hV hm N').injective ?_
  rw [prodEquiv_couniversalEquiv, prodEquiv_comp, prodEquiv_couniversalEquiv, pushEquiv_comp,
    Functor.map_comp, whiskerLeft_comp_assoc, hxy, Category.assoc]

variable {M' : D} {θ' : (F.map t').obj c' ⊗ (F.map t₁').obj ((F.map d₁').obj (E.obj M')) ⟶
    (F.map m').obj (E.obj N)}
  (hθ' : Function.Bijective fun g : c₁' ⟶ (F.map d₁').obj (E.obj M') => _ ◁ (F.map t₁').map g ≫ θ')

/-- **Naturality in both factors.** -/
theorem couniversalEquiv_pushMap_comp {ρ : M' ⟶ M}
    (hρ : _ ◁ (F.map t₁).map ((F.map d₁).map (E.map ρ)) ≫ θ =
      (squareArrow ht f ⊗ₘ squareArrow ht₁ ((F.comp w₁).inv.app _)) ≫ μ (F.map s) _ _ ≫
        (F.map s).map θ' ≫ (F.comp (comp_eq_of_mul_eq hm hm' w w₁ ht ht₁)).hom.app (E.obj N))
    (g : h₁'.push ⟶ M') :
    letI := convolution F E
    h.couniversalEquiv h₁ hV hm θ hθ (h₁.pushMap h₁' r₁ w₁ f₁ ≫ g ≫ ρ) =
      (h.pushMap h' r w f ⊗ₘ h₁.pushMap h₁' r₁ w₁ f₁) ≫
        h'.couniversalEquiv h₁' hV' hm' θ' hθ' g := by
  refine (h.prodEquiv h₁ hV hm N).injective ?_
  have e := map_comp_squareArrow ht₁ w₁ f₁ (h₁'.pushEquiv M' g)
  rw [prodEquiv_couniversalEquiv, h.prodEquiv_pushMap_comp h₁ hV hm h' h₁' hV' hm' w f w₁ f₁ ht ht₁,
    prodEquiv_couniversalEquiv, ← Category.assoc (h₁.pushMap _ _ _ _), pushEquiv_comp,
    pushEquiv_pushMap_comp, (F.map t₁).map_comp _ ((F.map d₁).map (E.map ρ)),
    whiskerLeft_comp_assoc, hρ, (F.map s).map_comp, Category.assoc, ← μ_natural_right_assoc,
    ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    e, Category.id_comp, Category.comp_id]

end Couniversal

end HasPush

end CategoryTheory

end
