import Canon.Lemmas.CategoryTheory.Monoidal.Convolution
import Canon.Lemmas.CategoryTheory.Monoidal.PlacedMaps

/-!
# Convolution products of pushforwards

Let a category `D` be equivalent to that over a commutative monoid object `U`, with the convolution
product.  An object over `E` with a degree `E ⟶ U` may have a pushforward in `D`: morphisms from it
are arrows to the pullbacks.  The convolution product of two pushforwards is the pushforward of the
exterior product, and this is natural.  Every object of `D` is a pushforward, from `U` itself.

## Main definitions and results

* `CategoryTheory.HasPush`: the objects with a pushforward.
* `CategoryTheory.HasPush.push`, `CategoryTheory.HasPush.pushMap`: the pushforward, with its
  morphisms `CategoryTheory.HasPush.pushEquiv`.
* `CategoryTheory.HasPush.tensorIso`: convolution products of pushforwards.
* `CategoryTheory.HasPush.baseIso`: objects of `D`.
* `CategoryTheory.HasPush.exteriorMap_comp_baseTensorIso`: convolution products of morphisms of `D`.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory GradedSystem ObjectProperty

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U E E₁ : S} {d : E ⟶ U} {c : 𝒜 E} {d₁ : E₁ ⟶ U} {c₁ : 𝒜 E₁}

attribute [local instance] Hom.monoid Hom.commMonoid

variable [CartesianMonoidalCategory S] [MonObj U] {D : Type*} [Category* D] (E' : D ⥤ 𝒜 U)

variable (F d c) in
/-- An object over `E` with a degree `E ⟶ U` that has a pushforward. -/
def HasPush : Prop :=
  tensorReflected (E' ⋙ overBase F U) ⟨placed F d c, E, 𝟙 E, isUniversal_placed d c⟩

variable {E'}

section Reflection

variable [BraidedCategory S] [IsCommMonObj U] [E'.IsEquivalence] [HasConvolution F U]

variable (F E') in
/-- The unit of the convolution product is a reflection. -/
def convolutionUnitIso :
    letI := convolution F E'
    𝟙_ D ≅ (tensorReflection (E' ⋙ overBase F U)).obj (𝟙_ _) :=
  Functor.Monoidal.εIso (Reflected.reflection (E' ⋙ overBase F U))

/-- Convolution products are reflections. -/
def convolutionProdIso (X Y : (tensorReflected (E' ⋙ overBase F U)).FullSubcategory) :
    letI := convolution F E'
    (tensorReflection (E' ⋙ overBase F U)).obj (X ⊗ Y) ≅
      (tensorReflection (E' ⋙ overBase F U)).obj X ⊗ (tensorReflection (E' ⋙ overBase F U)).obj Y :=
  (Functor.Monoidal.μIso (Reflected.reflection (E' ⋙ overBase F U)) X Y).symm

theorem convolutionProdIso_naturality
    {X Y X' Y' : (tensorReflected (E' ⋙ overBase F U)).FullSubcategory} (f : X ⟶ X') (g : Y ⟶ Y') :
    letI := convolution F E'
    (tensorReflection _).map (f ⊗ₘ g) ≫ (convolutionProdIso X' Y').hom =
      (convolutionProdIso X Y).hom ≫ ((tensorReflection _).map f ⊗ₘ (tensorReflection _).map g) :=
  (Functor.OplaxMonoidal.δ_natural (Reflected.reflection (E' ⋙ overBase F U)) f g).symm

end Reflection

namespace HasPush

theorem of_keepsUniversal [E'.EssSurj] {c' : 𝒜 U} {a : c ⟶ (F.map d).obj c'}
    (ha : F.KeepsUniversal a) : HasPush F d c E' :=
  tensorReflected_comp E' ⟨c', _, isTensorLocal_ofArrow a ha⟩

variable (F E') in
/-- Every object of `D` is a pushforward. -/
theorem base (N : D) : HasPush F (𝟙 U) (E'.obj N) E' :=
  tensorReflected_obj (E' ⋙ overBase F U) N

/-- The object with its degree, among those with a pushforward. -/
def obj (h : HasPush F d c E') : (tensorReflected (E' ⋙ overBase F U)).FullSubcategory :=
  ⟨_, h⟩

/-- The morphism of an arrow to the pullback of an object. -/
def map (h : HasPush F d c E') (h₁ : HasPush F d₁ c₁ E') (r : E ⟶ E₁) (w : r ≫ d₁ = d)
    (φ : c ⟶ (F.map r).obj c₁) : h.obj ⟶ h₁.obj :=
  ObjectProperty.homMk (ObjectProperty.homMk (placedMap r w φ))

section Push

variable [E'.Full] [E'.Faithful]

/-- The pushforward along the degree. -/
def push (h : HasPush F d c E') : D :=
  (tensorReflection (E' ⋙ overBase F U)).obj h.obj

/-- The morphism of pushforwards of an arrow. -/
def pushMap (h : HasPush F d c E') (h₁ : HasPush F d₁ c₁ E') (r : E ⟶ E₁) (w : r ≫ d₁ = d)
    (φ : c ⟶ (F.map r).obj c₁) : h.push ⟶ h₁.push :=
  (tensorReflection (E' ⋙ overBase F U)).map (h.map h₁ r w φ)

/-- **Morphisms from a pushforward** are arrows to the pullback. -/
def pushEquiv (h : HasPush F d c E') (N : D) : (h.push ⟶ N) ≃ (c ⟶ (F.map d).obj (E'.obj N)) :=
  ((tensorReflectionAdjunction (E' ⋙ overBase F U)).homEquiv h.obj N).trans
    ((tensorReflected (E' ⋙ overBase F U)).fullyFaithfulι.homEquiv.trans
      ((represented F U).fullyFaithfulι.homEquiv.trans
        (Equiv.ofBijective _ (bijective_ofArrow (E'.obj N))).symm))

theorem ofArrow_pushEquiv (h : HasPush F d c E') {N : D} (f : h.push ⟶ N) :
    ofArrow (h.pushEquiv N f) =
      ((tensorReflectionAdjunction (E' ⋙ overBase F U)).homEquiv h.obj N f).hom.hom :=
  Equiv.ofBijective_apply_symm_apply _ (bijective_ofArrow (E'.obj N)) _

theorem pushEquiv_comp (h : HasPush F d c E') {N N' : D} (f : h.push ⟶ N) (g : N ⟶ N') :
    h.pushEquiv N' (f ≫ g) = h.pushEquiv N f ≫ (F.map d).map (E'.map g) := by
  refine (bijective_ofArrow _).1 ?_
  refine (ofArrow_pushEquiv h (f ≫ g)).trans (Eq.trans ?_ (ofArrow_comp _ _).symm)
  rw [ofArrow_pushEquiv]
  exact congrArg (·.hom.hom)
    ((tensorReflectionAdjunction (E' ⋙ overBase F U)).homEquiv_naturality_right (X := h.obj) f g)

theorem pushEquiv_pushMap_comp (h : HasPush F d c E') (h₁ : HasPush F d₁ c₁ E') {r : E ⟶ E₁}
    (w : r ≫ d₁ = d) (φ : c ⟶ (F.map r).obj c₁) {N : D} (f : h₁.push ⟶ N) :
    h.pushEquiv N (h.pushMap h₁ r w φ ≫ f) =
      φ ≫ (F.map r).map (h₁.pushEquiv N f) ≫ (F.comp w).hom.app (E'.obj N) := by
  refine (bijective_ofArrow _).1 ?_
  refine (ofArrow_pushEquiv h _).trans (Eq.trans ?_ (comp_ofArrow w φ _).symm)
  rw [ofArrow_pushEquiv]
  exact congrArg (·.hom.hom)
    ((tensorReflectionAdjunction (E' ⋙ overBase F U)).homEquiv_naturality_left (Y := N)
      (h.map h₁ r w φ) f)

/-- The universal arrow to the pullback of the pushforward. -/
def arrow (h : HasPush F d c E') : c ⟶ (F.map d).obj (E'.obj h.push) :=
  h.pushEquiv h.push (𝟙 _)

theorem pushEquiv_apply (h : HasPush F d c E') {N : D} (f : h.push ⟶ N) :
    h.pushEquiv N f = h.arrow ≫ (F.map d).map (E'.map f) :=
  (congrArg _ (Category.id_comp f).symm).trans (h.pushEquiv_comp (𝟙 _) f)

theorem arrow_comp_pushMap (h : HasPush F d c E') (h₁ : HasPush F d₁ c₁ E') {r : E ⟶ E₁}
    (w : r ≫ d₁ = d) (φ : c ⟶ (F.map r).obj c₁) :
    h.arrow ≫ (F.map d).map (E'.map (h.pushMap h₁ r w φ)) =
      φ ≫ (F.map r).map h₁.arrow ≫ (F.comp w).hom.app (E'.obj h₁.push) :=
  (h.pushEquiv_apply _).symm.trans ((congrArg _ (Category.comp_id _).symm).trans
    (h.pushEquiv_pushMap_comp h₁ w φ (𝟙 h₁.push)))

theorem hom_ext (h : HasPush F d c E') {N : D} {f g : h.push ⟶ N}
    (e : h.arrow ≫ (F.map d).map (E'.map f) = h.arrow ≫ (F.map d).map (E'.map g)) : f = g :=
  (h.pushEquiv N).injective ((h.pushEquiv_apply f).trans (e.trans (h.pushEquiv_apply g).symm))

variable (F E') in
/-- The pushforward from `U` is the object itself. -/
def baseIso (N : D) : (base F E' N).push ≅ N :=
  (asIso (tensorReflectionAdjunction (E' ⋙ overBase F U)).counit).app N

theorem pushEquiv_baseIso (N : D) :
    (base F E' N).pushEquiv N (baseIso F E' N).hom = (F.idIso (E'.obj N)).hom := by
  refine (bijective_ofArrow _).1 ((ofArrow_pushEquiv _ _).trans
    (Eq.trans ?_ (ofArrow_idIso _).symm))
  exact congrArg (·.hom.hom) ((Equiv.eq_symm_apply _).1
    ((tensorReflectionAdjunction (E' ⋙ overBase F U)).homEquiv_symm_id N).symm)

/-- Morphisms of `D` as morphisms of pushforwards from `U`. -/
theorem pushMap_comp_baseIso {N N' : D} (g : N ⟶ N') :
    (base F E' N).pushMap (base F E' N') (𝟙 U) (Category.id_comp _)
        (E'.map g ≫ (F.idIso (E'.obj N')).hom) ≫ (baseIso F E' N').hom =
      (baseIso F E' N).hom ≫ g := by
  refine ((base F E' N).pushEquiv N').injective ?_
  rw [pushEquiv_pushMap_comp, pushEquiv_comp, pushEquiv_baseIso, pushEquiv_baseIso,
    F.idIso_naturality, F.map_idIso, Category.comp_id]

end Push

section Tensor

variable [BraidedCategory S] [IsCommMonObj U] [E'.IsEquivalence] [HasConvolution F U]

theorem tensor (h : HasPush F d c E') (h₁ : HasPush F d₁ c₁ E') :
    HasPush F ((fst E E₁ ≫ d) * (snd E E₁ ≫ d₁)) ((F.map (fst E E₁)).obj c ⊗
      (F.map (snd E E₁)).obj c₁) E' :=
  (tensorReflected _).prop_of_iso (isoMk _ (exteriorIso d c d₁ c₁)).symm
    ((tensorReflected _).prop_tensor h h₁)

/-- **Convolution products of pushforwards** are the pushforwards of exterior products. -/
def tensorIso (h : HasPush F d c E') (h₁ : HasPush F d₁ c₁ E') :
    letI := convolution F E'
    (h.tensor h₁).push ≅ h.push ⊗ h₁.push :=
  (tensorReflection _).mapIso (X := (h.tensor h₁).obj) (Y := h.obj ⊗ h₁.obj)
    (ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (exteriorIso d c d₁ c₁))) ≪≫
      convolutionProdIso h.obj h₁.obj

variable {B B₁ : S} {b : B ⟶ U} {a : 𝒜 B} {b₁ : B₁ ⟶ U} {a₁ : 𝒜 B₁}

theorem tensorIso_naturality (g : HasPush F b a E') (h : HasPush F d c E') {r : B ⟶ E}
    (w : r ≫ d = b) (φ : a ⟶ (F.map r).obj c) (g₁ : HasPush F b₁ a₁ E') (h₁ : HasPush F d₁ c₁ E')
    {r₁ : B₁ ⟶ E₁} (w₁ : r₁ ≫ d₁ = b₁) (φ₁ : a₁ ⟶ (F.map r₁).obj c₁) :
    letI := convolution F E'
    (g.tensor g₁).pushMap (h.tensor h₁) (r ⊗ₘ r₁) (degree_exterior w w₁) (exteriorArrow φ φ₁) ≫
        (h.tensorIso h₁).hom =
      (g.tensorIso g₁).hom ≫ (g.pushMap h r w φ ⊗ₘ g₁.pushMap h₁ r₁ w₁ φ₁) := by
  have e : (g.tensor g₁).map (h.tensor h₁) (r ⊗ₘ r₁) (degree_exterior w w₁) (exteriorArrow φ φ₁) ≫
      (ObjectProperty.homMk (ObjectProperty.homMk (exteriorIso d c d₁ c₁).hom) :
        (h.tensor h₁).obj ⟶ h.obj ⊗ h₁.obj) =
      (ObjectProperty.homMk (ObjectProperty.homMk (exteriorIso b a b₁ a₁).hom) :
        (g.tensor g₁).obj ⟶ g.obj ⊗ g₁.obj) ≫ (g.map h r w φ ⊗ₘ g₁.map h₁ r₁ w₁ φ₁) :=
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (exteriorIso_naturality w φ w₁ φ₁))
  have e' := congrArg (tensorReflection _).map e
  rw [Functor.map_comp, Functor.map_comp] at e'
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e').trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (convolutionProdIso_naturality _ _)

variable (F E') in
/-- Exterior products of morphisms of `D`. -/
def exteriorMap {N N' M M' : D} (g : N ⟶ N') (g₁ : M ⟶ M') :
    ((base F E' N).tensor (base F E' M)).push ⟶ ((base F E' N').tensor (base F E' M')).push :=
  ((base F E' N).tensor (base F E' M)).pushMap ((base F E' N').tensor (base F E' M')) (𝟙 U ⊗ₘ 𝟙 U)
    (degree_exterior (Category.id_comp _) (Category.id_comp _))
      (exteriorArrow (E'.map g ≫ (F.idIso (E'.obj N')).hom) (E'.map g₁ ≫ (F.idIso (E'.obj M')).hom))

variable (F E') in
/-- The convolution product as a pushforward. -/
def baseTensorIso (N M : D) :
    letI := convolution F E'
    ((base F E' N).tensor (base F E' M)).push ≅ N ⊗ M :=
  letI := convolution F E'
  (base F E' N).tensorIso (base F E' M) ≪≫ (baseIso F E' N ⊗ᵢ baseIso F E' M)

theorem exteriorMap_comp_baseTensorIso {N N' M M' : D} (g : N ⟶ N') (g₁ : M ⟶ M') :
    letI := convolution F E'
    exteriorMap F E' g g₁ ≫ (baseTensorIso F E' N' M').hom =
      (baseTensorIso F E' N M).hom ≫ (g ⊗ₘ g₁) := by
  let := convolution F E'
  have h := tensorIso_naturality (base F E' N) (base F E' N') (Category.id_comp _)
    (E'.map g ≫ (F.idIso (E'.obj N')).hom) (base F E' M) (base F E' M') (Category.id_comp _)
    (E'.map g₁ ≫ (F.idIso (E'.obj M')).hom)
  rw [exteriorMap, baseTensorIso, baseTensorIso, Iso.trans_hom, reassoc_of% h, Iso.trans_hom,
    Category.assoc, tensorIso_hom, tensorIso_hom, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, pushMap_comp_baseIso, pushMap_comp_baseIso]

end Tensor

end HasPush

end CategoryTheory

end
