import Canon.Lemmas.CategoryTheory.Monoidal.PushCoefficients

/-!
# Pushforwards from one base

Let `D` have the convolution product of the objects over a commutative monoid object `U`, and let
all objects over `E` have pushforwards in `D`, along a map `d` from `E` to `U`.  They give a functor
that is left adjoint to the pullback.  If `d` is idempotent, then an arrow to a tensor product of
two objects over `E` gives a map to the convolution product of their pushforwards.  On maps from the
unit these maps are given by the arrows on the fibre.

## Main definitions

* `CategoryTheory.pushFunctor`: the functor, with `CategoryTheory.pushAdjunction`.
* `CategoryTheory.pushToProd`: maps to convolution products.

## Main results

* `CategoryTheory.coeff_comp_pushFunctor_map`, `CategoryTheory.coeff_comp_pushToProd`: these maps on
  maps from the unit.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open MonoidalCategory CartesianMonoidalCategory Functor.OplaxMonoidal GradedSystem

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {U E : S}
  {d : E ⟶ U} [CartesianMonoidalCategory S] [MonObj U] {D : Type*} [Category* D] {E' : D ⥤ 𝒜 U}

attribute [local instance] Hom.monoid Hom.commMonoid

section Functor

variable [E'.Full] [E'.Faithful] (hE : ∀ c : 𝒜 E, HasPush F d c E')

/-- **The pushforward functor.** -/
def pushFunctor : 𝒜 E ⥤ D :=
  Adjunction.leftAdjointOfEquiv (G := E' ⋙ F.map d) (fun c N => (hE c).pushEquiv N)
    fun c _ _ g f => (hE c).pushEquiv_comp f g

/-- Pushforward is left adjoint to pullback. -/
def pushAdjunction : pushFunctor hE ⊣ E' ⋙ F.map d :=
  Adjunction.adjunctionOfEquivLeft (G := E' ⋙ F.map d) (fun c N => (hE c).pushEquiv N)
    fun c _ _ g f => (hE c).pushEquiv_comp f g

theorem pushFunctor_map {c c' : 𝒜 E} (φ : c ⟶ c') : (pushFunctor hE).map φ =
    (hE c).pushMap (hE c') (𝟙 E) (Category.id_comp d) (φ ≫ (F.idIso c').hom) := by
  refine ((hE c).pushEquiv _).symm_apply_eq.2 (Eq.trans ?_ ((hE c).pushEquiv_apply _).symm)
  change φ ≫ (hE c').arrow = _
  rw [HasPush.arrow_comp_pushMap, Category.assoc, ← Category.assoc (F.idIso c').hom,
    F.idIso_naturality, Category.assoc, F.idIso_comp, Category.comp_id]

end Functor

variable [BraidedCategory S] [IsCommMonObj U] [E'.IsEquivalence] [HasConvolution F U]
  (hE : ∀ c : 𝒜 E, HasPush F d c E') {p : 𝟙_ S ⟶ E} (w : p ≫ d = 1) {c c₁ c₂ : 𝒜 E}
  (u : 𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c₂)

/-- The pushforward of a map, on maps from the unit. -/
theorem coeff_comp_pushFunctor_map (φ : c₂ ⟶ c) :
    letI := convolution F E'
    (hE c₂).coeff w u ≫ (pushFunctor hE).map φ = (hE c).coeff w (u ≫ (F.map p).map φ) := by
  let := convolution F E'
  rw [pushFunctor_map]
  refine ((hE c₂).coeff_comp_pushMap w u (hE c) _ _ (Category.comp_id p) w).trans ?_
  rw [Functor.map_comp, Category.assoc, F.map_idIso, Category.comp_id]

variable (hd : d * d = d) (φ : c₂ ⟶ c ⊗ c₁)

/-- **A map from a pushforward to a convolution product.** -/
def pushToProd :
    letI := convolution F E'
    (pushFunctor hE).obj c₂ ⟶ (pushFunctor hE).obj c ⊗ (pushFunctor hE).obj c₁ :=
  (hE c₂).toProd (hE c) (hE c₁) (r := 𝟙 E) (r₁ := 𝟙 E)
    (by rw [Category.id_comp, hd]) (φ ≫ ((F.idIso c).hom ⊗ₘ (F.idIso c₁).hom))

/-- **Maps to convolution products on maps from the unit.** -/
theorem coeff_comp_pushToProd [∀ A, Preadditive (𝒜 A)] [Preadditive D]
    [∀ {A B : S} (f : A ⟶ B), (F.map f).Additive] [E'.Additive] {ι : Type*} (s : Finset ι)
    (v : ι → (𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c)) (v₁ : ι → (𝟙_ (𝒜 (𝟙_ S)) ⟶ (F.map p).obj c₁))
    (e : u ≫ (F.map p).map φ ≫ δ (F.map p) _ _ = ∑ i ∈ s, (λ_ _).inv ≫ (v i ⊗ₘ v₁ i)) :
    letI := convolution F E'
    (hE c₂).coeff w u ≫ pushToProd hE hd φ =
      ∑ i ∈ s, (λ_ (𝟙_ D)).inv ≫ ((hE c).coeff w (v i) ⊗ₘ (hE c₁).coeff w (v₁ i)) := by
  refine (hE c₂).coeff_comp_toProd (hE c) (hE c₁) _ _ w u (Category.comp_id p) (Category.comp_id p)
    w w s v v₁ (Eq.trans ?_ e)
  rw [Functor.map_comp, Category.assoc, ← δ_natural_assoc, tensorHom_comp_tensorHom, F.map_idIso,
    F.map_idIso, id_tensorHom_id, Category.comp_id]

end CategoryTheory

end
