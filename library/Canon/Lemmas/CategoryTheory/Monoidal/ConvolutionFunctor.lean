import Canon.Lemmas.CategoryTheory.Monoidal.PushFunctor
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Convolution with an object as a functor

Let `D` have the convolution product of the objects over a commutative monoid object `U`, and let
all objects over `U ⊗ U` have pushforwards in `D`.  Then the convolution product with an object is
the pushforward of the exterior product with it.  So convolution is exact and preserves colimits if
pullbacks and tensor products do.

## Main results

* `CategoryTheory.exists_tensorRight_iso`: convolution with an object.
* `CategoryTheory.exists_isTriangulated_convolution`: convolution is exact.
* `CategoryTheory.preservesColimitsOfShape_convolution`: convolution preserves colimits.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open Limits MonoidalCategory CartesianMonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  GradedSystem TensorPullback

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}

namespace TensorPullback

/-- Tensor products and pullbacks along the identity. -/
theorem idIso_tensorHom_μ (F : TensorPullback 𝒜) {A : S} (c c' : 𝒜 A) :
    ((F.idIso c).hom ⊗ₘ (F.idIso c').hom) ≫ μ (F.map (𝟙 A)) c c' = (F.idIso (c ⊗ c')).hom := by
  have w : 𝟙 A ≫ 𝟙 A = 𝟙 A := Category.comp_id _
  have h := map_tensorHom_μ w (F.idIso c).hom (F.idIso c').hom
  rw [map_idIso, map_idIso, id_tensorHom_id, Category.comp_id, ← Category.assoc] at h
  refine (F.map (𝟙 A)).map_injective ((cancel_mono ((F.comp w).hom.app (c ⊗ c'))).1 ?_)
  rw [map_idIso]
  exact (cancel_mono (δ (F.map (𝟙 A)) c c')).1 (h.trans (Category.id_comp _).symm)

theorem squareArrow_idIso {A B : S} {p : A ⟶ B} (e : 𝟙 A ≫ p = p ≫ 𝟙 B) {c c' : 𝒜 B} (f : c ⟶ c') :
    squareArrow e (f ≫ (F.idIso c').hom) = (F.map p).map f ≫ (F.idIso _).hom := by
  have h {t : A ⟶ B} (h₁ : p ≫ 𝟙 B = t) (h₂ : 𝟙 A ≫ p = t) : (F.map p).map (F.idIso c').hom ≫
      (F.comp h₁).hom.app c' ≫ (F.comp h₂).inv.app c' = (F.idIso _).hom := by
    obtain rfl : p = t := (Category.comp_id p).symm.trans h₁
    have h := F.idIso_comp p h₂ c'
    rw [← Category.assoc, map_idIso, Category.id_comp, ← cancel_mono ((F.comp h₂).hom.app c'), h]
    exact (F.comp h₂).inv_hom_id_app c'
  rw [squareArrow, Functor.map_comp, Category.assoc, h]

end TensorPullback

variable [CartesianMonoidalCategory S]

/-- Exterior products of arrows of objects. -/
theorem GradedSystem.exteriorArrow_idIso {A B : S} {c c' : 𝒜 A} {b b' : 𝒜 B} (f : c ⟶ c')
    (g : b ⟶ b') {C : S} {d : A ⊗ B ⟶ C} (w : (𝟙 A ⊗ₘ 𝟙 B) ≫ d = d) {x : 𝒜 C}
    (a : (F.map (fst A B)).obj c' ⊗ (F.map (snd A B)).obj b' ⟶ (F.map d).obj x) :
    exteriorArrow (f ≫ (F.idIso c').hom) (g ≫ (F.idIso b').hom) ≫ (F.map (𝟙 A ⊗ₘ 𝟙 B)).map a ≫
      (F.comp w).hom.app x = ((F.map (fst A B)).map f ⊗ₘ (F.map (snd A B)).map g) ≫ a := by
  have h {s : A ⊗ B ⟶ A ⊗ B} (hs : 𝟙 (A ⊗ B) = s) (e : s ≫ fst A B = fst A B ≫ 𝟙 A)
      (e' : s ≫ snd A B = snd A B ≫ 𝟙 B) (w : s ≫ d = d) :
      ((squareArrow e (f ≫ (F.idIso c').hom) ⊗ₘ squareArrow e' (g ≫ (F.idIso b').hom)) ≫
        μ (F.map s) _ _) ≫ (F.map s).map a ≫ (F.comp w).hom.app x =
          ((F.map (fst A B)).map f ⊗ₘ (F.map (snd A B)).map g) ≫ a := by
    subst hs
    have h := F.idIso_tensorHom_μ ((F.map (fst A B)).obj c') ((F.map (snd A B)).obj b')
    rw [squareArrow_idIso, squareArrow_idIso, ← tensorHom_comp_tensorHom, Category.assoc,
      Category.assoc, reassoc_of% h, ← Category.assoc (F.idIso _).hom, idIso_naturality,
      Category.assoc, idIso_comp, Category.comp_id]
  exact h (id_tensorHom_id A B).symm _ _ w

attribute [local instance] Hom.monoid Hom.commMonoid

variable {U : S} [MonObj U] {D : Type*} [Category* D]

/-- The pushforward of a map and the universal arrows. -/
theorem arrow_comp_pushFunctor_map {E' : D ⥤ 𝒜 U} [E'.Full] [E'.Faithful] {E : S} {d : E ⟶ U}
    (hE : ∀ c : 𝒜 E, HasPush F d c E') {c c' : 𝒜 E} (φ : c ⟶ c') :
    (hE c).arrow ≫ (F.map d).map (E'.map ((pushFunctor hE).map φ)) = φ ≫ (hE c').arrow :=
  ((hE c).pushEquiv_apply _).symm.trans (((hE c).pushEquiv _).apply_symm_apply _)

variable [BraidedCategory S] [IsCommMonObj U] (F) (E' : D ⥤ 𝒜 U) [E'.IsEquivalence]
  [HasConvolution F U] (hE : ∀ c : 𝒜 (U ⊗ U), HasPush F (fst U U * snd U U) c E') (M : D)

include hE

/-- **Convolution with an object** is the pushforward of the exterior product with it. -/
theorem exists_tensorRight_iso :
    letI := convolution F E'
    ∃ (d : U ⊗ U ⟶ U) (h : ∀ c : 𝒜 (U ⊗ U), HasPush F d c E'),
      Nonempty (E' ⋙ F.map (fst U U) ⋙ tensorRight ((F.map (snd U U)).obj (E'.obj M)) ⋙
        pushFunctor h ≅ tensorRight M) := by
  let := convolution F E'
  have h (c : 𝒜 (U ⊗ U)) : HasPush F ((fst U U ≫ 𝟙 U) * (snd U U ≫ 𝟙 U)) c E' := by
    rw [Category.comp_id, Category.comp_id]
    exact hE c
  refine ⟨_, h, ⟨NatIso.ofComponents (fun N => HasPush.baseTensorIso F E' N M) fun {N N'} g => ?_⟩⟩
  have e := HasPush.exteriorMap_comp_baseTensorIso (F := F) (E' := E') g (𝟙 M)
  rw [tensorHom_id] at e
  refine Eq.trans (congrArg (· ≫ (HasPush.baseTensorIso F E' N' M).hom) ?_) e
  refine (h _).hom_ext ?_
  refine Eq.trans ?_ (HasPush.arrow_comp_pushMap (h _) (h _) _ _).symm
  refine Eq.trans ?_ (exteriorArrow_idIso _ _ _ _).symm
  refine (arrow_comp_pushFunctor_map h _).trans ?_
  rw [Functor.map_id, Functor.map_id, tensorHom_id]
  rfl

/-- **Convolution preserves colimits** if pullbacks and tensor products do. -/
theorem preservesColimitsOfShape_convolution {J : Type*} [Category* J]
    [∀ {A B : S} (f : A ⟶ B), PreservesColimitsOfShape J (F.map f)]
    [∀ {A : S} (c : 𝒜 A), PreservesColimitsOfShape J (tensorRight c)] :
    letI := convolution F E'
    PreservesColimitsOfShape J (tensorRight M) := by
  let := convolution F E'
  obtain ⟨d, h, ⟨e⟩⟩ := exists_tensorRight_iso F E' hE M
  have := (pushAdjunction h).leftAdjoint_preservesColimits
  exact preservesColimitsOfShape_of_natIso e

variable [∀ A, HasShift (𝒜 A) ℤ] [∀ A, HasZeroObject (𝒜 A)] [∀ A, Preadditive (𝒜 A)]
  [∀ (A) (n : ℤ), (shiftFunctor (𝒜 A) n).Additive] [∀ A, Pretriangulated (𝒜 A)]
  [∀ {A B : S} (f : A ⟶ B), (F.map f).CommShift ℤ]
  [∀ {A B : S} (f : A ⟶ B), (F.map f).IsTriangulated]
  [∀ {A : S} (c : 𝒜 A), (tensorRight c).CommShift ℤ]
  [∀ {A : S} (c : 𝒜 A), (tensorRight c).IsTriangulated] [HasShift D ℤ] [HasZeroObject D]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [E'.CommShift ℤ]
  [E'.IsTriangulated]

/-- **Convolution is exact** if pullbacks and tensor products are. -/
theorem exists_isTriangulated_convolution :
    letI := convolution F E'
    ∃ _ : (tensorRight M).CommShift ℤ, (tensorRight M).IsTriangulated := by
  let := convolution F E'
  obtain ⟨d, h, ⟨e⟩⟩ := exists_tensorRight_iso F E' hE M
  let adj := pushAdjunction h
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  let := Functor.CommShift.ofIso e ℤ
  have := Functor.CommShift.ofIso_compatibility e ℤ
  exact ⟨inferInstance, Functor.isTriangulated_of_iso e⟩

end CategoryTheory

end
