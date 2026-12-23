import Canon.Lemmas.CategoryTheory.Monoidal.PushFunctor
import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLineAdjoint

/-!
# Compact pushforwards

Let `D` have the convolution product of the objects over a commutative monoid object `U`.  If
pullback preserves coproducts, then pushforwards in `D` of compact objects are compact.  So the
convolution product of two pushforwards is compact if the exterior product is.

## Main results

* `CategoryTheory.HasPush.factorsFiniteSums_push`
* `CategoryTheory.HasPush.factorsFiniteSums_tensor`
-/

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.HasPush

open Limits MonoidalCategory CartesianMonoidalCategory Triangulated.CompactThick

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] [∀ A, Preadditive (𝒜 A)]
  {F : TensorPullback 𝒜} [∀ {A B : S} (f : A ⟶ B), (F.map f).Additive] {U E E₁ : S} {d : E ⟶ U}
  {c : 𝒜 E} {d₁ : E₁ ⟶ U} {c₁ : 𝒜 E₁} [CartesianMonoidalCategory S] [MonObj U] {D : Type*}
  [Category* D] [Preadditive D] {E' : D ⥤ 𝒜 U} [E'.Additive] [∀ A, HasCoproducts.{w} (𝒜 A)]
  [∀ {A B : S} (f : A ⟶ B) (J : Type w), PreservesColimitsOfShape (Discrete J) (F.map f)]

attribute [local instance] Hom.monoid Hom.commMonoid

/-- **Pushforwards of compact objects are compact.** -/
theorem factorsFiniteSums_push [E'.IsEquivalence] (h : HasPush F d c E')
    (hc : factorsFiniteSums.{w} (𝒜 E) c) : factorsFiniteSums.{w} D h.push := by
  refine Functor.IsUniversalArrowTo.factorsFiniteSums (Q := E' ⋙ F.map d) (g := h.arrow)
    (fun N => ?_) hc
  exact (funext fun f => h.pushEquiv_apply f) ▸ (h.pushEquiv N).bijective

/-- **Convolution products of pushforwards are compact** if exterior products are. -/
theorem factorsFiniteSums_tensor [BraidedCategory S] [IsCommMonObj U] [E'.IsEquivalence]
    [HasConvolution F U] (h : HasPush F d c E') (h₁ : HasPush F d₁ c₁ E')
    (hc : factorsFiniteSums.{w} (𝒜 (E ⊗ E₁))
      ((F.map (fst E E₁)).obj c ⊗ (F.map (snd E E₁)).obj c₁)) :
    letI := convolution F E'
    factorsFiniteSums.{w} D (h.push ⊗ h₁.push) :=
  (factorsFiniteSums.{w} D).prop_of_iso (h.tensorIso h₁) ((h.tensor h₁).factorsFiniteSums_push hc)

end CategoryTheory.HasPush
