import Canon.CategoryTheory.Enriched.Cosmos
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic

universe w u u₁ v

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory

/-- The `Type`-enrichment of an ordinary category `C`, read back as an ordinary category,
has the composition of `C`: a `Set`-enriched category is exactly an ordinary category.
Catalogue: ht-def-enriched-category-3. -/
theorem categoryOfEnrichedCategoryType_comp (C : Type u₁) [Category.{v} C] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    @CategoryStruct.comp C (@Category.toCategoryStruct C
      (enrichedCategoryTypeEquivCategory C (enrichedCategoryTypeOfCategory C))) X Y Z f g =
      f ≫ g :=
  rfl

/-- The category of types, with its cartesian closed structure, is a cosmos.
Catalogue: ht-def-cosmos. -/
theorem isCosmos_type : IsCosmos (Type u) :=
  ⟨inferInstance, inferInstance⟩

/-- The modules over a commutative ring, with their tensor product, are a cosmos.
Catalogue: ht-def-cosmos. -/
theorem isCosmos_moduleCat (R : Type u) [CommRing R] : IsCosmos (ModuleCat.{u} R) :=
  ⟨inferInstance, inferInstance⟩

/-- The finite-dimensional vector spaces are closed symmetric monoidal, but they are no cosmos: they
have no sum of infinitely many lines.
Catalogue: ht-def-cosmos. -/
theorem not_isCosmos_fgModuleCat (K : Type) [Field K] : ¬ IsCosmos (FGModuleCat K) := by
  classical
  intro h
  have : HasColimits (FGModuleCat K) := h.hasColimits
  let L : FGModuleCat K := FGModuleCat.of K K
  let v : ℕ → (∐ fun _ : ℕ => L : FGModuleCat K) := fun i =>
    (Sigma.ι (fun _ : ℕ => L) i).hom.hom (1 : K)
  let p : ℕ → ((∐ fun _ : ℕ => L) ⟶ L) := fun j => Sigma.desc fun i => if i = j then 𝟙 L else 0
  have hp : ∀ i j, (p j).hom.hom (v i) = if i = j then (1 : K) else 0 := fun i j => by
    have e : Sigma.ι (fun _ : ℕ => L) i ≫ p j = if i = j then 𝟙 L else 0 := colimit.ι_desc _ _
    refine (congrArg (fun f : L ⟶ L => f.hom.hom (1 : K)) e).trans ?_
    split_ifs <;> rfl
  have hv : LinearIndependent K v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have e := congrArg (p i).hom.hom hg
    rw [map_sum, map_zero] at e
    simpa [hp, hi] using e
  have := hv.finite_of_isNoetherian
  exact not_finite ℕ

section Cosmos

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] [IsCosmos V]

/-- A cosmos has countable coproducts (it is cocomplete, not merely finitely cocomplete).
Catalogue: ht-def-cosmos. -/
theorem IsCosmos.hasCoproductsOfShape_ulift_nat : HasCoproductsOfShape (ULift.{w} ℕ) V := by
  have : HasColimits V := IsCosmos.hasColimits
  infer_instance

/-- A cosmos has countable products (it is complete, not merely finitely complete).
Catalogue: ht-def-cosmos. -/
theorem IsCosmos.hasProductsOfShape_ulift_nat : HasProductsOfShape (ULift.{w} ℕ) V := by
  have : HasLimits V := IsCosmos.hasLimits
  infer_instance

end Cosmos

section Agreement

variable (V : Type u) [Category.{w} V] [MonoidalCategory V]

/-- Agreement: Mathlib's `EnrichedCategory V C` is the `V`-category of the source.
Every `EnrichedCategory V C` satisfies the source's unit and associativity diagrams, written
with `id ⊗ f` / `f ⊗ id` and the unit isomorphisms `𝟙 ⊗ M(X,Y) ≅ M(X,Y) ≅ M(X,Y) ⊗ 𝟙`; and
conversely any hom objects `Hom`, units `i` and compositions `c` satisfying those diagrams are
the hom objects, units and composition of an `EnrichedCategory V C`. Composition is written in
diagrammatic order `M(X,Y) ⊗ M(Y,Z) ⟶ M(X,Z)` (the module's convention, see its docstring).
Catalogue: ht-def-enriched-category-3. -/
theorem enrichedCategory_agreement (C : Type u₁) :
    (∀ [EnrichedCategory V C],
      (∀ X Y : C, (λ_ (X ⟶[V] Y)).inv ≫ (eId V X ⊗ₘ 𝟙 _) ≫ eComp V X X Y = 𝟙 _) ∧
      (∀ X Y : C, (ρ_ (X ⟶[V] Y)).inv ≫ (𝟙 _ ⊗ₘ eId V Y) ≫ eComp V X Y Y = 𝟙 _) ∧
      ∀ W X Y Z : C, (eComp V W X Y ⊗ₘ 𝟙 _) ≫ eComp V W Y Z =
        (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ eComp V X Y Z) ≫ eComp V W X Z) ∧
    ∀ (Hom : C → C → V) (i : ∀ X, 𝟙_ V ⟶ Hom X X)
      (c : ∀ X Y Z, Hom X Y ⊗ Hom Y Z ⟶ Hom X Z),
      (∀ X Y, (λ_ (Hom X Y)).inv ≫ (i X ⊗ₘ 𝟙 _) ≫ c X X Y = 𝟙 _) →
      (∀ X Y, (ρ_ (Hom X Y)).inv ≫ (𝟙 _ ⊗ₘ i Y) ≫ c X Y Y = 𝟙 _) →
      (∀ W X Y Z, (c W X Y ⊗ₘ 𝟙 _) ≫ c W Y Z =
        (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ c X Y Z) ≫ c W X Z) →
      ∃ E : EnrichedCategory V C, E.Hom = Hom ∧ HEq E.id i ∧ HEq E.comp c := by
  refine ⟨⟨fun X Y => ?_, fun X Y => ?_, fun W X Y Z => ?_⟩, ?_⟩
  · simpa only [tensorHom_id] using e_id_comp V X Y
  · simpa only [id_tensorHom] using e_comp_id V X Y
  · simpa only [tensorHom_id, id_tensorHom] using (e_assoc' V W X Y Z).symm
  · intro Hom i c h₁ h₂ h₃
    refine ⟨⟨Hom, i, c, ?_, ?_, ?_⟩, rfl, HEq.rfl, HEq.rfl⟩
    · intro X Y
      simpa only [tensorHom_id] using h₁ X Y
    · intro X Y
      simpa only [id_tensorHom] using h₂ X Y
    · intro W X Y Z
      rw [Iso.inv_comp_eq]
      simpa only [tensorHom_id, id_tensorHom] using h₃ W X Y Z

/-- Agreement: for a `V`-category `M` and maps `f : X' ⟶ X`, `g : Y ⟶ Y'` of its
underlying category `ForgetEnrichment V M` (elements `f : 𝟙 ⟶ M(X', X)`, `g : 𝟙 ⟶ M(Y, Y')`),
Mathlib's `eHomWhiskerRight V f Y` is the source's `f^*`, the composite
`M(X,Y) ≅ 𝟙 ⊗ M(X,Y) ⟶ M(X',X) ⊗ M(X,Y) ⟶ M(X',Y)` (`f ⊗ id`, then compose), and
`eHomWhiskerLeft V X g` is the source's `g_*`, the composite
`M(X,Y) ≅ M(X,Y) ⊗ 𝟙 ⟶ M(X,Y) ⊗ M(Y,Y') ⟶ M(X,Y')` (`id ⊗ g`, then compose).
Catalogue: ht-con-induced-maps-on-hom-objects-of-a-v-category. -/
theorem eHomWhiskerRight_agreement {M : Type u₁} [EnrichedCategory V M] {X' X Y Y' : M}
    (f : ForgetEnrichment.of V X' ⟶ ForgetEnrichment.of V X)
    (g : ForgetEnrichment.of V Y ⟶ ForgetEnrichment.of V Y') :
    eHomWhiskerRight V f (ForgetEnrichment.of V Y) =
        (λ_ (X ⟶[V] Y)).inv ≫ (ForgetEnrichment.homTo V f ⊗ₘ 𝟙 _) ≫ eComp V X' X Y ∧
      eHomWhiskerLeft V (ForgetEnrichment.of V X) g =
        (ρ_ (X ⟶[V] Y)).inv ≫ (𝟙 _ ⊗ₘ ForgetEnrichment.homTo V g) ≫ eComp V X Y Y' := by
  constructor
  · rw [tensorHom_id]
    rfl
  · rw [id_tensorHom]
    rfl

end Agreement

end CategoryTheory
