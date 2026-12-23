import Canon.Lemmas.ClassicalLanglands.Connection.PullbackTransport
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Scale
import Canon.RepresentationTheory.Springer.Exotic.Grading.SheafEquivariance

/-!
# Weights of morphisms between equivariant sheaves

The weights of morphisms between `𝔾ₘ`-equivariant sheaves add up under composition, and a function
on the scheme acts on every equivariant sheaf with its own weight.

## Main results

* `ComplementaryLemmas.SheafEquivariance.id_mem_weight`, `ComplementaryLemmas.SheafEquivariance.comp_mem_weight`.
* `ComplementaryLemmas.SheafEquivariance.globalSMul_mem_weight`: functions.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry Scheme.Modules
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace ComplementaryLemmas

section Scalars

variable {X Y : Scheme.{u}}

/-- Global functions act naturally. -/
theorem globalSMul_naturality {M N : X.Modules} (f : M ⟶ N) (r : Γ(X, ⊤)) :
    globalSMul M r ≫ f = f ≫ globalSMul N r :=
  scale_naturality f r

/-- Inverse image turns multiplication by a function into multiplication by its inverse image. -/
theorem pullback_map_globalSMul (f : X ⟶ Y) (M : Y.Modules) (r : Γ(Y, ⊤)) :
    (Scheme.Modules.pullback f).map (globalSMul M r) =
      globalSMul ((Scheme.Modules.pullback f).obj M) (f.appTop r) := by
  change (Scheme.Modules.pullback f).map (scale M r) = scale _ (f.appTop r)
  refine pullback_hom_ext fun U x => ?_
  rw [pullbackSection_naturality, scale_app, scale_app, pullbackSection_smul]
  congr 1
  have h : Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ f.appLE U (f ⁻¹ᵁ U) le_rfl =
      f.appTop ≫ X.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op := by
    rw [Scheme.Hom.map_appLE]
    rfl
  exact ConcreteCategory.congr_hom h r

end Scalars

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k)))

/-- The character of exponent zero is one. -/
theorem gmCharacter_zero : gmCharacter X 0 = 1 := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).inv
      (LaurentPolynomial.T 0) = 1 := by
    rw [LaurentPolynomial.T_zero, map_one]
  exact (congrArg (fst (multiplicativeGroup k) X).left.appTop h).trans (map_one _)

/-- The exponents of characters add up under multiplication. -/
theorem gmCharacter_add (m n : ℤ) : gmCharacter X (m + n) = gmCharacter X m * gmCharacter X n := by
  have h : (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).inv
      (LaurentPolynomial.T (m + n)) =
        (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).inv (LaurentPolynomial.T m) *
          (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial k))).inv (LaurentPolynomial.T n) := by
    rw [LaurentPolynomial.T_add, map_mul]
  exact (congrArg (fst (multiplicativeGroup k) X).left.appTop h).trans (map_mul _ _ _)

variable {X} [ModObj (multiplicativeGroup k) X] {E F G : X.left.Modules}
  (φ : SheafEquivariance (multiplicativeGroup k) X E)
  (ψ : SheafEquivariance (multiplicativeGroup k) X F)
  (χ : SheafEquivariance (multiplicativeGroup k) X G)

namespace SheafEquivariance

/-- The weight of a morphism, as an equation. -/
theorem mem_weight_iff {n : ℤ} {f : E ⟶ F} : f ∈ φ.weight ψ n ↔
    φ.iso.hom ≫ (Scheme.Modules.pullback (snd (multiplicativeGroup k) X).left).map f =
      (Scheme.Modules.pullback
        (γ[multiplicativeGroup k, X] : multiplicativeGroup k ⊗ X ⟶ X).left).map f ≫
        ψ.iso.hom ≫ globalSMul _ (gmCharacter X n) :=
  Iff.rfl

/-- The identity has weight zero. -/
theorem id_mem_weight : 𝟙 E ∈ φ.weight φ 0 := by
  rw [mem_weight_iff, gmCharacter_zero, map_one, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  exact (Category.comp_id _).symm

variable {φ ψ χ}

/-- The weights add up under composition. -/
theorem comp_mem_weight {m n : ℤ} {f : E ⟶ F} {g : F ⟶ G} (hf : f ∈ φ.weight ψ m)
    (hg : g ∈ ψ.weight χ n) : f ≫ g ∈ φ.weight χ (m + n) := by
  rw [mem_weight_iff] at hf hg ⊢
  rw [Functor.map_comp, Functor.map_comp, reassoc_of% hf, globalSMul_naturality, reassoc_of% hg,
    Category.assoc, gmCharacter_add, map_mul]
  rfl

variable (φ)

/-- A function `r` on `X` with `r(t⁻¹ x) = t ^ n r(x)` acts with weight `n`. -/
theorem globalSMul_mem_weight {n : ℤ} {r : Γ(X.left, ⊤)}
    (hr : (snd (multiplicativeGroup k) X).left.appTop r =
      (γ[multiplicativeGroup k, X] : multiplicativeGroup k ⊗ X ⟶ X).left.appTop r *
        gmCharacter X n) : globalSMul E r ∈ φ.weight φ n := by
  rw [mem_weight_iff, pullback_map_globalSMul, pullback_map_globalSMul, hr, ← Category.assoc,
    globalSMul_naturality, Category.assoc, mul_comm, map_mul]
  rfl

end SheafEquivariance

end ComplementaryLemmas
