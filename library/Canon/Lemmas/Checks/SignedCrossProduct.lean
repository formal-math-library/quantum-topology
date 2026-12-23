/-
The relative cup product and the cross product formed with the signs of Milnor and Stasheff.
-/
import Canon.Lemmas.Checks.CochainCup
import Canon.Lemmas.RelativeCohomology.CrossProduct

/-!
# Cup and cross products with signs

Milnor and Stasheff give the product of a `p`-cochain `φ` and a `q`-cochain `ψ` the sign
`(-1)^(pq)`: its value on a singular simplex is `(-1)^(pq)` times the value of `φ` on the front
face times that of `ψ` on the back face. The relative cup product and the cross product of the
library are formed without this sign. Those formed with it are `(-1)^(pq)` times those of the
library.

## Main results

* `Checks.SignedCrossProduct.exists_mk_eq_iff_triadCupProduct`: the relative cup product.
* `Checks.SignedCrossProduct.exists_mk_eq_iff_crossProduct`: the cross product.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology
open Checks.CochainCup (front back)

universe u v w

namespace Checks.SignedCrossProduct

section Cup

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A B C : Type v}
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  (m : A →ₗ[R] B →ₗ[R] C) {S T : Set X} (hS : IsOpen (Subtype.val ⁻¹' S : Set ↥(S ∪ T)))
  (hT : IsOpen (Subtype.val ⁻¹' T : Set ↥(S ∪ T))) {p q : ℕ}

/-- **The relative cup product with signs.** Let `π` be the product of the relative cocycles `φ`
and `ψ` with the sign `(-1)^(pq)`. The relative class of the cocycles that differ from `π` by the
coboundary of a cochain vanishing on `S` and on `T` is `(-1)^(pq)` times the relative cup product
of the library. -/
theorem exists_mk_eq_iff_triadCupProduct (φ : relativeCocycles R X A S p)
    (ψ : relativeCocycles R X B T q) {π : singularCochain X C (p + q)}
    (hπ : ∀ σ : C(stdSimplex ℝ (Fin (p + q + 1)), X), π (SingularSimplex.ofMap σ) =
      (-1 : R) ^ (p * q) •
        m (φ.1 (SingularSimplex.ofMap (front σ))) (ψ.1 (SingularSimplex.ofMap (back σ))))
    (c : relativeCohomology R X C (S ∪ T) (p + q)) :
    (∃ (χ : singularCochain X C (p + q)) (hχ : χ ∈ relativeCocycles R X C (S ∪ T) (p + q)),
      (∃ θ ∈ relativeCochains R X C S (p + q - 1) ⊓ relativeCochains R X C T (p + q - 1),
        singularCoboundaryTo R X C (p + q) θ = χ - π) ∧ Submodule.Quotient.mk ⟨χ, hχ⟩ = c) ↔
      c = (-1 : R) ^ (p * q) •
        triadCupProduct m hS hT (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) := by
  have hε : ((-1 : R) ^ (p * q)) * (-1) ^ (p * q) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hcup : π = (-1 : R) ^ (p * q) • cochainCup m p q φ.1 ψ.1 := by
    funext s
    rw [← SingularSimplex.ofMap_toMap s, hπ, Pi.smul_apply, CochainCup.cochainCup_apply]
  constructor
  · rintro ⟨χ, hχ, ⟨θ, hθ, h⟩, rfl⟩
    have key := triadCupProduct_mk m hS hT φ ψ
      (Submodule.smul_mem _ ((-1 : R) ^ (p * q)) hχ) (Submodule.smul_mem _ ((-1 : R) ^ (p * q)) hθ)
      (by rw [map_smul, h, hcup, smul_sub, smul_smul, hε, one_smul])
    have e : (Submodule.Quotient.mk ⟨_, Submodule.smul_mem _ ((-1 : R) ^ (p * q)) hχ⟩ :
        relativeCohomology R X C (S ∪ T) (p + q)) =
        (-1 : R) ^ (p * q) • Submodule.Quotient.mk ⟨χ, hχ⟩ := rfl
    rw [key, e, smul_smul, hε, one_smul]
  · rintro rfl
    obtain ⟨χ, hχ, ⟨θ, hθ, h⟩, hm⟩ := exists_triadCupProduct_mk m hS hT φ ψ
    refine ⟨(-1 : R) ^ (p * q) • χ, Submodule.smul_mem _ _ hχ,
      ⟨(-1 : R) ^ (p * q) • θ, Submodule.smul_mem _ _ hθ, ?_⟩, ?_⟩
    · rw [map_smul, h, hcup, smul_sub]
    · rw [hm]
      rfl

end Cup

section Cross

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Set X} {B : Set Y}
  (hA : IsOpen (Subtype.val ⁻¹' (Prod.fst ⁻¹' A) :
    Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y))))
  (hB : IsOpen (Subtype.val ⁻¹' (Prod.snd ⁻¹' B) :
    Set ↥(Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B : Set (X × Y)))) {m n : ℕ}

/-- **The cross product with signs.** Let `π` be the product of the pull-backs of the relative
cocycles `φ` of `(X, A)` and `ψ` of `(Y, B)` with the sign `(-1)^(mn)`. The class of the relative
cocycles of the product pair that differ from `π` by the coboundary of a cochain vanishing on
`A × Y` and on `X × B` is `(-1)^(mn)` times the cross product of the library. -/
theorem exists_mk_eq_iff_crossProduct (φ : relativeCocycles R X R A m)
    (ψ : relativeCocycles R Y R B n) {π : singularCochain (X × Y) R (m + n)}
    (hπ : ∀ σ : C(stdSimplex ℝ (Fin (m + n + 1)), X × Y), π (SingularSimplex.ofMap σ) =
      (-1 : R) ^ (m * n) * (φ.1 (SingularSimplex.ofMap (ContinuousMap.fst.comp (front σ))) *
        ψ.1 (SingularSimplex.ofMap (ContinuousMap.snd.comp (back σ)))))
    (c : relativeCohomology R (X × Y) R (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B) (m + n)) :
    (∃ (χ : singularCochain (X × Y) R (m + n))
      (hχ : χ ∈ relativeCocycles R (X × Y) R (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B) (m + n)),
      (∃ θ ∈ relativeCochains R (X × Y) R (Prod.fst ⁻¹' A) (m + n - 1) ⊓
          relativeCochains R (X × Y) R (Prod.snd ⁻¹' B) (m + n - 1),
        singularCoboundaryTo R (X × Y) R (m + n) θ = χ - π) ∧
      Submodule.Quotient.mk ⟨χ, hχ⟩ = c) ↔
      c = (-1 : R) ^ (m * n) • relativeCohomology.crossProduct R hA hB
        (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) :=
  exists_mk_eq_iff_triadCupProduct (LinearMap.mul R R) hA hB
    (relativeCocycleMap R R m ⟨Prod.fst, continuous_fst⟩ (Set.mapsTo_preimage Prod.fst A) φ)
    (relativeCocycleMap R R n ⟨Prod.snd, continuous_snd⟩ (Set.mapsTo_preimage Prod.snd B) ψ) hπ c

end Cross

end Checks.SignedCrossProduct
