/-
Natural homomorphisms between groups of units that are the norm over the complex numbers.
-/
import Canon.Lemmas.ComplementaryLemmas.ClassField.IdeleNorm
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Homomorphisms that are the norm over the complex numbers

A homomorphism `(E ⊗ A)ˣ → Aˣ`, natural in the algebra `A`, that is the product over the embeddings
of `E` for the complex numbers gives a homomorphism from the ideles of `E` to the finite ideles of
`ℚ` for each identification of the adeles of `E` with `E ⊗ 𝔸`. It has the properties of the norm on
which class field theory rests, for each identification.

* `ComplementaryLemmas.NaturalNorm.IsNaturalNorm`: the condition.
* `ComplementaryLemmas.NaturalNorm.finiteNorm`: the homomorphism on the ideles.
* `ComplementaryLemmas.NaturalNorm.IsNaturalNorm.isLocalNorm`: its properties.
-/

open IsDedekindDomain HeightOneSpectrum NumberField TensorProduct ComplementaryLemmas.AdeleTensor
open ComplementaryLemmas.IdeleNorm

namespace ComplementaryLemmas.NaturalNorm

variable (E : Type) [Field E] [NumberField E]

/-- A homomorphism `(E ⊗ A)ˣ → Aˣ`, natural in the algebra `A`, that is the product over the
embeddings of `E` for the complex numbers. -/
structure IsNaturalNorm
    (N : ∀ (A : Type) [CommRing A] [Algebra ℚ A], (E ⊗[ℚ] A)ˣ →* Aˣ) : Prop where
  /-- The homomorphism is natural. -/
  natural (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B] (f : A →ₐ[ℚ] B)
    (y : (E ⊗[ℚ] A)ˣ) : f (N A y) =
      N B (Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ E) f : E ⊗[ℚ] A →* E ⊗[ℚ] B) y)
  /-- The value for the complex numbers. -/
  complex (y : (E ⊗[ℚ] ℂ)ˣ) :
    (N ℂ y : ℂ) = ∏ σ : E →ₐ[ℚ] ℂ, Algebra.TensorProduct.productMap σ (AlgHom.id ℚ ℂ) (y : E ⊗[ℚ] ℂ)

variable {E} {N : ∀ (A : Type) [CommRing A] [Algebra ℚ A], (E ⊗[ℚ] A)ˣ →* Aˣ}
  (hN : IsNaturalNorm E N)
include hN

/-- The value on elements of `E` is the norm. -/
theorem IsNaturalNorm.apply_algebraMap (A : Type) [CommRing A] [Algebra ℚ A] (x : Eˣ) :
    (N A (Units.map (algebraMap E (E ⊗[ℚ] A)).toMonoidHom x) : A) =
      algebraMap ℚ A (Algebra.norm ℚ (x : E)) := by
  have h1 (B : Type) [CommRing B] [Algebra ℚ B] :
      (N B (Units.map (algebraMap E (E ⊗[ℚ] B)).toMonoidHom x) : B) =
      algebraMap ℚ B (N ℚ (Units.map (algebraMap E (E ⊗[ℚ] ℚ)).toMonoidHom x)) := by
    refine Eq.trans (congrArg (fun y => (N B y : B)) (Units.ext ?_))
      (hN.natural ℚ B (Algebra.ofId ℚ B) _).symm
    change (x : E) ⊗ₜ[ℚ] (1 : B) =
      Algebra.TensorProduct.map (AlgHom.id ℚ E) (Algebra.ofId ℚ B) ((x : E) ⊗ₜ[ℚ] (1 : ℚ))
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
  rw [h1]
  congr 1
  refine (algebraMap ℚ ℂ).injective ?_
  rw [← h1, hN.complex, Algebra.norm_eq_prod_embeddings ℚ ℂ (x : E)]
  refine Finset.prod_congr rfl fun σ _ => ?_
  exact (Algebra.TensorProduct.productMap_apply_tmul σ (AlgHom.id ℚ ℂ) (x : E) 1).trans (mul_one _)

omit hN in
variable (N) in
/-- The homomorphism on the ideles of `E` that belongs to an identification of the adeles of `E`
with `E ⊗ 𝔸`. -/
noncomputable def finiteNorm (β : E ⊗[ℚ] AdeleRing ℤ ℚ ≃ₐ[E] AdeleRing (𝓞 E) E) :
    (AdeleRing (𝓞 E) E)ˣ →* (FiniteAdeleRing ℤ ℚ)ˣ :=
  (Units.map (MonoidHom.snd (InfiniteAdeleRing ℚ) (FiniteAdeleRing ℤ ℚ))).comp
      ((N (AdeleRing ℤ ℚ)).comp (Units.map (β.symm : AdeleRing (𝓞 E) E →* E ⊗[ℚ] AdeleRing ℤ ℚ)))

/-- It is a homomorphism like the norm, for every identification. -/
theorem IsNaturalNorm.isLocalNorm (β : E ⊗[ℚ] AdeleRing ℤ ℚ ≃ₐ[E] AdeleRing (𝓞 E) E) :
    IsLocalNorm (finiteNorm N β) where
  principal x := by
    have h1 : Units.map (β.symm : AdeleRing (𝓞 E) E →* E ⊗[ℚ] AdeleRing ℤ ℚ)
        (Units.map (algebraMap E (AdeleRing (𝓞 E) E)).toMonoidHom x) =
          Units.map (algebraMap E (E ⊗[ℚ] AdeleRing ℤ ℚ)).toMonoidHom x :=
      Units.ext (β.symm.commutes x)
    refine Units.ext ?_
    have h2 := congrArg Prod.snd (hN.apply_algebraMap (AdeleRing ℤ ℚ) x)
    rw [← h1] at h2
    exact h2
  component q α hα := by
    have h1 := map_finitePart_symm_eq_one β.toRingEquiv q hα
    set f : AdeleRing ℤ ℚ →ₐ[ℚ] q.adicCompletion ℚ := (finitePart q).toRatAlgHom
    have h2 : Units.map (Algebra.TensorProduct.map (AlgHom.id ℚ E) f :
        E ⊗[ℚ] AdeleRing ℤ ℚ →* E ⊗[ℚ] q.adicCompletion ℚ)
          (Units.map (β.symm : AdeleRing (𝓞 E) E →* E ⊗[ℚ] AdeleRing ℤ ℚ) α) = 1 :=
      Units.ext h1
    refine (hN.natural (AdeleRing ℤ ℚ) (q.adicCompletion ℚ) f _).trans ?_
    rw [h2, map_one, Units.val_one]

end ComplementaryLemmas.NaturalNorm
