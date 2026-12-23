import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Families of maps to the quotients of `R ⊗ B` under a change of `B`

A derivation of `R` extends to `R ⊗ B` with the elements of `B` as constants.  Let `A → (R ⊗ B) ⧸ J`
be compatible maps of `R`-algebras, for the ideals `J` whose closed subset lies in a fixed one.
Along a map `B → B'` they pull back to such a family for `R ⊗ B'`.  If the family carries an
operation of `A` to the derivation, then the pullback does so as well.

## Main results

* `ComplementaryLemmas.HorizontalFamily.compatible_pullback`
* `ComplementaryLemmas.HorizontalFamily.horizontal_pullback`
-/

open TensorProduct

namespace ComplementaryLemmas.HorizontalFamily

variable {k R B B' : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] (θ : Derivation k R R)

/-- **The rule of Leibniz** for a derivation of `R`, extended to `R ⊗ B` with constants `B`. -/
theorem rTensor_mul (x y : R ⊗[k] B) : (θ : R →ₗ[k] R).rTensor B (x * y) =
    x * (θ : R →ₗ[k] R).rTensor B y + y * (θ : R →ₗ[k] R).rTensor B x := by
  induction x with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add]; ring
  | tmul r b =>
    induction y with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, h₁, h₂, map_add]; ring
    | tmul s c =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, TensorProduct.add_tmul,
        mul_comm b c]

/-- The derivative of an element of the square of an ideal lies in the ideal. -/
theorem rTensor_mem {J : Ideal (R ⊗[k] B)} {x : R ⊗[k] B} (hx : x ∈ J ^ 2) :
    (θ : R →ₗ[k] R).rTensor B x ∈ J := by
  rw [pow_two] at hx
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm n hn =>
    rw [rTensor_mul]
    exact J.add_mem (J.mul_mem_right _ hm) (J.mul_mem_right _ hn)
  | add x _ y _ hx hy => rw [map_add]; exact J.add_mem hx hy

/-- The extended derivation commutes with a change of the constants. -/
theorem rTensor_map (φ : B →ₐ[k] B') (x : R ⊗[k] B) :
    (θ : R →ₗ[k] R).rTensor B' (Algebra.TensorProduct.map (AlgHom.id R R) φ x) =
      Algebra.TensorProduct.map (AlgHom.id R R) φ ((θ : R →ₗ[k] R).rTensor B x) := by
  induction x with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul r b => simp

variable {A : Type*} [CommRing A] [Algebra R A] {I : Ideal (R ⊗[k] B)}
  {s : ∀ J : Ideal (R ⊗[k] B), I ≤ J.radical → A →ₐ[R] (R ⊗[k] B) ⧸ J}
  (hs : ∀ {J J' : Ideal (R ⊗[k] B)} (hJ : I ≤ J.radical) (hJ' : I ≤ J'.radical) (h : J ≤ J')
    (a : A), Ideal.Quotient.factor h (s J hJ a) = s J' hJ' a)
include hs

/-- **The pullback of a compatible family is compatible.** -/
theorem compatible_pullback (φ : B →ₐ[k] B') {J J' : Ideal (R ⊗[k] B')}
    (hJ : I ≤ (J.comap (Algebra.TensorProduct.map (AlgHom.id R R) φ)).radical)
    (hJ' : I ≤ (J'.comap (Algebra.TensorProduct.map (AlgHom.id R R) φ)).radical) (h : J ≤ J')
    (a : A) :
    Ideal.Quotient.factor h (Ideal.quotientMapₐ J (Algebra.TensorProduct.map (AlgHom.id R R) φ)
      le_rfl (s _ hJ a)) =
      Ideal.quotientMapₐ J' (Algebra.TensorProduct.map (AlgHom.id R R) φ) le_rfl (s _ hJ' a) := by
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (s _ hJ a)
  rw [← hs hJ hJ' (Ideal.comap_mono h), ← hg]
  rfl

/-- **The pullback of a horizontal family is horizontal**: it carries an operation `D` of `A` to the
derivation, if the family does. -/
theorem horizontal_pullback {D : A → A}
    (hD : ∀ {J : Ideal (R ⊗[k] B)} (hJ : I ≤ J.radical) (hJ' : I ≤ (J ^ 2).radical) (a : A)
      (f : R ⊗[k] B), s (J ^ 2) hJ' a = Ideal.Quotient.mk (J ^ 2) f →
        s J hJ (D a) = Ideal.Quotient.mk J ((θ : R →ₗ[k] R).rTensor B f))
    (φ : B →ₐ[k] B') {J : Ideal (R ⊗[k] B')}
    (hJ : I ≤ (J.comap (Algebra.TensorProduct.map (AlgHom.id R R) φ)).radical)
    (hJ' : I ≤ ((J ^ 2).comap (Algebra.TensorProduct.map (AlgHom.id R R) φ)).radical) (a : A)
    (f : R ⊗[k] B') (hf : Ideal.quotientMapₐ (J ^ 2)
      (Algebra.TensorProduct.map (AlgHom.id R R) φ) le_rfl (s _ hJ' a) =
        Ideal.Quotient.mk (J ^ 2) f) :
    Ideal.quotientMapₐ J (Algebra.TensorProduct.map (AlgHom.id R R) φ) le_rfl (s _ hJ (D a)) =
      Ideal.Quotient.mk J ((θ : R →ₗ[k] R).rTensor B' f) := by
  have hK := hJ.trans (Ideal.radical_pow _ two_ne_zero).ge
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (s _ hK a)
  rw [← hs hK hJ' (Ideal.le_comap_pow _ 2), ← hg] at hf
  rw [hD hJ hK a g hg.symm]
  refine Eq.trans (Ideal.quotientMap_mk (H := le_rfl)) (Ideal.Quotient.eq.2 ?_)
  have hd := rTensor_mem θ (Ideal.Quotient.eq.1 hf)
  rw [map_sub] at hd
  exact (rTensor_map θ φ g).symm ▸ hd

end ComplementaryLemmas.HorizontalFamily
