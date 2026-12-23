/-
The reciprocity map on roots of unity.
-/
import Canon.Lemmas.ComplementaryLemmas.ClassField.IdeleNorm
import Canon.NumberTheory.ClassFieldTheory.Reciprocity
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Different

/-!
# The reciprocity map on roots of unity

The extension of a number field by a root of unity of order `N` is unramified at the primes that do
not divide `N`. So the Frobenius law says how a uniformiser at such a prime acts on the roots of
unity.

* `ComplementaryLemmas.RootsOfUnity.isUnramifiedAt`: the extension is unramified.
* `ComplementaryLemmas.RootsOfUnity.reciprocity_apply`: a uniformiser at `v` acts as the power with the
  number of elements of the residue field of `v`.
-/

open IsDedekindDomain HeightOneSpectrum NumberField ComplementaryLemmas.AdeleTensor Polynomial
open scoped WithZero IntermediateField

namespace ComplementaryLemmas.RootsOfUnity

/-- Roots of unity of an order outside a prime ideal are determined by their residue classes. -/
theorem eq_of_sub_mem {R : Type*} [CommRing R] [IsDomain R] {P : Ideal R} {N : ℕ}
    (hN : (N : R) ∉ P) {x y : R} (hx : x ^ N = 1) (hy : y ^ N = 1) (h : x - y ∈ P) : x = y := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hN (by simp)
  have hy1 : y ^ (N - 1) * y = 1 := by rw [pow_sub_one_mul hN0, hy]
  set z := x * y ^ (N - 1) with hz
  have hzN : z ^ N = 1 := by rw [hz, mul_pow, hx, ← pow_mul, mul_comm (N - 1), pow_mul, hy]; simp
  have hzP : z - 1 ∈ P := by
    have h1 : z - 1 = (x - y) * y ^ (N - 1) := by rw [sub_mul, mul_comm y, hy1]
    exact h1 ▸ P.mul_mem_right _ h
  have hz1 : z = 1 := by
    by_contra hz1
    have h1 : ∑ i ∈ Finset.range N, z ^ i = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_right (sub_ne_zero.2 hz1)
      rw [geom_sum_mul, hzN, sub_self]
    have h2 : ∑ i ∈ Finset.range N, (z ^ i - 1) ∈ P := sum_mem fun i _ =>
      P.mem_of_dvd (sub_one_dvd_pow_sub_one z i) hzP
    rw [Finset.sum_sub_distrib, h1, zero_sub, neg_mem_iff] at h2
    exact hN (by simpa using h2)
  calc x = z * y := by rw [hz, mul_assoc, hy1, mul_one]
    _ = y := by rw [hz1, one_mul]

section Unramified

variable {E F : Type*} [Field E] [NumberField E] [Field F] [NumberField F] [Algebra E F]

/-- The extension by a root of unity of order `N` is unramified at the primes that do not divide
`N`. -/
theorem isUnramifiedAt {N : ℕ} {ζ : 𝓞 F} (hζ : ζ ^ N = 1)
    (hF : Algebra.adjoin E {algebraMap (𝓞 F) F ζ} = ⊤) {P : Ideal (𝓞 F)} [P.IsPrime]
    (hP : (N : 𝓞 F) ∉ P) : Algebra.IsUnramifiedAt (𝓞 E) P := by
  rw [← not_dvd_differentIdeal_iff, Ideal.dvd_iff_le]
  intro h
  have h1 := h (aeval_derivative_mem_differentIdeal (𝓞 E) E F ζ hF)
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd (R := 𝓞 E) (s := ζ)
    (Algebra.IsIntegral.isIntegral ζ) (p := X ^ N - 1) (by simp [hζ])
  have h2 := congrArg (fun p => aeval ζ (derivative p)) hg
  simp only [derivative_sub, derivative_X_pow, derivative_one, sub_zero, derivative_mul, map_add,
    map_mul, minpoly.aeval, zero_mul, add_zero, map_natCast, map_pow, aeval_X] at h2
  have h3 : (N : 𝓞 F) * ζ ^ (N - 1) ∈ P := h2 ▸ P.mul_mem_right _ h1
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hP (by simp)
  refine hP ?_
  rw [← mul_one (N : 𝓞 F), ← hζ, ← pow_sub_one_mul hN0, ← mul_assoc]
  exact P.mul_mem_right _ h3

end Unramified

section Reciprocity

variable {E : Type*} [Field E] [NumberField E]

/-- A uniformiser at a finite place `v` acts on the roots of unity of order prime to `v` as the
power with the number of elements of the residue field of `v`. -/
theorem reciprocity_apply (rec : ArtinReciprocityMap E) {v : HeightOneSpectrum (𝓞 E)}
    {α : (AdeleRing (𝓞 E) E)ˣ} (h₁ : (α : AdeleRing (𝓞 E) E).1 = 1)
    (h₂ : ∀ w, w ≠ v → finitePart w (α : AdeleRing (𝓞 E) E) = 1)
    (h₃ : Valued.v (finitePart v (α : AdeleRing (𝓞 E) E)) = WithZero.exp (-1 : ℤ)) {N : ℕ}
    (hN : (N : 𝓞 E) ∉ v.asIdeal) {ζ : maximalAbelianExtension E (AlgebraicClosure E)}
    (hζ : ζ ^ N = 1) : rec.reciprocity α ζ = ζ ^ Ideal.absNorm v.asIdeal := by
  have hN0 : N ≠ 0 := by
    rintro rfl
    exact hN (by simp)
  have hd : 0 < orderOf ζ := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨N, hN0.bot_lt, hζ⟩)
  have : NeZero (orderOf ζ) := ⟨hd.ne'⟩
  have := (IsPrimitiveRoot.orderOf ζ).intermediateField_adjoin_isCyclotomicExtension E
  have := IsCyclotomicExtension.finiteDimensional {orderOf ζ} E E⟮ζ⟯
  have := IsCyclotomicExtension.isGalois {orderOf ζ} E E⟮ζ⟯
  have : NumberField E⟮ζ⟯ := .of_module_finite E _
  have := v.isMaximal
  obtain ⟨P, hP, hPv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E⟮ζ⟯) v.asIdeal
  have hNP : (N : 𝓞 E⟮ζ⟯) ∉ P := fun h => hN <| by
    rw [← map_natCast (algebraMap (𝓞 E) (𝓞 E⟮ζ⟯))] at h
    rwa [Ideal.mem_of_liesOver P v.asIdeal]
  set ι := algebraMap (𝓞 E⟮ζ⟯) E⟮ζ⟯
  have hint (x : E⟮ζ⟯) (hx : x ^ N = 1) : ∃ z : 𝓞 E⟮ζ⟯, z ^ N = 1 ∧ ι z = x :=
    ⟨⟨x, .of_pow hN0.bot_lt (hx ▸ isIntegral_one)⟩, RingOfIntegers.ext hx, rfl⟩
  obtain ⟨z, hz, hzζ⟩ := hint (IntermediateField.AdjoinSimple.gen E ζ) (Subtype.ext (by simp [hζ]))
  obtain ⟨u, hu, huz⟩ := hint ((rec.reciprocity α).restrictNormal E⟮ζ⟯ (ι z)) (by
    rw [← map_pow, ← map_pow, hz, map_one, map_one])
  have hζE : IsIntegral E ζ := .of_pow hN0.bot_lt (hζ ▸ isIntegral_one)
  have hF : Algebra.adjoin E {ι z} = ⊤ := by
    rw [hzζ, ← IntermediateField.adjoin.powerBasis_gen hζE, PowerBasis.adjoin_gen_eq_top]
  have := isUnramifiedAt hz hF hNP
  obtain ⟨y, hy, hxy⟩ := rec.reciprocity_uniformizer E⟮ζ⟯ v α h₁ h₂ h₃ P hP.isPrime hPv
    (P.ramificationIdx_eq_one (𝓞 E)) z
  replace hxy : (rec.reciprocity α).restrictNormal E⟮ζ⟯ (ι z) =
    ι z ^ Nat.card (𝓞 E ⧸ v.asIdeal) + ι y := hxy
  have h4 : u = z ^ Nat.card (𝓞 E ⧸ v.asIdeal) := by
    refine eq_of_sub_mem hNP hu (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]) ?_
    convert hy
    refine FaithfulSMul.algebraMap_injective (𝓞 E⟮ζ⟯) E⟮ζ⟯ ?_
    rw [map_sub, map_pow, huz, hxy, add_sub_cancel_left]
  have h5 := (rec.reciprocity α).restrictNormal_commutes E⟮ζ⟯ (ι z)
  rw [← huz, h4, map_pow, map_pow, hzζ, IntermediateField.AdjoinSimple.algebraMap_gen] at h5
  rw [← h5, Ideal.absNorm_apply, Submodule.cardQuot_apply]

end Reciprocity

end ComplementaryLemmas.RootsOfUnity
