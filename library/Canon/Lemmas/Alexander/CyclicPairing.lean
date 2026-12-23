/-
Pairings on cyclic modules over the integral Laurent polynomials.
-/
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Group.UniqueProds.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pairings on cyclic Laurent polynomial modules

The pairings `(a, b) ↦ e a b̄ / δ` on `Λ / (δ)`, for the tests of hermitian linking forms, and
the finite module `Λ / (3, T + 1)`, on which no nonzero conjugate-linear map to `Q / Λ` exists.
-/

namespace Alexander.CyclicPairing

open scoped LaurentPolynomial
open LaurentPolynomial (T invert)

/-- The integral Laurent polynomials. -/
abbrev Λ := ℤ[T;T⁻¹]

/-- Their field of fractions. -/
abbrev Q := FractionRing ℤ[T;T⁻¹]

/-- The Laurent polynomials inside their field of fractions. -/
noncomputable abbrev ι : Λ →+* Q := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])

/-- The class of a rational function modulo the Laurent polynomials. -/
noncomputable abbrev cls (q : Q) : Q ⧸ (1 : Submodule Λ Q) := Submodule.Quotient.mk q

/-- Two classes modulo the Laurent polynomials agree when their difference is a Laurent
polynomial. -/
theorem cls_eq_iff (q q' : Q) : cls q = cls q' ↔ ∃ r : Λ, ι r = q - q' := by
  rw [Submodule.Quotient.eq, Submodule.mem_one]

/-- The pairing `(a, b) ↦ e a b̄ / δ` on `Λ / (δ)`, through chosen representatives. -/
noncomputable def cyclicPairing (e δ : Λ) :
    (Λ ⧸ Ideal.span {δ}) → (Λ ⧸ Ideal.span {δ}) → Q ⧸ (1 : Submodule Λ Q) :=
  fun a b => cls (ι (e * a.out * invert b.out) / ι δ)

/-- For a symmetric `δ` the pairing does not depend on the representatives. -/
theorem cyclicPairing_mk (e δ : Λ) (hδ : δ ≠ 0) (hs : invert δ = δ) (a b : Λ) :
    cyclicPairing e δ (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ b) =
      cls (ι (e * a * invert b) / ι δ) := by
  unfold cyclicPairing
  generalize ha : (Ideal.Quotient.mk (Ideal.span {δ}) a).out = a'
  generalize hb : (Ideal.Quotient.mk (Ideal.span {δ}) b).out = b'
  have ha' : Ideal.Quotient.mk (Ideal.span {δ}) a' = Ideal.Quotient.mk _ a := by
    rw [← ha]; exact Quotient.out_eq _
  have hb' : Ideal.Quotient.mk (Ideal.span {δ}) b' = Ideal.Quotient.mk _ b := by
    rw [← hb]; exact Quotient.out_eq _
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at ha' hb'
  obtain ⟨u, hu⟩ := ha'
  obtain ⟨v, hv⟩ := hb'
  rw [cls_eq_iff]
  refine ⟨e * (u * invert b' + a * invert v), ?_⟩
  have hδ' : ι δ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Λ Q)).2 hδ
  have hvi : invert b' - invert b = invert v * δ := by
    rw [← map_sub, ← hv, map_mul, hs]
  rw [div_sub_div_same, eq_div_iff hδ', ← map_mul, ← map_sub]
  congr 1
  linear_combination e * invert b' * hu - e * a * hvi

/-- The pairing `(a, b) ↦ e a b̄ / δ` on `Λ / (δ)` for a symmetric nonzero `δ`, as a linear map
in the first argument. -/
noncomputable def cyclicLinear (e δ : Λ) (hδ : δ ≠ 0) (hs : invert δ = δ) :
    (Λ ⧸ Ideal.span {δ}) →ₗ[Λ] (Λ ⧸ Ideal.span {δ}) → Q ⧸ (1 : Submodule Λ Q) where
  toFun := cyclicPairing e δ
  map_add' a a' := funext fun b => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Pi.add_apply, ← map_add, cyclicPairing_mk e δ hδ hs, cyclicPairing_mk e δ hδ hs,
      cyclicPairing_mk e δ hδ hs, ← Submodule.Quotient.mk_add]
    congr 1
    simp only [map_mul, map_add, ι]; ring
  map_smul' r a := funext fun b => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [RingHom.id_apply, Pi.smul_apply,
      show r • Ideal.Quotient.mk (Ideal.span {δ}) a = Ideal.Quotient.mk _ (r * a) from rfl,
      cyclicPairing_mk e δ hδ hs, cyclicPairing_mk e δ hδ hs, ← Submodule.Quotient.mk_smul]
    congr 1
    simp only [Algebra.smul_def, map_mul, ι]; ring

/-- The linear form of the pairing has the values of the pairing. -/
theorem cyclicLinear_mk (e δ : Λ) (hδ : δ ≠ 0) (hs : invert δ = δ) (a b : Λ) :
    cyclicLinear e δ hδ hs (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ b) =
      cls (ι (e * a * invert b) / ι δ) :=
  cyclicPairing_mk e δ hδ hs a b

/-- The symmetric polynomial `T - 1 + T⁻¹` of the trefoil knot. -/
noncomputable def trefoil : Λ := T 1 - 1 + T (-1)

/-- The trefoil polynomial is symmetric. -/
theorem invert_trefoil : invert trefoil = trefoil := by
  simp [trefoil, LaurentPolynomial.invert_T]; ring

/-- The trefoil polynomial is nonzero. -/
theorem trefoil_ne_zero : trefoil ≠ 0 := fun h => by
  have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) h
  simp [trefoil] at this

/-- The module of the trefoil is not trivial: its polynomial is no unit. -/
theorem one_ne_zero_trefoil : Ideal.Quotient.mk (Ideal.span {trefoil}) (1 : Λ) ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← isUnit_iff_dvd_one]
  intro h
  have := h.map (LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1))
  simp [trefoil, Int.isUnit_iff] at this

/-- Two is not zero among the Laurent polynomials. -/
theorem two_ne : (2 : Λ) ≠ 0 := fun h => by
  have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) h
  rw [map_ofNat, map_zero] at this
  exact two_ne_zero this

/-- The module `Λ / (3, T + 1)` of three elements is not trivial. -/
theorem one_ne_zero_finite :
    Ideal.Quotient.mk (Ideal.span {(3 : Λ), T 1 + 1}) (1 : Λ) ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
  rintro ⟨a, b, h⟩
  have h3 := congrArg (LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 3)) (-1)) h
  rw [map_add, map_mul, map_mul, map_one, map_ofNat, show (3 : ZMod 3) = 0 from rfl] at h3
  simp at h3

/-- The only conjugate-linear map from `Λ / (3, T + 1)` to `Q / Λ` is zero. -/
theorem conjLinear_finite_eq_zero
    (f : (Λ ⧸ Ideal.span {(3 : Λ), T 1 + 1}) →ₛₗ[(invert (R := ℤ)).toRingEquiv.toRingHom]
      Q ⧸ (1 : Submodule Λ Q)) : f = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  suffices h1 : f (Ideal.Quotient.mk _ 1) = 0 by
    refine LinearMap.ext fun b => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [show Ideal.Quotient.mk (Ideal.span {(3 : Λ), T 1 + 1}) b = b • Ideal.Quotient.mk _ (1 : Λ)
      from congrArg (Ideal.Quotient.mk (Ideal.span {(3 : Λ), T 1 + 1})) (mul_one b).symm,
      map_smulₛₗ, h1, smul_zero]
    rfl
  obtain ⟨q, hq⟩ := Submodule.Quotient.mk_surjective _ (f (Ideal.Quotient.mk _ 1))
  have hkill : ∀ r ∈ Ideal.span {(3 : Λ), T 1 + 1}, ∃ c : Λ, ι c = ι (invert r) * q := by
    intro r hr
    have h0 : r • Ideal.Quotient.mk (Ideal.span {(3 : Λ), T 1 + 1}) (1 : Λ) = 0 := by
      rw [show r • Ideal.Quotient.mk (Ideal.span {(3 : Λ), T 1 + 1}) (1 : Λ) =
        Ideal.Quotient.mk _ (r * 1) from rfl, mul_one]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hr
    have h := congrArg f h0
    rw [map_smulₛₗ, map_zero, ← hq, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.mem_one] at h
    simpa [Algebra.smul_def] using h
  obtain ⟨u, hu⟩ := hkill 3 (Ideal.subset_span (by simp))
  obtain ⟨v, hv⟩ := hkill (T 1 + 1) (Ideal.subset_span (by simp))
  rw [map_ofNat invert, map_ofNat ι] at hu
  have huv : invert (T 1 + 1 : Λ) * u = 3 * v := by
    apply IsFractionRing.injective Λ Q
    change ι _ = ι _
    rw [map_mul, map_mul, hu, hv, map_ofNat ι]
    ring
  have hm := congrArg (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod 3))) huv
  simp only [map_mul, map_ofNat] at hm
  have h30 : (3 : (ZMod 3)[T;T⁻¹]) = 0 := by
    rw [← map_ofNat (LaurentPolynomial.C (R := ZMod 3)) 3, show (3 : ZMod 3) = 0 from rfl,
      map_zero]
  rw [h30, zero_mul, mul_eq_zero] at hm
  have hne : AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom (ZMod 3))
      (invert (T 1 + 1 : Λ)) ≠ 0 := by
    intro h0
    have := congrArg (fun x : AddMonoidAlgebra (ZMod 3) ℤ => x.coeff 0) h0
    simp [LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T,
      LaurentPolynomial.invert_apply, AddMonoidAlgebra.one_def] at this
  have hz := hm.resolve_left hne
  obtain ⟨w, rfl⟩ : ∃ w : Λ, u = 3 * w := by
    refine ⟨AddMonoidAlgebra.ofCoeff (u.coeff.mapRange (· / 3) (by simp)), ?_⟩
    ext n
    have hn : ((u.coeff n : ℤ) : ZMod 3) = 0 := by
      have := congrArg (fun x : AddMonoidAlgebra (ZMod 3) ℤ => x.coeff n) hz
      simpa using this
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hn
    rw [show ∀ x : Λ, 3 * x = x + x + x from fun x => by ring]
    simp
    omega
  rw [← hq, Submodule.Quotient.mk_eq_zero, Submodule.mem_one]
  refine ⟨w, ?_⟩
  rw [map_mul, map_ofNat ι] at hu
  refine mul_left_cancel₀ ?_ hu
  rw [← map_ofNat ι 3]
  refine (map_ne_zero_iff _ (IsFractionRing.injective Λ Q)).2 fun h => ?_
  have := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) h
  rw [map_ofNat, map_zero] at this
  exact three_ne_zero this

end Alexander.CyclicPairing
