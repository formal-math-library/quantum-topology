/-
Fields along which an invariant set is carried keep its functions.
-/
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Ideal.Maps

/-!
# Fields along which an invariant set is carried

Let `a` and `p` be maps to a scheme `X` and `Y` a set of `X` with `a ⁻¹ Y = p ⁻¹ Y`. If the
functions of an affine open `V` of the source map to polynomials in `T` over those of an affine
`U`, constants along `p` and starting at the identity along `a`, and a field `E` of `U` goes along
`a` to `d/dT`, then `E` keeps the functions vanishing on `Y`.

## Main results

* `AlgebraicGeometry.IsAffineOpen.mem_primeIdealOf_of_lift`: the field keeps these functions.
-/

universe u

noncomputable section

namespace AlgebraicGeometry.IsAffineOpen

open Polynomial

/-- The prime of a point of an affine open gives the point back. -/
theorem primeIdealOf_fromSpec {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (q : PrimeSpectrum Γ(X, V)) (hq : hV.fromSpec q ∈ V) :
    hV.primeIdealOf ⟨hV.fromSpec q, hq⟩ = q :=
  hV.fromSpec.isOpenEmbedding.injective (hV.fromSpec_primeIdealOf ⟨_, hq⟩)

/-- **A field along which an invariant set is carried keeps the functions vanishing on it.** -/
theorem mem_primeIdealOf_of_lift {X Z : Scheme.{u}} (a p : Z ⟶ X) {U : X.Opens}
    (hU : IsAffineOpen U) {V : Z.Opens} (hV : IsAffineOpen V) (ha : V ≤ a ⁻¹ᵁ U)
    (hp : V ≤ p ⁻¹ᵁ U) (L : Γ(Z, V) →+* Γ(X, U)[X]) (E : Γ(X, U) → Γ(X, U))
    (hLp : ∀ r, L (p.appLE U V hp r) = C r) (hLa : ∀ r, (L (a.appLE U V ha r)).coeff 0 = r)
    (hLE : ∀ r, L (a.appLE U V ha (E r)) = derivative (L (a.appLE U V ha r))) {Y : Set X}
    (hY : a.base ⁻¹' Y = p.base ⁻¹' Y) {f : Γ(X, U)}
    (hf : ∀ (x : X) (hx : x ∈ U), x ∈ Y → f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal)
    {x : X} (hx : x ∈ U) (hxY : x ∈ Y) : E f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let P := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  let Φ : Γ(Z, V) →+* (Γ(X, U) ⧸ P)[X] := (mapRingHom (Ideal.Quotient.mk P)).comp L
  let q : PrimeSpectrum Γ(Z, V) := ⟨RingHom.ker Φ, RingHom.ker_isPrime Φ⟩
  have hqV : hV.fromSpec q ∈ V := by
    rw [← SetLike.mem_coe, ← hV.range_fromSpec]
    exact ⟨q, rfl⟩
  have hq := primeIdealOf_fromSpec hV q hqV
  have hp' : hU.primeIdealOf ⟨p.base (hV.fromSpec q), hp hqV⟩ = hU.primeIdealOf ⟨x, hx⟩ := by
    rw [← comap_primeIdealOf_appLE U hU V hV hp hqV, hq]
    ext r
    change Φ (p.appLE U V hp r) = 0 ↔ r ∈ P
    change map (Ideal.Quotient.mk P) (L (p.appLE U V hp r)) = 0 ↔ _
    rw [hLp, map_C, C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
  have hpx : p.base (hV.fromSpec q) = x := by
    have h := congrArg (fun P => hU.fromSpec P) hp'
    rwa [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at h
  have haY : a.base (hV.fromSpec q) ∈ Y := by
    rw [← Set.mem_preimage, hY, Set.mem_preimage, hpx]
    exact hxY
  have h := hf _ (ha hqV) haY
  rw [← comap_primeIdealOf_appLE U hU V hV ha hqV, hq] at h
  have hzero : map (Ideal.Quotient.mk P) (L (a.appLE U V ha f)) = 0 := h
  have hE : map (Ideal.Quotient.mk P) (L (a.appLE U V ha (E f))) = 0 := by
    rw [hLE, ← derivative_map, hzero, derivative_zero]
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h0 := congrArg (fun g : (Γ(X, U) ⧸ P)[X] => g.coeff 0) hE
  simp only [coeff_map, coeff_zero] at h0
  rwa [hLa] at h0

end AlgebraicGeometry.IsAffineOpen

end
