import Canon.Lemmas.ComplementaryLemmas.MasseyProduct
import Canon.Lemmas.ComplementaryLemmas.TruncatedPolynomial

/-!
# Ext over an exterior algebra on one generator

The classes of `Ext(𝔽₂, 𝔽₂) = 𝔽₂[h₀]` over `𝔽₂[x]/(x²)`, `|x| = 1`, as the cochains `u h₀ˢ`.
-/

open Finsupp ComplementaryLemmas.TruncatedPolynomial

noncomputable section

namespace ComplementaryLemmas.ExteriorExt

/-- The minimal resolution of `𝔽₂` over `𝔽₂[x]/(x²)`. -/
abbrev exteriorRes := res 0

/-- The generator of `C_s` has internal degree `s`. -/
theorem deg_eq (s : ℕ) (g) : exteriorRes.deg s g = s := by
  change (0 + 2) * (s / 2) + s % 2 = s
  omega

/-- A cochain is determined by its value on the generator. -/
theorem cochain_ext {s : ℕ} {φ ψ : MasseyProduct.Cochain exteriorRes s}
    (h : φ (single gen 1) = ψ (single gen 1)) : φ = ψ :=
  Finsupp.lhom_ext' fun g => LinearMap.ext_ring (by
    obtain rfl := eq_gen g
    exact h)

/-- The class `u h₀ˢ`. -/
def cochain (s : ℕ) (u : ZMod 2) : MasseyProduct.Cochain exteriorRes s :=
  (algebraMap (ZMod 2) (TruncatedRing 0) u) • exteriorRes.dualCocycle s 0

theorem cochain_apply (s : ℕ) (u : ZMod 2) : cochain s u (single gen 1) =
    Submodule.Quotient.mk (algebraMap (ZMod 2) (TruncatedRing 0) u) := by
  refine (congrArg (fun q : F2 0 => algebraMap (ZMod 2) (TruncatedRing 0) u • q)
    (dualCocycle_apply s (single gen 1))).trans ?_
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, single_eq_same, mul_one]

theorem cochain_add (s : ℕ) (u v : ZMod 2) : cochain s (u + v) = cochain s u + cochain s v := by
  refine cochain_ext ((cochain_apply s _).trans (Eq.trans ?_ (congrArg₂ (· + ·)
    (cochain_apply s u) (cochain_apply s v)).symm))
  rw [map_add, Submodule.Quotient.mk_add]

theorem cochain_eq_zero_iff (s : ℕ) (u : ZMod 2) : cochain s u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => cochain_ext ((cochain_apply s u).trans ?_)⟩
  · have h1 := (cochain_apply s u).symm.trans (LinearMap.congr_fun h (single gen 1))
    rw [LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero, mem_hopfQuotientIdeal_iff,
      AlgHom.commutes] at h1
    exact h1
  · rw [h, map_zero, Submodule.Quotient.mk_zero, LinearMap.zero_apply]

theorem exists_eq_cochain (s : ℕ) (φ : MasseyProduct.Cochain exteriorRes s) :
    ∃ u, cochain s u = φ := by
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (φ (single gen 1))
  refine ⟨aug 0 r, cochain_ext ((cochain_apply s _).trans (Eq.trans ?_ hr))⟩
  rw [Submodule.Quotient.eq, mem_hopfQuotientIdeal_iff, map_sub, AlgHom.commutes]
  exact sub_self _

/-- The lift of `h₀ˢ` to a chain map by identities. -/
def shiftLift (s : ℕ) : exteriorRes.CocycleLift s (cochain s 1) where
  f _ := LinearMap.id
  aug_comp := by
    refine cochain_ext (Eq.trans ?_ (cochain_apply s 1).symm)
    change Submodule.Quotient.mk (single gen (1 : TruncatedRing 0) gen) = _
    rw [single_eq_same, map_one]
  comm n := by
    have h (k : ℕ) : exponent 0 k = 1 := by rw [exponent, zero_mul, add_zero]
    change (x 0 ^ exponent 0 n • LinearMap.id : Free 0 →ₗ[TruncatedRing 0] Free 0) ∘ₗ
      LinearMap.id = LinearMap.id ∘ₗ (x 0 ^ exponent 0 (s + n) • LinearMap.id)
    rw [h, h]
    rfl

/-- The product of `u h₀ˢ` and `v h₀^{s'}` is `uv h₀^{s'+s}`. -/
theorem yonedaProduct_cochain (s s' : ℕ) (u v : ZMod 2)
    (l : exteriorRes.CocycleLift s' (cochain s' v)) :
    exteriorRes.yonedaProduct (cochain s u) l = cochain (s' + s) (u * v) := by
  have hv : ∀ v : ZMod 2, v = 0 ∨ v = 1 := by decide
  obtain rfl | rfl := hv v
  · have e : cochain s' 0 = 0 := (cochain_eq_zero_iff s' 0).2 rfl
    generalize cochain s' 0 = ψ at l e
    subst e
    rw [mul_zero, (cochain_eq_zero_iff _ 0).2 rfl]
    exact MasseyProduct.comp_lift_zero l (cochain s u)
  · rw [mul_one, MasseyProduct.yonedaProduct_congr l (shiftLift s')]
    exact cochain_ext ((cochain_apply s u).trans (cochain_apply (s' + s) u).symm)

end ComplementaryLemmas.ExteriorExt
