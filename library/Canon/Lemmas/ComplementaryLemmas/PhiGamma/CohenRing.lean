import Canon.Lemmas.ComplementaryLemmas.PhiGamma.Completion
import Canon.Lemmas.ComplementaryLemmas.PhiGamma.Cyclotomic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.LaurentSeries

/-!
# The Cohen ring of the cyclotomic tower over `ℚ_p`

The `p`-adic completion `A` of `ℤ_p⟦X⟧[1/X]`, with the action of `Γ = ℤ_p^×` by
`γ(X) = (1 + X) ^ γ - 1` and the Frobenius `φ(X) = (1 + X) ^ p - 1`, which commute.  A power
series with an invertible coefficient is a unit of `A`, so that both are defined.

## Main definitions and results

* `ComplementaryLemmas.PhiGamma.CohenRing`: the ring, with its group action.
* `ComplementaryLemmas.PhiGamma.CohenRing.ofPowerSeries`: the map from `ℤ_p⟦X⟧`.
* `ComplementaryLemmas.PhiGamma.CohenRing.frobenius`: the Frobenius.
-/

namespace ComplementaryLemmas.PhiGamma

open Ideal
open PowerSeries

variable (p : ℕ) [Fact p.Prime]

/-- The Cohen ring of the cyclotomic tower over `ℚ_p`: the `p`-adic completion of `ℤ_p⟦X⟧[1/X]`. -/
def CohenRing : Type :=
  AdicCompletion (span {(p : LaurentSeries ℤ_[p])}) (LaurentSeries ℤ_[p])

namespace CohenRing

noncomputable instance : CommRing (CohenRing p) :=
  inferInstanceAs (CommRing (AdicCompletion (span {(p : LaurentSeries ℤ_[p])})
    (LaurentSeries ℤ_[p])))

/-- The map from the Laurent series with finitely many negative powers. -/
noncomputable def ofLaurent : LaurentSeries ℤ_[p] →+* CohenRing p :=
  algebraMap (LaurentSeries ℤ_[p]) (AdicCompletion (span {(p : LaurentSeries ℤ_[p])})
    (LaurentSeries ℤ_[p]))

/-- The map from the power series. -/
noncomputable def ofPowerSeries : ℤ_[p]⟦X⟧ →+* CohenRing p :=
  (ofLaurent p).comp (algebraMap ℤ_[p]⟦X⟧ (LaurentSeries ℤ_[p]))

instance isAdicComplete : IsAdicComplete (span {(p : CohenRing p)}) (CohenRing p) := by
  have h := (IsAdicComplete.map_algebraMap_iff (span {(p : LaurentSeries ℤ_[p])})
    (S := AdicCompletion (span {(p : LaurentSeries ℤ_[p])}) (LaurentSeries ℤ_[p]))
    (M := AdicCompletion (span {(p : LaurentSeries ℤ_[p])}) (LaurentSeries ℤ_[p]))).2
      (AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _))
  rw [map_span, Set.image_singleton, map_natCast] at h
  exact h

/-- `X` is a unit. -/
theorem isUnit_ofPowerSeries_X : IsUnit (ofPowerSeries p X) :=
  (IsLocalization.Away.algebraMap_isUnit (S := LaurentSeries ℤ_[p]) (X : ℤ_[p]⟦X⟧)).map
    (ofLaurent p)

/-- Up to a multiple of `p ^ n` every element is a power series divided by a power of `X`. -/
theorem exists_X_pow_mul_eq (n : ℕ) (x : CohenRing p) : ∃ k f y,
    ofPowerSeries p X ^ k * x = ofPowerSeries p f + (p : CohenRing p) ^ n * y := by
  obtain ⟨l, y, rfl⟩ : ∃ l y, x = ofLaurent p l + (p : CohenRing p) ^ n * y := by
    obtain ⟨l, y, h⟩ := exists_algebraMap_add (p : LaurentSeries ℤ_[p]) n x
    exact ⟨l, y, h.trans (by rw [map_natCast]; rfl)⟩
  obtain ⟨k, f, h⟩ := IsLocalization.Away.surj (X : ℤ_[p]⟦X⟧) l
  refine ⟨k, f, ofPowerSeries p X ^ k * y, ?_⟩
  have := congrArg (ofLaurent p) h
  rw [map_mul, map_pow] at this
  rw [mul_add]
  congr 1
  · exact (mul_comm _ _).trans this
  · ring

variable {p}

/-- Endomorphisms with the same values at the power series are equal. -/
theorem ringHom_ext {σ τ : CohenRing p →+* CohenRing p}
    (h : ∀ f, σ (ofPowerSeries p f) = τ (ofPowerSeries p f)) : σ = τ :=
  ringHom_ext_completion (S := CohenRing p) (b := (p : CohenRing p)) (p : LaurentSeries ℤ_[p])
    ((congrArg σ (map_natCast (ofLaurent p) p)).trans (map_natCast σ p))
    (IsLocalization.ringHom_ext (Submonoid.powers (X : ℤ_[p]⟦X⟧)) (RingHom.ext h))

variable (g : ℤ_[p]⟦X⟧ →+* CohenRing p) (hg : IsUnit (g X))

/-- A ring homomorphism on the power series which sends `X` to a unit extends to the Cohen ring. -/
noncomputable def extend : CohenRing p →+* CohenRing p :=
  extendCompletion (p : LaurentSeries ℤ_[p]) (b := (p : CohenRing p))
    (IsLocalization.Away.lift (S := LaurentSeries ℤ_[p]) X hg) (map_natCast _ p)

theorem extend_ofPowerSeries (f : ℤ_[p]⟦X⟧) : extend g hg (ofPowerSeries p f) = g f :=
  (extendCompletion_algebraMap _ _ _ _).trans (IsLocalization.Away.lift_eq X hg f)

/-- One plus a multiple of `p` is a unit. -/
theorem isUnit_one_add (x : CohenRing p) : IsUnit (1 + p * x) := by
  have h := IsAdicComplete.le_jacobson_bot (span {(p : CohenRing p)})
    (mem_span_singleton_self (p : CohenRing p))
  rw [Ideal.mem_jacobson_bot] at h
  simpa only [add_comm] using h x

/-- A power series with an invertible coefficient is invertible in the Cohen ring. -/
theorem isUnit_ofPowerSeries {f : ℤ_[p]⟦X⟧} (hf : ∃ n, IsUnit (coeff n f)) :
    IsUnit (ofPowerSeries p f) := by
  classical
  have hn : IsUnit (coeff (Nat.find hf) f) := Nat.find_spec hf
  have hlt : ∀ m < Nat.find hf, ∃ c, coeff m f = p * c := fun m hm => by
    have h := Nat.find_min hf hm
    rwa [PadicInt.not_isUnit_iff, PadicInt.norm_lt_one_iff_dvd] at h
  choose! c hc using hlt
  generalize Nat.find hf = n at hn hc
  have hf : f = (p : ℤ_[p]⟦X⟧) * mk (fun m => if m < n then c m else 0) +
      X ^ n * mk (fun m => coeff (m + n) f) := by
    ext m
    rw [map_add, ← map_natCast (C (R := ℤ_[p])), coeff_C_mul, coeff_mk, coeff_X_pow_mul', coeff_mk]
    by_cases h : m < n
    · rw [if_pos h, if_neg (not_le.2 h), add_zero, hc m h]
    · rw [if_neg h, if_pos (not_lt.1 h), mul_zero, zero_add, Nat.sub_add_cancel (not_lt.1 h)]
  have hv : IsUnit (mk (fun m => coeff (m + n) f)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_mk,
      zero_add]
    exact hn
  obtain ⟨u, hu⟩ := ((isUnit_ofPowerSeries_X p).pow n).mul (hv.map (ofPowerSeries p))
  rw [hf, map_add, map_mul, map_mul, map_pow, map_natCast, ← hu]
  have h := u.isUnit.mul (isUnit_one_add (p := p)
    ((↑u⁻¹ : CohenRing p) * ofPowerSeries p (mk fun m => if m < n then c m else 0)))
  convert h using 1
  rw [mul_add, mul_one, mul_left_comm, ← mul_assoc (u : CohenRing p), Units.mul_inv, one_mul,
    add_comm]

theorem coeff_one_cycSeries (a : ℤ_[p]) : coeff 1 (cycSeries p a) = a := by
  rw [cycSeries, map_sub, binomialSeries_coeff, coeff_one, if_neg one_ne_zero, sub_zero,
    Ring.choose_one_right, smul_eq_mul, mul_one]

/-- The image of `(1 + X) ^ a - 1` is a unit if `a` is. -/
theorem isUnit_cycSeries {a : ℤ_[p]} (ha : IsUnit a) : IsUnit (ofPowerSeries p (cycSeries p a)) :=
  isUnit_ofPowerSeries ⟨1, by rwa [coeff_one_cycSeries]⟩

/-- The image of `(1 + X) ^ p - 1` is a unit. -/
theorem isUnit_cycSeries_prime : IsUnit (ofPowerSeries p (cycSeries p p)) :=
  isUnit_ofPowerSeries ⟨p, by
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    rw [cycSeries, map_sub, binomialSeries_coeff, coeff_one, if_neg hp, sub_zero,
      Ring.choose_natCast, Nat.choose_self, Nat.cast_one, one_smul]
    exact isUnit_one⟩

/-- The endomorphism of the Cohen ring with `X ↦ (1 + X) ^ a - 1`. -/
noncomputable def cycHom (a : ℤ_[p]) (ha : IsUnit (ofPowerSeries p (cycSeries p a))) :
    CohenRing p →+* CohenRing p :=
  extend ((ofPowerSeries p).comp (cycEnd p a : ℤ_[p]⟦X⟧ →+* ℤ_[p]⟦X⟧)) (by
    rw [RingHom.comp_apply, RingHom.coe_coe, cycEnd_apply, subst_X (hasSubst_cycSeries p a)]
    exact ha)

theorem cycHom_ofPowerSeries (a : ℤ_[p]) (ha : IsUnit (ofPowerSeries p (cycSeries p a)))
    (f : ℤ_[p]⟦X⟧) : cycHom a ha (ofPowerSeries p f) = ofPowerSeries p (cycEnd p a f) :=
  extend_ofPowerSeries _ _ f

theorem cycHom_cycHom {a b : ℤ_[p]} (ha : IsUnit (ofPowerSeries p (cycSeries p a)))
    (hb : IsUnit (ofPowerSeries p (cycSeries p b)))
    (hab : IsUnit (ofPowerSeries p (cycSeries p (a * b)))) (x : CohenRing p) :
    cycHom a ha (cycHom b hb x) = cycHom (a * b) hab x :=
  RingHom.congr_fun (ringHom_ext (σ := (cycHom a ha).comp (cycHom b hb)) fun f => by
    rw [RingHom.comp_apply, cycHom_ofPowerSeries, cycHom_ofPowerSeries, cycHom_ofPowerSeries,
      cycEnd_cycEnd]) x

/-- The cyclotomic action `γ(X) = (1 + X) ^ χ(γ) - 1` on the Cohen ring. -/
noncomputable instance : MulSemiringAction (CycGamma p) (CohenRing p) where
  smul γ := cycHom (cycChar p γ) (isUnit_cycSeries (Units.isUnit _))
  one_smul x := RingHom.congr_fun (ringHom_ext (τ := RingHom.id _) fun f => by
    rw [cycHom_ofPowerSeries, map_one, cycEnd_one, RingHom.id_apply]) x
  mul_smul γ δ x := by
    refine Eq.symm ((cycHom_cycHom _ _ ?_ x).trans ?_)
    · rw [← map_mul]
      exact isUnit_cycSeries (Units.isUnit _)
    · change cycHom (cycChar p γ * cycChar p δ) _ x = cycHom (cycChar p (γ * δ)) _ x
      congr 2
  smul_zero γ := map_zero (cycHom _ _)
  smul_add γ := map_add (cycHom _ _)
  smul_one γ := map_one (cycHom _ _)
  smul_mul γ := map_mul (cycHom _ _)

theorem smul_ofPowerSeries (γ : CycGamma p) (f : ℤ_[p]⟦X⟧) :
    γ • ofPowerSeries p f = ofPowerSeries p (γ • f) :=
  cycHom_ofPowerSeries _ _ f

variable (p) in
/-- The Frobenius `φ(X) = (1 + X) ^ p - 1` of the Cohen ring. -/
noncomputable def frobenius : CohenRing p →+* CohenRing p :=
  cycHom (p : ℤ_[p]) isUnit_cycSeries_prime

theorem frobenius_ofPowerSeries (f : ℤ_[p]⟦X⟧) :
    frobenius p (ofPowerSeries p f) = ofPowerSeries p (cycFrob p f) :=
  cycHom_ofPowerSeries _ _ f

/-- The Frobenius commutes with the group. -/
theorem frobenius_smul (γ : CycGamma p) (x : CohenRing p) :
    frobenius p (γ • x) = γ • frobenius p x :=
  RingHom.congr_fun (ringHom_ext
    (σ := (frobenius p).comp (MulSemiringAction.toRingHom _ _ γ))
    (τ := (MulSemiringAction.toRingHom _ _ γ).comp (frobenius p)) fun f => by
      rw [RingHom.comp_apply, RingHom.comp_apply, frobenius_ofPowerSeries,
        MulSemiringAction.toRingHom_apply, MulSemiringAction.toRingHom_apply, smul_ofPowerSeries,
        smul_ofPowerSeries, frobenius_ofPowerSeries, cycFrob_smul]) x

end CohenRing

end ComplementaryLemmas.PhiGamma
