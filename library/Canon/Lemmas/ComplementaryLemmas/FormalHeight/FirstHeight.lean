import Canon.AlgebraicTopology.Chromatic.Height
import Canon.Lemmas.ComplementaryLemmas.FormalDeformation.Divisibility

/-!
# Formal group laws in characteristic `p` have height at least one

## Main results

* `ComplementaryLemmas.FormalGroup.hasHeightAtLeast_one_iff`: a commutative formal group law has height at
  least one exactly if `p = 0` in the coefficients.
-/

open MvPowerSeries

namespace ComplementaryLemmas.FormalGroup

variable {R : Type*} [CommRing R] {p : ℕ} [hp : Fact p.Prime]

/-- If `p = 0`, then the numbers prime to `p` are invertible. -/
theorem isUnit_natCast_of_not_dvd (h0 : (p : R) = 0) {n : ℕ} (hn : ¬p ∣ n) : IsUnit (n : R) := by
  have h := (Nat.isCoprime_iff_coprime.2 (hp.out.coprime_iff_not_dvd.2 hn)).map (Int.castRingHom R)
  simpa [h0, isCoprime_zero_left] using h

/-- If `p = 0`, then a series with derivative `0` is a series in `X ^ p`. -/
theorem exists_expand_of_natCast_eq_zero (h0 : (p : R) = 0) {f : PowerSeries R}
    (h : PowerSeries.derivative R f = 0) :
    ∃ g : PowerSeries R, f = PowerSeries.expand p hp.out.ne_zero g := by
  refine ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (p * n) f, PowerSeries.ext fun n ↦ ?_⟩
  rw [PowerSeries.coeff_expand]
  split_ifs with hn
  · rw [PowerSeries.coeff_mk, Nat.mul_div_cancel' hn]
  · obtain _ | n := n
    · exact absurd (dvd_zero p) hn
    have h1 := congrArg (PowerSeries.coeff n) h
    rw [PowerSeries.coeff_derivative, map_zero] at h1
    exact (isUnit_natCast_of_not_dvd h0 hn).mul_left_eq_zero.1 (by exact_mod_cast h1)

/-- A commutative formal group law has height at least one exactly if `p = 0`. -/
theorem hasHeightAtLeast_one_iff (F : FormalGroup.FGL R) :
    F.HasHeightAtLeast p 1 ↔ (p : R) = 0 := by
  refine ⟨fun h ↦ (h one_ne_zero).1, fun h0 _ ↦ ⟨h0, ?_⟩⟩
  obtain ⟨γ, hγ⟩ := exists_nsmulHom F.toFormalGroup p
  have h1 : PowerSeries.coeff 1 γ.toPowerSeries = 0 := by
    refine (congrArg (fun x ↦ PowerSeries.coeff 1 x.val) hγ).trans ?_
    rw [(coeff_nsmul_of_constantCoeff F.toFormalGroup (constantCoeff_pointOfHom _) p).2, h0,
      zero_mul]
  obtain ⟨g, hg⟩ := exists_expand_of_natCast_eq_zero h0 (derivative_eq_zero γ h1)
  refine ⟨g, (nSeries_eq F.toFormalGroup p).trans ((congrArg Subtype.val hγ).symm.trans ?_)⟩
  change γ.toPowerSeries = _
  simpa only [pow_one] using hg

end ComplementaryLemmas.FormalGroup
