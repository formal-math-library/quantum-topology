import Canon.Lemmas.ComplementaryLemmas.FormalDeformation.ChainRule
import Canon.RingTheory.FormalGroup.OneDimensional
import Mathlib.Algebra.CharP.Invertible
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Homomorphisms of formal group laws in characteristic `p`

In characteristic `p`, a homomorphism of formal group laws whose coefficients below `X ^ (p ^ r)`
vanish is a homomorphism from the Frobenius twist of order `r`, applied to `X ^ (p ^ r)`.
-/

noncomputable section

open MvPowerSeries

namespace ComplementaryLemmas.FormalGroup

variable {R : Type*} [CommRing R] {F G : FormalGroup R}

/-- A homomorphism with derivative `0` at the origin has derivative `0`. -/
theorem derivative_eq_zero (α : F.Hom G) (h : PowerSeries.coeff 1 α.toPowerSeries = 0) :
    PowerSeries.derivative R α.toPowerSeries = 0 := by
  have hα (i : Fin 2) : constantCoeff
      (α.toPowerSeries.subst (X i : MvPowerSeries (Fin 2) R)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ α.constantCoeff_eq_zero
  have h1 := congrArg (pderiv R (1 : Fin 2)) α.map_add
  rw [pderiv_powerSeries_subst (PowerSeries.HasSubst.of_constantCoeff_zero F.zero_constantCoeff),
    pderiv_subst (hasSubst_of_constantCoeff_zero hα), Fin.sum_univ_two,
    pderiv_powerSeries_subst (PowerSeries.HasSubst.X 0),
    pderiv_powerSeries_subst (PowerSeries.HasSubst.X 1), pderiv_X_self,
    pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), mul_zero, mul_zero, _root_.zero_add,
    mul_one] at h1
  have hs0 (i : Fin 2) : constantCoeff ((![PowerSeries.X, 0] : Fin 2 → PowerSeries R) i) = 0 := by
    fin_cases i
    · exact constantCoeff_X ()
    · exact map_zero _
  have hs := hasSubst_of_constantCoeff_zero hs0
  have hc {a : MvPowerSeries (Fin 2) R} (ha : constantCoeff a = 0) (f : PowerSeries R) :
      (f.subst a).subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R) =
        f.subst (a.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R)) :=
    subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero ha).const hs f
  have h2 := congrArg (MvPowerSeries.subst (![PowerSeries.X, 0] : Fin 2 → PowerSeries R)) h1
  have e1 : F.toPowerSeries.subst ![PowerSeries.X, 0] = PowerSeries.X := F.Xzero_eq_X
  have e2 : (PowerSeries.derivative R α.toPowerSeries).subst (0 : PowerSeries R) = 0 := by
    rw [PowerSeries.subst_zero_eq_C_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_derivative, h, zero_mul, map_zero, map_zero]
  rw [subst_mul hs, subst_mul hs, hc F.zero_constantCoeff, hc (constantCoeff_X 1), subst_X hs, e1,
    PowerSeries.X_subst] at h2
  have h3 : IsUnit ((pderiv R 1 F.toPowerSeries).subst
      (![PowerSeries.X, 0] : Fin 2 → PowerSeries R)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_subst_of_forall hs hs0,
      ← coeff_zero_eq_constantCoeff_apply, coeff_pderiv, _root_.zero_add, F.lin_coeff_Y]
    simp
  rw [← h3.mul_left_eq_zero, h2]
  exact (congrArg _ e2).trans (mul_zero _)

variable (p : ℕ) [hp : Fact p.Prime] [CharP R p]

/-- In characteristic `p`, a series with derivative `0` is a series in `X ^ p`. -/
theorem exists_expand_of_derivative_eq_zero {f : PowerSeries R}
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
    exact ((CharP.isUnit_natCast_iff hp.out).2 hn).mul_left_eq_zero.1 (by exact_mod_cast h1)

omit hp [CharP R p] in
/-- Replacing every variable by its power `p ≠ 0` is injective. -/
theorem expand_injective {σ : Type*} (h0 : p ≠ 0) :
    Function.Injective (MvPowerSeries.expand p h0 : MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R) :=
  fun f g h ↦ MvPowerSeries.ext fun d ↦ by
    rw [← coeff_expand_smul p h0 f d, h, coeff_expand_smul p h0 g d]

/-- If `β(X ^ p)` is a homomorphism `F → G` in characteristic `p`, then `β` is a homomorphism from
the Frobenius twist of `F` to `G`. -/
def homOfExpand (α : F.Hom G) {β : PowerSeries R}
    (h : α.toPowerSeries = PowerSeries.expand p hp.out.ne_zero β) :
    (F.map (frobenius R p)).Hom G where
  toPowerSeries := β
  constantCoeff_eq_zero := by
    rw [← PowerSeries.constantCoeff_expand p hp.out.ne_zero β, ← h, α.constantCoeff_eq_zero]
  map_add := by
    have hβ : β.constantCoeff = 0 := by
      rw [← PowerSeries.constantCoeff_expand p hp.out.ne_zero β, ← h, α.constantCoeff_eq_zero]
    have hX {a : MvPowerSeries (Fin 2) R} (ha : constantCoeff a = 0) :
        α.toPowerSeries.subst a = β.subst (a ^ p) := by
      have ha' := PowerSeries.HasSubst.of_constantCoeff_zero ha
      rw [h, PowerSeries.expand_apply, PowerSeries.subst_comp_subst_apply
        (PowerSeries.HasSubst.X_pow hp.out.ne_zero) ha', PowerSeries.subst_pow ha',
        PowerSeries.subst_X ha']
    have key := α.map_add
    rw [hX F.zero_constantCoeff] at key
    apply expand_injective p hp.out.ne_zero
    rw [PowerSeries.expand_subst p hp.out.ne_zero (PowerSeries.HasSubst.of_constantCoeff_zero
      (F.map (frobenius R p)).zero_constantCoeff), FormalGroup.map_toPowerSeries,
      ← MvPowerSeries.map_expand, map_frobenius_expand p hp.out.ne_zero, key,
      MvPowerSeries.expand_subst p hp.out.ne_zero]
    · congr 1
      funext i
      rw [hX (constantCoeff_X i), PowerSeries.expand_subst p hp.out.ne_zero
        (PowerSeries.HasSubst.X i), expand_X]
    · exact hasSubst_of_constantCoeff_zero fun i ↦
        PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_X i) _ hβ

/-- In characteristic `p`, a homomorphism of formal group laws whose coefficients below
`X ^ (p ^ r)` vanish is a homomorphism from the Frobenius twist of order `r`, applied to
`X ^ (p ^ r)`. -/
theorem exists_expand (r : ℕ) : ∀ {F G : FormalGroup R} (α : F.Hom G),
    (∀ j < p ^ r, PowerSeries.coeff j α.toPowerSeries = 0) →
      ∃ β : (F.map (iterateFrobenius R p r)).Hom G, α.toPowerSeries =
        PowerSeries.expand (p ^ r) (pow_ne_zero r hp.out.ne_zero) β.toPowerSeries := by
  induction r with
  | zero =>
    intro F G α _
    have e : F = F.map (iterateFrobenius R p 0) := FormalGroup.ext (MvPowerSeries.ext fun d ↦ by
      rw [FormalGroup.map_toPowerSeries, coeff_map, iterateFrobenius_zero_apply])
    rw [← e]
    exact ⟨α, (PowerSeries.expand_one_apply _).symm⟩
  | succ r ih =>
    intro F G α h
    obtain ⟨β, hβ⟩ := exists_expand_of_derivative_eq_zero p (derivative_eq_zero α
      (h 1 (Nat.one_lt_pow r.succ_ne_zero hp.out.one_lt)))
    obtain ⟨γ, hγ⟩ := ih (homOfExpand p α hβ) fun j hj ↦ by
      change PowerSeries.coeff j β = 0
      rw [← PowerSeries.coeff_expand_mul p hp.out.ne_zero β j, ← hβ]
      exact h _ (by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left hj hp.out.pos)
    have e : (F.map (frobenius R p)).map (iterateFrobenius R p r) =
        F.map (iterateFrobenius R p (r + 1)) := FormalGroup.ext (MvPowerSeries.ext fun d ↦ by
      simp only [FormalGroup.map_toPowerSeries, coeff_map]
      rw [iterateFrobenius_def, iterateFrobenius_def, frobenius_def, ← pow_mul, pow_succ'])
    rw [← e]
    refine ⟨γ, ?_⟩
    change β = _ at hγ
    rw [hβ, hγ, ← PowerSeries.expand_mul]
    congr 2
    exact (pow_succ' p r).symm

end ComplementaryLemmas.FormalGroup
