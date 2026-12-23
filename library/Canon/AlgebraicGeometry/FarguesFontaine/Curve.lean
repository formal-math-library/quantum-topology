import Canon.AlgebraicGeometry.FarguesFontaine.Ainf
import Canon.AlgebraicGeometry.FarguesFontaine.VectorBundle
import Mathlib.NumberTheory.Padics.PadicVal.Basic

universe u

open WittVector
open scoped Isocrystal

noncomputable section

namespace FarguesFontaine

section PeriodRing

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R] (hp : (p : R) = 0)

set_option hygiene false in
local notation "𝔇" => CompatibleDividedPowerEnvelope (RingHom.ker (fontaineTheta R p)) p
  (RingHom.mem_ker.mpr ((map_natCast _ p).trans hp))

/-- `[ε] - 1 ∈ ker θ ⊆ W(S♭)` (`S = O_C/p`) for `ε ∈ S♭ = O_C♭` with `θ([ε]) = ε♯ = 1` in `S`; the
source's `ε = (1, ζ_p, ζ_{p²}, …)`.
See more: scholze-weinstein-berkeley, Theorem 13.5.3(2), embedded definition.
Catalogue: nt-def-b-e-fontaine-s-period-ring-of-frobenius-invariants. -/
def teichmullerSubOne (ε : PreTilt R p) (hε : fontaineTheta R p (teichmuller p ε) = 1) :
    RingHom.ker (fontaineTheta R p) :=
  ⟨teichmuller p ε - 1, by rw [RingHom.mem_ker, map_sub, map_one, hε, sub_self]⟩

/-- The `p`-adic limit `Σ_{n ≥ 1} (-1)^{n+1} (n-1)! y_n` in the `p`-adic completion of a ring `S`:
the partial sums `Σ_{j < pm}` agree mod `pᵐ`, since `pᵐ ∣ j!` for `j ≥ pm`; `y_n = γ_n(x)` gives
`log(1+x)`.
See more: scholze-weinstein-berkeley, Theorem 13.5.3(2), embedded definition.
Catalogue: nt-def-b-e-fontaine-s-period-ring-of-frobenius-invariants. -/
def logSeries {S : Type u} [CommRing S] (y : ℕ → S) : AdicCompletion (Ideal.span {(p : S)}) S :=
  AdicCompletion.mk _ _ (AdicCompletion.AdicCauchySequence.mk _ _
    (fun m => ∑ j ∈ Finset.range (p * m), (-1) ^ j * (j.factorial : S) * y (j + 1)) fun m => by
    rw [SModEq.sub_mem, mul_add, mul_one, Finset.sum_range_add, sub_add_cancel_left, neg_mem_iff,
      smul_eq_mul, Ideal.mul_top]
    refine Submodule.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ ?_
    obtain ⟨c, hc⟩ : p ^ m ∣ (p * m + j).factorial :=
      (pow_dvd_pow p (show m ≤ padicValNat p (p * m).factorial by
        rw [padicValNat_factorial_mul]; omega)).trans
        (pow_padicValNat_dvd.trans (Nat.factorial_dvd_factorial (by omega)))
    rw [hc, Nat.cast_mul, Nat.cast_pow, mul_left_comm]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m))

/-- Fontaine's `t = log [ε] = Σ_{n ≥ 1} (-1)^{n+1} (n-1)! γ_n([ε] - 1) ∈ A_crys(S)` (`logSeries`).
See more: scholze-weinstein-berkeley, Theorem 13.5.3(2), embedded definition.
Catalogue: nt-def-b-e-fontaine-s-period-ring-of-frobenius-invariants. -/
def logTeichmuller (ε : PreTilt R p) (hε : fontaineTheta R p (teichmuller p ε) = 1) :
    ACrysCompatible R p hp :=
  logSeries p (S := 𝔇) fun n => CompatibleDividedPowerEnvelope.dpow n (teichmullerSubOne p R ε hε)

/-- The crystalline period ring `B_crys = B_crys⁺[1/t] = A_crys[1/(pt)]`, `t = log [ε]` (the zero
ring if `ε = 1`).
See more: scholze-weinstein-berkeley, Theorem 13.5.3(2), embedded definition.
Catalogue: nt-def-b-e-fontaine-s-period-ring-of-frobenius-invariants. -/
abbrev BCrys (ε : PreTilt R p) (hε : fontaineTheta R p (teichmuller p ε) = 1) : Type u :=
  Localization.Away ((p : ACrysCompatible R p hp) * logTeichmuller p R hp ε hε)

end PeriodRing

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
  {R : Type*} [CommRing R] [Algebra K(p, k) R] (σR : R ≃+* R)

variable (p k) in
/-- The Frobenius of `O(λ) = E(M_{-λ})` on `R ⊗ M_{-λ} = R^h`, `λ = d/h` (`h = λ.den`):
`x ↦ (p^{-[i = 0] d} σ_R(x_{i-1}))_i`, so `φ(e_i) = e_{i+1}`, `φ(e_{h-1}) = p^{-d} e_0`.
See more: scholze-weinstein-berkeley, §13.5, unnumbered (paragraph after Theorem 13.5.4).
Catalogue: nt-def-o-on-the-fargues-fontaine-curve. -/
def slopeFrobenius (s : ℚ) : (Fin s.den → R) ≃+ (Fin s.den → R) where
  toFun x i := algebraMap K(p, k) R ((p : K(p, k)) ^ (if (i : ℕ) = 0 then -s.num else 0)) *
    σR (x ((finRotate _).symm i))
  invFun y j := σR.symm (algebraMap K(p, k) R
    ((p : K(p, k)) ^ (-(if ((finRotate _ j : Fin s.den) : ℕ) = 0 then -s.num else 0))) *
      y (finRotate _ j))
  left_inv x := funext fun j => by
    simp only [Equiv.symm_apply_apply, ← mul_assoc, ← map_mul,
      ← zpow_add₀ (FractionRing.p_nonzero p k), neg_add_cancel, zpow_zero, map_one, one_mul,
      RingEquiv.symm_apply_apply]
  right_inv y := funext fun i => by
    simp only [Equiv.apply_symm_apply, RingEquiv.apply_symm_apply, ← mul_assoc, ← map_mul,
      ← zpow_add₀ (FractionRing.p_nonzero p k), add_neg_cancel, zpow_zero, map_one, one_mul]
  map_add' x y := funext fun i => by simp only [Pi.add_apply, map_add, mul_add]

/-- `O(λ)`'s Frobenius on coordinates: `φ(x)_i = p^{-[i = 0] d} σ_R(x_{i-1})`.
See more: scholze-weinstein-berkeley, §13.5, unnumbered (paragraph after Theorem 13.5.4).
Catalogue: nt-def-o-on-the-fargues-fontaine-curve. -/
@[simp] lemma slopeFrobenius_apply (s : ℚ) (x : Fin s.den → R) (i : Fin s.den) :
    slopeFrobenius p k σR s x i = algebraMap K(p, k) R
      ((p : K(p, k)) ^ (if (i : ℕ) = 0 then -s.num else 0)) * σR (x ((finRotate _).symm i)) :=
  rfl

variable (p k) in
/-- The vector bundle `O(λ)`, `λ = d/h ∈ ℚ` in lowest terms, `h > 0`: the image `E(M_{-λ})` of the
`φ`-module of slope `-λ`, free of rank `h` (degree `d`); `O(n)` is `lineBundle n`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §13.5, unnumbered (paragraph
after Theorem 13.5.4).
Catalogue: nt-def-o-on-the-fargues-fontaine-curve. -/
def slopeBundle (s : ℚ) : PhiModule σR (Fin s.den → R) where
  finite := inferInstance
  projective := inferInstance
  frob := slopeFrobenius p k σR s
  frob_smul a x := funext fun i => by
    simp only [slopeFrobenius_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    ring

variable {σR}

variable (p k) in
/-- `E` has slopes `λ_0, …, λ_{r-1}` (with multiplicity): `E ≅ ⊕_i O(λ_i)` as `φ`-modules, the
decomposition of the classification theorem (`O(λ)` corresponds to `M_{-λ}`, so that the slope of
`O(d/h)` is `deg/rk = d/h`).
See more: scholze-weinstein-berkeley, §13.5, unnumbered (paragraph after the definition of O(λ)).
Catalogue: nt-def-harder-narasimhan-slope-decomposition-fargues-fontaine-curve. -/
def PhiModule.HasSlopes {M : Type*} [AddCommGroup M] [Module R M] (E : PhiModule σR M) {r : ℕ}
    (s : Fin r → ℚ) : Prop :=
  ∃ e : M ≃ₗ[R] ((i : Fin r) → Fin (s i).den → R),
    ∀ x i, e (E.frob x) i = (slopeBundle p k σR (s i)).frob (e x i)

variable (p k) in
/-- `E` is semistable of slope `λ`: its only slope is `λ`, i.e. `E ≅ O(λ)^r` for some `r ≥ 0`
(the zero bundle is semistable of every slope).
See more: scholze-weinstein-berkeley, §13.5, unnumbered (paragraph after the definition of O(λ)).
Catalogue: nt-def-harder-narasimhan-slope-decomposition-fargues-fontaine-curve. -/
def PhiModule.IsSemistableOfSlope {M : Type*} [AddCommGroup M] [Module R M]
    (E : PhiModule σR M) (s : ℚ) : Prop :=
  ∃ r : ℕ, E.HasSlopes p k (fun _ : Fin r => s)

end FarguesFontaine
