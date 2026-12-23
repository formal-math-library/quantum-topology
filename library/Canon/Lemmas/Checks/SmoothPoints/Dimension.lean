/-
The height of the ideal of a point of an irreducible algebraic set.
-/
import Canon.Lemmas.Checks.SmoothPoints.Differential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# The height of the ideal of a point

The ideal of a point of an irreducible complex algebraic set that is finite over an affine space of
dimension `d` has at least the height `d`.

## Main results

* `Checks.SmoothPoints.le_height`.
-/

open MvPolynomial

namespace Checks.SmoothPoints

/-- A translation of the affine space as an isomorphism of the polynomials. -/
noncomputable def translate {κ : Type*} (z : κ → ℂ) : MvPolynomial κ ℂ ≃ₐ[ℂ] MvPolynomial κ ℂ :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + C (z i)) (aeval fun i => X i - C (z i))
    (MvPolynomial.algHom_ext fun i => by simp) (MvPolynomial.algHom_ext fun i => by simp)

/-- The ideal of a point of the affine space has the dimension as its height. -/
theorem height_ker_eval {d : ℕ} (y : Fin d → ℂ) : (RingHom.ker (eval y)).height = d := by
  have hdim : ringKrullDim (MvPolynomial (Fin d) ℂ) = d := by
    simp [MvPolynomial.ringKrullDim_of_isNoetherianRing]
  have : FiniteRingKrullDim (MvPolynomial (Fin d) ℂ) :=
    finiteRingKrullDim_iff_ne_bot_and_top.2 (by rw [hdim]; exact ⟨nofun, nofun⟩)
  obtain ⟨p, hp, hpd⟩ := Ideal.exists_isMaximal_height (R := MvPolynomial (Fin d) ℂ)
  obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hp
  have hx : vanishingIdeal ℂ {x} =
      (RingHom.ker (eval y)).comap (translate (x - y)).toRingEquiv := by
    ext f
    have h : eval y (translate (x - y) f) = eval x f :=
      (eval_aeval y (fun i => X i + C ((x - y) i)) f).trans (by simp)
    rw [mem_vanishingIdeal_singleton_iff, Ideal.mem_comap, RingHom.mem_ker]
    exact (Eq.congr_left h).symm
  rw [hx, RingEquiv.height_comap, hdim] at hpd
  exact_mod_cast hpd

variable {σ : Type*} [Finite σ] {K : Ideal (MvPolynomial σ ℂ)} [K.IsPrime] {w : σ → ℂ}
  {m : Ideal (MvPolynomial σ ℂ ⧸ K)} [m.IsPrime] {d : ℕ}
  {φ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial σ ℂ ⧸ K}

/-- **The height of the ideal of a point** is at least the dimension of an affine space over which
the algebraic set is finite. -/
theorem le_height (hm : m.comap (Ideal.Quotient.mk K) = RingHom.ker (eval w))
    (hinj : Function.Injective φ) (hint : φ.IsIntegral) : d ≤ m.height := by
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial σ ℂ ⧸ K) := φ.toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) (MvPolynomial σ ℂ ⧸ K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) (MvPolynomial σ ℂ ⧸ K) := ⟨hint⟩
  choose Y hY using fun i => Ideal.Quotient.mk_surjective (φ (X i))
  have hp : m.under (MvPolynomial (Fin d) ℂ) = RingHom.ker (eval fun i => eval w (Y i)) := by
    ext c
    have hc : φ c = Ideal.Quotient.mk K (aeval Y c) := by
      have : φ = (Ideal.Quotient.mkₐ ℂ K).comp (aeval Y) :=
        MvPolynomial.algHom_ext fun i => by simp [hY]
      rw [this]
      rfl
    rw [RingHom.mem_ker, ← eval_aeval, ← RingHom.mem_ker, ← hm]
    exact iff_of_eq (congrArg (· ∈ m) hc)
  have h := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (m.under (MvPolynomial (Fin d) ℂ)) m
  rw [h, hp, height_ker_eval]
  exact le_self_add

omit [Finite σ] in
/-- A point of the set of an ideal gives a prime ideal of the quotient. -/
theorem exists_pointIdeal {J : Ideal (MvPolynomial σ ℂ)} (hJ : J ≤ RingHom.ker (eval w)) :
    ∃ m : Ideal (MvPolynomial σ ℂ ⧸ J), m.IsPrime ∧
      m.comap (Ideal.Quotient.mk J) = RingHom.ker (eval w) :=
  have := RingHom.ker_isPrime (eval w)
  ⟨_, Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker]),
    Ideal.comap_map_mk hJ⟩

omit [Finite σ] in
/-- The height of the ideal of a point does not grow when equations are added. -/
theorem height_le_height {I J : Ideal (MvPolynomial σ ℂ)} (hIJ : I ≤ J)
    {m : Ideal (MvPolynomial σ ℂ ⧸ I)} [m.IsPrime] {m' : Ideal (MvPolynomial σ ℂ ⧸ J)} [m'.IsPrime]
    (h : m.comap (Ideal.Quotient.mk I) = m'.comap (Ideal.Quotient.mk J)) :
    m'.height ≤ m.height := by
  have hm : m'.comap (Ideal.Quotient.factor hIJ) = m := by
    refine Ideal.comap_injective_of_surjective _ (Ideal.Quotient.mk_surjective (I := I)) ?_
    rw [Ideal.comap_comap, Ideal.Quotient.factor_comp_mk, h]
  have h1 := Order.height_le_height_apply_of_strictMono _ (RingHom.strictMono_comap_of_surjective
    (Ideal.Quotient.factor_surjective hIJ)) ⟨m', inferInstance⟩
  rw [← PrimeSpectrum.height_eq_orderHeight, ← PrimeSpectrum.height_eq_orderHeight] at h1
  subst hm
  exact h1

end Checks.SmoothPoints
