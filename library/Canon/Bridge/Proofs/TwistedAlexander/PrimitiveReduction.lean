/-
The fibring criterion of Friedl and Vidussi reduces to primitive classes.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.Lemmas.CircleFibration.PowerBundle
import Canon.Lemmas.TwistedAlexander.IntegerHom
import Canon.Lemmas.TwistedAlexander.PowerClass
import Canon.Manifold3.FibersOverCircle
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Subadditive
import Canon.Manifold3.ThurstonNorm.Proofs.Multiples
import Canon.TwistedAlexander.Divisibility

/-!
# Reduction to primitive classes

A non-trivial class is `d ψ` with `ψ` onto the integers and `d` positive.  The twisted module of
`d ψ` is that of `ψ` extended along `T ↦ T ^ d`, the Thurston norm and the divisibilities are
multiplied by `d`, and `d ψ` fibres when `ψ` does; so it suffices to prove the criterion for
classes onto the integers.

## Main results

* `TwistedAlexanderB.exists_isMonic_breadth_of_pow`: the hypothesis passes from `d ψ` to `ψ`.
* `TwistedAlexanderB.fibersOverCircle_of_forall_surjective`: the reduction.
-/

noncomputable section

open Function
open scoped Manifold ContDiff LaurentPolynomial

attribute [local instance 10] CommCStarAlgebra.toNormedCommRing

namespace TwistedAlexanderB

/-- The divisibility of a positive multiple. -/
theorem divisibility_pow_of_ne_zero {H : Type} [Group H] {ψ : H →* Multiplicative ℤ} (hψ : ψ ≠ 1)
    {d : ℕ} (hd : d ≠ 0) : (ψ ^ d).divisibility = d * ψ.divisibility := by
  have hval : ∀ x, intVal (ψ ^ d) x = d * intVal ψ x := fun x => intVal_pow ψ d x
  obtain ⟨x, hx⟩ := exists_intVal_eq_sSup_rootSet hψ
  have hx0 : intVal ψ x ≠ 0 := by
    rw [hx]
    exact_mod_cast (sSup_rootSet_pos hψ).ne'
  have hψd : ψ ^ d ≠ 1 := fun h => by
    have h' := hval x
    rw [h, intVal_one_hom] at h'
    exact mul_ne_zero (Int.natCast_ne_zero.2 hd) hx0 h'.symm
  rw [MonoidHom.divisibility, MonoidHom.divisibility, if_neg hψd, if_neg hψ]
  change sSup (rootSet (ψ ^ d)) = d * sSup (rootSet ψ)
  refine (sSup_rootSet_eq_iff hψd _).2 ⟨fun y => ?_, fun m hm => ?_⟩
  · rw [hval, Nat.cast_mul]
    exact mul_dvd_mul_left _ ((forall_dvd_intVal_iff hψ _).2 dvd_rfl y)
  · have h := hm x
    rw [hval, hx, ← Nat.cast_mul] at h
    exact Int.natCast_dvd_natCast.1 h

variable {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
  [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

/-- **The hypothesis of the criterion passes to roots.**  If the twisted polynomials of `d ψ` are
monic of the breadth of the theorem, so are those of `ψ`. -/
theorem exists_isMonic_breadth_of_pow (o : Manifold.Orientation (𝓡∂ 3) N) {x₀ : N}
    (ψ : FundamentalGroup N x₀ →* Multiplicative ℤ) (hψ : ψ ≠ 1) {d : ℕ} (hd : d ≠ 0)
    (h : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G), Surjective α →
      ∃ Δ : LaurentPolynomial ℤ,
        IsModuleOrder (ψ ^ d) ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧
        Δ.IsMonic ∧
        WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
          ((Nat.card G * Manifold3.thurstonNormOfHom (ψ ^ d) +
            ((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
              ((ψ ^ d).comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞))
    (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G) (hα : Surjective α) :
    ∃ Δ : LaurentPolynomial ℤ,
      IsModuleOrder ψ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ.IsMonic ∧
      WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
        ((Nat.card G * Manifold3.thurstonNormOfHom ψ +
          ((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
            (ψ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨Δ, hΔ, hmon, hbr⟩ := h G α hα
  obtain ⟨Δ₀, hΔ₀, hmon₀, hb⟩ := exists_isMonic_of_isModuleOrder_pow ψ _ hd hΔ hmon
  refine ⟨Δ₀, hΔ₀, hmon₀, ?_⟩
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hnorm : Manifold3.thurstonNormOfHom (ψ ^ d) = d * Manifold3.thurstonNormOfHom ψ := by
    rw [← zpow_natCast, Manifold3.norm_zpow_of_subadditive
      (Manifold3.thurstonNormOfHom_mul_le o) ψ d, Int.natAbs_natCast]
  have hdiv : ((ψ ^ d).comp α.ker.subtype).divisibility =
      d * (ψ.comp α.ker.subtype).divisibility := by
    rw [show (ψ ^ d).comp α.ker.subtype = (ψ.comp α.ker.subtype) ^ d from MonoidHom.ext fun g => rfl]
    exact divisibility_pow_of_ne_zero (comp_subtype_ne_one hψ α.ker) hd
  rw [hb, hnorm, hdiv] at hbr
  have hd' : (d : ℕ∞) ≠ 0 := Nat.cast_ne_zero.2 hd
  cases hm : Δ₀.breadth with
  | bot => rw [hm] at hbr; exact absurd hbr WithBot.bot_ne_coe
  | coe n =>
    rw [hm] at hbr
    refine congrArg WithBot.some ?_
    have hbr' : (d : ℕ∞) * n = Nat.card G * (d * Manifold3.thurstonNormOfHom ψ) +
        (((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
          (d * (ψ.comp α.ker.subtype).divisibility) : ℕ) : ℕ∞) := by
      have h' := WithBot.coe_inj.1 hbr
      rwa [Nat.cast_mul] at h'
    refine (ENat.mul_right_strictMono hd' (ENat.natCast_ne_top d)).injective ?_
    change (d : ℕ∞) * n = d * _
    rw [hbr']
    push_cast
    ring

/-- **Reduction to classes onto the integers.**  The criterion of Friedl and Vidussi holds for a
non-trivial class when it holds for the classes onto the integers. -/
theorem fibersOverCircle_of_forall_surjective (o : Manifold.Orientation (𝓡∂ 3) N) {x₀ : N}
    (hprim : ∀ ψ : FundamentalGroup N x₀ →* Multiplicative ℤ, Surjective ψ →
      (∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G), Surjective α →
        ∃ Δ : LaurentPolynomial ℤ,
          IsModuleOrder ψ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧
          Δ.IsMonic ∧
          WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
            ((Nat.card G * Manifold3.thurstonNormOfHom ψ +
              ((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
                (ψ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞)) →
      Manifold3.FibersOverCircle ψ)
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (hφ : φ ≠ 1)
    (h : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G), Surjective α →
      ∃ Δ : LaurentPolynomial ℤ,
        IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧
        Δ.IsMonic ∧
        WithBot.map (Nat.cast : ℕ → ℕ∞) Δ.breadth =
          ((Nat.card G * Manifold3.thurstonNormOfHom φ +
            ((1 + (AlgebraicTopology.bettiNumber 3 N).toNat) *
              (φ.comp α.ker.subtype).divisibility : ℕ) : ℕ∞) : WithBot ℕ∞)) :
    Manifold3.FibersOverCircle φ := by
  obtain ⟨d, ψ, hd, hψ, rfl⟩ : ∃ (d : ℕ) (ψ : FundamentalGroup N x₀ →* Multiplicative ℤ),
      d ≠ 0 ∧ Surjective ψ ∧ φ = ψ ^ d := by
    have hdvd := (forall_dvd_intVal_iff hφ (sSup (rootSet φ))).2 dvd_rfl
    refine ⟨_, divHom φ _ hdvd, (sSup_rootSet_pos hφ).ne', fun z => ?_,
      (divHom_pow φ _ hdvd).symm⟩
    obtain ⟨x, hx⟩ := exists_intVal_eq_sSup_rootSet hφ
    refine ⟨x ^ z.toAdd, Multiplicative.toAdd.injective ?_⟩
    show intVal (divHom φ _ hdvd) (x ^ z.toAdd) = z.toAdd
    rw [intVal_zpow, intVal_divHom, hx,
      Int.ediv_self (Int.natCast_ne_zero.2 (sSup_rootSet_pos hφ).ne'), mul_one]
  have hψ1 : ψ ≠ 1 := fun h1 => hφ (by rw [h1, one_pow])
  rw [← zpow_natCast]
  exact (hprim ψ hψ fun G _ _ α hα => exists_isMonic_breadth_of_pow o ψ hψ1 hd h G α hα).zpow
    (Int.natCast_ne_zero.2 hd)

end TwistedAlexanderB
