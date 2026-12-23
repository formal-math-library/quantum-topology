import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

open Polynomial

namespace FiniteField

variable (K : Type*) [Field K] [Fintype K] (Ω : Type*) [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω]

/-- The geometric Frobenius `F ∈ Gal(Ω/K)` of a finite field `K = F_q`: the inverse of the
arithmetic Frobenius `x ↦ x^q` (`q = |K|`), Mathlib's
`FiniteField.frobeniusAlgEquivOfAlgebraic`. `Ω` is any algebraic extension of `K`. For `Ω` an
algebraic closure, `F` has infinite order and generates the Weil group `W(F̄/F_q) ≅ ℤ`, on which
it has degree `1`. Not claimed: that `Ω` is algebraically closed (for `Ω` finite, `F` has order
`[Ω : K]`, and `F = 1` for `Ω = K`).
See more: Deligne, *La conjecture de Weil. II*, (1.1.7), p. 150.
Catalogue: nt-def-geometric-frobenius. -/
noncomputable def geomFrobenius : Gal(Ω/K) :=
  (frobeniusAlgEquivOfAlgebraic K Ω)⁻¹

end FiniteField

namespace MonoidHom

open FiniteField

variable {K : Type*} [Field K] [Fintype K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  [Algebra.IsAlgebraic K Ω] {G : Type*} [Group G]

/-- The Weil group `W(X₀, x)`: the preimage of `W(F̄/F_q) = ⟨F⟩` (`F` the geometric Frobenius)
under the projection `ρ : π₁(X₀, x) → π₁(Spec F_q, x) = Gal(F̄/F_q)`; `G` stands for
`π₁(X₀, x)`. For `X₀ = Spec F_q` (`ρ = id`) it is `W(F̄/F_q)`. With `ρ` the surjection
`π₁^tame(X - D, Spec K) → Gal(k̄₁/k)` of (1.7.11) it is `W^mod(X - D, Spec K)`.
Not claimed: that `G` is the fundamental group of a scheme (`G` and `ρ` are parameters, Mathlib
has no étale `π₁`); that `Ω` is algebraically closed (for `Ω` finite the subgroup is `⊤`). The subspace topology that Subgroup G
inherits is in general NOT the printed one (`weilTopology_id_ne_subspace`), and no user may
read it. A user meaning W(X₀, x) or W^mod supplies G = π₁(X₀, x) (resp. π₁^mod), ρ the natural
map, and Ω an algebraic closure.
See more: Deligne, *La conjecture de Weil. II*, Définition (1.1.10)(ii), p. 151; p. 152; (1.7.12),
p. 174.
Catalogue: rt-def-weil-group-4, rt-def-weil-group-pair-finite-residue-field. -/
noncomputable def weilGroup (ρ : G →* Gal(Ω/K)) : Subgroup G :=
  (zpowersHom Gal(Ω/K) (geomFrobenius K Ω)).range.comap ρ

variable [IsAlgClosed Ω]

/-- Deligne's degree `deg : W(X₀, x) → ℤ` on the Weil group `ρ.weilGroup`: `deg σ = n` where
`ρ σ = Fⁿ`, `F` the geometric Frobenius, so `deg F = 1` and the arithmetic Frobenius has degree
`-1`; `n` is unique because `F` has infinite order (`Ω` is algebraically closed). With `ρ` in
place of the degree `π₁(X₀, x) → Ẑ ≅ Gal(F̄/F_q)`, the square of (1.1.13.1) commutes:
`ρ σ = F ^ deg σ`.
See more: Deligne, *La conjecture de Weil. II*, (1.1.13.1), p. 153.
Catalogue: rt-not-degree-map. -/
noncomputable def weilDegree (ρ : G →* Gal(Ω/K)) :
    (zpowersHom Gal(Ω/K) (geomFrobenius K Ω)).range.comap ρ →* Multiplicative ℤ :=
  have hφ : ¬IsOfFinOrder (frobeniusAlgEquivOfAlgebraic K Ω) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨n, hn, h⟩
    refine Set.infinite_univ (α := Ω) ((finite_setOfPred_isRoot
      (X_pow_card_pow_sub_X_ne_zero Ω (p := Fintype.card K) hn.ne' Fintype.one_lt_card)).subset
      fun x _ => ?_)
    have hx := DFunLike.congr_fun h x
    rw [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate, AlgEquiv.one_apply] at hx
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, Set.mem_ofPred_eq, hx, sub_self]
  have hF : ¬IsOfFinOrder (geomFrobenius K Ω) := by
    rwa [geomFrobenius, isOfFinOrder_inv_iff]
  have hinj : Function.Injective (zpowersHom Gal(Ω/K) (geomFrobenius K Ω)) :=
    fun a b hab => Multiplicative.toAdd.injective
      (injective_zpow_iff_not_isOfFinOrder.mpr hF (by simpa only [zpowersHom_apply] using hab))
  (MonoidHom.ofInjective hinj).symm.toMonoidHom.comp (ρ.subgroupComap _)

end MonoidHom
