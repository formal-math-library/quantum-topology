import Canon.AlgebraicGeometry.Group.FiniteFlat.Basic
import Mathlib.Algebra.DualNumber

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.GroupScheme.AlphaZero

open Scheme

/-- The base `Spec 𝔽_2`, with `𝔽_2 = ZMod 2`.
See more: brinon-conrad-cmi, Example 7.1.7(3), pdf p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
noncomputable abbrev specF2 : Scheme.{0} :=
  Spec (.of (ZMod 2))

/-- `2 = 0` in `Γ(Spec 𝔽_2, O)`: `Spec 𝔽_2` is an `𝔽_2`-scheme, as the source's `S` must be.
See more: brinon-conrad-cmi, Example 7.1.7(3), pdf p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem two_eq_zero_gamma : ((2 : ℕ) : Γ(specF2, ⊤)) = 0 := by
  rw [← map_natCast (Scheme.ΓSpecIso (.of (ZMod 2))).inv.hom]
  exact (congrArg _ (ZMod.natCast_self 2)).trans (map_zero _)

/-- At `m = 0` the subgroup `{a | a^{p^0} = 0}` of `p^0`-th roots of zero is trivial, in every
commutative ring with `p = 0`, `p` prime.
See more: brinon-conrad-cmi, Example 7.1.7(3), pdf p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem alphaSubgroup_zero_eq_bot (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime]
    (hp : (p : R) = 0) : GroupScheme.alphaSubgroup R p 0 hp = ⊥ := by
  ext a
  change a ^ p ^ 0 = 0 ↔ a ∈ (⊥ : AddSubgroup R)
  rw [pow_zero, pow_one, AddSubgroup.mem_bot]

/-- The declaration at the excluded exponent: `α_{2^0} = α_1` over `Spec 𝔽_2` is built, and it
is the trivial group: over every `T` it has at most one `T`-point. (Degenerate by nature: this is
the whole of the excluded member.)
See more: brinon-conrad-cmi, Example 7.1.7(3), pdf p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem subsingleton_hom_alpha_zero (T : Over specF2) :
    Subsingleton (T ⟶ (GroupScheme.alpha specF2 2 0 two_eq_zero_gamma).X) := by
  refine ⟨fun x y => (alphaRepresentableBy specF2 2 0 two_eq_zero_gamma).homEquiv.injective ?_⟩
  have h0 : ∀ z : Multiplicative (GroupScheme.alphaSubgroup Γ(T.left, ⊤) 2 0
      (by rw [← map_natCast T.hom.appTop.hom, two_eq_zero_gamma, map_zero])),
      z = Multiplicative.ofAdd 0 := fun z => by
    refine Multiplicative.toAdd.injective (Subtype.ext ?_)
    have hz : (Multiplicative.toAdd z).1 ^ 2 ^ 0 = 0 := (Multiplicative.toAdd z).2
    rw [pow_zero, pow_one] at hz
    exact hz
  exact (h0 _).trans (h0 _).symm

/-- The source's standing assumption fails at the same instance: the exponent `m = 0` of
`GroupScheme.alpha specF2 2 0 _` is not a positive integer.
See more: brinon-conrad-cmi, Example 7.1.7(3), pdf p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem not_pos_exponent : ¬ 0 < (0 : ℕ) :=
  Nat.lt_irrefl 0

/-- A printed exponent, for `alphaSubgroup`: at `m = 1` the group of `2^1`-th roots of zero in the
dual numbers
`𝔽_2[ε]` holds `ε ≠ 0`, so that subgroup is not trivial (the scheme `α_2` is not built in this
file).
See more: brinon-conrad-cmi, Example 7.1.7(3), pdf p. 87.
Catalogue: nt-def-alpha-p-m-group-scheme. -/
theorem eps_mem_alphaSubgroup_one :
    ∃ hp : ((2 : ℕ) : DualNumber (ZMod 2)) = 0,
      DualNumber.eps ∈ GroupScheme.alphaSubgroup (DualNumber (ZMod 2)) 2 1 hp ∧
        (DualNumber.eps : DualNumber (ZMod 2)) ≠ 0 := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [← map_natCast (algebraMap (ZMod 2) (DualNumber (ZMod 2))), ZMod.natCast_self, map_zero]
  · change (DualNumber.eps : DualNumber (ZMod 2)) ^ 2 ^ 1 = 0
    rw [pow_one, pow_two, DualNumber.eps_mul_eps]
  · have h1 := congrArg TrivSqZeroExt.snd h
    simp at h1

end AlgebraicGeometry.GroupScheme.AlphaZero
