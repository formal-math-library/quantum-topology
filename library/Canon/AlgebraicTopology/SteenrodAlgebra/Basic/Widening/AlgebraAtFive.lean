import Canon.AlgebraicTopology.SteenrodAlgebra.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.NormNum

open FreeAlgebra

namespace SteenrodAlgebra.AtFive

/-- `5` is prime, so that `SteenrodAlgebra 5` is formed.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.

Catalogue: ht-def-mod-p-steenrod-algebra. -/
local instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The images of the generators in the dual numbers `𝔽_p[ε]`: `β ↦ ε`, `P⁰ ↦ 1`, and
`Pⁱ ↦ 0` for `i > 0`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.

Catalogue: ht-def-mod-p-steenrod-algebra. -/
noncomputable def gen (p : ℕ) : Generator → DualNumber (ZMod p)
  | .bockstein => DualNumber.eps
  | .power 0 => 1
  | .power (_ + 1) => 0

/-- The image of `Pᵐ` is `1` at `m = 0` and `0` otherwise.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.

Catalogue: ht-def-mod-p-steenrod-algebra. -/
theorem gen_power (p m : ℕ) : gen p (.power m) = if m = 0 then 1 else 0 := by
  cases m <;> simp [gen]

/-- At odd `p` the generator map respects the defining relations of `A`, and so induces
an algebra map `A → 𝔽_p[ε]`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.

Catalogue: ht-def-mod-p-steenrod-algebra. -/
noncomputable def toDualNumber (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    SteenrodAlgebra p →ₐ[ZMod p] DualNumber (ZMod p) :=
  RingQuot.liftAlgHom (ZMod p) ⟨FreeAlgebra.lift (ZMod p) (gen p), fun x y h => by
    cases h with
    | power_zero => simp [gen_power]
    | bockstein_two h2 => exact absurd h2 hp
    | adem_two a b h2 _ _ => exact absurd h2 hp
    | bockstein_sq _ => simp [gen, DualNumber.eps_mul_eps]
    | adem_odd a b _ ha _ =>
      simp only [map_mul, map_sum, map_smul, lift_ι_apply, gen_power]
      rw [if_neg ha.ne', zero_mul, eq_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs <;> first | omega | simp
    | adem_odd_bockstein a b _ ha _ =>
      simp only [map_mul, map_add, map_sum, map_smul, lift_ι_apply, gen_power]
      rw [if_neg ha.ne', zero_mul, zero_mul, eq_comm]
      refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ => ?_)
        (Finset.sum_eq_zero fun i _ => ?_)).trans (add_zero 0)
      all_goals split_ifs <;> first | omega | simp⟩

/-- At every odd prime `p` the Bockstein `β` of `SteenrodAlgebra p` is not zero.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.

Catalogue: ht-def-mod-p-steenrod-algebra. -/
theorem bockstein_ne_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : bockstein p ≠ 0 := by
  intro h
  have h' := congrArg (fun x => TrivSqZeroExt.snd (toDualNumber p hp x)) h
  simp [toDualNumber, bockstein, gen] at h'

/-- The widening, fact (1): the declaration at `p = 5` is not degenerate: `β ≠ 0` in
`SteenrodAlgebra 5`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
Catalogue: ht-def-mod-p-steenrod-algebra. -/
theorem bockstein_five_ne_zero : bockstein 5 ≠ 0 :=
  bockstein_ne_zero 5 (by decide)

/-- The widening, fact (2): the source's standing assumption `p = 3` fails at the instance
`p = 5` taken above.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
Catalogue: ht-def-mod-p-steenrod-algebra. -/
theorem five_ne_three : (5 : ℕ) ≠ 3 := by decide

/-- The class of `P⁰` is `1` in `SteenrodAlgebra p`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.

Catalogue: ht-def-mod-p-steenrod-algebra. -/
@[simp] theorem mk_power_zero (p : ℕ) [Fact p.Prime] :
    RingQuot.mkAlgHom (ZMod p) (AdemRel p) (FreeAlgebra.ι (ZMod p) (.power 0)) = 1 := by
  rw [RingQuot.mkAlgHom_rel (ZMod p) AdemRel.power_zero, map_one]

/-- An Adem relation computed at `p = 5`: `P¹P¹ = 2P²` (the coefficient is
`(-1)¹ C(3, 1) = -3 = 2` in `𝔽₅`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
Catalogue: ht-def-mod-p-steenrod-algebra. -/
theorem power_five_one_mul_self : power 5 1 * power 5 1 = (2 : ZMod 5) • power 5 2 := by
  rw [show (2 : ZMod 5) = -3 from by decide]
  simp only [power, ← map_mul]
  rw [RingQuot.mkAlgHom_rel (ZMod 5) (AdemRel.adem_odd 1 1 (by decide) one_pos (by norm_num))]
  norm_num [Finset.sum_range_one]
  exact (neg_smul (3 : ZMod 5) _).symm

/-- The degree at `p = 5`: `P¹` lies in `A⁸` (`|Pⁱ| = 2i(p - 1)`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
Catalogue: ht-def-mod-p-steenrod-algebra. -/
theorem power_five_one_mem : power 5 1 ∈ homogeneous 5 8 :=
  Submodule.subset_span ⟨[.power 1], by simp [Generator.degree], by simp [power]⟩

/-- The printed case given back: `β ≠ 0` in the mod `3` Steenrod algebra, by the same map.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 4, prose.
Catalogue: ht-def-mod-p-steenrod-algebra. -/
theorem bockstein_three_ne_zero : bockstein 3 ≠ 0 :=
  bockstein_ne_zero 3 (by decide)

end SteenrodAlgebra.AtFive
