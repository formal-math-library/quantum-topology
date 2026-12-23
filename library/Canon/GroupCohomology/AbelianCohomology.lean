import Canon.GroupCohomology.AbelianCocycle
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Abelian coboundaries and the third abelian cohomology group

Every function `κ : G → G → A` on an abelian group `G` gives an abelian 3-cocycle, its
coboundary.  The coboundaries form a subgroup of the group of abelian 3-cocycles, and the
quotient is the third abelian cohomology group of Eilenberg and Mac Lane.

## Main definitions

* `groupCohomology.mulAbelianCoboundary₃`: the homomorphism sending `κ` to its coboundary.
* `groupCohomology.mulAbelianCoboundaries₃ G A`: the subgroup of coboundaries.
* `groupCohomology.mulAbelianCohomology₃ G A`: the group `H³_ab(G, A)`.
-/

namespace groupCohomology

variable {G A : Type*} [CommGroup G] [CommGroup A]

/-- The coboundary of a function of two variables satisfies the three equations of an abelian
3-cocycle. -/
theorem isAbelianMulCocycle₃_coboundary (κ : G → G → A) :
    IsAbelianMulCocycle₃ (fun a b d => κ b d / κ (a * b) d * κ a (b * d) / κ a b)
      (fun a b => κ b a / κ a b) := by
  refine ⟨fun a b c d => ?_, fun a b c => ?_, fun a b c => ?_⟩ <;>
  · apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv, mul_assoc, mul_comm, mul_left_comm]
    abel

/-- The abelian coboundary of `κ : G → G → A`, as a homomorphism to the group of abelian
3-cocycles: the pair of
`ω a b d = κ b d / κ (a * b) d * κ a (b * d) / κ a b` and `c a b = κ b a / κ a b`. -/
def mulAbelianCoboundary₃ : (G → G → A) →* mulAbelianCocycles₃ G A where
  toFun κ := ⟨(fun a b d => κ b d / κ (a * b) d * κ a (b * d) / κ a b,
    fun a b => κ b a / κ a b), isAbelianMulCocycle₃_coboundary κ⟩
  map_one' := by
    refine Subtype.ext (Prod.ext (funext fun a => funext fun b => funext fun d => ?_)
      (funext fun a => funext fun b => ?_)) <;> simp
  map_mul' κ κ' := by
    refine Subtype.ext (Prod.ext (funext fun a => funext fun b => funext fun d => ?_)
      (funext fun a => funext fun b => ?_)) <;>
    · apply Additive.ofMul.injective
      simp only [Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, ofMul_mul, ofMul_div]
      abel

variable (G A) in
/-- The group `B³_ab(G, A)` of abelian coboundaries, a subgroup of the group of abelian
3-cocycles: the pairs `(ω, c)` with `ω a b d = κ b d / κ (a * b) d * κ a (b * d) / κ a b` and
`c a b = κ b a / κ a b` for some function `κ : G → G → A`.

Convention: the braiding part is `κ b a / κ a b`, the inverse of the one printed in (8.12); the printed pair is in general not an abelian cocycle.

See more: egno-tensor-categories p.222
See more: standard textbooks -/
def mulAbelianCoboundaries₃ : Subgroup (mulAbelianCocycles₃ G A) :=
  mulAbelianCoboundary₃.range

variable (G A) in
/-- The third abelian cohomology group `H³_ab(G, A)` of an abelian group `G` with coefficients
in an abelian group `A`: the abelian 3-cocycles modulo the abelian coboundaries.

See more: egno-tensor-categories p.222 -/
abbrev mulAbelianCohomology₃ : Type _ :=
  mulAbelianCocycles₃ G A ⧸ mulAbelianCoboundaries₃ G A

end groupCohomology
