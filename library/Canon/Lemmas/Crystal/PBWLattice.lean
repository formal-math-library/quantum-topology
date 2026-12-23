/-
The PBW monomials of a reduced word map the highest weight vector of `V(λ)` into the crystal
lattice `L(λ)`, with class in `B(λ) ∪ {0}`.
-/
import Canon.Lemmas.QuantumGroup.LusztigPBW.Recursion
import Canon.Lemmas.QuantumGroup.IntegrableBraidAction
import Canon.Lemmas.Crystal.BraidLattice
import Canon.Lemmas.Crystal.Extremal
import Canon.Lemmas.Crystal.Global.IntegrableStable
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage

/-!
# PBW monomials and the crystal lattice of `V(λ)`

Let `C` be a Cartan datum of finite type and `u = (i_1, …, i_N)` a reduced word.  A PBW monomial
of `u` in Lusztig's algebra `f` has the form
`θ_{i_1}^(c_1) τ_{i_1}(θ_{i_2}^(c_2) τ_{i_2}(⋯))`, where `τ_i` is the operator `T'_{i,-1}` of
`f`.  On the module `V(λ)` the operator `τ_i` is intertwined by the braid operator `T_i`:
`τ_i(x) • T_i y = T_i (x • y)` for `x` in the kernel of `r_i`.  So a PBW monomial maps
`T_{i_1} ⋯ T_{i_N} x` to
`F_{i_1}^(c_1) T_{i_1} F_{i_2}^(c_2) T_{i_2} ⋯ F_{i_N}^(c_N) T_{i_N} x`, and each operator
`F_i^(c) T_i` preserves the crystal lattice `L(λ)` and, modulo `q L(λ)`, the set `B(λ) ∪ {0}`.
As the highest weight vector `v_λ` is `T_{i_1} ⋯ T_{i_N} x` for a vector `x` of `L(λ)` with
class in `B(λ) ∪ {0}`, every PBW monomial of `u` maps `v_λ` into `L(λ)`, with class in
`B(λ) ∪ {0}`.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.pbwMonomial_smul_prod_braidOp`: the induction along the word.
* `QuantumGroup.IntegrableModule.RootForm.pbwMonomial_smul_vector`: a PBW monomial of a reduced word maps
  `v_λ` into `L(λ)`, with class in `B(λ) ∪ {0}`.
-/

namespace QuantumGroup

open Finsupp
open scoped Pointwise

namespace IntegrableModule.RootForm

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (n : I → ℕ)

/-- A PBW monomial of a reduced word `u = (i_1, …, i_N)` maps `T_{i_1} ⋯ T_{i_N} x` into the
crystal lattice `L(λ)`, with class in `B(λ) ∪ {0}`, for every `x` in `L(λ)` with class in
`B(λ) ∪ {0}`.  Induction on the word: a PBW monomial of `i :: u` is `θ_i^(c) τ_i(p')` with `p'`
a PBW monomial of `u`, it maps `T_i y` to `F_i^(c) T_i (p' • y)`, and `F_i^(c) T_i` preserves
`L(λ)` and, modulo `q L(λ)`, the set `B(λ) ∪ {0}`. -/
theorem pbwMonomial_smul_prod_braidOp (hC : C.IsFiniteType) {u : List I}
    (hu : C.IsReducedWord u) {p : LusztigAlgebraB C} (hp : p ∈ LusztigAlgebraB.pbwMonomials C u)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ crystalLattice C n)
    (hb : (Submodule.Quotient.mk x :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n ∨
      (Submodule.Quotient.mk x :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0) :
    p • (u.map (braidOp C n)).prod x ∈ crystalLattice C n ∧
      ((Submodule.Quotient.mk (p • (u.map (braidOp C n)).prod x) :
          IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n ∨
        (Submodule.Quotient.mk (p • (u.map (braidOp C n)).prod x) :
          IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0) := by
  induction u generalizing p with
  | nil =>
    rw [LusztigAlgebraB.eq_one_of_mem_pbwMonomials_nil hC hp, one_smul, List.map_nil,
      List.prod_nil, Module.End.one_apply]
    exact ⟨hx, hb⟩
  | cons i u ih =>
    have hu' : C.IsReducedWord u := CartanDatum.IsReducedWord.of_append_right C (u := [i]) hu
    obtain ⟨c, p', hp', rfl⟩ := (LusztigAlgebraB.mem_pbwMonomials_cons_iff hC hu p).1 hp
    obtain ⟨h1, h2⟩ := ih hu' hp'
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, mul_smul,
      braidInv_smul_braidOp C n hC i
        (LusztigAlgebraB.derRight_eq_zero_of_mem_pbwMonomials hC hu hp'),
      ← dividedPower_opF_apply]
    exact ⟨dividedPower_opF_braidOp_mem_crystalLattice C n hC i c h1,
      mk_dividedPower_opF_braidOp C n hC i c h1 h2⟩

/-- A PBW monomial of a reduced word maps the highest weight vector `v_λ` into the crystal
lattice `L(λ)`, with class in `B(λ) ∪ {0}`. -/
theorem pbwMonomial_smul_vector (hC : C.IsFiniteType) {u : List I} (hu : C.IsReducedWord u)
    {p : LusztigAlgebraB C} (hp : p ∈ LusztigAlgebraB.pbwMonomials C u) :
    p • vector C n ∈ crystalLattice C n ∧
      ((Submodule.Quotient.mk (p • vector C n) :
          IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n ∨
        (Submodule.Quotient.mk (p • vector C n) :
          IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0) := by
  obtain ⟨x, hx, hb, hxv⟩ := exists_prod_braidOp_eq_vector C n hC hu
  rw [← hxv]
  exact pbwMonomial_smul_prod_braidOp C n hC hu hp hx hb

end IntegrableModule.RootForm

end QuantumGroup
