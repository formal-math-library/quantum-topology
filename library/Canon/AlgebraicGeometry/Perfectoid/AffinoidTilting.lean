import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base

noncomputable section

universe u

namespace AbsoluteValue

variable {K : Type u} [Field K] (v : AbsoluteValue K ℝ) (p : ℕ)

/-- `log Γ`, the value group `Γ = |K×| ⊆ ℝ>0` of the absolute value `|·| = v` made additive by the
logarithm to the base `|p|`: the subgroup `{log_{|p|} |x| | x ∈ K, x ≠ 0}` of `ℝ`. For
`0 < |p| < 1` an element `r` lies in it iff `|p|^r ∈ Γ`; for `|p| ∈ {0, 1}` it is `0`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, p. 22, prose.
Catalogue: nt-not-the-element-p-r. -/
def logValueGroup : AddSubgroup ℝ where
  carrier := {r | ∃ x : K, x ≠ 0 ∧ Real.logb (v (p : K)) (v x) = r}
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨x * y, mul_ne_zero hx hy, ?_⟩
    rw [v.map_mul, Real.logb_mul (v.ne_zero_iff.2 hx) (v.ne_zero_iff.2 hy)]
  zero_mem' := ⟨1, one_ne_zero, by rw [v.map_one, Real.logb_one]⟩
  neg_mem' := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x⁻¹, inv_ne_zero hx, by rw [map_inv₀, Real.logb_inv]⟩

/-- Membership in `log Γ`: `r ∈ log Γ` iff `r = log_{|p|} |x|` for some `x ∈ K×`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, p. 22, prose.
Catalogue: nt-not-the-element-p-r. -/
@[simp]
theorem mem_logValueGroup (r : ℝ) :
    r ∈ v.logValueGroup p ↔ ∃ x : K, x ≠ 0 ∧ Real.logb (v (p : K)) (v x) = r :=
  Iff.rfl

/-- A choice of the elements `p^r ∈ K`, `r ∈ log Γ`: a function `r ↦ p^r` from `log Γ` to `K` with
`|p^r| = |p|^r` (real power) for every `r ∈ log Γ`. Only the absolute values are prescribed; the
elements themselves are arbitrary (any two choices differ by units of `K°`), and no relation
`p^{r+s} = p^r p^s` or `p^1 = p` is imposed. Every `p^r` is nonzero when `|p| ≠ 0`.
For `0 < |p| < 1` a choice exists (`|p|^r ∈ Γ` for `r ∈ log Γ`); the source's `p^r` is `c r`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, p. 22, prose.
Catalogue: nt-not-the-element-p-r. -/
structure RpowChoice where
  /-- The chosen element `p^r ∈ K` for `r ∈ log Γ`.
  See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, p. 22, prose.
  Catalogue: nt-not-the-element-p-r. -/
  rpow : v.logValueGroup p → K
  /-- `|p^r| = |p|^r`.
  See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, p. 22, prose.
  Catalogue: nt-not-the-element-p-r. -/
  map_rpow (r : v.logValueGroup p) : v (rpow r) = v (p : K) ^ (r : ℝ)

namespace RpowChoice

variable {v p}

/-- A choice `c` of the elements `p^r` is applied as a function: `c r` is `p^r`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, p. 22, prose.
Catalogue: nt-not-the-element-p-r. -/
instance instCoeFun : CoeFun (v.RpowChoice p) fun _ => v.logValueGroup p → K :=
  ⟨RpowChoice.rpow⟩

/-- `c r` is the chosen element `c.rpow r = p^r`.
See more: Scholze, *p-adic Hodge theory for rigid-analytic varieties*, p. 22, prose.
Catalogue: nt-not-the-element-p-r. -/
@[simp]
theorem coe_apply (c : v.RpowChoice p) (r : v.logValueGroup p) : c r = c.rpow r :=
  rfl

end RpowChoice

end AbsoluteValue

end
