import Mathlib.Algebra.Module.NatInt
import Mathlib.GroupTheory.Subgroup.Saturated

/-- The `n`-saturation `{x | ∃ n > 0, n • x ∈ S}` of an additive submonoid `S` of a commutative
monoid. For `Λ_pos ⊂ Λ` it is `Λ ∩ Λ_pos,ℚ`.
See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL(2)*,
§8.1.1–8.1.3.
Catalogue: rt-def-variety-characters-ch. -/
def AddSubmonoid.nsmulSaturation {M : Type*} [AddCommMonoid M] (S : AddSubmonoid M) :
    AddSubmonoid M where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ n • x ∈ S}
  zero_mem' := ⟨1, one_pos, by rw [smul_zero]; exact S.zero_mem⟩
  add_mem' := by
    rintro x y ⟨m, hm, hx⟩ ⟨n, hn, hy⟩
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    have h1 : (m * n) • x = n • (m • x) := by rw [mul_comm, mul_smul]
    have h2 : (m * n) • y = m • (n • y) := by rw [mul_smul]
    rw [smul_add, h1, h2]
    exact S.add_mem (S.nsmul_mem hx n) (S.nsmul_mem hy m)
