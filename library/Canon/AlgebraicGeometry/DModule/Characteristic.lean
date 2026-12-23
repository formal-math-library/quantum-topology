import Mathlib.Algebra.Lie.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Module

namespace LieAlgebra

variable (R n : Type*) [CommRing R] [LieRing n] [LieAlgebra R n]

/-- The grading of `n_♥ = n × n × R`: `n_♥^{-1} = n × 0 × 0`, `n_♥^0 = 0 × n × 0`,
`n_♥^1 = 0 × 0 × R` (the line `R·Q`), and `n_♥^i = 0` in every other degree.
See more: beilinson-drinfeld-hitchin, §7.13.3, remark after Lemma 7.13.3, p. 338.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
def heartGrading (i : ℤ) : Submodule R (n × n × R) where
  carrier := {v | (i ≠ -1 → v.1 = 0) ∧ (i ≠ 0 → v.2.1 = 0) ∧ (i ≠ 1 → v.2.2 = 0)}
  add_mem' {a b} ha hb :=
    ⟨fun h => by simp only [Prod.fst_add, ha.1 h, hb.1 h, add_zero],
      fun h => by simp only [Prod.snd_add, Prod.fst_add, ha.2.1 h, hb.2.1 h, add_zero],
      fun h => by simp only [Prod.snd_add, ha.2.2 h, hb.2.2 h, add_zero]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  smul_mem' c v hv :=
    ⟨fun h => by simp only [Prod.smul_fst, hv.1 h, smul_zero],
      fun h => by simp only [Prod.smul_snd, Prod.smul_fst, hv.2.1 h, smul_zero],
      fun h => by simp only [Prod.smul_snd, hv.2.2 h, smul_eq_mul, mul_zero]⟩

/-- The graded (super) Lie bracket of `n_♥`. Write `(x, y, c)` for `ι_x + L_y + c·Q`. The bracket
restricted to `n_♥^0` is the bracket of `n`, `n_♥^0` acts on `n_♥^{-1}` by the adjoint action,
`[Q, ι_x] = [ι_x, Q] = L_x` (the operator `Ad_Q : n_♥^{-1} → n_♥^0` is `id_n`, and both entries
are odd), and `[ι, ι]`, `[Q, L]`, `[Q, Q]` vanish because `n_♥` is zero in degrees `-2, 1, 2`:
`[(x,y,c), (x',y',c')] = ([y,x'] + [x,y'], [y,y'] + c x' + c' x, 0)`.
See more: beilinson-drinfeld-hitchin, §7.13.3, remark after Lemma 7.13.3, p. 338.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
def heartBracket : (n × n × R) →ₗ[R] (n × n × R) →ₗ[R] n × n × R :=
  LinearMap.mk₂ R
    (fun a b => (⁅a.2.1, b.1⁆ + ⁅a.1, b.2.1⁆, ⁅a.2.1, b.2.1⁆ + a.2.2 • b.1 + b.2.2 • a.1, 0))
    (fun a a' b => by
      ext <;> simp only [Prod.snd_add, Prod.fst_add, add_lie, add_smul, smul_add,
        Prod.mk_add_mk, add_zero] <;> abel)
    (fun c a b => by
      ext <;> simp only [Prod.smul_snd, Prod.smul_fst, smul_lie, Prod.smul_mk, smul_add,
        smul_smul, smul_eq_mul, mul_zero]; all_goals module)
    (fun a b b' => by
      ext <;> simp only [Prod.snd_add, Prod.fst_add, lie_add, add_smul, smul_add,
        Prod.mk_add_mk, add_zero] <;> abel)
    (fun c a b => by
      ext <;> simp only [Prod.smul_snd, Prod.smul_fst, lie_smul, Prod.smul_mk, smul_add,
        smul_smul, smul_eq_mul, mul_zero]; all_goals module)

/-- The differential of the Lie DG algebra `n_♥`: `Ad_Q = [Q, -]` for `Q = (0, 0, 1)`, so
`ι_x ↦ L_x`, `L_y ↦ 0`, `Q ↦ 0`.
See more: beilinson-drinfeld-hitchin, §7.13.3, remark after Lemma 7.13.3, p. 338.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
def heartDifferential : (n × n × R) →ₗ[R] n × n × R :=
  heartBracket R n ((0 : n), (0 : n), (1 : R))

/-- A morphism of graded Lie (super)algebras `n_♥ → V`: the target `V` is graded by `𝒱` and carries
a bracket `β` (for the BRST algebra `A·`, the Poisson bracket). The morphism is an `R`-linear map
that preserves degrees and carries the bracket of `n_♥` to `β`.
See more: beilinson-drinfeld-hitchin, §7.13.3, remark after Lemma 7.13.3, p. 338.
Catalogue: rt-def-lie-dg-algebra-n-canonical-morphism-brst-algebra. -/
structure HeartHom (V : Type*) [AddCommGroup V] [Module R V] (𝒱 : ℤ → Submodule R V)
    (β : V →ₗ[R] V →ₗ[R] V) where
  /-- The underlying linear map `n_♥ → V`. -/
  toLinearMap : (n × n × R) →ₗ[R] V
  /-- It sends `n_♥^i` into `V^i`. -/
  map_mem' : ∀ (i : ℤ) (v : n × n × R), v ∈ heartGrading R n i → toLinearMap v ∈ 𝒱 i
  /-- It carries the bracket of `n_♥` to `β`. -/
  map_bracket' : ∀ a b : n × n × R,
    toLinearMap (heartBracket R n a b) = β (toLinearMap a) (toLinearMap b)

end LieAlgebra
