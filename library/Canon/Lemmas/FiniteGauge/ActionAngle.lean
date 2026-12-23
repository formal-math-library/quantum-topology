/-
The logarithm in `ℝ / ℤ` of the action of a principal bundle.
-/
import Canon.FiniteGauge.CharClass
import Canon.Lemmas.FiniteGauge.Evaluation
import Canon.Lemmas.FiniteGauge.LensSpace
import Canon.Lemmas.FiniteGauge.LowDegreeAction
import Canon.Lemmas.GroupCohomology.CocycleMap

/-!
# The action of a principal bundle, read in `ℝ / ℤ`

The exponential `x ↦ e^{2πix}` identifies `ℝ / ℤ` with the circle group.  For a cocycle `α`
with values in `ℝ / ℤ`, the action `FiniteGauge.PrincipalBundleB.action` of a principal bundle
for the circle-valued cocycle `e^{2πiα}` is read back in `ℝ / ℤ`:

* `FiniteGauge.PrincipalBundleB.symm_action_toCircle_eq_sum`: it is the sum over the
  `n`-simplices of an oriented triangulation of the values of `α` at the colours of the edges
  `01`, `12`, …, `(n-1)n`, with the signs of the simplices;
* `FiniteGauge.PrincipalBundleB.symm_action_toCircle_eq_kronecker`: it is the value on the
  fundamental class of the characteristic class of the bundle with coefficients in `ℝ / ℤ`;
* `LensThreeOne.exists_symm_action_angleCocycle_eq`: over the triangulated lens space there is
  a bundle with the cyclic group of order three for which it is `1 / 3`.
-/

universe u v

open AlgebraicTopology groupCohomology

/-- The exponential `AddCircle.toCircle` takes a finite sum of integer multiples `z i • a i` to the
product of the powers `(a i).toCircle ^ z i`. -/
theorem AddCircle.toCircle_sum_zsmul {ι : Type*} (s : Finset ι) (z : ι → ℤ)
    (a : ι → UnitAddCircle) :
    (∑ i ∈ s, z i • a i).toCircle = ∏ i ∈ s, (a i).toCircle ^ z i := by
  have h := map_prod AddCircle.toCircleHom (fun i => Multiplicative.ofAdd (a i) ^ z i) s
  simp only [map_zpow] at h
  refine Eq.trans ?_ h
  change (∑ i ∈ s, z i • a i).toCircle =
    (Multiplicative.toAdd (∏ i ∈ s, Multiplicative.ofAdd (a i) ^ z i)).toCircle
  rw [toAdd_prod]
  rfl

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {T : TriangulationB X} {n : ℕ}

/-- The action depends on the cocycle as a function only. -/
theorem action_congr (P : PrincipalBundleB Γ X) {ω ω' : (Fin n → Γ) → Circle} (h : ω = ω')
    (hω : IsMulCocycleOf (1 : Γ →* MulAut Circle) ω)
    (hω' : IsMulCocycleOf (1 : Γ →* MulAut Circle) ω') (o : T.Orientation n) :
    P.action ω hω o = P.action ω' hω' o := by
  subst h
  rfl

/-- The action for the exponential of a function `α` with values in `ℝ / ℤ`, read in `ℝ / ℤ`:
the sum over the `n`-simplices of the values of `α` at the colours of the edges `01`, `12`, …,
`(n-1)n`, with the signs of the simplices. -/
theorem symm_action_toCircle_eq_sum (o : T.Orientation n) (P : PrincipalBundleB Γ X)
    {α : (Fin n → Γ) → UnitAddCircle}
    (hα : IsMulCocycleOf (1 : Γ →* MulAut Circle) fun g => (α g).toCircle)
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :
    (AddCircle.homeomorphCircle one_ne_zero).symm (P.action (fun g => (α g).toCircle) hα o) =
      ∑ s : T.Simplex n, ((o.sign s : ℤˣ) : ℤ) •
        α fun i => P.colouring T t (s.edge i.castSucc i.succ Fin.castSucc_lt_succ) := by
  rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_sum_zsmul]
  exact P.toMul_kronecker_charClass_fundamentalClass T o hα t

/-- The value on the fundamental class of the characteristic class with coefficients in
`ℝ / ℤ`: the sum over the `n`-simplices of the values of the cocycle at the colours of the edges
`01`, `12`, …, `(n-1)n`, with the signs of the simplices. -/
theorem toAdd_toMul_kronecker_charClass_eq_sum (o : T.Orientation n) (P : PrincipalBundleB Γ X)
    {α : (Fin n → Γ) → UnitAddCircle}
    (hα : IsMulCocycleOf (1 : Γ →* MulAut (Multiplicative UnitAddCircle))
      fun g => Multiplicative.ofAdd (α g))
    (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}) :
    Multiplicative.toAdd (Additive.toMul
        (singularCohomologyB.kronecker ℤ X (Additive (Multiplicative UnitAddCircle)) n
          (P.charClass fun g => Multiplicative.ofAdd (α g)) (T.fundamentalClass o))) =
      ∑ s : T.Simplex n, ((o.sign s : ℤˣ) : ℤ) •
        α fun i => P.colouring T t (s.edge i.castSucc i.succ Fin.castSucc_lt_succ) := by
  rw [P.toMul_kronecker_charClass_fundamentalClass T o hα t, toAdd_prod]
  rfl

/-- The action for the exponential of a cocycle `α` with values in `ℝ / ℤ`, read in `ℝ / ℤ`,
is the value on the fundamental class of the characteristic class of the bundle for `α`, with
coefficients in `ℝ / ℤ`. -/
theorem symm_action_toCircle_eq_kronecker (o : T.Orientation n) (P : PrincipalBundleB Γ X)
    {α : (Fin n → Γ) → UnitAddCircle}
    (hα : IsMulCocycleOf (1 : Γ →* MulAut (Multiplicative UnitAddCircle))
      fun g => Multiplicative.ofAdd (α g)) :
    (AddCircle.homeomorphCircle one_ne_zero).symm
        (P.action (fun g => (α g).toCircle) (isMulCocycleOf_toCircle hα) o) =
      Multiplicative.toAdd (Additive.toMul
        (singularCohomologyB.kronecker ℤ X (Additive (Multiplicative UnitAddCircle)) n
          (P.charClass fun g => Multiplicative.ofAdd (α g)) (T.fundamentalClass o))) := by
  obtain ⟨t⟩ := P.nonempty_vertexPoints T
  rw [P.symm_action_toCircle_eq_sum o _ t, P.toAdd_toMul_kronecker_charClass_eq_sum o hα t]

end PrincipalBundleB

end FiniteGauge

namespace LensThreeOne

open FiniteGauge

/-- The cocycle `α (a, b, c) = a * ⌊(b + c) / 3⌋ / 3` of degree three of the cyclic group of
order three with values in `ℝ / ℤ`, where `b`, `c` are represented by `0`, `1`, `2`. -/
noncomputable def angleCocycle (g : Fin 3 → Multiplicative (ZMod 3)) : UnitAddCircle :=
  ZMod.toAddCircle (exponent (g 0).toAdd (g 1).toAdd (g 2).toAdd)

/-- The exponential of the cocycle with values in `ℝ / ℤ` is the cocycle with values in the
circle. -/
theorem toCircle_angleCocycle (g : Fin 3 → Multiplicative (ZMod 3)) :
    (angleCocycle g).toCircle = cocycle (g 0) (g 1) (g 2) :=
  rfl

/-- The function `angleCocycle` is a cocycle with values in `ℝ / ℤ`. -/
theorem isMulCocycleOf_angleCocycle :
    IsMulCocycleOf (1 : Multiplicative (ZMod 3) →* MulAut (Multiplicative UnitAddCircle))
      fun g => Multiplicative.ofAdd (angleCocycle g) :=
  (isMulCocycleOf_toCircle_iff angleCocycle).1 isMulCocycle₃_cocycle.isMulCocycleOf

/-- Over the triangulated lens space there is a principal bundle with the cyclic group of order
three whose action for the cocycle `angleCocycle`, read in `ℝ / ℤ`, is the class of `1 / 3`. -/
theorem exists_symm_action_angleCocycle_eq :
    ∃ P : PrincipalBundleB (Multiplicative (ZMod 3)) complex.stdRealization,
      (AddCircle.homeomorphCircle one_ne_zero).symm
          (P.action (fun g => (angleCocycle g).toCircle)
            (isMulCocycleOf_toCircle isMulCocycleOf_angleCocycle) orientation) =
        ZMod.toAddCircle (1 : ZMod 3) := by
  obtain ⟨P, h⟩ := exists_toMul_kronecker_charClass_eq
  refine ⟨P, ?_⟩
  rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply]
  exact h

/-- The class of `1 / 3` in `ℝ / ℤ`. -/
theorem toAddCircle_one : ZMod.toAddCircle (1 : ZMod 3) = ((1 / 3 : ℝ) : UnitAddCircle) := by
  rw [ZMod.toAddCircle_apply, ZMod.val_one]
  norm_num

/-- The class of `1 / 3` in `ℝ / ℤ` is not zero. -/
theorem toAddCircle_one_ne_zero : ZMod.toAddCircle (1 : ZMod 3) ≠ 0 := by
  rw [Ne, ZMod.toAddCircle_eq_zero]
  decide

/-- The class of `1 / 3` in `ℝ / ℤ` is not its own negative. -/
theorem toAddCircle_one_ne_neg :
    ZMod.toAddCircle (1 : ZMod 3) ≠ -ZMod.toAddCircle (1 : ZMod 3) := by
  rw [← map_neg]
  exact (ZMod.toAddCircle_injective 3).ne (by decide)

/-- The class of `1 / 3` in `ℝ / ℤ` is not its own double. -/
theorem toAddCircle_one_ne_two_nsmul :
    ZMod.toAddCircle (1 : ZMod 3) ≠ 2 • ZMod.toAddCircle (1 : ZMod 3) := by
  rw [← map_nsmul]
  exact (ZMod.toAddCircle_injective 3).ne (by decide)

end LensThreeOne
