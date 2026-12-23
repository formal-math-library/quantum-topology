/-
The numbers of the cube of the torus for the cocycle `ζ ^ (a₁ b₂ c₃)` of the group `(ℤ / 3)³`
when the transports are read in the reverse order of the edges, or in the opposite direction.
-/
import Canon.Lemmas.FiniteGauge.TorusChainWeight

/-!
# The cube of the torus and the conventions of the number of a chain

The number `⟨P^*ω(S), z⟩` of a singular `3`-chain is the product, over its simplices, of `ω` of
the transports of the bundle along the edges `01`, `12`, `23`.  Two conventions enter: the order
of the three edges and the direction of the transports.  Over the torus `ℝ³ / ℤ³`, for the group
`(ℤ / 3)³`, the cocycle `ω (a, b, c) = ζ ^ (a₁ b₂ c₃)` with `ζ = exp (2 * π * I / 3)` and the
bundle whose transports along the coordinate loops are the three generators, the cube detects
both: the product of the cocycle over the six orders of the coordinate loops, with signs, is
`ζ`, while the cocycle read in the reverse order of the edges, or at the inverse transports,
gives the cube the number `ζ⁻¹`, for every choice of points.

## Main results

* `FiniteGauge.exists_prod_transport_coordLoop_eq_and_chainWeight_cubeCycle_eq_inv`: the bundle,
  with the value `ζ` of the product over the orders of the coordinate loops and the numbers
  `ζ⁻¹` of the cube for the two other conventions.
-/

namespace FiniteGauge

open AlgebraicTopology Manifold

/-- The function `(a, b, c) ↦ ζ ^ (c₁ b₂ a₃)` of three elements of the group `(ℤ / 3)³`, the
cocycle `ζ ^ (a₁ b₂ c₃)` with its arguments in the reverse order, is a `3`-cocycle. -/
theorem isMulCocycle₃_toCircle_mul_reverse :
    groupCohomology.IsMulCocycle₃B fun a b c : Multiplicative (ZMod 3 × ZMod 3 × ZMod 3) =>
      ZMod.toCircle (c.toAdd.1 * b.toAdd.2.1 * a.toAdd.2.2) := by
  intro a b c e
  simp only [toAdd_mul, ← AddChar.map_add_eq_mul, Prod.fst_add, Prod.snd_add]
  congr 1
  ring

/-- The function `(a, b, c) ↦ ζ ^ ((a⁻¹)₁ (b⁻¹)₂ (c⁻¹)₃)` of three elements of the group
`(ℤ / 3)³`, the cocycle `ζ ^ (a₁ b₂ c₃)` at the inverse elements, is a `3`-cocycle. -/
theorem isMulCocycle₃_toCircle_mul_inv :
    groupCohomology.IsMulCocycle₃B fun a b c : Multiplicative (ZMod 3 × ZMod 3 × ZMod 3) =>
      ZMod.toCircle (a⁻¹.toAdd.1 * b⁻¹.toAdd.2.1 * c⁻¹.toAdd.2.2) := by
  intro a b c e
  simp only [toAdd_mul, toAdd_inv, mul_inv, ← AddChar.map_add_eq_mul, Prod.fst_add, Prod.snd_add,
    Prod.fst_neg, Prod.snd_neg]
  congr 1
  ring

/-- The product over the six orders of the three coordinate loops of the values of a character
of `ℤ / 3`, with the signs of the orders as exponents, is the value of the character at the
signed sum of the exponents. -/
theorem prod_toCircle_zpow_sign (f : Equiv.Perm (Fin 3) → ZMod 3) :
    ∏ π : Equiv.Perm (Fin 3), ZMod.toCircle (f π) ^ ((Equiv.Perm.sign π : ℤˣ) : ℤ) =
      ZMod.toCircle (∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤˣ) : ℤ) • f π) := by
  have hsum : ∀ (s : Finset (Equiv.Perm (Fin 3))) (f : Equiv.Perm (Fin 3) → ZMod 3),
      ZMod.toCircle (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.toCircle (f i) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.prod_empty, AddChar.map_zero_eq_one]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
  rw [hsum]
  refine Finset.prod_congr rfl fun π _ => ?_
  rw [AddChar.map_zsmul_eq_zpow]

/-- **The cube detects the conventions.**  Over the torus `ℝ³ / ℤ³` there are a principal bundle
with the group `(ℤ / 3)³` and a choice `S₀` of a point in every fibre for which the product,
over the six orders `π` of the three coordinate loops, of the cocycle
`ω (a, b, c) = ζ ^ (a₁ b₂ c₃)` at the transports along the loops in the order `π`, with the sign
of `π` as exponent, is `ζ = exp (2 * π * I / 3)`, while, for every choice `S` of a point in
every fibre, the number of the cube for `ω` with its arguments in the reverse order and the
number for `ω` at the inverse elements are both `ζ⁻¹`. -/
theorem exists_prod_transport_coordLoop_eq_and_chainWeight_cubeCycle_eq_inv :
    ∃ (P : PrincipalBundleB (Multiplicative (ZMod 3 × ZMod 3 × ZMod 3)) (FlatTorus 3))
      (S₀ : ∀ p, P.proj ⁻¹' {p}),
      (∏ π : Equiv.Perm (Fin 3),
          ZMod.toCircle ((P.transport S₀ (FlatTorus.coordLoop (π 0))).toAdd.1 *
            (P.transport S₀ (FlatTorus.coordLoop (π 1))).toAdd.2.1 *
            (P.transport S₀ (FlatTorus.coordLoop (π 2))).toAdd.2.2) ^
              ((Equiv.Perm.sign π : ℤˣ) : ℤ)) = ZMod.toCircle (1 : ZMod 3) ∧
        ∀ S : ∀ p, P.proj ⁻¹' {p},
          P.chainWeight (fun a b c => ZMod.toCircle (c.toAdd.1 * b.toAdd.2.1 * a.toAdd.2.2)) S
              (FlatTorus.cubeCycle 3) = (ZMod.toCircle (1 : ZMod 3))⁻¹ ∧
            P.chainWeight
              (fun a b c => ZMod.toCircle (a⁻¹.toAdd.1 * b⁻¹.toAdd.2.1 * c⁻¹.toAdd.2.2)) S
              (FlatTorus.cubeCycle 3) = (ZMod.toCircle (1 : ZMod 3))⁻¹ := by
  let g : Fin 3 → Multiplicative (ZMod 3 × ZMod 3 × ZMod 3) := fun j =>
    Multiplicative.ofAdd (if j = 0 then 1 else 0, if j = 1 then 1 else 0, if j = 2 then 1 else 0)
  obtain ⟨P, S₀, hP⟩ := PrincipalBundleB.exists_transport_coordLoop_eq g
  refine ⟨P, S₀, ?_, fun S => ⟨?_, ?_⟩⟩
  · simp only [hP]
    exact prod_toCircle_mul_generators
  · rw [P.chainWeight_eq_of_boundary_eq_zero isMulCocycle₃_toCircle_mul_reverse S S₀
      (FlatTorus.singularChainBoundary_cubeCycle 2)]
    refine (P.toMul_linearCombination_charCochain_cubeCycle S₀ _).trans ?_
    simp only [hP]
    refine (prod_toCircle_zpow_sign _).trans ?_
    rw [← AddChar.map_neg_eq_inv]
    have e : (∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
        ((if π 2 = 0 then 1 else 0 : ZMod 3) * (if π 1 = 1 then 1 else 0) *
          (if π 0 = 2 then 1 else 0))) = -1 := by
      decide +kernel
    exact congrArg _ e
  · rw [P.chainWeight_eq_of_boundary_eq_zero isMulCocycle₃_toCircle_mul_inv S S₀
      (FlatTorus.singularChainBoundary_cubeCycle 2)]
    refine (P.toMul_linearCombination_charCochain_cubeCycle S₀ _).trans ?_
    simp only [hP]
    refine (prod_toCircle_zpow_sign _).trans ?_
    rw [← AddChar.map_neg_eq_inv]
    have e : (∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤˣ) : ℤ) •
        ((-(if π 0 = 0 then 1 else 0 : ZMod 3)) * (-(if π 1 = 1 then 1 else 0)) *
          (-(if π 2 = 2 then 1 else 0)))) = -1 := by
      decide +kernel
    exact congrArg _ e

end FiniteGauge
