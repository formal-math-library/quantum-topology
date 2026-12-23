import Canon.CategoryTheory.Monoidal.Fusion.Extension.Obstruction
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

namespace groupCohomology

/-- Agreement: the multiplicative coboundary is Mathlib's inhomogeneous differential `d` on
`Rep.ofMulDistribMulAction G M`, read through `Additive`, in every degree. Catches a wrong face
sign or a misplaced action term.
Catalogue: rt-def-solution-obstruction. -/
theorem mulAutCoboundary_ofMul_eq_d {G M : Type} [Group G] [CommGroup M]
    [MulDistribMulAction G M] (n : ℕ) (f : (Fin n → G) → M) (g : Fin (n + 1) → G) :
    Additive.ofMul (mulAutCoboundary (MulDistribMulAction.toMulAut G M) n f g) =
      (inhomogeneousCochains.d (Rep.ofMulDistribMulAction G M) n).hom
        (show (Fin n → G) → Rep.ofMulDistribMulAction G M from
          fun x => Additive.ofMul (f x)) g := by
  simp only [mulAutCoboundary, ofMul_mul, ofMul_prod, ofMul_zpow]
  rfl

/-- Test in degree `1`: `∂f(g, h) = g·f(h) · f(gh)⁻¹ · f(g)` (crossed-homomorphism defect).
Catches the action on the wrong slot, `σ(g)⁻¹` for `σ(g)`, or a flipped face sign.
Catalogue: rt-def-solution-obstruction. -/
theorem mulAutCoboundary_one_apply {G M : Type*} [Group G] [CommGroup M] (σ : G →* MulAut M)
    (f : G → M) (g : Fin 2 → G) :
    mulAutCoboundary σ 1 (fun y => f (y 0)) g =
      σ (g 0) (f (g 1)) * (f (g 0 * g 1))⁻¹ * f (g 0) := by
  simp [mulAutCoboundary, Fin.prod_univ_two, Fin.contractNth, mul_assoc]

/-- The coboundary is multiplicative in the cochain. -/
theorem mulAutCoboundary_mul {G M : Type*} [Group G] [CommGroup M] (σ : G →* MulAut M) (n : ℕ)
    (f f' : (Fin n → G) → M) :
    mulAutCoboundary σ n (f * f') = mulAutCoboundary σ n f * mulAutCoboundary σ n f' := by
  funext x
  simp only [mulAutCoboundary, Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib]
  ac_rfl

/-- For trivial actions the coboundary commutes with pulling back along `π`. -/
theorem mulAutCoboundary_one_comp {G Γ M : Type*} [Group G] [Group Γ] [CommGroup M]
    (π : Γ →* G) (n : ℕ) (f : (Fin n → G) → M) (y : Fin (n + 1) → Γ) :
    mulAutCoboundary (1 : Γ →* MulAut M) n (fun x => f (π ∘ x)) y =
      mulAutCoboundary (1 : G →* MulAut M) n f (π ∘ y) := by
  have h (j : Fin (n + 1)) :
      π ∘ Fin.contractNth j (· * ·) y = Fin.contractNth j (· * ·) (π ∘ y) := by
    funext i
    simp only [Function.comp_apply, Fin.contractNth]
    split_ifs <;> simp
  simp only [mulAutCoboundary, MonoidHom.one_apply, MulAut.one_apply, h]
  rfl

/-- The degree-`2` coboundary for an action `σ` on explicit arguments. -/
theorem mulAutCoboundary_two_apply_act {G M : Type*} [Group G] [CommGroup M] (σ : G →* MulAut M)
    (f : (Fin 2 → G) → M) (a b c : G) :
    mulAutCoboundary σ 2 f ![a, b, c] =
      σ a (f ![b, c]) * (f ![a * b, c])⁻¹ * f ![a, b * c] * (f ![a, b])⁻¹ := by
  have e0 : Fin.contractNth 0 (· * ·) ![a, b, c] = ![a * b, c] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e1 : Fin.contractNth 1 (· * ·) ![a, b, c] = ![a, b * c] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e2 : Fin.contractNth 2 (· * ·) ![a, b, c] = ![a, b] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  simp [mulAutCoboundary, Fin.prod_univ_three, e0, e1, e2, mul_assoc]

/-- The degree-`3` coboundary for an action `σ` on explicit arguments. -/
theorem mulAutCoboundary_three_apply_act {G M : Type*} [Group G] [CommGroup M] (σ : G →* MulAut M)
    (f : (Fin 3 → G) → M) (a b c d : G) :
    mulAutCoboundary σ 3 f ![a, b, c, d] = σ a (f ![b, c, d]) *
      (f ![a * b, c, d])⁻¹ * f ![a, b * c, d] * (f ![a, b, c * d])⁻¹ * f ![a, b, c] := by
  have e0 : Fin.contractNth 0 (· * ·) ![a, b, c, d] = ![a * b, c, d] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e1 : Fin.contractNth 1 (· * ·) ![a, b, c, d] = ![a, b * c, d] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e2 : Fin.contractNth 2 (· * ·) ![a, b, c, d] = ![a, b, c * d] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  have e3 : Fin.contractNth 3 (· * ·) ![a, b, c, d] = ![a, b, c] := by
    funext i; fin_cases i <;> simp [Fin.contractNth]
  simp [mulAutCoboundary, Fin.prod_univ_four, e0, e1, e2, e3, mul_assoc]

/-- The degree-`2` coboundary for the trivial action on explicit arguments. -/
theorem mulAutCoboundary_two_apply {G M : Type*} [Group G] [CommGroup M] (f : (Fin 2 → G) → M)
    (a b c : G) :
    mulAutCoboundary (1 : G →* MulAut M) 2 f ![a, b, c] =
      f ![b, c] * (f ![a * b, c])⁻¹ * f ![a, b * c] * (f ![a, b])⁻¹ :=
  mulAutCoboundary_two_apply_act 1 f a b c

/-- The degree-`3` coboundary for the trivial action on explicit arguments. -/
theorem mulAutCoboundary_three_apply {G M : Type*} [Group G] [CommGroup M]
    (f : (Fin 3 → G) → M) (a b c d : G) :
    mulAutCoboundary (1 : G →* MulAut M) 3 f ![a, b, c, d] = f ![b, c, d] *
      (f ![a * b, c, d])⁻¹ * f ![a, b * c, d] * (f ![a, b, c * d])⁻¹ * f ![a, b, c] :=
  mulAutCoboundary_three_apply_act 1 f a b c d

/-- `∂∂ = 1` from `2`-cochains, for a trivial action. -/
theorem mulAutCoboundary_mulAutCoboundary_two {G M : Type*} [Group G] [CommGroup M]
    (f : (Fin 2 → G) → M) :
    mulAutCoboundary (1 : G →* MulAut M) 3 (mulAutCoboundary 1 2 f) = 1 := by
  funext x
  have hx : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
  rw [hx, mulAutCoboundary_three_apply]
  simp only [mulAutCoboundary_two_apply, Pi.one_apply]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv, ofMul_one, mul_assoc]
  abel

/-- Non-instance: for the trivial action, a degree-`0` obstruction `x ≢ 1` has no solution (`∂` of
a `0`-cochain is `1`). Catches a coboundary whose degree-`0` faces do not cancel.
Catalogue: rt-def-solution-obstruction. -/
theorem mulSolutions_zero_trivial_eq_empty :
    mulSolutions (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative ℤ)) 0
      (fun _ => Multiplicative.ofAdd 1) = ∅ := by
  have key (ρ : (Fin 0 → Multiplicative (ZMod 2)) → Multiplicative ℤ) (g : Fin 1 → _) :
      mulAutCoboundary 1 0 ρ g = 1 := by
    simp only [mulAutCoboundary, MonoidHom.one_apply, MulAut.one_apply, Fin.prod_univ_succ,
      Fin.prod_univ_zero]
    rw [Subsingleton.elim (Fin.contractNth _ _ _) (fun i : Fin 0 => g i.succ)]
    simp
  ext ρ
  refine iff_of_false (fun h => ?_) (Set.notMem_empty ρ)
  have h1 := congrFun (h : mulAutCoboundary 1 0 ρ = _) ![1]
  rw [key] at h1
  exact absurd h1 (by decide)

/-- For the trivial action of `ℤ` on `ℤ`, the constant `1`-cochain `c` solves the
obstruction `x ≡ c` (`∂c(g, h) = c · c⁻¹ · c`). Catches `∂ρ = x⁻¹` or `∂ρ · x = 1`.
Catalogue: rt-def-solution-obstruction. -/
theorem const_mem_mulSolutions_one :
    (fun _ => Multiplicative.ofAdd (1 : ℤ)) ∈
      mulSolutions (1 : Multiplicative ℤ →* MulAut (Multiplicative ℤ)) 1
        (fun _ => Multiplicative.ofAdd 1) := by
  funext g
  simp [mulAutCoboundary, Fin.prod_univ_two]

/-- Degenerate case: for an honest extension (`n(g,h) = s(g)s(h)s(gh)⁻¹`, `φ(g) = conj s(g)`, `N`
possibly nonabelian) the obstruction vanishes. Catches a formula without the twist `φ(g)`.
Catalogue: rt-con-first-obstruction-o3-h. -/
theorem extensionObstruction_of_section {G N : Type*} [Group G] [Group N] (s : G → N)
    (x : Fin 3 → G) :
    extensionObstruction (fun g => MulAut.conj (s g)) (fun g h => s g * s h * (s (g * h))⁻¹) x =
      1 := by
  simp only [extensionObstruction, MulAut.conj_apply, mul_assoc]
  group

/-- Agreement: for abelian `N`, the obstruction is the inverse coboundary of the `2`-cochain `n`.
Catalogue: rt-con-first-obstruction-o3-h. -/
theorem extensionObstruction_eq_inv_mulAutCoboundary {G N : Type*} [Group G] [CommGroup N]
    (σ : G →* MulAut N) (n : G → G → N) (x : Fin 3 → G) :
    extensionObstruction (fun g => σ g) n x =
      (mulAutCoboundary σ 2 (fun y => n (y 0) (y 1)) x)⁻¹ := by
  apply Additive.ofMul.injective
  simp [extensionObstruction, mulAutCoboundary, Fin.prod_univ_three, Fin.contractNth]
  abel

/-- The refined cocycle vanishes exactly at the solutions for `O3`. Catches `O3 · ∂ρ̃`.
Catalogue: rt-con-refined-obstruction-3-characterization-vanishing-o3. -/
theorem refinedObstruction_eq_one_iff {G M : Type*} [Group G] [CommGroup M] (σ : G →* MulAut M)
    (o : (Fin 3 → G) → M) (ρ : (Fin 2 → G) → M) :
    refinedObstruction σ o ρ = 1 ↔ ρ ∈ mulSolutions σ 2 o := by
  simp [refinedObstruction, mulSolutions, mul_inv_eq_one, eq_comm]

/-- If `ρ̃` lifts a solution for the image of `o` under an equivariant `π`, the refined cocycle
takes values in `ker π` (`H¹(N, k×) = ker(T → Z(N, ω))`).
Catalogue: rt-con-refined-obstruction-3-characterization-vanishing-o3. -/
theorem refinedObstruction_mem_ker {G M M' : Type*} [Group G] [CommGroup M] [CommGroup M']
    (σ : G →* MulAut M) (σ' : G →* MulAut M') (π : M →* M')
    (hπ : ∀ g m, π (σ g m) = σ' g (π m)) (o : (Fin 3 → G) → M) (ρ : (Fin 2 → G) → M)
    (h : (fun y => π (ρ y)) ∈ mulSolutions σ' 2 (fun x => π (o x))) (x : Fin 3 → G) :
    π (refinedObstruction σ o ρ x) = 1 := by
  have nat : ∀ y, π (mulAutCoboundary σ 2 ρ y) = mulAutCoboundary σ' 2 (fun z => π (ρ z)) y := by
    intro y
    simp [mulAutCoboundary, map_mul, map_prod, map_zpow, hπ]
  have hx : mulAutCoboundary σ' 2 (fun z => π (ρ z)) x = π (o x) := congrFun h x
  simp only [refinedObstruction, Pi.mul_apply, Pi.inv_apply, map_mul, map_inv, nat, hx,
    mul_inv_cancel]

/-- A solution `β` for `O4` makes `O4` of `ω̄₀ · π*β` vanish on any section `s`. Catches a
defect missing a face of the pentagon.
Catalogue: rt-con-second-obstruction-o4-solutions. -/
theorem secondObstruction_of_mem_solutions {G Γ M : Type*} [Group G] [Group Γ] [CommGroup M]
    (π : Γ →* G) (s : G → Γ) (ω₀ : (Fin 3 → Γ) → M) (β : (Fin 3 → G) → M)
    (h : β ∈ secondObstructionSolutions π ω₀) :
    secondObstruction s (ω₀ * fun x => β (π ∘ x)) = 1 := by
  funext x
  exact congrFun h (s ∘ x)

/-- Changing the arbitrary values by `β` multiplies `O4` by `∂β` on the section.
Catalogue: rt-con-second-obstruction-o4-solutions. -/
theorem secondObstruction_mul {G Γ M : Type*} [Group G] [Group Γ] [CommGroup M] (s : G → Γ)
    (ω β : (Fin 3 → Γ) → M) :
    secondObstruction s (ω * β) = secondObstruction s ω * secondObstruction s β := by
  funext x
  apply Additive.ofMul.injective
  simp [secondObstruction, mulAutCoboundary, Fin.prod_univ_four]
  abel

/-- Characterisation: for a surjection `π : Γ →* G`, two solutions for `O4` differ by a
`3`-cocycle of `G` (trivial action). Catches a solution set not tied to the base cochain `ω̄₀`.
Catalogue: rt-con-second-obstruction-o4-solutions. -/
theorem secondObstructionSolutions_div {G Γ M : Type*} [Group G] [Group Γ] [CommGroup M]
    (π : Γ →* G) (hπ : Function.Surjective π) (ω₀ : (Fin 3 → Γ) → M) {β β' : (Fin 3 → G) → M}
    (hβ : β ∈ secondObstructionSolutions π ω₀) (hβ' : β' ∈ secondObstructionSolutions π ω₀) :
    mulAutCoboundary (1 : G →* MulAut M) 3 (β' * β⁻¹) = 1 := by
  funext x
  obtain ⟨y, rfl⟩ : ∃ y : Fin 4 → Γ, π ∘ y = x :=
    ⟨fun i => (hπ (x i)).choose, funext fun i => (hπ (x i)).choose_spec⟩
  have key := mulAutCoboundary_mul (1 : Γ →* MulAut M) 3 (fun z => (β' * β⁻¹) (π ∘ z))
    (ω₀ * fun z => β (π ∘ z))
  have e : ((fun z => (β' * β⁻¹) (π ∘ z)) * (ω₀ * fun z => β (π ∘ z))) =
      ω₀ * fun z => β' (π ∘ z) := by
    funext z
    simp only [Pi.mul_apply, Pi.inv_apply]
    rw [mul_comm (ω₀ z), ← mul_assoc, inv_mul_cancel_right, mul_comm]
  have hβ₁ : mulAutCoboundary (1 : Γ →* MulAut M) 3 (ω₀ * fun z => β (π ∘ z)) = 1 := hβ
  have hβ₂ : mulAutCoboundary (1 : Γ →* MulAut M) 3 (ω₀ * fun z => β' (π ∘ z)) = 1 := hβ'
  rw [e, hβ₁, hβ₂, mul_one] at key
  rw [← mulAutCoboundary_one_comp]
  exact (congrFun key y).symm

/-- The `3`-cochain on `ℤ/2` that is `-1` exactly at `(t, 1, 1)`; not a cocycle. -/
def deltaCochain (x : Fin 3 → Multiplicative (ZMod 2)) : ℤˣ :=
  if x 0 = Multiplicative.ofAdd 1 ∧ x 1 = 1 ∧ x 2 = 1 then -1 else 1

/-- Non-instance: for `Γ = G = ℤ/2` and a base cochain `ω̄₀` that is not a cocycle, `β = 1` is
not a solution. Catches a solution set that drops `ω̄₀` (for which `β = 1` always solves).
Catalogue: rt-con-second-obstruction-o4-solutions. -/
theorem one_notMem_secondObstructionSolutions :
    (1 : (Fin 3 → Multiplicative (ZMod 2)) → ℤˣ) ∉
      secondObstructionSolutions (MonoidHom.id (Multiplicative (ZMod 2))) deltaCochain := by
  intro h
  have := congrFun (h : mulAutCoboundary _ 3 _ = 1)
    ![Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, 1, 1]
  revert this
  decide

namespace MulCohomologySanity

/-- The generator `t` of `ℤ/2`, written multiplicatively. -/
abbrev t : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- On `ℤ/2` (trivial action) every `3`-coboundary satisfies
`∂β(t,t,t) = ∂β(t,t,1) · ∂β(1,t,t)`; the standard cocycle (value `-1` at `(t,t,t)` only) does
not. -/
theorem coboundary_ttt {M : Type*} [CommGroup M] (β : (Fin 2 → Multiplicative (ZMod 2)) → M) :
    mulAutCoboundary 1 2 β ![t, t, t] =
      mulAutCoboundary 1 2 β ![t, t, 1] * mulAutCoboundary 1 2 β ![1, t, t] := by
  have htt : t * t = 1 := by decide
  simp only [mulAutCoboundary_two_apply, htt, mul_one, one_mul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- The standard `3`-cochain `(a, b, c) ↦ abc` of `ℤ/2` in `ℤ/2` (value `t` at `(t, t, t)` only). -/
def tripleCochain (x : Fin 3 → Multiplicative (ZMod 2)) : Multiplicative (ZMod 2) :=
  Multiplicative.ofAdd ((x 0).toAdd * (x 1).toAdd * (x 2).toAdd)

/-- `tripleCochain` is a `3`-cocycle for the trivial action. -/
theorem tripleCochain_isCocycle :
    mulAutCoboundary (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2))) 3
      tripleCochain = 1 := by
  have aux : ∀ a b c d : Multiplicative (ZMod 2),
      tripleCochain ![b, c, d] * (tripleCochain ![a * b, c, d])⁻¹ * tripleCochain ![a, b * c, d] *
        (tripleCochain ![a, b, c * d])⁻¹ * tripleCochain ![a, b, c] = 1 := by
    decide
  funext x
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext i; fin_cases i <;> rfl
  rw [hx, mulAutCoboundary_three_apply]
  exact aux _ _ _ _

/-- `tripleCochain` is not a coboundary (`∂β(t,t,t) = ∂β(t,t,1) ∂β(1,t,t)` fails). -/
theorem tripleCochain_not_mem_coboundaries :
    tripleCochain ∉
      mulCoboundaries (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2))) 3 := by
  intro h
  obtain ⟨β, hβ⟩ := MonoidHom.mem_range.mp h
  change mulAutCoboundary 1 2 β = tripleCochain at hβ
  have e := coboundary_ttt β
  rw [hβ] at e
  revert e
  decide

/-- The action of `ℤ/2` on `ℤ/4` by inversion: `t` acts by `x ↦ x⁻¹`. -/
def invAction : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 4)) where
  toFun g := if g = 1 then 1 else MulEquiv.inv (Multiplicative (ZMod 4))
  map_one' := if_pos rfl
  map_mul' a b := by
    ext x
    revert a b x
    decide

/-- The generator `t` acts by inversion. -/
theorem invAction_t (y : Multiplicative (ZMod 4)) : invAction t y = y⁻¹ := by
  show (if t = 1 then (1 : MulAut (Multiplicative (ZMod 4)))
    else MulEquiv.inv (Multiplicative (ZMod 4))) y = y⁻¹
  rw [if_neg (by decide)]
  rfl

/-- The `3`-cochain of `ℤ/2` in `ℤ/4` equal to the generator at `(t, t, t)` and `1` elsewhere. -/
def twistCochain (x : Fin 3 → Multiplicative (ZMod 2)) : Multiplicative (ZMod 4) :=
  if x 0 = t ∧ x 1 = t ∧ x 2 = t then Multiplicative.ofAdd 1 else 1

/-- `twistCochain` is a `3`-cocycle for the action by inversion. -/
theorem twistCochain_isCocycle : mulAutCoboundary invAction 3 twistCochain = 1 := by
  have aux : ∀ a b c d : Multiplicative (ZMod 2),
      invAction a (twistCochain ![b, c, d]) * (twistCochain ![a * b, c, d])⁻¹ *
        twistCochain ![a, b * c, d] * (twistCochain ![a, b, c * d])⁻¹ *
          twistCochain ![a, b, c] = 1 := by
    decide
  funext x
  have hx : x = ![x 0, x 1, x 2, x 3] := by
    funext i; fin_cases i <;> rfl
  rw [hx, mulAutCoboundary_three_apply_act]
  exact aux _ _ _ _

/-- `twistCochain` is not a coboundary for the action by inversion
(`(∂β(t,t,t) ∂β(t,1,t)⁻¹)² = 1` for every `2`-cochain `β`, as `x⁴ = 1` in `ℤ/4`). -/
theorem twistCochain_not_mem_coboundaries : twistCochain ∉ mulCoboundaries invAction 3 := by
  intro h
  obtain ⟨β, hβ⟩ := MonoidHom.mem_range.mp h
  change mulAutCoboundary invAction 2 β = twistCochain at hβ
  have htt : t * t = 1 := by decide
  have v1 := congrFun hβ ![t, t, t]
  have v2 := congrFun hβ ![t, 1, t]
  rw [mulAutCoboundary_two_apply_act, invAction_t, htt] at v1
  rw [mulAutCoboundary_two_apply_act, invAction_t, mul_one, one_mul] at v2
  have aux : ∀ p q r : Multiplicative (ZMod 4), p⁻¹ * q⁻¹ * r * p⁻¹ = twistCochain ![t, t, t] →
      q⁻¹ * p⁻¹ * p * r⁻¹ = twistCochain ![t, 1, t] → False := by
    decide
  exact aux _ _ _ v1 v2

/-- The class of `tripleCochain` in `H³(ℤ/2, ℤ/2)` is not trivial. -/
theorem mk_tripleCochain_ne_one :
    (QuotientGroup.mk ⟨tripleCochain, MonoidHom.mem_ker.2 tripleCochain_isCocycle⟩ :
      MulCohomology (1 : Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod 2))) 3) ≠ 1 :=
  fun h => tripleCochain_not_mem_coboundaries
    (Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 h))

/-- The class of `twistCochain` in `H³(ℤ/2, ℤ/4)`, for the action by inversion, is not trivial. -/
theorem mk_twistCochain_ne_one :
    (QuotientGroup.mk ⟨twistCochain, MonoidHom.mem_ker.2 twistCochain_isCocycle⟩ :
      MulCohomology invAction 3) ≠ 1 :=
  fun h => twistCochain_not_mem_coboundaries
    (Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 h))

end MulCohomologySanity

end groupCohomology

namespace CategoryTheory.MonoidalCategory

variable (G : Type*) [Group G]

/-- The transport system `Z_g = A`, `i_{f,g} = σ(f)⁻¹`, `j = id` of an action `σ`. -/
def constTransport {A : Type*} [Group A] (σ : G →* MulAut A) :
    GradedExtensionTransport.{_, _} G where
  Z _ := A
  i f _ _ _ := σ f⁻¹
  j _ _ _ _ := MulEquiv.refl A
  i_mul f h g a b _ _ _ := by
    ext x
    simp [mul_inv_rev, MulAut.mul_apply]
  j_mul _ _ _ _ _ _ _ _ := rfl
  comm _ _ _ _ _ _ _ _ _ _ := by
    ext x
    rfl

/-- `ℤˣ → Aut(ℤ/3)`, `-1` acting by inversion. -/
def unitsInvHom : ℤˣ →* MulAut (Multiplicative (ZMod 3)) where
  toFun u := if u = 1 then 1 else MulEquiv.inv _
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      ext x <;> simp [MulAut.mul_apply]

/-- **Model.** The transport system of `S₃` acting on the abelian group `Z = ℤ/3` by inversion
through the sign (`Z_g ≅ Inv(Z(D))` abelian, as in ENO Cor. 6.2; `G` nonabelian, action
non-trivial). No `S₃`-extension is built; `Z` is constant and `j = id`, so `j_mul` and `comm`
hold by `rfl`: a degenerate member.
Catalogue: rt-con-action-g-z-associated-g-extension. -/
def signTransport : GradedExtensionTransport.{0, 0} (Equiv.Perm (Fin 3)) :=
  constTransport _ (unitsInvHom.comp Equiv.Perm.sign)

/-- Off-source instance of the wider carrier: `S₃` acting on the nonabelian `Z = S₃` by
conjugation (the source's `Z_g` are abelian; the laws (44)–(46) do not need it).
Catalogue: rt-con-action-g-z-associated-g-extension. -/
def permTransport : GradedExtensionTransport.{0, 0} (Equiv.Perm (Fin 3)) :=
  constTransport _ MulAut.conj

variable {G} in
/-- On the transport system of an action `σ`, `ρ_g = i_{g⁻¹,g} ∘ j_{g,1}` recovers
`σ(g)`. Catches `ρ_g = i_{g,g⁻¹} ∘ j_{g⁻¹,1}` (the action of `g⁻¹`).
Catalogue: rt-con-action-g-z-associated-g-extension. -/
theorem constTransport_action {A : Type*} [Group A] (σ : G →* MulAut A) (g : G) :
    (constTransport G σ).action g = σ g := by
  ext x
  simp [GradedExtensionTransport.action, constTransport]
  rfl

/-- On `signTransport`, a transposition acts on `Z = ℤ/3` by inversion, `ρ(t) = t⁻¹ ≠ t`.
Catches a trivial action and an action not through the sign.
Catalogue: rt-con-action-g-z-associated-g-extension. -/
theorem signTransport_action_swap :
    signTransport.action (Equiv.swap 0 1) (Multiplicative.ofAdd (1 : ZMod 3)) =
      Multiplicative.ofAdd (2 : ZMod 3) := by
  have h := congrArg (fun e : MulAut (Multiplicative (ZMod 3)) => e (Multiplicative.ofAdd 1))
    (constTransport_action (unitsInvHom.comp Equiv.Perm.sign) (Equiv.swap (0 : Fin 3) 1))
  refine h.trans ?_
  simp [unitsInvHom]
  decide

/-- Test, nonabelian, on the off-source `permTransport`: `ρ` of the `3`-cycle is not
conjugation by its inverse. Catches a convention that only agrees with `σ` for abelian `G`.
Catalogue: rt-con-action-g-z-associated-g-extension. -/
theorem permTransport_action_ne :
    permTransport.action (Equiv.swap 0 1 * Equiv.swap 1 2) ≠
      MulAut.conj (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3))⁻¹ := by
  change (constTransport _ MulAut.conj).action _ ≠ _
  rw [constTransport_action]
  intro h
  have := congrArg (fun e : MulAut (Equiv.Perm (Fin 3)) => e (Equiv.swap 0 1)) h
  revert this
  decide

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable {G : Type*} [Group G]

/-- The transport isomorphism `i_{f,g}` depends only on `f`, `g` and the target, not on the proof
of the index equation. -/
theorem GradedExtensionTransport.i_congr (S : GradedExtensionTransport G) {f f' g h : G}
    (e : f = f') (p : g * f = h) (p' : g * f' = h) : S.i f g h p = S.i f' g h p' := by
  subst e
  rfl

/-- Characterisation, ENO (46), p. 43 (`ρ` is an action): `ρ_{gh} = ρ_g ρ_h` for every transport
system, from `i_mul`, `j_mul` and `comm`. Catches a `ρ` built with the order of `i` or `j`
reversed, and any system in which `comm` fails. -/
theorem GradedExtensionTransport.action_mul (S : GradedExtensionTransport G) (g h : G) :
    S.action (g * h) = S.action g * S.action h := by
  have hj := S.j_mul g h 1 h (g * h) (mul_one h) rfl (mul_one (g * h))
  have hi := S.i_mul h⁻¹ g⁻¹ (g * h) g 1 (by group) (mul_inv_cancel g) (by group)
  have hc := S.comm h⁻¹ g h (g * h) 1 g rfl (by group) (mul_inv_cancel h) (mul_one g)
  ext x
  have e := congrArg (fun e => e (S.j h 1 h (mul_one h) x)) hc
  simp only [MulEquiv.trans_apply] at e
  simp only [GradedExtensionTransport.action, MulAut.mul_apply, MulEquiv.trans_apply]
  rw [S.i_congr (mul_inv_rev g h) _ (by group), hi, hj]
  simp only [MulEquiv.trans_apply]
  rw [e]

/-- `ρ_1 = 1` for every transport system. -/
theorem GradedExtensionTransport.action_one (S : GradedExtensionTransport G) :
    S.action 1 = 1 := by
  have h := S.action_mul 1 1
  rw [one_mul] at h
  exact mul_eq_left.mp h.symm

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.MonoidalCategory.TwoSidedTransportModel

variable {G : Type*} [Group G]

/-- The transport system `Z_g = A`, `i_{f,g} = β(f)⁻¹`, `j_{f,g} = α(f)` of two commuting actions
`α`, `β` of `G` on `A`; its action is `ρ_g = β(g) α(g)`. -/
def biTransport {A : Type*} [Group A] (α β : G →* MulAut A)
    (hαβ : ∀ f g, α f * β g = β g * α f) : GradedExtensionTransport.{_, _} G where
  Z _ := A
  i f _ _ _ := β f⁻¹
  j f _ _ _ := α f
  i_mul f h g a b _ _ _ := by
    ext x
    simp only [mul_inv_rev, map_mul, MulAut.mul_apply, MulEquiv.trans_apply]
  j_mul f h g a b _ _ _ := by
    ext x
    simp only [map_mul, MulAut.mul_apply, MulEquiv.trans_apply]
  comm f h g a b c _ _ _ _ := by
    ext x
    simp only [MulEquiv.trans_apply]
    exact (congrArg (fun e : MulAut A => e x) (hαβ h f⁻¹)).symm

/-- Identification: the action of `biTransport α β` is `ρ_g = β(g) α(g)`. -/
theorem biTransport_action {A : Type*} [Group A] (α β : G →* MulAut A)
    (hαβ : ∀ f g, α f * β g = β g * α f) (g : G) :
    (biTransport α β hαβ).action g = β g * α g := by
  ext x
  simp only [GradedExtensionTransport.action, biTransport, inv_inv]
  rfl

/-- The group `(ℤ/3)³` of functions `Fin 3 → ℤ/3`, written multiplicatively. -/
abbrev Cube : Type := Multiplicative (Fin 3 → ZMod 3)

/-- `S₃` permuting the coordinates of `(ℤ/3)³`: `(α(f) x)(k) = x(f⁻¹ k)`, a faithful action. -/
def permCoord : Equiv.Perm (Fin 3) →* MulAut Cube where
  toFun f :=
    { toFun := fun x => Multiplicative.ofAdd fun k => x.toAdd (f⁻¹ k)
      invFun := fun x => Multiplicative.ofAdd fun k => x.toAdd (f k)
      left_inv := fun x => by
        show Multiplicative.ofAdd (fun k => x.toAdd (f.symm (f k))) = x
        simp only [Equiv.symm_apply_apply]
        rfl
      right_inv := fun x => by
        show Multiplicative.ofAdd (fun k => x.toAdd (f (f.symm k))) = x
        simp only [Equiv.apply_symm_apply]
        rfl
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun _ => rfl
  map_mul' _ _ := MulEquiv.ext fun _ => rfl

/-- `ℤˣ → Aut(A)` for a commutative group `A`, `-1` acting by inversion. -/
def unitsInv (A : Type*) [CommGroup A] : ℤˣ →* MulAut A where
  toFun u := if u = 1 then 1 else MulEquiv.inv _
  map_one' := if_pos rfl
  map_mul' u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl <;>
      ext x <;> simp [MulAut.mul_apply]

/-- `S₃` acting on `(ℤ/3)³` by inversion through the sign. -/
def signInv : Equiv.Perm (Fin 3) →* MulAut Cube :=
  (unitsInv Cube).comp Equiv.Perm.sign

/-- The permutation of coordinates and the inversion through the sign commute. -/
theorem permCoord_mul_signInv (f g : Equiv.Perm (Fin 3)) :
    permCoord f * signInv g = signInv g * permCoord f := by
  ext x
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;>
    simp only [signInv, MonoidHom.comp_apply, h, MulAut.mul_apply, map_inv, unitsInv,
      MonoidHom.coe_mk, OneHom.coe_mk, if_true, if_neg (by decide : (-1 : ℤˣ) ≠ 1),
      MulAut.one_apply, MulEquiv.inv_apply]

/-- **Model.** The two-sided transport system of `S₃` on the constant `Z = (ℤ/3)³`:
`j_{f,g} = α(f)` permutes the coordinates (`j ≠ id`, and `α` is faithful, so the order in
`j_mul` matters), `i_{f,g} = β(f⁻¹)` inverts through the sign, and `comm` is the commuting of
`α` and `β`; `ρ_g = β(g) α(g)`. No extension is built.
Catalogue: rt-con-action-g-z-associated-g-extension. -/
def permSignTransport : GradedExtensionTransport.{0, 0} (Equiv.Perm (Fin 3)) :=
  biTransport permCoord signInv permCoord_mul_signInv

/-- `permSignTransport` unfolded. -/
theorem permSignTransport_eq :
    permSignTransport = biTransport permCoord signInv permCoord_mul_signInv :=
  rfl

/-- `ρ_g x = β(g) (α(g) x)` on `permSignTransport`. -/
theorem permSignTransport_action_apply (g : Equiv.Perm (Fin 3)) (x : Cube) :
    permSignTransport.action g x = signInv g (permCoord g x) :=
  congrArg (fun e : MulAut Cube => e x) (biTransport_action _ _ permCoord_mul_signInv g)

/-- The basis vector `e₀ = (1, 0, 0)` of `(ℤ/3)³`. -/
def e0 : Cube := Multiplicative.ofAdd ![1, 0, 0]

/-- First theorem at the model, ENO (46), p. 43: `ρ` of the transposition `(0 1)` moves `e₀` to
`-e₁` (permutation by `j`, then inversion by `i`). Catches `j = id` (which gives `-e₀`) and
`i = id` (which gives `e₁`). -/
theorem permSignTransport_action_swap :
    permSignTransport.action (Equiv.swap 0 1) e0 = Multiplicative.ofAdd ![0, 2, 0] := by
  rw [permSignTransport_action_apply]
  exact Multiplicative.toAdd.injective (by decide)

/-- `ρ_{gh} = ρ_g ρ_h` at the model, for two transpositions, product the `3`-cycle, checked on
`e₀`. -/
theorem permSignTransport_action_mul_e0 :
    permSignTransport.action (Equiv.swap 0 1 * Equiv.swap 1 2) e0 =
      permSignTransport.action (Equiv.swap 0 1) (permSignTransport.action (Equiv.swap 1 2) e0) := by
  rw [permSignTransport_action_apply, permSignTransport_action_apply,
    permSignTransport_action_apply]
  exact Multiplicative.toAdd.injective (by decide)

/-- Separation from `signTransport` (where `j = id`): `j_{(0 1), 1}` is not the identity. -/
theorem permSignTransport_j_ne_refl :
    permSignTransport.j (Equiv.swap 0 1) 1 (Equiv.swap 0 1) (mul_one _) ≠ MulEquiv.refl _ := by
  intro h
  have := congrArg (fun e : Cube ≃* Cube => e e0) h
  revert this
  decide

/-- Separation from `signTransport` (where `j_{f,g}` commute): the order in `j_mul` matters, the
reversed composite `j_h ∘ j_f` in place of `j_f ∘ j_h` differs at `f = (0 1)`, `h = (1 2)`. -/
theorem permSignTransport_j_mul_order :
    permSignTransport.j (Equiv.swap 0 1 * Equiv.swap 1 2) 1 (Equiv.swap 0 1 * Equiv.swap 1 2)
        (mul_one _) ≠
      (permSignTransport.j (Equiv.swap 0 1) 1 (Equiv.swap 0 1) (mul_one _)).trans
        (permSignTransport.j (Equiv.swap 1 2) (Equiv.swap 0 1) (Equiv.swap 1 2 * Equiv.swap 0 1)
          rfl) := by
  intro h
  have := congrArg (fun e : Cube ≃* Cube => e e0) h
  revert this
  decide

/-- Separation from `signTransport` (where the `3`-cycle, of sign `1`, acts trivially): `ρ` of the
`3`-cycle `c` differs from `ρ` of `c⁻¹`. -/
theorem permSignTransport_action_ne_inv :
    permSignTransport.action (Equiv.swap 0 1 * Equiv.swap 1 2) ≠
      permSignTransport.action (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ := by
  intro h
  have h1 := permSignTransport_action_apply (Equiv.swap 0 1 * Equiv.swap 1 2) e0
  have h2 := permSignTransport_action_apply (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ e0
  rw [h] at h1
  rw [h1] at h2
  have h3 := congrArg Multiplicative.toAdd h2
  revert h3
  decide

/-- At `signTransport` the `3`-cycle and its inverse act alike (both trivially): the statement
that `permSignTransport_action_ne_inv` refutes holds in this degenerate case. -/
theorem signTransport_action_eq_inv :
    signTransport.action (Equiv.swap 0 1 * Equiv.swap 1 2) =
      signTransport.action (Equiv.swap 0 1 * Equiv.swap 1 2)⁻¹ := by
  rw [signTransport, constTransport_action, constTransport_action]
  ext x
  revert x
  decide

/-- At `signTransport`, `j_{(0 1), 1}` is the identity: the separation
`permSignTransport_j_ne_refl` fails there. -/
theorem signTransport_j_eq_refl :
    signTransport.j (Equiv.swap 0 1) 1 (Equiv.swap 0 1) (mul_one _) = MulEquiv.refl _ :=
  rfl

end CategoryTheory.MonoidalCategory.TwoSidedTransportModel
