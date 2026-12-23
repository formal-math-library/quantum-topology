/-
Adjoining the differential of a further coordinate to a weighted algebra.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Basic
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Basic

/-!
# A further coordinate for a weighted algebra

The graded tensor product of a weighted algebra with the exterior algebra on a generator `θ` of
degree one and a generator `ξ` of degree minus one is a weighted algebra for one coordinate more:
`θ` is the new element of degree one, and the new counit is the old one of the coefficient of `θ ξ`.

## Main definitions

* `BVTheory.WeightedAlgebra.adjoin`: the tensor product.
-/

open Finset

noncomputable section

namespace BVTheory.WeightedAlgebra

/-- The degrees of `1`, `θ`, `ξ` and `θ ξ`. -/
def extDegree : Fin 4 → ℤ := ![0, 1, -1, 0]

/-- The products of `1`, `θ`, `ξ` and `θ ξ`. -/
def extMul : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], 0, ![0, 0, 0, 1], 0], ![![0, 0, 1, 0], ![0, 0, 0, -1], 0, 0],
    ![![0, 0, 0, 1], 0, 0, 0]]

/-- The derivative with respect to `θ`. -/
def extDer : Fin 4 → Fin 4 → ℤ := ![0, ![1, 0, 0, 0], 0, ![0, 0, 1, 0]]

variable {n : ℕ} (A : WeightedAlgebra n)

/-- The structure constants of the tensor product. -/
def adjoinMul (b c a : Fin A.size × Fin 4) : ℝ :=
  (-1) ^ (extDegree b.2 * A.degree c.1) * A.mul b.1 c.1 a.1 * extMul b.2 c.2 a.2

theorem degree_extMul : ∀ {κ l μ : Fin 4}, extMul κ l μ ≠ 0 →
    extDegree κ + extDegree l = extDegree μ := by
  decide

theorem neg_one_zpow_eq_ite (z : ℤ) : (-1 : ℝ) ^ z = ((if Even z then 1 else -1 : ℤ) : ℝ) := by
  split_ifs with h
  · simp [h.neg_one_zpow]
  · simp [(Int.not_even_iff_odd.mp h).neg_one_zpow]

theorem neg_one_zpow_mul_self (z : ℤ) : (-1 : ℝ) ^ z * (-1) ^ z = 1 := by
  rw [← zpow_add₀ (by norm_num), Even.neg_one_zpow ⟨_, rfl⟩]

theorem extMul_swap (κ l μ : Fin 4) :
    (extMul l κ μ : ℝ) = (-1) ^ (extDegree κ * extDegree l) * extMul κ l μ := by
  have h : ∀ κ l μ, extMul l κ μ = (if Even (extDegree κ * extDegree l) then 1 else -1) *
      extMul κ l μ := by decide
  rw [neg_one_zpow_eq_ite, h κ l μ]
  push_cast
  rfl

theorem adjoinMul_swap (b c a : Fin A.size × Fin 4) : A.adjoinMul c b a =
    (-1) ^ ((A.degree b.1 + extDegree b.2) * (A.degree c.1 + extDegree c.2)) *
      A.adjoinMul b c a := by
  have h : (-1 : ℝ) ^ (extDegree c.2 * A.degree b.1) * (-1) ^ (A.degree b.1 * A.degree c.1) *
      (-1) ^ (extDegree b.2 * extDegree c.2) =
        (-1) ^ ((A.degree b.1 + extDegree b.2) * (A.degree c.1 + extDegree c.2)) *
          (-1) ^ (extDegree b.2 * A.degree c.1) := by
    rw [← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    refine neg_one_zpow_congr ?_
    push_cast
    generalize (A.degree b.1 : ZMod 2) = x
    generalize (A.degree c.1 : ZMod 2) = y
    generalize (extDegree b.2 : ZMod 2) = z
    generalize (extDegree c.2 : ZMod 2) = w
    revert x y z w
    decide
  rw [adjoinMul, adjoinMul, A.mul_swap b.1 c.1, extMul_swap b.2 c.2]
  linear_combination A.mul b.1 c.1 a.1 * extMul b.2 c.2 a.2 * h

theorem adjoinMul_assoc (b c d a : Fin A.size × Fin 4) :
    ∑ e, ∑ ε, A.adjoinMul b c (e, ε) * A.adjoinMul (e, ε) d a =
      ∑ e, ∑ ε, A.adjoinMul c d (e, ε) * A.adjoinMul b (e, ε) a := by
  have h0 : ∀ κ l δ μ, ∑ ε, extMul κ l ε * extMul ε δ μ = ∑ ε, extMul l δ ε * extMul κ ε μ := by
    decide
  have h1 : ∀ κ l ε, extMul κ l ε = 0 ∨ extDegree κ + extDegree l = extDegree ε := by decide
  have hl : ∀ e ε, A.adjoinMul b c (e, ε) * A.adjoinMul (e, ε) d a =
      (-1) ^ (extDegree b.2 * A.degree c.1 + (extDegree b.2 + extDegree c.2) * A.degree d.1) *
        ((A.mul b.1 c.1 e * A.mul e d.1 a.1) * (extMul b.2 c.2 ε * extMul ε d.2 a.2 : ℤ)) :=
    fun e ε => by
      rcases h1 b.2 c.2 ε with h | h
      · simp [adjoinMul, h]
      · rw [zpow_add₀ (by norm_num), h]
        simp only [adjoinMul]
        push_cast
        ring
  have hr : ∀ e ε, A.adjoinMul c d (e, ε) * A.adjoinMul b (e, ε) a =
      (-1) ^ (extDegree b.2 * A.degree c.1 + (extDegree b.2 + extDegree c.2) * A.degree d.1) *
        ((A.mul c.1 d.1 e * A.mul b.1 e a.1) * (extMul c.2 d.2 ε * extMul b.2 ε a.2 : ℤ)) :=
    fun e ε => by
      by_cases h : A.mul c.1 d.1 e = 0
      · simp [adjoinMul, h]
      · have h' : extDegree b.2 * A.degree c.1 + (extDegree b.2 + extDegree c.2) * A.degree d.1 =
            extDegree c.2 * A.degree d.1 + extDegree b.2 * A.degree e := by
          rw [← A.degree_mul _ _ _ h]
          ring
        rw [h', zpow_add₀ (by norm_num)]
        simp only [adjoinMul]
        push_cast
        ring
  simp only [hl, hr, ← mul_sum, ← Int.cast_sum, h0, ← sum_mul, A.mul_assoc]

/-- The element `f κ` of the tensor product. -/
def adjoinElement (f : Fin A.size → ℝ) (κ : Fin 4) (b : Fin A.size × Fin 4) : ℝ :=
  f b.1 * if b.2 = κ then 1 else 0

/-- The multiplication with `f κ` from the left. -/
theorem sum_adjoinElement_mul (f : Fin A.size → ℝ) (κ : Fin 4) (b a : Fin A.size × Fin 4) :
    ∑ g, ∑ γ, A.adjoinElement f κ (g, γ) * A.adjoinMul (g, γ) b a =
      (-1) ^ (extDegree κ * A.degree b.1) * (∑ g, f g * A.mul g b.1 a.1) * extMul κ b.2 a.2 := by
  have h : ∀ g, ∑ γ, A.adjoinElement f κ (g, γ) * A.adjoinMul (g, γ) b a =
      f g * A.adjoinMul (g, κ) b a := fun g => by simp [adjoinElement]
  rw [sum_congr rfl fun g _ => h g]
  simp only [adjoinMul, mul_sum, sum_mul]
  exact sum_congr rfl fun g _ => by ring

/-- The pairing of the tensor product. -/
theorem sum_adjoinMul_mul_counit (b c : Fin A.size × Fin 4) :
    ∑ e, ∑ ε, A.adjoinMul b c (e, ε) * A.adjoinElement A.counit 3 (e, ε) =
      (-1) ^ (extDegree b.2 * A.degree c.1) * (∑ e, A.mul b.1 c.1 e * A.counit e) *
        extMul b.2 c.2 3 := by
  have h : ∀ e, ∑ ε, A.adjoinMul b c (e, ε) * A.adjoinElement A.counit 3 (e, ε) =
      A.adjoinMul b c (e, 3) * A.counit e := fun g => by simp [adjoinElement]
  rw [sum_congr rfl fun g _ => h g]
  simp only [adjoinMul, mul_sum, sum_mul]
  exact sum_congr rfl fun g _ => by ring

/-- The pairing of the tensor product is orthonormal up to order. -/
theorem adjoin_counit_mul (a c : Fin A.size × Fin 4) :
    ∑ b, ∑ β, (∑ e, ∑ ε, A.adjoinMul (b, β) a (e, ε) * A.adjoinElement A.counit 3 (e, ε)) *
      (∑ e, ∑ ε, A.adjoinMul (b, β) c (e, ε) * A.adjoinElement A.counit 3 (e, ε)) =
        if a = c then 1 else 0 := by
  have h : ∀ μ l, ∑ β, extMul β μ 3 * extMul β l 3 = if μ = l then 1 else 0 := by decide
  simp only [sum_adjoinMul_mul_counit]
  rw [sum_comm]
  have e : ∀ β, ∑ b, (-1) ^ (extDegree β * A.degree a.1) * (∑ e, A.mul b a.1 e * A.counit e) *
      (extMul β a.2 3 : ℝ) * ((-1) ^ (extDegree β * A.degree c.1) *
        (∑ e, A.mul b c.1 e * A.counit e) * extMul β c.2 3) =
      if a.1 = c.1 then ((extMul β a.2 3 * extMul β c.2 3 : ℤ) : ℝ) else 0 := fun β => by
    have hs := congrArg ((-1 : ℝ) ^ (extDegree β * A.degree a.1) *
      (-1) ^ (extDegree β * A.degree c.1) * (extMul β a.2 3 * extMul β c.2 3 : ℤ) * ·)
        (A.counit_mul a.1 c.1)
    beta_reduce at hs
    rw [mul_sum] at hs
    refine (sum_congr rfl fun b _ => ?_).trans (hs.trans ?_)
    · push_cast
      ring
    · split_ifs with h1
      · rw [h1, neg_one_zpow_mul_self, _root_.one_mul, mul_one]
      · rw [mul_zero]
  rw [sum_congr rfl fun β _ => e β]
  split_ifs with h1 h2 h2
  · rw [← Int.cast_sum, h, if_pos (congrArg Prod.snd h2), Int.cast_one]
  · rw [← Int.cast_sum, h, if_neg fun h3 => h2 (Prod.ext h1 h3), Int.cast_zero]
  · exact absurd (congrArg Prod.fst h2) h1
  · exact sum_const_zero

/-- The elements of degree one of the tensor product. -/
def adjoinGen : Fin (n + 1) → Fin A.size × Fin 4 → ℝ :=
  Fin.snoc (α := fun _ => Fin A.size × Fin 4 → ℝ) (fun i => A.adjoinElement (A.gen i) 0)
    (A.adjoinElement A.one 1)

/-- The multiplication with an old element of degree one. -/
theorem sum_adjoinGen_castSucc (i : Fin n) (b a : Fin A.size × Fin 4) :
    ∑ g, ∑ γ, A.adjoinGen i.castSucc (g, γ) * A.adjoinMul (g, γ) b a =
      A.linearConst i b.1 a.1 * if b.2 = a.2 then 1 else 0 := by
  have h : ∀ κ μ, extMul 0 κ μ = if κ = μ then 1 else 0 := by decide
  simp only [adjoinGen, Fin.snoc_castSucc]
  rw [sum_adjoinElement_mul, h]
  simp [extDegree, linearConst]

/-- The multiplication with the new element of degree one. -/
theorem sum_adjoinGen_last (b a : Fin A.size × Fin 4) :
    ∑ g, ∑ γ, A.adjoinGen (Fin.last n) (g, γ) * A.adjoinMul (g, γ) b a =
      if b.1 = a.1 then A.parity b.1 * extMul 1 b.2 a.2 else 0 := by
  simp only [adjoinGen, Fin.snoc_last]
  rw [sum_adjoinElement_mul, A.one_mul]
  split_ifs with h h' h'
  · simp [extDegree, parity]
  · exact absurd h.symm h'
  · exact absurd h'.symm h
  · simp

theorem parity_mul_self (b : Fin A.size) : A.parity b * A.parity b = 1 :=
  neg_one_zpow_mul_self _

/-- The multiplication with an element of degree one changes the sign. -/
theorem linearConst_mul_parity (i : Fin n) (b a : Fin A.size) :
    A.linearConst i b a * A.parity b = -(A.parity a * A.linearConst i b a) := by
  rw [linearConst, sum_mul, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : A.gen i g * A.mul g b a = 0
  · simp [h]
  · rw [parity, parity, ← A.degree_mul _ _ _ (right_ne_zero_of_mul h),
      A.degree_gen _ _ (left_ne_zero_of_mul h), zpow_add₀ (by norm_num)]
    ring

/-- The multiplication with a combination of the elements of degree one. -/
def adjoinSymbol (x : Fin (n + 1) → ℝ) (v : Fin A.size × Fin 4 → ℝ) (a : Fin A.size × Fin 4) : ℝ :=
  ∑ i, x i * ∑ b, ∑ β, (∑ g, ∑ γ, A.adjoinGen i (g, γ) * A.adjoinMul (g, γ) (b, β) a) * v (b, β)

theorem adjoinSymbol_apply (x : Fin (n + 1) → ℝ) (v : Fin A.size × Fin 4 → ℝ)
    (a : Fin A.size × Fin 4) : A.adjoinSymbol x v a =
      ∑ i, x (Fin.castSucc i) * ∑ b, A.linearConst i b a.1 * v (b, a.2) +
        x (Fin.last n) * (A.parity a.1 * ∑ β, extMul 1 β a.2 * v (a.1, β)) := by
  rw [adjoinSymbol, Fin.sum_univ_castSucc]
  simp only [sum_adjoinGen_castSucc, sum_adjoinGen_last]
  refine congrArg₂ _ (sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun b _ => ?_))
    (congrArg _ ?_)
  · simp
  · rw [sum_eq_single a.1 (fun b _ hb => by simp [hb]) (by simp)]
    simp [mul_sum, _root_.mul_assoc]

/-- The symbols of the tensor product are contractible. -/
theorem exists_adjoinSymbol_contraction {x : Fin (n + 1) → ℝ} (hx : x ≠ 0) :
    ∃ K : (Fin A.size × Fin 4 → ℝ) →ₗ[ℝ] Fin A.size × Fin 4 → ℝ, ∀ v a,
      A.adjoinSymbol x (K v) a + K (A.adjoinSymbol x v) a = v a := by
  simp only [adjoinSymbol_apply, funext (A.adjoinSymbol_apply x _)]
  by_cases ht : x (Fin.last n) = 0
  · obtain ⟨K, hK⟩ := A.exists_contraction (fun i => x i.castSucc) fun h => hx (funext fun i =>
      Fin.lastCases ht (fun i => congrFun h i) i)
    refine ⟨LinearMap.pi fun a => (LinearMap.proj a.1).comp (K.comp (LinearMap.pi fun b =>
      LinearMap.proj (b, a.2))), fun v a => ?_⟩
    refine Eq.trans ?_ (hK (fun b => v (b, a.2)) a.1)
    simp only [ht, zero_mul, add_zero]
    rfl
  · have h : ∀ l μ, ∑ κ, (extMul 1 κ μ * extDer l κ + extDer κ μ * extMul 1 l κ) =
        if l = μ then 1 else 0 := by decide
    let t := x (Fin.last n)
    refine ⟨LinearMap.pi fun a => t⁻¹ • A.parity a.1 • ∑ κ, (extDer κ a.2 : ℝ) •
      LinearMap.proj (a.1, κ), fun v a => ?_⟩
    simp only [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      smul_eq_mul]
    have h1 : ∑ i, x (Fin.castSucc i) * ∑ b, A.linearConst i b a.1 *
        (t⁻¹ * (A.parity b * ∑ κ, extDer κ a.2 * v (b, κ))) =
          -(t⁻¹ * (A.parity a.1 * ∑ κ, extDer κ a.2 *
            ∑ i, x (Fin.castSucc i) * ∑ b, A.linearConst i b a.1 * v (b, κ))) := by
      simp only [mul_sum, ← sum_neg_distrib]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun b _ => sum_congr rfl fun κ _ => ?_
      linear_combination x i.castSucc * t⁻¹ * extDer κ a.2 * v (b, κ) *
        A.linearConst_mul_parity i b a.1
    have h2 : t * (A.parity a.1 * ∑ β, extMul 1 β a.2 *
        (t⁻¹ * (A.parity a.1 * ∑ κ, extDer κ β * v (a.1, κ)))) +
          t⁻¹ * (A.parity a.1 * ∑ κ, extDer κ a.2 *
            (t * (A.parity a.1 * ∑ β, extMul 1 β κ * v (a.1, β)))) = v a := by
      have e : ∀ l, ∑ κ, ((extMul 1 κ a.2 * extDer l κ + extDer κ a.2 * extMul 1 l κ : ℤ) : ℝ) *
          v (a.1, l) = if l = a.2 then v (a.1, l) else 0 := fun l => by
        rw [← sum_mul, ← Int.cast_sum, h]
        split_ifs <;> simp
      refine Eq.trans ?_ ((sum_congr rfl fun l _ => e l).trans
        ((sum_ite_eq' univ a.2 fun l => v (a.1, l)).trans (if_pos (mem_univ _))))
      rw [sum_comm]
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun κ _ => sum_congr rfl fun l _ => ?_
      push_cast
      linear_combination (extMul 1 κ a.2 * extDer l κ + extDer κ a.2 * extMul 1 l κ) * v (a.1, l) *
        (A.parity a.1 * A.parity a.1 * mul_inv_cancel₀ ht + A.parity_mul_self a.1)
    simp only [mul_add, sum_add_distrib]
    linear_combination h1 + h2

theorem adjoinElement_ne_zero {f : Fin A.size → ℝ} {κ : Fin 4} {b : Fin A.size × Fin 4}
    (h : A.adjoinElement f κ b ≠ 0) : f b.1 ≠ 0 ∧ b.2 = κ :=
  ⟨left_ne_zero_of_mul h, by_contra fun h' => right_ne_zero_of_mul h (if_neg h')⟩

theorem adjoin_one_mul (b a : Fin A.size × Fin 4) :
    ∑ g, ∑ γ, A.adjoinElement A.one 0 (g, γ) * A.adjoinMul (g, γ) b a = if a = b then 1 else 0 := by
  have h : ∀ κ μ, extMul 0 κ μ = if μ = κ then 1 else 0 := by decide
  simp only [sum_adjoinElement_mul, A.one_mul, h, Prod.ext_iff]
  by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2 <;> simp [h1, h2, extDegree]

theorem adjoinGen_ne_zero {i : Fin (n + 1)} {b : Fin A.size × Fin 4} (h : A.adjoinGen i b ≠ 0) :
    A.degree b.1 + extDegree b.2 = 1 ∧ A.weight b.1 = -1 := by
  refine Fin.lastCases (fun h => ?_) (fun i h => ?_) i h
  · rw [adjoinGen, Fin.snoc_last] at h
    obtain ⟨h1, h2⟩ := A.adjoinElement_ne_zero h
    rw [A.degree_one _ h1, A.weight_one _ h1, h2]
    exact ⟨rfl, rfl⟩
  · rw [adjoinGen, Fin.snoc_castSucc] at h
    obtain ⟨h1, h2⟩ := A.adjoinElement_ne_zero h
    rw [A.degree_gen _ _ h1, A.weight_gen _ _ h1, h2]
    exact ⟨rfl, rfl⟩

/-- **The tensor product** of a weighted algebra with the exterior algebra on `θ` and `ξ`, with `θ`
as the element of degree one for the new last coordinate. -/
def adjoin : WeightedAlgebra (n + 1) where
  size := A.size * 4
  degree b := A.degree (finProdFinEquiv.symm b).1 + extDegree (finProdFinEquiv.symm b).2
  weight b := A.weight (finProdFinEquiv.symm b).1
  mul b c a :=
    A.adjoinMul (finProdFinEquiv.symm b) (finProdFinEquiv.symm c) (finProdFinEquiv.symm a)
  one b := A.adjoinElement A.one 0 (finProdFinEquiv.symm b)
  gen i b := A.adjoinGen i (finProdFinEquiv.symm b)
  counit b := A.adjoinElement A.counit 3 (finProdFinEquiv.symm b)
  degree_mul b c a h := by
    rw [← A.degree_mul _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul h)),
      ← degree_extMul (Int.cast_ne_zero.1 (right_ne_zero_of_mul h))]
    ring
  weight_mul b c a h := A.weight_mul _ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  mul_swap b c a := A.adjoinMul_swap _ _ _
  mul_assoc b c d a := by
    simp only [← finProdFinEquiv.sum_comp, Equiv.symm_apply_apply, Fintype.sum_prod_type]
    exact A.adjoinMul_assoc _ _ _ _
  one_mul b a := by
    simp only [← finProdFinEquiv.sum_comp, Equiv.symm_apply_apply, Fintype.sum_prod_type]
    refine (A.adjoin_one_mul _ _).trans ?_
    simp only [finProdFinEquiv.symm.apply_eq_iff_eq]
  degree_one b h := by
    obtain ⟨h1, h2⟩ := A.adjoinElement_ne_zero h
    rw [A.degree_one _ h1, h2]
    rfl
  weight_one b h := A.weight_one _ (A.adjoinElement_ne_zero h).1
  degree_gen i b h := (A.adjoinGen_ne_zero h).1
  weight_gen i b h := (A.adjoinGen_ne_zero h).2
  degree_counit a h := by
    obtain ⟨h1, h2⟩ := A.adjoinElement_ne_zero h
    rw [A.degree_counit _ h1, h2]
    rfl
  weight_counit a h := A.weight_counit _ (A.adjoinElement_ne_zero h).1
  counit_mul a c := by
    simp only [← finProdFinEquiv.sum_comp, Equiv.symm_apply_apply, Fintype.sum_prod_type]
    refine (A.adjoin_counit_mul _ _).trans ?_
    simp only [finProdFinEquiv.symm.apply_eq_iff_eq]
  exists_contraction x hx := by
    obtain ⟨K, hK⟩ := A.exists_adjoinSymbol_contraction hx
    let L : (Fin (A.size * 4) → ℝ) ≃ₗ[ℝ] Fin A.size × Fin 4 → ℝ :=
      LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv
    have hS : ∀ (v : Fin (A.size * 4) → ℝ) a, ∑ i, x i * ∑ b, (∑ g, A.adjoinGen i
        (finProdFinEquiv.symm g) * A.adjoinMul (finProdFinEquiv.symm g) (finProdFinEquiv.symm b)
          (finProdFinEquiv.symm a)) * v b = A.adjoinSymbol x (L v) (finProdFinEquiv.symm a) :=
      fun v a => by
        simp only [← finProdFinEquiv.sum_comp, Equiv.symm_apply_apply, Fintype.sum_prod_type]
        rfl
    refine ⟨L.symm.toLinearMap.comp (K.comp L.toLinearMap), fun v a => ?_⟩
    refine Eq.trans ?_ ((hK (L v) (finProdFinEquiv.symm a)).trans
      (congrArg v (finProdFinEquiv.apply_symm_apply a)))
    refine congrArg₂ _ ((hS _ a).trans (congrArg (A.adjoinSymbol x · _) ?_))
      (congrArg (K · _) (funext fun p => (hS v _).trans ?_))
    · exact L.apply_symm_apply _
    · rw [Equiv.symm_apply_apply]

/-- A sum over the basis of the tensor product. -/
theorem sum_adjoin (f : Fin A.size × Fin 4 → ℝ) :
    ∑ b : Fin A.adjoin.size, f (finProdFinEquiv.symm b) = ∑ b, ∑ β, f (b, β) :=
  (finProdFinEquiv.symm.sum_comp f).trans (Fintype.sum_prod_type f)

end BVTheory.WeightedAlgebra
