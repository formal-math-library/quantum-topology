/-
The Segal-Sugawara operators of currents on a smooth module.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.DualBasis
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Segal–Sugawara operators

Currents of level `ℓ` for a Lie algebra with an invariant form `κ` are operators `J m x` with
`[J m x, J n y] = J (m + n) [x, y] + m ℓ κ(x, y) δ`, smooth when every vector is killed by all
modes of large index.  For a basis and its dual basis the normally ordered sums
`T n = ∑ :J p (b i) J (n - p) (b' i):` are defined, and if the Casimir acts on the Lie algebra by
`2h` then `[T n, J m x] = -2m(ℓ + h) J (n + m) x`.

## Main definitions

* `LieAlgebra.Currents`: smooth currents of a given level.
* `LieAlgebra.Currents.pairMode`, `LieAlgebra.Currents.orderedPair`: the bilinear expressions.
* `LieAlgebra.Currents.sugawaraSum`: the operator `T n`.

## Main results

* `LieAlgebra.Currents.sugawaraSum_commutator`.
-/

open Module Finset

noncomputable section

namespace LieAlgebra

variable {k g M : Type*} [Field k] [LieRing g] [LieAlgebra k g] [AddCommGroup M] [Module k M]

/-- Smooth currents of level `ℓ`: the modes `x ⊗ t ^ m` of a module of level `ℓ` on which every
vector is killed by the modes of large index. They are the smooth modules of level `ℓ` over the
affine Lie algebra: `LieAlgebra.Currents.bijective_currents`. -/
structure Currents (κ : LinearMap.BilinForm k g) (ℓ : k) (M : Type*) [AddCommGroup M]
    [Module k M] where
  /-- The mode of index `m` of an element. -/
  mode : ℤ → g →ₗ[k] Module.End k M
  /-- The commutation relations of the currents. -/
  commutator : ∀ m n x y, mode m x * mode n y - mode n y * mode m x =
    mode (m + n) ⁅x, y⁆ + (if m + n = 0 then (m : k) * (ℓ * κ x y) else 0) • 1
  /-- Every vector is killed by the modes of large index. -/
  smooth : ∀ v, ∃ N : ℤ, ∀ m, N ≤ m → ∀ x, mode m x v = 0

/-- A shift of a function which is `0` far to the left and `C` far to the right changes its sum
over a window by a multiple of `C`. -/
theorem sum_Icc_add_natCast {A : Type*} [AddCommGroup A] (f : ℤ → A) (C : A) {a₀ b₀ a b : ℤ}
    (hl : ∀ p < a₀, f p = 0) (hr : ∀ p > b₀, f p = C) :
    ∀ s : ℕ, a + s ≤ a₀ → b₀ ≤ b → a ≤ b + 1 →
      ∑ p ∈ Icc a b, f (p + s) = (∑ p ∈ Icc a b, f p) + s • C := by
  intro s
  induction s with
  | zero => intros; simp
  | succ s ih =>
    intro ha hb hab
    push_cast at ha
    have h := ih (by omega) hb hab
    have step : (∑ p ∈ Icc a b, f (p + (s + 1 : ℤ))) + f (a + s) =
        (∑ p ∈ Icc a b, f (p + s)) + f (b + 1 + s) := by
      have e1 : ∑ p ∈ Icc a b, f (p + (s + 1 : ℤ)) = ∑ p ∈ Icc (a + 1) (b + 1), f (p + s) := by
        refine Finset.sum_nbij' (fun p => p + 1) (fun p => p - 1) ?_ ?_ (fun p _ => by ring)
          (fun p _ => by ring) fun p _ => congrArg f (by ring)
        · intro p hp
          simp only [mem_Icc] at hp ⊢
          omega
        · intro p hp
          simp only [mem_Icc] at hp ⊢
          omega
      rw [e1, add_comm, add_comm (∑ p ∈ Icc a b, f (p + (s : ℤ))) (f (b + 1 + s)),
        ← Finset.sum_insert (s := Icc (a + 1) (b + 1)) (a := a) (f := fun p => f (p + s))
          (by simp),
        ← Finset.sum_insert (s := Icc a b) (a := b + 1) (f := fun p => f (p + s)) (by simp)]
      exact Finset.sum_congr (by ext p; simp; omega) fun _ _ => rfl
    rw [hl (a + s) (by omega), add_zero, hr (b + 1 + s) (by omega), h] at step
    rw [Nat.cast_succ, step, succ_nsmul, add_assoc]

/-- A shift of a function which is `0` far to the left and `C` far to the right changes its sum
over a wide window by the shift times `C`. -/
theorem sum_Icc_add {A : Type*} [AddCommGroup A] (f : ℤ → A) (C : A) {a₀ b₀ a b : ℤ}
    (hl : ∀ p < a₀, f p = 0) (hr : ∀ p > b₀, f p = C) (m : ℤ) (ha : a + |m| ≤ a₀)
    (hb : b₀ + |m| ≤ b) (hab : a ≤ b + 1) :
    ∑ p ∈ Icc a b, f (p + m) = (∑ p ∈ Icc a b, f p) + m • C := by
  obtain ⟨s, rfl | rfl⟩ := m.eq_nat_or_neg
  · rw [natCast_zsmul]
    simp only [Nat.abs_cast] at ha hb
    exact sum_Icc_add_natCast f C hl hr s ha (by omega) hab
  · simp only [abs_neg, Nat.abs_cast] at ha hb
    have h := sum_Icc_add_natCast (fun p => f (p + -(s : ℤ))) C (a₀ := a₀ + s) (b₀ := b₀ + s)
      (a := a) (b := b) (fun p hp => hl _ (by omega)) (fun p hp => hr _ (by omega)) s (by omega)
      hb hab
    simp only [add_neg_cancel_right] at h
    rw [h, neg_zsmul, natCast_zsmul, add_neg_cancel_right]

namespace Currents

variable {κ : LinearMap.BilinForm k g} {ℓ : k} (J : Currents κ ℓ M)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (hκ : κ.Nondegenerate) (b : Basis ι k g)

/-- The product of two modes summed over a basis and its dual basis. -/
def pairMode (p q : ℤ) : Module.End k M :=
  ∑ i, J.mode p (b i) * J.mode q (κ.dualBasis hκ b i)

/-- The product of two modes twisted by a bracket, `∑ J p (b i) J q [b' i, x]`. -/
def lieMode (x : g) (p q : ℤ) : Module.End k M :=
  ∑ i, J.mode p (b i) * J.mode q ⁅κ.dualBasis hκ b i, x⁆

/-- The product of two modes as a bilinear map. -/
def mulModes (p q : ℤ) : g →ₗ[k] g →ₗ[k] Module.End k M :=
  (LinearMap.mul k (Module.End k M)).compl₁₂ (J.mode p) (J.mode q)

/-- Two modes in either order differ by the bracket. -/
theorem mode_mul (m n : ℤ) (x y : g) :
    J.mode m x * J.mode n y = J.mode n y * J.mode m x + (J.mode (m + n) ⁅x, y⁆ +
      (if m + n = 0 then (m : k) * (ℓ * κ x y) else 0) • 1) := by
  rw [← J.commutator m n x y]
  abel

/-- The constant subtracted in normal order. -/
def orderConstant (ι : Type*) [Fintype ι] (ℓ : k) (n p : ℤ) : k :=
  if n = 0 ∧ 0 < p then (p : k) * (ℓ * Fintype.card ι) else 0

/-- The normally ordered product `:J p J (n - p):` summed over a basis and its dual basis. -/
def orderedPair (n p : ℤ) : Module.End k M :=
  J.pairMode hκ b p (n - p) - orderConstant ι ℓ n p • 1

/-- The product of two modes is a normally ordered product plus a constant. -/
theorem pairMode_eq_orderedPair (n p : ℤ) :
    J.pairMode hκ b p (n - p) = J.orderedPair hκ b n p + orderConstant ι ℓ n p • 1 := by
  rw [orderedPair, sub_add_cancel]

/-- A product whose right factor kills a vector kills it. -/
theorem pairMode_apply_eq_zero {v : M} {p q : ℤ} (h : ∀ x, J.mode q x v = 0) :
    J.pairMode hκ b p q v = 0 := by
  simp [pairMode, LinearMap.sum_apply, Module.End.mul_apply, h]

/-- A bound for the modes killing a vector can be taken non-negative. -/
theorem exists_bound (v : M) :
    ∃ N : ℤ, 0 ≤ N ∧ ∀ m, N ≤ m → ∀ x, J.mode m x v = 0 := by
  obtain ⟨N, hN⟩ := J.smooth v
  exact ⟨max N 0, le_max_right _ _, fun m hm => hN m ((le_max_left _ _).trans hm)⟩

/-- The commutator of a product of two modes with a mode. -/
theorem pairMode_commutator (hs : κ.IsSymm) (hi : κ.lieInvariant g) (p q m : ℤ) (x : g) :
    J.pairMode hκ b p q * J.mode m x - J.mode m x * J.pairMode hκ b p q =
      J.lieMode hκ b x p (q + m) - J.lieMode hκ b x (p + m) q +
        ((if q + m = 0 then (q : k) * ℓ else 0) • J.mode p x +
          (if p + m = 0 then (p : k) * ℓ else 0) • J.mode q x) := by
  set b' := κ.dualBasis hκ b
  have hterm : ∀ i, J.mode p (b i) * J.mode q (b' i) * J.mode m x -
      J.mode m x * (J.mode p (b i) * J.mode q (b' i)) =
      J.mode p (b i) * J.mode (q + m) ⁅b' i, x⁆ + J.mode (p + m) ⁅b i, x⁆ * J.mode q (b' i) +
        ((if q + m = 0 then (q : k) * ℓ else 0) • κ (b' i) x • J.mode p (b i) +
          (if p + m = 0 then (p : k) * ℓ else 0) • κ (b i) x • J.mode q (b' i)) := fun i => by
    have key : ∀ u w z : Module.End k M, u * w * z - z * (u * w) =
        u * (w * z - z * w) + (u * z - z * u) * w := fun u w z => by noncomm_ring
    rw [key, J.commutator, J.commutator, mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc,
      one_mul, smul_smul, smul_smul]
    have hif : ∀ (P : Prop) [Decidable P] (u w : k),
        (if P then u * (ℓ * w) else 0) = (if P then u * ℓ else 0) * w :=
      fun P _ u w => by split_ifs <;> ring
    simp only [hif]
    abel
  have hR : ∑ i, J.mode (p + m) ⁅b i, x⁆ * J.mode q (b' i) = -J.lieMode hκ b x (p + m) q := by
    have hskew : ∀ i, J.mode (p + m) ⁅b i, x⁆ = -J.mode (p + m) ⁅x, b i⁆ := fun i => by
      rw [← map_neg, lie_skew]
    simp only [hskew, neg_mul, Finset.sum_neg_distrib]
    have h := LinearMap.BilinForm.sum_lie_apply_dualBasis hκ hi b (J.mulModes (p + m) q) x
    simp only [mulModes, LinearMap.compl₁₂_apply, LinearMap.mul_apply'] at h
    rw [h, lieMode, neg_neg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_neg, ← map_neg, lie_skew]
  have h1 : ∑ i, κ (b' i) x • J.mode p (b i) = J.mode p x := by
    simp only [← map_smul, ← map_sum]
    rw [LinearMap.BilinForm.sum_dualBasis_apply_smul]
  have h2 : ∑ i, κ (b i) x • J.mode q (b' i) = J.mode q x := by
    simp only [hs.eq (b _) x, ← map_smul, ← map_sum]
    rw [LinearMap.BilinForm.sum_apply_smul_dualBasis]
  simp only [pairMode, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, h1, h2, hR, lieMode, b']
  abel

/-- A twisted product whose right index is large kills a vector. -/
theorem lieMode_apply_eq_zero {v : M} {x : g} {p q : ℤ} (h : ∀ y, J.mode q y v = 0) :
    J.lieMode hκ b x p q v = 0 := by
  simp [lieMode, LinearMap.sum_apply, Module.End.mul_apply, h]

variable [CharZero k]

/-- The two orders of a product summed over dual bases differ by a constant. -/
theorem pairMode_comm (hs : κ.IsSymm) (p q : ℤ) :
    J.pairMode hκ b p q = J.pairMode hκ b q p +
      (if p + q = 0 then (p : k) * (ℓ * Fintype.card ι) else 0) • 1 := by
  simp only [pairMode]
  have h := LinearMap.BilinForm.sum_apply_dualBasis_comm hκ hs b (J.mulModes q p)
  simp only [mulModes, LinearMap.compl₁₂_apply, LinearMap.mul_apply'] at h
  rw [h]
  simp only [J.mode_mul p q, Finset.sum_add_distrib, ← map_sum,
    LinearMap.BilinForm.sum_lie_dualBasis_self hκ hs b, map_zero, zero_add, ← Finset.sum_smul]
  congr 2
  split_ifs with hpq
  · rw [← Finset.mul_sum, ← Finset.mul_sum,
      LinearMap.BilinForm.sum_apply_dualBasis_self hκ hs b]
  · exact Finset.sum_const_zero

/-- Normally ordered products are supported in a window. -/
theorem orderedPair_apply_eq_zero (hs : κ.IsSymm) {v : M} {N : ℤ} (hN : 0 ≤ N)
    (hv : ∀ m, N ≤ m → ∀ x, J.mode m x v = 0) {n p : ℤ} (h : p ≤ n - N ∨ N ≤ p) :
    J.orderedPair hκ b n p v = 0 := by
  rcases h with h | h
  · have hc : orderConstant ι ℓ n p = 0 := if_neg (by rintro ⟨rfl, hp⟩; omega)
    simp [orderedPair, hc, J.pairMode_apply_eq_zero hκ b (hv (n - p) (by omega))]
  · rw [orderedPair, J.pairMode_comm hκ b hs, add_sub_cancel p n]
    have hc : orderConstant ι ℓ n p = if n = 0 then (p : k) * (ℓ * Fintype.card ι) else 0 := by
      rw [orderConstant]
      rcases eq_or_ne p 0 with rfl | hp
      · simp
      · have : 0 < p := by omega
        simp [this]
    rw [hc, add_sub_cancel_right, J.pairMode_apply_eq_zero hκ b (hv p h)]

/-- A vector has only finitely many non-zero normally ordered products of given total index. -/
theorem finite_support_orderedPair (hs : κ.IsSymm) (n : ℤ) (v : M) :
    (Function.support fun p => J.orderedPair hκ b n p v).Finite := by
  obtain ⟨N, hN, hv⟩ := J.exists_bound v
  refine (Set.finite_Icc (n - N) N).subset fun p hp => Set.mem_Icc.2 ?_
  by_contra h
  exact hp (J.orderedPair_apply_eq_zero hκ b hs hN hv (by omega))

/-- The unnormalised Sugawara operator `T n = ∑ :J p (b i) J (n - p) (b' i):`. -/
def sugawaraSum (hs : κ.IsSymm) (n : ℤ) : Module.End k M where
  toFun v := ∑ᶠ p, J.orderedPair hκ b n p v
  map_add' v w := by
    rw [← finsum_add_distrib (J.finite_support_orderedPair hκ b hs n v)
      (J.finite_support_orderedPair hκ b hs n w)]
    simp
  map_smul' c v := by
    simp only [map_smul, RingHom.id_apply]
    exact (smul_finsum c fun p => J.orderedPair hκ b n p v).symm

/-- The Sugawara operator is the sum over any window containing the support. -/
theorem sugawaraSum_apply_eq_sum (hs : κ.IsSymm) (n : ℤ) {v : M} {N a c : ℤ} (hN : 0 ≤ N)
    (hv : ∀ m, N ≤ m → ∀ x, J.mode m x v = 0) (ha : a ≤ n - N) (hc : N ≤ c) :
    J.sugawaraSum hκ b hs n v = ∑ p ∈ Icc a c, J.orderedPair hκ b n p v :=
  finsum_eq_sum_of_support_subset _ fun p hp => by
    rw [coe_Icc, Set.mem_Icc]
    by_contra h
    exact hp (J.orderedPair_apply_eq_zero hκ b hs hN hv (by omega))

/-- A twisted product whose left index is large multiplies by the Casimir eigenvalue. -/
theorem lieMode_apply_eq_casimir (hs : κ.IsSymm) (hi : κ.lieInvariant g) {h : k}
    (hcas : ∀ y : g, ∑ i, ⁅b i, ⁅κ.dualBasis hκ b i, y⁆⁆ = (2 * h) • y) {v : M} {x : g} {p q : ℤ}
    (hp : ∀ y, J.mode p y v = 0) :
    J.lieMode hκ b x p q v = (2 * h) • J.mode (p + q) x v := by
  set b' := κ.dualBasis hκ b
  have hzero : ∑ i, κ (b i) ⁅b' i, x⁆ = 0 := by
    have hκ' : ∀ i, κ (b i) ⁅b' i, x⁆ = -κ ⁅b' i, b i⁆ x := fun i => by rw [hi, neg_neg]
    simp only [hκ', Finset.sum_neg_distrib, ← LinearMap.sum_apply, ← map_sum]
    have hb : ∑ i, ⁅b' i, b i⁆ = 0 := by
      have hskew : ∀ i, ⁅b' i, b i⁆ = -⁅b i, b' i⁆ := fun i => (lie_skew _ _).symm
      rw [Finset.sum_congr rfl fun i _ => hskew i, Finset.sum_neg_distrib,
        LinearMap.BilinForm.sum_lie_dualBasis_self hκ hs b, neg_zero]
    simp [hb]
  simp only [lieMode, J.mode_mul p q, LinearMap.sum_apply, LinearMap.add_apply,
    Module.End.mul_apply, hp, map_zero, Finset.sum_add_distrib, LinearMap.smul_apply,
    Module.End.one_apply, ← Finset.sum_smul]
  have hscal : (∑ i, if p + q = 0 then (p : k) * (ℓ * κ (b i) ⁅b' i, x⁆) else 0) = 0 := by
    split_ifs
    · rw [← Finset.mul_sum, ← Finset.mul_sum, hzero, mul_zero, mul_zero]
    · exact Finset.sum_const_zero
  rw [hscal, zero_smul, add_zero, ← LinearMap.sum_apply, ← map_sum, hcas, map_smul,
    LinearMap.smul_apply, Finset.sum_const_zero, zero_add]

/-- **The Sugawara operators and the currents**: `[T n, J m x] = -2m(ℓ + h) J (n + m) x`. -/
theorem sugawaraSum_commutator (hs : κ.IsSymm) (hi : κ.lieInvariant g) {h : k}
    (hcas : ∀ y : g, ∑ i, ⁅b i, ⁅κ.dualBasis hκ b i, y⁆⁆ = (2 * h) • y) (n m : ℤ) (x : g) :
    J.sugawaraSum hκ b hs n * J.mode m x - J.mode m x * J.sugawaraSum hκ b hs n =
      (-(2 * (m : k) * (ℓ + h))) • J.mode (n + m) x := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨N₁, hN₁, hv₁⟩ := J.exists_bound v
  obtain ⟨N₂, -, hv₂⟩ := J.exists_bound (J.mode m x v)
  set N := max N₁ N₂
  have hN : 0 ≤ N := hN₁.trans (le_max_left _ _)
  have hv : ∀ q, N ≤ q → ∀ y, J.mode q y v = 0 :=
    fun q hq => hv₁ q ((le_max_left _ _).trans hq)
  have hw : ∀ q, N ≤ q → ∀ y, J.mode q y (J.mode m x v) = 0 :=
    fun q hq => hv₂ q ((le_max_right _ _).trans hq)
  set a := -(|n| + 2 * |m| + N + 1) with ha
  set c := |n| + 2 * |m| + N + 1 with hc
  have hn1 := le_abs_self n
  have hn2 := neg_abs_le n
  have hm1 := le_abs_self m
  have hm2 := neg_abs_le m
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    J.sugawaraSum_apply_eq_sum hκ b hs n hN hw (a := a) (c := c) (by omega) (by omega),
    J.sugawaraSum_apply_eq_sum hκ b hs n hN hv (a := a) (c := c) (by omega) (by omega),
    map_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ p, J.orderedPair hκ b n p (J.mode m x v) -
      J.mode m x (J.orderedPair hκ b n p v) =
      J.lieMode hκ b x p (n + m - p) v - J.lieMode hκ b x (p + m) (n + m - (p + m)) v +
        ((if p = n + m then -((m : k) * ℓ) else 0) • J.mode (n + m) x v +
          (if p = -m then -((m : k) * ℓ) else 0) • J.mode (n + m) x v) := fun p => by
    have h := LinearMap.congr_fun (J.pairMode_commutator hκ b hs hi p (n - p) m x) v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
      LinearMap.smul_apply] at h
    rw [orderedPair, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, Module.End.one_apply, Module.End.one_apply, map_sub, map_smul,
      sub_sub_sub_cancel_right, h, show n + m - (p + m) = n - p by ring,
      show n - p + m = n + m - p by ring]
    congr 2
    · rcases eq_or_ne p (n + m) with rfl | hp
      · rw [if_pos (by ring), if_pos rfl, show n - (n + m) = -m by ring, Int.cast_neg, neg_mul]
      · rw [if_neg (by omega), if_neg hp, zero_smul, zero_smul]
    · rcases eq_or_ne p (-m) with rfl | hp
      · rw [if_pos (by ring), if_pos rfl, show n - -m = n + m by ring, Int.cast_neg, neg_mul]
      · rw [if_neg (by omega), if_neg hp, zero_smul, zero_smul]
  rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.sum_smul, Finset.sum_ite_eq',
    Finset.sum_ite_eq', if_pos (by simp only [mem_Icc]; omega),
    if_pos (by simp only [mem_Icc]; omega),
    sum_Icc_add (fun p => J.lieMode hκ b x p (n + m - p) v) ((2 * h) • J.mode (n + m) x v)
      (a₀ := n + m - N + 1) (b₀ := N)
      (fun p hp => J.lieMode_apply_eq_zero hκ b (hv _ (by omega)))
      (fun p hp => by
        rw [J.lieMode_apply_eq_casimir hκ b hs hi hcas (hv p (by omega)), add_sub_cancel])
      m (by omega) (by omega) (by omega),
    LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul k]
  module

end Currents

end LieAlgebra
