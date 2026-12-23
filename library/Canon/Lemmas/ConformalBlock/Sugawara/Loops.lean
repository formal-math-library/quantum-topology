/-
The Segal-Sugawara operators on smooth modules over the affine Lie algebra of Laurent series.
-/
import Canon.Algebra.Vertex.ConformalBlock
import Canon.Algebra.Vertex.Virasoro.Field
import Canon.Lemmas.ConformalBlock.Integrable.Affine
import Canon.Lemmas.ConformalBlock.Sugawara.Virasoro

/-!
# The Segal–Sugawara operators on smooth modules of the affine algebra

A module of level `ℓ` over the affine algebra on Laurent series is smooth when each vector is
killed by the loops vanishing to high order.  If `ℓ + h ≠ 0` it carries a Virasoro field of
central charge `ℓ d / (ℓ + h)` whose mode `n` acts on loops as `-t ^ (n + 1) d/dt`.

## Main definitions

* `LieAlgebra.AffineLaurent.currents`: the modes of a smooth module.
* `LieAlgebra.AffineLaurent.sugawaraField`: the Virasoro field.

## Main results

* `LieAlgebra.AffineLaurent.sugawara_commutator_loop`: the commutator with every loop.
* `LieAlgebra.AffineLaurent.sugawaraField_mode`: the modes of the field.
-/

open scoped TensorProduct
open HahnSeries Finset VertexOperator

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

open LaurentSeries

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The residue pairing of two monomials. -/
theorem residuePairing_single_single (m n : ℤ) :
    residuePairing ℂ (single m (1 : ℂ)) (single n (1 : ℂ)) = if m + n = 0 then (m : ℂ) else 0 := by
  have hE : eulerOperator ℂ (single m (1 : ℂ)) = single m (m : ℂ) := by
    ext i
    change (i : ℂ) * (single m (1 : ℂ)).coeff i = _
    rcases eq_or_ne i m with rfl | h
    · simp
    · simp [coeff_single_of_ne h]
  change (eulerOperator ℂ (single m (1 : ℂ)) * single n (1 : ℂ)).coeff 0 = _
  rw [hE, single_mul_single, mul_one, coeff_single]
  split_ifs <;> first | rfl | omega

/-- The modes `x ⊗ t ^ m` of a module of level `ℓ`. -/
def modeMap (ρ : LevelModule hκ hκs ℓ M) (m : ℤ) : g →ₗ[ℂ] Module.End ℂ M :=
  ρ.toLieHom.toLinearMap ∘ₗ loop hκ hκs ∘ₗ TensorProduct.mk ℂ (LaurentSeries ℂ) g (single m 1)

/-- A module of level `ℓ` is smooth if each vector is killed by the loops of high order. -/
def IsSmoothModule (ρ : LevelModule hκ hκs ℓ M) : Prop :=
  ∀ v, ∃ N : ℤ, ∀ (c : LaurentSeries ℂ) (x : g), (∀ k < N, c.coeff k = 0) →
    ρ.toLieHom (loop hκ hκs (c ⊗ₜ x)) v = 0

/-- The currents of a smooth module. -/
def currents (ρ : LevelModule hκ hκs ℓ M) (hρ : IsSmoothModule ρ) : Currents κ ℓ M where
  mode := modeMap ρ
  commutator m n x y := by
    change ρ.toLieHom (loop hκ hκs (single m (1 : ℂ) ⊗ₜ x)) *
        ρ.toLieHom (loop hκ hκs (single n (1 : ℂ) ⊗ₜ y)) -
      ρ.toLieHom (loop hκ hκs (single n (1 : ℂ) ⊗ₜ y)) *
        ρ.toLieHom (loop hκ hκs (single m (1 : ℂ) ⊗ₜ x)) = _
    rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, loop_lie_loop,
      residuePairing_single_single, single_mul_single, one_mul, map_add, map_smul, ρ.map_center,
      smul_smul]
    congr 2
    split_ifs <;> ring
  smooth v := by
    obtain ⟨N, hN⟩ := hρ v
    exact ⟨N, fun m hm x => hN _ x fun k hk => coeff_single_of_ne (by omega)⟩

/-- A loop acts on a vector through finitely many modes. -/
theorem loop_apply_eq_sum (ρ : LevelModule hκ hκs ℓ M) {v : M} {c : LaurentSeries ℂ} {x : g}
    {N lo hi : ℤ}
    (hv : ∀ (d : LaurentSeries ℂ), (∀ k < N, d.coeff k = 0) →
      ρ.toLieHom (loop hκ hκs (d ⊗ₜ x)) v = 0)
    (hlo : ∀ k < lo, c.coeff k = 0) (hhi : N ≤ hi + 1) :
    ρ.toLieHom (loop hκ hκs (c ⊗ₜ x)) v = ∑ k ∈ Icc lo hi, c.coeff k • modeMap ρ k x v := by
  set s := ∑ k ∈ Icc lo hi, c.coeff k • single k (1 : ℂ)
  have hs : ∀ j, s.coeff j = if j ∈ Icc lo hi then c.coeff j else 0 := fun j => by
    simp [s, HahnSeries.coeff_sum, coeff_single]
  have h0 := hv (c - s) fun k hk => by
    rw [coeff_sub, hs]
    split_ifs with hmem
    · exact sub_self _
    · rw [sub_zero, hlo k (by simp only [mem_Icc] at hmem; omega)]
  rw [TensorProduct.sub_tmul, map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
  rw [h0]
  simp [s, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', modeMap, LinearMap.sum_apply]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (hκn : κ.Nondegenerate)
  (b : Module.Basis ι ℂ g)

/-- **The Sugawara operators act on loops as the vector fields `-t ^ (n + 1) d/dt`.** -/
theorem sugawara_commutator_loop (ρ : LevelModule hκ hκs ℓ M) (hρ : IsSmoothModule ρ) {h : ℂ}
    (hcas : ∀ y : g, ∑ i, ⁅b i, ⁅κ.dualBasis hκn b i, y⁆⁆ = (2 * h) • y) (hℓ : ℓ + h ≠ 0)
    (n : ℤ) (c : LaurentSeries ℂ) (x : g) :
    (currents ρ hρ).sugawara hκn b hκs h n * ρ.toLieHom (loop hκ hκs (c ⊗ₜ x)) -
        ρ.toLieHom (loop hκ hκs (c ⊗ₜ x)) * (currents ρ hρ).sugawara hκn b hκs h n =
      -ρ.toLieHom (loop hκ hκs ((single n (1 : ℂ) * eulerDerivation ℂ c) ⊗ₜ x)) := by
  refine LinearMap.ext fun v => ?_
  set J := currents ρ hρ
  set L := J.sugawara hκn b hκs h n
  obtain ⟨N₁, hN₁⟩ := hρ v
  obtain ⟨N₂, hN₂⟩ := hρ (L v)
  set hi := |n| + |N₁| + |N₂|
  have := le_abs_self n
  have := neg_abs_le n
  have := le_abs_self N₁
  have := le_abs_self N₂
  have := abs_nonneg N₁
  have := abs_nonneg N₂
  set lo := c.order
  have hlo : ∀ k < lo, c.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_order hk
  have hd : ∀ k, (single n (1 : ℂ) * eulerDerivation ℂ c).coeff (k + n) = (k : ℂ) * c.coeff k :=
    fun k => by
      rw [coeff_single_mul_add, one_mul]
      rfl
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.neg_apply,
    loop_apply_eq_sum ρ (fun d hdd => hN₁ d x hdd) hlo (hi := hi) (by omega),
    loop_apply_eq_sum ρ (fun d hdd => hN₂ d x hdd) hlo (hi := hi) (by omega),
    loop_apply_eq_sum ρ (fun d hdd => hN₁ d x hdd) (lo := lo + n) (hi := hi + n)
      (fun k hk => by
        rw [← sub_add_cancel k n, hd, hlo _ (by omega), mul_zero]) (by omega),
    map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun k => k + n) (fun k => k - n) ?_ ?_ (fun k _ => by ring)
    (fun k _ => by ring) fun k _ => ?_
  · intro k hk
    simp only [mem_Icc] at hk ⊢
    omega
  · intro k hk
    simp only [mem_Icc] at hk ⊢
    omega
  · have hc := LinearMap.congr_fun (J.sugawara_commutator hκn b hκs hκ hcas hℓ n k x) v
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at hc
    rw [map_smul, ← smul_sub]
    change c.coeff k • (L (J.mode k x v) - J.mode k x (L v)) = -(_ • J.mode (k + n) x v)
    rw [hc, hd, add_comm k n, smul_smul, ← neg_smul]
    congr 1
    ring

/-- The Sugawara Virasoro field of a smooth module, of central charge `ℓ d / (ℓ + h)`. -/
def sugawaraField (ρ : LevelModule hκ hκs ℓ M) (hρ : IsSmoothModule ρ) (h : ℂ)
    (hcas : ∀ y : g, ∑ i, ⁅b i, ⁅κ.dualBasis hκn b i, y⁆⁆ = (2 * h) • y) (hℓ : ℓ + h ≠ 0) :
    VirasoroField M where
  toVertexOperator := of_coeff (fun m => (currents ρ hρ).sugawara hκn b hκs h (-m - 2)) fun v => by
    obtain ⟨N, hN⟩ := (currents ρ hρ).exists_sugawara_apply_eq_zero hκn b hκs (h := h) v
    exact ⟨-N - 2, fun m hm => not_lt.1 fun hlt => hm (hN _ (by omega))⟩
  centralCharge := ℓ * Fintype.card ι / (ℓ + h)
  ncoeff_mul_sub_ncoeff_mul m n := by
    simp only [ncoeff_of_coeff]
    rw [show -(-(m + 1) - 1) - 2 = m by ring, show -(-(n + 1) - 1) - 2 = n by ring,
      show -(-(m + n + 1) - 1) - 2 = m + n by ring]
    exact (currents ρ hρ).sugawara_virasoro hκn b hκs hκ hcas hℓ m n

/-- The mode `n` of the Sugawara field is the operator `L n`. -/
theorem sugawaraField_mode (ρ : LevelModule hκ hκs ℓ M) (hρ : IsSmoothModule ρ) (h : ℂ)
    (hcas : ∀ y : g, ∑ i, ⁅b i, ⁅κ.dualBasis hκn b i, y⁆⁆ = (2 * h) • y) (hℓ : ℓ + h ≠ 0)
    (n : ℤ) :
    (sugawaraField hκn b ρ hρ h hcas hℓ).mode n = (currents ρ hρ).sugawara hκn b hκs h n := by
  rw [VirasoroField.mode, sugawaraField, ncoeff_of_coeff]
  congr 1
  ring

end LieAlgebra.AffineLaurent
