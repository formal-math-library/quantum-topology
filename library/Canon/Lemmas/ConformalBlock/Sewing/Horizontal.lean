/-
The sewn series satisfies the equation of the connection in the sewing parameter.
-/
import Canon.Lemmas.ConformalBlock.Sewing.SugawaraTranspose
import Canon.Lemmas.ConformalBlock.Sugawara.VectorFields

/-!
# Horizontality of sewing

Near a node a vector field which lifts `q d/dq` for `z w = q` is `f z d/dz + h w d/dw` with
`f + h = 1`.  Let operators `L n` and `L' n` move the degree of the sewing elements `γ d` across the
factors, as Virasoro operators of a module and of its contragredient do, `L 0` having eigenvalue
`e d` on `γ d`.  If the orders of such a field on the marked points and at the two sewn points act
on a form by numbers `s k`, the series `∑ q ^ d Φ (u ⊗ γ d)` solves the differential equation of
the connection: the coefficient of `q ^ D` is multiplied by `e D`.  This is the projectively flat
connection in the sewing parameter of Tsuchiya, Ueno and Yamada.

## Main results

* `LaurentSeries.sum_apply_tmul_sewing_eq`.
* `LieAlgebra.Currents.Grading.rTensor_sugawara_eq_lTensor`.
-/

noncomputable section

open scoped TensorProduct

namespace LaurentSeries

variable {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  {L : ℤ → Module.End ℂ M} {L' : ℤ → Module.End ℂ M'} {γ : ℤ → M ⊗[ℂ] M'}

/-- An operator of a series with the coefficients `a i` at `i - k` acts on a tensor killed by the
operators above `D - k` on the first factor through those of index `i - k`, `i ≤ D`. -/
theorem rTensor_seriesOperator_eq_sum (hL : ∀ v, ∃ N : ℤ, ∀ n, N < n → L n v = 0)
    {c : LaurentSeries ℂ} {z : M ⊗[ℂ] M'} {k D : ℕ}
    (hz : ∀ j : ℤ, (D : ℤ) - k < j → (L j).rTensor M' z = 0) {a : ℕ → ℂ}
    (hc : ∀ i : ℕ, c.coeff ((i : ℤ) - k) = a i) (hlo : ∀ j < -(k : ℤ), c.coeff j = 0) :
    (seriesOperator hL c).rTensor M' z =
      ∑ i ∈ Finset.range (D + 1), a i • (L ((i : ℤ) - k)).rTensor M' z := by
  have hex : ∃ N : ℤ, ∀ hi, N ≤ hi → (seriesOperator hL c).rTensor M' z =
      ∑ j ∈ Finset.Icc (-(k : ℤ)) hi, c.coeff j • (L j).rTensor M' z := by
    clear hz
    induction z with
    | zero => exact ⟨0, fun hi _ => by simp⟩
    | tmul v v' =>
      obtain ⟨N, hN⟩ := hL v
      refine ⟨N, fun hi hhi => ?_⟩
      simp only [LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
      rw [← TensorProduct.sum_tmul,
        seriesOperator_apply_eq_sum hL hlo (hi := hi) fun n hn => hN n (by omega)]
    | add p q hp hq =>
      obtain ⟨N, hN⟩ := hp
      obtain ⟨N', hN'⟩ := hq
      refine ⟨max N N', fun hi hhi => ?_⟩
      simp only [map_add, smul_add, Finset.sum_add_distrib,
        hN hi (le_trans (le_max_left _ _) hhi), hN' hi (le_trans (le_max_right _ _) hhi)]
  obtain ⟨N, hN⟩ := hex
  rw [hN (max N ((D : ℤ) - k)) (le_max_left _ _),
    ← Finset.sum_subset (s₁ := Finset.Icc (-(k : ℤ)) ((D : ℤ) - k))
      (Finset.Icc_subset_Icc_right (le_max_right _ _)) (fun j hj hj' => ?_)]
  · refine (Finset.sum_nbij' (fun i : ℕ => (i : ℤ) - k) (fun j : ℤ => (j + k).toNat)
      ?_ ?_ ?_ ?_ ?_).symm
    all_goals first
      | (intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
      | (intro i _; rw [hc])
  · simp only [Finset.mem_Icc] at hj hj'
    rw [hz j (by omega), smul_zero]

/-- **The connection in the sewing parameter.**  If the orders of a field lifting `q d/dq` act on
`Φ` by the numbers `s k`, the coefficient of `q ^ D` of the sewn series solves the recursion of
the differential equation of the connection. -/
theorem sum_apply_tmul_sewing_eq (hL : ∀ v, ∃ N : ℤ, ∀ n, N < n → L n v = 0)
    (hL' : ∀ v, ∃ N : ℤ, ∀ n, N < n → L' n v = 0) (hneg : ∀ d < 0, γ d = 0)
    (hsew : ∀ n d, (L n).rTensor M' (γ (d + n)) = (L' (-n)).lTensor M (γ d))
    {e : ℕ → ℂ} (he : ∀ d : ℕ, (L 0).rTensor M' (γ d) = e d • γ d)
    {P W : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup W] [Module ℂ W]
    (Φ : P ⊗[ℂ] (M ⊗[ℂ] M') →ₗ[ℂ] W) (A : ℕ → Module.End ℂ P) (s : ℕ → ℂ)
    (a b : ℕ → ℕ → ℂ) (hab : ∀ i j, a i j + b i j = if i = 0 ∧ j = 0 then 1 else 0)
    (c c' : ℕ → LaurentSeries ℂ)
    (hc : ∀ i k : ℕ, (c k).coeff ((i : ℤ) - k) = a i k)
    (hc0 : ∀ k : ℕ, ∀ j < -(k : ℤ), (c k).coeff j = 0)
    (hc' : ∀ i k : ℕ, (c' k).coeff ((i : ℤ) - k) = b k i)
    (hc0' : ∀ k : ℕ, ∀ j < -(k : ℤ), (c' k).coeff j = 0)
    (hΦ : ∀ (k : ℕ) (u : P) (z : M ⊗[ℂ] M'), Φ (A k u ⊗ₜ z) +
      Φ (u ⊗ₜ (seriesOperator hL (c k)).rTensor M' z) +
      Φ (u ⊗ₜ (seriesOperator hL' (c' k)).lTensor M z) = s k • Φ (u ⊗ₜ z))
    (u : P) (D : ℕ) :
    ∑ k ∈ Finset.range (D + 1), Φ (A k u ⊗ₜ γ ((D : ℤ) - k)) =
      (∑ k ∈ Finset.range (D + 1), s k • Φ (u ⊗ₜ γ ((D : ℤ) - k))) - e D • Φ (u ⊗ₜ γ D) := by
  have hr : ∀ {n d : ℤ}, d < n → (L n).rTensor M' (γ d) = 0 := fun {n d} h => by
    have h' := hsew n (d - n)
    rwa [sub_add_cancel, hneg (d - n) (by omega), map_zero] at h'
  have hl : ∀ {n d : ℤ}, d < n → (L' n).lTensor M (γ d) = 0 := fun {n d} h => by
    have h' := hsew (-n) d
    rw [neg_neg, ← sub_eq_add_neg, hneg (d - n) (by omega), map_zero] at h'
    exact h'.symm
  have hswap : ∀ (f : Module.End ℂ M') (z : M ⊗[ℂ] M'),
      f.lTensor M z = TensorProduct.comm ℂ M' M (f.rTensor M (TensorProduct.comm ℂ M M' z)) :=
    fun f z => by
      induction z with
      | zero => simp
      | tmul v v' => rfl
      | add p q hp hq => simp only [map_add, hp, hq]
  have hterm : ∀ k : ℕ, Φ (A k u ⊗ₜ γ ((D : ℤ) - k)) = s k • Φ (u ⊗ₜ γ ((D : ℤ) - k)) -
      Φ (u ⊗ₜ ∑ i ∈ Finset.range (D + 1),
        (a i k • (L ((i : ℤ) - k)).rTensor M' (γ ((D : ℤ) - k)) +
          b k i • (L' ((i : ℤ) - k)).lTensor M (γ ((D : ℤ) - k)))) := fun k => by
    have h1 := rTensor_seriesOperator_eq_sum hL (D := D) (z := γ ((D : ℤ) - k))
      (fun j hj => hr hj) (fun i => hc i k) (hc0 k)
    have h2 := rTensor_seriesOperator_eq_sum hL' (D := D)
      (z := TensorProduct.comm ℂ M M' (γ ((D : ℤ) - k)))
      (fun j hj => (TensorProduct.comm ℂ M' M).injective (by rw [map_zero, ← hswap, hl hj]))
      (fun i => hc' i k) (hc0' k)
    have h := hΦ k u (γ ((D : ℤ) - k))
    rw [h1, hswap (seriesOperator hL' _), h2, map_sum] at h
    simp only [map_smul, ← hswap] at h
    rw [Finset.sum_add_distrib, TensorProduct.tmul_add, map_add, ← h]
    module
  have hsum : ∑ k ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (D + 1),
      (a i k • (L ((i : ℤ) - k)).rTensor M' (γ ((D : ℤ) - k)) +
        b k i • (L' ((i : ℤ) - k)).lTensor M (γ ((D : ℤ) - k))) = e D • γ D := by
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun k i =>
      b k i • (L' ((i : ℤ) - k)).lTensor M (γ ((D : ℤ) - k))), ← Finset.sum_add_distrib]
    have key : ∀ k i : ℕ, a i k • (L ((i : ℤ) - k)).rTensor M' (γ ((D : ℤ) - k)) +
        b i k • (L' ((k : ℤ) - i)).lTensor M (γ ((D : ℤ) - i)) =
        if i = 0 ∧ k = 0 then e D • γ D else 0 := fun k i => by
      have h := hsew ((i : ℤ) - k) ((D : ℤ) - i)
      rw [show (D : ℤ) - i + ((i : ℤ) - k) = (D : ℤ) - k by ring,
        show -((i : ℤ) - k) = (k : ℤ) - i by ring] at h
      rw [← h, ← add_smul, hab]
      split_ifs with h0
      · obtain ⟨rfl, rfl⟩ := h0
        simp [he]
      · rw [zero_smul]
    simp only [← Finset.sum_add_distrib, key]
    rw [Finset.sum_eq_single 0 (fun k _ hk => Finset.sum_eq_zero fun i _ => if_neg fun h => hk h.2)
        (by simp),
      Finset.sum_eq_single 0 (fun i _ hi => if_neg fun h => hi h.1) (by simp)]
    simp
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_sub_distrib, ← map_sum,
    ← TensorProduct.tmul_sum, hsum, TensorProduct.tmul_smul, map_smul]

end LaurentSeries

namespace LieAlgebra.Currents.Grading

variable {k g M : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g] [AddCommGroup M]
  [Module k M] {κ : LinearMap.BilinForm k g} {ℓ : k} {J : Currents κ ℓ M} (G : J.Grading)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (hκ : κ.Nondegenerate) (b : Module.Basis ι k g)
  (hs : κ.IsSymm)

/-- The Sugawara operator `L n` lowers the level by `n`. -/
theorem sugawara_mem_level (h : k) (n d : ℤ) {w : M} (hw : w ∈ G.level d) :
    J.sugawara hκ b hs h n w ∈ G.level (d - n) := by
  obtain ⟨N, hN, hv⟩ := J.exists_bound w
  rw [sugawara, LinearMap.smul_apply, J.sugawaraSum_apply_eq_sum hκ b hs n hN hv le_rfl le_rfl]
  refine Submodule.smul_mem _ _ (sum_mem fun p _ => ?_)
  rw [orderedPair, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, pairMode,
    LinearMap.sum_apply]
  refine sub_mem (sum_mem fun i _ => ?_) ?_
  · have h2 := G.mode_mem p (b i) _ _ (G.mode_mem (n - p) (κ.dualBasis hκ b i) d w hw)
    rwa [show d - (n - p) - p = d - n by ring] at h2
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [sub_zero]
      exact Submodule.smul_mem _ _ hw
    · simp [orderConstant, hn]

/-- Sugawara operators commute with the projections up to the shift of the level. -/
theorem sugawara_proj (h : k) (n d : ℤ) :
    J.sugawara hκ b hs h n * G.proj (d + n) = G.proj d * J.sugawara hκ b hs h n := by
  refine G.ext_level fun e w hw => ?_
  simp only [Module.End.mul_apply]
  rcases eq_or_ne e (d + n) with rfl | he
  · have hm := G.sugawara_mem_level hκ b hs h n _ hw
    rw [add_sub_cancel_right] at hm
    rw [G.proj_of_mem hw, G.proj_of_mem hm]
  · rw [G.proj_of_mem_ne hw he, map_zero,
      G.proj_of_mem_ne (G.sugawara_mem_level hκ b hs h n e hw) fun h' => he (by omega)]

/-- **Sugawara operators move the degree of sewing elements across the factors.** -/
theorem rTensor_sugawara_eq_lTensor (h : k) {γ : ℤ → M ⊗[k] G.boundedDual}
    (hγ : ∀ d, G.tensorHom (γ d) = G.proj d) (n d : ℤ) :
    (J.sugawara hκ b hs h n).rTensor G.boundedDual (γ (d + n)) =
      (G.contragredient.sugawara hκ b hs h (-n)).lTensor M (γ d) := by
  have hl : ∀ z, G.tensorHom ((G.contragredient.sugawara hκ b hs h (-n)).lTensor M z) =
      G.tensorHom z * J.sugawara hκ b hs h n := fun z => by
    induction z with
    | zero => simp
    | tmul m φ =>
      refine LinearMap.ext fun w => ?_
      simp [tensorHom_tmul, Module.End.mul_apply, sugawara_contragredient]
    | add p q hp hq => simp only [map_add, hp, hq, add_mul]
  refine G.tensorHom_injective ?_
  rw [tensorHom_rTensor, hγ, hl, hγ, G.sugawara_proj hκ b hs]

/-- **The energy of a sewing element** is the eigenvalue of `L 0` on its level. -/
theorem rTensor_sugawara_zero (h : k) {d : ℤ} {z : M ⊗[k] G.boundedDual}
    (hz : G.tensorHom z = G.proj d) {e : k}
    (he : ∀ w ∈ G.level d, J.sugawara hκ b hs h 0 w = e • w) :
    (J.sugawara hκ b hs h 0).rTensor G.boundedDual z = e • z := by
  refine G.tensorHom_injective ?_
  rw [tensorHom_rTensor, hz, map_smul, hz]
  exact LinearMap.ext fun w => he _ (G.proj_mem d w)

end LieAlgebra.Currents.Grading
