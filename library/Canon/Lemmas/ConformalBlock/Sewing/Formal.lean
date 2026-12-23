/-
Formal sewing: the sewn forms are killed order by order in the sewing parameter.
-/
import Canon.Lemmas.ConformalBlock.Sewing.Element
import Canon.Lemmas.ConformalBlock.Sugawara.Loops

/-!
# Formal sewing

Let two points with coordinates `z` and `w` be sewn along `z w = q`.  A germ `∑ a i j z ^ i w ^ j`
of a function on the sewn family has, in the order `k` of `q`, the expansions
`∑ᵢ a i k z ^ (i - k)` at the first point and `∑ⱼ a k j w ^ (j - k)` at the second.  If a form
kills these orders of the functions on the unsewn curve and `γ d` are sewing elements, then the
series `∑ q ^ d Φ (u ⊗ γ d)` is killed by the functions on the sewn family, order by order: the
formal half of the factorisation of conformal blocks by Tsuchiya, Ueno and Yamada.

## Main results

* `LieAlgebra.AffineLaurent.sum_sewing_eq_zero`.
* `LieAlgebra.AffineLaurent.sum_apply_tmul_sewing_eq_zero`.
* `LieAlgebra.Currents.Grading.exists_sewing_of_linearEquiv`.
-/

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LieAlgebra.AffineLaurent

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  {M' : Type*} [AddCommGroup M'] [Module ℂ M'] {ρ : LevelModule hκ hκs ℓ M}
  {ρ' : LevelModule hκ hκs ℓ M'} {γ : ℤ → M ⊗[ℂ] M'}

/-- The orders of a germ act on the sewing elements through cancelling sums of modes. -/
theorem sum_sewing_eq_zero
    (hsew : ∀ n d x, (modeMap ρ n x).rTensor M' (γ (d + n)) +
      (modeMap ρ' (-n) x).lTensor M (γ d) = 0)
    (a : ℕ → ℕ → ℂ) (x : g) (D : ℕ) :
    ∑ k ∈ Finset.range (D + 1), ∑ i ∈ Finset.range (D + 1),
      (a i k • (modeMap ρ ((i : ℤ) - k) x).rTensor M' (γ ((D : ℤ) - k)) +
        a k i • (modeMap ρ' ((i : ℤ) - k) x).lTensor M (γ ((D : ℤ) - k))) = 0 := by
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun k i =>
    a k i • (modeMap ρ' ((i : ℤ) - k) x).lTensor M (γ ((D : ℤ) - k))), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := hsew ((i : ℤ) - k) ((D : ℤ) - i) x
  rw [show (D : ℤ) - i + ((i : ℤ) - k) = (D : ℤ) - k by ring,
    show -((i : ℤ) - k) = (k : ℤ) - i by ring] at h
  rw [← smul_add, h, smul_zero]

/-- A mode on the first factor of sewing elements vanishes above the degree. -/
theorem rTensor_modeMap_eq_zero (hneg : ∀ d < 0, γ d = 0)
    (hsew : ∀ n d x, (modeMap ρ n x).rTensor M' (γ (d + n)) +
      (modeMap ρ' (-n) x).lTensor M (γ d) = 0)
    {n d : ℤ} (h : d < n) (x : g) : (modeMap ρ n x).rTensor M' (γ d) = 0 := by
  have h' := hsew n (d - n) x
  rwa [sub_add_cancel, hneg (d - n) (by omega), map_zero, add_zero] at h'

/-- A mode on the second factor of sewing elements vanishes above the degree. -/
theorem lTensor_modeMap_eq_zero (hneg : ∀ d < 0, γ d = 0)
    (hsew : ∀ n d x, (modeMap ρ n x).rTensor M' (γ (d + n)) +
      (modeMap ρ' (-n) x).lTensor M (γ d) = 0)
    {n d : ℤ} (h : d < n) (x : g) : (modeMap ρ' n x).lTensor M (γ d) = 0 := by
  have h' := hsew (-n) d x
  rwa [neg_neg, ← sub_eq_add_neg, hneg (d - n) (by omega), map_zero, zero_add] at h'

/-- A loop acts on a tensor with a smooth factor through finitely many modes. -/
theorem exists_rTensor_loop_eq_sum (hρ : IsSmoothModule ρ) {c : LaurentSeries ℂ} {lo : ℤ}
    (hlo : ∀ j < lo, c.coeff j = 0) (x : g) (z : M ⊗[ℂ] M') :
    ∃ N : ℤ, ∀ hi, N ≤ hi → (ρ.toLieHom (loop hκ hκs (c ⊗ₜ x))).rTensor M' z =
      ∑ j ∈ Finset.Icc lo hi, c.coeff j • (modeMap ρ j x).rTensor M' z := by
  induction z with
  | zero => exact ⟨0, fun hi _ => by simp⟩
  | tmul v v' =>
    obtain ⟨N, hN⟩ := hρ v
    refine ⟨N, fun hi hhi => ?_⟩
    simp only [LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
    rw [← TensorProduct.sum_tmul,
      loop_apply_eq_sum ρ (fun d hd => hN d x hd) hlo (hi := hi) (by omega)]
  | add p q hp hq =>
    obtain ⟨N, hN⟩ := hp
    obtain ⟨N', hN'⟩ := hq
    refine ⟨max N N', fun hi hhi => ?_⟩
    simp only [map_add, smul_add, Finset.sum_add_distrib, hN hi (le_trans (le_max_left _ _) hhi),
      hN' hi (le_trans (le_max_right _ _) hhi)]

/-- The loop of a series with the coefficients `a i` at `i - k` acts on a tensor killed by the
modes above `d` on the first factor through the modes `i - k`, `i ≤ d + k`. -/
theorem rTensor_loop_eq_sum (hρ : IsSmoothModule ρ) {c : LaurentSeries ℂ} {x : g}
    {z : M ⊗[ℂ] M'} {k D : ℕ}
    (hz : ∀ j : ℤ, (D : ℤ) - k < j → (modeMap ρ j x).rTensor M' z = 0)
    {a : ℕ → ℂ} (hc : ∀ i : ℕ, c.coeff ((i : ℤ) - k) = a i)
    (hlo : ∀ j < -(k : ℤ), c.coeff j = 0) :
    (ρ.toLieHom (loop hκ hκs (c ⊗ₜ x))).rTensor M' z =
      ∑ i ∈ Finset.range (D + 1), a i • (modeMap ρ ((i : ℤ) - k) x).rTensor M' z := by
  obtain ⟨N, hN⟩ := exists_rTensor_loop_eq_sum hρ hlo x z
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

/-- **Formal sewing.**  If the `k`-th orders `c k` on the marked points together with the `k`-th
orders of the germ at the two points are killed by `Φ`, then the sum over the orders `k + d = D`
of `Φ (A k u ⊗ γ d)` vanishes. -/
theorem sum_apply_tmul_sewing_eq_zero (hρ : IsSmoothModule ρ) (hρ' : IsSmoothModule ρ')
    (hneg : ∀ d < 0, γ d = 0)
    (hsew : ∀ n d x, (modeMap ρ n x).rTensor M' (γ (d + n)) +
      (modeMap ρ' (-n) x).lTensor M (γ d) = 0)
    {P W : Type*} [AddCommGroup P] [Module ℂ P] [AddCommGroup W] [Module ℂ W]
    (Φ : P ⊗[ℂ] (M ⊗[ℂ] M') →ₗ[ℂ] W) (A : ℕ → Module.End ℂ P) (x : g) (a : ℕ → ℕ → ℂ)
    (c c' : ℕ → LaurentSeries ℂ)
    (hc : ∀ i k : ℕ, (c k).coeff ((i : ℤ) - k) = a i k)
    (hc0 : ∀ k : ℕ, ∀ j < -(k : ℤ), (c k).coeff j = 0)
    (hc' : ∀ i k : ℕ, (c' k).coeff ((i : ℤ) - k) = a k i)
    (hc0' : ∀ k : ℕ, ∀ j < -(k : ℤ), (c' k).coeff j = 0)
    (hΦ : ∀ (k : ℕ) (u : P) (z : M ⊗[ℂ] M'), Φ (A k u ⊗ₜ z) +
      Φ (u ⊗ₜ (ρ.toLieHom (loop hκ hκs (c k ⊗ₜ x))).rTensor M' z) +
      Φ (u ⊗ₜ (ρ'.toLieHom (loop hκ hκs (c' k ⊗ₜ x))).lTensor M z) = 0)
    (u : P) (D : ℕ) :
    ∑ k ∈ Finset.range (D + 1), Φ (A k u ⊗ₜ γ ((D : ℤ) - k)) = 0 := by
  have hswap : ∀ (f : Module.End ℂ M') (z : M ⊗[ℂ] M'),
      f.lTensor M z = TensorProduct.comm ℂ M' M (f.rTensor M (TensorProduct.comm ℂ M M' z)) :=
    fun f z => by
      induction z with
      | zero => simp
      | tmul v v' => rfl
      | add p q hp hq => simp only [map_add, hp, hq]
  have hterm : ∀ k ∈ Finset.range (D + 1), Φ (A k u ⊗ₜ γ ((D : ℤ) - k)) =
      -Φ (u ⊗ₜ ∑ i ∈ Finset.range (D + 1),
        (a i k • (modeMap ρ ((i : ℤ) - k) x).rTensor M' (γ ((D : ℤ) - k)) +
          a k i • (modeMap ρ' ((i : ℤ) - k) x).lTensor M (γ ((D : ℤ) - k)))) := fun k hk => by
    have h1 := rTensor_loop_eq_sum hρ (x := x) (D := D) (z := γ ((D : ℤ) - k))
      (fun j hj => rTensor_modeMap_eq_zero hneg hsew hj x) (fun i => hc i k) (hc0 k)
    have h2 := rTensor_loop_eq_sum hρ' (x := x) (D := D) (z := TensorProduct.comm ℂ M M' (γ ((D : ℤ) - k)))
      (fun j hj => (TensorProduct.comm ℂ M' M).injective (by
        rw [map_zero, ← hswap, lTensor_modeMap_eq_zero hneg hsew hj x]))
      (fun i => hc' i k) (hc0' k)
    have h := hΦ k u (γ ((D : ℤ) - k))
    rw [h1, hswap (ρ'.toLieHom _), h2, map_sum] at h
    simp only [map_smul, ← hswap] at h
    rw [Finset.sum_add_distrib, TensorProduct.tmul_add, map_add]
    linear_combination (norm := module) h
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← map_sum, ← TensorProduct.tmul_sum,
    sum_sewing_eq_zero hsew, TensorProduct.tmul_zero, map_zero, neg_zero]

end LieAlgebra.AffineLaurent

namespace LieAlgebra.Currents.Grading

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g} {ℓ : ℂ}
  {M : Type*} [AddCommGroup M] [Module ℂ M] {J : Currents κ ℓ M} (G : J.Grading)

/-- **Sewing elements for a module paired with another**: they vanish in negative degree and
their pairing with a vector is the projection on the level. -/
theorem exists_sewing_of_linearEquiv (hfin : ∀ d, (G.level d).FG)
    {M' : Type*} [AddCommGroup M'] [Module ℂ M'] (mode' : ℤ → g →ₗ[ℂ] Module.End ℂ M')
    (e : M' ≃ₗ[ℂ] G.boundedDual)
    (he : ∀ m x w' w, (e (mode' m x w') : Module.Dual ℂ M) w =
      -(e w' : Module.Dual ℂ M) (J.mode (-m) x w)) :
    ∃ γ : ℤ → M ⊗[ℂ] M', (∀ d, G.tensorHom (e.toLinearMap.lTensor M (γ d)) = G.proj d) ∧
      (∀ d < 0, γ d = 0) ∧
      ∀ n d x, (J.mode n x).rTensor M' (γ (d + n)) + (mode' (-n) x).lTensor M (γ d) = 0 := by
  obtain ⟨γ₀, hγ₀, hsew⟩ := G.exists_sewing hfin
  have hinj : Function.Injective (e.toLinearMap.lTensor M) := (e.lTensor M).injective
  have hes : ∀ z, e.toLinearMap.lTensor M (e.symm.toLinearMap.lTensor M z) = z := fun z => by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, e.comp_symm, LinearMap.lTensor_id,
      LinearMap.id_apply]
  refine ⟨fun d => e.symm.toLinearMap.lTensor M (γ₀ d),
    fun d => by simp only [hes, hγ₀], fun d hd => ?_, fun n d x => hinj ?_⟩
  · have h0 : γ₀ d = 0 := G.tensorHom_injective (by
      rw [hγ₀, map_zero]
      refine LinearMap.ext fun w => ?_
      have h := G.proj_mem d w
      rwa [G.level_neg d hd, Submodule.mem_bot] at h)
    simp only [h0, map_zero]
  · have h1 : ∀ z, e.toLinearMap.lTensor M ((J.mode n x).rTensor M' z) =
        (J.mode n x).rTensor G.boundedDual (e.toLinearMap.lTensor M z) := fun z => by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        LinearMap.rTensor_comp_lTensor]
    have h2 : ∀ z, e.toLinearMap.lTensor M ((mode' (-n) x).lTensor M z) =
        (G.contragredient.mode (-n) x).lTensor M (e.toLinearMap.lTensor M z) := fun z => by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
        ← LinearMap.lTensor_comp]
      exact congrArg (fun f => LinearMap.lTensor M f z)
        (LinearMap.ext fun w' => Subtype.ext (LinearMap.ext fun w => he (-n) x w' w))
    rw [map_add, map_zero, h1, h2, hes, hes, hsew]

end LieAlgebra.Currents.Grading
