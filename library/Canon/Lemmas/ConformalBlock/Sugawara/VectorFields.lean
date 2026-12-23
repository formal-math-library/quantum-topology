/-
Laurent vector fields acting through Virasoro operators.
-/
import Canon.Lemmas.ConformalBlock.Sugawara.Loops

/-!
# Laurent vector fields

Let operators `L n` on a space kill each vector for large `n`.  A Laurent series `c`, standing
for the vector field `-c(t) t d/dt`, acts by `∑ c n • L n`.  If the `L n` act on loops as
`-t ^ (n + 1) d/dt` so does this operator, and if they satisfy the Virasoro relations the operators
of two series commute up to the operator of their bracket and a number.

## Main definitions

* `LaurentSeries.seriesOperator`: the operator of a series.
* `LaurentSeries.witt`, `LaurentSeries.virasoroForm`: the bracket and the central form.

## Main results

* `LieAlgebra.AffineLaurent.seriesOperator_commutator_loop`.
* `LaurentSeries.seriesOperator_commutator`.
-/

open scoped TensorProduct
open HahnSeries Finset

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaurentSeries

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {L : ℤ → Module.End ℂ M}

/-- A product of series vanishing below two indices vanishes below their sum. -/
theorem coeff_mul_eq_zero_of_lt {f h : LaurentSeries ℂ} {a b : ℤ}
    (hf : ∀ k < a, f.coeff k = 0) (hh : ∀ k < b, h.coeff k = 0) {n : ℤ} (hn : n < a + b) :
    (f * h).coeff n = 0 := by
  by_contra hne
  obtain ⟨i, j, hij, hi, hj⟩ :=
    LieAlgebra.AffineLaurent.exists_coeff_ne_zero_of_coeff_mul_ne_zero hne
  have : a ≤ i := not_lt.1 fun hlt => hi (hf i hlt)
  have : b ≤ j := not_lt.1 fun hlt => hj (hh j hlt)
  omega

/-- The coefficients of the Euler derivative. -/
theorem coeff_eulerDerivation (f : LaurentSeries ℂ) (n : ℤ) :
    (eulerDerivation ℂ f).coeff n = (n : ℂ) * f.coeff n := rfl

/-- The Euler derivative of a monomial. -/
theorem eulerDerivation_single (m : ℤ) :
    eulerDerivation ℂ (single m (1 : ℂ)) = (m : ℂ) • single m 1 := by
  ext i
  rcases eq_or_ne i m with rfl | h
  · simp [coeff_eulerDerivation]
  · simp [coeff_eulerDerivation, coeff_single_of_ne h]

/-- The part of a series in a truncation, as a sum of monomials. -/
def truncation (c : LaurentSeries ℂ) (lo hi : ℤ) : LaurentSeries ℂ :=
  ∑ k ∈ Icc lo hi, c.coeff k • single k (1 : ℂ)

/-- The coefficients of a window. -/
theorem coeff_truncation (c : LaurentSeries ℂ) (lo hi j : ℤ) :
    (truncation c lo hi).coeff j = if j ∈ Icc lo hi then c.coeff j else 0 := by
  simp [truncation, HahnSeries.coeff_sum, coeff_single]

/-- The rest outside a window vanishes up to its upper end. -/
theorem coeff_sub_truncation {c : LaurentSeries ℂ} {lo hi : ℤ} (hlo : ∀ k < lo, c.coeff k = 0)
    {j : ℤ} (hj : j < hi + 1) : (c - truncation c lo hi).coeff j = 0 := by
  rw [coeff_sub, coeff_truncation]
  split_ifs with h
  · exact sub_self _
  · rw [sub_zero, hlo j (by simp only [Finset.mem_Icc] at h; omega)]

/-- A series meets only finitely many operators that do not kill a vector. -/
theorem finite_support_coeff_smul (hL : ∀ v, ∃ N : ℤ, ∀ n, N < n → L n v = 0)
    (c : LaurentSeries ℂ) (v : M) : (Function.support fun n => c.coeff n • L n v).Finite := by
  obtain ⟨N, hN⟩ := hL v
  refine (Set.finite_Icc c.order N).subset fun n hn => Set.mem_Icc.2 ⟨?_, ?_⟩ <;>
    by_contra h <;> refine hn ?_
  · change c.coeff n • L n v = 0
    rw [coeff_eq_zero_of_lt_order (not_le.1 h), zero_smul]
  · change c.coeff n • L n v = 0
    rw [hN n (not_le.1 h), smul_zero]

/-- The operator `∑ c n • L n` of a series. -/
def seriesOperator (hL : ∀ v, ∃ N : ℤ, ∀ n, N < n → L n v = 0) :
    LaurentSeries ℂ →ₗ[ℂ] Module.End ℂ M :=
  LinearMap.mk₂ ℂ (fun c v => ∑ᶠ n, c.coeff n • L n v)
    (fun c d v => by
      rw [← finsum_add_distrib (finite_support_coeff_smul hL c v) (finite_support_coeff_smul hL d v)]
      simp [add_smul])
    (fun r c v => by
      rw [smul_finsum]
      simp [mul_smul])
    (fun c v w => by
      rw [← finsum_add_distrib (finite_support_coeff_smul hL c v) (finite_support_coeff_smul hL c w)]
      simp)
    (fun r c v => by
      rw [smul_finsum]
      simp [smul_comm r])

/-- The operator of a series on a vector is the sum over a window. -/
theorem seriesOperator_apply_eq_sum (hL : ∀ v, ∃ N : ℤ, ∀ n, N < n → L n v = 0)
    {c : LaurentSeries ℂ} {v : M} {lo hi : ℤ} (hlo : ∀ k < lo, c.coeff k = 0)
    (hhi : ∀ n, hi < n → L n v = 0) :
    seriesOperator hL c v = ∑ n ∈ Icc lo hi, c.coeff n • L n v :=
  finsum_eq_sum_of_support_subset _ fun n hn => by
    rw [coe_Icc, Set.mem_Icc]
    by_contra h
    refine hn ?_
    change c.coeff n • L n v = 0
    rcases not_and_or.1 h with h | h
    · rw [hlo n (not_le.1 h), zero_smul]
    · rw [hhi n (not_le.1 h), smul_zero]

/-- The operator of a monomial. -/
theorem seriesOperator_single (hL : ∀ v, ∃ N : ℤ, ∀ n, N < n → L n v = 0) (m : ℤ) :
    seriesOperator hL (single m (1 : ℂ)) = L m := by
  refine LinearMap.ext fun v => ?_
  change ∑ᶠ n, (single m (1 : ℂ)).coeff n • L n v = _
  rw [finsum_eq_single _ m fun n hn => by rw [coeff_single_of_ne hn, zero_smul]]
  simp

/-- A series with no terms up to a bound of a vector kills it. -/
theorem seriesOperator_apply_eq_zero (hL : ∀ v, ∃ N : ℤ, ∀ n, N < n → L n v = 0)
    {c : LaurentSeries ℂ} {v : M} {N : ℤ} (hv : ∀ n, N < n → L n v = 0)
    (hc : ∀ n ≤ N, c.coeff n = 0) : seriesOperator hL c v = 0 := by
  rw [seriesOperator_apply_eq_sum hL (lo := N + 1) (hi := N) (fun k hk => hc k (by omega)) hv,
    Icc_eq_empty (by omega), sum_empty]

/-- The bracket of two vector fields: `t ^ m, t ^ n ↦ (m - n) t ^ (m + n)`. -/
def witt : LaurentSeries ℂ →ₗ[ℂ] LaurentSeries ℂ →ₗ[ℂ] LaurentSeries ℂ :=
  LinearMap.mk₂ ℂ (fun c d => eulerDerivation ℂ c * d - eulerDerivation ℂ d * c)
    (fun c c' d => by simp [add_mul, mul_add]; ring)
    (fun r c d => by simp [smul_sub])
    (fun c d d' => by simp [add_mul, mul_add]; ring)
    (fun r c d => by simp [smul_sub])

/-- The bracket as a formula. -/
theorem witt_apply (c d : LaurentSeries ℂ) :
    witt c d = eulerDerivation ℂ c * d - eulerDerivation ℂ d * c := rfl

/-- The bracket of two monomials. -/
theorem witt_single (m n : ℤ) :
    witt (single m (1 : ℂ)) (single n (1 : ℂ)) = ((m - n : ℤ) : ℂ) • single (m + n) 1 := by
  rw [witt_apply, eulerDerivation_single, eulerDerivation_single, smul_mul_assoc, smul_mul_assoc,
    single_mul_single, single_mul_single, one_mul, add_comm n m, ← sub_smul, Int.cast_sub]

/-- The central form: the residue of `(c''' - c') d`, in Euler derivatives. -/
def virasoroForm : LinearMap.BilinForm ℂ (LaurentSeries ℂ) :=
  LinearMap.mk₂ ℂ
    (fun c d => ((eulerDerivation ℂ (eulerDerivation ℂ (eulerDerivation ℂ c)) -
      eulerDerivation ℂ c) * d).coeff 0)
    (fun c c' d => by simp [sub_mul, add_mul]; ring)
    (fun r c d => by simp [sub_mul, mul_sub])
    (fun c d d' => by simp [mul_add])
    (fun r c d => by simp)

/-- The central form of two monomials. -/
theorem virasoroForm_single (m n : ℤ) :
    virasoroForm (single m (1 : ℂ)) (single n (1 : ℂ)) =
      if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) else 0 := by
  change ((eulerDerivation ℂ (eulerDerivation ℂ (eulerDerivation ℂ (single m (1 : ℂ)))) -
    eulerDerivation ℂ (single m (1 : ℂ))) * single n (1 : ℂ)).coeff 0 = _
  simp only [eulerDerivation_single, Derivation.map_smul, smul_smul, ← sub_smul, smul_mul_assoc,
    single_mul_single, one_mul, HahnSeries.coeff_smul, coeff_single, smul_eq_mul]
  split_ifs with h1 h2
  all_goals first | omega | (push_cast; ring)

/-- **The commutator of the operators of two series**, for operators with Virasoro relations. -/
theorem seriesOperator_commutator (hL : ∀ v, ∃ N : ℤ, ∀ n, N < n → L n v = 0) {z : ℂ}
    (hvir : ∀ m n, L m * L n - L n * L m = ((m - n : ℤ) : ℂ) • L (m + n) +
      (if m + n = 0 then z / 12 * ((m ^ 3 - m : ℤ) : ℂ) else 0) • 1)
    (c d : LaurentSeries ℂ) :
    seriesOperator hL c * seriesOperator hL d - seriesOperator hL d * seriesOperator hL c =
      seriesOperator hL (witt c d) + (z / 12 * virasoroForm c d) • 1 := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨N₁, hN₁⟩ := hL v
  obtain ⟨N₂, hN₂⟩ := hL (seriesOperator hL c v)
  obtain ⟨N₃, hN₃⟩ := hL (seriesOperator hL d v)
  set lo := -(|c.order| + |d.order|)
  set hi := |N₁| + |N₂| + |N₃| - lo
  have := neg_abs_le c.order
  have := neg_abs_le d.order
  have := abs_nonneg c.order
  have := abs_nonneg d.order
  have := le_abs_self N₁
  have := le_abs_self N₂
  have := le_abs_self N₃
  have := abs_nonneg N₁
  have := abs_nonneg N₂
  have := abs_nonneg N₃
  have hc : ∀ k < lo, c.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_order (by omega)
  have hd : ∀ k < lo, d.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_order (by omega)
  set s := truncation c lo hi with hs
  set t := truncation d lo hi with ht
  have hcs : ∀ j < hi + 1, (c - s).coeff j = 0 := fun j hj => coeff_sub_truncation hc hj
  have hdt : ∀ j < hi + 1, (d - t).coeff j = 0 := fun j hj => coeff_sub_truncation hd hj
  have hslo : ∀ k < lo, s.coeff k = 0 := fun k hk => by
    rw [hs, coeff_truncation, if_neg (by simp only [Finset.mem_Icc]; omega)]
  have hE : ∀ {f : LaurentSeries ℂ} {a : ℤ}, (∀ k < a, f.coeff k = 0) →
      ∀ k < a, (eulerDerivation ℂ f).coeff k = 0 := fun hf k hk => by
    rw [coeff_eulerDerivation, hf k hk, mul_zero]
  have hwitt : ∀ {f h : LaurentSeries ℂ} {a b : ℤ}, (∀ k < a, f.coeff k = 0) →
      (∀ k < b, h.coeff k = 0) → ∀ n < a + b, (witt f h).coeff n = 0 := fun hf hh n hn => by
    rw [witt_apply, coeff_sub, coeff_mul_eq_zero_of_lt (hE hf) hh hn,
      coeff_mul_eq_zero_of_lt (hE hh) hf (by omega), sub_zero]
  have hform : ∀ {f h : LaurentSeries ℂ} {a b : ℤ}, (∀ k < a, f.coeff k = 0) →
      (∀ k < b, h.coeff k = 0) → 0 < a + b → virasoroForm f h = 0 := fun hf hh hab =>
    coeff_mul_eq_zero_of_lt
      (fun k hk => by rw [coeff_sub, hE (hE (hE hf)) k hk, hE hf k hk, sub_zero]) hh hab
  have e1 : seriesOperator hL (witt c d) v = seriesOperator hL (witt s t) v := by
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub,
      show witt c d - witt s t = witt (c - s) d + witt s (d - t) by simp]
    refine seriesOperator_apply_eq_zero hL hN₁ fun n hn => ?_
    rw [coeff_add, hwitt hcs hd n (by omega), hwitt hslo hdt n (by omega), add_zero]
  have e2 : virasoroForm c d = virasoroForm s t := by
    rw [← sub_eq_zero, show virasoroForm c d - virasoroForm s t =
      virasoroForm (c - s) d + virasoroForm s (d - t) by simp,
      hform hcs hd (by omega), hform hslo hdt (by omega), add_zero]
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply, e1, e2,
    seriesOperator_apply_eq_sum hL (v := seriesOperator hL d v) hc (hi := hi)
      (fun n hn => hN₃ n (by omega)),
    seriesOperator_apply_eq_sum hL (v := seriesOperator hL c v) hd (hi := hi)
      (fun n hn => hN₂ n (by omega)),
    seriesOperator_apply_eq_sum hL (v := v) hd (hi := hi) (fun n hn => hN₁ n (by omega)),
    seriesOperator_apply_eq_sum hL (v := v) hc (hi := hi) (fun n hn => hN₁ n (by omega))]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (f := fun n m => (d.coeff n * c.coeff m) • L n (L m v)),
    ← Finset.sum_sub_distrib]
  simp only [hs, ht, truncation, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    witt_single, virasoroForm_single, seriesOperator_single, smul_eq_mul, Finset.mul_sum,
    Finset.sum_smul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.smul_sum,
    smul_smul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  have h := LinearMap.congr_fun (hvir m n) v
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply] at h
  rw [mul_comm (d.coeff n) (c.coeff m), ← smul_sub, h, smul_add, smul_smul, smul_smul]
  split_ifs <;> module

/-- If each `L n` has commutator `-B (t ^ n)` with `A`, for a continuous `B`, the operator of a
series `c` has commutator `-B c`. -/
theorem seriesOperator_commutator_of (hL : ∀ v, ∃ N : ℤ, ∀ n, N < n → L n v = 0)
    {A : Module.End ℂ M} {B : LaurentSeries ℂ →ₗ[ℂ] Module.End ℂ M}
    (hB : ∀ v, ∃ N : ℤ, ∀ c : LaurentSeries ℂ, (∀ k < N, c.coeff k = 0) → B c v = 0)
    (hA : ∀ n, L n * A - A * L n = -B (single n (1 : ℂ))) (c : LaurentSeries ℂ) :
    seriesOperator hL c * A - A * seriesOperator hL c = -B c := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨N₁, hN₁⟩ := hL v
  obtain ⟨N₂, hN₂⟩ := hL (A v)
  obtain ⟨N₀, hN₀⟩ := hB v
  set hi := |N₁| + |N₂| + |N₀|
  have := le_abs_self N₁
  have := le_abs_self N₂
  have := le_abs_self N₀
  have := abs_nonneg N₁
  have := abs_nonneg N₂
  have := abs_nonneg N₀
  have hc : ∀ k < c.order, c.coeff k = 0 := fun k hk => coeff_eq_zero_of_lt_order hk
  have hrest : B (c - truncation c c.order hi) v = 0 :=
    hN₀ _ fun k hk => coeff_sub_truncation hc (by omega)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at hrest
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.neg_apply, hrest,
    seriesOperator_apply_eq_sum hL hc (hi := hi) (fun n hn => hN₁ n (by omega)),
    seriesOperator_apply_eq_sum hL hc (hi := hi) (fun n hn => hN₂ n (by omega)),
    map_sum, ← Finset.sum_sub_distrib, truncation, map_sum, LinearMap.sum_apply,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := LinearMap.congr_fun (hA n) v
  rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, LinearMap.neg_apply] at h
  rw [map_smul, ← smul_sub, h, map_smul, LinearMap.smul_apply, smul_neg]

end LaurentSeries

namespace LieAlgebra.AffineLaurent

open LaurentSeries

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} {M : Type*} [AddCommGroup M] [Module ℂ M]
  {L : ℤ → Module.End ℂ M}

/-- **The operator of a series acts on loops as the vector field `-c(t) t d/dt`.** -/
theorem seriesOperator_commutator_loop (ρ : LevelModule hκ hκs ℓ M) (hρ : IsSmoothModule ρ)
    (hL : ∀ v, ∃ N : ℤ, ∀ n, N < n → L n v = 0)
    (hloop : ∀ n (f : LaurentSeries ℂ) (x : g), L n * ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) -
        ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) * L n =
      -ρ.toLieHom (loop hκ hκs ((single n (1 : ℂ) * eulerDerivation ℂ f) ⊗ₜ x)))
    (c f : LaurentSeries ℂ) (x : g) :
    seriesOperator hL c * ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) -
        ρ.toLieHom (loop hκ hκs (f ⊗ₜ x)) * seriesOperator hL c =
      -ρ.toLieHom (loop hκ hκs ((c * eulerDerivation ℂ f) ⊗ₜ x)) :=
  seriesOperator_commutator_of hL
    (B := ρ.toLieHom.toLinearMap ∘ₗ loop hκ hκs ∘ₗ
      (TensorProduct.mk ℂ (LaurentSeries ℂ) g).flip x ∘ₗ
        { toFun := fun d => d * eulerDerivation ℂ f
          map_add' := fun d d' => add_mul d d' _
          map_smul' := fun r d => by
            rw [RingHom.id_apply, ← C_mul_eq_smul, ← C_mul_eq_smul, mul_assoc] })
    (fun v => by
      obtain ⟨N, hN⟩ := hρ v
      exact ⟨N - f.order, fun d hd => hN _ x fun k hk =>
        coeff_mul_eq_zero_of_lt hd (b := f.order)
          (fun j hj => by rw [coeff_eulerDerivation, coeff_eq_zero_of_lt_order hj, mul_zero])
          (by omega)⟩)
    (fun n => hloop n f x) c

end LieAlgebra.AffineLaurent
