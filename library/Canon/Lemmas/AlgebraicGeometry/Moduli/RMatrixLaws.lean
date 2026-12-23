/-
Laws of `R`-matrices, of their edge series and of the residue form.
-/
import Canon.Lemmas.StableMappingClass.CohFT.RMatrix

/-!
# Laws of `R`-matrices

The symplectic condition says that the inverse series is the adjoint of `R(-z)`.  For a
symmetric pairing it follows that the numerator of the edge series vanishes at `z' = -z''`, so
that the division by `z' + z''` is exact, and that the edge series is symmetric.  The symplectic
series form a group and preserve the residue form.

## Main results

* `RMatrix.pairing_invCoeff`: the inverse series is the adjoint of `R(-z)`.
* `RMatrix.sum_neg_one_pow_smul_defectCoeff`: the numerator vanishes at `z' = -z''`.
* `RMatrix.edgeCoeff_zero_left`, `RMatrix.edgeCoeff_mul_add`: the division is exact.
* `RMatrix.eq_edgeCoeff`: the edge series is the only quotient.
* `RMatrix.comm_edgeCoeff`: the edge series is symmetric.
* `RMatrix.exists_series_mul`, `RMatrix.exists_series_inv`: products and inverses of `R`-matrices.
* `RMatrix.sum_residue_pairing`: an `R`-matrix preserves the residue form.
-/

open Finset TensorProduct

noncomputable section

namespace RMatrix

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V}

/-- The inverse series is the adjoint of `R(-z)`: `η(R⁻¹_k x, y) = (-1)^k η(x, R_k y)`. -/
theorem pairing_invCoeff (hη : η.Nondegenerate) (R : RMatrix η) (k : ℕ) (x y : V) :
    η (R.invCoeff k x) y = (-1 : ℂ) ^ k * η x (PowerSeries.coeff k R.series y) := by
  let A := fun p => η.leftAdjointOfNondegenerate hη (PowerSeries.coeff p R.series)
  let P : PowerSeries (Module.End ℂ V) := PowerSeries.mk fun p => (-1 : ℂ) ^ p • A p
  have hA : ∀ p u w, η (A p u) w = η u (PowerSeries.coeff p R.series w) := fun p =>
    η.isAdjointPairLeftAdjointOfNondegenerate hη _
  have hP : P * R.series = 1 := by
    refine PowerSeries.ext fun n => LinearMap.ext fun u => ?_
    refine (η.toDual hη).injective (LinearMap.ext fun w => ?_)
    rw [LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def, PowerSeries.coeff_mul,
      PowerSeries.coeff_one]
    simp only [P, PowerSeries.coeff_mk, LinearMap.sum_apply, map_sum, Module.End.mul_apply,
      LinearMap.smul_apply, map_smul, smul_eq_mul, hA]
    rw [← Finset.Nat.sum_antidiagonal_swap]
    simp only [Prod.fst_swap, Prod.snd_swap]
    refine (R.symplectic n u w).trans ?_
    split_ifs <;> simp
  have h1 : R.series * PowerSeries.invOfUnit R.series 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by rw [R.constantCoeff_series, Units.val_one])
  rw [RMatrix.invCoeff, ← left_inv_eq_right_inv hP h1, PowerSeries.coeff_mk, LinearMap.smul_apply,
    map_smul, LinearMap.smul_apply, smul_eq_mul, hA]

/-- The inverse bivector in a basis and its dual basis. -/
theorem copairing_eq_sum_dualBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (hη : η.Nondegenerate)
    (b : Module.Basis ι ℂ V) :
    η.copairing hη = ∑ i, η.dualBasis hη b i ⊗ₜ[ℂ] b i := by
  have h : (dualTensorHomEquiv ℂ V V).symm LinearMap.id = ∑ i, b.coord i ⊗ₜ[ℂ] b i := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun v => ?_
    simp [dualTensorHomEquiv, b.sum_repr]
  rw [LinearMap.BilinForm.copairing, h, map_sum]
  simp [LinearMap.BilinForm.dualBasis]

/-- An operator moves across the inverse bivector to its adjoint. -/
theorem map_one_copairing (hη : η.Nondegenerate) {B B' : Module.End ℂ V}
    (h : ∀ x y, η (B' x) y = η x (B y)) :
    TensorProduct.map LinearMap.id B (η.copairing hη) =
      TensorProduct.map B' LinearMap.id (η.copairing hη) := by
  classical
  let b := Module.finBasis ℂ V
  have e₁ : ∀ y, y = ∑ j, η (η.dualBasis hη b j) y • b j := fun y => by
    conv_rhs => rw [← b.sum_repr y]
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.BilinForm.apply_dualBasis_left,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (b.sum_repr y).symm
  have e₂ : ∀ x, x = ∑ i, η x (b i) • η.dualBasis hη b i := fun x => by
    conv_lhs => rw [← (η.dualBasis hη b).sum_repr x]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (· • _) (LinearMap.BilinForm.dualBasis_repr_apply hη b x i)
  rw [copairing_eq_sum_dualBasis hη b]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.id_apply]
  conv_lhs => enter [2, i]; rw [e₁ (B (b i)), TensorProduct.tmul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [e₂ (B' (η.dualBasis hη b j)), TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- The inverse bivector of a symmetric pairing is symmetric. -/
theorem comm_copairing (hη : η.Nondegenerate) (hs : η.IsSymm) :
    TensorProduct.comm ℂ V V (η.copairing hη) = η.copairing hη := by
  classical
  let b := Module.finBasis ℂ V
  have e : ∀ x, x = ∑ i, η x (b i) • η.dualBasis hη b i := fun x => by
    conv_lhs => rw [← (η.dualBasis hη b).sum_repr x]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (· • _) (LinearMap.BilinForm.dualBasis_repr_apply hη b x i)
  rw [copairing_eq_sum_dualBasis hη b]
  simp only [map_sum, TensorProduct.comm_tmul]
  conv_lhs => enter [2, i]; rw [e (b i), TensorProduct.sum_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [e (b j), TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, hs.eq]

/-- `(R⁻¹_a ⊗ R⁻¹_c)η⁻¹ = (-1)^c (R⁻¹_a R_c ⊗ 1)η⁻¹`. -/
theorem map_invCoeff_copairing (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η) (a c : ℕ) :
    TensorProduct.map (R.invCoeff a) (R.invCoeff c) (η.copairing hη) =
      (-1 : ℂ) ^ c • TensorProduct.map (R.invCoeff a * PowerSeries.coeff c R.series)
        LinearMap.id (η.copairing hη) := by
  have h1 : TensorProduct.map LinearMap.id (R.invCoeff c) (η.copairing hη) =
      TensorProduct.map ((-1 : ℂ) ^ c • PowerSeries.coeff c R.series) LinearMap.id
        (η.copairing hη) := map_one_copairing hη fun x y => by
    rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hs.eq x,
      pairing_invCoeff hη R, hs.eq y]
  calc TensorProduct.map (R.invCoeff a) (R.invCoeff c) (η.copairing hη)
      = TensorProduct.map (R.invCoeff a) LinearMap.id
          (TensorProduct.map LinearMap.id (R.invCoeff c) (η.copairing hη)) := by
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]; rfl
    _ = TensorProduct.map (R.invCoeff a * ((-1 : ℂ) ^ c • PowerSeries.coeff c R.series))
          LinearMap.id (η.copairing hη) := by
        rw [h1, ← LinearMap.comp_apply, ← TensorProduct.map_comp]; rfl
    _ = _ := by rw [mul_smul_comm, TensorProduct.map_smul_left, LinearMap.smul_apply]

/-- **The numerator of the edge series vanishes at `z' = -z''`.** -/
theorem sum_neg_one_pow_smul_defectCoeff (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η)
    (k : ℕ) :
    ∑ p ∈ antidiagonal k, (-1 : ℂ) ^ p.1 • R.defectCoeff hη p.1 p.2 = 0 := by
  have hmap : ∑ p ∈ antidiagonal k, (-1 : ℂ) ^ p.1 •
      TensorProduct.map (R.invCoeff p.1) (R.invCoeff p.2) (η.copairing hη) =
        if k = 0 then η.copairing hη else 0 := by
    have h := congrArg (fun f : Module.End ℂ V =>
      (-1 : ℂ) ^ k • TensorProduct.mapBilinear (RingHom.id ℂ) V V V V f LinearMap.id
        (η.copairing hη))
      (StableMappingClass.sum_invCoeff_mul_coeff R k)
    simp only [map_sum, LinearMap.sum_apply, Finset.smul_sum, TensorProduct.mapBilinear_apply] at h
    refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) (h.trans ?_)
    · rw [map_invCoeff_copairing hη hs, smul_smul, ← pow_add,
        Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
    · split_ifs with hk
      · subst hk
        simp [Module.End.one_eq_id]
      · simp
  simp only [RMatrix.defectCoeff, smul_sub, Finset.sum_sub_distrib, hmap]
  rw [sub_eq_zero]
  rcases k with _ | k
  · simp
  · rw [if_neg k.succ_ne_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [if_neg (by omega), smul_zero]

/-- **The division by `z' + z''` is exact**: the edge series with `z' = 0` is the numerator
divided by `z''`. -/
theorem edgeCoeff_zero_left (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η) (c : ℕ) :
    R.edgeCoeff hη 0 c = R.defectCoeff hη 0 (c + 1) := by
  have h := sum_neg_one_pow_smul_defectCoeff hη hs R (c + 1)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at h
  simp only [pow_zero, one_smul, Nat.sub_zero, pow_succ, mul_neg_one, neg_smul,
    Finset.sum_neg_distrib, Nat.add_sub_add_right] at h
  rw [neg_add_eq_zero] at h
  rw [RMatrix.edgeCoeff, ← h]
  exact Finset.sum_congr rfl fun j _ => by rw [show 0 + 1 + j = j + 1 by omega]

/-- `(z' + z'')E(z', z'') = η⁻¹ - (R⁻¹(z') ⊗ R⁻¹(z''))η⁻¹`, coefficient by coefficient. -/
theorem edgeCoeff_mul_add (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η) (a c : ℕ) :
    (if a = 0 then 0 else R.edgeCoeff hη (a - 1) c) +
      (if c = 0 then 0 else R.edgeCoeff hη a (c - 1)) = R.defectCoeff hη a c := by
  rcases a with _ | a <;> rcases c with _ | c
  · simpa using (sum_neg_one_pow_smul_defectCoeff hη hs R 0).symm
  · simpa using edgeCoeff_zero_left hη hs R c
  · simp [RMatrix.edgeCoeff]
  · simp only [Nat.add_one_ne_zero, if_false, Nat.add_one_sub_one]
    rw [RMatrix.edgeCoeff, Finset.sum_range_succ', RMatrix.edgeCoeff]
    simp only [pow_zero, one_smul, Nat.add_zero, Nat.sub_zero, pow_succ, mul_neg_one, neg_smul,
      Finset.sum_neg_distrib, Nat.add_sub_add_right]
    rw [Finset.sum_congr rfl fun j _ => by rw [show a + 1 + (j + 1) = a + 1 + 1 + j by omega]]
    abel

/-- The edge series is the only series whose product with `z' + z''` is the numerator. -/
theorem eq_edgeCoeff (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η)
    (E : ℕ → ℕ → V ⊗[ℂ] V)
    (hE : ∀ a c, (if a = 0 then 0 else E (a - 1) c) + (if c = 0 then 0 else E a (c - 1)) =
      R.defectCoeff hη a c) (a c : ℕ) :
    E a c = R.edgeCoeff hη a c := by
  induction c generalizing a with
  | zero => simpa using (hE (a + 1) 0).trans (edgeCoeff_mul_add hη hs R (a + 1) 0).symm
  | succ c ih =>
    have h := (hE (a + 1) (c + 1)).trans (edgeCoeff_mul_add hη hs R (a + 1) (c + 1)).symm
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_one_sub_one, ih (a + 1)] at h
    exact add_right_cancel h

/-- The numerator of the edge series is symmetric. -/
theorem comm_defectCoeff (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η) (a c : ℕ) :
    TensorProduct.comm ℂ V V (R.defectCoeff hη a c) = R.defectCoeff hη c a := by
  rw [RMatrix.defectCoeff, RMatrix.defectCoeff, map_sub, ← TensorProduct.map_comm,
    comm_copairing hη hs]
  refine congrArg (· - _) ?_
  simp only [and_comm (a := c = 0)]
  split_ifs <;> simp [comm_copairing hη hs]

/-- **The edge series is symmetric**: `E(z'', z')` is `E(z', z'')` with its factors exchanged. -/
theorem comm_edgeCoeff (hη : η.Nondegenerate) (hs : η.IsSymm) (R : RMatrix η) (a c : ℕ) :
    TensorProduct.comm ℂ V V (R.edgeCoeff hη a c) = R.edgeCoeff hη c a := by
  refine eq_edgeCoeff hη hs R (fun p q => TensorProduct.comm ℂ V V (R.edgeCoeff hη q p))
    (fun p q => ?_) c a
  rw [← comm_defectCoeff hη hs R q p, ← edgeCoeff_mul_add hη hs R q p, map_add, add_comm]
  split_ifs <;> simp

omit [FiniteDimensional ℂ V] in
/-- The symplectic condition with the sign on the first index. -/
theorem sum_neg_one_pow_pairing (R : RMatrix η) (k : ℕ) (x y : V) :
    ∑ p ∈ antidiagonal k, (-1 : ℂ) ^ p.1 *
      η (PowerSeries.coeff p.1 R.series x) (PowerSeries.coeff p.2 R.series y) =
        if k = 0 then η x y else 0 := by
  have e : ∀ p ∈ antidiagonal k, (-1 : ℂ) ^ p.1 = (-1 : ℂ) ^ k * (-1 : ℂ) ^ p.2 := fun p hp => by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add, mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨p.2, rfl⟩, mul_one]
  rw [Finset.sum_congr rfl fun p hp => by rw [e p hp, mul_assoc], ← Finset.mul_sum,
    R.symplectic k x y]
  split_ifs with hk <;> simp [hk]

omit [FiniteDimensional ℂ V] in
/-- **Residue form.** An `R`-matrix preserves the residue form: with
`(Ru)(z) = ∑ R_p u_q z^{p+q}` the series `η((Ru)(-z), (Rw)(z))` is `η(u(-z), w(z))`.  Shifted by
a power of `z`, this is the statement for Laurent series and the residue at `z = 0`. -/
theorem sum_residue_pairing (R : RMatrix η) (u w : ℕ → V) (m : ℕ) :
    ∑ p ∈ antidiagonal m, (-1 : ℂ) ^ p.1 *
        η (∑ q ∈ antidiagonal p.1, PowerSeries.coeff q.1 R.series (u q.2))
          (∑ q ∈ antidiagonal p.2, PowerSeries.coeff q.1 R.series (w q.2)) =
      ∑ p ∈ antidiagonal m, (-1 : ℂ) ^ p.1 * η (u p.1) (w p.2) := by
  calc _ = ∑ p ∈ antidiagonal m, ∑ x ∈ antidiagonal p.1 ×ˢ antidiagonal p.2,
        (-1 : ℂ) ^ x.1.1 * (-1 : ℂ) ^ x.1.2 *
          η (PowerSeries.coeff x.1.1 R.series (u x.1.2))
            (PowerSeries.coeff x.2.1 R.series (w x.2.2)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_product, LinearMap.map_sum₂, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
    _ = ∑ p ∈ antidiagonal m, ∑ x ∈ antidiagonal p.1 ×ˢ antidiagonal p.2,
        (-1 : ℂ) ^ x.1.1 * (-1 : ℂ) ^ x.2.1 *
          η (PowerSeries.coeff x.1.1 R.series (u x.2.1))
            (PowerSeries.coeff x.1.2 R.series (w x.2.2)) := by
        simp only [Finset.sum_sigma']
        refine Finset.sum_nbij'
          (fun x => ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2), ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2))⟩)
          (fun x => ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2), ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2))⟩)
          ?_ ?_ ?_ ?_ fun _ _ => rfl
        all_goals
          rintro ⟨⟨p₁, p₂⟩, ⟨a, b⟩, c, d⟩ hx
          simp only [Finset.mem_sigma, Finset.mem_product,
            Finset.HasAntidiagonal.mem_antidiagonal, and_true] at hx ⊢
        · omega
        · omega
        all_goals
          obtain ⟨-, rfl, rfl⟩ := hx
          rfl
    _ = ∑ p ∈ antidiagonal m, ∑ q ∈ antidiagonal p.2, (-1 : ℂ) ^ q.1 *
          if p.1 = 0 then η (u q.1) (w q.2) else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← sum_neg_one_pow_pairing R, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ q ∈ antidiagonal m, (-1 : ℂ) ^ q.1 * η (u q.1) (w q.2) := by
        rw [Finset.sum_eq_single ((0, m) : ℕ × ℕ)]
        · simp
        · intro p hp hne
          refine Finset.sum_eq_zero fun q _ => ?_
          rw [if_neg, mul_zero]
          intro h0
          refine hne (Prod.ext h0 ?_)
          have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          dsimp only
          omega
        · simp

omit [FiniteDimensional ℂ V] in
/-- A series with constant term `1` is an `R`-matrix if it has the symplectic condition with the
sign on the first index. -/
theorem exists_series_eq_of_sum (S : PowerSeries (Module.End ℂ V))
    (h0 : PowerSeries.constantCoeff S = 1)
    (h : ∀ k x y, ∑ p ∈ antidiagonal k, (-1 : ℂ) ^ p.1 *
      η (PowerSeries.coeff p.1 S x) (PowerSeries.coeff p.2 S y) = if k = 0 then η x y else 0) :
    ∃ R : RMatrix η, R.series = S := by
  refine ⟨⟨S, h0, fun k x y => ?_⟩, rfl⟩
  have e : ∀ p ∈ antidiagonal k, (-1 : ℂ) ^ p.2 = (-1 : ℂ) ^ k * (-1 : ℂ) ^ p.1 := fun p hp => by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, add_comm, pow_add, mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨p.1, rfl⟩, mul_one]
  rw [Finset.sum_congr rfl fun p hp => by rw [e p hp, mul_assoc], ← Finset.mul_sum, h k x y]
  split_ifs with hk <;> simp [hk]

omit [FiniteDimensional ℂ V] in
/-- **Group law.** The product of two `R`-matrices is an `R`-matrix. -/
theorem exists_series_mul (R R' : RMatrix η) :
    ∃ R'' : RMatrix η, R''.series = R.series * R'.series := by
  refine exists_series_eq_of_sum _
    (by simp [R.constantCoeff_series, R'.constantCoeff_series]) fun k x y => ?_
  simp only [PowerSeries.coeff_mul, LinearMap.sum_apply, Module.End.mul_apply]
  exact (sum_residue_pairing R (fun q => PowerSeries.coeff q R'.series x)
    (fun q => PowerSeries.coeff q R'.series y) k).trans (sum_neg_one_pow_pairing R' k x y)

omit [FiniteDimensional ℂ V] in
/-- **Group law.** The inverse series of an `R`-matrix is an `R`-matrix. -/
theorem exists_series_inv (R : RMatrix η) :
    ∃ R' : RMatrix η, R'.series = PowerSeries.invOfUnit R.series 1 := by
  refine exists_series_eq_of_sum _ (by simp) fun k x y => ?_
  have hu : ∀ (v : V) (j : ℕ), ∑ q ∈ antidiagonal j,
      PowerSeries.coeff q.1 R.series (R.invCoeff q.2 v) = if j = 0 then v else 0 := fun v j => by
    have h := congrArg (fun f : Module.End ℂ V => f v)
      (StableMappingClass.sum_coeff_mul_invCoeff R j)
    simp only [LinearMap.sum_apply, Module.End.mul_apply] at h
    rw [h]
    split_ifs <;> simp
  have h := sum_residue_pairing R (fun q => R.invCoeff q x) (fun q => R.invCoeff q y) k
  simp only [hu] at h
  refine h.symm.trans ?_
  rcases k with _ | k
  · simp
  · rw [if_neg k.succ_ne_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rcases Nat.eq_zero_or_pos p.1 with h1 | h1
    · rw [if_neg (show p.2 ≠ 0 by omega), map_zero, mul_zero]
    · rw [if_neg h1.ne', map_zero, LinearMap.zero_apply, mul_zero]

end RMatrix

end
