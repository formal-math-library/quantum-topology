import Canon.Algebra.Vertex.FieldTheory.Basic.Sanity
import Canon.Algebra.Vertex.FieldTheory.VertexAlgebra
import Canon.Lemmas.ComplementaryLemmas.VertexModes.BosonEnergy
import Canon.Lemmas.ComplementaryLemmas.VertexModes.ConstantGrading
import Canon.Lemmas.ComplementaryLemmas.VertexModes.EnvelopingModules
import Canon.Lemmas.ComplementaryLemmas.VertexModes.WeightGrading
import Canon.Lemmas.Vertex.BosonAlgebra

noncomputable section

open VertexOperator TensorProduct LieAlgebra LieAlgebra.AffineKacMoody Topology

namespace VertexAlgebra

/-- Every endomorphism of `ℚ` commutes with every other. -/
theorem rat_end_lie_eq_zero (f g : Module.End ℚ ℚ) : ⁅f, g⁆ = 0 := by
  have key : ∀ (φ : Module.End ℚ ℚ) (x : ℚ), φ x = x * φ 1 := fun φ x => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [Ring.lie_def, sub_eq_zero]
  ext
  rw [Module.End.mul_apply, Module.End.mul_apply, key f (g 1), key g (f 1), mul_comm]

/-- The constant family `δ_{k,0}` has modes bounded below. -/
theorem ratIdField_bddBelow (x : ℚ) :
    BddBelow (Function.support fun k : ℤ => (if k = 0 then 1 else 0 : Module.End ℚ ℚ) x) := by
  refine ⟨0, fun k hk => ?_⟩
  by_contra h
  exact hk (by simp [show k ≠ 0 by omega])

/-- The identity field on `ℚ`. -/
def ratIdField : VertexOperator ℚ ℚ :=
  VertexOperator.of_coeff (fun k => if k = 0 then 1 else 0) ratIdField_bddBelow

/-- The modes of the identity field: `id_n = δ_{n,-1}`. -/
theorem ratIdField_ncoeff (n : ℤ) : ratIdField[[n]] = if n = -1 then 1 else 0 := by
  rw [ratIdField, ncoeff_of_coeff]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

/-- The ground field `ℚ` as a vertex algebra: `|0⟩ = 1`, `T = 0`, `Y(a, z) = a · id`. -/
def ratUnitVertexAlgebra : VertexAlgebra ℚ ℚ where
  vacuum := 1
  translation := 0
  Y := LinearMap.toSpanSingleton ℚ _ ratIdField
  Y_vacuum n := by simp [ratIdField_ncoeff]
  ncoeff_vacuum a n hn := by simp [ratIdField_ncoeff, show n ≠ -1 by omega]
  ncoeff_neg_one_vacuum a := by simp [ratIdField_ncoeff]
  translation_vacuum := rfl
  lie_translation a n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Ring.lie_def]
    · simp [ratIdField_ncoeff, Ring.lie_def, show n - 1 ≠ -1 by omega]
  locality a b := ⟨0, fun m n => by
    rw [Finset.sum_eq_zero]
    intro i _
    rw [rat_end_lie_eq_zero, smul_zero]⟩

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (A : VertexAlgebra R V)

/-- The axioms are consistent: `ℚ` is a vertex algebra with vacuum `1`. -/
theorem exists_vacuum_eq_one : ∃ B : VertexAlgebra ℚ ℚ, B.vacuum = 1 := ⟨ratUnitVertexAlgebra, rfl⟩

/-- `T a = a_(-2)|0⟩`, so `T = -∂_t` is forced by the fields. -/
theorem translation_apply_eq_ncoeff_neg_two_vacuum (a : V) :
    A.translation a = ((A.Y a)[[-2]]) A.vacuum := by
  have h := LinearMap.congr_fun (A.lie_translation a (-1)) A.vacuum
  simpa [Ring.lie_def, A.ncoeff_neg_one_vacuum, A.translation_vacuum] using h

/-- `∂_z^{(0)} A = A`. -/
theorem hasseDeriv_zero (B : VertexOperator R V) : VertexOperator.hasseDeriv 0 B = B := by
  ext v k
  change (LaurentSeries.hasseDeriv R 0 ((HahnModule.of R).symm (B v))).coeff k = _
  rw [LaurentSeries.hasseDeriv_zero]
  rfl

/-- `(∂_z A)_(n) = -n A_(n-1)`: `∂_z^{(1)}` matches `[T, A_(n)] = -n A_(n-1)`. -/
theorem hasseDeriv_one_ncoeff (B : VertexOperator R V) (n : ℤ) :
    (VertexOperator.hasseDeriv 1 B)[[n]] = (-n) • B[[n - 1]] := by
  ext v
  change Ring.choose (-n - 1 + ((1 : ℕ) : ℤ)) 1 • ((HahnModule.of R).symm (B v)).coeff
    (-n - 1 + ((1 : ℕ) : ℤ)) = (-n) • ((HahnModule.of R).symm (B v)).coeff (-(n - 1) - 1)
  rw [Ring.choose_one_right, show -n - 1 + ((1 : ℕ) : ℤ) = -n by omega,
    show -(n - 1) - 1 = -n by omega]

/-- The unit vertex algebra is commutative (degenerate: every vertex algebra on `ℚ` is, since
`Module.End ℚ ℚ` is commutative; see `VertexModule.mulVertexAlgebra_isCommutative`). -/
theorem unit_isCommutative : ratUnitVertexAlgebra.IsCommutative := fun _ _ _ _ =>
  sub_eq_zero.1 (by rw [← Ring.lie_def]; exact rat_end_lie_eq_zero _ _)

/-- In a commutative vertex algebra `a_(n) b = 0` for `n ≥ 0`. -/
theorem IsCommutative.ncoeff_eq_zero (h : A.IsCommutative) (a b : V) (n : ℤ) (hn : 0 ≤ n) :
    ((A.Y a)[[n]]) b = 0 :=
  calc ((A.Y a)[[n]]) b = ((A.Y a)[[n]]) (((A.Y b)[[-1]]) A.vacuum) := by
        rw [A.ncoeff_neg_one_vacuum]
    _ = ((A.Y b)[[-1]]) (((A.Y a)[[n]]) A.vacuum) := LinearMap.congr_fun (h a b n (-1)).eq _
    _ = 0 := by rw [A.ncoeff_vacuum a n hn, map_zero]

/-- `|0⟩ ∈ Z(V)`. -/
theorem vacuum_mem_center : A.vacuum ∈ A.center :=
  show ∀ (a : V) (n : ℤ), 0 ≤ n → ((A.Y a)[[n]]) A.vacuum = 0 from A.ncoeff_vacuum

/-- A commutative vertex algebra is its own centre. -/
theorem IsCommutative.center_eq_top (h : A.IsCommutative) : A.center = ⊤ :=
  eq_top_iff.2 fun b _ => show ∀ (a : V) (n : ℤ), 0 ≤ n → ((A.Y a)[[n]]) b = 0 from
    fun a n hn => h.ncoeff_eq_zero A a b n hn

/-- `(TA)_[n] + n A_[n-1] = 0` in `U⁰(V)`, i.e. `(TA)_[n] = -n A_[n-1]`. -/
theorem fourierMode_translation (a : V) (n : ℤ) :
    A.fourierMode (A.translation a) n + (n : R) • A.fourierMode a (n - 1) = 0 := by
  unfold VertexAlgebra.fourierMode
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add, Submodule.Quotient.mk_eq_zero,
    LinearMap.mem_range]
  refine ⟨Finsupp.single n a, ?_⟩
  rw [Finsupp.lsum_single]
  simp [Int.cast_smul_eq_zsmul]

/-- A bracket satisfying (3.2-2) kills `|0⟩_[k]` on the right: `[A_[m], |0⟩_[k]] = 0`. -/
theorem IsFourierModeBracket.vacuum_right {β : A.FourierModes →ₗ[R] A.FourierModes →ₗ[R]
    A.FourierModes} (h : A.IsFourierModeBracket β) (a : V) (m k : ℤ) :
    β (A.fourierMode a m) (A.fourierMode A.vacuum k) = 0 := by
  rw [h]
  exact finsum_eq_zero_of_forall_eq_zero fun n => by
    rw [A.ncoeff_vacuum a n (Int.natCast_nonneg n), VertexAlgebra.fourierMode, Finsupp.single_zero,
      Submodule.Quotient.mk_zero, smul_zero]

/-- `A ⊗ tⁿ ↦ A_(n)`: the residue map sends `tⁿ` to the `n`-th mode. -/
theorem residueMap_tmul_single (a : V) (n : ℤ) :
    A.residueMap (a ⊗ₜ HahnSeries.single n (1 : R)) = (A.Y a)[[n]] := by
  ext v
  rw [VertexAlgebra.residueMap, TensorProduct.lift.tmul]
  change ((HahnModule.of R).symm (HahnSeries.single n (1 : R) • A.Y a v)).coeff (-1) =
    ((HahnModule.of R).symm (A.Y a v)).coeff (-n - 1)
  rw [show (-1 : ℤ) = n +ᵥ (-n - 1) by rw [vadd_eq_add]; ring, HahnModule.coeff_single_smul_vadd,
    one_smul]

/-- `|0⟩ ⊗ tⁿ ↦ δ_{n,-1}`. -/
theorem residueMap_vacuum (n : ℤ) :
    A.residueMap (A.vacuum ⊗ₜ HahnSeries.single n (1 : R)) = if n = -1 then 1 else 0 := by
  rw [residueMap_tmul_single, A.Y_vacuum]

/-- The zero bracket satisfies the extended bracket on `U(V)` for a commutative vertex algebra
(all `a_(n) b`, `n ≥ 0`, vanish), so `IsCompletedFourierModeBracket` is satisfiable. -/
theorem IsCommutative.isCompletedFourierModeBracket_zero (h : A.IsCommutative) :
    A.IsCompletedFourierModeBracket 0 := fun a b f g => by
  rw [LinearMap.zero_apply, LinearMap.zero_apply]
  exact (finsum_eq_zero_of_forall_eq_zero fun n => by
    rw [h.ncoeff_eq_zero A a b n (Int.natCast_nonneg n), TensorProduct.zero_tmul,
      Submodule.Quotient.mk_zero]).symm

/-- `∂_t^{(n)} tᵐ = C(m, n) t^{m-n}`. -/
theorem hasseDeriv_single (n : ℕ) (m : ℤ) :
    LaurentSeries.hasseDeriv R n (HahnSeries.single m (1 : R)) =
      HahnSeries.single (m - n) ((Ring.choose m n : ℤ) • (1 : R)) := by
  ext j
  rw [LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases hj : j = m - n
  · rw [if_pos (by omega), if_pos hj, hj, sub_add_cancel]
  · rw [if_neg (by omega), if_neg hj, smul_zero]

/-- The boundary `n = 0` of the centre: if `a_(0) b ≠ 0` for some `a`, then `b ∉ Z(V)`. -/
theorem not_mem_center_of_ncoeff_zero {a b : V} (h : ((A.Y a)[[0]]) b ≠ 0) : b ∉ A.center :=
  fun hb => h (hb a 0 le_rfl)

/-- `0_[n] = 0` in `U⁰(V)`. -/
theorem fourierMode_zero (n : ℤ) : A.fourierMode 0 n = 0 := by
  rw [VertexAlgebra.fourierMode, Finsupp.single_zero, Submodule.Quotient.mk_zero]

/-- The zero bracket satisfies (3.2-2) on a commutative vertex algebra (all `a_(n) b`, `n ≥ 0`,
vanish), so `IsFourierModeBracket` is satisfiable. -/
theorem IsCommutative.isFourierModeBracket_zero (h : A.IsCommutative) :
    A.IsFourierModeBracket 0 := fun a b m k => by
  rw [LinearMap.zero_apply, LinearMap.zero_apply]
  exact (finsum_eq_zero_of_forall_eq_zero fun n => by
    rw [h.ncoeff_eq_zero A a b n (Int.natCast_nonneg n), fourierMode_zero, smul_zero]).symm

/-- If only `a_(1) b` survives among the `a_(n) b`, `n ≥ 0` (as for `b = a` a Heisenberg current),
then `[A_[m], B_[k]] = m (A_(1) B)_[m+k-1]`: this pins the binomial `C(m, n)` and the index
`m + k - n` of (3.2-2). -/
theorem IsFourierModeBracket.apply_of_ncoeff_eq_zero {β : A.FourierModes →ₗ[R]
    A.FourierModes →ₗ[R] A.FourierModes} (h : A.IsFourierModeBracket β) {a b : V}
    (hab : ∀ n : ℕ, n ≠ 1 → ((A.Y a)[[n]]) b = 0) (m k : ℤ) :
    β (A.fourierMode a m) (A.fourierMode b k) =
      (m : R) • A.fourierMode (((A.Y a)[[1]]) b) (m + k - 1) := by
  rw [h, finsum_eq_single _ 1 fun n hn => by rw [hab n hn, fourierMode_zero, smul_zero],
    Nat.cast_one, Ring.choose_one_right, Int.cast_smul_eq_zsmul]

/-- `|0⟩_[k]` has degree `-k - 1` when `|0⟩` has degree `0`. -/
theorem vacuum_mem_fourierModesGrading (𝒱 : ℤ → Submodule R V) (h : A.vacuum ∈ 𝒱 0) (k : ℤ) :
    A.fourierMode A.vacuum k ∈ A.fourierModesGrading 𝒱 (-k - 1) :=
  Submodule.subset_span ⟨0, k, A.vacuum, h, by omega, rfl⟩

/-- The relation `(TA)_[n] = -n A_[n-1]` is homogeneous: if `T` raises degree by `1`, then
`(TA)_[n]` and `A_[n-1]` lie in the same piece `-n + deg A` (with `deg A_[n] = n + deg A - 1` they
would lie in degrees `n + deg A` and `n + deg A - 2`). -/
theorem fourierMode_translation_mem_fourierModesGrading (𝒱 : ℤ → Submodule R V) {a : V} {m : ℤ}
    (ha : a ∈ 𝒱 m) (hTa : A.translation a ∈ 𝒱 (m + 1)) (n : ℤ) :
    A.fourierMode (A.translation a) n ∈ A.fourierModesGrading 𝒱 (-n + m) ∧
      A.fourierMode a (n - 1) ∈ A.fourierModesGrading 𝒱 (-n + m) :=
  ⟨Submodule.subset_span ⟨m + 1, n, A.translation a, hTa, by omega, rfl⟩,
    Submodule.subset_span ⟨m, n - 1, a, ha, by omega, rfl⟩⟩

end VertexAlgebra

namespace VertexModule

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup M] [Module R M]
  {A : VertexAlgebra R V}

/-- The zero space is a module over every vertex algebra. -/
theorem nonempty_punit : Nonempty (VertexModule A PUnit) :=
  ⟨{ Y := 0
     Y_vacuum := fun _ => Subsingleton.elim _ _
     borcherds := fun _ _ _ _ _ _ => Subsingleton.elim _ _ }⟩

/-- On a nonzero module `Y_M(|0⟩, z) ≠ 0`. -/
theorem Y_vacuum_ne_zero [Nontrivial M] (N : VertexModule A M) : N.Y A.vacuum ≠ 0 := by
  intro h0
  have := N.Y_vacuum (-1)
  rw [h0, map_zero, Pi.zero_apply, if_pos rfl] at this
  exact zero_ne_one this

/-- The Borcherds identity at `r = 0`: `[a_(m), b_(n)] = ∑_j C(m, j) (a_(j) b)_(m+n-j)`. -/
theorem commutator (N : VertexModule A M) (a b : V) (m n : ℤ) (c : M) :
    ((N.Y a)[[m]]) (((N.Y b)[[n]]) c) - ((N.Y b)[[n]]) (((N.Y a)[[m]]) c) =
      ∑ᶠ j : ℕ, Ring.choose m j • ((N.Y (((A.Y a)[[j]]) b))[[m + n - j]]) c := by
  have h := N.borcherds a b m n 0 c
  conv at h => rhs; rw [finsum_eq_single _ 0 fun j hj => by
    rw [Ring.choose_zero_pos ℤ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul] ]
  simpa using h.symm

end VertexModule

namespace VertexModule

/-- `(-1)^k (-1)^k = 1`. -/
theorem neg_one_pow_mul_self (k : ℕ) : (-1 : ℤ) ^ k * (-1) ^ k = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- `C(-(p+1), s) = (-1)^s C(p+s, s)`. -/
theorem choose_neg_succ (p s : ℕ) :
    Ring.choose (-((p + 1 : ℕ) : ℤ)) s = (-1) ^ s * ((p + s).choose s : ℤ) := by
  rw [Ring.choose_neg, show ((p + 1 : ℕ) : ℤ) + s - 1 = ((p + s : ℕ) : ℤ) by push_cast; ring,
    Ring.choose_natCast, Units.smul_def, Int.coe_negOnePow_natCast, smul_eq_mul]

/-- The Borcherds identity of the unit vertex algebra, read off at the one contributing `j`. -/
theorem unit_borcherds_int (m n r : ℤ) (h : m + n + r = -2) :
    (if r ≤ -1 then Ring.choose m (-1 - r).toNat else 0) =
      (if n ≤ -1 then (-1) ^ (-1 - n).toNat * Ring.choose r (-1 - n).toNat else 0) -
      (r.negOnePow : ℤ) * (if m ≤ -1 then (-1) ^ (-1 - m).toNat * Ring.choose r (-1 - m).toNat
        else 0) := by
  rcases le_or_gt r (-1) with hr | hr
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, r = -((p + 1 : ℕ) : ℤ) := ⟨(-1 - r).toNat, by omega⟩
    rw [if_pos hr, show (-1 - -((p + 1 : ℕ) : ℤ)).toNat = p by omega]
    rcases le_or_gt n (-1) with hn | hn
    · obtain ⟨s, rfl⟩ : ∃ s : ℕ, n = -((s + 1 : ℕ) : ℤ) := ⟨(-1 - n).toNat, by omega⟩
      obtain rfl : m = ((p + s : ℕ) : ℤ) := by push_cast at h ⊢; omega
      rw [if_pos hn, if_neg (by omega), mul_zero, sub_zero,
        show (-1 - -((s + 1 : ℕ) : ℤ)).toNat = s by omega, choose_neg_succ, ← mul_assoc,
        neg_one_pow_mul_self, one_mul, Ring.choose_natCast, Nat.choose_symm_add]
    · rw [if_neg (by omega), zero_sub]
      rcases le_or_gt m (-1) with hm | hm
      · obtain ⟨t, rfl⟩ : ∃ t : ℕ, m = -((t + 1 : ℕ) : ℤ) := ⟨(-1 - m).toNat, by omega⟩
        have ht : t = n.toNat - p := by push_cast at h; omega
        rw [if_pos hm, show (-1 - -((t + 1 : ℕ) : ℤ)).toNat = t by omega, choose_neg_succ,
          choose_neg_succ, Int.negOnePow_neg, Int.coe_negOnePow_natCast, add_comm t p,
          show (p + t).choose t = (p + t).choose p from Nat.choose_symm_add.symm]
        linear_combination (-(-1) ^ p * ((p + t).choose p : ℤ)) * neg_one_pow_mul_self t
      · obtain ⟨m', rfl⟩ : ∃ m' : ℕ, m = m' := ⟨m.toNat, by omega⟩
        rw [if_neg (by omega), mul_zero, neg_zero, Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · obtain ⟨ρ, rfl⟩ : ∃ ρ : ℕ, r = ρ := ⟨r.toNat, by omega⟩
    rw [if_neg (by omega), Int.coe_negOnePow_natCast]
    rcases le_or_gt n (-1) with hn | hn <;> rcases le_or_gt m (-1) with hm | hm
    · obtain ⟨s, hs⟩ : ∃ s : ℕ, (-1 - n).toNat = s := ⟨_, rfl⟩
      obtain ⟨t, ht⟩ : ∃ t : ℕ, (-1 - m).toNat = t := ⟨_, rfl⟩
      obtain rfl : ρ = s + t := by omega
      rw [if_pos hn, if_pos hm, hs, ht, Ring.choose_natCast, Ring.choose_natCast,
        ← Nat.choose_symm_add, pow_add]
      linear_combination ((-1) ^ s * ((s + t).choose s : ℤ)) * neg_one_pow_mul_self t
    · rw [if_pos hn, if_neg (by omega), Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · rw [if_neg (by omega), if_pos hm, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · omega

/-- The modes of the unit vertex algebra `ℚ`: `a_(k) c = δ_{k,-1} a c`. -/
theorem unitY_apply (a c : ℚ) (k : ℤ) :
    ((VertexAlgebra.ratUnitVertexAlgebra.Y a)[[k]]) c = if k = -1 then a * c else 0 := by
  simp only [VertexAlgebra.ratUnitVertexAlgebra, LinearMap.toSpanSingleton_apply, map_smul]
  rw [Pi.smul_apply, LinearMap.smul_apply, VertexAlgebra.ratIdField_ncoeff]
  split_ifs <;> simp

/-- The Borcherds identity for the fields of the unit vertex algebra `ℚ` acting on itself. -/
theorem unit_borcherds (a b : ℚ) (m n r : ℤ) (c : ℚ) :
    ∑ᶠ j : ℕ, Ring.choose m j • ((VertexAlgebra.ratUnitVertexAlgebra.Y
        (((VertexAlgebra.ratUnitVertexAlgebra.Y a)[[r + j]]) b))[[m + n - j]]) c =
      ∑ᶠ j : ℕ, ((-1 : ℤ) ^ j * Ring.choose r j) •
        (((VertexAlgebra.ratUnitVertexAlgebra.Y a)[[m + r - j]])
          (((VertexAlgebra.ratUnitVertexAlgebra.Y b)[[n + j]]) c) -
        (r.negOnePow : ℤ) • ((VertexAlgebra.ratUnitVertexAlgebra.Y b)[[n + r - j]])
          (((VertexAlgebra.ratUnitVertexAlgebra.Y a)[[m + j]]) c)) := by
  simp only [unitY_apply, smul_sub]
  by_cases h : m + n + r = -2
  · have hL : ∑ᶠ j : ℕ, Ring.choose m j •
        (if m + n - j = -1 then (if r + j = -1 then a * b else 0) * c else 0) =
        (if r ≤ -1 then Ring.choose m (-1 - r).toNat else 0) • (a * b * c) := by
      rcases le_or_gt r (-1) with hr | hr
      · rw [finsum_eq_single _ (-1 - r).toNat (fun j hj => by split_ifs <;> first | omega | simp),
          if_pos hr, if_pos (by omega), if_pos (by omega)]
      · rw [finsum_eq_zero_of_forall_eq_zero (fun j => by split_ifs <;> first | omega | simp),
          if_neg (by omega), zero_smul]
    have hR1 : ∑ᶠ j : ℕ, ((-1 : ℤ) ^ j * Ring.choose r j) •
        (if m + r - j = -1 then a * (if n + j = -1 then b * c else 0) else 0) =
        (if n ≤ -1 then (-1) ^ (-1 - n).toNat * Ring.choose r (-1 - n).toNat else 0) •
          (a * b * c) := by
      rcases le_or_gt n (-1) with hn | hn
      · rw [finsum_eq_single _ (-1 - n).toNat (fun j hj => by split_ifs <;> first | omega | simp),
          if_pos hn, if_pos (by omega), if_pos (by omega), mul_assoc]
      · rw [finsum_eq_zero_of_forall_eq_zero (fun j => by split_ifs <;> first | omega | simp),
          if_neg (by omega), zero_smul]
    have hR2 : ∑ᶠ j : ℕ, ((-1 : ℤ) ^ j * Ring.choose r j) • (r.negOnePow : ℤ) •
        (if n + r - j = -1 then b * (if m + j = -1 then a * c else 0) else 0) =
        ((r.negOnePow : ℤ) * (if m ≤ -1 then (-1) ^ (-1 - m).toNat * Ring.choose r (-1 - m).toNat
          else 0)) • (a * b * c) := by
      rcases le_or_gt m (-1) with hm | hm
      · rw [finsum_eq_single _ (-1 - m).toNat (fun j hj => by split_ifs <;> first | omega | simp),
          if_pos hm, if_pos (by omega), if_pos (by omega), smul_smul, mul_comm _ (r.negOnePow : ℤ)]
        ring_nf
      · rw [finsum_eq_zero_of_forall_eq_zero (fun j => by split_ifs <;> first | omega | simp),
          if_neg (by omega), mul_zero, zero_smul]
    rw [finsum_sub_distrib, hL, hR1, hR2, ← sub_smul, unit_borcherds_int m n r h]
    · exact (Set.finite_singleton (-1 - n).toNat).subset fun j hj => by
        by_contra hne
        rw [Set.mem_singleton_iff] at hne
        exact hj (by dsimp only; split_ifs <;> first | omega | simp)
    · exact (Set.finite_singleton (-1 - m).toNat).subset fun j hj => by
        by_contra hne
        rw [Set.mem_singleton_iff] at hne
        exact hj (by dsimp only; split_ifs <;> first | omega | simp)
  · rw [finsum_eq_zero_of_forall_eq_zero, finsum_eq_zero_of_forall_eq_zero] <;> intro j <;>
      split_ifs <;> first | omega | simp

/-- The unit vertex algebra `ℚ` as a module over itself: the adjoint module `M = V`, `Y_M = Y`
(every vertex algebra is a module over itself).
See more: Frenkel, Langlands correspondence for loop groups, §7.2.1, p. 202, prose.
Catalogue: rt-def-module-vertex-algebra. -/
def unitAdjoint : VertexModule VertexAlgebra.ratUnitVertexAlgebra ℚ where
  Y := VertexAlgebra.ratUnitVertexAlgebra.Y
  Y_vacuum := VertexAlgebra.ratUnitVertexAlgebra.Y_vacuum
  borcherds := unit_borcherds

end VertexModule

namespace CoordinateFreeVertexStructure

attribute [local instance] LieRing.ofAssociativeRing

/-- `a ⊗ f ↦ a f_{-1}`, which kills the relations `(Ta) ⊗ f + a ⊗ ∂_t f` of `ratUnit`. -/
def ratUnitResidue : ℚ ⊗[ℚ] LaurentSeries ℚ →ₗ[ℚ] ℚ :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun a f => a * f.coeff (-1))
    (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => smul_mul_assoc _ _ _)
    (fun a f g => by rw [HahnSeries.coeff_add', Pi.add_apply, mul_add])
    (fun r a f => by rw [HahnSeries.coeff_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]))

end CoordinateFreeVertexStructure

namespace VertexOperator

/-- The family `δ_{k,j}` has modes bounded below. -/
theorem ratMonoField_bddBelow (j : ℤ) (x : ℚ) :
    BddBelow (Function.support fun k : ℤ => (if k = j then 1 else 0 : Module.End ℚ ℚ) x) := by
  refine ⟨j, fun k hk => ?_⟩
  by_contra h
  exact hk (by simp [show k ≠ j by omega])

/-- The field `z^j · Id` on `ℚ`. -/
def ratMonoField (j : ℤ) : VertexOperator ℚ ℚ :=
  VertexOperator.of_coeff (fun k => if k = j then 1 else 0) (ratMonoField_bddBelow j)

theorem ratMonoField_coeff (j k : ℤ) (b c : ℚ) :
    ((HahnModule.of ℚ).symm (b • ratMonoField j c)).coeff k = if k = j then b * c else 0 := by
  rw [← LinearMap.map_smul, ratMonoField, of_coeff_apply_coeff]
  split_ifs <;> simp

/-- With `T = 0` and `Y_M(b, z) = b z`, the `z`-coefficient of `Y_{V,M}(c, z) b` is `-bc`: the
`-z` of `e^{zT} Y_M(b, -z) c`. -/
theorem intertwining_ratMonoField_coeff_one (b c : ℚ) :
    HVertexOperator.coeff (intertwining (LinearMap.toSpanSingleton ℚ _ (ratMonoField 1)) 0 c) 1 b =
      -(b * c) := by
  rw [HVertexOperator.coeff_apply_apply]
  simp [intertwining, LaurentSeries.powerSeriesMap, LaurentSeries.negVarModule]
  rw [finsum_eq_single _ 0 (fun k hk => by simp [zero_pow hk])]
  simp [ratMonoField_coeff]

/-- With `T = Id` and `Y_M(b, z) = b · Id`, the `z^l`-coefficient of `Y_{V,M}(c, z) b` is
`bc / l!`: the `e^{+zT}` with divided powers. -/
theorem intertwining_ratMonoField_zero_coeff (b c : ℚ) (l : ℕ) :
    HVertexOperator.coeff (intertwining (LinearMap.toSpanSingleton ℚ _ (ratMonoField 0)) 1 c) l b =
      ((l.factorial : ℚ))⁻¹ * (b * c) := by
  rw [HVertexOperator.coeff_apply_apply]
  simp [intertwining, LaurentSeries.powerSeriesMap, LaurentSeries.negVarModule]
  rw [finsum_eq_single _ l (fun k hk => by
    simp [ratMonoField_coeff, show (l : ℤ) - k ≠ 0 by omega])]
  simp [ratMonoField_coeff]

end VertexOperator

namespace FockShift

/-- `exp(0) = 1`. -/
theorem expSeriesCoeff_zero {P : Type*} [AddCommGroup P] [Module ℚ P] (q : ℕ) :
    Module.End.expSeriesCoeff (fun _ => (0 : Module.End ℚ P)) q = if q = 0 then 1 else 0 := by
  have h0 : PowerSeries.mk (fun _ => (0 : Module.End ℚ P)) = 0 := by
    ext n; simp
  simp only [Module.End.expSeriesCoeff, ite_self, h0]
  rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [zero_pow hj]) (by simp)]
  simp [PowerSeries.coeff_one]

/-- `[w^p] exp(w) = 1/p!`. -/
theorem expSeriesCoeff_X (p : ℕ) :
    Module.End.expSeriesCoeff (fun m => if m = 1 then (1 : Module.End ℚ ℚ) else 0) p =
      ((p.factorial : ℚ))⁻¹ • 1 := by
  have hX : PowerSeries.mk (fun n => if n = 0 then (0 : Module.End ℚ ℚ) else
      if n = 1 then 1 else 0) = PowerSeries.X := by
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_X]; split_ifs <;> first | rfl | omega
  simp only [Module.End.expSeriesCoeff, hX, PowerSeries.coeff_X_pow]
  rw [Finset.sum_eq_single p (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

/-- `[w] exp(∑ c_n w^n) = c_1`. -/
theorem expSeriesCoeff_one {P : Type*} [AddCommGroup P] [Module ℚ P] (c : ℕ → Module.End ℚ P) :
    Module.End.expSeriesCoeff c 1 = c 1 := by
  simp [Module.End.expSeriesCoeff, Finset.sum_range_succ, PowerSeries.coeff_one]

/-- Fock data over `ℚ` with `γ_{-1} = Id` and all other modes zero (`(γ, γ) = 0`). -/
def ratOne : FockShift ℚ ℚ ℚ where
  mode n := if n = -1 then 1 else 0
  norm := 0
  lie_mode m n := by split_ifs <;> simp [Ring.lie_def]
  mode_zero := if_neg (by omega)
  shift := LinearMap.id
  modeQ n := if n = -1 then 1 else 0
  shift_comp_mode _ _ := by rw [LinearMap.id_comp, LinearMap.comp_id]
  modeQ_zero := by rw [if_neg (by omega), zero_smul]
  annihilation_finite _ := ⟨1, fun q hq => by
    have : (fun n : ℕ => -(algebraMap ℚ ℚ) (n : ℚ)⁻¹ •
        (if (n : ℤ) = -1 then (1 : Module.End ℚ ℚ) else 0)) = fun _ => 0 := by
      funext n; rw [if_neg (by omega), smul_zero]
    rw [this, expSeriesCoeff_zero, if_neg (by omega)]
    rfl⟩

theorem ratOne_mode (n : ℤ) : ratOne.mode n = if n = -1 then 1 else 0 := rfl

/-- For `γ_{-1} = 1`, the `z^p`-coefficient of `V_γ(z) v` is `v / p!`: `V_γ(z) = exp(γ_{-1} z)`
on `π_0`, which tests the creation exponential and its sign. -/
theorem ratOne_vertexOperator_coeff (p : ℕ) (v : ℚ) :
    HVertexOperator.coeff ratOne.vertexOperator (p : ℤ) v = ((p.factorial : ℚ))⁻¹ * v := by
  rw [HVertexOperator.coeff_apply_apply]
  simp only [FockShift.vertexOperator, LaurentSeries.powerSeriesMap, FockShift.annihilation]
  simp
  have hann : (fun n : ℕ => -(((n : ℚ))⁻¹ • ratOne.mode (n : ℤ))) = fun _ => 0 := by
    funext n; rw [ratOne_mode, if_neg (by omega)]; simp
  have hcre : (fun m : ℕ => ((m : ℚ))⁻¹ • ratOne.mode (-(m : ℤ)))
      = fun m => if m = 1 then 1 else 0 := by
    funext m; by_cases hm : m = 1
    · subst hm; simp [ratOne_mode]
    · rw [ratOne_mode, if_neg (by omega), if_neg hm, smul_zero]
  simp only [hann, hcre]
  rw [finsum_eq_single _ p (fun k hk => by
    by_cases hpk : p ≤ k
    · rw [if_pos hpk, expSeriesCoeff_zero, if_neg (by omega)]; simp
    · rw [if_neg hpk]; simp)]
  rw [if_pos le_rfl, Nat.sub_self, expSeriesCoeff_zero, if_pos rfl, expSeriesCoeff_X]
  simp [ratOne]

/-- `N(x, y) = (y, 0)`, a square-zero endomorphism of `ℚ²`. -/
def ratNil : Module.End ℚ (ℚ × ℚ) := LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ

theorem ratNil_mul_self : ratNil * ratNil = 0 := by
  refine LinearMap.ext fun x => ?_
  simp [ratNil]

/-- The annihilation exponent `-∑_{n>0} γ_n w^n / n` for `γ_1 = N`, all other modes zero. -/
theorem ratNil_expSeriesCoeff {q : ℕ} (hq : 2 ≤ q) :
    Module.End.expSeriesCoeff (fun n : ℕ => -algebraMap ℚ ℚ (n : ℚ)⁻¹ •
      (if (n : ℤ) = 1 then ratNil else 0)) q = 0 := by
  set g := PowerSeries.mk fun n : ℕ => if n = 0 then (0 : Module.End ℚ (ℚ × ℚ)) else
      -algebraMap ℚ ℚ (n : ℚ)⁻¹ • (if (n : ℤ) = 1 then ratNil else 0) with hg
  have hgg : g * g = 0 := by
    refine PowerSeries.ext fun i => ?_
    simp only [PowerSeries.coeff_mul, map_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [hg, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    split_ifs <;> simp [ratNil_mul_self]
  rw [Module.End.expSeriesCoeff, ← hg]
  refine Finset.sum_eq_zero fun k _ => ?_
  match k with
  | 0 => rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega), smul_zero]
  | 1 =>
    rw [pow_one, hg, PowerSeries.coeff_mk, if_neg (by omega), if_neg (by omega), smul_zero,
      smul_zero]
  | k + 2 => rw [pow_add, pow_two, hgg, mul_zero, map_zero, smul_zero]

/-- Fock-type data on `ℚ²` with `γ_1 = N` square-zero and all other modes zero (`(γ, γ) = 0`):
`V_γ(z) = 1 - N z⁻¹`, which exercises the annihilation exponential. -/
def ratNilShift : FockShift ℚ (ℚ × ℚ) (ℚ × ℚ) where
  mode n := if n = 1 then ratNil else 0
  norm := 0
  lie_mode m n := by split_ifs <;> simp [Ring.lie_def]
  mode_zero := if_neg (by omega)
  shift := LinearMap.id
  modeQ n := if n = 1 then ratNil else 0
  shift_comp_mode _ _ := by rw [LinearMap.id_comp, LinearMap.comp_id]
  modeQ_zero := by rw [if_neg (by omega), zero_smul]
  annihilation_finite _ := ⟨2, fun q hq => by rw [ratNil_expSeriesCoeff hq]; rfl⟩

/-- The `z⁻¹`-coefficient of `V_γ(z) (0, 1)` is `-N (0, 1) = (-1, 0)`: the factor
`exp(-∑_{n>0} γ_n z^{-n} / n)` with its sign and its `z^{-n}`. -/
theorem ratNilShift_vertexOperator_coeff_neg_one :
    HVertexOperator.coeff ratNilShift.vertexOperator (-1) (0, 1) = (-1, 0) := by
  rw [HVertexOperator.coeff_apply_apply]
  simp only [FockShift.vertexOperator, LaurentSeries.powerSeriesMap, FockShift.annihilation]
  simp only [ratNilShift, Algebra.algebraMap_self, map_inv₀, map_natCast, smul_ite, smul_zero,
    LinearMap.id_comp, Nat.cast_eq_one, LinearMap.coe_mk, AddHom.coe_mk,
    HahnSeries.ofSuppBddBelow_coeff, tsub_le_iff_right, zero_add, neg_sub, Equiv.symm_apply_apply,
    Int.reduceNeg, Int.neg_ofNat_le_natCast, ↓reduceIte, sub_neg_eq_add, Int.toNat_natCast_add_one]
  have hcre : (fun m : ℕ => if -(m : ℤ) = 1 then ((m : ℚ))⁻¹ • ratNil else 0) = fun _ => 0 := by
    funext m
    rw [if_neg (by omega)]
  rw [hcre, finsum_eq_single _ 0 (fun k hk => by
      rw [expSeriesCoeff_zero, if_neg hk, LinearMap.zero_apply]),
    expSeriesCoeff_zero, if_pos rfl, zero_add, expSeriesCoeff_one]
  simp [ratNil]

/-- The `n = 0` case of `[γ_n, V_γ(z)] = (γ, γ) z^n V_γ(z)`, coefficientwise, for every
`FockShift`: `γ_0 V_γ(z) - V_γ(z) γ_0 = (γ, γ) V_γ(z)`, since `γ_0 = 0` on `π_0` and
`γ_0 = (γ, γ)` on `π_γ`. -/
theorem modeQ_zero_vertexOperator_sub {R P Q : Type*} [CommRing R] [Algebra ℚ R]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] (F : FockShift R P Q) (k : ℤ)
    (v : P) :
    F.modeQ 0 (HVertexOperator.coeff F.vertexOperator k v) -
      HVertexOperator.coeff F.vertexOperator k (F.mode 0 v) =
      F.norm • HVertexOperator.coeff F.vertexOperator (k - 0) v := by
  rw [F.mode_zero, LinearMap.zero_apply, map_zero, sub_zero, sub_zero, F.modeQ_zero,
    LinearMap.smul_apply, Module.End.one_apply]

end FockShift

namespace VertexModule

variable (B : Type*) [CommRing B] [Algebra ℚ B]

/-- The family `δ_{k,0} (a ·)` has modes bounded below. -/
theorem mulField_bddBelow (a : B) (x : B) : BddBelow (Function.support fun k : ℤ =>
    (if k = 0 then LinearMap.mulLeft ℚ a else 0 : Module.End ℚ B) x) := by
  refine ⟨0, fun k hk => ?_⟩
  by_contra h
  exact hk (by simp [show k ≠ 0 by omega])

/-- The field `Y(a, z) = a ·`: multiplication by `a`, the mode `a_(-1)` only. -/
def mulField (a : B) : VertexOperator ℚ B :=
  VertexOperator.of_coeff (fun k => if k = 0 then LinearMap.mulLeft ℚ a else 0)
    (mulField_bddBelow B a)

theorem mulField_ncoeff (a : B) (n : ℤ) :
    (mulField B a)[[n]] = if n = -1 then LinearMap.mulLeft ℚ a else 0 := by
  rw [mulField, ncoeff_of_coeff]
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

/-- `a ↦ Y(a, z) = a ·`. -/
def mulY : B →ₗ[ℚ] VertexOperator ℚ B where
  toFun := mulField B
  map_add' a b := by
    ext v k
    change ((HahnModule.of ℚ).symm (mulField B (a + b) v)).coeff k =
      ((HahnModule.of ℚ).symm (mulField B a v + mulField B b v)).coeff k
    rw [HahnModule.of_symm_add, HahnSeries.coeff_add', Pi.add_apply, mulField, mulField, mulField,
      of_coeff_apply_coeff, of_coeff_apply_coeff, of_coeff_apply_coeff]
    split_ifs <;> simp [add_mul]
  map_smul' r a := by
    ext v k
    change ((HahnModule.of ℚ).symm (mulField B (r • a) v)).coeff k =
      r • ((HahnModule.of ℚ).symm (mulField B a v)).coeff k
    rw [mulField, mulField,
      of_coeff_apply_coeff, of_coeff_apply_coeff]
    split_ifs <;> simp

theorem mulY_apply (a c : B) (k : ℤ) :
    (((mulY B a)[[k]]) c) = if k = -1 then a * c else 0 := by
  change ((mulField B a)[[k]]) c = _
  rw [mulField_ncoeff]
  split_ifs <;> rfl

/-- The vertex algebra of the commutative algebra `B` with zero derivation: `|0⟩ = 1`, `T = 0`,
`Y(a, z) = a ·`. -/
def mulVertexAlgebra : VertexAlgebra ℚ B where
  vacuum := 1
  translation := 0
  Y := mulY B
  Y_vacuum n := by
    change (mulField B 1)[[n]] = _
    rw [mulField_ncoeff, LinearMap.mulLeft_one]
    rfl
  ncoeff_vacuum a n hn := by rw [mulY_apply, if_neg (by omega)]
  ncoeff_neg_one_vacuum a := by rw [mulY_apply, if_pos rfl, mul_one]
  translation_vacuum := rfl
  lie_translation a n := by
    refine LinearMap.ext fun c => ?_
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero, sub_zero, LinearMap.smul_apply,
      mulY_apply]
    split_ifs with h
    · rw [show n = 0 by omega, neg_zero, zero_smul]
    · rw [smul_zero]
  locality a b := ⟨0, fun m n => by
    rw [Finset.sum_range_one, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, one_smul]
    refine LinearMap.ext fun c => ?_
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, mulY_apply,
      mulY_apply, mulY_apply, mulY_apply, LinearMap.zero_apply]
    split_ifs <;> simp only [mul_zero, sub_self, mul_left_comm]
    ⟩

/-- The Borcherds identity for `B` acting on itself by multiplication. -/
theorem mul_borcherds (a b : B) (m n r : ℤ) (c : B) :
    ∑ᶠ j : ℕ, Ring.choose m j • (((mulVertexAlgebra B).Y
        ((((mulVertexAlgebra B).Y a)[[r + j]]) b))[[m + n - j]]) c =
      ∑ᶠ j : ℕ, ((-1 : ℤ) ^ j * Ring.choose r j) •
        ((((mulVertexAlgebra B).Y a)[[m + r - j]]) ((((mulVertexAlgebra B).Y b)[[n + j]]) c) -
        (r.negOnePow : ℤ) • (((mulVertexAlgebra B).Y b)[[n + r - j]])
          ((((mulVertexAlgebra B).Y a)[[m + j]]) c)) := by
  change ∑ᶠ j : ℕ, Ring.choose m j • ((mulY B (((mulY B a)[[r + j]]) b))[[m + n - j]]) c =
      ∑ᶠ j : ℕ, ((-1 : ℤ) ^ j * Ring.choose r j) •
        (((mulY B a)[[m + r - j]]) (((mulY B b)[[n + j]]) c) -
        (r.negOnePow : ℤ) • ((mulY B b)[[n + r - j]]) (((mulY B a)[[m + j]]) c))
  simp only [mulY_apply, smul_sub]
  by_cases h : m + n + r = -2
  · have hL : ∑ᶠ j : ℕ, Ring.choose m j •
        (if m + n - j = -1 then (if r + j = -1 then a * b else 0) * c else 0) =
        (if r ≤ -1 then Ring.choose m (-1 - r).toNat else 0) • (a * b * c) := by
      rcases le_or_gt r (-1) with hr | hr
      · rw [finsum_eq_single _ (-1 - r).toNat (fun j hj => by split_ifs <;> first | omega | simp),
          if_pos hr, if_pos (by omega), if_pos (by omega)]
      · rw [finsum_eq_zero_of_forall_eq_zero (fun j => by split_ifs <;> first | omega | simp),
          if_neg (by omega), zero_smul]
    have hR1 : ∑ᶠ j : ℕ, ((-1 : ℤ) ^ j * Ring.choose r j) •
        (if m + r - j = -1 then a * (if n + j = -1 then b * c else 0) else 0) =
        (if n ≤ -1 then (-1) ^ (-1 - n).toNat * Ring.choose r (-1 - n).toNat else 0) •
          (a * b * c) := by
      rcases le_or_gt n (-1) with hn | hn
      · rw [finsum_eq_single _ (-1 - n).toNat (fun j hj => by split_ifs <;> first | omega | simp),
          if_pos hn, if_pos (by omega), if_pos (by omega), mul_assoc]
      · rw [finsum_eq_zero_of_forall_eq_zero (fun j => by split_ifs <;> first | omega | simp),
          if_neg (by omega), zero_smul]
    have hR2 : ∑ᶠ j : ℕ, ((-1 : ℤ) ^ j * Ring.choose r j) • (r.negOnePow : ℤ) •
        (if n + r - j = -1 then b * (if m + j = -1 then a * c else 0) else 0) =
        ((r.negOnePow : ℤ) * (if m ≤ -1 then (-1) ^ (-1 - m).toNat * Ring.choose r (-1 - m).toNat
          else 0)) • (a * b * c) := by
      rcases le_or_gt m (-1) with hm | hm
      · rw [finsum_eq_single _ (-1 - m).toNat (fun j hj => by split_ifs <;> first | omega | simp),
          if_pos hm, if_pos (by omega), if_pos (by omega), smul_smul, mul_comm _ (r.negOnePow : ℤ),
          mul_left_comm b a c, mul_assoc]
      · rw [finsum_eq_zero_of_forall_eq_zero (fun j => by split_ifs <;> first | omega | simp),
          if_neg (by omega), mul_zero, zero_smul]
    rw [finsum_sub_distrib, hL, hR1, hR2, ← sub_smul, unit_borcherds_int m n r h]
    · exact (Set.finite_singleton (-1 - n).toNat).subset fun j hj => by
        by_contra hne
        rw [Set.mem_singleton_iff] at hne
        exact hj (by dsimp only; split_ifs <;> first | omega | simp)
    · exact (Set.finite_singleton (-1 - m).toNat).subset fun j hj => by
        by_contra hne
        rw [Set.mem_singleton_iff] at hne
        exact hj (by dsimp only; split_ifs <;> first | omega | simp)
  · rw [finsum_eq_zero_of_forall_eq_zero, finsum_eq_zero_of_forall_eq_zero] <;> intro j <;>
      split_ifs <;> first | omega | simp

/-- A commutative algebra `B` with zero derivation as a module over its own vertex algebra:
`Y_M(a, z) = a ·`.
See more: Frenkel, Langlands correspondence for loop groups, §7.2.1, p. 202, prose.
Catalogue: rt-def-module-vertex-algebra. -/
def mulAdjoint : VertexModule (mulVertexAlgebra B) B where
  Y := mulY B
  Y_vacuum := (mulVertexAlgebra B).Y_vacuum
  borcherds := mul_borcherds B

/-- `ℚ[X]` as a module over its own vertex algebra (zero derivation), `Y_M(f, z) = f ·`.
See more: Frenkel, Langlands correspondence for loop groups, §7.2.1, p. 202, prose.
Catalogue: rt-def-module-vertex-algebra. -/
def polyAdjoint : VertexModule (mulVertexAlgebra (Polynomial ℚ)) (Polynomial ℚ) :=
  mulAdjoint (Polynomial ℚ)

/-- The model `ℚ[X]` is not scalar: `Y_M(X, z)` has the mode `X_(-1) 1 = X`. -/
theorem polyAdjoint_Y_X : ((polyAdjoint.Y Polynomial.X)[[-1]]) 1 = Polynomial.X := by
  change (((mulY (Polynomial ℚ)) Polynomial.X)[[-1]]) 1 = _
  rw [mulY_apply, if_pos rfl, mul_one]

/-- Test of rt-def-commutative-vertex-algebra at zero derivation: the vertex algebra of any
commutative `ℚ`-algebra `B` (`Y(a, z) = a ·`, `T = 0`) is commutative. On `B = ℚ[X]` the
endomorphism ring is not commutative, so this is not automatic.
See more: Frenkel, Langlands correspondence for loop groups, §2.2.2, p. 42, prose.
Catalogue: rt-def-commutative-vertex-algebra -/
theorem mulVertexAlgebra_isCommutative : (mulVertexAlgebra B).IsCommutative := by
  intro a b m n
  refine LinearMap.ext fun c => ?_
  change ((mulY B a)[[m]]) (((mulY B b)[[n]]) c) = ((mulY B b)[[n]]) (((mulY B a)[[m]]) c)
  simp only [mulY_apply]
  split_ifs <;> ring

end VertexModule

namespace ComplementaryLemmas.EnvelopingAlgebraSanity

open ComplementaryLemmas.VertexAlgebra
open _root_.VertexAlgebra.BasicSanity (ofAlgebra)
open _root_.VertexAlgebra.EnvelopingAlgebra (leftIdeal)

section General

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {A : VertexAlgebra R V}
  (g : A.Grading)

/-- `a_[n] ∈ I_N` for `a` of degree `m` and `n ≥ N + m`, not merely `n ≥ N`. -/
theorem mem_leftIdeal {N m n : ℤ} {a : V} (ha : a ∈ g.piece m) (hn : N + m ≤ n) :
    ofMode A g n a ∈ leftIdeal A g N :=
  VertexModes.mem_modeIdeal ha hn

/-- `I_N` decreases in `N`. -/
theorem leftIdeal_antitone {N N' : ℤ} (h : N ≤ N') : leftIdeal A g N' ≤ leftIdeal A g N :=
  VertexModes.modeIdeal_anti h

/-- When only `a₍₁₎ b` survives among the `a₍ₙ₎ b` with `n ≥ 0`, the commutator of `a_[m]` and
`b_[k]` is `m (a₍₁₎ b)_[m+k-1]`. -/
theorem commutator_of_ncoeff_eq_zero {a b : V} (hab : ∀ n : ℕ, n ≠ 1 → ((A.Y a)[[n]]) b = 0)
    (m k : ℤ) :
    envelopingMode g a m * envelopingMode g b k - envelopingMode g b k * envelopingMode g a m =
      m • envelopingMode g (((A.Y a)[[1]]) b) (m + k - 1) := by
  have h0 (n : ℤ) : envelopingMode g (0 : V) n = 0 := by
    rw [← toEnveloping_ofMode, map_zero, map_zero]
  rw [envelopingMode_commutator, finsum_eq_single _ 1 fun n hn => by rw [hab n hn, h0, smul_zero],
    Nat.cast_one, Ring.choose_one_right]

end General

section Commutative

variable {R V : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  {A : VertexAlgebra R V} (g : A.Grading) (hT : A.translation = 0)

include hT

/-- When the translation operator is zero, only the modes of index `-1` are not zero. -/
theorem envelopingMode_of_ne (a : V) {n : ℤ} (hn : n ≠ -1) : envelopingMode g a n = 0 := by
  have h := envelopingMode_translation g a (n + 1)
  have h0 : envelopingMode g (0 : V) (n + 1) = 0 := by
    rw [← toEnveloping_ofMode, map_zero, map_zero]
  rw [add_sub_cancel_right, hT, LinearMap.zero_apply, h0, ← Int.cast_smul_eq_zsmul R] at h
  have h1 := congrArg (fun x => algebraMap ℚ R ((-(n + 1) : ℤ) : ℚ)⁻¹ • x) h
  rw [smul_zero, smul_smul, ← map_intCast (algebraMap ℚ R), ← map_mul,
    inv_mul_cancel₀ (Int.cast_ne_zero.2 (by omega)), map_one, one_smul] at h1
  exact h1.symm

/-- When the translation operator is zero, the mode of `a₍₋₁₎ b` is the product. -/
theorem envelopingMode_mul (a b : V) :
    envelopingMode g a (-1) * envelopingMode g b (-1) =
      envelopingMode g (((A.Y a)[[-1]]) b) (-1) := by
  refine ((hasSum_envelopingMode g a b (-1)).unique (hasSum_single (-1 : ℤ) fun k hk => ?_)).symm
  rw [envelopingMode_of_ne g hT a hk, zero_mul, mul_zero, ite_self]

end Commutative

section OfAlgebra

open VertexModes (constantGrading)

/-- The coefficient `|0⟩_[-1]` is the unit, for the vertex algebra of the functions on two
points. -/
theorem envelopingMode_vacuum_pair :
    envelopingMode (constantGrading (Fin 2)) (1 : Fin 2 → ℂ) (-1) = 1 :=
  envelopingMode_vacuum (constantGrading (Fin 2))

/-- The idempotents among the functions on two points give idempotents. -/
theorem envelopingMode_mul_pair :
    envelopingMode (constantGrading (Fin 2)) (Pi.single 0 1 : Fin 2 → ℂ) (-1) *
      envelopingMode (constantGrading (Fin 2)) (Pi.single 0 1 : Fin 2 → ℂ) (-1) =
        envelopingMode (constantGrading (Fin 2)) (Pi.single 0 1 : Fin 2 → ℂ) (-1) := by
  rw [envelopingMode_mul (constantGrading (Fin 2)) rfl]
  congr 1
  change ((CFT.ConstantField.piField (Fin 2) _)[[-1]]) _ = _
  rw [CFT.ConstantField.ncoeff_piField_apply, if_pos rfl, ← Pi.single_mul, one_mul]

variable {S : Type*} [CommRing S] [Algebra ℚ S] (g : (ofAlgebra ℚ S).Grading)

/-- The enveloping algebra of a commutative algebra in bounded degrees, with zero translation
operator, is the algebra itself. -/
theorem exists_algEquiv_ofAlgebra {K : ℤ} (hK : ∀ m < K, g.piece m = ⊥) :
    ∃ e : S ≃ₐ[ℚ] (ofAlgebra ℚ S).EnvelopingAlgebra g, ∀ a, e a = envelopingMode g a (-1) := by
  let i : S →ₐ[ℚ] (ofAlgebra ℚ S).EnvelopingAlgebra g :=
    AlgHom.ofLinearMap ((toEnveloping g).toLinearMap ∘ₗ ofMode (ofAlgebra ℚ S) g (-1))
      (envelopingMode_vacuum g) fun a b => ((envelopingMode_mul g rfl a b).trans (by
        rw [_root_.VertexAlgebra.BasicSanity.ofAlgebra_ncoeff_neg_one]; rfl)).symm
  let φ (n : ℤ) : S →ₗ[ℚ] S := if n = -1 then LinearMap.id else 0
  have hφ (n : ℤ) (hn : n ≠ -1) (a : S) : φ n a = 0 := by simp only [φ, if_neg hn]; rfl
  have hφ1 (a : S) : φ (-1) a = a := by simp only [φ, if_pos]; rfl
  let : UniformSpace S := ⊥
  have : DiscreteTopology S := inferInstance
  have hT (a : S) (n : ℤ) : φ n ((ofAlgebra ℚ S).translation a) = -n • φ (n - 1) a := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [neg_zero, zero_smul]
      exact map_zero _
    · rw [hφ (n - 1) (by omega), smul_zero]
      exact map_zero _
  have hc (a b : S) (m k : ℤ) : φ m a * φ k b - φ k b * φ m a =
      ∑ᶠ j : ℕ, (Ring.choose m j : ℤ) • φ (m + k - j) ((((ofAlgebra ℚ S).Y a)[[j]]) b) := by
    rw [mul_comm, sub_self, finsum_eq_zero_of_forall_eq_zero fun j => by
      rw [_root_.VertexAlgebra.BasicSanity.ofAlgebra_ncoeff_of_ne ℚ S a b j (by omega), map_zero,
        smul_zero] ]
  have hs (U : Set S) (hU : U ∈ 𝓝 0) : ∃ N : ℤ, (VertexModes.modeIdeal g φ N : Set S) ⊆ U := by
    refine ⟨-K, fun x hx => ?_⟩
    have h : VertexModes.modeIdeal g φ (-K) = ⊥ := by
      refine Submodule.span_eq_bot.2 ?_
      rintro _ ⟨m, n, a, ha, hn, rfl⟩
      rcases eq_or_ne n (-1) with rfl | hn1
      · rw [hK m (by omega), Submodule.mem_bot] at ha
        rw [ha, map_zero]
      · exact hφ n hn1 a
    rw [h] at hx
    rw [(Submodule.mem_bot S).1 hx]
    exact mem_of_mem_nhds hU
  have ho (a b : S) (n : ℤ) : HasSum (fun k : ℤ => if k < 0 then φ k a * φ (n - k - 1) b
      else φ (n - k - 1) b * φ k a) (φ n ((((ofAlgebra ℚ S).Y a)[[-1]]) b)) := by
    rw [_root_.VertexAlgebra.BasicSanity.ofAlgebra_ncoeff_neg_one]
    have h : φ n (a * b) = if (-1 : ℤ) < 0 then φ (-1) a * φ (n - -1 - 1) b
        else φ (n - -1 - 1) b * φ (-1) a := by
      rw [if_pos (by norm_num), hφ1, show n - -1 - 1 = n by ring]
      rcases eq_or_ne n (-1) with rfl | hn
      · rw [hφ1, hφ1]
      · rw [hφ n hn, hφ n hn, mul_zero]
    rw [h]
    refine hasSum_single (-1 : ℤ) fun k hk => ?_
    rw [hφ k hk, zero_mul, mul_zero, ite_self]
  obtain ⟨f, ⟨hf, hfφ⟩, -⟩ := existsUnique_hom g φ hT hc hs (hφ1 1) ho
  have hi : Continuous i := continuous_of_discreteTopology
  refine ⟨AlgEquiv.ofAlgHom i f (hom_ext g (hi.comp hf) continuous_id fun a n => ?_)
    (AlgHom.ext fun a => (hfφ a (-1)).trans (hφ1 a)), fun a => rfl⟩
  rcases eq_or_ne n (-1) with rfl | hn
  · exact congrArg i ((hfφ a (-1)).trans (hφ1 a))
  · rw [envelopingMode_of_ne g rfl a hn, map_zero, map_zero]

end OfAlgebra

section Boson

open BosonFock MvPolynomial

/-- The vertex algebra of a free boson, graded by the weights. -/
def bosonGrading : chiralAlgebra.toVertexAlgebra.Grading := VertexModes.weightGrading chiralAlgebra

/-- The products of the current with itself. -/
theorem ncoeff_current_current (n : ℕ) :
    ((chiralAlgebra.toVertexAlgebra.Y (X 0))[[n]]) (X 0) = if n = 1 then (1 : Fock) else 0 := by
  change ((stateField (X 0))[[n]]) (X 0) = _
  rw [stateField_X_zero, ncoeff_current]
  rcases n with _ | _ | n
  · rw [Nat.cast_zero, mode_zero, zero_smul, if_neg zero_ne_one]
  · rw [zero_add, if_pos rfl, show ((1 : ℕ) : ℤ) = (0 : ℕ) + 1 by norm_num, mode_pos, pderiv_X_self,
      Nat.cast_zero, zero_add, one_smul]
  · rw [if_neg (by omega), Nat.cast_succ, mode_pos, pderiv_X_of_ne (by omega), smul_zero]

/-- The enveloping algebra of the vertex algebra of a free boson contains the oscillators, with
`[b_[1], b_[-1]] = 1`. -/
theorem envelopingMode_commutator_boson :
    envelopingMode bosonGrading (X 0 : Fock) 1 * envelopingMode bosonGrading (X 0 : Fock) (-1) -
      envelopingMode bosonGrading (X 0 : Fock) (-1) * envelopingMode bosonGrading (X 0 : Fock) 1 =
        1 := by
  rw [commutator_of_ncoeff_eq_zero bosonGrading fun n hn => by
    rw [ncoeff_current_current, if_neg hn], one_smul]
  have h := ncoeff_current_current 1
  rw [if_pos rfl, Nat.cast_one] at h
  rw [h]
  exact envelopingMode_vacuum bosonGrading

/-- The enveloping algebra of the vertex algebra of a free boson is not zero; indeed it contains the
whole Fock space. -/
theorem envelopingMode_boson_injective :
    Function.Injective fun a : Fock => envelopingMode bosonGrading a (-1) :=
  envelopingMode_neg_one_injective bosonGrading fun _ => VertexModes.weightPiece_of_neg _

/-- The energy of a free boson, half of this coefficient of the normally ordered square of the
current, is not zero in the enveloping algebra. -/
theorem envelopingMode_square_current_ne_zero :
    envelopingMode (VertexModes.weightGrading chiralAlgebra)
      (((chiralAlgebra.toVertexAlgebra.Y (X 0))[[-1]]) (X 0)) 1 ≠ 0 :=
  VertexModes.envelopingMode_square_current_ne_zero

end Boson

end ComplementaryLemmas.EnvelopingAlgebraSanity

end
