/-
Lusztig's skew derivations as the two parts of the commutator with a generator `F_i`.
-/
import Mathlib.RingTheory.Flat.Basic
import Canon.Lemmas.QuantumGroup.CartanIndependent
import Canon.QuantumGroup.LusztigPBW

/-!
# The skew derivations and the commutator with `F_i`

Let `U` be the quantum group at Lusztig's parameter `v`, the inverse of the variable of `ℚ(q)`, and
identify `f` with `U⁺` by `θ_j ↦ E_j`.  Then `LusztigAlgebraB.derRight C i` and
`LusztigAlgebraB.der C i` are the only maps `r_i` and `_i r` of `f` to itself with
`[x, F_i] = (r_i(x) K_i - K_i⁻¹ _i r(x)) / (v_i - v_i⁻¹)` for all `x`.

## Main statements

* `Checks.SkewDerivation.commutator_F_iff`
-/

open QuantumGroup TensorProduct

namespace Checks.SkewDerivation

variable {I : Type*} (C : CartanDatum I)

open Classical in
/-- The commutator of a noncommutative polynomial `P` in elements `G_j` with an element `Y` such
that `[G_j, Y] = δ_ij c (K - K')`, where `K` and `K'` pass the `G_j` as `K_i` and `K_i⁻¹` do. -/
theorem lift_commutator {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A] (G : I → A) (Y K K' : A)
    (i : I) (c : RatFunc ℚ)
    (h1 : ∀ j, G j * Y - Y * G j = if j = i then c • (K - K') else 0)
    (h2 : ∀ j, K * G j = ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (G j * K))
    (h3 : ∀ j, G j * K' = ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing i j)) • (K' * G j))
    (P : FreeAlgebra (RatFunc ℚ) I) :
    FreeAlgebra.lift (RatFunc ℚ) G P * Y - Y * FreeAlgebra.lift (RatFunc ℚ) G P =
      c • (FreeAlgebra.lift (RatFunc ℚ) G (LusztigFree.derRight C i P) * K -
        K' * FreeAlgebra.lift (RatFunc ℚ) G (LusztigFree.der C i P)) := by
  set φ := FreeAlgebra.lift (RatFunc ℚ) G
  have hφ (j : I) : φ (FreeAlgebra.ι (RatFunc ℚ) j) = G j := FreeAlgebra.lift_ι_apply _ j
  have hK (w : List I) : K * φ (LusztigFree.word w) =
      φ (LusztigFree.twist C i (LusztigFree.word w)) * K := by
    induction w with
    | nil => simp [LusztigFree.word_nil]
    | cons j w ih =>
      rw [LusztigFree.word_cons, map_mul, map_mul, map_mul, LusztigFree.twist_ι, map_smul, hφ,
        ← mul_assoc, h2, smul_mul_assoc, mul_assoc, ih, smul_mul_assoc, smul_mul_assoc, mul_assoc]
  induction P using LusztigFree.induction_word with
  | hw w =>
    induction w with
    | nil => simp [LusztigFree.word_nil]
    | cons j w ih =>
      have hsplit : G j * φ (LusztigFree.word w) * Y - Y * (G j * φ (LusztigFree.word w)) =
          G j * (φ (LusztigFree.word w) * Y - Y * φ (LusztigFree.word w)) +
            (G j * Y - Y * G j) * φ (LusztigFree.word w) := by
        noncomm_ring
      rw [LusztigFree.word_cons, map_mul, hφ, hsplit, ih, h1, LusztigFree.derRight_ι_mul,
        LusztigFree.der_ι_mul, map_add, map_add, map_smul, map_mul, map_mul, hφ, mul_smul_comm,
        mul_sub, ← mul_assoc (G j) K', h3]
      by_cases hj : j = i
      · rw [if_pos hj, if_pos hj, if_pos hj, smul_mul_assoc c, sub_mul K, hK]
        simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, smul_sub, smul_add, mul_assoc]
        abel
      · rw [if_neg hj, if_neg hj, if_neg hj, zero_mul, add_zero, map_zero, zero_add, zero_add]
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  | hadd x y hx hy =>
    rw [map_add, add_mul, mul_add, add_sub_add_comm, hx, hy, ← smul_add, map_add, map_add, map_add,
      map_add, add_mul, mul_add, add_sub_add_comm]
  | hsmul a x hx =>
    rw [map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, hx, map_smul, map_smul, map_smul,
      map_smul, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_comm]

/-- In the quantum group the elements `K_μ z` and `K_ν z'`, for `μ ≠ ν` and `z`, `z'` in `U⁺`, are
equal only if both are zero. -/
theorem eq_zero_of_K_mul_eq {k Λ : Type*} [Field k] [AddCommGroup Λ] {q : kˣ} {R : LatticeDatum C Λ}
    {μ ν : Λ} (hμ : μ ≠ ν) {z z' : Uq k q R}
    (hz : z ∈ Algebra.adjoin k (Set.range (Uq.E k q R)))
    (hz' : z' ∈ Algebra.adjoin k (Set.range (Uq.E k q R)))
    (h : Uq.K k q R μ * z = Uq.K k q R ν * z') : z = 0 := by
  obtain ⟨φ, hφ⟩ := Uq.exists_triangular_equiv k q R
  let κ (μ : Λ) : Algebra.adjoin k (Set.range (Uq.K k q R)) :=
    ⟨Uq.K k q R μ, Algebra.subset_adjoin ⟨μ, rfl⟩⟩
  have hκ : LinearIndependent k κ :=
    LinearIndependent.of_comp (Subalgebra.val _).toLinearMap (Uq.linearIndependent_K k q R)
  have key : (((1 : Algebra.adjoin k (Set.range (Uq.F k q R))) ⊗ₜ[k] κ μ) ⊗ₜ[k]
      (⟨z, hz⟩ : Algebra.adjoin k (Set.range (Uq.E k q R)))) = (1 ⊗ₜ[k] κ ν) ⊗ₜ[k] ⟨z', hz'⟩ :=
    φ.injective (by simpa [hφ, κ] using h)
  obtain ⟨f, hf⟩ := LinearMap.exists_extend (Finsupp.lapply μ ∘ₗ hκ.repr)
  have hf' (ρ : Λ) : f (κ ρ) = Finsupp.single ρ 1 μ := by
    have h1 := LinearMap.congr_fun hf (⟨κ ρ, Submodule.subset_span ⟨ρ, rfl⟩⟩ :
      Submodule.span k (Set.range κ))
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, hκ.repr_eq_single ρ _ rfl] at h1
  have h1 := congrArg (TensorProduct.map
    ((TensorProduct.rid k (Algebra.adjoin k (Set.range (Uq.F k q R)))).toLinearMap ∘ₗ
      LinearMap.lTensor _ f) LinearMap.id) key
  simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.lTensor_tmul, hf',
    LinearEquiv.coe_coe, TensorProduct.rid_tmul, LinearMap.id_apply, Finsupp.single_eq_same,
    one_smul, Finsupp.single_eq_of_ne hμ, zero_smul, TensorProduct.zero_tmul] at h1
  have : Nontrivial (Uq k q R) :=
    nontrivial_of_ne _ _ ((Uq.linearIndependent_K k q R).ne_zero 0)
  exact congrArg Subtype.val (Algebra.TensorProduct.includeRight_injective (R := k)
    (A := Algebra.adjoin k (Set.range (Uq.F k q R))) (algebraMap k _).injective
    (h1.trans (map_zero _).symm))

/-- In the quantum group `z K_μ` lies in `K_μ U⁺` for `z` in `U⁺`. -/
theorem exists_mul_K_eq {k Λ : Type*} [Field k] [AddCommGroup Λ] {q : kˣ} {R : LatticeDatum C Λ}
    (μ : Λ) {z : Uq k q R} (hz : z ∈ Algebra.adjoin k (Set.range (Uq.E k q R))) :
    ∃ w ∈ Algebra.adjoin k (Set.range (Uq.E k q R)), z * Uq.K k q R μ = Uq.K k q R μ * w := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨j, rfl⟩ := hz
    refine ⟨((q ^ (-R.pairing j μ) : kˣ) : k) • Uq.E k q R j,
      Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self j)) _, ?_⟩
    rw [mul_smul_comm, Uq.K_mul_E, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel,
      zpow_zero, Units.val_one, one_smul]
  | algebraMap r => exact ⟨_, Subalgebra.algebraMap_mem _ r, Algebra.commutes _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨w, hw, hxw⟩ := hx
    obtain ⟨w', hw', hyw⟩ := hy
    exact ⟨w + w', add_mem hw hw', by rw [add_mul, hxw, hyw, mul_add]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨w, hw, hxw⟩ := hx
    obtain ⟨w', hw', hyw⟩ := hy
    exact ⟨w * w', mul_mem hw hw', by rw [mul_assoc, hyw, ← mul_assoc, hxw, mul_assoc]⟩

/-- The skew derivations are the two parts of the commutator with `F_i` in the quantum group: for
maps `D` and `D'` of `f` to itself, `[x, F_i] = (D(x) K_i - K_i⁻¹ D'(x)) / (v_i - v_i⁻¹)` for all
`x` if and only if `D = r_i` and `D' = _i r`. -/
theorem commutator_F_iff (i : I) (D D' : LusztigAlgebraB C → LusztigAlgebraB C) :
    (∀ x, LusztigAlgebraB.toUqPos C x * Uq.F (RatFunc ℚ) _ (RootDatum.rootLattice C) i -
        Uq.F (RatFunc ℚ) _ (RootDatum.rootLattice C) i * LusztigAlgebraB.toUqPos C x =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ - RatFunc.X ^ C.d i)⁻¹ •
        (LusztigAlgebraB.toUqPos C (D x) *
            Uq.K (RatFunc ℚ) _ _ ((RootDatum.rootLattice C).root i) -
          Uq.K (RatFunc ℚ) _ _ (-(RootDatum.rootLattice C).root i) *
            LusztigAlgebraB.toUqPos C (D' x))) ↔
      D = LusztigAlgebraB.derRight C i ∧ D' = LusztigAlgebraB.der C i := by
  set v : (RatFunc ℚ)ˣ := (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹
  set R := RootDatum.rootLattice C
  have hv (n : ℤ) : ((v ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X ^ (-n) := by
    simp [v]
  have key (x : LusztigAlgebraB C) : LusztigAlgebraB.toUqPos C x * Uq.F (RatFunc ℚ) v R i -
      Uq.F (RatFunc ℚ) v R i * LusztigAlgebraB.toUqPos C x =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ - RatFunc.X ^ C.d i)⁻¹ •
        (LusztigAlgebraB.toUqPos C (LusztigAlgebraB.derRight C i x) *
            Uq.K (RatFunc ℚ) v R (R.root i) -
          Uq.K (RatFunc ℚ) v R (-R.root i) *
            LusztigAlgebraB.toUqPos C (LusztigAlgebraB.der C i x)) := by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine lift_commutator C (Uq.E (RatFunc ℚ) v R) (Uq.F (RatFunc ℚ) v R i)
      (Uq.K (RatFunc ℚ) v R (R.root i)) (Uq.K (RatFunc ℚ) v R (-R.root i)) i _ ?_ ?_ ?_ P
    · intro j
      split_ifs with h
      · rw [h, Uq.E_mul_F_sub]
        simp [v]
      · rw [Uq.E_mul_F_comm h, sub_self]
    · intro j
      rw [Uq.K_mul_E, hv, LatticeDatum.pairing_root]
      rfl
    · intro j
      rw [Uq.K_mul_E, hv, map_neg, LatticeDatum.pairing_root, smul_smul, neg_neg,
        ← zpow_add₀ RatFunc.X_ne_zero]
      simp [CartanDatum.pairing]
  refine ⟨fun h => ?_, ?_⟩
  · have hc : (((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ - RatFunc.X ^ C.d i)⁻¹ ≠ 0 := by
      have hX : (RatFunc.X : RatFunc ℚ) ^ C.d i ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
      refine inv_ne_zero fun h0 => LusztigFree.one_sub_sq_ne_zero C i ?_
      rw [sq, ← mul_inv_cancel₀ hX, ← mul_sub, h0, mul_zero]
    have hpos (x : LusztigAlgebraB C) : LusztigAlgebraB.toUqPos C x ∈
        Algebra.adjoin (RatFunc ℚ) (Set.range (Uq.E (RatFunc ℚ) v R)) := by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
      exact ⟨P, rfl⟩
    have hinj (x : LusztigAlgebraB C) (hx : LusztigAlgebraB.toUqPos C x = 0) : x = 0 := by
      obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (LusztigAlgebraB.mk_eq_zero_iff_lift_E_eq_zero C P).mpr hx
    have hne : R.root i ≠ -R.root i := fun h0 => by
      have := DFunLike.congr_fun h0 i
      simp [R, RootDatum.rootLattice] at this
    have h0 (x : LusztigAlgebraB C) : D x = LusztigAlgebraB.derRight C i x ∧
        D' x = LusztigAlgebraB.der C i x := by
      have h1 := (smul_right_inj hc).mp ((h x).symm.trans (key x))
      rw [sub_eq_sub_iff_sub_eq_sub, ← sub_mul, ← mul_sub, ← map_sub, ← map_sub] at h1
      obtain ⟨w, hw, hxw⟩ := exists_mul_K_eq C (R.root i)
        (hpos (D x - LusztigAlgebraB.derRight C i x))
      rw [hxw] at h1
      have h2 := eq_zero_of_K_mul_eq C hne hw (hpos _) h1
      have h3 := eq_zero_of_K_mul_eq C hne.symm (hpos _) hw h1.symm
      rw [h2, mul_zero] at hxw
      exact ⟨sub_eq_zero.mp (hinj _ ((Uq.isUnit_K _).mul_left_eq_zero.mp hxw)),
        sub_eq_zero.mp (hinj _ h3)⟩
    exact ⟨funext fun x => (h0 x).1, funext fun x => (h0 x).2⟩
  · rintro ⟨rfl, rfl⟩ x
    exact key x

end Checks.SkewDerivation
