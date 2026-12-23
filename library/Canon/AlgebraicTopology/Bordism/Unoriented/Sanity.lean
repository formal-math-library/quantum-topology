import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Canon.AlgebraicTopology.Bordism.Unoriented
import Canon.AlgebraicTopology.CharacteristicClass.StiefelWhitney.Projective
import Canon.Models.StableBOColimit

open CategoryTheory Opposite TopPair AlgebraicTopology TensorProduct
open scoped LinearAlgebra.Projectivization

/-- The shift sends `e₀` to `e₁`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem RealInfinity.shift_single_zero :
    RealInfinity.shift (Finsupp.single 0 1 : RealInfinity) = (Finsupp.single 1 1 : RealInfinity) :=
  Finsupp.mapDomain_single

/-- The shift is injective.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem RealInfinity.shift_injective : Function.Injective RealInfinity.shift :=
  Finsupp.mapDomain_injective Nat.succ_injective

/-- The stabilised plane contains `e₀`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem StableBO.single_zero_mem_stab (B : StableBO) (n : ℕ) (X : Grassmannian ℝ RealInfinity n) :
    (Finsupp.single 0 1 : RealInfinity) ∈ (B.stab n X).1 := by
  rw [B.stab_apply]
  exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)

/-- The stabilised plane contains the shift of every vector of `X`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem StableBO.shift_mem_stab (B : StableBO) (n : ℕ) (X : Grassmannian ℝ RealInfinity n)
    (v : RealInfinity) (hv : v ∈ X.1) : RealInfinity.shift v ∈ (B.stab n X).1 := by
  rw [B.stab_apply]
  exact (le_sup_right : X.1.map RealInfinity.shift ≤ _) ⟨v, hv, rfl⟩

/-- In `ℤ/2` the unique non-zero element is `1`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem uniqueNonzero_zmod_two : uniqueNonzero (ZMod 2) = 1 := by
  have h : ∃! x : ZMod 2, x ≠ 0 := ⟨1, by decide, by decide⟩
  unfold uniqueNonzero
  rw [dif_pos h]
  exact h.unique h.exists.choose_spec (by decide)

/-- `ℤ/3` has two non-zero elements, so the value is `0`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem uniqueNonzero_zmod_three : uniqueNonzero (ZMod 3) = 0 := by
  have h : ¬ ∃! x : ZMod 3, x ≠ 0 := fun ⟨x, _, hu⟩ => by
    have h1 := hu 1 (by decide)
    have h2 := hu 2 (by decide)
    exact absurd (h1.trans h2.symm) (by decide)
  unfold uniqueNonzero
  rw [dif_neg h]

/-- If `x` is the unique non-zero class of `Hᵢ(ℝP^∞; ℤ/2)`, then `bᵢ = i_*(x)`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem StableBO.generator_eq_map (B : StableBO) (i : ℕ)
    (x : (modTwoSingularHomology i).obj (TopCat.of (Grassmannian ℝ RealInfinity 1)))
    (hx : x ≠ 0) (hu : ∀ y, y ≠ 0 → y = x) :
    B.generator i = ((modTwoSingularHomology i).map (TopCat.ofHom (B.incl 1))).hom x := by
  have h : ∃! y : (modTwoSingularHomology i).obj (TopCat.of (Grassmannian ℝ RealInfinity 1)),
      y ≠ 0 := ⟨x, hx, hu⟩
  unfold StableBO.generator uniqueNonzero
  rw [dif_pos h, hu _ h.exists.choose_spec]

/-- If `Hᵢ(ℝP^∞; ℤ/2)` has no non-zero class, then `bᵢ = 0`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem StableBO.generator_eq_zero (B : StableBO) (i : ℕ)
    (h0 : ∀ y : (modTwoSingularHomology i).obj (TopCat.of (Grassmannian ℝ RealInfinity 1)),
      y = 0) : B.generator i = 0 := by
  have h : ¬ ∃! y : (modTwoSingularHomology i).obj (TopCat.of (Grassmannian ℝ RealInfinity 1)),
      y ≠ 0 := fun ⟨y, hy, _⟩ => hy (h0 y)
  unfold StableBO.generator uniqueNonzero
  rw [dif_neg h, map_zero]

/-- Under multiplication `ℤ × ℤ → ℤ`, the element dual to `1` is `1` (not `-1`).
Catalogue: ht-con-divided-polynomial-homology-generators-i-of-h-bu-1-and-h-bo. -/
theorem dualGenerator_int_one : dualGenerator (fun u γ : ℤ => u * γ) 1 = 1 := by
  have h : ∃! γ : ℤ, 1 * γ = 1 := ⟨1, by norm_num, fun y hy => by simpa only [one_mul] using hy⟩
  unfold dualGenerator
  rw [dif_pos h]
  exact h.unique h.exists.choose_spec (by norm_num)

/-- Nothing in `ℤ` pairs with `2` to `1`, so the value is `0`.
Catalogue: ht-con-divided-polynomial-homology-generators-i-of-h-bu-1-and-h-bo. -/
theorem dualGenerator_int_two : dualGenerator (fun u γ : ℤ => u * γ) 2 = 0 := by
  have h : ¬ ∃! γ : ℤ, 2 * γ = 1 := fun ⟨γ, hγ, _⟩ => by omega
  unfold dualGenerator
  rw [dif_neg h]

/-- The first cup power of `v` is `v`.
Catalogue: ht-con-divided-polynomial-homology-generators-i-of-h-bu-1-and-h-bo. -/
theorem MultiplicativeCohomologyTheory.cupPow_one (T : MultiplicativeCohomologyTheory.{0})
    (X : TopCat.{0}) (v : (incl.op ⋙ T.A 1).obj (op X)) : T.cupPow X v 1 = v :=
  T.mul_one X _ v

/-- The cup powers of the zero class vanish in positive degrees: `0ⁱ⁺¹ = 0`.
Catalogue: ht-con-divided-polynomial-homology-generators-i-of-h-bu-1-and-h-bo. -/
theorem MultiplicativeCohomologyTheory.cupPow_zero_succ (T : MultiplicativeCohomologyTheory.{0})
    (X : TopCat.{0}) (i : ℕ) : T.cupPow X 0 (i + 1) = 0 := by
  rw [MultiplicativeCohomologyTheory.cupPow, map_zero, AddMonoidHom.zero_apply]

/-- On the ordinary mod 2 theory `T` of `lineHomologyBasis`, `cupPow` (`vⁱ⁺¹ = v · vⁱ`) agrees
with the library's `Bundle.cupPow` (`xᵏ⁺¹ = xᵏ · x`, ht-def-stiefel-whitney-class-2), by
associativity.
Catalogue: ht-con-divided-polynomial-homology-generators-i-of-h-bu-1-and-h-bo. -/
theorem MultiplicativeCohomologyTheory.cupPow_eq_bundle_cupPow
    (T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))) (X : TopCat.{0})
    (v : (incl.op ⋙ T.A 1).obj (op X)) (i : ℕ) :
    T.toMultiplicativeCohomologyTheory.cupPow X v i = Bundle.cupPow T v i := by
  have comm : ∀ k : ℕ, T.mul X (by push_cast; ring) v (Bundle.cupPow T v k) =
      T.mul X (Nat.cast_succ k).symm (Bundle.cupPow T v k) v := by
    intro k
    induction k with
    | zero => exact (T.mul_one X _ v).trans (T.one_mul X _ v).symm
    | succ k ih =>
      rw [Bundle.cupPow, ← T.mul_assoc X (show (1 : ℤ) + k = (k + 1 : ℕ) by push_cast; ring)
        (show ((k + 1 : ℕ) : ℤ) + 1 = (k + 1 + 1 : ℕ) by push_cast; ring)
        (show (k : ℤ) + 1 = (k + 1 : ℕ) by push_cast; ring)
        (show (1 : ℤ) + (k + 1 : ℕ) = (k + 1 + 1 : ℕ) by push_cast; ring), ih,
        T.mul_assoc X (show (k : ℤ) + 1 = (k + 1 : ℕ) by push_cast; ring)
          (show ((k + 1 : ℕ) : ℤ) + 1 = (k + 1 + 1 : ℕ) by push_cast; ring)
          (show (1 : ℤ) + 1 = 2 by norm_num)
          (show (k : ℤ) + 2 = (k + 1 + 1 : ℕ) by push_cast; ring)]
  induction i with
  | zero => rfl
  | succ i ih => rw [MultiplicativeCohomologyTheory.cupPow, ih, comm, Bundle.cupPow]

/-- `⟨w₁ⁱ, γᵢ⟩ = 1` whenever a unique class pairs with `w₁ⁱ` to `1`, `w₁` the non-zero class of
`H¹(BO(1); ℤ/2)`.
Catalogue: ht-con-divided-polynomial-homology-generators-i-of-h-bu-1-and-h-bo. -/
theorem Grassmannian.pair_lineHomologyBasis
    {T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))} (P : KroneckerPairing T) (i : ℕ)
    (h : ∃! γ, P.pair _ i (T.toMultiplicativeCohomologyTheory.cupPow
      (TopCat.of (Grassmannian ℝ RealInfinity 1)) (uniqueNonzero _) i) γ = 1) :
    P.pair _ i (T.toMultiplicativeCohomologyTheory.cupPow
      (TopCat.of (Grassmannian ℝ RealInfinity 1)) (uniqueNonzero _) i)
        (Grassmannian.lineHomologyBasis P i) = 1 := by
  unfold Grassmannian.lineHomologyBasis dualGenerator
  rw [dif_pos h]
  exact h.exists.choose_spec

/-- If `w₁ⁱ ≠ 0` and every non-zero class of `Hᵢ(ℝP^∞; ℤ/2)` is `x`, then `γᵢ = x`: the unique
non-zero class, by perfectness of the Kronecker pairing.
Catalogue: ht-con-divided-polynomial-homology-generators-i-of-h-bu-1-and-h-bo. -/
theorem Grassmannian.lineHomologyBasis_eq_of_unique
    {T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))} (P : KroneckerPairing T) (i : ℕ)
    (hw : T.toMultiplicativeCohomologyTheory.cupPow
      (TopCat.of (Grassmannian ℝ RealInfinity 1)) (uniqueNonzero _) i ≠ 0)
    (x : (modTwoSingularHomology i).obj (TopCat.of (Grassmannian ℝ RealInfinity 1)))
    (hu : ∀ y, y ≠ 0 → y = x) : Grassmannian.lineHomologyBasis P i = x := by
  set u := T.toMultiplicativeCohomologyTheory.cupPow
    (TopCat.of (Grassmannian ℝ RealInfinity 1)) (uniqueNonzero _) i
  have two : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hpx : P.pair _ i u x = 1 := by
    refine two _ fun h0 => hw ((P.bijective_pair _ i).1 ?_)
    rw [map_zero]
    refine AddMonoidHom.ext fun y => ?_
    rw [AddMonoidHom.zero_apply]
    by_cases hy : y = 0
    · rw [hy, map_zero]
    · rw [hu y hy, h0]
  have h : ∃! γ, P.pair _ i u γ = 1 := ⟨x, hpx, fun y hy => hu y fun h0 => by
    rw [h0, map_zero] at hy
    exact zero_ne_one hy⟩
  unfold Grassmannian.lineHomologyBasis dualGenerator
  rw [dif_pos h]
  exact h.unique h.exists.choose_spec hpx

/-- Where `H¹(BO(1); ℤ/2)` and `H₁(BO(1); ℤ/2)` each have exactly one non-zero class (as for
`ℝP^∞`), `γ₁ ≠ 0`: it is the non-zero class of `H₁`. The class read off a system `c` can be `0`
there (`c = 0`).
Catalogue: ht-con-divided-polynomial-homology-generators-i-of-h-bu-1-and-h-bo. -/
theorem Grassmannian.lineHomologyBasis_one_ne_zero :
    ∀ (T : OrdinaryCohomologyWithCup.{0} (ULift.{0} (ZMod 2))) (P : KroneckerPairing T),
      (∃! w : (incl.op ⋙ T.A 1).obj (op (TopCat.of (Grassmannian ℝ RealInfinity 1))), w ≠ 0) →
      (∃! x : (modTwoSingularHomology 1).obj (TopCat.of (Grassmannian ℝ RealInfinity 1)),
        x ≠ 0) →
      Grassmannian.lineHomologyBasis P 1 ≠ 0 := by
  intro T P hw hx
  obtain ⟨x, hx0, hxu⟩ := hx
  have hw1 : T.toMultiplicativeCohomologyTheory.cupPow
      (TopCat.of (Grassmannian ℝ RealInfinity 1)) (uniqueNonzero _) 1 ≠ 0 := by
    rw [MultiplicativeCohomologyTheory.cupPow_one]
    unfold uniqueNonzero
    rw [dif_pos hw]
    exact hw.exists.choose_spec
  set u := T.toMultiplicativeCohomologyTheory.cupPow
    (TopCat.of (Grassmannian ℝ RealInfinity 1)) (uniqueNonzero _) 1
  have two : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  have hpx : P.pair _ 1 u x = 1 := by
    refine two _ fun h0 => hw1 ((P.bijective_pair _ 1).1 ?_)
    rw [map_zero]
    refine AddMonoidHom.ext fun y => ?_
    rw [AddMonoidHom.zero_apply]
    by_cases hy : y = 0
    · rw [hy, map_zero]
    · rw [hxu y hy, h0]
  have h : ∃! γ, P.pair _ 1 u γ = 1 := ⟨x, hpx, fun y hy => hxu y fun h0 => by
    rw [h0, map_zero] at hy
    exact zero_ne_one hy⟩
  unfold Grassmannian.lineHomologyBasis dualGenerator
  rw [dif_pos h, h.unique h.exists.choose_spec hpx]
  exact hx0

/-- Every element of the trivial comodule `x ↦ 1 ⊗ x` is primitive.
Catalogue: ht-def-the-polynomial-algebra-n-of-primitives-for-the-thom-spectrum. -/
theorem SteenrodAlgebra.DualTwo.mem_primitives_includeRight (x : SteenrodAlgebra.DualTwo) :
    x ∈ SteenrodAlgebra.DualTwo.primitives (Algebra.TensorProduct.includeRight :
      SteenrodAlgebra.DualTwo →ₐ[ZMod 2] _) :=
  (AlgHom.mem_equalizer _ _ _).2 rfl

/-- `ξ₁` is not primitive in `A_*` under its coproduct: `ψ(ξ₁) = ξ₁ ⊗ 1 + 1 ⊗ ξ₁`.
Catalogue: ht-def-the-polynomial-algebra-n-of-primitives-for-the-thom-spectrum. -/
theorem SteenrodAlgebra.DualTwo.X_zero_not_mem_primitives :
    (MvPolynomial.X 0 : SteenrodAlgebra.DualTwo) ∉
      SteenrodAlgebra.DualTwo.primitives SteenrodAlgebra.DualTwo.comul := by
  intro h
  rw [SteenrodAlgebra.DualTwo.primitives, AlgHom.mem_equalizer,
    Algebra.TensorProduct.includeRight_apply] at h
  have hc : SteenrodAlgebra.DualTwo.comul (MvPolynomial.X 0) =
      MvPolynomial.X 0 ⊗ₜ[ZMod 2] 1 + 1 ⊗ₜ[ZMod 2] MvPolynomial.X 0 := by
    rw [SteenrodAlgebra.DualTwo.comul, MvPolynomial.aeval_X, Finset.sum_range_succ,
      Finset.sum_range_one]
    change ((MvPolynomial.X 0 : SteenrodAlgebra.DualTwo) ^ 2 ^ 0) ⊗ₜ[ZMod 2]
      (1 : SteenrodAlgebra.DualTwo) + ((1 : SteenrodAlgebra.DualTwo) ^ 2 ^ 1) ⊗ₜ[ZMod 2]
        (MvPolynomial.X 0 : SteenrodAlgebra.DualTwo) = _
    simp only [pow_zero, pow_one, one_pow]
  rw [hc, add_eq_right] at h
  have := congrArg (Algebra.TensorProduct.lmul' (ZMod 2) (S := SteenrodAlgebra.DualTwo)) h
  simp only [Algebra.TensorProduct.lmul'_apply_tmul, mul_one, map_zero] at this
  exact MvPolynomial.X_ne_zero 0 this

/-- Membership in `H_{n,m}` is `x₀y₀ + ⋯ + xₘyₘ = 0` for any representatives `x`, `y`.
Catalogue: ht-def-the-hypersurface-h-n-m. -/
theorem Projectivization.mk_mem_realHypersurface {n m : ℕ} (h : m < n) (x : Fin (n + 1) → ℝ)
    (y : Fin (m + 1) → ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (Projectivization.mk ℝ x hx, Projectivization.mk ℝ y hy) ∈
        Projectivization.realHypersurface n m h ↔
      ∑ i : Fin (m + 1), x (Fin.castLE (by omega) i) * y i = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ x hx
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ y hy
  simp only [Projectivization.realHypersurface, Set.mem_ofPred_eq, ← ha, ← hb, Pi.smul_apply,
    Units.smul_def, smul_eq_mul]
  have e : ∑ i : Fin (m + 1), (a : ℝ) * x (Fin.castLE (by omega) i) * ((b : ℝ) * y i) =
      ((a : ℝ) * b) * ∑ i : Fin (m + 1), x (Fin.castLE (by omega) i) * y i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, mul_eq_zero, or_iff_right (mul_ne_zero a.ne_zero b.ne_zero)]

/-- `([1 : 0 : 0], [0 : 1]) ∈ H_{2,1}`.
Catalogue: ht-def-the-hypersurface-h-n-m. -/
theorem Projectivization.mem_realHypersurface_two_one :
    (Projectivization.mk ℝ (Pi.single 0 1 : Fin 3 → ℝ)
        (by simp only [Fin.isValue, ne_eq, Pi.single_eq_zero_iff, one_ne_zero,
          not_false_eq_true]),
      Projectivization.mk ℝ (Pi.single 1 1 : Fin 2 → ℝ)
        (by simp only [Fin.isValue, ne_eq, Pi.single_eq_zero_iff, one_ne_zero,
          not_false_eq_true])) ∈
        Projectivization.realHypersurface 2 1 (by norm_num) := by
  rw [Projectivization.mk_mem_realHypersurface, Fin.sum_univ_two,
    show (Fin.castLE (by omega) (0 : Fin 2) : Fin 3) = 0 from rfl,
    show (Fin.castLE (by omega) (1 : Fin 2) : Fin 3) = 1 from rfl]
  simp only [Fin.isValue, Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true,
    Pi.single_eq_of_ne, mul_zero, one_ne_zero, mul_one, add_zero]

/-- `([0 : 1 : 0], [0 : 1]) ∉ H_{2,1}`: here `x₁y₁ = 1`.
Catalogue: ht-def-the-hypersurface-h-n-m. -/
theorem Projectivization.not_mem_realHypersurface_two_one :
    (Projectivization.mk ℝ (Pi.single 1 1 : Fin 3 → ℝ)
        (by simp only [Fin.isValue, ne_eq, Pi.single_eq_zero_iff, one_ne_zero,
          not_false_eq_true]),
      Projectivization.mk ℝ (Pi.single 1 1 : Fin 2 → ℝ)
        (by simp only [Fin.isValue, ne_eq, Pi.single_eq_zero_iff, one_ne_zero,
          not_false_eq_true])) ∉
        Projectivization.realHypersurface 2 1 (by norm_num) := by
  rw [Projectivization.mk_mem_realHypersurface, Fin.sum_univ_two,
    show (Fin.castLE (by omega) (0 : Fin 2) : Fin 3) = 0 from rfl,
    show (Fin.castLE (by omega) (1 : Fin 2) : Fin 3) = 1 from rfl]
  simp only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, mul_zero,
    Pi.single_eq_same, mul_one, zero_add, one_ne_zero]

/-- `u₂ = ℝP²`.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem unorientedGenerator_two : unorientedGenerator 2 = TopCat.of (ℙ ℝ (Fin 3 → ℝ)) := by
  rw [unorientedGenerator, if_pos (by decide)]

/-- `u₅ = H_{4,2}` (`5 = 2¹(2·1 + 1) - 1`).
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem unorientedGenerator_five :
    unorientedGenerator 5 = TopCat.of (Projectivization.realHypersurface 4 2 (by norm_num)) := by
  have hp : padicValNat 2 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num)]
  have key : ∀ (n n' m m' : ℕ) (h : m < n) (h' : m' < n'), n = n' → m = m' →
      TopCat.of (Projectivization.realHypersurface n m h) =
        TopCat.of (Projectivization.realHypersurface n' m' h') := by
    rintro n _ m _ h h' rfl rfl
    rfl
  rw [unorientedGenerator, if_neg (by decide)]
  simp only [Nat.reduceAdd]
  rw [dif_pos (by rw [hp]; norm_num)]
  exact key _ _ _ _ _ _ (by simp only [hp, Nat.reduceAdd, Nat.reducePow, Nat.reduceDiv, mul_one])
    (by simp only [hp, pow_one])

/-- Degree `3 = 2² - 1` carries no generator: the value is empty.
Catalogue: ht-con-explicit-polynomial-generators-of-n. -/
theorem isEmpty_unorientedGenerator_three : IsEmpty (unorientedGenerator 3) := by
  have hp : padicValNat 2 4 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, padicValNat.prime_pow]
  rw [unorientedGenerator, if_neg (by decide)]
  simp only [Nat.reduceAdd, hp]
  exact inferInstanceAs (IsEmpty PEmpty)

namespace StableBOSanity

open StableBOColimit

/-- The support file's shift is the module's shift.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem shift_eq : StableBOColimit.shift = RealInfinity.shift := rfl

/-- The stable classifying space `BO = colimₙ BO(n)`. A point of `BO` is a subspace `π_n⁻¹(X)` of
`ℝ^(ℤ) = ℤ →₀ ℝ`, for an `n`-plane `X ⊆ ℝ^∞`, where `π_n` reads the coordinates from index `-n` on;
`BO(n) → BO(n + 1)` is the stabilisation `X ↦ ℝe₀ ⊕ shift X`, and `BO` carries the colimit
topology. The presentation inside `ℝ^(ℤ)` is this library's; the source prints the maps `i_n` and
the inclusion of `BO(1)`, not this model.
See more: May, A concise course in algebraic topology, Ch. 25, §1, prose (p. 220, pdf p. 228),
for `BO` as the colimit of the `BO(n)` under the maps `i_n`.
See more: May, A concise course in algebraic topology, Ch. 25, §3, prose (p. 225, pdf p. 233),
for the inclusion of `BO(1)` in `BO`.
See more: May, A concise course in algebraic topology, Ch. 23, §2, prose (p. 190, pdf p. 198),
for `BO(n)` as the space of `n`-planes in `ℝ^∞`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
noncomputable def stableBO : StableBO where
  space := TopCat.of Carrier
  stab n := ⟨stabFun n, continuous_stabFun n⟩
  stab_apply := stabFun_val
  incl n := ⟨inclFun n, continuous_inclFun n⟩
  incl_stab := inclFun_stabFun
  incl_injective := inclFun_injective
  exhaustive := exists_inclFun_eq
  isOpen_iff := StableBOColimit.isOpen_iff

/-- Identification of the points: `ι_n X` is the subspace `π_n⁻¹(X)` of `ℝ^(ℤ)`, where
`(π_n w)ᵢ = w_{i - n}` (`StableBOColimit.proj_apply`).
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem stableBO_incl_val (n : ℕ) (X : Grassmannian ℝ RealInfinity n) :
    (show Carrier from stableBO.incl n X).1 = X.1.comap (proj n) :=
  rfl

/-- The zero plane, the single point of `BO(0)`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
noncomputable def zeroPlane : Grassmannian ℝ RealInfinity 0 :=
  ⟨⊥, by rw [rank_bot, Nat.cast_zero]⟩

/-- `BO(0)` is the single point `zeroPlane`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem eq_zeroPlane (X : Grassmannian ℝ RealInfinity 0) : X = zeroPlane :=
  Subtype.ext (Submodule.rank_eq_zero.1 (X.2.trans Nat.cast_zero))

/-- Separation from the one-point space: no `StableBO` has at most one point, since the
inclusion of `ℝP^∞` is injective and `ℝe₀ ≠ ℝe₁`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem not_subsingleton_space (B : StableBO) : ¬ Subsingleton B.space :=
  fun _ => line_zero_ne_line_one (B.incl_injective 1 (Subsingleton.elim _ _))

/-- The stabilisation applied `k` times, `BO(n) → BO(n + k)`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
noncomputable def stabIter (n : ℕ) :
    (k : ℕ) → Grassmannian ℝ RealInfinity n → Grassmannian ℝ RealInfinity (n + k)
  | 0, X => X
  | k + 1, X => stabFun (n + k) (stabIter n k X)

end StableBOSanity

namespace StableBO

open StableBOColimit StableBOSanity

/-- The stabilisation `x ↦ x ⊕ ℝ` sends the zero plane to the line `ℝe₀`; this holds of every
`StableBO`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem stab_zeroPlane (B : StableBO) : B.stab 0 zeroPlane = line _ (unitVec_ne_zero 0) := by
  refine Subtype.ext ?_
  rw [B.stab_apply]
  change Submodule.span ℝ {unitVec 0} ⊔ (⊥ : Submodule ℝ RealInfinity).map RealInfinity.shift =
    (line _ (unitVec_ne_zero 0)).1
  rw [Submodule.map_bot, sup_bot_eq, line_val]

/-- The base point: `ι₁(ℝe₀) = ι₀(0)`, the line `ℝe₀ ∈ ℝP^∞` is the image of `BO(0)`; this holds
of every `StableBO`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem incl_line_zero (B : StableBO) :
    B.incl 1 (line _ (unitVec_ne_zero 0)) = B.incl 0 zeroPlane := by
  rw [← B.stab_zeroPlane]
  exact B.incl_stab 0 zeroPlane

/-- The field `isOpen_iff` read on complements; it holds of every `StableBO`. It is the source's
description of the topology of the union, not a theorem about `BO`: a set is closed in `BO` if
and only if its preimage in each `BO(n)` is closed.
See more: May, A concise course in algebraic topology, Ch. 5, §2, prose (p. 40, pdf p. 48), where
`BO` carries the topology of the union of the `BO(n)`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem isClosed_iff (B : StableBO) (C : Set B.space) :
    IsClosed C ↔ ∀ n, IsClosed (B.incl n ⁻¹' C) := by
  simp only [← isOpen_compl_iff, B.isOpen_iff, Set.preimage_compl]

/-- The inclusion `i : ℝP^∞ = BO(1) → BO` separates the lines `ℝe₀` and `ℝe₁`; this holds of
every `StableBO`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem incl_line_ne (B : StableBO) :
    B.incl 1 (line _ (unitVec_ne_zero 0)) ≠ B.incl 1 (line _ (unitVec_ne_zero 1)) :=
  fun h => line_zero_ne_line_one (B.incl_injective 1 h)

/-- The colimit is not reached at `BO(0)`: the point `ι₁(ℝe₁)` does not come from `BO(0)`; this
holds of every `StableBO`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem incl_line_one_not_mem_range (B : StableBO) :
    B.incl 1 (line _ (unitVec_ne_zero 1)) ∉ Set.range (B.incl 0) := by
  rintro ⟨X, hX⟩
  rw [eq_zeroPlane X, ← B.incl_line_zero] at hX
  exact B.incl_line_ne hX

/-- The stabilisation of every `StableBO` is the map `stabFun` of the model.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem stab_eq (B : StableBO) (n : ℕ) (X : Grassmannian ℝ RealInfinity n) :
    B.stab n X = stabFun n X :=
  Subtype.ext ((B.stab_apply n X).trans (stabFun_val n X).symm)

/-- `ι_{n+k}` after `k` stabilisations is `ι_n`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem incl_stabIter (B : StableBO) (n k : ℕ) (X : Grassmannian ℝ RealInfinity n) :
    B.incl (n + k) (stabIter n k X) = B.incl n X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change B.incl (n + k + 1) (stabFun (n + k) (stabIter n k X)) = _
    rw [← B.stab_eq]
    exact (B.incl_stab _ _).trans ih

/-- `ι_b` after transport along `a = b` is `ι_a`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem incl_cast (B : StableBO) {a b : ℕ} (h : a = b) (Z : Grassmannian ℝ RealInfinity a) :
    B.incl b (h ▸ Z) = B.incl a Z := by
  subst h
  rfl

/-- `ι_n X = ι_m Y` if and only if `X` and `Y` agree in `BO(n + m)`; the condition does not
depend on the `StableBO`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem incl_eq_incl_iff (B : StableBO) {n m : ℕ} (X : Grassmannian ℝ RealInfinity n)
    (Y : Grassmannian ℝ RealInfinity m) :
    B.incl n X = B.incl m Y ↔
      stabIter n m X =
        (Nat.add_comm m n ▸ stabIter m n Y : Grassmannian ℝ RealInfinity (n + m)) := by
  rw [← B.incl_stabIter n m X, ← B.incl_stabIter m n Y,
    ← B.incl_cast (Nat.add_comm m n) (stabIter m n Y)]
  exact (B.incl_injective (n + m)).eq_iff

/-- The map `BO → BO'` between two `StableBO`, `ι_n X ↦ ι'_n X`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
noncomputable def transfer (B B' : StableBO) (y : B.space) : B'.space :=
  B'.incl (B.exhaustive y).choose (B.exhaustive y).choose_spec.choose

/-- The map `BO → BO'` sends `ι_n X` to `ι'_n X`.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem transfer_incl (B B' : StableBO) (n : ℕ) (X : Grassmannian ℝ RealInfinity n) :
    B.transfer B' (B.incl n X) = B'.incl n X :=
  (B'.incl_eq_incl_iff _ _).2
    ((B.incl_eq_incl_iff _ _).1 (B.exhaustive (B.incl n X)).choose_spec.choose_spec)

/-- The map `BO → BO'` is continuous, as `BO` carries the colimit topology.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem continuous_transfer (B B' : StableBO) : Continuous (B.transfer B') := by
  refine continuous_def.2 fun U hU => (B.isOpen_iff _).2 fun n => ?_
  have e : B.transfer B' ∘ B.incl n = B'.incl n := funext (B.transfer_incl B' n)
  rw [← Set.preimage_comp, e]
  exact hU.preimage (B'.incl n).continuous

/-- Going `BO → BO' → BO` is the identity.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem transfer_transfer (B B' : StableBO) (y : B.space) :
    B'.transfer B (B.transfer B' y) = y := by
  obtain ⟨n, X, rfl⟩ := B.exhaustive y
  rw [transfer_incl, transfer_incl]

/-- Any two `StableBO` are homeomorphic over the inclusions: the laws determine `BO` up to
homeomorphism.
Catalogue: ht-def-the-elements-bi-in-h-i-bo. -/
theorem exists_homeomorph (B B' : StableBO) :
    ∃ h : B.space ≃ₜ B'.space, ∀ n X, h (B.incl n X) = B'.incl n X :=
  ⟨{ toFun := B.transfer B'
     invFun := B'.transfer B
     left_inv := B.transfer_transfer B'
     right_inv := B'.transfer_transfer B
     continuous_toFun := B.continuous_transfer B'
     continuous_invFun := B'.continuous_transfer B }, B.transfer_incl B'⟩

end StableBO

