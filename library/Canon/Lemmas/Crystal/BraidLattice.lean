/-
The braid operators of the integrable modules and the crystal lattice.
-/
import Canon.Lemmas.QuantumGroup.IntegrableBraid
import Canon.Lemmas.Crystal.Loop.Consequences
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.Global.LowerModule
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage

/-!
# The braid operators of `V(λ)` and the crystal lattice

For a Cartan datum of finite type the braid operator `T_i` of the integrable module `V(λ)` sends
the bottom of an `i`-string to its top.  Composed with a divided power of `F_i` it therefore
moves a crystal basis vector along its `i`-string, modulo `q L(λ)`.

## Main results

* `QuantumGroup.IntegrableModule.RootForm.LoopOutput.exists_kashiwaraF_pow_sub_mem`: the string of a
  member of `B(λ)` along `i`.
* `QuantumGroup.IntegrableModule.RootForm.LoopOutput.exists_dividedPower_smul_sub_mem`: a weight vector
  with class in `B(λ)` is congruent modulo `q L(λ)` to a divided power of `F_i` applied to a
  vector of the integral form killed by `E_i`.
* `QuantumGroup.IntegrableModule.RootForm.dividedPower_opF_braidOp_mem_crystalLattice`: the operator
  `F_i^(c) T_i` sends a weight vector with class in `B(λ)` killed by `ẽ_i` modulo `q` into
  `L(λ)`.
* `QuantumGroup.IntegrableModule.RootForm.mk_dividedPower_opF_braidOp`: modulo `q L(λ)` the operator
  `F_i^(c) T_i` sends a vector of `L(λ)` whose class is a member of `B(λ)` or zero to a vector
  whose class is a member of `B(λ)` or zero.
-/

namespace QuantumGroup

open scoped Pointwise

open Crystal (regularAtZero evalZero)

namespace IntegrableModule.RootForm

variable {I : Type*} {C : CartanDatum I} {n : I → ℕ}

/-- A vector whose class modulo `q L(λ)` is a member of `B(λ)` lies in `L(λ)`. -/
theorem mem_crystalLattice_of_mk_mem_crystalImage {x : IntegrableModule.RootForm C n}
    (hx : (Submodule.Quotient.mk x :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n) :
    x ∈ crystalLattice C n := by
  obtain ⟨-, w, hw⟩ := mk_mem_crystalImage_iff.mp hx
  have h1 := add_mem (Crystal.X_smul_le _ hw) (mono_mem_crystalLattice C n w)
  rwa [sub_add_cancel] at h1

/-- The string of a member of `B(λ)` along `i`: a weight vector `x` whose class is in `B(λ)` is
congruent modulo `q L(λ)` to `f̃_i^c y`, with `y` a weight vector, its class in `B(λ)` and
`ẽ_i y` in `q L(λ)`. -/
theorem LoopOutput.exists_kashiwaraF_pow_sub_mem (h : LoopOutput C) (i : I) {ξ : I →₀ ℕ}
    {x : IntegrableModule.RootForm C n} (hxξ : x ∈ weightSpace C n ξ)
    (hx : (Submodule.Quotient.mk x :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n) :
    ∃ (c : ℕ) (y : IntegrableModule.RootForm C n), y ∈ weightSpace C n (ξ - Finsupp.single i c) ∧
      (Submodule.Quotient.mk y :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n ∧
      kashiwaraE C n i y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n ∧
      (kashiwaraF C n i ^ c) y - x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  suffices H : ∀ (m : ℕ) {ξ : I →₀ ℕ} {x : IntegrableModule.RootForm C n}, ξ i = m →
      x ∈ weightSpace C n ξ →
      (Submodule.Quotient.mk x :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n →
      ∃ (c : ℕ) (y : IntegrableModule.RootForm C n), y ∈ weightSpace C n (ξ - Finsupp.single i c) ∧
        (Submodule.Quotient.mk y :
          IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈
          crystalImage C n ∧
        kashiwaraE C n i y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n ∧
        (kashiwaraF C n i ^ c) y - x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n from
    H _ rfl hxξ hx
  intro m
  induction m with
  | zero =>
    intro ξ x hm hxξ hx
    refine ⟨0, x, by simpa using hxξ, hx, ?_, ?_⟩
    · rw [kashiwaraE_eq_zero_of_mem_weightSpace C n i hxξ hm]
      exact zero_mem _
    · rw [pow_zero, Module.End.one_apply, sub_self]
      exact zero_mem _
  | succ m ih =>
    intro ξ x hm hxξ hx
    have hxL := mem_crystalLattice_of_mk_mem_crystalImage hx
    by_cases hE : kashiwaraE C n i x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
    · refine ⟨0, x, by simpa using hxξ, hx, hE, ?_⟩
      rw [pow_zero, Module.End.one_apply, sub_self]
      exact zero_mem _
    · have hy1 : (Submodule.Quotient.mk (kashiwaraE C n i x) : IntegrableModule.RootForm C n ⧸
          (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n := by
        rcases (h.basis n).e_basis i x hxL hx with h1 | h1
        · exact h1
        · exact absurd ((Submodule.Quotient.mk_eq_zero _).mp h1) hE
      have hm' : (ξ - Finsupp.single i 1 : I →₀ ℕ) i = m := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      obtain ⟨c, y, hyη, hy, hyE, hyx⟩ := ih hm' (kashiwaraE_mem_weightSpace_sub C n i hxξ) hy1
      refine ⟨c + 1, y, ?_, hy, hyE, ?_⟩
      · rwa [Finsupp.single_add, add_comm, ← tsub_tsub]
      · have h1 := kashiwaraF_mem_X_smul C n i hyx
        rw [map_sub] at h1
        have h2 : (Submodule.Quotient.mk (kashiwaraF C n i (kashiwaraE C n i x)) :
            IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) =
            Submodule.Quotient.mk x :=
          ((h.basis n).f_eq_iff i _ (mem_crystalLattice_of_mk_mem_crystalImage hy1) x hxL
            hy1 hx).mpr rfl
        rw [Submodule.Quotient.eq] at h2
        have h3 := add_mem h1 h2
        rw [pow_succ', Module.End.mul_apply]
        convert h3 using 1
        abel

/-- The head of the string of a vector that `ẽ_i` sends into `q L(λ)`: a weight vector `y` of
`L(λ)` with `ẽ_i y` in `q L(λ)` is congruent modulo `q L(λ)` to a vector of `L(λ)` of the same
weight killed by `E_i`. -/
theorem exists_sub_mem_of_kashiwaraE_mem (i : I) {ξ : I →₀ ℕ} {y : IntegrableModule.RootForm C n}
    (hyξ : y ∈ weightSpace C n ξ) (hyL : y ∈ crystalLattice C n)
    (hyE : kashiwaraE C n i y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    ∃ η : IntegrableModule.RootForm C n, η ∈ weightSpace C n ξ ∧ η ∈ crystalLattice C n ∧
      opE C n i η = 0 ∧ y - η ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  obtain ⟨u, hu⟩ := exists_isString C n i hyξ
  have hA : ∀ j, 1 ≤ j → ∀ z ∈ crystalLattice C n,
      z ∈ weightSpace C n (ξ - Finsupp.single i j) → kashiwaraE C n i z ∈ crystalLattice C n :=
    fun j _ z hz _ => ((loopOutput C).basis n).stable_e i z hz
  have hxa : (RatFunc.X : RatFunc ℚ)⁻¹ • (kashiwaraE C n i ^ 1) y ∈ crystalLattice C n := by
    rw [pow_one]
    exact (Crystal.mem_X_smul_iff _ _).mp hyE
  have hq : ∀ k, 1 ≤ k → u k ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    intro k hk
    have h1 := hu.smul_dividedPowerInt_mem (RatFunc.X : RatFunc ℚ)⁻¹ 1 hA hxa hk le_rfl
    rw [sub_self, Crystal.dividedPowerInt_zero, Module.End.one_apply] at h1
    exact (Crystal.mem_X_smul_iff _ _).mpr h1
  have hu0 : u 0 ∈ weightSpace C n ξ := by
    have h1 := hu.mem_weightSpace 0
    rwa [Finsupp.single_zero, tsub_zero] at h1
  have e : y - u 0 = ∑ k ∈ Finset.range (ξ i),
      Crystal.dividedPowerInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) ((k + 1 : ℕ) : ℤ) (u (k + 1)) := by
    conv_lhs => rw [hu.sum_eq, Finset.sum_range_succ']
    rw [Nat.cast_zero, Crystal.dividedPowerInt_zero, Module.End.one_apply, add_sub_cancel_right]
  have hsum : y - u 0 ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
    rw [e]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [dividedPowerInt_opF_apply]
    have h1 := kashiwaraF_pow_dividedPower_smul C n i (k + 1) 0 (hu.mem_weightSpace (k + 1))
      (hu.raise_eq_zero (k + 1))
    rw [dividedPower_zero, one_smul, add_zero] at h1
    rw [← h1]
    exact Crystal.pow_apply_mem_X_smul (fun _ hz => kashiwaraF_mem_crystalLattice C n i hz)
      (k + 1) (hq (k + 1) (by omega))
  have h0L : u 0 ∈ crystalLattice C n := by
    have h1 := sub_mem hyL (Crystal.X_smul_le _ hsum)
    rwa [sub_sub_cancel] at h1
  exact ⟨u 0, hu0, h0L, hu.raise_eq_zero 0, hsum⟩

/-- The string of a member of `B(λ)` along `i`, with its head: a weight vector `x` whose class
is in `B(λ)` is congruent modulo `q L(λ)` to `F_i^(c) η`, for a weight vector `η` of `L(λ)`
killed by `E_i` whose class is in `B(λ)`. -/
theorem LoopOutput.exists_dividedPower_smul_sub_mem (h : LoopOutput C) (i : I) {ξ : I →₀ ℕ}
    {x : IntegrableModule.RootForm C n} (hxξ : x ∈ weightSpace C n ξ)
    (hx : (Submodule.Quotient.mk x :
      IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n) :
    ∃ (c : ℕ) (η : IntegrableModule.RootForm C n), η ∈ weightSpace C n (ξ - Finsupp.single i c) ∧
      opE C n i η = 0 ∧
      (Submodule.Quotient.mk η :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n ∧
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) c • η - x ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
  obtain ⟨c, y, hyξ, hy, hyE, hyx⟩ := h.exists_kashiwaraF_pow_sub_mem i hxξ hx
  obtain ⟨η, hηξ, hηL, hηE, hyη⟩ := exists_sub_mem_of_kashiwaraE_mem i hyξ
    (mem_crystalLattice_of_mk_mem_crystalImage hy) hyE
  refine ⟨c, η, hηξ, hηE, ?_, ?_⟩
  · have h1 : (Submodule.Quotient.mk η :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) =
        Submodule.Quotient.mk y := ((Submodule.Quotient.eq _).mpr hyη).symm
    rwa [h1]
  · have h1 := kashiwaraF_pow_dividedPower_smul C n i c 0 hηξ hηE
    rw [dividedPower_zero, one_smul, add_zero] at h1
    rw [← h1]
    have h2 := Crystal.pow_apply_mem_X_smul
      (fun _ hz => kashiwaraF_mem_crystalLattice C n i hz) c hyη
    rw [map_sub] at h2
    have h3 := sub_mem hyx h2
    rwa [sub_sub_sub_cancel_left] at h3

/-- The scalar of `F_i^(c) T_i` on the `k`-th vector of a string of length `m`, for `c ≤ k ≤ m`:
it is regular at `q = 0`, with value `1` there at the bottom of the string, `k = m`, and `0`
elsewhere. -/
theorem evalZero_braidCoeff (C : CartanDatum I) (i : I) {c k m : ℕ} (hck : c ≤ k) (hkm : k ≤ m) :
    (-1 : RatFunc ℚ) ^ (m + k) * (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ ((m - k) * (k + 1)) *
        qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (m - k + c) c ∈
            regularAtZero ∧
      evalZero ((-1 : RatFunc ℚ) ^ (m + k) *
        (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ)
            ^ ((m - k) * (k + 1)) *
        qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (m - k + c) c) = if
            k = m then 1 else 0 := by
  obtain ⟨hv, hv0⟩ := Crystal.evalZero_mk0_X_pow (C.d_pos i).ne'
  have h1 := Crystal.evalZero_pow_mul_qBinomial hv hv0 (Nat.le_add_left c (m - k))
  rw [Nat.add_sub_cancel] at h1
  have h1m := Crystal.mem_regularAtZero_of_evalZero_eq_one h1
  have hs : (-1 : RatFunc ℚ) ^ (m + k) ∈ regularAtZero := pow_mem (neg_mem (one_mem _)) _
  have e : (-1 : RatFunc ℚ) ^ (m + k) *
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^
          ((m - k) * (k + 1)) *
      qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (m - k + c) c =
      (-1 : RatFunc ℚ) ^ (m + k) *
        ((((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc
            ℚ) ^ ((m - k) * (k + 1 - c)) *
        ((((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc
            ℚ) ^ (c * (m - k)) *
          qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (m - k + c) c))
              := by
    have e1 : (m - k) * (k + 1) = (m - k) * (k + 1 - c) + c * (m - k) := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hck
      rw [show c + a + 1 - c = a + 1 by omega]
      ring
    rw [e1, pow_add]
    ring
  rw [e]
  refine ⟨mul_mem hs (mul_mem (pow_mem hv _) h1m), ?_⟩
  rw [Crystal.evalZero_mul hs (mul_mem (pow_mem hv _) h1m),
    Crystal.evalZero_mul (pow_mem hv _) h1m, h1, mul_one, Crystal.evalZero_pow hv, hv0,
    Crystal.evalZero_pow (neg_mem (one_mem _)), Crystal.evalZero_neg, Crystal.evalZero_one]
  split_ifs with hk
  · subst hk
    rw [Nat.sub_self, zero_mul, pow_zero, mul_one, ← two_mul, pow_mul]
    norm_num
  · rw [zero_pow (Nat.mul_ne_zero (by omega) (by omega)), mul_zero]

section Braid

variable [Fintype I] (C n)

/-- The operator `F_i^(c) T_i` on a string: for a vector `η` killed by `E_i` with
`K_i η = q_i ^ m η` and `k ≤ m`, it sends `F_i^(k) η` to
`(-1)^(m + k) q_i^((m - k)(k + 1)) [m - k + c choose c]_i F_i^(m - k + c) η`. -/
theorem dividedPower_opF_braidOp_dividedPower_opF (hC : C.IsFiniteType) (i : I) (c : ℕ)
    {η : IntegrableModule.RootForm C n} {m k : ℕ} (hkm : k ≤ m) (hE : opE C n i η = 0)
    (hK : opK C n i η = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (m : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • η) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) c
        (braidOp C n i (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C n i) k η)) =
      ((-1 : RatFunc ℚ) ^ (m + k) *
          (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc
              ℚ) ^ ((m - k) * (k + 1)) *
          qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (m - k + c) c) •
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i)
            (m - k + c) η := by
  have hK' : opK C n i η = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i :
      (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (m : ℤ) • η := by
    rw [hK, Units.val_zpow_eq_zpow_val]
  have h1 := (isSl2WeightModule C n hC i).braidElt_apply_string hK' hE hkm
  rw [← braidOp_eq_braidElt C n hC] at h1
  rw [h1, map_smul, ← Module.End.mul_apply,
    dividedPower_mul_dividedPower _ _ (qFactorial_X_pow_ne_zero (C.d_pos i) (c + (m - k))),
    LinearMap.smul_apply, smul_smul, add_comm c (m - k)]
  congr 1
  have e : ((m : ℤ) - 2 * k + k * ((m : ℤ) - k + 1)) = (((m - k) * (k + 1) : ℕ) : ℤ) := by
    push_cast [Nat.cast_sub hkm]
    ring
  rw [e, zpow_natCast]

/-- The operator `F_i^(c) T_i` on a string whose head `η` lies in `L(λ)`: the image of
`F_i^(k) η` lies in `L(λ)`, and either it lies in `q L(λ)`, or `F_i^(k) η` is the bottom of the
string, `c ≤ k`, and the image is `f̃_i^c η`. -/
theorem dividedPower_opF_braidOp_string (hC : C.IsFiniteType) (i : I) (c : ℕ) {μ : I →₀ ℕ}
    {η : IntegrableModule.RootForm C n} (hημ : η ∈ weightSpace C n μ) (hηL : η ∈ crystalLattice C n)
    {m k : ℕ} (hkm : k ≤ m) (hE : opE C n i η = 0)
    (hK : opK C n i η = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (m : ℤ) :
        (RatFunc ℚ)ˣ) : RatFunc ℚ) • η) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) c
        (braidOp C n i (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (opF C n i) k η)) ∈ crystalLattice C n ∧
      (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) c
          (braidOp C n i (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (opF C n i) k η)) ∈
          (RatFunc.X : RatFunc ℚ) • crystalLattice C n ∨
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) c
          (braidOp C n i (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
              (opF C n i) k η)) =
          (kashiwaraF C n i ^ c) η) := by
  rw [dividedPower_opF_braidOp_dividedPower_opF C n hC i c hkm hE hK]
  have hK' : opK C n i η = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i :
      (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ (m : ℤ) • η := by
    rw [hK, Units.val_zpow_eq_zpow_val]
  rcases Nat.lt_or_ge k c with hck | hck
  · rw [(isSl2WeightModule C n hC i).dividedPower_apply_eq_zero hK' hE
      (by omega : m < m - k + c), smul_zero]
    exact ⟨zero_mem _, Or.inl (zero_mem _)⟩
  · obtain ⟨ha, ha0⟩ := evalZero_braidCoeff C i hck hkm
    have hvec : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) (m - k + c) η =
        (kashiwaraF C n i ^ (m - k + c)) η := by
      have h1 := kashiwaraF_pow_dividedPower_smul C n i (m - k + c) 0 hημ hE
      rw [dividedPower_zero, one_smul, add_zero] at h1
      rw [h1, dividedPower_opF_apply]
    have hvecL : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) (m - k + c) η ∈ crystalLattice C n := by
      rw [hvec]
      exact kashiwaraF_pow_mem_crystalLattice C n i _ hηL
    refine ⟨(crystalLattice C n).smul_mem ⟨_, ha⟩ hvecL, ?_⟩
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · right
      rw [if_pos rfl] at ha0
      have e1 : (-1 : RatFunc ℚ) ^ (k + k) *
          (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc
              ℚ) ^ ((k - k) * (k + 1)) *
          qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (k - k + c) c = 1
              := by
        rw [Nat.sub_self, zero_mul, pow_zero, mul_one, zero_add, qBinomial_self, mul_one,
          ← two_mul, pow_mul]
        norm_num
      rw [e1, one_smul, hvec, Nat.sub_self, zero_add]
    · left
      rw [if_neg (by omega)] at ha0
      obtain ⟨b, hb, hab⟩ := (Crystal.evalZero_eq_zero_iff ha).mp ha0
      rw [hab, mul_smul]
      exact Submodule.smul_mem_pointwise_smul _ _ _
        ((crystalLattice C n).smul_mem ⟨b, hb⟩ hvecL)

/-- **`F_i^(c) T_i` preserves the crystal lattice `L(λ)`.** -/
theorem dividedPower_opF_braidOp_mem_crystalLattice (hC : C.IsFiniteType) (i : I) (c : ℕ)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ crystalLattice C n) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) c
        (braidOp C n i x) ∈ crystalLattice C n := by
  rw [crystalLattice_eq_iSup] at hx
  refine Submodule.iSup_induction _ (motive := fun x =>
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) c
        (braidOp C n i x) ∈ crystalLattice C n) hx ?_ ?_ ?_
  · rintro ξ x ⟨hxL, hxξ⟩
    obtain ⟨u, hu⟩ := exists_isString C n i hxξ
    have huL : ∀ k, u k ∈ crystalLattice C n :=
      fun k => (loopInv C ξ.degree).string_mem le_rfl hu hxL k
    rw [hu.sum_eq, map_sum, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [dividedPowerInt_opF_apply, ← dividedPower_opF_apply]
    by_cases h0 : u k = 0
    · rw [h0, map_zero, map_zero, map_zero]
      exact zero_mem _
    · obtain ⟨-, m, hkm, hK⟩ := hu.torus k h0
      exact (dividedPower_opF_braidOp_string C n hC i c (hu.mem_weightSpace k) (huL k) hkm
        (hu.raise_eq_zero k) hK).1
  · rw [map_zero, map_zero]
    exact zero_mem _
  · intro x y hx hy
    rw [map_add, map_add]
    exact add_mem hx hy

/-- `F_i^(c) T_i` preserves `q L(λ)`. -/
theorem dividedPower_opF_braidOp_mem_X_smul (hC : C.IsFiniteType) (i : I) (c : ℕ)
    {x : IntegrableModule.RootForm C n} (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) c
        (braidOp C n i x) ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C n :=
  Crystal.apply_mem_X_smul (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d
      i) (opF C n i) c * braidOp C n i)
    (fun _ hz => dividedPower_opF_braidOp_mem_crystalLattice C n hC i c hz) hx

/-- **Modulo `q L(λ)`, `F_i^(c) T_i` maps `B(λ) ∪ {0}` into itself.** -/
theorem mk_dividedPower_opF_braidOp (hC : C.IsFiniteType) (i : I) (c : ℕ)
    {x : IntegrableModule.RootForm C n} (_hx : x ∈ crystalLattice C n)
    (hb : (Submodule.Quotient.mk x :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n ∨
      (Submodule.Quotient.mk x :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0) :
    (Submodule.Quotient.mk
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) c
            (braidOp C n i x)) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈ crystalImage C n ∨
      (Submodule.Quotient.mk
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (opF C n i) c
            (braidOp C n i x)) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) = 0 := by
  have h := loopOutput C
  rcases hb with hb | hb
  · obtain ⟨hx0, w, hw⟩ := mk_mem_crystalImage_iff.mp hb
    -- reduce to the monomial, a weight vector
    have hmono : (Submodule.Quotient.mk (mono C n w) :
        IntegrableModule.RootForm C n ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C n) ∈
        crystalImage C n := by
      rwa [← (Submodule.Quotient.eq _).mpr hw]
    obtain ⟨k, η, hηξ, hηE, hηB, hηx⟩ :=
      h.exists_dividedPower_smul_sub_mem i (mono_mem_weightSpace C n w) hmono
    have hηL := mem_crystalLattice_of_mk_mem_crystalImage hηB
    -- `x ≡ F_i^(k) η` modulo `q L(λ)`
    have hxη : x - dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (opF C n i) k η ∈
        (RatFunc.X : RatFunc ℚ) • crystalLattice C n := by
      rw [dividedPower_opF_apply]
      have h1 := sub_mem hw hηx
      rwa [sub_sub_sub_cancel_right] at h1
    have hne : dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (LusztigAlgebraB.theta C i) k • η ≠ 0 := by
      intro h0
      rw [dividedPower_opF_apply, h0, sub_zero] at hxη
      exact hx0 hxη
    obtain ⟨m, hkm, hK⟩ := exists_opK_eq_of_dividedPower_smul_ne_zero C n i hηξ hηE hne
    rw [X_pow_mul_eq_val_zpow] at hK
    have h2 := dividedPower_opF_braidOp_mem_X_smul C n hC i c hxη
    rw [map_sub, map_sub] at h2
    rw [(Submodule.Quotient.eq _).mpr h2]
    rcases (dividedPower_opF_braidOp_string C n hC i c hηξ hηL hkm hηE hK).2 with h3 | h3
    · exact Or.inr ((Submodule.Quotient.mk_eq_zero _).mpr h3)
    · rw [h3]
      by_cases h4 : (kashiwaraF C n i ^ c) η ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C n
      · exact Or.inr ((Submodule.Quotient.mk_eq_zero _).mpr h4)
      · exact Or.inl ((h.basis n).mk_pow_lower i hηL hηB c h4).2.1
  · exact Or.inr ((Submodule.Quotient.mk_eq_zero _).mpr
      (dividedPower_opF_braidOp_mem_X_smul C n hC i c ((Submodule.Quotient.mk_eq_zero _).mp hb)))

end Braid

end IntegrableModule.RootForm

end QuantumGroup
