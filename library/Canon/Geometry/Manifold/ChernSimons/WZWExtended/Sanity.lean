import Canon.Geometry.Manifold.ChernSimons.WZWExtended
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

open MeasureTheory Set
open scoped Manifold ContDiff Real Quaternion

noncomputable section

namespace LieGroup

section Loops

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- Characterisation (`G ⊆ LG` as the constant loops): every constant loop is a free loop. -/
theorem const_mem_loopGroup (g : G) : (fun _ : ℝ ↦ g) ∈ loopGroup I G :=
  ⟨contMDiff_const, fun _ ↦ rfl⟩

/-- Non-instance (based loops start at `1`): a constant loop at `g ≠ 1` is not based. -/
theorem const_not_mem_basedLoopGroup {g : G} (hg : g ≠ 1) :
    (fun _ : ℝ ↦ g) ∉ basedLoopGroup I G :=
  fun h ↦ hg h.2

/-- Property. A based loop is a continuous map. -/
theorem continuous_of_mem_basedLoopGroup {γ : ℝ → G} (hγ : γ ∈ basedLoopGroup I G) :
    Continuous γ :=
  hγ.1.1.continuous

/-- Property. A based loop takes the value `1` at every integer time: it closes up at the base
point. -/
theorem apply_intCast_of_mem_basedLoopGroup {γ : ℝ → G} (hγ : γ ∈ basedLoopGroup I G) (n : ℤ) :
    γ n = 1 := by
  have h := hγ.1.2.int_mul_eq n
  rw [mul_one] at h
  rw [h, hγ.2]

/-- Property (`LG = ΩG · G`). The free loops are the products `β · g` of a based loop `β` and a
constant loop `g`. -/
theorem mem_loopGroup_iff_exists_mem_basedLoopGroup (γ : ℝ → G) :
    γ ∈ loopGroup I G ↔ ∃ β ∈ basedLoopGroup I G, ∃ g : G, γ = β * fun _ ↦ g := by
  constructor
  · intro hγ
    refine ⟨γ * fun _ ↦ (γ 0)⁻¹, ⟨(loopGroup I G).mul_mem hγ (const_mem_loopGroup I _), ?_⟩,
      γ 0, ?_⟩
    · rw [Pi.mul_apply, mul_inv_cancel]
    · funext x
      rw [Pi.mul_apply, Pi.mul_apply, inv_mul_cancel_right]
  · rintro ⟨β, hβ, g, rfl⟩
    exact (loopGroup I G).mul_mem hβ.1 (const_mem_loopGroup I g)

/-- Property (the factorisation `γ = β · γ(0)`). In a free loop `γ` the based factor is
unique: it is `γ · γ(0)⁻¹`. So `γ ↦ γ · γ(0)⁻¹` identifies the cosets `γ G` of the constant
loops with the based loops. -/
theorem existsUnique_mem_basedLoopGroup_mul_const {γ : ℝ → G} (hγ : γ ∈ loopGroup I G) :
    ∃! β : ℝ → G, β ∈ basedLoopGroup I G ∧ ∃ g : G, γ = β * fun _ ↦ g := by
  obtain ⟨β, hβ, g, hg⟩ := (mem_loopGroup_iff_exists_mem_basedLoopGroup I γ).1 hγ
  refine ⟨β, ⟨hβ, g, hg⟩, ?_⟩
  rintro β' ⟨hβ', g', hg'⟩
  have h0 : g' = g := by
    have h1 := congrFun hg 0
    have h2 := congrFun hg' 0
    rw [Pi.mul_apply, hβ.2, one_mul] at h1
    rw [Pi.mul_apply, hβ'.2, one_mul] at h2
    rw [← h1, ← h2]
  funext x
  have h1 := congrFun hg x
  have h2 := congrFun hg' x
  rw [Pi.mul_apply] at h1 h2
  rw [h0, h1] at h2
  exact (mul_right_cancel h2).symm

end Loops

/-- Non-instance (loops are `1`-periodic): the smooth map `t ↦ e^{it}` into the circle has period
`2π`, not `1`, so it is not in `LG`; `LG = ⊤` or a dropped periodicity condition fails this. -/
theorem circleExp_not_mem_loopGroup :
    (fun t : ℝ ↦ Circle.exp t) ∉ loopGroup (𝓡 1) Circle := by
  rintro ⟨-, h⟩
  have := congrArg (fun z : Circle ↦ (z : ℂ)) (h 0)
  simp only [zero_add, Circle.coe_exp, Complex.ofReal_one, one_mul, Circle.exp_zero,
    Circle.coe_one] at this
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 this
  have him := congrArg Complex.im hn
  simp only [Complex.I_im, Complex.mul_im, Complex.intCast_re, Complex.mul_re, Complex.re_ofNat,
    Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, mul_one, zero_mul,
    add_zero, Complex.I_re, Complex.intCast_im, sub_self] at him
  have hπ := Real.two_le_pi
  rcases lt_trichotomy n 0 with h0 | rfl | h0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    nlinarith
  · simp only [Int.cast_zero, zero_mul, one_ne_zero] at him
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
    nlinarith

/-- Non-instance (a based loop closes up): the smooth map `t ↦ e^{it}` into the circle group
starts at `1` but has period `2π`, not `1`, so it is not a based loop. -/
theorem circleExp_not_mem_basedLoopGroup :
    (fun t : ℝ ↦ Circle.exp t) ∉ basedLoopGroup (𝓡 1) Circle :=
  fun h ↦ circleExp_not_mem_loopGroup h.1

/-- Example (the loop winding once around the circle group): `t ↦ e^{2πit}` is a based loop of
the circle group. -/
theorem circleLoop_mem_basedLoopGroup :
    (fun t : ℝ ↦ Circle.exp (2 * π * t)) ∈ basedLoopGroup (𝓡 1) Circle := by
  refine ⟨⟨contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff, fun t ↦ ?_⟩, ?_⟩
  · change Circle.exp (2 * π * (t + 1)) = Circle.exp (2 * π * t)
    rw [mul_add, mul_one, Circle.exp_add_two_pi]
  · change Circle.exp (2 * π * 0) = 1
    rw [mul_zero, Circle.exp_zero]

/-- Example (a based loop that is not constant): the based loops of the circle group are more
than the constant loop `1`, since `t ↦ e^{2πit}` takes the value `-1` at `t = 1/2`. -/
theorem basedLoopGroup_circle_ne_bot : basedLoopGroup (𝓡 1) Circle ≠ ⊥ := by
  intro h
  have h1 : (fun t : ℝ ↦ Circle.exp (2 * π * t)) = 1 :=
    (Subgroup.mem_bot.1 (h ▸ circleLoop_mem_basedLoopGroup))
  have h2 := congrArg (fun z : Circle ↦ (z : ℂ)) (congrFun h1 (1 / 2))
  simp only [Pi.one_apply, Circle.coe_exp, Circle.coe_one] at h2
  rw [show ((2 * π * (1 / 2) : ℝ) : ℂ) * Complex.I = π * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I] at h2
  norm_num at h2

end LieGroup

namespace LieAlgebra

variable {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype ι]

/-- Characterisation (abelian, rank 1): for `L = K` the coordinate `X` is the one basic invariant,
of degree `1`, so `0` is an exponent; the zero function and the non-invariant or non-reduced
variants of `R₊/R₊²` fail this. -/
theorem exponentMultiplicity_zero_of_isLieAbelian [CharZero K] [IsLieAbelian L]
    (b : Module.Basis Unit K L) :
    exponentMultiplicity b 0 = 1 := by
  classical
  have hD : ∀ x : L, (MvPolynomial.mkDerivation K fun i ↦ ∑ j, MvPolynomial.C
      (-b.coord i ⁅x, b j⁆) * MvPolynomial.X j :
        Derivation K (MvPolynomial Unit K) (MvPolynomial Unit K)) = 0 := fun x ↦
    MvPolynomial.derivation_ext fun i ↦ by
      simp only [Finset.univ_unique, PUnit.default_eq_unit, trivial_lie_zero,
        map_zero, Pi.zero_apply, neg_zero, zero_mul, Finset.sum_const_zero,
        MvPolynomial.mkDerivation_X, Derivation.coe_zero]
  have hunit : ∀ m : Unit →₀ ℕ, m () = 0 → m = 0 := fun m hm ↦ Finsupp.ext fun _ ↦ hm
  have hV : MvPolynomial.homogeneousSubmodule Unit K 1 ⊓
      LinearMap.ker (MvPolynomial.lcoeff K (0 : Unit →₀ ℕ)) = K ∙ MvPolynomial.X () := by
    refine le_antisymm (fun p hp ↦ ?_) (Submodule.span_le.2 (Set.singleton_subset_iff.2
      ⟨MvPolynomial.isHomogeneous_X K (), MvPolynomial.coeff_zero_X ()⟩))
    have hp1 : p.IsHomogeneous 1 := (Submodule.mem_inf.1 hp).1
    refine Submodule.mem_span_singleton.2 ⟨MvPolynomial.coeff (Finsupp.single () 1) p, ?_⟩
    ext m
    rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_X, smul_eq_mul]
    by_cases hm : Finsupp.single () 1 = m
    · rw [if_pos hm, mul_one, hm]
    · rw [if_neg hm, mul_zero, hp1.coeff_eq_zero]
      intro hdeg
      apply hm
      ext
      rw [Finsupp.degree_eq_sum, Fintype.sum_unique] at hdeg
      rw [Finsupp.single_eq_same]
      exact hdeg.symm
  have hB : (K ∙ (MvPolynomial.X () : MvPolynomial Unit K)) ⊓
      (LinearMap.ker (MvPolynomial.lcoeff K (0 : Unit →₀ ℕ)) *
        LinearMap.ker (MvPolynomial.lcoeff K (0 : Unit →₀ ℕ))) = ⊥ := by
    have hle : LinearMap.ker (MvPolynomial.lcoeff K (0 : Unit →₀ ℕ)) *
        LinearMap.ker (MvPolynomial.lcoeff K (0 : Unit →₀ ℕ)) ≤
          LinearMap.ker (MvPolynomial.lcoeff K (Finsupp.single () 1)) := by
      refine Submodule.mul_le.2 fun m hm n hn ↦ ?_
      rw [LinearMap.mem_ker, MvPolynomial.lcoeff_apply] at hm hn ⊢
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun uw huw ↦ ?_
      rw [Finset.mem_antidiagonal] at huw
      have h1 : uw.1 () + uw.2 () = 1 := by
        rw [← Finsupp.add_apply, huw, Finsupp.single_eq_same]
      rcases Nat.eq_zero_or_pos (uw.1 ()) with h0 | h0
      · rw [hunit _ h0, hm, zero_mul]
      · rw [hunit uw.2 (by omega), hn, mul_zero]
    refine (Submodule.eq_bot_iff _).2 fun p hp ↦ ?_
    obtain ⟨hps, hpm⟩ := Submodule.mem_inf.1 hp
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hps
    have := hle hpm
    rw [LinearMap.mem_ker, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_smul,
      MvPolynomial.coeff_X, if_pos rfl, smul_eq_mul, mul_one] at this
    rw [this, zero_smul]
  have hRp : (⨅ x : L, LinearMap.ker (MvPolynomial.mkDerivation K fun i ↦ ∑ j, MvPolynomial.C
      (-b.coord i ⁅x, b j⁆) * MvPolynomial.X j :
        Derivation K (MvPolynomial Unit K) (MvPolynomial Unit K)).toLinearMap) ⊓
      LinearMap.ker (MvPolynomial.lcoeff K (0 : Unit →₀ ℕ)) =
      LinearMap.ker (MvPolynomial.lcoeff K (0 : Unit →₀ ℕ)) :=
    inf_eq_right.2 (le_iInf fun x p _ ↦ LinearMap.mem_ker.2 (DFunLike.congr_fun (hD x) p))
  dsimp only [exponentMultiplicity]
  rw [zero_add, hRp, hV, hB, finrank_bot, finrank_span_singleton (MvPolynomial.X_ne_zero ())]

end LieAlgebra

namespace LieAlgebra

/-- The two-dimensional non-abelian Lie algebra `aff` over `K`: the plane `K²` with
`[u, v] = (0, u₀ v₁ - v₀ u₁)`, so that `[x, y] = y` on the standard basis `x, y`. -/
def AffTwo (K : Type*) : Type _ := Fin 2 → K

namespace AffTwo

variable (K : Type*) [Field K]

/-- The additive group of `aff`: that of `K²`. -/
instance : AddCommGroup (AffTwo K) := inferInstanceAs (AddCommGroup (Fin 2 → K))

/-- The vector space structure of `aff`: that of `K²`. -/
instance : Module K (AffTwo K) := inferInstanceAs (Module K (Fin 2 → K))

/-- The bracket of `aff`: `[u, v] = (0, u₀ v₁ - v₀ u₁)`. -/
instance : Bracket (AffTwo K) (AffTwo K) :=
  ⟨fun u v ↦ (![0, u 0 * v 1 - v 0 * u 1] : Fin 2 → K)⟩

variable {K}

/-- The bracket of `aff`, coordinate by coordinate. -/
theorem lie_apply (u v : AffTwo K) (i : Fin 2) :
    (⁅u, v⁆ : AffTwo K) i = (![0, u 0 * v 1 - v 0 * u 1] : Fin 2 → K) i := rfl

/-- The sum in `aff`, coordinate by coordinate. -/
theorem add_apply (u v : AffTwo K) (i : Fin 2) : (u + v : AffTwo K) i = u i + v i := rfl

/-- The scalar multiple in `aff`, coordinate by coordinate. -/
theorem smul_apply (t : K) (u : AffTwo K) (i : Fin 2) : (t • u : AffTwo K) i = t * u i := rfl

/-- The zero of `aff`, coordinate by coordinate. -/
theorem zero_apply (i : Fin 2) : (0 : AffTwo K) i = 0 := rfl

variable (K)

/-- `aff` is a Lie ring: the bracket is biadditive, alternating and satisfies Jacobi. -/
instance : LieRing (AffTwo K) where
  add_lie u v w := by
    funext i
    fin_cases i <;> simp [lie_apply, add_apply]
    ring
  lie_add u v w := by
    funext i
    fin_cases i <;> simp [lie_apply, add_apply]
    ring
  lie_self u := by
    funext i
    fin_cases i <;> simp [lie_apply, zero_apply]
  leibniz_lie u v w := by
    funext i
    fin_cases i <;> simp [lie_apply, add_apply]
    ring

/-- `aff` is a Lie algebra over `K`. -/
instance : LieAlgebra K (AffTwo K) where
  lie_smul t u v := by
    funext i
    fin_cases i <;> simp [lie_apply, smul_apply]
    ring

end AffTwo

/-- The standard basis `x = (1, 0)`, `y = (0, 1)` of `aff`, with `[x, y] = y`. -/
def affBasis (K : Type*) [Field K] : Module.Basis (Fin 2) K (AffTwo K) := Pi.basisFun K (Fin 2)

/-- The coordinates of `affBasis` are the two coordinates of `K²`. -/
theorem affBasis_coord {K : Type*} [Field K] (i : Fin 2) (v : AffTwo K) :
    (affBasis K).coord i v = v i := Pi.basisFun_repr K (Fin 2) v i

/-- The coordinates of `affBasis`, read through `repr`. -/
theorem affBasis_repr {K : Type*} [Field K] (v : AffTwo K) (i : Fin 2) :
    (affBasis K).repr v i = v i := Pi.basisFun_repr K (Fin 2) v i

/-- The basis vectors of `affBasis` are the unit vectors of `K²`. -/
theorem affBasis_apply {K : Type*} [Field K] (j : Fin 2) :
    (affBasis K j : Fin 2 → K) = Pi.single j 1 := Pi.basisFun_apply K (Fin 2) j

/-- The coordinates of the basis vectors of `affBasis`. -/
theorem affBasis_apply_apply {K : Type*} [Field K] (j i : Fin 2) :
    (affBasis K j : AffTwo K) i = (Pi.single j 1 : Fin 2 → K) i := congrFun (affBasis_apply j) i

/-- The invariance derivation of `y = (0, 1)` is `X₀ ∂/∂X₁`. -/
theorem affBasis_derivation_y (K : Type*) [Field K] :
    (MvPolynomial.mkDerivation K fun i ↦ ∑ j, MvPolynomial.C
      (-(affBasis K).coord i ⁅affBasis K 1, affBasis K j⁆) * MvPolynomial.X j :
        Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) =
      (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) • (MvPolynomial.pderiv 1 :
        Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) := by
  refine MvPolynomial.derivation_ext fun i ↦ ?_
  fin_cases i <;> simp [MvPolynomial.mkDerivation_X, Fin.sum_univ_two, affBasis_repr,
    AffTwo.lie_apply, affBasis_apply_apply]

/-- An invariant polynomial on `aff` has no `X₁`-derivative: it is killed by `X₀ ∂/∂X₁`. -/
theorem aff_pderiv_eq_zero {K : Type*} [Field K] {p : MvPolynomial (Fin 2) K}
    (hp : p ∈ ⨅ x : AffTwo K, LinearMap.ker (MvPolynomial.mkDerivation K fun i ↦ ∑ j,
      MvPolynomial.C (-(affBasis K).coord i ⁅x, affBasis K j⁆) * MvPolynomial.X j :
        Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)).toLinearMap) :
    MvPolynomial.pderiv 1 p = 0 := by
  have h := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hp (affBasis K 1))
  rw [Derivation.coeFn_coe, affBasis_derivation_y, Derivation.smul_apply, smul_eq_mul,
    mul_eq_zero] at h
  exact h.resolve_left (MvPolynomial.X_ne_zero 0)

/-- The coordinate `X₀` is invariant on `aff`: every `ad x` maps into the line of `y`. -/
theorem aff_derivation_X_zero {K : Type*} [Field K] (x : AffTwo K) :
    (MvPolynomial.mkDerivation K fun i ↦ ∑ j, MvPolynomial.C
      (-(affBasis K).coord i ⁅x, affBasis K j⁆) * MvPolynomial.X j :
        Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)) (MvPolynomial.X 0) =
      0 := by
  simp [MvPolynomial.mkDerivation_X, affBasis_repr, AffTwo.lie_apply]

/-- `X₀ⁿ`, `n ≠ 0`, is an invariant of `aff` without constant term. -/
theorem aff_X_zero_pow_mem {K : Type*} [Field K] {n : ℕ} (hn : n ≠ 0) :
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ^ n ∈
      (⨅ x : AffTwo K, LinearMap.ker (MvPolynomial.mkDerivation K fun i ↦ ∑ j,
        MvPolynomial.C (-(affBasis K).coord i ⁅x, affBasis K j⁆) * MvPolynomial.X j :
          Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)).toLinearMap) ⊓
        LinearMap.ker (MvPolynomial.lcoeff K (0 : Fin 2 →₀ ℕ)) := by
  classical
  refine Submodule.mem_inf.2 ⟨(Submodule.mem_iInf _).2 fun x ↦ ?_, ?_⟩
  · rw [LinearMap.mem_ker, Derivation.coeFn_coe, Derivation.leibniz_pow, aff_derivation_X_zero,
      smul_zero, smul_zero]
  · rw [LinearMap.mem_ker, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_X_pow,
      if_neg (Finsupp.single_ne_zero.2 hn)]

/-- In characteristic `0` an invariant of `aff` has no term in `X₁`. -/
theorem aff_coeff_eq_zero {K : Type*} [Field K] [CharZero K] {p : MvPolynomial (Fin 2) K}
    (hp : p ∈ ⨅ x : AffTwo K, LinearMap.ker (MvPolynomial.mkDerivation K fun i ↦ ∑ j,
      MvPolynomial.C (-(affBasis K).coord i ⁅x, affBasis K j⁆) * MvPolynomial.X j :
        Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)).toLinearMap)
    {m : Fin 2 →₀ ℕ} (hm : m 1 ≠ 0) : MvPolynomial.coeff m p = 0 := by
  have h := MvPolynomial.coeff_pderiv (i := 1) p (m - Finsupp.single 1 1)
  rw [aff_pderiv_eq_zero hp, MvPolynomial.coeff_zero, Finsupp.sub_add_single_one_cancel hm] at h
  exact (mul_eq_zero.1 h.symm).resolve_right (Nat.cast_add_one_ne_zero _)

/-- In characteristic `0` a degree-`d` invariant of `aff` is a multiple of `X₀ᵈ`. -/
theorem aff_eq_C_mul_X_zero_pow {K : Type*} [Field K] [CharZero K] {d : ℕ}
    {p : MvPolynomial (Fin 2) K}
    (hp : p ∈ ⨅ x : AffTwo K, LinearMap.ker (MvPolynomial.mkDerivation K fun i ↦ ∑ j,
      MvPolynomial.C (-(affBasis K).coord i ⁅x, affBasis K j⁆) * MvPolynomial.X j :
        Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)).toLinearMap)
    (hd : p.IsHomogeneous d) :
    p = MvPolynomial.C (MvPolynomial.coeff (Finsupp.single 0 d) p) * MvPolynomial.X 0 ^ d := by
  classical
  ext m
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]
    by_cases hm : m 1 = 0
    · refine hd.coeff_eq_zero fun hdeg ↦ h ?_
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, hm] at hdeg
      ext j
      fin_cases j
      · simp
        omega
      · simp [hm]
    · exact aff_coeff_eq_zero hp hm

/-- A product of two polynomials on `K²` without constant term has no `X₀` term. -/
theorem mul_le_ker_coeff_X_zero {K : Type*} [Field K] :
    LinearMap.ker (MvPolynomial.lcoeff K (0 : Fin 2 →₀ ℕ)) *
        LinearMap.ker (MvPolynomial.lcoeff K (0 : Fin 2 →₀ ℕ)) ≤
      LinearMap.ker (MvPolynomial.lcoeff K (Finsupp.single (0 : Fin 2) 1)) := by
  refine Submodule.mul_le.2 fun p hp q hq ↦ ?_
  rw [LinearMap.mem_ker, MvPolynomial.lcoeff_apply] at hp hq ⊢
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun uw huw ↦ ?_
  rw [Finset.mem_antidiagonal] at huw
  have h0 : uw.1 0 + uw.2 0 = 1 := by simpa using DFunLike.congr_fun huw 0
  have h1 : uw.1 1 + uw.2 1 = 0 := by simpa using DFunLike.congr_fun huw 1
  rcases Nat.eq_zero_or_pos (uw.1 0) with ha | ha
  · have e : uw.1 = 0 := Finsupp.ext fun j ↦ by fin_cases j <;> simp <;> omega
    rw [e, hp, zero_mul]
  · have e : uw.2 = 0 := Finsupp.ext fun j ↦ by fin_cases j <;> simp <;> omega
    rw [e, hq, mul_zero]

/-- Regime (the object shut out): `ZMod 3`, over which the count on `aff` sees the spurious
degree-`3` basic invariant `X₁³` (`3 X₁² = 0`; not proved here), lies outside the regime
`[CharZero K]` of `exponentMultiplicity`, so that the count is no longer defined there. -/
theorem exponentMultiplicity_regime_not_charZero_zmod_three : ¬ CharZero (ZMod 3) := by
  intro h
  exact absurd (Nat.cast_injective (R := ZMod 3) (show ((3 : ℕ) : ZMod 3) = ((0 : ℕ) : ZMod 3)
    from rfl)) (by norm_num)

/-- Characterisation (`aff`, characteristic `0`): the invariants of `aff` are `K[X₀]`, so `X₀` is
the one basic invariant. It has degree `1`, so the value is `1` at `0` and `0` elsewhere. -/
theorem exponentMultiplicity_aff {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    exponentMultiplicity (affBasis K) m = if m = 0 then 1 else 0 := by
  classical
  have hX : (MvPolynomial.X 0 : MvPolynomial (Fin 2) K) ∈
      (⨅ x : AffTwo K, LinearMap.ker (MvPolynomial.mkDerivation K fun i ↦ ∑ j,
        MvPolynomial.C (-(affBasis K).coord i ⁅x, affBasis K j⁆) * MvPolynomial.X j :
          Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)).toLinearMap) ⊓
        LinearMap.ker (MvPolynomial.lcoeff K (0 : Fin 2 →₀ ℕ)) := by
    simpa using aff_X_zero_pow_mem (K := K) one_ne_zero
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [if_pos rfl]
    dsimp only [exponentMultiplicity]
    have hV : MvPolynomial.homogeneousSubmodule (Fin 2) K 1 ⊓
        ((⨅ x : AffTwo K, LinearMap.ker (MvPolynomial.mkDerivation K fun i ↦ ∑ j,
          MvPolynomial.C (-(affBasis K).coord i ⁅x, affBasis K j⁆) * MvPolynomial.X j :
            Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)).toLinearMap) ⊓
          LinearMap.ker (MvPolynomial.lcoeff K (0 : Fin 2 →₀ ℕ))) =
        K ∙ MvPolynomial.X 0 := by
      refine le_antisymm (fun p hp ↦ ?_) (Submodule.span_le.2 (Set.singleton_subset_iff.2
        (Submodule.mem_inf.2 ⟨MvPolynomial.isHomogeneous_X K 0, hX⟩)))
      obtain ⟨hH, hR⟩ := Submodule.mem_inf.1 hp
      refine Submodule.mem_span_singleton.2 ⟨MvPolynomial.coeff (Finsupp.single 0 1) p, ?_⟩
      rw [aff_eq_C_mul_X_zero_pow (Submodule.mem_inf.1 hR).1 hH, pow_one, MvPolynomial.C_mul',
        MvPolynomial.coeff_smul, MvPolynomial.coeff_X, smul_eq_mul, if_pos rfl, mul_one]
    have hB : (K ∙ (MvPolynomial.X 0 : MvPolynomial (Fin 2) K)) ⊓
        (((⨅ x : AffTwo K, LinearMap.ker (MvPolynomial.mkDerivation K fun i ↦ ∑ j,
          MvPolynomial.C (-(affBasis K).coord i ⁅x, affBasis K j⁆) * MvPolynomial.X j :
            Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)).toLinearMap) ⊓
          LinearMap.ker (MvPolynomial.lcoeff K (0 : Fin 2 →₀ ℕ))) *
        ((⨅ x : AffTwo K, LinearMap.ker (MvPolynomial.mkDerivation K fun i ↦ ∑ j,
          MvPolynomial.C (-(affBasis K).coord i ⁅x, affBasis K j⁆) * MvPolynomial.X j :
            Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)).toLinearMap) ⊓
          LinearMap.ker (MvPolynomial.lcoeff K (0 : Fin 2 →₀ ℕ)))) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun p hp ↦ ?_
      obtain ⟨hps, hpm⟩ := Submodule.mem_inf.1 hp
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hps
      have := mul_le_ker_coeff_X_zero (Submodule.mul_le.2 (fun a ha c hc ↦
        Submodule.mul_mem_mul (Submodule.mem_inf.1 ha).2 (Submodule.mem_inf.1 hc).2) hpm)
      rw [LinearMap.mem_ker, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_X, smul_eq_mul, if_pos rfl, mul_one] at this
      rw [this, zero_smul]
    rw [zero_add, hV, hB, finrank_bot, finrank_span_singleton (MvPolynomial.X_ne_zero 0)]
  · rw [if_neg hm.ne']
    dsimp only [exponentMultiplicity]
    refine Nat.sub_eq_zero_of_le (le_of_eq (congrArg
      (fun S : Submodule K (MvPolynomial (Fin 2) K) ↦ Module.finrank K ↥S)
      (inf_eq_left.2 ?_)).symm)
    intro p hp
    obtain ⟨hH, hR⟩ := Submodule.mem_inf.1 hp
    rw [aff_eq_C_mul_X_zero_pow (Submodule.mem_inf.1 hR).1 hH, pow_succ', ← mul_assoc,
      MvPolynomial.C_mul']
    exact Submodule.mul_mem_mul (Submodule.smul_mem _ _ hX) (aff_X_zero_pow_mem hm.ne')

end LieAlgebra

namespace ComplementaryLemmas.Exponents

open MvPolynomial

/-- The rotation algebra `so(3)` over `K`: vectors of `K³` under the cross product. -/
def SoThree (K : Type*) : Type _ := Fin 3 → K

namespace SoThree

variable (K : Type*) [Field K]

/-- `so(3)` is a Lie ring under the cross product. -/
instance : LieRing (SoThree K) := Cross.lieRing (R := K)

/-- The vector space structure of `so(3)`: that of `K³`. -/
instance : Module K (SoThree K) := inferInstanceAs (Module K (Fin 3 → K))

/-- `so(3)` is a Lie algebra over `K`. -/
instance : LieAlgebra K (SoThree K) where
  lie_smul t u v := map_smul (crossProduct (u : Fin 3 → K)) t (v : Fin 3 → K)

/-- The standard basis of `so(3)`. -/
def basis : Module.Basis (Fin 3) K (SoThree K) := Pi.basisFun K (Fin 3)

variable {K}

/-- The field of the rotation about the axis `k`, as a derivation of the polynomials. -/
def rotation (K : Type*) [Field K] (k : Fin 3) :
    Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K) :=
  (X (k + 2) : MvPolynomial (Fin 3) K) • pderiv (k + 1) -
    (X (k + 1) : MvPolynomial (Fin 3) K) • pderiv (k + 2)

/-- The coordinates of a bracket with a basis vector of `so(3)`. -/
theorem coord_lie_basis (x : Fin 3 → K) (i j : Fin 3) :
    (basis K).coord i ⁅(show SoThree K from x), basis K j⁆ =
      crossProduct x (Pi.single j 1) i := by
  rw [← Pi.basisFun_apply K (Fin 3) j]
  exact Pi.basisFun_repr K (Fin 3) (crossProduct x (Pi.basisFun K (Fin 3) j)) i

/-- The adjoint action of `x` on the polynomials on `so(3)` is a combination of the rotations about
the three axes. -/
theorem mkDerivation_eq (x : Fin 3 → K) :
    (mkDerivation K fun i ↦ ∑ j,
      C (-(basis K).coord i ⁅(show SoThree K from x), basis K j⁆) * X j :
        Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K)) =
    x 0 • rotation K 0 + x 1 • rotation K 1 + x 2 • rotation K 2 := by
  refine derivation_ext fun i ↦ ?_
  simp only [mkDerivation_X, coord_lie_basis, Fin.sum_univ_three]
  fin_cases i <;> simp [cross_apply, pderiv_X, rotation, smul_eq_C_mul] <;> ring

/-- The invariant polynomials on `so(3)` are those that the three rotations kill. -/
theorem mem_iInf_ker_iff (p : MvPolynomial (Fin 3) K) :
    (p ∈ ⨅ x : SoThree K, LinearMap.ker (mkDerivation K fun i ↦ ∑ j,
      C (-(basis K).coord i ⁅x, basis K j⁆) * X j :
        Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K)).toLinearMap) ↔
      ∀ k, rotation K k p = 0 := by
  rw [Submodule.mem_iInf]
  change (∀ x : Fin 3 → K, (mkDerivation K fun i ↦ ∑ j,
    C (-(basis K).coord i ⁅(show SoThree K from x), basis K j⁆) * X j :
      Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K)) p = 0) ↔ _
  simp only [mkDerivation_eq, Derivation.add_apply, Derivation.smul_apply]
  refine ⟨fun h ↦ Fin.forall_fin_succ.2 ⟨?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩, fun h x ↦ by simp [h]⟩
  · simpa using h ![1, 0, 0]
  · simpa using h ![0, 1, 0]
  · simpa using h ![0, 0, 1]

/-- The basic invariant `x² + y² + z²` of `so(3)`. -/
def normSq (K : Type*) [Field K] : MvPolynomial (Fin 3) K := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

theorem rotation_normSq (k : Fin 3) : rotation K k (normSq K) = 0 := by
  fin_cases k <;> simp [rotation, normSq, pderiv_X] <;> ring

/-- The differential of an invariant polynomial is a multiple of `x dx + y dy + z dz`. -/
theorem exists_pderiv_eq {p : MvPolynomial (Fin 3) K} (hp : ∀ k, rotation K k p = 0) :
    ∃ g, ∀ i, pderiv i p = X i * g := by
  have h0 := hp 0
  have h1 := hp 1
  have h2 := hp 2
  simp only [rotation, Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul, sub_eq_zero]
    at h0 h1 h2
  change X 2 * pderiv 1 p = X 1 * pderiv 2 p at h0
  change X 0 * pderiv 2 p = X 2 * pderiv 0 p at h1
  change X 1 * pderiv 0 p = X 0 * pderiv 1 p at h2
  obtain ⟨g, hg⟩ : (X 0 : MvPolynomial (Fin 3) K) ∣ pderiv 0 p :=
    (X_prime.dvd_or_dvd ⟨_, h2⟩).resolve_left (by simp [X_dvd_X])
  have hX : (X 0 : MvPolynomial (Fin 3) K) ≠ 0 := X_ne_zero 0
  refine ⟨g, Fin.forall_fin_succ.2 ⟨hg, Fin.forall_fin_two.2 ⟨mul_left_cancel₀ hX ?_,
    mul_left_cancel₀ hX ?_⟩⟩⟩
  · change X 0 * pderiv 1 p = X 0 * (X 1 * g)
    rw [← h2, hg]; ring
  · change X 0 * pderiv 2 p = X 0 * (X 2 * g)
    rw [h1, hg]; ring

/-- A homogeneous invariant polynomial of positive degree on `so(3)` is the product of
`x² + y² + z²` and an invariant polynomial. -/
theorem exists_eq_normSq_mul [CharZero K] {d : ℕ} (hd : d ≠ 0) {p : MvPolynomial (Fin 3) K}
    (hp : ∀ k, rotation K k p = 0) (h : p.IsHomogeneous d) :
    ∃ g, (∀ k, rotation K k g = 0) ∧ p = normSq K * g := by
  obtain ⟨g, hg⟩ := exists_pderiv_eq hp
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd
  have he : (d : K) • p = normSq K * g := by
    rw [Nat.cast_smul_eq_nsmul, ← h.sum_X_mul_pderiv, normSq]
    simp only [hg, Fin.sum_univ_three]
    ring
  have hpg : p = normSq K * ((d : K)⁻¹ • g) := by
    rw [mul_smul_comm, ← he, smul_smul, inv_mul_cancel₀ hd', one_smul]
  refine ⟨_, fun k ↦ ?_, hpg⟩
  have h1 := hp k
  rw [hpg, Derivation.leibniz, rotation_normSq, smul_zero, add_zero, smul_eq_mul] at h1
  refine (mul_eq_zero.1 h1).resolve_left fun h0 ↦ ?_
  have h2 := congrArg (eval ![1, 0, 0]) h0
  simp [normSq] at h2

theorem isHomogeneous_normSq : (normSq K).IsHomogeneous 2 :=
  ((isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)).add (isHomogeneous_X_pow 2 2)

theorem coeff_normSq : coeff (Finsupp.single 0 2) (normSq K) = 1 := by
  classical
  simp [normSq, coeff_X_pow, Finsupp.single_left_inj]

/-- An invariant polynomial on `so(3)` has no term of degree `1`. -/
theorem coeff_single_one {p : MvPolynomial (Fin 3) K} (hp : ∀ k, rotation K k p = 0) :
    coeff (Finsupp.single 0 1) p = 0 := by
  obtain ⟨g, hg⟩ := exists_pderiv_eq hp
  have h := coeff_pderiv (i := 0) p 0
  rw [hg, ← constantCoeff_eq, map_mul, constantCoeff_X, zero_mul] at h
  simpa using h.symm

/-- The coefficient of `x²` in a product whose first factor has no terms of degree `0` or `1`. -/
theorem coeff_single_two_mul {p q : MvPolynomial (Fin 3) K} (h0 : coeff 0 p = 0)
    (h1 : coeff (Finsupp.single 0 1) p = 0) :
    coeff (Finsupp.single 0 2) (p * q) = coeff (Finsupp.single 0 2) p * coeff 0 q := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (Finsupp.single 0 2, 0)]
  · intro u hu hne
    rw [Finset.mem_antidiagonal] at hu
    have hu0 : u.1 0 + u.2 0 = 2 := by simpa using DFunLike.congr_fun hu 0
    have hu1 : u.1 1 + u.2 1 = 0 := by simpa using DFunLike.congr_fun hu 1
    have hu2 : u.1 2 + u.2 2 = 0 := by simpa using DFunLike.congr_fun hu 2
    have h : u.1 = Finsupp.single 0 (u.1 0) :=
      Finsupp.ext fun j ↦ by fin_cases j <;> simp <;> omega
    obtain h3 | h3 | h3 : u.1 0 = 0 ∨ u.1 0 = 1 ∨ u.1 0 = 2 := by omega
    · rw [h, h3, Finsupp.single_zero, h0, zero_mul]
    · rw [h, h3, h1, zero_mul]
    · refine absurd (Prod.ext (h.trans (by rw [h3])) ?_) hne
      exact Finsupp.ext fun j ↦ by fin_cases j <;> simp <;> omega
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (add_zero _)) h

end SoThree

open SoThree

/-- **The exponents of `so(3)`.** The only exponent is `1`, and it is simple. -/
theorem exponentMultiplicity_soThree {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    LieAlgebra.exponentMultiplicity (SoThree.basis K) m = if m = 1 then 1 else 0 := by
  classical
  dsimp only [LieAlgebra.exponentMultiplicity]
  set Rp : Submodule K (MvPolynomial (Fin 3) K) := (⨅ x : SoThree K, LinearMap.ker
    (mkDerivation K fun i ↦ ∑ j, C (-(basis K).coord i ⁅x, basis K j⁆) * X j :
      Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K)).toLinearMap) ⊓
    LinearMap.ker (lcoeff K (0 : Fin 3 →₀ ℕ)) with hRp
  have hmem (p : MvPolynomial (Fin 3) K) :
      p ∈ Rp ↔ (∀ k, rotation K k p = 0) ∧ coeff 0 p = 0 := by
    rw [hRp, Submodule.mem_inf, mem_iInf_ker_iff, LinearMap.mem_ker, lcoeff_apply]
  have hN : normSq K ∈ Rp :=
    (hmem _).2 ⟨rotation_normSq, isHomogeneous_normSq.coeff_eq_zero (by simp)⟩
  have hV {p : MvPolynomial (Fin 3) K} (hp : p ∈ homogeneousSubmodule (Fin 3) K (m + 1) ⊓ Rp) :
      ∃ g, (∀ k, rotation K k g = 0) ∧ p = normSq K * g ∧ (p ≠ 0 → 2 + g.totalDegree = m + 1) := by
    obtain ⟨hH, hR⟩ := Submodule.mem_inf.1 hp
    obtain ⟨g, hg, rfl⟩ := exists_eq_normSq_mul m.succ_ne_zero ((hmem _).1 hR).1 hH
    refine ⟨g, hg, rfl, fun h0 ↦ ?_⟩
    have h1 := left_ne_zero_of_mul h0
    rw [← IsHomogeneous.totalDegree hH h0,
      totalDegree_mul_of_isDomain h1 (right_ne_zero_of_mul h0),
      isHomogeneous_normSq.totalDegree h1]
  rcases Nat.lt_trichotomy m 1 with hm | rfl | hm
  · obtain rfl : m = 0 := by omega
    have hbot : homogeneousSubmodule (Fin 3) K (0 + 1) ⊓ Rp = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun p hp ↦ ?_
      obtain ⟨g, -, -, h⟩ := hV hp
      by_contra h0
      have := h h0
      omega
    rw [hbot, finrank_bot, Nat.zero_sub, if_neg zero_ne_one]
  · have hspan : homogeneousSubmodule (Fin 3) K (1 + 1) ⊓ Rp = K ∙ normSq K := by
      refine le_antisymm (fun p hp ↦ ?_) (Submodule.span_le.2 (Set.singleton_subset_iff.2
        (Submodule.mem_inf.2 ⟨isHomogeneous_normSq, hN⟩)))
      obtain ⟨g, -, hpg, h⟩ := hV hp
      by_cases h0 : p = 0
      · rw [h0]; exact Submodule.zero_mem _
      · have hg : g = C (coeff 0 g) := totalDegree_eq_zero_iff_eq_C.1 (by have := h h0; omega)
        exact Submodule.mem_span_singleton.2 ⟨coeff 0 g, by
          rw [hpg, smul_eq_C_mul, ← hg, mul_comm]⟩
    have hbot : (K ∙ normSq K) ⊓ Rp * Rp = ⊥ := by
      have hle : Rp * Rp ≤ LinearMap.ker (lcoeff K (Finsupp.single (0 : Fin 3) 2)) := by
        refine Submodule.mul_le.2 fun a ha b hb ↦ ?_
        obtain ⟨ha1, ha0⟩ := (hmem a).1 ha
        rw [LinearMap.mem_ker, lcoeff_apply, coeff_single_two_mul ha0 (coeff_single_one ha1),
          ((hmem b).1 hb).2, mul_zero]
      refine (Submodule.eq_bot_iff _).2 fun p hp ↦ ?_
      obtain ⟨hps, hpm⟩ := Submodule.mem_inf.1 hp
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hps
      have := hle hpm
      rw [LinearMap.mem_ker, lcoeff_apply, coeff_smul, coeff_normSq, smul_eq_mul, mul_one] at this
      rw [this, zero_smul]
    have hne : normSq K ≠ 0 := fun h ↦ by simpa [h] using coeff_normSq (K := K)
    rw [hspan, hbot, finrank_bot, finrank_span_singleton hne, if_pos rfl]
  · rw [if_neg (by omega)]
    refine Nat.sub_eq_zero_of_le (le_of_eq (congrArg
      (fun S : Submodule K (MvPolynomial (Fin 3) K) ↦ Module.finrank K ↥S)
      (inf_eq_left.2 fun p hp ↦ ?_)).symm)
    obtain ⟨g, hg, rfl, -⟩ := hV hp
    refine Submodule.mul_mem_mul hN ((hmem g).2 ⟨hg, ?_⟩)
    have h2 := coeff_single_two_mul (q := g) ((hmem _).1 hN).2 (coeff_single_one rotation_normSq)
    rw [coeff_normSq, one_mul] at h2
    have hH : (normSq K * g).IsHomogeneous (m + 1) := (Submodule.mem_inf.1 hp).1
    rw [← h2, hH.coeff_eq_zero (by simp; omega)]

end ComplementaryLemmas.Exponents
