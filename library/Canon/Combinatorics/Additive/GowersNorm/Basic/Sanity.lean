import Canon.Combinatorics.Additive.GowersNorm.Basic

open Finset
open scoped BigOperators ENNReal

noncomputable section

namespace GowersNormBasicSanity

variable {G : Type*}

/-- For `Ω ⊆ G` and `q ∈ (0, ∞)`,
`‖1_Ω‖_{L^q} = (|Ω|/|G|)^{1/q}`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 4.1.
Catalogue: nt-def-l-q-norm. -/
theorem cLpNorm_indicator [Fintype G] (Ω : Finset G) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ∞) :
    cLpNorm q ((Ω : Set G).indicator 1) = ((#Ω : ℝ) / Fintype.card G) ^ q.toReal⁻¹ := by
  have hr : q.toReal ≠ 0 := (ENNReal.toReal_pos hq0 hqt).ne'
  have hpow : ∀ x, |(Ω : Set G).indicator (1 : G → ℝ) x| ^ q.toReal
      = (Ω : Set G).indicator 1 x := by
    intro x
    by_cases hx : x ∈ Ω <;> simp [hx, Real.zero_rpow hr]
  rw [cLpNorm, if_neg hqt]
  congr 1
  simp_rw [hpow]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_indicator_subset _ (Finset.subset_univ Ω)]
  simp

/-- `‖f‖_{L^∞} = sup |f|`, so for non-empty `Ω ⊆ G` the indicator
has `‖1_Ω‖_{L^∞} = 1`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 4.1.
Catalogue: nt-def-l-q-norm. -/
theorem cLpNorm_top_indicator [Fintype G] (Ω : Finset G) (hΩ : Ω.Nonempty) :
    cLpNorm ∞ ((Ω : Set G).indicator 1) = 1 := by
  obtain ⟨a, ha⟩ := hΩ
  have : Nonempty G := ⟨a⟩
  have hle : ∀ x, |(Ω : Set G).indicator (1 : G → ℝ) x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ Ω <;> simp [hx]
  have ha1 : |(Ω : Set G).indicator (1 : G → ℝ) a| = 1 := by simp [ha]
  rw [cLpNorm, if_pos rfl]
  refine le_antisymm (ciSup_le hle) ?_
  rw [← ha1]
  exact le_ciSup (f := fun x => |(Ω : Set G).indicator (1 : G → ℝ) x|)
    (Set.finite_range _).bddAbove a

/-- Degenerate case of `nt-def-l-q-norm`: a constant function `c` has `‖c‖_{L^q} = |c|` for every
`q ∈ (0, ∞]`, because the average is over a probability measure.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 4.1.
Catalogue: nt-def-l-q-norm. -/
theorem cLpNorm_const [Fintype G] [Nonempty G] {q : ℝ≥0∞} (hq : q ≠ 0) (c : ℝ) :
    cLpNorm q (fun _ : G => c) = |c| := by
  by_cases hqt : q = ∞
  · rw [cLpNorm, if_pos hqt, ciSup_const]
  · rw [cLpNorm, if_neg hqt, Fintype.expect_const,
      Real.rpow_rpow_inv (abs_nonneg c) (ENNReal.toReal_pos hq hqt).ne']

/-- Degenerate case of `nt-def-combinatorial-cube-gowers-cube`: the vertex of the cube at
`ω = 0` is its base point `x`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 5.1,
unnumbered.
Catalogue: nt-def-combinatorial-cube-gowers-cube. -/
theorem gowersCube_zero [AddCommGroup G] {d : ℕ} (x : G) (h : Fin d → G) :
    gowersCube x h 0 = x := by
  simp [gowersCube]

/-- Characterisation of `nt-def-combinatorial-cube-gowers-cube`: the vertex of the cube at
`ω = (1, …, 1)` is `x + h_1 + ⋯ + h_d`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 5.1,
unnumbered.
Catalogue: nt-def-combinatorial-cube-gowers-cube. -/
theorem gowersCube_one [AddCommGroup G] {d : ℕ} (x : G) (h : Fin d → G) :
    gowersCube x h 1 = x + ∑ j, h j := by
  simp [gowersCube]

/-- `{0,1}^1` has the two elements `0` and `1`. -/
theorem univ_fin_one_fin_two : (univ : Finset (Fin 1 → Fin 2)) = {0, 1} := by
  ext ω
  have hω : ω = fun _ => ω 0 := funext fun i => by rw [Subsingleton.elim i 0]
  simp only [mem_univ, mem_insert, mem_singleton, true_iff]
  rw [hω]
  generalize ω 0 = a
  fin_cases a
  exacts [Or.inl rfl, Or.inr rfl]

theorem zero_ne_one_fin_one_fin_two : (0 : Fin 1 → Fin 2) ≠ 1 := fun h => by
  simpa using congrFun h 0

/-- In dimension `0` the Gowers inner product is the
average `E(f_0)`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 5.1.
Catalogue: nt-def-gowers-inner-product. -/
theorem gowersInner_zero [AddCommGroup G] [Fintype G] (f : (Fin 0 → Fin 2) → G → ℝ) :
    gowersInner 0 f = 𝔼 x, f 0 x := by
  have key : ∀ (x : G) (h : Fin 0 → G), ∏ ω, f ω (gowersCube x h ω) = f 0 x := by
    intro x h
    rw [Fintype.prod_unique]
    congr 1 <;> first | exact Subsingleton.elim _ _ | simp [gowersCube]
  simp only [gowersInner, key, Fintype.expect_const]

/-- Characterisation of `nt-def-gowers-inner-product`: in dimension `1` the Gowers inner product
is `⟨f_0, f_1⟩_{U^1} = E(f_0) E(f_1)`, since `x` and `x + h` are independent and uniform.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, Definition 5.1.
Catalogue: nt-def-gowers-inner-product. -/
theorem gowersInner_one [AddCommGroup G] [Fintype G] (f : (Fin 1 → Fin 2) → G → ℝ) :
    gowersInner 1 f = (𝔼 x, f 0 x) * 𝔼 y, f 1 y := by
  have hprod : ∀ (x : G) (h : Fin 1 → G),
      ∏ ω, f ω (gowersCube x h ω) = f 0 x * f 1 (x + h 0) := by
    intro x h
    rw [univ_fin_one_fin_two, Finset.prod_pair zero_ne_one_fin_one_fin_two]
    simp [gowersCube]
  simp only [gowersInner, hprod]
  rw [Finset.expect_mul]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [← Finset.mul_expect]
  congr 1
  exact Fintype.expect_equiv ((Equiv.funUnique (Fin 1) G).trans (Equiv.addLeft x)) _ _
    fun h => by simp

/-- `‖f‖_{U^1} = |E(f)|`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §5, unnumbered
(5.4).
Catalogue: nt-def-gowers-uniformity-norm. -/
theorem gowersNorm_one [AddCommGroup G] [Fintype G] (f : G → ℝ) :
    gowersNorm 1 f = |𝔼 x, f x| := by
  have h2 : ((2 ^ 1 : ℕ) : ℝ)⁻¹ = ((2 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [gowersNorm, gowersInner_one, h2]
  rw [← sq, ← sq_abs, Real.pow_rpow_inv_natCast (abs_nonneg _) two_ne_zero]

/-- Characterisation of `nt-def-gowers-uniformity-norm`: a constant function `c` has
`‖c‖_{U^d} = |c|` for every `d ≥ 1`. The product has `2^d` factors, and the root is the `2^d`-th.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §5, unnumbered
(5.4).
Catalogue: nt-def-gowers-uniformity-norm. -/
theorem gowersNorm_const [AddCommGroup G] [Fintype G] {d : ℕ} (hd : d ≠ 0) (c : ℝ) :
    gowersNorm d (fun _ : G => c) = |c| := by
  have hinner : gowersInner d (fun _ (_ : G) => c) = |c| ^ (2 ^ d) := by
    simp only [gowersInner, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.expect_const]
    exact ((Nat.even_pow.2 ⟨even_two, hd⟩).pow_abs c).symm
  rw [gowersNorm, hinner, Real.pow_rpow_inv_natCast (abs_nonneg c) (pow_ne_zero d two_ne_zero)]

/-- The function `±1` on `ℤ/2ℤ`: `1` at `0` and `−1` at `1`. -/
def signZModTwo : ZMod 2 → ℝ := fun x => if x = 0 then 1 else -1

theorem expect_signZModTwo : 𝔼 x, signZModTwo x = 0 := by
  rw [Fintype.expect_eq_sum_div_card, div_eq_zero_iff]
  left
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
  simp [signZModTwo, show (1 : ZMod 2) ≠ 0 by decide]

/-- Non-instance for `nt-def-gowers-uniformity-norm` (the source's remark): `‖·‖_{U^1}` is not a
norm, since it vanishes on the non-zero function `±1` on `ℤ/2ℤ`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §5, unnumbered
(5.4).
Catalogue: nt-def-gowers-uniformity-norm. -/
theorem gowersNorm_one_not_definite : signZModTwo ≠ 0 ∧ gowersNorm 1 signZModTwo = 0 := by
  refine ⟨fun h => by simpa [signZModTwo] using congrFun h 0, ?_⟩
  rw [gowersNorm_one, expect_signZModTwo, abs_zero]

/-- Degenerate case of `nt-def-gowers-uniform-function`: the zero function is Gowers uniform at
level `0` in every dimension `d ≥ 1`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §2, unnumbered
(prose).
Catalogue: nt-def-gowers-uniform-function. -/
theorem isGowersUniform_zero [AddCommGroup G] [Fintype G] {d : ℕ} (hd : d ≠ 0) :
    IsGowersUniform d 0 (0 : G → ℝ) := by
  have h := gowersNorm_const (G := G) hd 0
  rw [abs_zero] at h
  exact h.le

/-- Non-instance for `nt-def-gowers-uniform-function`: the constant function `1` is not Gowers
uniform at any level `ε < 1`, in any dimension `d ≥ 1`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §2, unnumbered
(prose).
Catalogue: nt-def-gowers-uniform-function. -/
theorem not_isGowersUniform_one [AddCommGroup G] [Fintype G] {d : ℕ} (hd : d ≠ 0) {ε : ℝ}
    (hε : ε < 1) : ¬ IsGowersUniform d ε (fun _ : G => (1 : ℝ)) := by
  rw [IsGowersUniform, gowersNorm_const hd, abs_one]
  exact not_le.2 hε

/-- Characterisation of `nt-def-gowers-uniform-function` (the source's warning that Gowers
uniform is not uniformly bounded): the function `±1` on `ℤ/2ℤ` is bounded by `1` and is Gowers
uniform at level `0` in `U^1`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §2, unnumbered
(prose).
Catalogue: nt-def-gowers-uniform-function. -/
theorem isGowersUniform_signZModTwo :
    (∀ x, |signZModTwo x| = 1) ∧ IsGowersUniform 1 0 signZModTwo := by
  refine ⟨fun x => ?_, gowersNorm_one_not_definite.2.le⟩
  by_cases hx : x = 0 <;> simp [signZModTwo, hx]

/-- Degenerate case of `nt-def-dual-function-gowers-dual-function`: in dimension `0` the product
over the non-zero vertices is empty, so `DF = 1`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered
(6.3).
Catalogue: nt-def-dual-function-gowers-dual-function. -/
theorem gowersDualFunction_zero [AddCommGroup G] [Fintype G] (F : G → ℝ) (x : G) :
    gowersDualFunction 0 F x = 1 := by
  have he : (univ : Finset (Fin 0 → Fin 2)).erase 0 = ∅ := by
    ext ω
    simp [Subsingleton.elim ω 0]
  simp only [gowersDualFunction, he, prod_empty, Fintype.expect_const]

/-- Characterisation of `nt-def-dual-function-gowers-dual-function`: in dimension `1`,
`DF(x) = E_h F(x + h) = E(F)` for every `x`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered
(6.3).
Catalogue: nt-def-dual-function-gowers-dual-function. -/
theorem gowersDualFunction_one [AddCommGroup G] [Fintype G] (F : G → ℝ) (x : G) :
    gowersDualFunction 1 F x = 𝔼 y, F y := by
  have he : (univ : Finset (Fin 1 → Fin 2)).erase 0 = {1} := by
    rw [univ_fin_one_fin_two, Finset.erase_insert (by simpa using zero_ne_one_fin_one_fin_two)]
  simp only [gowersDualFunction, he, prod_singleton]
  exact Fintype.expect_equiv ((Equiv.funUnique (Fin 1) G).trans (Equiv.addLeft x)) _ _
    fun h => by simp [gowersCube]

/-- Characterisation of `nt-def-dual-function-gowers-dual-function`: `⟨F, DF⟩ = E(F · DF)` is the
diagonal Gowers inner product `⟨(F)_ω⟩_{U^d}`, in every dimension `d`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered
(6.3).
Catalogue: nt-def-dual-function-gowers-dual-function. -/
theorem expect_mul_gowersDualFunction [AddCommGroup G] [Fintype G] (d : ℕ) (F : G → ℝ) :
    𝔼 x, F x * gowersDualFunction d F x = gowersInner d (fun _ => F) := by
  simp only [gowersDualFunction, gowersInner, Finset.mul_expect]
  refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun h _ => ?_
  rw [← Finset.mul_prod_erase univ (fun ω => F (gowersCube x h ω)) (mem_univ 0)]
  congr 1
  simp [gowersCube]

/-- Degenerate case of `nt-def-gowers-dual-norm`: on the trivial group, for `d ≥ 1`,
`‖g‖_{(U^d)^*} = |g(0)|`, since there `‖f‖_{U^d} = |f(0)|` and `⟨f, g⟩ = f(0) g(0)`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered
(6.1).
Catalogue: nt-def-gowers-dual-norm. -/
theorem gowersDualNorm_unique [AddCommGroup G] [Fintype G] [Unique G] {d : ℕ} (hd : d ≠ 0)
    (g : G → ℝ) : gowersDualNorm d g = |g default| := by
  have hnorm : ∀ f : G → ℝ, gowersNorm d f = |f default| := by
    intro f
    rw [show f = fun _ => f default from funext fun x => by rw [Subsingleton.elim x default]]
    exact gowersNorm_const hd (f default)
  have hinner : ∀ f : G → ℝ, ⟪f, g⟫ₙ_[ℝ] = f default * g default := by
    intro f
    rw [RCLike.wInner_cWeight_eq_expect, Fintype.expect_eq_sum_div_card, Fintype.sum_unique,
      Fintype.card_unique, Nat.cast_one, div_one, Real.inner_apply]
  unfold gowersDualNorm
  apply IsGreatest.csSup_eq
  refine ⟨⟨fun _ => 1, ((gowersNorm_const (G := G) hd 1).trans abs_one).le, ?_⟩, ?_⟩
  · simp only [hinner, one_mul]
  · rintro _ ⟨f, hf, rfl⟩
    simp only [Set.mem_ofPred_eq, hnorm] at hf
    simp only [hinner, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hf

/-- Degenerate case of `nt-def-gowers-dual-norm`: the zero function has dual norm `0`, for
every `d ≥ 1`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered
(6.1).
Catalogue: nt-def-gowers-dual-norm. -/
theorem gowersDualNorm_zero [AddCommGroup G] [Fintype G] {d : ℕ} (hd : d ≠ 0) :
    gowersDualNorm d (0 : G → ℝ) = 0 := by
  have hne : ({f | gowersNorm d f ≤ 1} : Set (G → ℝ)).Nonempty :=
    ⟨fun _ => 0, ((gowersNorm_const (G := G) hd 0).trans abs_zero).le.trans zero_le_one⟩
  have hfun : (fun f : G → ℝ => |⟪f, (0 : G → ℝ)⟫ₙ_[ℝ]|) = fun _ => 0 := by
    funext f
    simp
  rw [gowersDualNorm, hfun, hne.image_const, csSup_singleton]

/-- Characterisation of `nt-def-gowers-dual-norm` in its easiest instance: the constant `1` has
`(U^1)^*` norm `1`, since `⟨f, 1⟩ = E(f)` and `‖f‖_{U^1} = |E(f)|`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered
(6.1).
Catalogue: nt-def-gowers-dual-norm. -/
theorem gowersDualNorm_one_const [AddCommGroup G] [Fintype G] :
    gowersDualNorm 1 (fun _ : G => (1 : ℝ)) = 1 := by
  have hinner : ∀ f : G → ℝ, ⟪f, fun _ => (1 : ℝ)⟫ₙ_[ℝ] = 𝔼 x, f x := by
    intro f
    simp [RCLike.wInner_cWeight_eq_expect]
  unfold gowersDualNorm
  apply IsGreatest.csSup_eq
  refine ⟨⟨fun _ => 1, ((gowersNorm_const (G := G) one_ne_zero 1).trans abs_one).le, ?_⟩, ?_⟩
  · simp only [hinner, Fintype.expect_const, abs_one]
  · rintro _ ⟨f, hf, rfl⟩
    simp only [Set.mem_ofPred_eq, gowersNorm_one] at hf
    simpa only [hinner] using hf

/-- Degenerate case of `nt-def-gowers-dual-norm`, decided in the module: for `d = 1` the unit
ball of `‖·‖_{U^1}` is unbounded, and the supremum defining `‖±1‖_{(U^1)^*}` on `ℤ/2ℤ` is over an
unbounded set (`f = t · (±1)` has `‖f‖_{U^1} = 0` and `⟨f, ±1⟩ = t`), so its value is the junk `0`.
See more: Green–Tao, *The primes contain arbitrarily long arithmetic progressions*, §6, unnumbered
(6.1).
Catalogue: nt-def-gowers-dual-norm. -/
theorem gowersDualNorm_one_signZModTwo : gowersDualNorm 1 signZModTwo = 0 := by
  apply Real.sSup_of_not_bddAbove
  rintro ⟨M, hM⟩
  have hval : ⟪(fun x => (M + 1) * signZModTwo x), signZModTwo⟫ₙ_[ℝ] = M + 1 := by
    have hsq : ∀ x, (M + 1) * signZModTwo x * signZModTwo x = M + 1 := fun x => by
      by_cases hx : x = 0 <;> simp [signZModTwo, hx]
    rw [RCLike.wInner_cWeight_eq_expect]
    simp only [Real.inner_apply, hsq]
    exact Fintype.expect_const _
  have hmem : |⟪(fun x => (M + 1) * signZModTwo x), signZModTwo⟫ₙ_[ℝ]| ∈
      (fun f : ZMod 2 → ℝ => |⟪f, signZModTwo⟫ₙ_[ℝ]|) '' {f | gowersNorm 1 f ≤ 1} := by
    refine ⟨_, ?_, rfl⟩
    show gowersNorm 1 _ ≤ 1
    rw [gowersNorm_one, ← Finset.mul_expect, expect_signZModTwo, mul_zero, abs_zero]
    exact zero_le_one
  have h1 := hM hmem
  rw [hval] at h1
  have h2 := le_abs_self (M + 1)
  linarith

end GowersNormBasicSanity
