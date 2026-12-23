import Canon.Algebra.Homology.MatrixFactorization.Arc
import Canon.Algebra.Homology.MatrixFactorization.Basic.Sanity
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

universe u

open CategoryTheory TensorProduct KhovanovRozansky

namespace ArcSanity

/-- `π_xy = x² + xy + y²` for `n = 2`. Catches a wrong recursion for the divided difference.
Catalogue: qt-def-the-arc-factorization-l-x-y-factorization-of-the-identity-fu. -/
theorem divDiffPow_two {A : Type*} [CommRing A] (x y : A) :
    divDiffPow x y 2 = x ^ 2 + x * y + y ^ 2 := by
  simp only [divDiffPow]; ring

/-- `π_xy` is the summand of Mathlib's `geom_sum₂_mul`: `π_xy = ∑_{i ≤ n} xⁱ y^{n-i}`.
Catalogue: qt-def-the-arc-factorization-l-x-y-factorization-of-the-identity-fu. -/
theorem divDiffPow_eq_geom_sum₂ {A : Type*} [CommRing A] (x y : A) (n : ℕ) :
    divDiffPow x y n = ∑ i ∈ Finset.range (n + 1), x ^ i * y ^ (n - i) := by
  induction n with
  | zero => simp [divDiffPow]
  | succ n ih =>
    rw [Finset.sum_range_succ', divDiffPow, ih, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (by simp)
    rw [Nat.add_sub_add_right]; ring

open Polynomial in
/-- `π_xy` is the library's own divided difference `(X^{n+1} - y^{n+1}) /ₘ (X - y)` evaluated at
`x`, on which `telescopingQuotient` and `identityFactorization` are built: for `m = 1` and
`w = X^{n+1}` the identity factorization and the arc use the same `π_xy`.
Catalogue: qt-def-the-arc-factorization-l-x-y-factorization-of-the-identity-fu. -/
theorem divDiffPow_eq_differenceQuotient {A : Type*} [CommRing A] (x y : A) (n : ℕ) :
    divDiffPow x y n = (X ^ (n + 1) : A[X]).differenceQuotient x y := by
  have hmap (f : A[X] →+* A) (a b : A[X]) (m : ℕ) :
      f (divDiffPow a b m) = divDiffPow (f a) (f b) m := by
    induction m with
    | zero => simp only [divDiffPow, map_one]
    | succ m ih => simp only [divDiffPow, map_add, map_mul, ih, map_pow]
  have hmul (m : ℕ) :
      (X - C y) * divDiffPow (X : A[X]) (C y) m = X ^ (m + 1) - C y ^ (m + 1) := by
    induction m with
    | zero => simp only [divDiffPow, mul_one, zero_add, pow_one]
    | succ m ih => simp only [divDiffPow]; linear_combination X * ih
  rw [differenceQuotient, eval_X_pow, C_pow, ← hmul n,
    mul_divByMonic_cancel_left _ (monic_X_sub_C y), ← coe_evalRingHom, hmap, coe_evalRingHom,
    eval_X, eval_C]

/-- The ring `ℚ⟦x, z⟧` of the external variables. -/
abbrev Rxz : Type := MvPowerSeries (Fin 2) ℚ

/-- The ring `ℚ⟦x, y, z⟧` of all the variables. -/
abbrev Rxyz : Type := MvPowerSeries (Fin 3) ℚ

/-- The inclusion `ℚ⟦x, z⟧ → ℚ⟦x, y, z⟧`. -/
noncomputable def inclXZ : Rxz →+* Rxyz :=
  (MvPowerSeries.rename (![0, 2] : Fin 2 → Fin 3)).toRingHom

/-- Gluing the mark `y` to `x`: `ℚ⟦x, y, z⟧ → ℚ⟦x, z⟧`, `y ↦ x`. -/
noncomputable def glueY : Rxyz →+* Rxz :=
  (MvPowerSeries.rename (![0, 0, 1] : Fin 3 → Fin 2)).toRingHom

theorem glueY_comp_inclXZ : glueY.comp inclXZ = RingHom.id Rxz := by
  refine RingHom.ext fun p => ?_
  simp only [glueY, inclXZ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPowerSeries.rename_rename, RingHom.id_apply]
  have h : ((![0, 0, 1] : Fin 3 → Fin 2) ∘ ![0, 2]) = id := by funext i; fin_cases i <;> rfl
  simp only [h, MvPowerSeries.rename_id_apply]

theorem glueY_X_one : glueY (MvPowerSeries.X 1) = MvPowerSeries.X 0 := by
  simp [glueY, MvPowerSeries.rename_X]

/-- `e_xyz = x + y + z` for `n = 2`. Catalogue:
qt-def-the-mark-adding-morphism-y-l-x-z-l-x-y-l-y-z. -/
theorem secondDivDiffPow_two {A : Type*} [CommRing A] (x y z : A) :
    secondDivDiffPow x y z 2 = x + y + z := by
  simp only [secondDivDiffPow, divDiffPow]; ring

/-- With no variables `L` is `R` in degree `0`: its odd part is zero. Catalogue:
qt-con-the-multivariable-identity-functor-factorization-l. -/
theorem identityFactorization_zero_X₁ {K : Type u} [CommRing K] (w : MvPolynomial (Fin 0) K)
    (x y : Fin 0 → K) : Subsingleton (Duplex.identityFactorization K w x y).X₁ :=
  inferInstanceAs (Subsingleton PUnit)

/-- `d²` on `L` is multiplication by `w(x) - w(y)` (the telescoping identity). Catches `yᵢ - xᵢ`
in place of `xᵢ - yᵢ`, which gives `w(y) - w(x)`. Catalogue:
qt-con-the-multivariable-identity-functor-factorization-l. -/
theorem identityFactorization_d_sq {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    {m : ℕ} (w : MvPolynomial (Fin m) K) (x y : Fin m → A) :
    (Duplex.identityFactorization K w x y).d₁ ∘ₗ (Duplex.identityFactorization K w x y).d₀ =
      (MvPolynomial.aeval x w - MvPolynomial.aeval y w) • LinearMap.id := by
  exact (Duplex.identityFactorization K w x y).d₁_comp_d₀.trans (congrArg
    (fun r : A => r • (LinearMap.id : (Duplex.identityFactorization K w x y).X₀ →ₗ[A] _))
    (MvPolynomial.sum_telescopingQuotient_mul_sub (k := K) w x y))

/-- Degenerate: a factor touching no mark (all signs `0`) has potential `0`. Catalogue:
qt-con-network-of-factorizations-built-from-a-collection-m-i-and-ar. -/
theorem boxPotential_zero (K : Type u) [CommRing K] (n : ℕ) (J : Type) [Fintype J] :
    MatrixFactorization.Network.boxPotential K n (fun _ : J => (0 : SignType)) = 0 := by
  simp [MatrixFactorization.Network.boxPotential]

/-- A factor with signs `(+1, -1)` at `(x, y)` has potential `x^{n+1} - y^{n+1}`, that of
`L^x_y`. Catches a wrong exponent or an ignored sign. Catalogue:
qt-con-network-of-factorizations-built-from-a-collection-m-i-and-ar. -/
theorem boxPotential_arc (K : Type u) [CommRing K] (n : ℕ) :
    MatrixFactorization.Network.boxPotential K n ![(1 : SignType), -1] =
      MvPowerSeries.X 0 ^ (n + 1) - MvPowerSeries.X 1 ^ (n + 1) := by
  simp [MatrixFactorization.Network.boxPotential, Fin.sum_univ_two, sub_eq_add_neg]

/-- Two arcs `L^x_y`, `L^y_x` closing up into a circle are glued. Catalogue:
qt-con-network-of-factorizations-built-from-a-collection-m-i-and-ar. -/
theorem isGlued_circle :
    MatrixFactorization.Network.IsGlued ![![(1 : SignType), -1], ![-1, 1]] := by
  intro j; right; fin_cases j <;> simp [Fin.sum_univ_two]

/-- Non-instance: two arcs both ending at the same mark (same orientation) are not glued.
Catches dropping the opposite-orientation condition. Catalogue:
qt-con-network-of-factorizations-built-from-a-collection-m-i-and-ar. -/
theorem not_isGlued_same :
    ¬ MatrixFactorization.Network.IsGlued (fun (_ : Fin 2) (_ : Unit) => (1 : SignType)) := by
  intro h; rcases h () with h | ⟨-, h⟩ <;> simp at h

/-- The orientation signs of the circle of two arcs `L^x_y L^y_x`: factor `0` runs from `y` to
`x`, factor `1` from `x` back to `y`. Catalogue:
qt-con-network-of-factorizations-built-from-a-collection-m-i-and-ar. -/
def circleSign : Fin 2 → Fin 2 → SignType := ![![1, -1], ![-1, 1]]

/-- The potential of the arc `L^a_b` between two marks of a network, rewritten as the signed
sum `x_a^{n+1} - x_b^{n+1}` the network asks of a factor with signs `+1` at `a`, `-1` at `b`.
Catalogue: qt-con-network-of-factorizations-built-from-a-collection-m-i-and-ar. -/
theorem arc_boxPotential (K : Type) [CommRing K] (n : ℕ) (a b : Fin 2) (s : Fin 2 → SignType)
    (hs : ∀ j, s j = if j = a then 1 else if j = b then -1 else 0) (hab : a ≠ b) :
    MvPowerSeries.X a ^ (n + 1) - MvPowerSeries.X b ^ (n + 1) =
      MatrixFactorization.Network.boxPotential K n s := by
  fin_cases a <;> fin_cases b <;> simp_all [MatrixFactorization.Network.boxPotential,
    Fin.sum_univ_two, sub_eq_add_neg, add_comm]

/-- The factors of a network are torsion-free: in every network over `ℚ`, a variable `xⱼ` kills
no nonzero element of a factor's `M⁰`. Catches factors that are bare duplexes (the module
`ℚ⟦x⟧/(x)` with zero differentials is a duplex of potential `x^{n+1}`, killed by `x`).
Catalogue: qt-con-network-of-factorizations-built-from-a-collection-m-i-and-ar. -/
theorem network_X_smul_eq_zero_iff :
    ∀ (n : ℕ) (N : MatrixFactorization.Network.{0, 0} ℚ n) (i : N.I) (j : N.J)
      (m : (N.M i).obj.X₀), (MvPowerSeries.X j : MvPowerSeries N.J ℚ) • m = 0 ↔ m = 0 := by
  intro n N i j m
  have := (N.M i).property.1
  have hreg : IsRegular (MvPowerSeries.X j : MvPowerSeries N.J ℚ) :=
    (Commute.isRegular_iff fun b => Commute.all _ b).2 fun a b hab => by
      ext d
      have h := congrArg (MvPowerSeries.coeff (Finsupp.single j 1 + d)) hab
      simpa only [MvPowerSeries.X_def, MvPowerSeries.coeff_add_monomial_mul, one_mul] using h
  refine ⟨fun h => hreg.isSMulRegular (M := (N.M i).obj.X₀) ?_, fun h => by rw [h, smul_zero]⟩
  show MvPowerSeries.X j • m = MvPowerSeries.X j • 0
  rw [h, smul_zero]

/-- The kernel binder of `τ₁`, `τ₂` holds at the gluing `ev₀ : ℤ[x] → ℤ` with marks `x`, `0`, and
fails with marks `x, x`, which meet every other binder (`ev₀ x = ev₀ x`): the kernel `(x)` of `ev₀`
is larger than `(x - x) = (0)`. Catalogue: qt-def-the-mark-removal-morphism-1-l-x-y-m-z-y-m-z-x. -/
theorem ker_evalZero_binder :
    RingHom.ker (Polynomial.evalRingHom (0 : ℤ)) = Ideal.span {(Polynomial.X : Polynomial ℤ) - 0} ∧
      RingHom.ker (Polynomial.evalRingHom (0 : ℤ)) ≠
        Ideal.span {(Polynomial.X : Polynomial ℤ) - Polynomial.X} := by
  refine ⟨Ideal.ext fun p => ?_, fun h => (Polynomial.X_ne_zero (R := ℤ)) ?_⟩
  · rw [RingHom.mem_ker, sub_zero, Ideal.mem_span_singleton, Polynomial.X_dvd_iff,
      Polynomial.coe_evalRingHom, Polynomial.coeff_zero_eq_eval_zero]
  have hX : (Polynomial.X : Polynomial ℤ) ∈ RingHom.ker (Polynomial.evalRingHom (0 : ℤ)) := by
    rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, Polynomial.eval_X]
  rw [h, sub_self, Ideal.span_singleton_eq_bot.2 rfl, Ideal.mem_bot] at hX
  exact hX

end ArcSanity
