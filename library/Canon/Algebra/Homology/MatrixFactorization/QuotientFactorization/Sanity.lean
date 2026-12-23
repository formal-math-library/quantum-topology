import Canon.Algebra.Homology.MatrixFactorization.QuotientFactorization
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Tests for the quotient factorization `M/(x - y)M`

The potential `w(x) - w(y) + w₁(z)` and the quotient of `w(x) - w(y)` by `x - y` are evaluated;
the quotient factorization is characterised by the class map (surjective, with kernel `(x - y)M`,
compatible with the differentials and with the action of the power series in `z`); the arc
factorization with the maps `(w(x) - w(y))/(x - y)` and `x - y` is the example, whose quotient
has zero second differential and infinite rank over the power series in `z`.
-/

namespace Duplex.quotientFactorization

universe v u₁ u₂

open MvPowerSeries

variable {τ : Type u₁} {K : Type u₂} [CommRing K]

/-! ### The potential -/

/-- Value. For `w = Tᵏ` the potential is `xᵏ - yᵏ + w₁(z)`. -/
theorem potential_X_pow (k : ℕ) (w₁ : MvPowerSeries τ K) :
    potential (PowerSeries.X ^ k) w₁
      = X (Sum.inl 0) ^ k - X (Sum.inl 1) ^ k
        + rename (Function.Embedding.inr : τ ↪ Fin 2 ⊕ τ) w₁ := by
  rw [potential, map_pow, map_pow]
  exact congrArg₂ (fun a b => a ^ k - b ^ k + rename (Function.Embedding.inr : τ ↪ Fin 2 ⊕ τ) w₁)
    (rename_X _ ()) (rename_X _ ())

/-- Value. With `w = 0` the potential is `w₁(z)`. -/
theorem potential_zero_left (w₁ : MvPowerSeries τ K) :
    potential 0 w₁ = rename (Function.Embedding.inr : τ ↪ Fin 2 ⊕ τ) w₁ := by
  rw [potential, map_zero, map_zero, sub_zero, zero_add]

/-- Value. With `w₁ = 0` the potential is `w(x) - w(y)`, a multiple of `x - y`. -/
theorem potential_zero_right (w : PowerSeries K) :
    (potential w 0 : MvPowerSeries (Fin 2 ⊕ τ) K)
      = (X (Sum.inl 0) - X (Sum.inl 1)) * divided w := by
  rw [potential, map_zero, add_zero, sub_mul_divided]

/-- Value. The coefficient of the potential `x³ - y³ + w₁(z)` at `y³` is `-1`: the variable
`y` carries the minus sign. -/
theorem coeff_potential_X_pow_three (w₁ : MvPowerSeries τ ℚ) :
    coeff (Finsupp.single (Sum.inl 1) 3) (potential (PowerSeries.X ^ 3) w₁) = -1 := by
  classical
  rw [potential_X_pow, map_add, map_sub, X_pow_eq, X_pow_eq, coeff_monomial, coeff_monomial,
    coeff_rename_eq_zero]
  · have h : Finsupp.single (Sum.inl 1 : Fin 2 ⊕ τ) 3 ≠ Finsupp.single (Sum.inl 0) 3 := by
      intro h
      have := DFunLike.congr_fun h (Sum.inl 1)
      simp at this
    simp [h]
  · rintro ⟨x, hx⟩
    have := DFunLike.congr_fun hx (Sum.inl 1)
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at this
    simp at this

/-! ### The quotient of `w(x) - w(y)` by `x - y` -/

/-- Property. Over a domain, the quotient `divided w` is the only power series whose product
with `x - y` is `w(x) - w(y)`. -/
theorem divided_unique [IsDomain K] (w : PowerSeries K) (q : MvPowerSeries (Fin 2 ⊕ τ) K)
    (h : (X (Sum.inl 0) - X (Sum.inl 1)) * q
      = rename (fun _ : Unit => (Sum.inl 0 : Fin 2 ⊕ τ)) w
        - rename (fun _ : Unit => (Sum.inl 1 : Fin 2 ⊕ τ)) w) :
    q = divided w := by
  classical
  have hne : (X (Sum.inl 0) - X (Sum.inl 1) : MvPowerSeries (Fin 2 ⊕ τ) K) ≠ 0 := by
    intro h0
    have := congrArg (coeff (Finsupp.single (Sum.inl 0) 1)) h0
    rw [map_sub, coeff_X, coeff_X, if_pos rfl, if_neg, map_zero, sub_zero] at this
    · exact one_ne_zero this
    · intro h
      have := DFunLike.congr_fun h (Sum.inl 0)
      simp at this
  exact mul_left_cancel₀ hne (h.trans (sub_mul_divided w).symm)

/-- Value. The quotient of `x² - y²` by `x - y` is `x + y`. -/
theorem divided_X_pow_two :
    (divided (PowerSeries.X ^ 2 : PowerSeries ℚ) : MvPowerSeries (Fin 2 ⊕ τ) ℚ)
      = X (Sum.inl 0) + X (Sum.inl 1) := by
  refine (divided_unique _ _ ?_).symm
  have h := potential_X_pow (τ := τ) (K := ℚ) 2 0
  rw [potential, map_zero, add_zero, add_zero] at h
  rw [h]
  ring

/-- Value. The quotient of `x³ - y³` by `x - y` is `x² + x y + y²`. -/
theorem divided_X_pow_three :
    (divided (PowerSeries.X ^ 3 : PowerSeries ℚ) : MvPowerSeries (Fin 2 ⊕ τ) ℚ)
      = X (Sum.inl 0) ^ 2 + X (Sum.inl 0) * X (Sum.inl 1) + X (Sum.inl 1) ^ 2 := by
  refine (divided_unique _ _ ?_).symm
  have h := potential_X_pow (τ := τ) (K := ℚ) 3 0
  rw [potential, map_zero, add_zero, add_zero] at h
  rw [h]
  ring

/-- Value. The quotient of `c - c` by `x - y` is zero: constants contribute nothing. -/
theorem divided_C (c : K) : (divided (PowerSeries.C c) : MvPowerSeries (Fin 2 ⊕ τ) K) = 0 := by
  classical
  ext m
  rw [coeff_divided, map_zero]
  split_ifs
  · exact PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero _)
  · rfl

/-! ### The quotient factorization -/

section Notion

variable {w : PowerSeries K} {w₁ : MvPowerSeries τ K}
  (M : Duplex.{v} (MvPowerSeries (Fin 2 ⊕ τ) K) (potential w w₁))

/-- Property. Every element of the quotient factorization in degree `0` is the class of an
element of `M⁰`. -/
theorem quotientFactorization_X₀_mk_surjective :
    Function.Surjective (fun n : M.X₀ => (mk n : (quotientFactorization M).X₀)) :=
  mk_surjective

/-- Property. Every element of the quotient factorization in degree `1` is the class of an
element of `M¹`. -/
theorem quotientFactorization_X₁_mk_surjective :
    Function.Surjective (fun n : M.X₁ => (mk n : (quotientFactorization M).X₁)) :=
  mk_surjective

/-- Property. The classes that vanish in degree `0` are those of the multiples of `x - y`: the
quotient is by `(x - y)M⁰`, neither more nor less. -/
theorem quotientFactorization_X₀_mk_eq_zero_iff (n : M.X₀) :
    (mk n : (quotientFactorization M).X₀) = 0
      ↔ ∃ u : M.X₀, n = (X (Sum.inl 0) - X (Sum.inl 1) : MvPowerSeries (Fin 2 ⊕ τ) K) • u := by
  rw [← map_zero (mk : M.X₀ →+ quotient M.X₀)]
  refine (mk_eq_mk_iff n 0).trans ?_
  rw [sub_zero]

/-- Property. The classes that vanish in degree `1` are those of the multiples of `x - y`. -/
theorem quotientFactorization_X₁_mk_eq_zero_iff (n : M.X₁) :
    (mk n : (quotientFactorization M).X₁) = 0
      ↔ ∃ u : M.X₁, n = (X (Sum.inl 0) - X (Sum.inl 1) : MvPowerSeries (Fin 2 ⊕ τ) K) • u := by
  rw [← map_zero (mk : M.X₁ →+ quotient M.X₁)]
  refine (mk_eq_mk_iff n 0).trans ?_
  rw [sub_zero]

/-- Property. The legs `x` and `y` are joined: they act in the same way on the classes. -/
theorem quotientFactorization_mk_X_smul (n : M.X₀) :
    (mk ((X (Sum.inl 0) : MvPowerSeries (Fin 2 ⊕ τ) K) • n) : (quotientFactorization M).X₀)
      = mk ((X (Sum.inl 1) : MvPowerSeries (Fin 2 ⊕ τ) K) • n) := by
  rw [mk_eq_mk_iff]
  exact ⟨n, (sub_smul _ _ n).symm⟩

/-- Property. A power series in `z` acts on the classes through its action on `M`. -/
theorem quotientFactorization_smul_mk (p : MvPowerSeries τ K) (n : M.X₀) :
    p • (mk n : (quotientFactorization M).X₀)
      = mk (rename (Function.Embedding.inr : τ ↪ Fin 2 ⊕ τ) p • n) :=
  rfl

/-- Property. The first differential is induced by that of `M`. -/
theorem quotientFactorization_d₀_mk (n : M.X₀) :
    (quotientFactorization M).d₀ (mk n) = mk (M.d₀ n) :=
  rfl

/-- Property. The second differential is induced by that of `M`. -/
theorem quotientFactorization_d₁_mk (n : M.X₁) :
    (quotientFactorization M).d₁ (mk n) = mk (M.d₁ n) :=
  rfl

/-- Property. The potential of the quotient is `w₁(z)`: applying both differentials to a class
multiplies it by `w₁`, although on `M` they multiply by `w(x) - w(y) + w₁(z)`. -/
theorem quotientFactorization_d₁_d₀_mk (n : M.X₀) :
    (quotientFactorization M).d₁ ((quotientFactorization M).d₀ (mk n))
      = mk (rename (Function.Embedding.inr : τ ↪ Fin 2 ⊕ τ) w₁ • n) :=
  LinearMap.congr_fun (quotientFactorization M).d₁_comp_d₀ (mk n)

end Notion

/-! ### The arc -/

/-- The arc of Khovanov and Rozansky: the factorization
`K⟦x, y, z⟧ → K⟦x, y, z⟧ → K⟦x, y, z⟧` whose maps are the multiplications by
`(w(x) - w(y))/(x - y)` and by `x - y`, with potential `w(x) - w(y)`. -/
noncomputable def arc (w : PowerSeries K) :
    Duplex.{max u₁ u₂} (MvPowerSeries (Fin 2 ⊕ τ) K) (potential w 0) where
  X₀ := ModuleCat.of (MvPowerSeries (Fin 2 ⊕ τ) K) (MvPowerSeries (Fin 2 ⊕ τ) K)
  X₁ := ModuleCat.of (MvPowerSeries (Fin 2 ⊕ τ) K) (MvPowerSeries (Fin 2 ⊕ τ) K)
  d₀ := LinearMap.lsmul (MvPowerSeries (Fin 2 ⊕ τ) K) (MvPowerSeries (Fin 2 ⊕ τ) K) (divided w)
  d₁ := LinearMap.lsmul (MvPowerSeries (Fin 2 ⊕ τ) K) (MvPowerSeries (Fin 2 ⊕ τ) K)
    (X (Sum.inl 0) - X (Sum.inl 1))
  d₁_comp_d₀ := LinearMap.ext fun n => by
    show (X (Sum.inl 0) - X (Sum.inl 1)) * (divided w * n) = potential w 0 * n
    rw [potential_zero_right, mul_assoc]
  d₀_comp_d₁ := LinearMap.ext fun n => by
    show divided w * ((X (Sum.inl 0) - X (Sum.inl 1)) * n) = potential w 0 * n
    rw [potential_zero_right, mul_left_comm, mul_assoc]

/-- Example. In the quotient of the arc the second differential vanishes: it was the
multiplication by `x - y`. -/
theorem quotientFactorization_arc_d₁ (w : PowerSeries K) :
    (quotientFactorization (arc (τ := τ) w)).d₁ = 0 := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨n, rfl⟩ := quotientFactorization_X₁_mk_surjective (arc (τ := τ) w) a
  exact (quotientFactorization_X₀_mk_eq_zero_iff (arc (τ := τ) w) _).2 ⟨n, rfl⟩

/-- Example. In the quotient of the arc the first differential takes the class of `1` to the
class of `(w(x) - w(y))/(x - y)`. -/
theorem quotientFactorization_arc_d₀_mk_one (w : PowerSeries K) :
    (quotientFactorization (arc (τ := τ) w)).d₀ (mk (1 : MvPowerSeries (Fin 2 ⊕ τ) K))
      = mk (divided w : MvPowerSeries (Fin 2 ⊕ τ) K) :=
  congrArg (mk (N := (arc (τ := τ) w).X₁)) (mul_one (divided w))

/-- Property. A power series `∑ pₖ(z) xᵏ` that is a multiple of `x - y` has all its
coefficients `pₖ` equal to zero: joining `y` to `x` kills `x - y` and keeps such a series. -/
theorem eq_zero_of_sum_eq_sub_mul (s : Finset ℕ) (p : ℕ → MvPowerSeries τ K)
    (u : MvPowerSeries (Fin 2 ⊕ τ) K)
    (h : ∑ k ∈ s, rename (Function.Embedding.inr : τ ↪ Fin 2 ⊕ τ) (p k) * X (Sum.inl 0) ^ k
      = (X (Sum.inl 0) - X (Sum.inl 1)) * u) (k₀ : ℕ) (hk₀ : k₀ ∈ s) :
    p k₀ = 0 := by
  classical
  let join : Fin 2 ⊕ τ → Fin 2 ⊕ τ := Sum.elim (fun _ => Sum.inl 0) Sum.inr
  have : Filter.TendstoCofinite join := by
    rw [Filter.tendstoCofinite_iff_finite_preimage_singleton]
    intro b
    refine Set.Finite.subset
      ((Set.finite_range (Sum.inl : Fin 2 → Fin 2 ⊕ τ)).union (Set.finite_singleton b)) ?_
    rintro (i | t) hb
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr hb
  have h' := congrArg (rename join) h
  rw [map_sum, map_mul (rename join) (X (Sum.inl 0) - X (Sum.inl 1)) u, map_sub, rename_X,
    rename_X] at h'
  have hj : join (Sum.inl 0) = join (Sum.inl 1) := rfl
  rw [hj, sub_self, zero_mul] at h'
  have hterm : ∀ k, rename join
      (rename (Function.Embedding.inr : τ ↪ Fin 2 ⊕ τ) (p k) * X (Sum.inl 0) ^ k)
        = rename (Function.Embedding.inr : τ ↪ Fin 2 ⊕ τ) (p k)
          * monomial (Finsupp.single (Sum.inl 0) k) 1 := by
    intro k
    rw [map_mul, map_pow, rename_X, rename_rename, ← X_pow_eq]
    rfl
  simp only [hterm] at h'
  ext μ
  have hc := congrArg
    (coeff (Finsupp.embDomain Function.Embedding.inr μ + Finsupp.single (Sum.inl 0) k₀)) h'
  rw [map_sum, map_zero, Finset.sum_eq_single k₀] at hc
  · rw [coeff_mul_monomial, if_pos (by simp), add_tsub_cancel_right, coeff_embDomain_rename,
      mul_one] at hc
    rw [hc, map_zero]
  · intro k _ hk
    rw [coeff_mul_monomial]
    split_ifs with hle
    · rw [coeff_rename_eq_zero, zero_mul]
      rintro ⟨x, hx⟩
      have hx0 := DFunLike.congr_fun hx (Sum.inl 0)
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at hx0
      have hle0 := hle (Sum.inl 0)
      simp only [Finsupp.single_eq_same, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub,
        Pi.sub_apply] at hx0 hle0
      rw [Finsupp.embDomain_of_notMem_range _ _ _ (by simp)] at hx0 hle0
      omega
    · rfl
  · intro h
    exact absurd hk₀ h

/-- Example. In the quotient of the arc the classes of `1, x, x², …` are linearly independent
over the power series in `z`: the action of `x` is forgotten, not divided out. -/
theorem quotientFactorization_arc_linearIndependent (w : PowerSeries K) :
    LinearIndependent (MvPowerSeries τ K) fun k : ℕ =>
      (mk (X (Sum.inl 0) ^ k : MvPowerSeries (Fin 2 ⊕ τ) K) :
        (quotientFactorization (arc (τ := τ) w)).X₀) := by
  rw [linearIndependent_iff']
  intro s g h i hi
  have h1 : (mk (∑ k ∈ s, rename (Function.Embedding.inr : τ ↪ Fin 2 ⊕ τ) (g k)
        * X (Sum.inl 0) ^ k : MvPowerSeries (Fin 2 ⊕ τ) K) :
        (quotientFactorization (arc (τ := τ) w)).X₀) = 0 :=
    (map_sum (mk (N := (arc (τ := τ) w).X₀)) (fun k =>
      (rename (Function.Embedding.inr : τ ↪ Fin 2 ⊕ τ) (g k) * X (Sum.inl 0) ^ k :
        MvPowerSeries (Fin 2 ⊕ τ) K)) s).trans h
  obtain ⟨u, hu⟩ := (quotientFactorization_X₀_mk_eq_zero_iff (arc (τ := τ) w) _).1 h1
  exact eq_zero_of_sum_eq_sub_mul s g u hu i hi

/-- Example. The quotient of the arc has infinite rank over the power series in `z`: it is not
even finitely generated, although the arc has rank one. -/
theorem quotientFactorization_arc_not_finite [Nontrivial K] (w : PowerSeries K) :
    ¬ Module.Finite (MvPowerSeries τ K) (quotientFactorization (arc (τ := τ) w)).X₀ := by
  intro h
  have h' : Module.Finite (MvPowerSeries τ K) (quotient (arc (τ := τ) w).X₀) := h
  exact Module.Finite.not_linearIndependent_of_infinite _
    (quotientFactorization_arc_linearIndependent (τ := τ) w)

/-- Non-example. The variable `x` does not act by zero on the quotient of the arc: the quotient
is by `x - y`, not by `x` and `y`. -/
theorem quotientFactorization_arc_mk_X_ne_zero [Nontrivial K] (w : PowerSeries K) :
    (mk (X (Sum.inl 0) : MvPowerSeries (Fin 2 ⊕ τ) K) :
      (quotientFactorization (arc (τ := τ) w)).X₀) ≠ 0 := by
  have h := (quotientFactorization_arc_linearIndependent (τ := τ) w).ne_zero 1
  rwa [pow_one] at h

/-- Example. For `w = T²` over `ℚ` the first differential of the quotient of the arc takes the
class of `1` to twice the class of `x`, the derivative of `w` at `x`. -/
theorem quotientFactorization_arc_X_pow_two :
    (quotientFactorization (arc (τ := τ) (PowerSeries.X ^ 2 : PowerSeries ℚ))).d₀
        (mk (1 : MvPowerSeries (Fin 2 ⊕ τ) ℚ))
      = (2 : MvPowerSeries τ ℚ) • mk (X (Sum.inl 0) : MvPowerSeries (Fin 2 ⊕ τ) ℚ) := by
  refine (quotientFactorization_arc_d₀_mk_one _).trans ?_
  rw [divided_X_pow_two]
  refine (mk_eq_mk_iff (N := (arc (τ := τ) (PowerSeries.X ^ 2 : PowerSeries ℚ)).X₁) _ _).2
    ⟨(-1 : MvPowerSeries (Fin 2 ⊕ τ) ℚ), ?_⟩
  have key : (X (Sum.inl 0) + X (Sum.inl 1)
      - rename (Function.Embedding.inr : τ ↪ Fin 2 ⊕ τ) 2 * X (Sum.inl 0) :
        MvPowerSeries (Fin 2 ⊕ τ) ℚ)
      = (X (Sum.inl 0) - X (Sum.inl 1)) * -1 := by
    rw [map_ofNat]
    ring
  exact key

/-- Non-example. For `w = T²` over `ℚ` the first differential of the quotient of the arc is not
zero. -/
theorem quotientFactorization_arc_X_pow_two_d₀_ne_zero :
    (quotientFactorization (arc (τ := τ) (PowerSeries.X ^ 2 : PowerSeries ℚ))).d₀ ≠ 0 := by
  intro h
  have hli := quotientFactorization_arc_linearIndependent (τ := τ)
    (PowerSeries.X ^ 2 : PowerSeries ℚ)
  rw [linearIndependent_iff'] at hli
  have h2 : (2 : MvPowerSeries τ ℚ) ≠ 0 := by
    intro h2
    have h3 := congrArg (constantCoeff (σ := τ) (R := ℚ)) h2
    rw [map_ofNat, map_zero] at h3
    exact two_ne_zero h3
  refine h2 (hli {1} (fun _ => 2) ?_ 1 (Finset.mem_singleton_self 1))
  rw [Finset.sum_singleton, pow_one]
  exact (quotientFactorization_arc_X_pow_two (τ := τ)).symm.trans (LinearMap.congr_fun h _)

end Duplex.quotientFactorization
