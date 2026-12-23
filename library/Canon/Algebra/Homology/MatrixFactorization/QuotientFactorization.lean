import Canon.Algebra.Homology.MatrixFactorization.Duplex
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The quotient factorization `M/(x - y)M`

Let `M` be a factorization over the ring of power series in two variables `x`, `y` and a family of
variables `z`, with potential `w(x) - w(y) + w₁(z)`. Khovanov and Rozansky join the two legs `x`
and `y` of `M`: the quotient `M/(x - y)M`, with the induced differential, is a module over the
power series in `x` and `z`; forgetting the action of `x` they treat it as a factorization over
the power series in `z` alone, with potential `w₁(z)`. That the potential of the quotient is
`w₁(z)` rests on the divisibility of `w(x) - w(y)` by `x - y`, which is proved here with the
quotient written out.

## Main definitions

* `Duplex.quotientFactorization.potential`: the potential `w(x) - w(y) + w₁(z)`.
* `Duplex.quotientFactorization.divided`: the quotient of `w(x) - w(y)` by `x - y`.
* `Duplex.quotientFactorization.quotient`, `Duplex.quotientFactorization.mk`,
  `Duplex.quotientFactorization.map`: the quotient of a module by its multiples of `x - y` as a
  module over the power series in `z`, the class of an element and the map induced by a linear
  map.
* `Duplex.quotientFactorization`: the quotient factorization.
-/

universe v u₁ u₂

open MvPowerSeries

namespace Duplex

variable {τ : Type u₁} {K : Type u₂} [CommRing K]

/-- The potential `w(x) - w(y) + w₁(z)` in the ring of power series in the variables
`x = X (Sum.inl 0)`, `y = X (Sum.inl 1)` and `z_t = X (Sum.inr t)`, for a power series `w` in one
variable and a power series `w₁` in the variables `z`. -/
noncomputable def quotientFactorization.potential (w : PowerSeries K) (w₁ : MvPowerSeries τ K) :
    MvPowerSeries (Fin 2 ⊕ τ) K :=
  rename (fun _ : Unit => (Sum.inl 0 : Fin 2 ⊕ τ)) w
    - rename (fun _ : Unit => (Sum.inl 1 : Fin 2 ⊕ τ)) w
    + rename (Function.Embedding.inr : τ ↪ Fin 2 ⊕ τ) w₁

open Classical in
/-- The coefficients of a power series `w` in one variable, written in the variable `X s`: the
coefficient of `w` at the exponent of `X s` on the monomials that are powers of `X s`, zero on
the other monomials. -/
theorem quotientFactorization.coeff_rename_const (s : Fin 2 ⊕ τ) (w : PowerSeries K)
    (m : Fin 2 ⊕ τ →₀ ℕ) :
    coeff m (rename (fun _ : Unit => s) w)
      = if ∀ u, u ≠ s → m u = 0 then PowerSeries.coeff (m s) w else 0 := by
  by_cases h : ∀ u, u ≠ s → m u = 0
  · rw [if_pos h]
    have hm : m = Finsupp.single s (m s) := by
      ext u
      by_cases hu : u = s
      · rw [hu, Finsupp.single_eq_same]
      · rw [h u hu, Finsupp.single_apply, if_neg (Ne.symm hu)]
    have key := coeff_embDomain_rename
      (⟨fun _ : Unit => s, fun _ _ _ => Subsingleton.elim _ _⟩ : Unit ↪ Fin 2 ⊕ τ) w
      (Finsupp.single () (m s))
    rw [Finsupp.embDomain_single] at key
    conv_lhs => rw [hm]
    exact key
  · rw [if_neg h]
    apply coeff_rename_eq_zero
    rintro ⟨x, hx⟩
    apply h
    intro u hu
    have hx' : x = Finsupp.single () (x ()) := by
      ext
      simp
    rw [← hx, hx', Finsupp.mapDomain_single, Finsupp.single_apply, if_neg (Ne.symm hu)]

open Classical in
/-- The quotient of `w(x) - w(y)` by `x - y`: for `w = ∑ cₖ Tᵏ` the power series
`∑ cᵢ₊ⱼ₊₁ xⁱ yʲ`, in which the variables `z` do not occur. -/
noncomputable def quotientFactorization.divided (w : PowerSeries K) :
    MvPowerSeries (Fin 2 ⊕ τ) K :=
  fun m => if ∀ t, m (Sum.inr t) = 0 then
    PowerSeries.coeff (m (Sum.inl 0) + m (Sum.inl 1) + 1) w else 0

open Classical in
/-- The coefficients of the quotient of `w(x) - w(y)` by `x - y`. -/
theorem quotientFactorization.coeff_divided (w : PowerSeries K) (m : Fin 2 ⊕ τ →₀ ℕ) :
    coeff m (quotientFactorization.divided w : MvPowerSeries (Fin 2 ⊕ τ) K)
      = if ∀ t, m (Sum.inr t) = 0 then
        PowerSeries.coeff (m (Sum.inl 0) + m (Sum.inl 1) + 1) w else 0 :=
  rfl

/-- The difference `w(x) - w(y)` is divisible by `x - y`, with the quotient
`quotientFactorization.divided w`. -/
theorem quotientFactorization.sub_mul_divided (w : PowerSeries K) :
    (X (Sum.inl 0) - X (Sum.inl 1))
        * (quotientFactorization.divided w : MvPowerSeries (Fin 2 ⊕ τ) K)
      = rename (fun _ : Unit => (Sum.inl 0 : Fin 2 ⊕ τ)) w
        - rename (fun _ : Unit => (Sum.inl 1 : Fin 2 ⊕ τ)) w := by
  classical
  ext m
  rw [sub_mul, map_sub, map_sub, X_def, X_def, coeff_monomial_mul, coeff_monomial_mul,
    quotientFactorization.coeff_rename_const, quotientFactorization.coeff_rename_const, one_mul,
    one_mul, quotientFactorization.coeff_divided, quotientFactorization.coeff_divided]
  have h0 : (Finsupp.single (Sum.inl 0 : Fin 2 ⊕ τ) 1 ≤ m) ↔ 1 ≤ m (Sum.inl 0) := by
    simp
  have h1 : (Finsupp.single (Sum.inl 1 : Fin 2 ⊕ τ) 1 ≤ m) ↔ 1 ≤ m (Sum.inl 1) := by
    simp
  have hx : (∀ u : Fin 2 ⊕ τ, u ≠ Sum.inl 0 → m u = 0)
      ↔ m (Sum.inl 1) = 0 ∧ ∀ t, m (Sum.inr t) = 0 := by
    simp [Sum.forall, Fin.forall_fin_two]
  have hy : (∀ u : Fin 2 ⊕ τ, u ≠ Sum.inl 1 → m u = 0)
      ↔ m (Sum.inl 0) = 0 ∧ ∀ t, m (Sum.inr t) = 0 := by
    simp [Sum.forall, Fin.forall_fin_two]
  have a00 : (m - Finsupp.single (Sum.inl 0) 1 : Fin 2 ⊕ τ →₀ ℕ) (Sum.inl 0)
      = m (Sum.inl 0) - 1 := by
    simp
  have a01 : (m - Finsupp.single (Sum.inl 0) 1 : Fin 2 ⊕ τ →₀ ℕ) (Sum.inl 1) = m (Sum.inl 1) := by
    simp
  have a0z : ∀ t, (m - Finsupp.single (Sum.inl 0) 1 : Fin 2 ⊕ τ →₀ ℕ) (Sum.inr t)
      = m (Sum.inr t) := by
    simp
  have a10 : (m - Finsupp.single (Sum.inl 1) 1 : Fin 2 ⊕ τ →₀ ℕ) (Sum.inl 0) = m (Sum.inl 0) := by
    simp
  have a11 : (m - Finsupp.single (Sum.inl 1) 1 : Fin 2 ⊕ τ →₀ ℕ) (Sum.inl 1)
      = m (Sum.inl 1) - 1 := by
    simp
  have a1z : ∀ t, (m - Finsupp.single (Sum.inl 1) 1 : Fin 2 ⊕ τ →₀ ℕ) (Sum.inr t)
      = m (Sum.inr t) := by
    simp
  simp only [h0, h1, hx, hy, a00, a01, a0z, a10, a11, a1z]
  by_cases hz : ∀ t, m (Sum.inr t) = 0
  · simp only [hz]
    rcases Nat.eq_zero_or_pos (m (Sum.inl 0)) with e0 | e0 <;>
      rcases Nat.eq_zero_or_pos (m (Sum.inl 1)) with e1 | e1
    · simp [e0, e1]
    · have h1' : ¬ m (Sum.inl 1) = 0 := by omega
      have h1'' : 1 ≤ m (Sum.inl 1) := e1
      simp [e0, h1', h1'']
    · have h0' : ¬ m (Sum.inl 0) = 0 := by omega
      have h0'' : 1 ≤ m (Sum.inl 0) := e0
      have e : m (Sum.inl 0) - 1 + 0 + 1 = m (Sum.inl 0) := by omega
      simp [e1, h0', h0'', e]
    · have h0' : ¬ m (Sum.inl 0) = 0 := by omega
      have h1' : ¬ m (Sum.inl 1) = 0 := by omega
      have h0'' : 1 ≤ m (Sum.inl 0) := e0
      have h1'' : 1 ≤ m (Sum.inl 1) := e1
      have e : m (Sum.inl 0) - 1 + m (Sum.inl 1) + 1
          = m (Sum.inl 0) + (m (Sum.inl 1) - 1) + 1 := by
        omega
      simp [h0', h1', h0'', h1'', e]
  · simp [hz]

section Quotient

variable (N : ModuleCat.{v} (MvPowerSeries (Fin 2 ⊕ τ) K))

/-- The submodule `(x - y) N` of a module `N` over the power series in `x`, `y` and `z`: the
image of the multiplication by `x - y`. -/
noncomputable def quotientFactorization.multiples :
    Submodule (MvPowerSeries (Fin 2 ⊕ τ) K) N :=
  LinearMap.range
    (LinearMap.lsmul (MvPowerSeries (Fin 2 ⊕ τ) K) N (X (Sum.inl 0) - X (Sum.inl 1)))

/-- The quotient `N/(x - y)N` of a module `N` over the power series in `x`, `y` and `z`, as a
module over the power series in `z` alone: a power series in `z` acts as the same power series
among those in `x`, `y` and `z`. -/
noncomputable def quotientFactorization.quotient : ModuleCat.{v} (MvPowerSeries τ K) :=
  (ModuleCat.restrictScalars (rename (Function.Embedding.inr : τ ↪ Fin 2 ⊕ τ)).toRingHom).obj
    (ModuleCat.of (MvPowerSeries (Fin 2 ⊕ τ) K) (N ⧸ quotientFactorization.multiples N))

variable {N}

/-- The class of an element of `N` in the quotient `N/(x - y)N`, as an additive map. -/
noncomputable def quotientFactorization.mk : N →+ quotientFactorization.quotient N where
  toFun n := (Submodule.Quotient.mk n : N ⧸ quotientFactorization.multiples N)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A power series in `z` acts on a class through its action on `N`. -/
theorem quotientFactorization.smul_mk (p : MvPowerSeries τ K) (n : N) :
    p • quotientFactorization.mk n
      = quotientFactorization.mk (rename (Function.Embedding.inr : τ ↪ Fin 2 ⊕ τ) p • n) :=
  rfl

/-- Every element of the quotient `N/(x - y)N` is the class of an element of `N`. -/
theorem quotientFactorization.mk_surjective :
    Function.Surjective (quotientFactorization.mk : N → quotientFactorization.quotient N) :=
  Submodule.Quotient.mk_surjective _

/-- Two elements of `N` have the same class in `N/(x - y)N` exactly when their difference is a
multiple of `x - y`. -/
theorem quotientFactorization.mk_eq_mk_iff (n n' : N) :
    quotientFactorization.mk n = quotientFactorization.mk n'
      ↔ ∃ u : N, n - n' = (X (Sum.inl 0) - X (Sum.inl 1) : MvPowerSeries (Fin 2 ⊕ τ) K) • u := by
  refine (Submodule.Quotient.eq _).trans ?_
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, hu.symm⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, hu.symm⟩

variable {N' : ModuleCat.{v} (MvPowerSeries (Fin 2 ⊕ τ) K)}

/-- The map `N/(x - y)N → N'/(x - y)N'` induced by a linear map `N → N'`, linear over the power
series in `x`, `y` and `z`. -/
noncomputable def quotientFactorization.induced (f : N →ₗ[MvPowerSeries (Fin 2 ⊕ τ) K] N') :
    (N ⧸ quotientFactorization.multiples N) →ₗ[MvPowerSeries (Fin 2 ⊕ τ) K]
      (N' ⧸ quotientFactorization.multiples N') :=
  (quotientFactorization.multiples N).mapQ (quotientFactorization.multiples N') f (by
    rintro _ ⟨u, rfl⟩
    exact ⟨f u, (map_smul f _ u).symm⟩)

/-- The map `N/(x - y)N → N'/(x - y)N'` induced by a linear map `N → N'`, as a linear map over
the power series in `z`. -/
noncomputable def quotientFactorization.map (f : N →ₗ[MvPowerSeries (Fin 2 ⊕ τ) K] N') :
    quotientFactorization.quotient N →ₗ[MvPowerSeries τ K] quotientFactorization.quotient N' where
  toFun x := (quotientFactorization.induced f (show N ⧸ quotientFactorization.multiples N from x) :
    N' ⧸ quotientFactorization.multiples N')
  map_add' x y := map_add (quotientFactorization.induced f)
    (show N ⧸ quotientFactorization.multiples N from x) y
  map_smul' p x := map_smul (quotientFactorization.induced f)
    (rename (Function.Embedding.inr : τ ↪ Fin 2 ⊕ τ) p)
    (show N ⧸ quotientFactorization.multiples N from x)

/-- The induced map takes the class of `n` to the class of the image of `n`. -/
theorem quotientFactorization.map_mk (f : N →ₗ[MvPowerSeries (Fin 2 ⊕ τ) K] N') (n : N) :
    quotientFactorization.map f (quotientFactorization.mk n) = quotientFactorization.mk (f n) :=
  rfl

/-- If `g f` is the multiplication by `w(x) - w(y) + w₁(z)`, the composite of the induced maps
is the multiplication by `w₁`. -/
theorem quotientFactorization.map_comp_map {w : PowerSeries K} {w₁ : MvPowerSeries τ K}
    {f : N →ₗ[MvPowerSeries (Fin 2 ⊕ τ) K] N'} {g : N' →ₗ[MvPowerSeries (Fin 2 ⊕ τ) K] N}
    (h : g ∘ₗ f = quotientFactorization.potential w w₁ • LinearMap.id) :
    quotientFactorization.map g ∘ₗ quotientFactorization.map f = w₁ • LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨n, rfl⟩ := quotientFactorization.mk_surjective x
  have hn : g (f n) = quotientFactorization.potential w w₁ • n := LinearMap.congr_fun h n
  show quotientFactorization.map g (quotientFactorization.map f (quotientFactorization.mk n))
    = w₁ • quotientFactorization.mk n
  rw [quotientFactorization.map_mk, quotientFactorization.map_mk, quotientFactorization.smul_mk,
    hn, quotientFactorization.mk_eq_mk_iff]
  refine ⟨(quotientFactorization.divided w : MvPowerSeries (Fin 2 ⊕ τ) K) • n, ?_⟩
  rw [← sub_smul, smul_smul, quotientFactorization.sub_mul_divided,
    quotientFactorization.potential, add_sub_cancel_right]

end Quotient

/-- The quotient factorization `M/(x - y)M` of Khovanov and Rozansky. Let `M` be a factorization
over the ring of power series in `x`, `y` and a family of variables `z`, with potential
`w(x) - w(y) + w₁(z)`. Its quotient factorization consists of the quotients `M⁰/(x - y)M⁰` and
`M¹/(x - y)M¹` with the maps induced by the differentials of `M`, viewed as modules over the
power series in `z` alone; it is a factorization with potential `w₁(z)`.

See more: khovanov-rozansky-matrix-factorizations-i p.32
See more: khovanov-rozansky-matrix-factorizations-i p.32
Convention: the variables are `x = X (Sum.inl 0)`, `y = X (Sum.inl 1)` and `z_t = X (Sum.inr t)`; the coefficients lie in any commutative ring `K`, where the source has `ℚ`. -/
noncomputable def quotientFactorization {w : PowerSeries K} {w₁ : MvPowerSeries τ K}
    (M : Duplex.{v} (MvPowerSeries (Fin 2 ⊕ τ) K) (quotientFactorization.potential w w₁)) :
    Duplex.{v} (MvPowerSeries τ K) w₁ where
  X₀ := quotientFactorization.quotient M.X₀
  X₁ := quotientFactorization.quotient M.X₁
  d₀ := quotientFactorization.map M.d₀
  d₁ := quotientFactorization.map M.d₁
  d₁_comp_d₀ := quotientFactorization.map_comp_map M.d₁_comp_d₀
  d₀_comp_d₁ := quotientFactorization.map_comp_map M.d₀_comp_d₁

end Duplex
