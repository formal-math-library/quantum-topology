/-
Rational functions regular at zero and lattices spanned by monomials.
-/
import Canon.Crystal.Lattice
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# The ring `A₀` and monomial lattices

Working rules for the ring `A₀ = Crystal.regularAtZero` of rational functions regular at
`q = 0`, and for the `A₀`-modules spanned by the monomials in a family of operators applied to a
vector, with the classes of these monomials modulo `q`.
-/

section

/-!
## Rational functions regular at zero

Working rules for the ring `A₀ = Crystal.regularAtZero` of rational functions in `q` without a
pole at `q = 0`: polynomials and quotients of polynomials with nonvanishing denominator at `0`
belong to it, `q⁻¹` does not, every element is a rational number plus a multiple of `q`, and a
rational number that is a multiple of `q` in `A₀` is zero.
-/

namespace Crystal

open Polynomial

/-- A quotient of polynomials whose denominator does not vanish at `0` is regular at `0`. -/
theorem div_mem_regularAtZero (p : ℚ[X]) {r : ℚ[X]} (hr : r.eval 0 ≠ 0) :
    algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) r ∈ regularAtZero := by
  intro h
  obtain ⟨c, hc⟩ := RatFunc.denom_div_dvd p r
  exact hr (by rw [hc, eval_mul, h, zero_mul])

/-- Polynomials are regular at `0`. -/
theorem algebraMap_polynomial_mem_regularAtZero (p : ℚ[X]) :
    algebraMap ℚ[X] (RatFunc ℚ) p ∈ regularAtZero := by
  have h := div_mem_regularAtZero p (r := 1) (by simp)
  rwa [map_one, div_one] at h

/-- `q` is regular at `0`. -/
theorem X_mem_regularAtZero : (RatFunc.X : RatFunc ℚ) ∈ regularAtZero := by
  rw [← RatFunc.algebraMap_X]
  exact algebraMap_polynomial_mem_regularAtZero X

/-- Every element of `A₀` is a quotient of polynomials with denominator nonvanishing at `0`. -/
theorem exists_div_of_mem_regularAtZero {x : RatFunc ℚ} (hx : x ∈ regularAtZero) :
    ∃ p r : ℚ[X], r.eval 0 ≠ 0 ∧
      x = algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) r :=
  ⟨x.num, x.denom, hx, (RatFunc.num_div_denom x).symm⟩

/-- A polynomial multiple of `q` in `A₀`: if `x = q y` with `y` regular at `0` and `x = p / r`
with `r (0) ≠ 0`, then `p (0) = 0`. -/
theorem eval_zero_eq_zero_of_div_eq_X_mul {p r : ℚ[X]} (hr : r.eval 0 ≠ 0) {y : RatFunc ℚ}
    (hy : y ∈ regularAtZero)
    (h : algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) r = RatFunc.X * y) :
    p.eval 0 = 0 := by
  have hr0 : r ≠ 0 := fun h0 => hr (by rw [h0, eval_zero])
  have hr' : algebraMap ℚ[X] (RatFunc ℚ) r ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)]
  have hd' : algebraMap ℚ[X] (RatFunc ℚ) y.denom ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)]
    exact RatFunc.denom_ne_zero y
  have e : p * y.denom = X * y.num * r := by
    apply RatFunc.algebraMap_injective ℚ
    rw [map_mul, map_mul, map_mul, RatFunc.algebraMap_X]
    have h1 : algebraMap ℚ[X] (RatFunc ℚ) p =
        RatFunc.X * y * algebraMap ℚ[X] (RatFunc ℚ) r := by
      rw [← h, div_mul_cancel₀ _ hr']
    have h2 : y * algebraMap ℚ[X] (RatFunc ℚ) y.denom = algebraMap ℚ[X] (RatFunc ℚ) y.num := by
      have h3 := RatFunc.num_div_denom y
      rw [div_eq_iff hd'] at h3
      exact h3.symm
    rw [h1, ← h2]
    ring
  have e0 := congrArg (eval 0) e
  rw [eval_mul, eval_mul, eval_mul, eval_X, zero_mul, zero_mul] at e0
  rcases mul_eq_zero.mp e0 with h0 | h0
  · exact h0
  · exact absurd h0 hy

/-- `q⁻¹` is not regular at `0`. -/
theorem inv_X_not_mem_regularAtZero : (RatFunc.X : RatFunc ℚ)⁻¹ ∉ regularAtZero := by
  intro h
  have h1 : algebraMap ℚ[X] (RatFunc ℚ) 1 / algebraMap ℚ[X] (RatFunc ℚ) 1 =
      RatFunc.X * (RatFunc.X : RatFunc ℚ)⁻¹ := by
    rw [map_one, div_one, mul_inv_cancel₀ RatFunc.X_ne_zero]
  have h2 := eval_zero_eq_zero_of_div_eq_X_mul (p := 1) (r := 1) (by simp) h h1
  simp at h2

/-- `q^d + q^(-d)` is not regular at `0` for `d > 0`. -/
theorem X_pow_add_inv_not_mem_regularAtZero {d : ℕ} (hd : 0 < d) :
    (RatFunc.X : RatFunc ℚ) ^ d + ((RatFunc.X : RatFunc ℚ) ^ d)⁻¹ ∉ regularAtZero := by
  intro h
  have h1 : ((RatFunc.X : RatFunc ℚ) ^ d)⁻¹ ∈ regularAtZero := by
    have h2 := sub_mem h (pow_mem X_mem_regularAtZero d)
    rwa [add_sub_cancel_left] at h2
  have h3 : (RatFunc.X : RatFunc ℚ) ^ (d - 1) * ((RatFunc.X : RatFunc ℚ) ^ d)⁻¹ = RatFunc.X⁻¹ := by
    have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero k hX),
      one_mul]
  exact inv_X_not_mem_regularAtZero (h3 ▸ mul_mem (pow_mem X_mem_regularAtZero (d - 1)) h1)

/-- A rational number that is `q` times an element of `A₀` is zero. -/
theorem rat_eq_zero_of_eq_X_mul {c : ℚ} {y : RatFunc ℚ} (hy : y ∈ regularAtZero)
    (h : algebraMap ℚ (RatFunc ℚ) c = RatFunc.X * y) : c = 0 := by
  have h1 : algebraMap ℚ[X] (RatFunc ℚ) (C c) / algebraMap ℚ[X] (RatFunc ℚ) 1 =
      RatFunc.X * y := by
    rw [map_one, div_one, ← h, C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
  have h2 := eval_zero_eq_zero_of_div_eq_X_mul (p := C c) (r := 1) (by simp) hy h1
  simpa using h2

/-- The residue at `q = 0`: every element of `A₀` is a rational number plus `q` times an element
of `A₀`. -/
theorem exists_rat_add_X_mul {x : RatFunc ℚ} (hx : x ∈ regularAtZero) :
    ∃ (c : ℚ) (y : RatFunc ℚ), y ∈ regularAtZero ∧
      x = algebraMap ℚ (RatFunc ℚ) c + RatFunc.X * y := by
  obtain ⟨p, r, hr, rfl⟩ := exists_div_of_mem_regularAtZero hx
  have hr0 : r ≠ 0 := fun h0 => hr (by rw [h0, eval_zero])
  have hr' : algebraMap ℚ[X] (RatFunc ℚ) r ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)]
  have hroot : (p - C (p.eval 0 / r.eval 0) * r).IsRoot 0 := by
    rw [IsRoot, eval_sub, eval_mul, eval_C, div_mul_cancel₀ _ hr, sub_self]
  obtain ⟨s, hs⟩ := dvd_iff_isRoot.mpr hroot
  rw [C_0, sub_zero] at hs
  refine ⟨p.eval 0 / r.eval 0,
    algebraMap ℚ[X] (RatFunc ℚ) s / algebraMap ℚ[X] (RatFunc ℚ) r, div_mem_regularAtZero s hr, ?_⟩
  have h1 : algebraMap ℚ[X] (RatFunc ℚ) p =
      algebraMap ℚ (RatFunc ℚ) (p.eval 0 / r.eval 0) * algebraMap ℚ[X] (RatFunc ℚ) r +
        RatFunc.X * algebraMap ℚ[X] (RatFunc ℚ) s := by
    have h2 : p = C (p.eval 0 / r.eval 0) * r + X * s := by
      rw [← hs]
      ring
    conv_lhs => rw [h2]
    rw [map_add, map_mul, map_mul, RatFunc.algebraMap_X, C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply]
  rw [h1, add_div, mul_div_cancel_right₀ _ hr', mul_div_assoc]

end Crystal


end

section

/-!
## Monomial lattices

The `A₀`-module `Crystal.monomialSpan f v₀` spanned by the monomials
`f i₁ (f i₂ (⋯ (f iᵣ v₀)))` and the set `Crystal.monomialResidues f v₀` of their nonzero
classes modulo `q`, two auxiliary constructions for the lemmas on crystal lattices: the lattice
is stable under the operators `f i`, a linear operator that preserves a lattice `L` preserves
`q L`, and the classes of the monomials span the quotient of the lattice by `q` times itself
over `ℚ`.
-/

namespace Crystal

open scoped Pointwise

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- The `A₀`-submodule of `V` spanned by all monomials `f i₁ (f i₂ (⋯ (f iᵣ v₀)))`, `r ≥ 0`,
in a family of linear operators `f i` applied to a vector `v₀`.  The lattices `L(∞)` and `L(λ)`
are of this form, for Kashiwara's operators `f̃ i` applied to `1` and to the highest weight
vector. -/
noncomputable def monomialSpan {ι : Type*} (f : ι → Module.End (RatFunc ℚ) V) (v₀ : V) :
    Submodule regularAtZero V :=
  Submodule.span regularAtZero (Set.range fun l : List ι => (l.map f).prod v₀)

/-- The set of nonzero classes, modulo `q` times `Crystal.monomialSpan f v₀`, of the monomials
`f i₁ (f i₂ (⋯ (f iᵣ v₀)))`, `r ≥ 0`.  The sets `B(∞)` and `B(λ)` are of this form. -/
def monomialResidues {ι : Type*} (f : ι → Module.End (RatFunc ℚ) V) (v₀ : V) :
    Set (V ⧸ (RatFunc.X : RatFunc ℚ) • monomialSpan f v₀) :=
  {b | b ≠ 0 ∧ ∃ l : List ι, b = Submodule.Quotient.mk ((l.map f).prod v₀)}

section

variable {ι : Type*} (f : ι → Module.End (RatFunc ℚ) V) (v₀ : V)

/-- The monomials lie in the lattice that they span. -/
theorem monomial_mem_monomialSpan (l : List ι) : (l.map f).prod v₀ ∈ monomialSpan f v₀ :=
  Submodule.subset_span ⟨l, rfl⟩

/-- The starting vector lies in the monomial lattice. -/
theorem mem_monomialSpan_self : v₀ ∈ monomialSpan f v₀ := by
  have h := monomial_mem_monomialSpan f v₀ []
  rwa [List.map_nil, List.prod_nil, Module.End.one_apply] at h

/-- The monomial lattice is stable under the operators `f i`. -/
theorem apply_mem_monomialSpan (i : ι) {x : V} (hx : x ∈ monomialSpan f v₀) :
    f i x ∈ monomialSpan f v₀ := by
  refine Submodule.span_induction (p := fun x _ => f i x ∈ monomialSpan f v₀) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨l, rfl⟩
    have h := monomial_mem_monomialSpan f v₀ (i :: l)
    rwa [List.map_cons, List.prod_cons, Module.End.mul_apply] at h
  · rw [map_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hb

/-- Every member of the set of monomial classes is the class of an element of the lattice. -/
theorem exists_mem_of_mem_monomialResidues
    {b : V ⧸ (RatFunc.X : RatFunc ℚ) • monomialSpan f v₀} (hb : b ∈ monomialResidues f v₀) :
    ∃ x ∈ monomialSpan f v₀, Submodule.Quotient.mk x = b := by
  obtain ⟨-, l, rfl⟩ := hb
  exact ⟨_, monomial_mem_monomialSpan f v₀ l, rfl⟩

/-- The zero class is not a member of the set of monomial classes. -/
theorem zero_not_mem_monomialResidues :
    (0 : V ⧸ (RatFunc.X : RatFunc ℚ) • monomialSpan f v₀) ∉ monomialResidues f v₀ :=
  fun h => h.1 rfl

/-- The class of a monomial is zero or a member of the set of monomial classes. -/
theorem mk_monomial_mem_monomialResidues_or (l : List ι) :
    (Submodule.Quotient.mk ((l.map f).prod v₀) :
        V ⧸ (RatFunc.X : RatFunc ℚ) • monomialSpan f v₀) ∈ monomialResidues f v₀ ∨
      (Submodule.Quotient.mk ((l.map f).prod v₀) :
        V ⧸ (RatFunc.X : RatFunc ℚ) • monomialSpan f v₀) = 0 := by
  by_cases h : (Submodule.Quotient.mk ((l.map f).prod v₀) :
      V ⧸ (RatFunc.X : RatFunc ℚ) • monomialSpan f v₀) = 0
  · exact Or.inr h
  · exact Or.inl ⟨h, l, rfl⟩

end

/-- A linear operator that preserves an `A₀`-lattice `L` preserves `q L`. -/
theorem apply_mem_X_smul (T : Module.End (RatFunc ℚ) V) {L : Submodule regularAtZero V}
    (hT : ∀ x ∈ L, T x ∈ L) {x : V} (hx : x ∈ (RatFunc.X : RatFunc ℚ) • L) :
    T x ∈ (RatFunc.X : RatFunc ℚ) • L := by
  obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
  rw [map_smul]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (hT z hz)

/-- Multiplying an element of an `A₀`-lattice `L` by an element of `A₀` changes its class modulo
`q L` by a rational factor: the value of the scalar at `q = 0`. -/
theorem exists_rat_mk_smul [Module ℚ V] (L : Submodule regularAtZero V) (a : regularAtZero) {x : V}
    (hx : x ∈ L) :
    ∃ c : ℚ, (Submodule.Quotient.mk (a • x) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) =
      c • Submodule.Quotient.mk x := by
  obtain ⟨c, y, hy, hay⟩ := exists_rat_add_X_mul a.2
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  have e : a • x - c • x = (RatFunc.X : RatFunc ℚ) • ((⟨y, hy⟩ : regularAtZero) • x) := by
    rw [Subalgebra.smul_def, Subalgebra.smul_def, hay, add_smul, mul_smul,
      algebraMap_smul, add_sub_cancel_left]
  rw [e]
  exact Submodule.smul_mem_pointwise_smul _ _ _ (Submodule.smul_mem _ _ hx)

/-- The classes of the monomials span the monomial lattice modulo `q` over `ℚ`. -/
theorem mk_mem_span_monomialResidues [Module ℚ V] {ι : Type*}
    (f : ι → Module.End (RatFunc ℚ) V) (v₀ : V) {x : V} (hx : x ∈ monomialSpan f v₀) :
    (Submodule.Quotient.mk x : V ⧸ (RatFunc.X : RatFunc ℚ) • monomialSpan f v₀) ∈
      Submodule.span ℚ (monomialResidues f v₀) := by
  have key : ∀ y ∈ monomialSpan f v₀, y ∈ monomialSpan f v₀ ∧
      (Submodule.Quotient.mk y : V ⧸ (RatFunc.X : RatFunc ℚ) • monomialSpan f v₀) ∈
        Submodule.span ℚ (monomialResidues f v₀) := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => y ∈ monomialSpan f v₀ ∧
      (Submodule.Quotient.mk y : V ⧸ (RatFunc.X : RatFunc ℚ) • monomialSpan f v₀) ∈
        Submodule.span ℚ (monomialResidues f v₀)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨l, rfl⟩
      refine ⟨monomial_mem_monomialSpan f v₀ l, ?_⟩
      rcases mk_monomial_mem_monomialResidues_or f v₀ l with h | h
      · exact Submodule.subset_span h
      · rw [h]
        exact zero_mem _
    · exact ⟨zero_mem _, by rw [Submodule.Quotient.mk_zero]; exact zero_mem _⟩
    · rintro a b _ _ ⟨ha, ha'⟩ ⟨hb, hb'⟩
      exact ⟨add_mem ha hb, by rw [Submodule.Quotient.mk_add]; exact add_mem ha' hb'⟩
    · rintro a b _ ⟨hb, hb'⟩
      refine ⟨Submodule.smul_mem _ a hb, ?_⟩
      obtain ⟨c, hc⟩ := exists_rat_mk_smul (monomialSpan f v₀) a hb
      rw [hc]
      exact Submodule.smul_mem _ c hb'
  exact (key x hx).2

end Crystal


end
