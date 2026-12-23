import Canon.Cluster.BarInvolution
import Canon.Cluster.QuantumSeed.Sanity

/-!
# Tests for the bar involution of the quantum torus of a seed

The bar involution is computed on combinations of monomials: it fixes the monomials, sends
`T ^ n • M α` to `T ^ (-n) • M α`, is additive and semilinear on the torus, is an involution
there and vanishes outside. Its fixed elements are the combinations of monomials with
coefficients symmetric in `T` and `T⁻¹`; a non-zero element has at most one multiple by a power
of `T` that is fixed. When `v` is the variable `T` the involution reverses products, and it fixes
every monomial of a mutated seed whose exponent at the mutated index is not negative, the new
cluster variable among them. The cluster variables of the rank two algebras of types `A₂` and
`B₂` are fixed.
-/

namespace Cluster

namespace BarInvolutionSanity

open scoped LaurentPolynomial

open Matrix LaurentPolynomial

variable {v : ℤ[T;T⁻¹]ˣ} {K : Type*} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-! ### Values -/

/-- A combination of monomials lies in the span of the monomials. -/
theorem linearCombination_mem_span (Sd : QuantumSeed v K ex) (c : (ι → ℤ) →₀ ℤ[T;T⁻¹]) :
    Finsupp.linearCombination ℤ[T;T⁻¹] Sd.M c ∈ Submodule.span ℤ[T;T⁻¹] (Set.range Sd.M) :=
  Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨c, (Finsupp.linearCombination_apply _ _).symm⟩

/-- The bar involution on a combination of monomials: every coefficient is replaced by its image
under the exchange of `T` and `T⁻¹`. -/
theorem bar_linearCombination (Sd : QuantumSeed v K ex) (c : (ι → ℤ) →₀ ℤ[T;T⁻¹]) :
    Sd.bar (Finsupp.linearCombination ℤ[T;T⁻¹] Sd.M c) =
      Finsupp.linearCombination ℤ[T;T⁻¹] Sd.M (Finsupp.mapRange invert (map_zero _) c) := by
  have h := linearCombination_mem_span Sd c
  have hrepr : (Module.Basis.span Sd.M_linearIndependent).repr
      ⟨Finsupp.linearCombination ℤ[T;T⁻¹] Sd.M c, h⟩ = c := by
    have hx : (⟨Finsupp.linearCombination ℤ[T;T⁻¹] Sd.M c, h⟩ :
        Submodule.span ℤ[T;T⁻¹] (Set.range Sd.M)) =
        Finsupp.linearCombination ℤ[T;T⁻¹] (Module.Basis.span Sd.M_linearIndependent) c := by
      apply Subtype.ext
      change _ = (Submodule.span ℤ[T;T⁻¹] (Set.range Sd.M)).subtype _
      rw [Finsupp.apply_linearCombination]
      have hcomp : (Submodule.span ℤ[T;T⁻¹] (Set.range Sd.M)).subtype ∘
          (Module.Basis.span Sd.M_linearIndependent) = Sd.M := by
        funext a
        simp [Module.Basis.span_apply]
      rw [hcomp]
    rw [hx, Module.Basis.repr_linearCombination]
  unfold QuantumSeed.bar
  rw [dif_pos h, hrepr]

/-- The bar involution on a multiple of a monomial: `r • M α ↦ r̄ • M α`. -/
theorem bar_smul_M (Sd : QuantumSeed v K ex) (r : ℤ[T;T⁻¹]) (α : ι → ℤ) :
    Sd.bar (r • Sd.M α) = invert r • Sd.M α := by
  have h := bar_linearCombination Sd (Finsupp.single α r)
  rwa [Finsupp.mapRange_single, Finsupp.linearCombination_single,
    Finsupp.linearCombination_single] at h

/-- The defining rule of the bar involution: `T ^ n • M α ↦ T ^ (-n) • M α`. -/
theorem bar_T_smul_M (Sd : QuantumSeed v K ex) (n : ℤ) (α : ι → ℤ) :
    Sd.bar ((T n : ℤ[T;T⁻¹]) • Sd.M α) = (T (-n) : ℤ[T;T⁻¹]) • Sd.M α := by
  rw [bar_smul_M, invert_T]

/-- The bar involution fixes the monomials of the seed. -/
theorem bar_M (Sd : QuantumSeed v K ex) (α : ι → ℤ) : Sd.bar (Sd.M α) = Sd.M α := by
  have h := bar_smul_M Sd 1 α
  rwa [map_one, one_smul] at h

/-- The bar involution fixes `1`. -/
theorem bar_one (Sd : QuantumSeed v K ex) : Sd.bar (1 : K) = 1 := by
  rw [← QuantumSeedSanity.M_zero Sd]
  exact bar_M Sd 0

/-- The bar involution sends the multiple `T ^ n • 1` of the unit to `T ^ (-n) • 1`: it is not
the identity of the based quantum torus. -/
theorem bar_T_smul_one (Sd : QuantumSeed v K ex) (n : ℤ) :
    Sd.bar ((T n : ℤ[T;T⁻¹]) • (1 : K)) = (T (-n) : ℤ[T;T⁻¹]) • (1 : K) := by
  rw [← QuantumSeedSanity.M_zero Sd]
  exact bar_T_smul_M Sd n 0

/-- The bar involution sends `0` to `0`. -/
theorem bar_zero (Sd : QuantumSeed v K ex) : Sd.bar (0 : K) = 0 := by
  have h := bar_smul_M Sd 0 0
  rwa [map_zero, zero_smul] at h

/-- The multiple of a monomial by the quantum integer `[2] = T + T⁻¹` is fixed, the multiple by
`T` is not: it goes to the multiple by `T⁻¹`. -/
theorem bar_two_smul_M (Sd : QuantumSeed v K ex) (α : ι → ℤ) :
    Sd.bar ((T 1 + T (-1) : ℤ[T;T⁻¹]) • Sd.M α) = (T 1 + T (-1) : ℤ[T;T⁻¹]) • Sd.M α ∧
      Sd.bar ((T 1 : ℤ[T;T⁻¹]) • Sd.M α) ≠ (T 1 : ℤ[T;T⁻¹]) • Sd.M α := by
  constructor
  · rw [bar_smul_M, map_add, invert_T, invert_T, neg_neg, add_comm]
  · rw [bar_T_smul_M]
    intro h
    have h2 := Sd.M_linearIndependent (a₁ := Finsupp.single α (T (-1)))
      (a₂ := Finsupp.single α (T 1)) (by
        rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
        exact h)
    have h3 := Finsupp.single_injective α h2
    have := LaurentPolynomial.T_injective (R := ℤ) h3
    omega

/-! ### The torus -/

/-- Every element of the based quantum torus is a combination of monomials. -/
theorem exists_eq_linearCombination (Sd : QuantumSeed v K ex) {y : K} (hy : y ∈ Sd.torus) :
    ∃ c : (ι → ℤ) →₀ ℤ[T;T⁻¹], y = Finsupp.linearCombination ℤ[T;T⁻¹] Sd.M c := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
    (show y ∈ Submodule.span ℤ[T;T⁻¹] (Set.range Sd.M) from hy)
  exact ⟨c, by rw [Finsupp.linearCombination_apply, hc]⟩

/-- Outside the based quantum torus the bar involution takes its default value `0`. -/
theorem bar_of_notMem (Sd : QuantumSeed v K ex) {y : K} (hy : y ∉ Sd.torus) : Sd.bar y = 0 := by
  unfold QuantumSeed.bar
  rw [dif_neg]
  exact hy

/-- The values of the bar involution lie in the based quantum torus. -/
theorem bar_mem_torus (Sd : QuantumSeed v K ex) (y : K) : Sd.bar y ∈ Sd.torus := by
  by_cases hy : y ∈ Sd.torus
  · obtain ⟨c, rfl⟩ := exists_eq_linearCombination Sd hy
    rw [bar_linearCombination]
    exact linearCombination_mem_span Sd _
  · rw [bar_of_notMem Sd hy]
    exact Sd.torus.zero_mem

/-- The bar involution is additive on the based quantum torus. -/
theorem bar_add (Sd : QuantumSeed v K ex) {x y : K} (hx : x ∈ Sd.torus) (hy : y ∈ Sd.torus) :
    Sd.bar (x + y) = Sd.bar x + Sd.bar y := by
  obtain ⟨c, rfl⟩ := exists_eq_linearCombination Sd hx
  obtain ⟨d, rfl⟩ := exists_eq_linearCombination Sd hy
  rw [← map_add, bar_linearCombination, bar_linearCombination, bar_linearCombination, ← map_add]
  congr 1
  ext a
  simp

/-- The bar involution is semilinear on the based quantum torus, along the exchange of `T` and
`T⁻¹`. -/
theorem bar_smul (Sd : QuantumSeed v K ex) (r : ℤ[T;T⁻¹]) {x : K} (hx : x ∈ Sd.torus) :
    Sd.bar (r • x) = invert r • Sd.bar x := by
  obtain ⟨c, rfl⟩ := exists_eq_linearCombination Sd hx
  rw [← map_smul, bar_linearCombination, bar_linearCombination, ← map_smul]
  congr 1
  ext a
  simp

/-- The bar involution is an involution of the based quantum torus. -/
theorem bar_bar (Sd : QuantumSeed v K ex) {x : K} (hx : x ∈ Sd.torus) :
    Sd.bar (Sd.bar x) = x := by
  obtain ⟨c, rfl⟩ := exists_eq_linearCombination Sd hx
  rw [bar_linearCombination, bar_linearCombination]
  congr 1
  ext a
  simp

/-! ### Fixed elements -/

/-- The elements fixed by the bar involution are the combinations of monomials whose
coefficients are unchanged by the exchange of `T` and `T⁻¹`. -/
theorem bar_eq_self_iff (Sd : QuantumSeed v K ex) (y : K) :
    Sd.bar y = y ↔ ∃ c : (ι → ℤ) →₀ ℤ[T;T⁻¹],
      (∀ a, invert (c a) = c a) ∧ y = Finsupp.linearCombination ℤ[T;T⁻¹] Sd.M c := by
  constructor
  · intro h
    have hy : y ∈ Sd.torus := h ▸ bar_mem_torus Sd y
    obtain ⟨c, rfl⟩ := exists_eq_linearCombination Sd hy
    refine ⟨c, fun a => ?_, rfl⟩
    rw [bar_linearCombination] at h
    have h2 := Sd.M_linearIndependent h
    have h3 := DFunLike.congr_fun h2 a
    simpa using h3
  · rintro ⟨c, hc, rfl⟩
    rw [bar_linearCombination]
    congr 1
    ext a
    simp [hc a]

/-- A non-zero element has at most one multiple by a power of `T` that the bar involution
fixes: if `y ≠ 0` and `T ^ j • y` are both fixed then `j = 0`. This is how the bar involution
fixes the normalisation of the class of a simple multicurve. -/
theorem eq_zero_of_bar_T_smul_eq (Sd : QuantumSeed v K ex) {y : K} (hy : y ≠ 0)
    (h : Sd.bar y = y) (j : ℤ) (h' : Sd.bar ((T j : ℤ[T;T⁻¹]) • y) = (T j : ℤ[T;T⁻¹]) • y) :
    j = 0 := by
  have hmem : y ∈ Sd.torus := h ▸ bar_mem_torus Sd y
  rw [bar_smul Sd _ hmem, h, invert_T] at h'
  obtain ⟨c, rfl⟩ := exists_eq_linearCombination Sd hmem
  rw [← map_smul, ← map_smul] at h'
  have h2 := Sd.M_linearIndependent h'
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hy (map_zero _)
  obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hc0
  have h3 := DFunLike.congr_fun h2 a
  rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at h3
  rw [Finsupp.zero_apply] at ha
  have h4 : (T (-j) : ℤ[T;T⁻¹]) = T j := mul_right_cancel₀ ha h3
  have := LaurentPolynomial.T_injective (R := ℤ) h4
  omega

/-- The powers of a unit that is the variable `T` are the powers of `T`. -/
theorem val_zpow_eq_T (hv : (v : ℤ[T;T⁻¹]) = T 1) (n : ℤ) :
    ((v ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n := by
  induction n using Int.induction_on with
  | zero => simp [T_zero]
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, hv, T_add]
  | pred n ih =>
    have hinv : ((v⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) := by
      have h1 : (v : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [hv, ← T_add]; exact T_zero
      exact (Units.inv_eq_of_mul_eq_one_right h1)
    rw [zpow_sub_one, Units.val_mul, ih, hinv, ← T_add]; rfl

/-- The compatibility form of a seed is skew. -/
theorem dotProduct_Λ_mulVec_comm (Sd : QuantumSeed v K ex) (α β : ι → ℤ) :
    β ⬝ᵥ Sd.Λ *ᵥ α = -(α ⬝ᵥ Sd.Λ *ᵥ β) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Sd.Λ_skew j i]
  ring

/-- The bar involution reverses the product of two monomials. -/
theorem bar_M_mul_M (hv : (v : ℤ[T;T⁻¹]) = T 1) (Sd : QuantumSeed v K ex) (α β : ι → ℤ) :
    Sd.bar (Sd.M α * Sd.M β) = Sd.M β * Sd.M α := by
  rw [Sd.M_mul, Sd.M_mul, Units.smul_def, Units.smul_def, val_zpow_eq_T hv, val_zpow_eq_T hv,
    bar_T_smul_M, dotProduct_Λ_mulVec_comm Sd α β, add_comm β α]

/-- The bar involution is an anti-automorphism of the based quantum torus: it reverses
products. -/
theorem bar_mul (hv : (v : ℤ[T;T⁻¹]) = T 1) (Sd : QuantumSeed v K ex) {x y : K}
    (hx : x ∈ Sd.torus) (hy : y ∈ Sd.torus) : Sd.bar (x * y) = Sd.bar y * Sd.bar x := by
  have key : ∀ x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range Sd.M), ∀ y ∈ Sd.torus,
      Sd.bar (x * y) = Sd.bar y * Sd.bar x := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ∀ y ∈ Sd.torus,
      Sd.bar (x * y) = Sd.bar y * Sd.bar x) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨α, rfl⟩ y hy
      refine Submodule.span_induction (p := fun y _ =>
        Sd.bar (Sd.M α * y) = Sd.bar y * Sd.bar (Sd.M α)) ?_ ?_ ?_ ?_
        (show y ∈ Submodule.span ℤ[T;T⁻¹] (Set.range Sd.M) from hy)
      · rintro _ ⟨β, rfl⟩
        rw [bar_M_mul_M hv, bar_M, bar_M]
      · rw [mul_zero, bar_zero, zero_mul]
      · intro y z hy hz ihy ihz
        have hy' : y ∈ Sd.torus := hy
        have hz' : z ∈ Sd.torus := hz
        have hα : Sd.M α ∈ Sd.torus := Submodule.subset_span ⟨α, rfl⟩
        rw [mul_add, bar_add Sd (Sd.torus.mul_mem hα hy') (Sd.torus.mul_mem hα hz'), ihy, ihz,
          bar_add Sd hy' hz', add_mul]
      · intro r y hy ih
        have hy' : y ∈ Sd.torus := hy
        have hα : Sd.M α ∈ Sd.torus := Submodule.subset_span ⟨α, rfl⟩
        rw [mul_smul_comm, bar_smul Sd r (Sd.torus.mul_mem hα hy'), ih, bar_smul Sd r hy',
          smul_mul_assoc]
    · intro y _
      rw [zero_mul, bar_zero, mul_zero]
    · intro x z hx hz ihx ihz y hy
      have hx' : x ∈ Sd.torus := hx
      have hz' : z ∈ Sd.torus := hz
      rw [add_mul, bar_add Sd (Sd.torus.mul_mem hx' hy) (Sd.torus.mul_mem hz' hy), ihx y hy,
        ihz y hy, bar_add Sd hx' hz', mul_add]
    · intro r x hx ih y hy
      have hx' : x ∈ Sd.torus := hx
      rw [smul_mul_assoc, bar_smul Sd r (Sd.torus.mul_mem hx' hy), ih y hy, bar_smul Sd r hx',
        mul_smul_comm]
  exact key x hx y hy

/-- The bar involution sends `v ^ n • x` to `v ^ (-n) • x̄`, when `v` is the variable `T`. -/
theorem bar_zpow_smul (hv : (v : ℤ[T;T⁻¹]) = T 1) (Sd : QuantumSeed v K ex) (n : ℤ) {x : K}
    (hx : x ∈ Sd.torus) : Sd.bar ((v ^ n) • x) = (v ^ (-n)) • Sd.bar x := by
  rw [Units.smul_def, Units.smul_def, val_zpow_eq_T hv, val_zpow_eq_T hv, bar_smul Sd _ hx,
    invert_T]

/-- If two monomials of a second seed lie in the based quantum torus of `Sd` and are fixed by
its bar involution, then so is the monomial of the sum of their exponents: the monomial of a sum
is the normalisation of the product that the bar involution fixes. -/
theorem bar_M_add (hv : (v : ℤ[T;T⁻¹]) = T 1) (Sd Sd' : QuantumSeed v K ex) {a b : ι → ℤ}
    (ha : Sd'.M a ∈ Sd.torus) (hb : Sd'.M b ∈ Sd.torus) (ha' : Sd.bar (Sd'.M a) = Sd'.M a)
    (hb' : Sd.bar (Sd'.M b) = Sd'.M b) :
    Sd'.M (a + b) ∈ Sd.torus ∧ Sd.bar (Sd'.M (a + b)) = Sd'.M (a + b) := by
  have h1 : Sd'.M (a + b) = (v ^ (-(a ⬝ᵥ Sd'.Λ *ᵥ b))) • (Sd'.M a * Sd'.M b) := by
    rw [Sd'.M_mul, smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
  have h2 : Sd'.M (a + b) = (v ^ (a ⬝ᵥ Sd'.Λ *ᵥ b)) • (Sd'.M b * Sd'.M a) := by
    rw [Sd'.M_mul, smul_smul, ← zpow_add, dotProduct_Λ_mulVec_comm Sd' a b, add_neg_cancel,
      zpow_zero, one_smul, add_comm b a]
  have hmem : Sd'.M a * Sd'.M b ∈ Sd.torus := Sd.torus.mul_mem ha hb
  refine ⟨?_, ?_⟩
  · rw [h1, Units.smul_def]
    exact Sd.torus.smul_mem hmem _
  · rw [h1, bar_zpow_smul hv Sd _ hmem, bar_mul hv Sd ha hb, ha', hb', neg_neg, ← h2, ← h1]

/-- The product of two monomials is fixed by the bar involution exactly when they commute, that
is when the compatibility form vanishes on their exponents; its normalisation by a power of
`v`, the monomial of the sum of the exponents, is always fixed. -/
theorem bar_M_mul_M_eq_iff (hv : (v : ℤ[T;T⁻¹]) = T 1) (Sd : QuantumSeed v K ex)
    (α β : ι → ℤ) :
    (Sd.bar (Sd.M α * Sd.M β) = Sd.M α * Sd.M β ↔ α ⬝ᵥ Sd.Λ *ᵥ β = 0) ∧
      Sd.bar ((v ^ (-(α ⬝ᵥ Sd.Λ *ᵥ β))) • (Sd.M α * Sd.M β)) =
        (v ^ (-(α ⬝ᵥ Sd.Λ *ᵥ β))) • (Sd.M α * Sd.M β) := by
  constructor
  · rw [Sd.M_mul, Units.smul_def, val_zpow_eq_T hv, bar_T_smul_M]
    constructor
    · intro h
      have h2 := Sd.M_linearIndependent (a₁ := Finsupp.single (α + β) (T (-(α ⬝ᵥ Sd.Λ *ᵥ β))))
        (a₂ := Finsupp.single (α + β) (T (α ⬝ᵥ Sd.Λ *ᵥ β))) (by
          rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
          exact h)
      have h3 := Finsupp.single_injective _ h2
      have := LaurentPolynomial.T_injective (R := ℤ) h3
      omega
    · intro h
      rw [h, neg_zero]
  · rw [Sd.M_mul, smul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul]
    exact bar_M Sd _

/-- The new cluster variable of a mutated seed is fixed by the bar involution of the seed that
was mutated: the two terms of the exchange relation are monomials. -/
theorem bar_of_isMutation {Sd Sd' : QuantumSeed v K ex} {i : ex} (h : Sd.IsMutation i Sd') :
    Sd.bar (Sd'.M (Pi.single (i : ι) 1)) = Sd'.M (Pi.single (i : ι) 1) := by
  rw [h.2.2.2, bar_add Sd (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩),
    bar_M, bar_M]

/-- Every monomial of a mutated seed whose exponent is non-negative at the mutated index lies in
the based quantum torus of the seed that was mutated and is fixed by its bar involution. -/
theorem bar_M_of_isMutation (hv : (v : ℤ[T;T⁻¹]) = T 1) {Sd Sd' : QuantumSeed v K ex} {i : ex}
    (h : Sd.IsMutation i Sd') (c : ι → ℤ) (hc : 0 ≤ c i) :
    Sd'.M c ∈ Sd.torus ∧ Sd.bar (Sd'.M c) = Sd'.M c := by
  have key : ∀ (n : ℕ) (c : ι → ℤ), c i = n →
      Sd'.M c ∈ Sd.torus ∧ Sd.bar (Sd'.M c) = Sd'.M c := by
    intro n
    induction n with
    | zero =>
      intro c hc0
      rw [h.2.2.1 c (by simpa using hc0)]
      exact ⟨Submodule.subset_span ⟨c, rfl⟩, bar_M Sd c⟩
    | succ n ih =>
      intro c hcn
      have h1 := ih (c - Pi.single (i : ι) 1) (by simp [hcn])
      have h2 : Sd'.M (Pi.single (i : ι) 1) ∈ Sd.torus := by
        rw [h.2.2.2]
        exact Sd.torus.add_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
      have h3 := bar_M_add hv Sd Sd' h1.1 h2 h1.2 (bar_of_isMutation h)
      rwa [sub_add_cancel] at h3
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hc
  exact key n c hn

/-- The cluster variables of the quantum cluster algebras of rank two and types `A₂` and `B₂`,
as Laurent polynomials in the initial cluster, are fixed by the bar involution: their
coefficients are `1` and `q ^ (1 / 2) + q ^ (-1 / 2)`. -/
theorem bar_rank_two {ex : Finset (Fin 2)} (Sd : QuantumSeed v K ex) :
    Sd.bar (Sd.M ![-1, 1] + Sd.M ![-1, 0]) = Sd.M ![-1, 1] + Sd.M ![-1, 0] ∧
      Sd.bar (Sd.M ![0, -1] + Sd.M ![-1, -1] + Sd.M ![-1, 0]) =
        Sd.M ![0, -1] + Sd.M ![-1, -1] + Sd.M ![-1, 0] ∧
      Sd.bar (Sd.M ![1, -2] + (T 1 + T (-1) : ℤ[T;T⁻¹]) • Sd.M ![0, -2] + Sd.M ![-1, -2] +
          Sd.M ![-1, 0]) =
        Sd.M ![1, -2] + (T 1 + T (-1) : ℤ[T;T⁻¹]) • Sd.M ![0, -2] + Sd.M ![-1, -2] +
          Sd.M ![-1, 0] := by
  have hM : ∀ α, Sd.M α ∈ Sd.torus := fun α => Submodule.subset_span ⟨α, rfl⟩
  have h2 : (T 1 + T (-1) : ℤ[T;T⁻¹]) • Sd.M ![0, -2] ∈ Sd.torus := Sd.torus.smul_mem (hM _) _
  refine ⟨?_, ?_, ?_⟩
  · rw [bar_add Sd (hM _) (hM _), bar_M, bar_M]
  · rw [bar_add Sd (Sd.torus.add_mem (hM _) (hM _)) (hM _), bar_add Sd (hM _) (hM _), bar_M,
      bar_M, bar_M]
  · rw [bar_add Sd (Sd.torus.add_mem (Sd.torus.add_mem (hM _) h2) (hM _)) (hM _),
      bar_add Sd (Sd.torus.add_mem (hM _) h2) (hM _), bar_add Sd (hM _) h2, bar_M, bar_M, bar_M,
      (bar_two_smul_M Sd _).1]

/-- In the seed of type `A₁` over `ℤ[q ^ (± 1 / 2)]`, with `X₀ * X₁ = q • (X₁ * X₀)`: the bar
involution sends `X₀ * X₁` to `X₁ * X₀`, which is another element, and fixes the multiple of
`X₀ * X₁` by `q ^ (-1 / 2)`. -/
theorem seedA₁_bar :
    QuantumSeedSanity.seedA₁.bar
        (QuantumSeedSanity.seedA₁.M (Pi.single 0 1) * QuantumSeedSanity.seedA₁.M (Pi.single 1 1)) =
        QuantumSeedSanity.seedA₁.M (Pi.single 1 1) * QuantumSeedSanity.seedA₁.M (Pi.single 0 1) ∧
      QuantumSeedSanity.seedA₁.M (Pi.single 1 1) * QuantumSeedSanity.seedA₁.M (Pi.single 0 1) ≠
        QuantumSeedSanity.seedA₁.M (Pi.single 0 1) * QuantumSeedSanity.seedA₁.M (Pi.single 1 1) ∧
      QuantumSeedSanity.seedA₁.bar ((T (-1) : ℤ[T;T⁻¹]) •
          (QuantumSeedSanity.seedA₁.M (Pi.single 0 1) *
            QuantumSeedSanity.seedA₁.M (Pi.single 1 1))) =
        (T (-1) : ℤ[T;T⁻¹]) • (QuantumSeedSanity.seedA₁.M (Pi.single 0 1) *
          QuantumSeedSanity.seedA₁.M (Pi.single 1 1)) := by
  have hΛ : (Pi.single 0 1 : Fin 2 → ℤ) ⬝ᵥ QuantumSeedSanity.seedA₁.Λ *ᵥ Pi.single 1 1 = 1 := by
    rw [QuantumSeedSanity.seedA₁_Λ]
    decide
  have hbar := bar_M_mul_M (v := QuantumSeedSanity.qHalf) rfl QuantumSeedSanity.seedA₁
    (Pi.single 0 1) (Pi.single 1 1)
  have hiff := bar_M_mul_M_eq_iff (v := QuantumSeedSanity.qHalf) rfl QuantumSeedSanity.seedA₁
    (Pi.single 0 1) (Pi.single 1 1)
  refine ⟨hbar, fun h => ?_, ?_⟩
  · rw [← hbar] at h
    have := hiff.1.1 h
    rw [hΛ] at this
    exact one_ne_zero this
  · have h := hiff.2
    rw [hΛ, Units.smul_def, QuantumSeedSanity.qHalf_zpow] at h
    exact h

end BarInvolutionSanity

end Cluster
