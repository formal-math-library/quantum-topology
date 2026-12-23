/-
The single-direction ladder of the global basis of the negative part of a quantum group.
-/
import Canon.Lemmas.Crystal.Global.RationalStrings
import Canon.Lemmas.Crystal.Global.Triangular
import Canon.Lemmas.Crystal.Loop.Output
import Canon.Lemmas.Crystal.Loop.InfinityBasis
import Canon.Lemmas.QuantumGroup.Integrality
import Canon.Lemmas.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage
import Canon.Lemmas.Crystal.GlobalImage

/-!
# The ladder along one generator, for `f`

Write `A = ℚ[q, q⁻¹]`, `f_A` for the rational form of Lusztig's algebra `f`, `L(∞)` for its
crystal lattice.  Fix `i` and a weight `ξ` of height `r + 1`, and assume the invariant
`QuantumGroup.LusztigAlgebraB.GlobalInv C r` of the construction of the global basis up to
height `r`.

The *ladder* along `i` in weight `ξ` is the family of the products `θ_i^(c) g`, where `c ≥ 1`
and `g` is a member of the global basis of weight `ξ - c i` with `ẽ_i g ∈ q L(∞)`.  These
products are fixed by the bar involution, they span over `A` the part of weight `ξ` of the span
of all `θ_i^(s) y` (`s ≥ 1`, `y ∈ f_A`), and `θ_i^(c) g` is congruent to `f̃_i^c g` modulo deeper
products.  A triangular correction with bar-invariant coefficients then produces, for every
member of `B(∞)` of weight `ξ` on which `ẽ_i` does not vanish, an element of the global basis in
the span of the ladder.

## Main results

* `QuantumGroup.LusztigAlgebraB.GlobalInv.dividedPower_mul_mem_span`: the ladder spans.
* `QuantumGroup.LusztigAlgebraB.GlobalInv.lowerProduct_sub_mem`: the ladder is triangular with
  respect to the vectors `f̃_i^c g`.
* `QuantumGroup.LusztigAlgebraB.GlobalInv.exists_ladder`: the corrected family, triangular with
  respect to the ladder.
* `QuantumGroup.LusztigAlgebraB.GlobalInv.exists_lower`: the output of the correction: no nonzero
  bar-stable element of the span lies in `q L(∞)`, and every member of `B(∞)` of weight `ξ` not
  killed by `ẽ_i` is the class of a member of the global basis in the span.
-/

namespace QuantumGroup

open scoped Pointwise

open Crystal (regularAtZero)

namespace LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I)

/-- `L(∞)` is stable under the powers of `f̃_i`. -/
theorem kashiwaraF_pow_mem_crystalLattice (i : I) (c : ℕ) {x : LusztigAlgebraB C}
    (hx : x ∈ crystalLattice C) : (kashiwaraF C i ^ c) x ∈ crystalLattice C := by
  induction c with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ c ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact kashiwaraF_mem_crystalLattice C i ih

/-- `q L(∞)` is stable under the powers of `f̃_i`. -/
theorem kashiwaraF_pow_mem_X_smul (i : I) (c : ℕ) {x : LusztigAlgebraB C}
    (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C) :
    (kashiwaraF C i ^ c) x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
  induction c with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ c ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact kashiwaraF_mem_X_smul C i ih

/-- `θ_i^(c) θ_i^(s) = [c + s choose c] θ_i^(c + s)`. -/
theorem dividedPower_theta_mul_dividedPower_theta (i : I) (c s : ℕ) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) c *
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) s =
      qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (c + s) c •
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (c + s) :=
  dividedPower_mul_dividedPower _ _ (qFactorial_X_pow_ne_zero (C.d_pos i) (c + s))

/-- For `x` of weight `η`, the difference `θ_i^(c) x - f̃_i^c x` is a combination of products
`θ_i^(s) u` with `s > c` and `u` homogeneous, of total weight `η + c i`. -/
theorem dividedPower_mul_sub_kashiwaraF_pow_mem (i : I) (c : ℕ) {η : I →₀ ℕ}
    {x : LusztigAlgebraB C} (hx : x ∈ weightSpace C η) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) c * x -
        (kashiwaraF C i ^ c) x ∈
      Submodule.span (RatFunc ℚ) {z | ∃ (s : ℕ) (μ : I →₀ ℕ) (u : LusztigAlgebraB C), c < s ∧
        u ∈ weightSpace C μ ∧ μ + Finsupp.single i s = η + Finsupp.single i c ∧
        z = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) s * u} := by
  rw [weightSpace_eq_span_weightStrings C i η] at hx
  refine Submodule.span_induction (p := fun x _ =>
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) c * x -
        (kashiwaraF C i ^ c) x ∈
      Submodule.span (RatFunc ℚ) {z | ∃ (s : ℕ) (μ : I →₀ ℕ) (u : LusztigAlgebraB C), c < s ∧
        u ∈ weightSpace C μ ∧ μ + Finsupp.single i s = η + Finsupp.single i c ∧
        z = dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (theta C i) s * u}) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨m, μ, u, hμ, hu, hder, rfl⟩
    have h1 : (kashiwaraF C i ^ c)
        (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) m *
          u) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
          (c + m) * u := by
      rw [← kashiwaraF_pow_apply_of_der_eq_zero C i m hder, ← Module.End.mul_apply, ← pow_add,
        kashiwaraF_pow_apply_of_der_eq_zero C i (c + m) hder]
    rw [h1, ← mul_assoc, dividedPower_theta_mul_dividedPower_theta, smul_mul_assoc]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      rw [add_zero, qBinomial_self, one_smul, sub_self]
      exact zero_mem _
    · have h2 : qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (c + m) c •
          (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
            (c + m) * u) -
          dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
            (c + m) * u =
          (qBinomial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
            (c + m) c - 1) •
          (dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i)
            (c + m) * u) := by
        rw [sub_smul, one_smul]
      rw [h2]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨c + m, μ, u, by omega, hu, ?_, rfl⟩)
      rw [← hμ, add_comm c m, Finsupp.single_add, add_assoc]
  · simp
  · intro a b _ _ ha hb
    have h3 := add_mem ha hb
    rw [mul_add, map_add]
    convert h3 using 1
    abel
  · intro a b _ hb
    have h3 := Submodule.smul_mem _ a hb
    rw [mul_smul_comm, map_smul]
    rwa [smul_sub] at h3

/-- The index set of the ladder along `θ_i` in weight `ξ`: the pairs `(c, g)` of a depth `c ≥ 1`
and a member `g` of the global basis of weight `ξ - c i` with `ẽ_i g` in `q L(∞)`. -/
def lowerIndex (i : I) (ξ : I →₀ ℕ) : Set (ℕ × LusztigAlgebraB C) :=
  {p | 1 ≤ p.1 ∧ p.2 ∈ globalBasis C ∧
    (∃ η : I →₀ ℕ, η + Finsupp.single i p.1 = ξ ∧ p.2 ∈ weightSpace C η) ∧
    kashiwaraE C i p.2 ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C}

/-- The product `θ_i^(c) g` attached to a pair `(c, g)` of the ladder. -/
noncomputable def lowerProduct (i : I) (ξ : I →₀ ℕ) (j : lowerIndex C i ξ) : LusztigAlgebraB C :=
  dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) j.1.1 *
    j.1.2

variable {C}

/-- In weight `ξ` of height `r + 1`, every product `θ_i^(s) y` with `s ≥ 1` and `y` in the
rational form is a combination over `ℚ[q, q⁻¹]` of the products of the ladder of depth at least
`s`. -/
theorem GlobalInv.dividedPower_mul_mem_span {r : ℕ} (hf : GlobalInv C r) (i : I) {ξ : I →₀ ℕ}
    (hξ : ξ.degree = r + 1) (s : ℕ) (hs : 1 ≤ s) {η : I →₀ ℕ}
    (hη : η + Finsupp.single i s = ξ) {y : LusztigAlgebraB C} (hy : y ∈ rationalForm C)
    (hyη : y ∈ weightSpace C η) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) s * y ∈
      Submodule.span (laurentSubalgebra ℚ ℚ)
        (lowerProduct C i ξ '' {j | s ≤ j.1.1}) := by
  suffices H : ∀ (m s : ℕ), 1 ≤ s → ∀ {η : I →₀ ℕ}, η + Finsupp.single i s = ξ →
      ∀ {y : LusztigAlgebraB C}, y ∈ rationalForm C → y ∈ weightSpace C η → ξ i - s = m →
      dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) s *
          y ∈
        Submodule.span (laurentSubalgebra ℚ ℚ) (lowerProduct C i ξ '' {j | s ≤ j.1.1}) from
    H _ s hs hη hy hyη rfl
  clear hs hη hy hyη s η y
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih => ?_
  intro s hs η hη y hy hyη hm
  have hdeg : η.degree ≤ r := by
    have h1 := congrArg Finsupp.degree hη
    rw [map_add, Finsupp.degree_single, hξ] at h1
    omega
  have hy' := hf.span η hdeg y hy hyη
  refine Submodule.span_induction (p := fun y _ =>
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) s * y ∈
      Submodule.span (laurentSubalgebra ℚ ℚ)
        (lowerProduct C i ξ '' {j | s ≤ j.1.1})) ?_ ?_ ?_ ?_ hy'
  · rintro g ⟨hg, hgη⟩
    rcases hf.lower η hdeg g hg hgη i with hE | hL
    · exact Submodule.subset_span ⟨⟨(s, g), hs, hg, ⟨η, hη, hgη⟩, hE⟩, le_refl s, rfl⟩
    · have hL' := mem_lowerFormPart C i hL hgη
      refine Submodule.span_induction (p := fun z _ =>
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) s *
            z ∈
          Submodule.span (laurentSubalgebra ℚ ℚ)
            (lowerProduct C i ξ '' {j | s ≤ j.1.1})) ?_ ?_ ?_ ?_ hL'
      · rintro _ ⟨s', η', y', hs', hη', hy', hyη', rfl⟩
        have hη'' : η' + Finsupp.single i (s + s') = ξ := by
          rw [add_comm s s', Finsupp.single_add, ← add_assoc, hη', hη]
        have hlt : ξ i - (s + s') < m := by
          have h1 := congrArg (fun ν : I →₀ ℕ => ν i) hη''
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h1
          omega
        have h2 := ih _ hlt (s + s') (by omega) hη'' hy' hyη' rfl
        rw [← mul_assoc, dividedPower_theta_mul_dividedPower_theta, smul_mul_assoc]
        have h3 := Submodule.smul_mem _
          (⟨_, qBinomial_X_pow_mem_laurentSubalgebra (C.d i) (s + s') s⟩ :
            laurentSubalgebra ℚ ℚ) h2
        have hsub : {j : lowerIndex C i ξ | s + s' ≤ j.1.1} ⊆ {j | s ≤ j.1.1} := fun j hj =>
          le_trans (Nat.le_add_right s s') hj
        exact Submodule.span_mono (Set.image_mono hsub) h3
      · rw [mul_zero]
        exact zero_mem _
      · intro a b _ _ ha hb
        rw [mul_add]
        exact add_mem ha hb
      · intro a b _ hb
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ a hb
  · rw [mul_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [mul_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ a hb

/-- In weight `ξ` of height `r + 1`, every product `θ_i^(s) u` with `s ≥ 1` and `u` homogeneous
is a combination over `ℚ(q)` of the products of the ladder of depth at least `s`. -/
theorem GlobalInv.dividedPower_mul_mem_span_field {r : ℕ} (hf : GlobalInv C r) (i : I)
    {ξ : I →₀ ℕ} (hξ : ξ.degree = r + 1) (s : ℕ) (hs : 1 ≤ s) {η : I →₀ ℕ}
    (hη : η + Finsupp.single i s = ξ) {u : LusztigAlgebraB C} (hu : u ∈ weightSpace C η) :
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) s * u ∈
      Submodule.span (RatFunc ℚ) (lowerProduct C i ξ '' {j | s ≤ j.1.1}) := by
  refine Submodule.span_induction (p := fun u _ =>
    dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (theta C i) s * u ∈
      Submodule.span (RatFunc ℚ) (lowerProduct C i ξ '' {j | s ≤ j.1.1})) ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨w, hw, rfl⟩
    have h1 := hf.dividedPower_mul_mem_span i hξ s hs hη
      (mk_word_mem_integralForm C (laurentSubalgebra ℚ ℚ) w)
      (Submodule.subset_span ⟨w, hw, rfl⟩)
    exact Submodule.span_le_restrictScalars (laurentSubalgebra ℚ ℚ) (RatFunc ℚ) _ h1
  · rw [mul_zero]
    exact zero_mem _
  · intro a b _ _ ha hb
    rw [mul_add]
    exact add_mem ha hb
  · intro a b _ hb
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ a hb

/-- The product `θ_i^(c) g` of the ladder differs from `f̃_i^c g` by a combination over `ℚ(q)`
of deeper products. -/
theorem GlobalInv.lowerProduct_sub_mem {r : ℕ} (hf : GlobalInv C r) (i : I) {ξ : I →₀ ℕ}
    (hξ : ξ.degree = r + 1) (j : lowerIndex C i ξ) :
    lowerProduct C i ξ j - (kashiwaraF C i ^ j.1.1) j.1.2 ∈
      Submodule.span (RatFunc ℚ) (lowerProduct C i ξ '' {j' | j.1.1 < j'.1.1}) := by
  obtain ⟨-, -, ⟨η, hη, hgη⟩, -⟩ := j.2
  refine (Submodule.span_le.mpr ?_) (dividedPower_mul_sub_kashiwaraF_pow_mem C i j.1.1 hgη)
  rintro _ ⟨s, μ, u, hs, hu, hμ, rfl⟩
  have h1 := hf.dividedPower_mul_mem_span_field i hξ s (by omega) (hμ.trans hη) hu
  have hsub : {j' : lowerIndex C i ξ | s ≤ j'.1.1} ⊆ {j' | j.1.1 < j'.1.1} := fun j' hj' =>
    lt_of_lt_of_le hs hj'
  exact Submodule.span_mono (Set.image_mono hsub) h1

/-- The products of the ladder lie in the rational form. -/
theorem lowerProduct_mem_rationalForm (i : I) (ξ : I →₀ ℕ) (j : lowerIndex C i ξ) :
    lowerProduct C i ξ j ∈ rationalForm C :=
  mul_mem (dividedPower_theta_mem_integralForm C (laurentSubalgebra ℚ ℚ) i j.1.1) j.2.2.1.1

/-- The products of the ladder have weight `ξ`. -/
theorem lowerProduct_mem_weightSpace (i : I) (ξ : I →₀ ℕ) (j : lowerIndex C i ξ) :
    lowerProduct C i ξ j ∈ weightSpace C ξ := by
  obtain ⟨-, -, ⟨η, hη, hgη⟩, -⟩ := j.2
  have h := mul_mem_weightSpace C (dividedPower_theta_mem_weightSpace C
    (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) i j.1.1) hgη
  rwa [add_comm, hη] at h

/-- The products of the ladder lie in the span of the `θ_i^(s) y` with `s ≥ 1`. -/
theorem lowerProduct_mem_lowerForm (i : I) (ξ : I →₀ ℕ) (j : lowerIndex C i ξ) :
    lowerProduct C i ξ j ∈ lowerForm C i 1 :=
  Submodule.subset_span ⟨j.1.1, j.2.1, j.1.2, j.2.2.1.1, rfl⟩

/-- The class of `f̃_i^c x` is a member of `B(∞)` when the class of `x` is. -/
theorem mk_kashiwaraF_pow_mem_crystalImage (h : IntegrableModule.RootForm.LoopOutput C) (i : I) (c : ℕ)
    {x : LusztigAlgebraB C}
    (hx : (Submodule.Quotient.mk x : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C) :
    (Submodule.Quotient.mk ((kashiwaraF C i ^ c) x) : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C := by
  induction c with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ c ih =>
    rw [pow_succ', Module.End.mul_apply]
    rcases f_basis C i ih with h1 | h1
    · exact h1
    · exfalso
      rw [Submodule.Quotient.mk_eq_zero] at h1
      have h2 := h.kashiwaraE_mem_X_smul i h1
      rw [kashiwaraE_kashiwaraF_apply] at h2
      exact ((mk_mem_crystalImage_iff C).mp ih).1 h2

/-- If `x - y` lies in `q L(∞)` for `x`, `y` homogeneous of different weights, then `x` lies in
`q L(∞)`. -/
theorem mem_X_smul_of_sub_mem (h : IntegrableModule.RootForm.LoopOutput C) {μ ν : I →₀ ℕ} (hne : μ ≠ ν)
    {x y : LusztigAlgebraB C} (hx : x ∈ weightSpace C μ) (hy : y ∈ weightSpace C ν)
    (hxy : x - y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C) :
    x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
  have h1 := h.smul_vector_mem_X_smul hxy (fun j => μ j)
  rw [sub_smul] at h1
  exact h.mem_X_smul_crystalLattice_of_smul_vector_mem hx (n := fun j => μ j) (fun j => le_rfl)
    (IntegrableModule.RootForm.mem_smul_crystalLattice_of_sub_mem C _ hne
      (IntegrableModule.smul_vector_mem_weightSpace C _ hx)
      (IntegrableModule.smul_vector_mem_weightSpace C _ hy) h1)

/-- The string of a member of `B(∞)` along `i`: a homogeneous `x` whose class is in `B(∞)` is
congruent modulo `q L(∞)` to `f̃_i^c y`, with `y` homogeneous, its class in `B(∞)` and `ẽ_i y`
in `q L(∞)`; and `c ≥ 1` unless `ẽ_i x` lies in `q L(∞)`. -/
theorem exists_kashiwaraF_pow_sub_mem (h : IntegrableModule.RootForm.LoopOutput C) (i : I) {ξ : I →₀ ℕ}
    {x : LusztigAlgebraB C} (hxξ : x ∈ weightSpace C ξ)
    (hx : (Submodule.Quotient.mk x : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C) :
    ∃ (c : ℕ) (η : I →₀ ℕ) (y : LusztigAlgebraB C), η + Finsupp.single i c = ξ ∧
      y ∈ weightSpace C η ∧
      (Submodule.Quotient.mk y : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C ∧
      kashiwaraE C i y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C ∧
      (kashiwaraF C i ^ c) y - x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C ∧
      (kashiwaraE C i x ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C → 1 ≤ c) := by
  suffices H : ∀ (m : ℕ) {ξ : I →₀ ℕ} {x : LusztigAlgebraB C}, ξ i = m → x ∈ weightSpace C ξ →
      (Submodule.Quotient.mk x : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C →
      ∃ (c : ℕ) (η : I →₀ ℕ) (y : LusztigAlgebraB C), η + Finsupp.single i c = ξ ∧
        y ∈ weightSpace C η ∧
        (Submodule.Quotient.mk y : LusztigAlgebraB C ⧸
          (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C ∧
        kashiwaraE C i y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C ∧
        (kashiwaraF C i ^ c) y - x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C ∧
        (kashiwaraE C i x ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C → 1 ≤ c) from
    H _ rfl hxξ hx
  intro m
  induction m with
  | zero =>
    intro ξ x hm hxξ hx
    refine ⟨0, ξ, x, by simp, hxξ, hx, ?_, ?_, ?_⟩
    · rw [kashiwaraE_eq_zero_of_mem_weightSpace C i hxξ hm]
      exact zero_mem _
    · rw [pow_zero, Module.End.one_apply, sub_self]
      exact zero_mem _
    · intro hE
      exfalso
      apply hE
      rw [kashiwaraE_eq_zero_of_mem_weightSpace C i hxξ hm]
      exact zero_mem _
  | succ m ih =>
    intro ξ x hm hxξ hx
    by_cases hE : kashiwaraE C i x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C
    · refine ⟨0, ξ, x, by simp, hxξ, hx, hE, ?_, fun hE' => absurd hE hE'⟩
      rw [pow_zero, Module.End.one_apply, sub_self]
      exact zero_mem _
    · have hξ1 : ξ - Finsupp.single i 1 + Finsupp.single i 1 = ξ :=
        Finsupp.sub_add_single_one_cancel (by omega)
      have hy1 : (Submodule.Quotient.mk (kashiwaraE C i x) : LusztigAlgebraB C ⧸
          (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C := by
        rcases h.e_basis i hx with h1 | h1
        · exact h1
        · exact absurd ((Submodule.Quotient.mk_eq_zero _).mp h1) hE
      have hm' : (ξ - Finsupp.single i 1 : I →₀ ℕ) i = m := by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      obtain ⟨c, η, y, hη, hyη, hy, hyE, hyx, -⟩ :=
        ih hm' (kashiwaraE_mem_weightSpace_sub C i hxξ) hy1
      refine ⟨c + 1, η, y, ?_, hyη, hy, hyE, ?_, fun _ => Nat.le_add_left 1 c⟩
      · rw [Finsupp.single_add, ← add_assoc, hη, hξ1]
      · have h1 := kashiwaraF_mem_X_smul C i hyx
        rw [map_sub] at h1
        have h2 : (Submodule.Quotient.mk (kashiwaraF C i (kashiwaraE C i x)) :
            LusztigAlgebraB C ⧸ (RatFunc.X : RatFunc ℚ) • crystalLattice C) =
            Submodule.Quotient.mk x := (h.f_eq_iff i hy1 hx).mpr rfl
        rw [Submodule.Quotient.eq] at h2
        have h3 := add_mem h1 h2
        rw [pow_succ', Module.End.mul_apply]
        convert h3 using 1
        abel

/-- `q L(∞)` is stable under the powers of `ẽ_i`. -/
theorem kashiwaraE_pow_mem_X_smul (h : IntegrableModule.RootForm.LoopOutput C) (i : I) (c : ℕ)
    {x : LusztigAlgebraB C} (hx : x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C) :
    (kashiwaraE C i ^ c) x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
  induction c with
  | zero => rwa [pow_zero, Module.End.one_apply]
  | succ c ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact h.kashiwaraE_mem_X_smul i ih

/-- Two pairs of the ladder with `f̃_i^c g ≡ f̃_i^c' g'` modulo `q L(∞)`, the first not deeper
than the second, are equal. -/
theorem GlobalInv.eq_of_kashiwaraF_pow_sub_mem_of_le (h : IntegrableModule.RootForm.LoopOutput C) {r : ℕ}
    (hf : GlobalInv C r) (i : I) {ξ : I →₀ ℕ} (hξ : ξ.degree = r + 1) (j j' : lowerIndex C i ξ)
    (hle : j.1.1 ≤ j'.1.1)
    (hjj' : (kashiwaraF C i ^ j.1.1) j.1.2 - (kashiwaraF C i ^ j'.1.1) j'.1.2 ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C) : j = j' := by
  obtain ⟨⟨c, g⟩, hc, hg, ⟨η, hη, hgη⟩, hgE⟩ := j
  obtain ⟨⟨c', g'⟩, hc', hg', ⟨η', hη', hgη'⟩, hgE'⟩ := j'
  simp only at hle hjj' hη hη' hgη hgη' hgE hgE' hc hc'
  rcases Nat.lt_or_ge c c' with hlt | hge
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, c' = c + 1 + k := ⟨c' - (c + 1), by omega⟩
    have h1 := kashiwaraE_pow_mem_X_smul h i (c + 1) hjj'
    rw [map_sub, pow_add (kashiwaraF C i) (c + 1) k, Module.End.mul_apply,
      kashiwaraE_pow_kashiwaraF_pow_apply, pow_succ' (kashiwaraE C i) c, Module.End.mul_apply,
      kashiwaraE_pow_kashiwaraF_pow_apply] at h1
    have h2 := sub_mem hgE h1
    rw [sub_sub_cancel] at h2
    have h3 := kashiwaraE_pow_mem_X_smul h i k h2
    rw [kashiwaraE_pow_kashiwaraF_pow_apply] at h3
    exact ((mk_mem_crystalImage_iff C).mp (mk_mem_crystalImage_of_mem_globalBasis hg')).1 h3
  · obtain rfl : c = c' := le_antisymm hle hge
    have hηη' : η = η' := add_right_cancel (hη.trans hη'.symm)
    subst hηη'
    have h1 := kashiwaraE_pow_mem_X_smul h i c hjj'
    rw [map_sub, kashiwaraE_pow_kashiwaraF_pow_apply, kashiwaraE_pow_kashiwaraF_pow_apply] at h1
    have hdeg : η.degree ≤ r := by
      have h2 := congrArg Finsupp.degree hη
      rw [map_add, Finsupp.degree_single, hξ] at h2
      omega
    have h2 := hf.inj η hdeg (g - g') (sub_mem hg.1 hg'.1) (sub_mem hgη hgη') h1
      (by rw [map_sub, hg.2.2.1, hg'.2.2.1]; exact sub_mem hg.2.1 hg'.2.1)
    rw [sub_eq_zero] at h2
    subst h2
    rfl

/-- Two pairs of the ladder with `f̃_i^c g ≡ f̃_i^c' g'` modulo `q L(∞)` are equal. -/
theorem GlobalInv.eq_of_kashiwaraF_pow_sub_mem (h : IntegrableModule.RootForm.LoopOutput C) {r : ℕ}
    (hf : GlobalInv C r) (i : I) {ξ : I →₀ ℕ} (hξ : ξ.degree = r + 1) (j j' : lowerIndex C i ξ)
    (hjj' : (kashiwaraF C i ^ j.1.1) j.1.2 - (kashiwaraF C i ^ j'.1.1) j'.1.2 ∈
      (RatFunc.X : RatFunc ℚ) • crystalLattice C) : j = j' := by
  rcases Nat.le_total j.1.1 j'.1.1 with hle | hle
  · exact hf.eq_of_kashiwaraF_pow_sub_mem_of_le h i hξ j j' hle hjj'
  · refine (hf.eq_of_kashiwaraF_pow_sub_mem_of_le h i hξ j' j hle ?_).symm
    rw [← neg_sub]
    exact neg_mem hjj'

/-- **The ladder along `θ_i`.**  In weight `ξ` of height `r + 1` there is a family `G` of members
of the global basis of weight `ξ`, indexed by the pairs `(c, g)` of the ladder, such that:
`G (c, g)` differs from `θ_i^(c) g` by a combination over `ℚ[q, q⁻¹]` of deeper products and
conversely; `G (c, g)` is congruent to `f̃_i^c g` modulo `q L(∞)`; the classes of the
`G (c, g)` modulo `q L(∞)` are pairwise different members of `B(∞)`; and every monomial of
weight `ξ` outside `q L(∞)` and not sent into `q L(∞)` by `ẽ_i` is congruent to some
`G (c, g)`. -/
theorem GlobalInv.exists_ladder (h : IntegrableModule.RootForm.LoopOutput C) {r : ℕ} (hf : GlobalInv C r)
    (i : I) {ξ : I →₀ ℕ} (hξ : ξ.degree = r + 1) :
    ∃ G : lowerIndex C i ξ → LusztigAlgebraB C,
      (∀ j, G j ∈ globalBasis C) ∧ (∀ j, G j ∈ weightSpace C ξ) ∧
      (∀ j, G j - lowerProduct C i ξ j ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
        (lowerProduct C i ξ '' {j' | j.1.1 < j'.1.1})) ∧
      (∀ j, lowerProduct C i ξ j - G j ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
        (G '' {j' | j.1.1 < j'.1.1})) ∧
      (∀ j, G j - (kashiwaraF C i ^ j.1.1) j.1.2 ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∧
      Function.Injective (fun j => (Submodule.Quotient.mk (G j) : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • crystalLattice C)) ∧
      ∀ w : List I, LusztigFree.weight w = ξ →
        mono C w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C →
        kashiwaraE C i (mono C w) ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C →
        ∃ j, G j - mono C w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
  have hd : ∀ j : lowerIndex C i ξ, j.1.1 ≤ r + 1 := by
    intro j
    obtain ⟨-, -, ⟨η, hη, -⟩, -⟩ := j.2
    have h1 := congrArg Finsupp.degree hη
    rw [map_add, Finsupp.degree_single, hξ] at h1
    omega
  have hT : ∀ j : lowerIndex C i ξ,
      (bar C).toAddMonoidHom (lowerProduct C i ξ j) = lowerProduct C i ξ j := by
    intro j
    change bar C (_ * _) = _
    rw [map_mul, bar_dividedPower_theta, j.2.2.1.2.2.1]
    rfl
  obtain ⟨G, hG1, hG1', hG2, hG3, hG4⟩ := Crystal.exists_triangular_correction
    (bar C).toAddMonoidHom (fun a x => bar_smul C a x) (crystalLattice C)
    (fun j : lowerIndex C i ξ => j.1.1) hd (lowerProduct C i ξ)
    (fun j => (kashiwaraF C i ^ j.1.1) j.1.2) hT
    (fun j => kashiwaraF_pow_mem_crystalLattice C i _ j.2.2.1.2.1)
    (hf.lowerProduct_sub_mem i hξ)
  have hGT : ∀ j, G j - lowerProduct C i ξ j ∈
      Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range (lowerProduct C i ξ)) := fun j =>
    Submodule.span_mono (Set.image_subset_range _ _) (hG1 j)
  have hsub : ∀ (M : Submodule (laurentSubalgebra ℚ ℚ) (LusztigAlgebraB C)),
      (∀ j, lowerProduct C i ξ j ∈ M) → ∀ j, G j ∈ M := by
    intro M hM j
    have h1 : Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range (lowerProduct C i ξ)) ≤ M :=
      Submodule.span_le.mpr (by rintro _ ⟨j', rfl⟩; exact hM j')
    have h2 := add_mem (h1 (hGT j)) (hM j)
    rwa [sub_add_cancel] at h2
  have hGr : ∀ j, G j ∈ rationalForm C :=
    hsub (Subalgebra.toSubmodule (rationalForm C)) (lowerProduct_mem_rationalForm i ξ)
  have hGw : ∀ j, G j ∈ weightSpace C ξ :=
    hsub ((weightSpace C ξ).restrictScalars (laurentSubalgebra ℚ ℚ))
      (lowerProduct_mem_weightSpace i ξ)
  have hGB : ∀ j, (Submodule.Quotient.mk (G j) : LusztigAlgebraB C ⧸
      (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C := by
    intro j
    have h1 : (Submodule.Quotient.mk (G j) : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • crystalLattice C) =
        Submodule.Quotient.mk ((kashiwaraF C i ^ j.1.1) j.1.2) :=
      (Submodule.Quotient.eq _).mpr (hG4 j)
    rw [h1]
    exact mk_kashiwaraF_pow_mem_crystalImage h i _
      (mk_mem_crystalImage_of_mem_globalBasis j.2.2.1)
  refine ⟨G, fun j => (mem_globalBasis_iff C).mpr ⟨hGr j, hG3 j, hG2 j, hGB j⟩, hGw, hG1, hG1',
    hG4, ?_, ?_⟩
  · intro j j' hjj'
    have h1 : (Submodule.Quotient.mk (G j) : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • crystalLattice C) = Submodule.Quotient.mk (G j') := hjj'
    rw [Submodule.Quotient.eq] at h1
    refine hf.eq_of_kashiwaraF_pow_sub_mem h i hξ j j' ?_
    have h2 := sub_mem (add_mem h1 (hG4 j')) (hG4 j)
    convert h2 using 1
    abel
  · intro w hw hwq hwE
    have hmk : (Submodule.Quotient.mk (mono C w) : LusztigAlgebraB C ⧸
        (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∈ crystalImage C :=
      (mk_mem_crystalImage_iff C).mpr ⟨hwq, w, by rw [sub_self]; exact zero_mem _⟩
    obtain ⟨c, η, y, hη, hyη, hy, hyE, hyx, hc⟩ :=
      exists_kashiwaraF_pow_sub_mem h i (hw ▸ mono_mem_weightSpace C w) hmk
    obtain ⟨hy0, w', hyw'⟩ := (mk_mem_crystalImage_iff C).mp hy
    have hw'η : LusztigFree.weight w' = η := by
      by_contra hne
      exact hy0 (mem_X_smul_of_sub_mem h (Ne.symm hne) hyη (mono_mem_weightSpace C w') hyw')
    have hlen : w'.length ≤ r := by
      have h1 := congrArg Finsupp.degree hη
      rw [map_add, Finsupp.degree_single, hξ, ← hw'η, IntegrableModule.RootForm.degree_weight] at h1
      have := hc hwE
      omega
    have hw'q : mono C w' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
      intro hc'
      have h1 := add_mem hyw' hc'
      rw [sub_add_cancel] at h1
      exact hy0 h1
    obtain ⟨g, hg, hgη, hgw⟩ := hf.exists_mk w' hlen hw'q
    rw [hw'η] at hgη
    have hgy : g - y ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
      have h1 := sub_mem hgw hyw'
      rwa [sub_sub_sub_cancel_right] at h1
    have hgE : kashiwaraE C i g ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
      have h1 := h.kashiwaraE_mem_X_smul i hgy
      rw [map_sub] at h1
      have h2 := add_mem h1 hyE
      rwa [sub_add_cancel] at h2
    refine ⟨⟨(c, g), hc hwE, hg, ⟨η, hη, hgη⟩, hgE⟩, ?_⟩
    have h1 := hG4 ⟨(c, g), hc hwE, hg, ⟨η, hη, hgη⟩, hgE⟩
    have h2 := kashiwaraF_pow_mem_X_smul C i c hgy
    rw [map_sub] at h2
    have h3 := add_mem (add_mem h1 h2) hyx
    convert h3 using 1
    abel

/-- **The span of the ladder.**  In weight `ξ` of height `r + 1` there is a set `S` of members of
the global basis of weight `ξ`, all combinations of products `θ_i^(s) y` with `s ≥ 1`, such that:
`S` spans over `ℚ[q, q⁻¹]` every such combination of weight `ξ`; every monomial of weight `ξ`
outside `q L(∞)` and not sent into `q L(∞)` by `ẽ_i` is congruent to a member of `S`; and no
nonzero such combination of weight `ξ` lies in `q L(∞)` with bar image in `L(∞)`. -/
theorem GlobalInv.exists_lower (h : IntegrableModule.RootForm.LoopOutput C) {r : ℕ} (hf : GlobalInv C r)
    (i : I) {ξ : I →₀ ℕ} (hξ : ξ.degree = r + 1) :
    ∃ S : Set (LusztigAlgebraB C),
      S ⊆ globalBasis C ∩ (weightSpace C ξ : Set (LusztigAlgebraB C)) ∧
      S ⊆ (lowerForm C i 1 : Set (LusztigAlgebraB C)) ∧
      (∀ x ∈ lowerForm C i 1, x ∈ weightSpace C ξ →
        x ∈ Submodule.span (laurentSubalgebra ℚ ℚ) S) ∧
      (∀ w : List I, LusztigFree.weight w = ξ →
        mono C w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C →
        kashiwaraE C i (mono C w) ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C →
        ∃ G ∈ S, G - mono C w ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∧
      (∀ x ∈ lowerForm C i 1, x ∈ weightSpace C ξ →
        x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C → bar C x ∈ crystalLattice C → x = 0) := by
  obtain ⟨G, hG, hGw, hG1, hG1', hG4, hinj, hmono⟩ := hf.exists_ladder h i hξ
  have hGl : ∀ j, G j ∈ lowerForm C i 1 := by
    intro j
    have h1 : Submodule.span (laurentSubalgebra ℚ ℚ)
        (lowerProduct C i ξ '' {j' | j.1.1 < j'.1.1}) ≤ lowerForm C i 1 :=
      Submodule.span_le.mpr (by rintro _ ⟨j', -, rfl⟩; exact lowerProduct_mem_lowerForm i ξ j')
    have h2 := add_mem (h1 (hG1 j)) (lowerProduct_mem_lowerForm i ξ j)
    rwa [sub_add_cancel] at h2
  have hspan : ∀ x ∈ lowerForm C i 1, x ∈ weightSpace C ξ →
      x ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (Set.range G) := by
    intro x hx hxξ
    rw [Crystal.span_range_eq_of_sub_mem (fun j : lowerIndex C i ξ => j.1.1) _ G hG1 hG1']
    refine (Submodule.span_le.mpr ?_) (mem_lowerFormPart C i hx hxξ)
    rintro _ ⟨s, η, y, hs, hη, hy, hyη, rfl⟩
    exact Submodule.span_mono (Set.image_subset_range _ _)
      (hf.dividedPower_mul_mem_span i hξ s hs hη hy hyη)
  refine ⟨Set.range G, ?_, ?_, hspan, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    exact ⟨hG j, hGw j⟩
  · rintro _ ⟨j, rfl⟩
    exact hGl j
  · intro w hw hwq hwE
    obtain ⟨j, hj⟩ := hmono w hw hwq hwE
    exact ⟨G j, ⟨j, rfl⟩, hj⟩
  · intro x hx hxξ hxq hxb
    have hinj' : Function.Injective (fun j : lowerIndex C i ξ =>
        (⟨Submodule.Quotient.mk (G j), mk_mem_crystalImage_of_mem_globalBasis (hG j)⟩ :
          crystalImage C)) := fun j j' hjj' =>
      hinj (congrArg Subtype.val hjj')
    exact Crystal.eq_zero_of_mem_span (crystalLattice C) (bar C).toAddMonoidHom
      (fun a x => bar_smul C a x) G (fun j => (hG j).2.1) (fun j => (hG j).2.2.1)
      (h.isCrystalBasis.basis_indep.comp _ hinj') (hspan x hx hxξ) hxq hxb

end LusztigAlgebraB

end QuantumGroup
