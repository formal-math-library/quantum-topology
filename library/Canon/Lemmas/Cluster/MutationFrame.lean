import Canon.Lemmas.Cluster.Exchange
import Canon.Lemmas.Cluster.LeftFractions

/-!
# The toric frame of a mutated quantum seed

For a quantum seed `S` and an exchangeable index `i` this file builds the toric frame of the
mutation of `S` at `i` from the exchange binomial: the monomial of the part of an exponent
away from `i` times the power of the binomial, normalised by a power of the parameter. It
proves that the new monomials multiply by the rule of the quantum torus of the transported
form, that they are linearly independent, and that every element of the skew field is again a
left fraction of elements of their span.
-/

namespace Cluster

/-- Powers inherit commutation up to a unit scalar: if `x * y = c • (y * x)` in a skew field,
then `x ^ n * y = c ^ n • (y * x ^ n)` for every integer `n`. -/
theorem zpow_mul_of_mul_eq_smul {k : Type*} [CommRing k] {F : Type*} [DivisionRing F]
    [Algebra k F] {x y : F} {c : kˣ} (hx : x ≠ 0) (h : x * y = c • (y * x)) (n : ℤ) :
    x ^ n * y = c ^ n • (y * x ^ n) := by
  have hnat : ∀ m : ℕ, x ^ m * y = c ^ m • (y * x ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
        mul_assoc, ← pow_succ, ← pow_succ']
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using hnat m
  · have hm := hnat m
    have hxm : x ^ m ≠ 0 := pow_ne_zero m hx
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, eq_comm, inv_smul_eq_iff,
      ← mul_smul_comm, mul_inv_eq_iff_eq_mul₀ hxm, mul_assoc, eq_inv_mul_iff_mul_eq₀ hxm, hm,
      smul_mul_assoc]

namespace QuantumSeed

open Matrix

open scoped Pointwise

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- Integer powers of the exchange binomial at `i` commute, up to a power of the parameter, with
every monomial whose exponent vanishes at `i`. -/
theorem exch_zpow_mul_M (S : QuantumSeed v F ex) (i : ex) (n : ℤ) {α : ι → ℤ} (h : α i = 0) :
    S.exch i ^ n * S.M α = v ^ (2 * S.form (S.ePlus i) α * n) • (S.M α * S.exch i ^ n) := by
  rw [zpow_mul_of_mul_eq_smul (S.exch_ne_zero i) (S.exch_mul_M i h) n, ← zpow_mul]

/-- The exponent map of the mutation at `i`: the entry at `i` is traded for that multiple of
the first exponent vector of the exchange relation. -/
def mutE (S : QuantumSeed v F ex) (i : ex) (α : ι → ℤ) : ι → ℤ :=
  Function.update α (i : ι) 0 + α i • S.ePlus i

/-- The toric frame of the mutation at `i`: the monomial of the part of the exponent away from
`i` times the power of the exchange binomial, normalised by a power of the parameter. -/
noncomputable def mutM (S : QuantumSeed v F ex) (i : ex) (α : ι → ℤ) : F :=
  v ^ (-(α i * S.form (Function.update α (i : ι) 0) (S.ePlus i))) •
    (S.M (Function.update α (i : ι) 0) * S.exch i ^ α i)

/-- The mutated frame agrees with the old one on exponents vanishing at `i`. -/
theorem mutM_of_eq_zero (S : QuantumSeed v F ex) (i : ex) {α : ι → ℤ} (h : α i = 0) :
    S.mutM i α = S.M α := by
  have h2 : Function.update α (i : ι) 0 = α := by
    rw [← h]
    exact Function.update_eq_self _ _
  simp [mutM, h, h2]

/-- The mutated frame sends the basis vector of `i` to the exchange binomial. -/
theorem mutM_single (S : QuantumSeed v F ex) (i : ex) :
    S.mutM i (Pi.single (i : ι) 1) = S.exch i := by
  have h2 : Function.update (Pi.single (i : ι) 1 : ι → ℤ) (i : ι) 0 = 0 := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  simp [mutM, h2, S.form_zero_left, S.M_zero]

/-- The mutated frame multiplies by the rule of the quantum torus of the form transported by
the exponent map. -/
theorem mutM_mul (S : QuantumSeed v F ex) (i : ex) (α β : ι → ℤ) :
    S.mutM i α * S.mutM i β = v ^ S.form (S.mutE i α) (S.mutE i β) • S.mutM i (α + β) := by
  have hα : Function.update α (i : ι) 0 i = 0 := Function.update_self _ _ _
  have hβ : Function.update β (i : ι) 0 i = 0 := Function.update_self _ _ _
  have hadd : Function.update (α + β) (i : ι) 0 =
      Function.update α (i : ι) 0 + Function.update β (i : ι) 0 := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  have key : S.M (Function.update α (i : ι) 0) * S.exch i ^ α i *
      (S.M (Function.update β (i : ι) 0) * S.exch i ^ β i) =
      v ^ (2 * S.form (S.ePlus i) (Function.update β (i : ι) 0) * α i +
        S.form (Function.update α (i : ι) 0) (Function.update β (i : ι) 0)) •
      (S.M (Function.update α (i : ι) 0 + Function.update β (i : ι) 0) *
        S.exch i ^ (α i + β i)) := by
    rw [mul_assoc, ← mul_assoc (S.exch i ^ α i), S.exch_zpow_mul_M i _ hβ, smul_mul_assoc,
      mul_smul_comm, mul_assoc (S.M (Function.update β (i : ι) 0)),
      ← zpow_add₀ (S.exch_ne_zero i), ← mul_assoc, S.M_mul_M, smul_mul_assoc, smul_smul,
      ← zpow_add]
  simp only [mutM, mutE, hadd, Pi.add_apply]
  rw [smul_mul_smul_comm, key, smul_smul, smul_smul, ← zpow_add, ← zpow_add, ← zpow_add]
  congr 2
  simp only [S.form_add_left, S.form_add_right, S.form_smul_left, S.form_smul_right, S.form_self]
  rw [S.form_skew (S.ePlus i) (Function.update β (i : ι) 0)]
  ring

/-- A monomial of the mutated frame times a high power of the exchange binomial is a unit
multiple of an old monomial times a natural power of the exchange binomial. -/
theorem mutM_mul_exch_pow (S : QuantumSeed v F ex) (i : ex) (α : ι → ℤ) (N n : ℕ)
    (h : α i + N = n) :
    S.mutM i α * S.exch i ^ N =
      v ^ (-(α i * S.form (Function.update α (i : ι) 0) (S.ePlus i))) •
        (S.M (Function.update α (i : ι) 0) * S.exch i ^ n) := by
  rw [mutM, smul_mul_assoc, mul_assoc, ← zpow_natCast (S.exch i) N,
    ← zpow_add₀ (S.exch_ne_zero i), h, zpow_natCast]

/-- The monomials of the mutated frame are linearly independent. -/
theorem mutM_linearIndependent (S : QuantumSeed v F ex) (i : ex) :
    LinearIndependent k (S.mutM i) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg α₀ hα₀
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ α ∈ s, 0 ≤ α i + N := by
    refine ⟨s.sup (fun α => (-(α i)).toNat), fun α hα => ?_⟩
    have h := Finset.le_sup (f := fun α : ι → ℤ => (-(α i)).toNat) hα
    have h' : ((-(α i)).toNat : ℤ) ≤ (s.sup fun α => (-(α i)).toNat : ℕ) := by exact_mod_cast h
    omega
  have h1 : ∑ α ∈ s, g α • S.mutM i α * S.exch i ^ N = 0 := by
    rw [← Finset.sum_mul, hg, zero_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun α : ι → ℤ => α i)
    (t := s.image fun α : ι → ℤ => α i) (fun α hα => Finset.mem_image_of_mem _ hα)] at h1
  have hterm : ∀ α ∈ s, g α • S.mutM i α * S.exch i ^ N =
      (g α * (v ^ (-(α i * S.form (Function.update α (i : ι) 0) (S.ePlus i))) : kˣ)) •
        (S.M (Function.update α (i : ι) 0) * S.exch i ^ (α i + N).toNat) := by
    intro α hα
    rw [smul_mul_assoc, S.mutM_mul_exch_pow i α N (α i + N).toNat
      (Int.toNat_of_nonneg (hN α hα)).symm, Units.smul_def, smul_smul]
  have h2 := S.eq_zero_of_sum_eq_zero (s.image fun α : ι → ℤ => α i)
    (fun a => {β | β i = 0 - ((a + N).toNat : ℕ)})
    (by
      intro a ha b hb hab
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨α, hα, rfl⟩ := ha
      obtain ⟨β, hβ, rfl⟩ := hb
      have h3 := hN α hα
      have h4 := hN β hβ
      rw [Function.onFun, Set.disjoint_left]
      intro γ hγ hγ'
      simp only [Set.mem_ofPred_eq] at hγ hγ'
      apply hab
      omega)
    _ (by
      intro a ha
      refine Submodule.sum_mem _ fun α hα => ?_
      rw [Finset.mem_filter] at hα
      rw [hterm α hα.1, hα.2]
      exact Submodule.smul_mem _ _ (S.mul_exch_pow_mem_Mspan i 0 _
        (S.M_mem_Mspan (Function.update_self _ _ _))))
    h1 (α₀ i) (Finset.mem_image_of_mem _ hα₀)
  have h3 : (∑ α ∈ s.filter (fun α => α i = α₀ i),
      (g α * (v ^ (-(α i * S.form (Function.update α (i : ι) 0) (S.ePlus i))) : kˣ)) •
        S.M (Function.update α (i : ι) 0)) * S.exch i ^ (α₀ i + N).toNat = 0 := by
    rw [Finset.sum_mul, ← h2]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Finset.mem_filter] at hα
    rw [hterm α hα.1, hα.2, smul_mul_assoc]
  have h4 := (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ (S.exch_ne_zero i))
  have hinv : ∀ α ∈ s.filter (fun α => α i = α₀ i),
      Function.update (Function.update α (i : ι) 0) (i : ι) (α₀ i) = α := by
    intro α hα
    rw [Finset.mem_filter] at hα
    rw [Function.update_idem, ← hα.2]
    exact Function.update_eq_self _ _
  have h5 : ∑ β ∈ (s.filter (fun α => α i = α₀ i)).image (fun α => Function.update α (i : ι) 0),
      (g (Function.update β (i : ι) (α₀ i)) *
        (v ^ (-(α₀ i * S.form β (S.ePlus i))) : kˣ)) • S.M β = 0 := by
    rw [Finset.sum_image]
    · rw [← h4]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [hinv α hα, (Finset.mem_filter.mp hα).2]
    · intro α hα β hβ hαβ
      have := congrArg (fun γ => Function.update γ (i : ι) (α₀ i)) hαβ
      simpa only [hinv α hα, hinv β hβ] using this
  have h6 := (linearIndependent_iff'.mp S.M_linearIndependent) _ _ h5
    (Function.update α₀ (i : ι) 0)
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hα₀, rfl⟩))
  rw [hinv α₀ (Finset.mem_filter.mpr ⟨hα₀, rfl⟩)] at h6
  exact (Units.mul_left_eq_zero _).mp h6

/-- The span of the mutated frame contains `1`. -/
theorem one_mem_span_mutM (S : QuantumSeed v F ex) (i : ex) :
    (1 : F) ∈ Submodule.span k (Set.range (S.mutM i)) := by
  have h : S.mutM i 0 = 1 := by
    rw [S.mutM_of_eq_zero i (by simp), S.M_zero]
  exact h ▸ Submodule.subset_span ⟨0, rfl⟩

/-- The span of the mutated frame is closed under multiplication. -/
theorem mul_mem_span_mutM (S : QuantumSeed v F ex) (i : ex) (x y : F)
    (hx : x ∈ Submodule.span k (Set.range (S.mutM i)))
    (hy : y ∈ Submodule.span k (Set.range (S.mutM i))) :
    x * y ∈ Submodule.span k (Set.range (S.mutM i)) := by
  have key : Submodule.span k (Set.range (S.mutM i)) * Submodule.span k (Set.range (S.mutM i)) ≤
      Submodule.span k (Set.range (S.mutM i)) := by
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨α, rfl⟩, _, ⟨β, rfl⟩, rfl⟩
    change S.mutM i α * S.mutM i β ∈ _
    rw [S.mutM_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  exact key (Submodule.mul_mem_mul hx hy)

/-- The product of the exchange binomial at `i` and the old cluster variable at `i` is a
combination of two monomials whose exponents vanish at `i`. -/
theorem exch_mul_M_single (S : QuantumSeed v F ex) (i : ex) :
    S.exch i * S.M (Pi.single (i : ι) 1) =
      v ^ S.form (S.ePlus i) (Pi.single (i : ι) 1) • S.M (S.ePlus i + Pi.single (i : ι) 1) +
      v ^ S.form (S.eMinus i) (Pi.single (i : ι) 1) • S.M (S.eMinus i + Pi.single (i : ι) 1) := by
  rw [exch, add_mul, S.M_mul_M, S.M_mul_M]

/-- Every element of the skew field of a seed is a left fraction of elements of the span of
the mutated frame. -/
theorem mutM_fractions (S : QuantumSeed v F ex) (i : ex) (x : F) :
    ∃ a ∈ Submodule.span k (Set.range (S.mutM i)),
      ∃ b ∈ Submodule.span k (Set.range (S.mutM i)), a ≠ 0 ∧ x = a⁻¹ * b := by
  obtain ⟨D, hWD, hinv, hfrac⟩ := exists_subalgebra_of_left_common_multiple
    ((Submodule.span k (Set.range (S.mutM i))).toSubalgebra (S.one_mem_span_mutM i)
      (S.mul_mem_span_mutM i))
    (fun a ha b hb ha0 hb0 => exists_left_common_multiple_of_monomials _ (S.mutM i) rfl
      (S.mutM_linearIndependent i)
      (fun α β => ⟨((v ^ S.form (S.mutE i α) (S.mutE i β) : kˣ) : k), S.mutM_mul i α β⟩)
      ha hb ha0 hb0)
  have hmut : ∀ α, S.mutM i α ∈ D := fun α => hWD (Submodule.subset_span ⟨α, rfl⟩)
  have hzero : ∀ α : ι → ℤ, α i = 0 → S.M α ∈ D := fun α hα =>
    S.mutM_of_eq_zero i hα ▸ hmut α
  have hunit : ∀ (u : kˣ) (y : F), y ∈ D → u • y ∈ D := fun u y hy => D.smul_mem hy (u : k)
  have hsingle : S.M (Pi.single (i : ι) 1) ∈ D := by
    have h1 : S.M (Pi.single (i : ι) 1) = (S.exch i)⁻¹ * (S.exch i * S.M (Pi.single (i : ι) 1)) :=
      (inv_mul_cancel_left₀ (S.exch_ne_zero i) _).symm
    rw [h1, S.exch_mul_M_single]
    refine D.mul_mem (hinv _ (S.mutM_single i ▸ hmut _)) (D.add_mem (hunit _ _ (hzero _ ?_))
      (hunit _ _ (hzero _ ?_)))
    · simp [S.ePlus_self i]
    · simp [S.eMinus_self i]
  have hzpow : ∀ (y : F), y ∈ D → ∀ n : ℤ, y ^ n ∈ D := by
    intro y hy n
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast]
      exact D.pow_mem hy m
    · rw [zpow_neg, zpow_natCast]
      exact hinv _ (D.pow_mem hy m)
  have hM : ∀ α, S.M α ∈ D := by
    intro α
    have hα : α = Function.update α (i : ι) 0 + α i • (Pi.single (i : ι) 1 : ι → ℤ) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    rw [hα, S.M_add, ← S.M_zpow]
    exact hunit _ _ (D.mul_mem (hzero _ (Function.update_self _ _ _)) (hzpow _ hsingle _))
  have hspan : Submodule.span k (Set.range S.M) ≤ Subalgebra.toSubmodule D := by
    rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    exact hM α
  obtain ⟨a, ha, b, hb, -, rfl⟩ := S.M_fractions x
  exact hfrac _ (D.mul_mem (hinv _ (hspan ha)) (hspan hb))

end QuantumSeed

end Cluster
