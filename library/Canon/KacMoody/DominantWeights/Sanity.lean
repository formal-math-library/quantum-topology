import Canon.KacMoody.DominantWeights
import Canon.Crystal.WeightLattice
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
# Tests for the weight lattice and the dominant weights

The dominant weights are the linear forms whose values on the simple coroots are natural
numbers; they contain `0`, are closed under addition, and a weight and its negative are both
dominant only if the weight vanishes on all simple coroots. When the simple coroots form a
basis, the dominant weights are the combinations of the fundamental weights with natural
coefficients. Computed: type `A₁`, where the dominant weights are the natural multiples of the
fundamental weight; type `A₂`, where the sum of the fundamental weights is dominant and the
simple roots are weights that are not dominant; and a case in which the simple coroots do not
span, where the dominant weights are not a finitely generated monoid. For a weight lattice of
a Cartan datum the dominant weights of the library's `QuantumGroup.WeightLattice.IsDominant`
are recovered.
-/

namespace KacMoody

namespace DominantWeightsSanity

variable {ι h : Type*} [AddCommGroup h] [Module ℂ h]

/-! ### First properties -/

/-- A linear form is a dominant weight exactly when its value on every simple coroot is a
natural number. -/
theorem mem_dominantWeights_iff_nat (coroot : ι → h) (lam : Module.Dual ℂ h) :
    lam ∈ dominantWeights coroot ↔ ∀ i, ∃ n : ℕ, lam (coroot i) = n := by
  constructor
  · rintro ⟨hP, hpos⟩ i
    obtain ⟨n, hn⟩ := hP i
    have h0 := hpos i
    rw [hn, Complex.intCast_re] at h0
    have h1 : (0 : ℤ) ≤ n := by exact_mod_cast h0
    exact ⟨n.toNat, by rw [hn, ← Int.cast_natCast, Int.toNat_of_nonneg h1]⟩
  · intro hn
    refine ⟨fun i => ?_, fun i => ?_⟩
    · obtain ⟨n, hn⟩ := hn i
      exact ⟨n, by rw [hn, Int.cast_natCast]⟩
    · obtain ⟨n, hn⟩ := hn i
      rw [hn, Complex.natCast_re]
      exact Nat.cast_nonneg n

/-- Dominant weights are weights. -/
theorem dominantWeights_subset_weightLattice (coroot : ι → h) :
    dominantWeights coroot ⊆ weightLattice coroot :=
  fun _ hlam => hlam.1

/-- The weights form a subgroup of the dual space: `0` is a weight, and sums and negatives of
weights are weights. -/
theorem weightLattice_subgroup (coroot : ι → h) :
    (0 : Module.Dual ℂ h) ∈ weightLattice coroot ∧
      (∀ lam ∈ weightLattice coroot, ∀ mu ∈ weightLattice coroot, lam + mu ∈ weightLattice coroot) ∧
      ∀ lam ∈ weightLattice coroot, -lam ∈ weightLattice coroot := by
  refine ⟨fun i => ⟨0, by simp⟩, fun lam hlam mu hmu i => ?_, fun lam hlam i => ?_⟩
  · obtain ⟨n, hn⟩ := hlam i
    obtain ⟨m, hm⟩ := hmu i
    exact ⟨n + m, by rw [LinearMap.add_apply, hn, hm, Int.cast_add]⟩
  · obtain ⟨n, hn⟩ := hlam i
    exact ⟨-n, by rw [LinearMap.neg_apply, hn, Int.cast_neg]⟩

/-- The sum of two dominant weights is dominant. -/
theorem add_mem_dominantWeights (coroot : ι → h) {lam mu : Module.Dual ℂ h}
    (hlam : lam ∈ dominantWeights coroot) (hmu : mu ∈ dominantWeights coroot) :
    lam + mu ∈ dominantWeights coroot := by
  rw [mem_dominantWeights_iff_nat] at hlam hmu ⊢
  intro i
  obtain ⟨n, hn⟩ := hlam i
  obtain ⟨m, hm⟩ := hmu i
  exact ⟨n + m, by rw [LinearMap.add_apply, hn, hm, Nat.cast_add]⟩

/-- A weight and its negative are both dominant exactly when the weight vanishes on all simple
coroots. -/
theorem neg_mem_dominantWeights_iff (coroot : ι → h) (lam : Module.Dual ℂ h) :
    lam ∈ dominantWeights coroot ∧ -lam ∈ dominantWeights coroot ↔ ∀ i, lam (coroot i) = 0 := by
  simp only [mem_dominantWeights_iff_nat]
  constructor
  · rintro ⟨h1, h2⟩ i
    obtain ⟨n, hn⟩ := h1 i
    obtain ⟨m, hm⟩ := h2 i
    rw [LinearMap.neg_apply, hn] at hm
    have h3 : ((n + m : ℕ) : ℂ) = 0 := by rw [Nat.cast_add, ← hm]; ring
    have h4 : n + m = 0 := by exact_mod_cast h3
    rw [hn, show n = 0 by omega, Nat.cast_zero]
  · intro h0
    exact ⟨fun i => ⟨0, by rw [h0 i, Nat.cast_zero]⟩,
      fun i => ⟨0, by rw [LinearMap.neg_apply, h0 i, neg_zero, Nat.cast_zero]⟩⟩

/-- When the simple coroots form a basis of `h`, the dominant weights are the combinations
with natural coefficients of the fundamental weights, the linear forms dual to the simple
coroots. -/
theorem mem_dominantWeights_basis_iff [Fintype ι] (b : Module.Basis ι ℂ h)
    (lam : Module.Dual ℂ h) :
    lam ∈ dominantWeights b ↔ ∃ n : ι → ℕ, lam = ∑ i, n i • b.coord i := by
  rw [mem_dominantWeights_iff_nat]
  constructor
  · intro hn
    choose n hn using hn
    refine ⟨n, b.ext fun j => ?_⟩
    rw [hn j, LinearMap.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · rintro ⟨n, rfl⟩ j
    refine ⟨n j, ?_⟩
    rw [LinearMap.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj

/-! ### Type `A₁` -/

/-- In type `A₁`, with `h = ℂ` and the simple coroot `1`, the weight `0` is dominant. -/
theorem zero_mem_dominantWeights_a1 :
    (0 : Module.Dual ℂ ℂ) ∈ dominantWeights (fun _ : Unit => (1 : ℂ)) :=
  (mem_dominantWeights_iff_nat _ _).2 fun _ => ⟨0, by simp⟩

/-- In type `A₁` the dominant weights are the natural multiples of the fundamental weight, the
identity of `ℂ`. -/
theorem mem_dominantWeights_a1_iff (lam : Module.Dual ℂ ℂ) :
    lam ∈ dominantWeights (fun _ : Unit => (1 : ℂ)) ↔
      ∃ n : ℕ, lam = n • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
  rw [mem_dominantWeights_iff_nat]
  constructor
  · intro hn
    obtain ⟨n, hn⟩ := hn ()
    refine ⟨n, LinearMap.ext_ring ?_⟩
    rw [hn]
    simp
  · rintro ⟨n, rfl⟩ _
    exact ⟨n, by simp⟩

/-- In type `A₁` half of the fundamental weight is not a weight, hence not a dominant
weight, although its value on the simple coroot is positive. -/
theorem half_notMem_dominantWeights_a1 :
    (2⁻¹ : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ∉ dominantWeights (fun _ : Unit => (1 : ℂ)) := by
  rw [mem_dominantWeights_iff_nat]
  intro hn
  obtain ⟨n, hn⟩ := hn ()
  have h1 : (2⁻¹ : ℂ) = n := by simpa using hn
  have h2 : ((2 * n : ℕ) : ℂ) = 1 := by rw [Nat.cast_mul, ← h1]; norm_num
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- In type `A₁` the simple root's negative, the linear form `-2`, is a weight that is not
dominant. -/
theorem neg_two_mem_weightLattice_a1 :
    (-2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ∈ weightLattice (fun _ : Unit => (1 : ℂ)) ∧
      (-2 : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) ∉ dominantWeights (fun _ : Unit => (1 : ℂ)) := by
  refine ⟨fun _ => ⟨-2, by simp⟩, fun hmem => ?_⟩
  have h1 := hmem.2 ()
  simp at h1
  linarith

/-! ### Type `A₂` -/

/-- In type `A₂`, with `h = ℂ²` and the simple coroots the two basis vectors, the sum `ρ` of
the two fundamental weights is dominant. -/
theorem rho_mem_dominantWeights_a2 :
    ((LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) + LinearMap.proj 1) ∈
      dominantWeights (fun i : Fin 2 => (Pi.single i 1 : Fin 2 → ℂ)) := by
  rw [mem_dominantWeights_iff_nat]
  intro i
  fin_cases i
  · exact ⟨1, by simp⟩
  · exact ⟨1, by simp⟩

/-- In type `A₂` the simple root `α₁`, with the values `2` and `-1` on the simple coroots, is a
weight that is not dominant. -/
theorem simpleRoot_notMem_dominantWeights_a2 :
    ((2 : ℂ) • (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) - LinearMap.proj 1) ∈
        weightLattice (fun i : Fin 2 => (Pi.single i 1 : Fin 2 → ℂ)) ∧
      ((2 : ℂ) • (LinearMap.proj 0 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) - LinearMap.proj 1) ∉
        dominantWeights (fun i : Fin 2 => (Pi.single i 1 : Fin 2 → ℂ)) := by
  refine ⟨fun i => ?_, fun hmem => ?_⟩
  · fin_cases i
    · exact ⟨2, by simp⟩
    · exact ⟨-1, by simp⟩
  · have h1 := hmem.2 1
    simp at h1
    linarith

/-! ### Simple coroots that do not span -/

/-- When the simple coroots do not span `h`, as for an affine Kac–Moody algebra, the weight
lattice is not finitely generated: with `h = ℂ²` and the single simple coroot `(1, 0)`, every
complex multiple of the second coordinate is a dominant weight. -/
theorem smul_proj_mem_dominantWeights (z : ℂ) :
    (z • (LinearMap.proj 1 : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)) ∈
      dominantWeights (fun _ : Unit => (Pi.single 0 1 : Fin 2 → ℂ)) :=
  (mem_dominantWeights_iff_nat _ _).2 fun _ => ⟨0, by simp⟩

/-! ### Weight lattices of a Cartan datum -/

/-- For a weight lattice of a Cartan datum with finitely many simple roots, a weight is
dominant in the sense of `QuantumGroup.WeightLattice.IsDominant` exactly when the linear form
on `ℂ^I` with the coefficients `⟨h_i, λ⟩` is a dominant weight for the simple coroots given by
the basis vectors. -/
theorem isDominant_iff_mem_dominantWeights {I : Type*} [Fintype I] [DecidableEq I]
    {C : QuantumGroup.CartanDatum I} {P : Type*} [AddCommGroup P]
    (W : QuantumGroup.WeightLattice C P) (lam : P) :
    W.IsDominant lam ↔
      (∑ i, (W.coroot i lam : ℂ) • (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ)) ∈
        dominantWeights (fun i : I => (Pi.single i 1 : I → ℂ)) := by
  have key : ∀ j, (∑ i, (W.coroot i lam : ℂ) • (LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ))
      (Pi.single j 1) = (W.coroot j lam : ℂ) := by
    intro j
    rw [LinearMap.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  constructor
  · intro hdom
    refine ⟨fun j => ⟨W.coroot j lam, key j⟩, fun j => ?_⟩
    rw [key j, Complex.intCast_re]
    exact_mod_cast hdom j
  · rintro ⟨-, hpos⟩ j
    have h1 := hpos j
    rw [key j, Complex.intCast_re] at h1
    exact_mod_cast h1

end DominantWeightsSanity

end KacMoody
