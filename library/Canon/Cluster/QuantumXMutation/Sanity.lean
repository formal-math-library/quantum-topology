import Canon.Cluster.QuantumXMutation
import Canon.Lemmas.Cluster.SeedCoordinates
import Canon.Lemmas.Cluster.SeedMutation

/-!
# Tests for the quantum mutation of cluster X-coordinates

The first part tests the cluster coordinates of a seed: they are not zero and satisfy the
relations `X i * X j = q ^ (2 * ε̂ i j) • (X j * X i)` of the quantum torus, where
`ε̂ i j = ε i j / d j` is the matrix of the form; they determine the exchange matrix and the
basis of the lattice, so that no choice is hidden in the notion; the notion does not depend on
the labelling; the generators of the skew field of fractions of the quantum torus of a matrix
are the cluster coordinates of a seed for every choice of multipliers; the constant family `1`
is not a family of cluster coordinates, and neither are the two generators in the wrong order.

The second part proves what the notion gives in general: the coordinates are not zero, and the
lattices have finite rank; the multiplier of the direction divides the entries of its column, and the coordinates commute with
the coordinate of the direction up to the powers `q_k ^ (2 * ε i k)`; for a multiplier `1` the
parameter `q_k` is `q`; the values for small entries of the exchange matrix; the classical
limit; the quantum mutation is unique, its inverse is the quantum mutation of the mutated seed,
and mutating twice gives the coordinates back; the images are fixed by the anti-involution
inverting `q_k`, the quantum mutation commutes with such anti-involutions, and they exist; the
formula for a nonnegative entry is the conjugate of a monomial by the quantum dilogarithm; for
an entry `-1` the coordinate is moved; between the cluster coordinates of any seed and of a
mutated seed there is exactly one quantum mutation; the notion does not depend on the
labelling; for multipliers `1` it is the quantum mutation of a skew-symmetric matrix; and the
formulas alone do not make a quantum mutation: the identity takes the values of the formulas on
the family of the images of the mutated coordinates, which are not cluster coordinates.

The third part is the picture of the source: the mutated seed lives in the lattice of the seed,
with the basis `e' i = e i + [ε i k]₊ e k`, `e' k = -e k`, and there an automorphism of the one
skew field is a quantum mutation exactly when it is conjugation by the quantum dilogarithm of
`X k` with the parameter `q_k`; exactly one exists, for every seed with a rational form `ω / N`.
Only the multiplier of the direction enters, so the seeds whose frozen vectors have fractional
entries `ε i j` among themselves are covered, with an example.

The fourth part has two relations between quantum mutations with multipliers `1`: those in two
directions `i`, `j` with `ε i j = 0` commute, and the pentagon relation: five quantum mutations
of a seed of type `A₂`, alternately in the two directions, compose to the exchange of the two
coordinates.

The fifth part is the example of rank two on the lattice `ℤ × ℤ`, and the sixth the seed of
type `B₂` on this lattice over the rational numbers, with `q = 4` and `q_k = 2`.

The seventh part has the general examples.  For every skew-symmetric matrix and every direction,
the quantum mutation of Fock and Goncharov, built from the quantum dilogarithm, is a quantum
mutation in the sense of the notion with all multipliers `1`, and the only one.  For every seed
with multipliers, every direction and every root `q_k` there is a mutated seed and a quantum
mutation.  This holds in particular for the scalars of the source, the Laurent polynomials in a
formal variable `t` with `q_k = t` and `q = t ^ d k`.  The seed of type `B₂`, with multipliers `2`
and `1`, is mutated in both directions, and two square roots of `q` give two different quantum
mutations.  The flip of an edge of the once-punctured torus has both formulas in one seed.  The
identity is not a quantum mutation, a symmetric matrix has none, and neither has a matrix with the
wrong multipliers.

The eighth part is about seeds whose form is not integral: `q_k ^ d k = t ^ N`, `q_k` is a power
of `t` if `d k` divides `N`, scaling the form and the multipliers changes nothing, and the seed
with `(e 0, e 1) = 1 / 2` has exactly one quantum mutation, with `q_k = q ^ (1 / 2)`.
-/

namespace Cluster

namespace QuantumXMutationSanity

open Matrix XMutationModel Skein.QuantumTorus

section Seed

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*}
  {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {q : Rˣ} {d : ι → ℕ} {ε : Matrix ι ι ℤ} {X : ι → FractionField R q ω}

/-- The cluster coordinates of a seed are not zero. -/
theorem seedCoordinates_ne_zero (h : IsSeedCoordinates q d ε X) (i : ι) : X i ≠ 0 := by
  obtain ⟨-, b, -, hX⟩ := h
  rw [hX i]
  exact (FractionField.isTwisted_toFractionField_e (R := R) q ω).ne_zero _

/-- The relations of the cluster coordinates of a seed with positive multipliers and a
skew-symmetrizable exchange matrix: `X i * X j = q ^ (2 * ε̂ i j) • (X j * X i)`, where
`ε̂ i j = ε i j / d j` is the matrix of the form in the basis. -/
theorem seedCoordinates_mul_comm (h : IsSeedCoordinates q d ε X) (hd : ∀ i, 0 < d i)
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) {G : Matrix ι ι ℤ}
    (hG : ∀ i j, G i j * d j = ε i j) (i j : ι) :
    X i * X j = ((q ^ (2 * G i j) : Rˣ) : R) • (X j * X i) :=
  (h.isXChart hd hε hG).1 i j

/-- With all multipliers `1` the relations are `X i * X j = q ^ (2 * ε i j) • (X j * X i)`. -/
theorem seedCoordinates_mul_comm_one (h : IsSeedCoordinates q 1 ε X)
    (hε : ∀ i j, ε i j = -ε j i) (i j : ι) :
    X i * X j = ((q ^ (2 * ε i j) : Rˣ) : R) • (X j * X i) :=
  seedCoordinates_mul_comm h (fun _ => one_pos) (by simpa using hε) (by simp) i j

/-- The cluster coordinates generate the skew field: a subfield that contains the scalars and
the coordinates is everything. -/
theorem seedCoordinates_closure (h : IsSeedCoordinates q d ε X) (hd : ∀ i, 0 < d i)
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) :
    Subfield.closure (Set.range (algebraMap R (FractionField R q ω)) ∪ Set.range X) = ⊤ := by
  obtain ⟨G, hG⟩ := h.exists_mul_eq
  exact (h.isXChart hd hε hG).2.2

/-- The cluster coordinates and the multipliers determine the exchange matrix. -/
theorem seedCoordinates_matrix_eq {ε₂ : Matrix ι ι ℤ} (h : IsSeedCoordinates q d ε X)
    (h₂ : IsSeedCoordinates q d ε₂ X) : ε = ε₂ :=
  h.matrix_eq h₂

/-- The notion does not depend on the labelling: cluster coordinates relabelled along a
bijection of the index sets are cluster coordinates for the relabelled matrix and
multipliers. -/
theorem seedCoordinates_relabel {ι' : Type*} (σ : ι' ≃ ι) (h : IsSeedCoordinates q d ε X) :
    IsSeedCoordinates q (d ∘ σ) (ε.submatrix σ σ) (X ∘ σ) := by
  obtain ⟨hfin, b, hb, hX⟩ := h
  refine ⟨Finite.of_equiv ι σ.symm, b.reindex σ.symm, fun i j => ?_, fun i => ?_⟩
  · rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      Function.comp_apply, hb, submatrix_apply]
  · rw [Function.comp_apply, hX, Module.Basis.reindex_apply, Equiv.symm_symm]

/-- The constant family `1` is not a family of cluster coordinates: the vectors of a basis are
not zero. -/
theorem not_isSeedCoordinates_one [Nonempty ι] :
    ¬ IsSeedCoordinates q d ε fun _ : ι => (1 : FractionField R q ω) := by
  rintro ⟨-, b, -, hX⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 : toFractionField (R := R) q ω (e q ω 0) = toFractionField q ω (e q ω (b i)) := by
    rw [← hX i, e_zero, map_one]
  exact b.ne_zero i (toFractionField_e_injective (R := R) q ω h1).symm

/-- The basis of the lattice in the notion of cluster coordinates of a seed is unique: the
coordinates determine the basis vectors, so that no choice is hidden in the notion. -/
theorem existsUnique_basis (h : IsSeedCoordinates q d ε X) :
    ∃! b : Module.Basis ι ℤ Λ, (∀ i j, ω (b i) (b j) * d j = ε i j) ∧
      ∀ i, X i = toFractionField q ω (e q ω (b i)) := by
  obtain ⟨-, b, hb, hX⟩ := h
  refine ⟨b, ⟨hb, hX⟩, fun b₂ h₂ => Module.Basis.eq_of_apply_eq fun i => ?_⟩
  exact toFractionField_e_injective q ω ((h₂.2 i).symm.trans (hX i))

/-- Cluster coordinates of a seed are pairwise distinct. -/
theorem injective_of_isSeedCoordinates (h : IsSeedCoordinates q d ε X) :
    Function.Injective X := by
  obtain ⟨-, b, -, hX⟩ := h
  intro i j hij
  rw [hX i, hX j] at hij
  exact b.injective (toFractionField_e_injective q ω hij)

end Seed

section SeedModel

variable {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- The generators of the skew field of fractions of the quantum torus of a matrix `ε̂` are the
cluster coordinates of a seed, for every choice of multipliers `d`, with exchange matrix
`ε i j = ε̂ i j * d j`. -/
theorem isSeedCoordinates_xCoord {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    (G : Matrix ι ι ℤ) :
    IsSeedCoordinates q d (Matrix.of fun i j => G i j * d j) (xCoord (R := R) q G) :=
  Cluster.isSeedCoordinates_xCoord q d fun _ _ => rfl

/-- The two generators of the quantum torus of the matrix `(0, n; -n, 0)` in the wrong order are
cluster coordinates for the opposite matrix, and so for the matrix itself only if `n = 0`. -/
theorem isSeedCoordinates_swap_iff (n : ℤ) :
    IsSeedCoordinates q 1 !![0, n; -n, 0]
      (xCoord (R := R) q !![0, n; -n, 0] ∘ Equiv.swap 0 1) ↔ n = 0 := by
  have h1 : IsSeedCoordinates q 1 !![0, -n; n, 0]
      (xCoord (R := R) q !![0, n; -n, 0] ∘ Equiv.swap 0 1) := by
    have h2 := seedCoordinates_relabel (Equiv.swap (0 : Fin 2) 1)
      (Cluster.isSeedCoordinates_xCoord (R := R) q (1 : Fin 2 → ℕ)
        (ε := !![0, n; -n, 0]) (G := !![0, n; -n, 0]) (by simp))
    have h3 : (!![0, n; -n, 0] : Matrix (Fin 2) (Fin 2) ℤ).submatrix (Equiv.swap 0 1)
        (Equiv.swap 0 1) = !![0, -n; n, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rwa [h3] at h2
  constructor
  · intro h
    have h4 := congrFun (congrFun (seedCoordinates_matrix_eq h h1) 0) 1
    simp only [of_apply, cons_val', cons_val_one, cons_val_zero] at h4
    omega
  · rintro rfl
    simpa using h1

end SeedModel

section General

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} [DecidableEq ι]
  {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ}
  {q qk : Rˣ} {d : ι → ℕ} {ε : Matrix ι ι ℤ} {k : ι}
  {X : ι → FractionField R q ω} {X' : ι → FractionField R q ω'}
  {μ : FractionField R q ω' ≃ₐ[R] FractionField R q ω}

/-- The cluster coordinates of the two seeds of a quantum mutation are not zero. -/
theorem coordinate_ne_zero {N : ℕ} (h : IsQuantumXMutation N q d ε k qk X X' μ) (i : ι) :
    X i ≠ 0 ∧ X' i ≠ 0 :=
  ⟨seedCoordinates_ne_zero h.2.2.2.2.1 i, seedCoordinates_ne_zero h.2.2.2.2.2.1 i⟩

/-- The lattices of the two seeds of a quantum mutation have finite rank. -/
theorem finite_lattice {N : ℕ} (h : IsQuantumXMutation N q d ε k qk X X' μ) :
    Module.Finite ℤ Λ ∧ Module.Finite ℤ Λ' := by
  obtain ⟨hfin, b, -⟩ := h.2.2.2.2.1
  obtain ⟨-, b', -⟩ := h.2.2.2.2.2.1
  exact ⟨.of_basis b, .of_basis b'⟩

/-- If the multiplier of the direction is `1`, the parameter `q_k` is `q`. -/
theorem root_eq_of_multiplier_eq_one (h : IsQuantumXMutation 1 q d ε k qk X X' μ)
    (hk : d k = 1) : qk = q := by
  have h1 := h.one_left.2.1
  rwa [hk, pow_one] at h1

/-- The multiplier of the direction divides the entries of its column of the exchange matrix,
as `ε i k = (e i, e k) * d k` for an integer-valued form. -/
theorem multiplier_dvd (h : IsQuantumXMutation 1 q d ε k qk X X' μ) (i : ι) :
    (d k : ℤ) ∣ ε i k := by
  obtain ⟨G, hG⟩ := h.one_left.2.2.2.1.exists_mul_eq
  exact ⟨G i k, by rw [← hG i k, mul_comm]⟩

/-- The parameter `q_k` is a root of `q` of order `d k`, where `q` is the power `t ^ N` of the
parameter `t` of the quantum tori. -/
theorem root_pow {N : ℕ} (h : IsQuantumXMutation N q d ε k qk X X' μ) : qk ^ d k = q ^ N :=
  h.2.2.1 (d k) N (mul_comm _ _)

/-- If the multiplier of the direction divides `N`, the parameter `q_k` is the power `N / d k`
of `t`. -/
theorem root_eq_pow_div {N : ℕ} (h : IsQuantumXMutation N q d ε k qk X X' μ) (hk : d k ∣ N) :
    qk = q ^ (N / d k) := by
  simpa using h.2.2.1 1 (N / d k) (by rw [one_mul, Nat.div_mul_cancel hk])

/-- The powers of `q_k` and of `t` agree for all integer exponents that stand for one rational
power of `q`. -/
theorem root_zpow {N : ℕ} (h : IsQuantumXMutation N q d ε k qk X X' μ) {a b : ℤ}
    (hab : a * N = b * d k) : qk ^ a = q ^ b :=
  zpow_eq_zpow_of_root h.1 (h.2.1 k) h.2.2.1 hab

/-- The coordinates commute with the coordinate of the direction up to a power of `q_k`:
`X i * X k = q_k ^ (2 * ε i k) • (X k * X i)`, the relation behind the formulas; for every `N`
it is the relation `X i * X k = q ^ (2 (e i, e k)) • (X k * X i)` of the form `ω / N`. -/
theorem mul_comm_direction {N : ℕ} (h : IsQuantumXMutation N q d ε k qk X X' μ) (i : ι) :
    X i * X k = ((qk ^ (2 * ε i k) : Rˣ) : R) • (X k * X i) := by
  obtain ⟨G, hG⟩ := h.2.2.2.2.1.exists_mul_eq
  have h1 := seedCoordinates_mul_comm h.2.2.2.2.1 h.2.1 (fun a b => by
    have h2 := h.2.2.2.1 a b
    simp only [Matrix.smul_apply, nsmul_eq_mul]
    linear_combination (N : ℤ) * h2) hG i k
  have h3 := hG i k
  rw [Matrix.smul_apply, nsmul_eq_mul] at h3
  rwa [root_zpow h (b := 2 * G i k) (by linear_combination -2 * h3)]

/-- The exchange matrix of a quantum mutation vanishes on the diagonal. -/
theorem diag_eq_zero {N : ℕ} (h : IsQuantumXMutation N q d ε k qk X X' μ) (i : ι) :
    ε i i = 0 := by
  have h1 := h.2.2.2.1 i i
  have h2 : (0 : ℤ) < d i := by exact_mod_cast h.2.1 i
  have h3 : ε i i * d i = 0 := by omega
  exact (mul_eq_zero.1 h3).resolve_right h2.ne'

/-- A coordinate whose entry `ε i k` is zero is sent to the same coordinate: the two formulas
agree where both apply. -/
theorem map_of_eq_zero {N : ℕ} (h : IsQuantumXMutation N q d ε k qk X X' μ) {i : ι} (hi : i ≠ k)
    (h0 : ε i k = 0) : μ (X' i) = X i := by
  simpa [h0] using (h.2.2.2.2.2.2.2 i hi).1 h0.le

/-- For `ε i k = -1` the mutated coordinate is sent to `X i * (1 + q_k X k)`. -/
theorem map_of_eq_neg_one {N : ℕ} (h : IsQuantumXMutation N q d ε k qk X X' μ) {i : ι} (hi : i ≠ k)
    (h1 : ε i k = -1) : μ (X' i) = X i * (1 + (qk : R) • X k) := by
  simpa [h1] using (h.2.2.2.2.2.2.2 i hi).1 (by rw [h1]; decide)

/-- For `ε i k = 1` the mutated coordinate is sent to `X i * (1 + q_k (X k)⁻¹)⁻¹`. -/
theorem map_of_eq_one {N : ℕ} (h : IsQuantumXMutation N q d ε k qk X X' μ) {i : ι} (hi : i ≠ k)
    (h1 : ε i k = 1) : μ (X' i) = X i * (1 + (qk : R) • (X k)⁻¹)⁻¹ := by
  simpa [h1] using (h.2.2.2.2.2.2.2 i hi).2 (by rw [h1]; decide)

/-- For `ε i k = -2` the mutated coordinate is sent to
`X i * ((1 + q_k X k) (1 + q_k ^ 3 X k))`. -/
theorem map_of_eq_neg_two {N : ℕ} (h : IsQuantumXMutation N q d ε k qk X X' μ) {i : ι} (hi : i ≠ k)
    (h2 : ε i k = -2) :
    μ (X' i) = X i * ((1 + (qk : R) • X k) * (1 + (qk : R) ^ 3 • X k)) := by
  have hr : List.range 2 = [0, 1] := rfl
  simpa [h2, hr] using (h.2.2.2.2.2.2.2 i hi).1 (by rw [h2]; decide)

/-- For `ε i k = 2` the mutated coordinate is sent to
`X i * ((1 + q_k (X k)⁻¹) (1 + q_k ^ 3 (X k)⁻¹))⁻¹`. -/
theorem map_of_eq_two {N : ℕ} (h : IsQuantumXMutation N q d ε k qk X X' μ) {i : ι} (hi : i ≠ k)
    (h2 : ε i k = 2) :
    μ (X' i) = X i * ((1 + (qk : R) • (X k)⁻¹) * (1 + (qk : R) ^ 3 • (X k)⁻¹))⁻¹ := by
  have hr : List.range 2 = [0, 1] := rfl
  simpa [h2, hr] using (h.2.2.2.2.2.2.2 i hi).2 (by rw [h2]; decide)

/-- The classical limit of the skew fields: for `q = 1` the skew field of the cluster
coordinates of a quantum mutation is commutative. -/
theorem mul_comm_of_one {X : ι → FractionField R (1 : Rˣ) ω}
    {X' : ι → FractionField R (1 : Rˣ) ω'}
    {μ : FractionField R (1 : Rˣ) ω' ≃ₐ[R] FractionField R (1 : Rˣ) ω}
    (h : IsQuantumXMutation 1 (1 : Rˣ) d ε k qk X X' μ) (x y : FractionField R (1 : Rˣ) ω) :
    x * y = y * x := by
  obtain ⟨G, hG⟩ := h.one_left.2.2.2.1.exists_mul_eq
  exact XChart.mul_comm_of_isXChart_one (h.one_left.2.2.2.1.isXChart h.one_left.1 h.one_left.2.2.1 hG) x y

/-- The classical limit for a nonpositive entry: for `q = 1` and `q_k = 1` the mutated
coordinate is sent to `X i * (1 + X k) ^ (-ε i k)`, the mutation formula of cluster
X-coordinates. -/
theorem classical_of_nonpos {X : ι → FractionField R (1 : Rˣ) ω}
    {X' : ι → FractionField R (1 : Rˣ) ω'}
    {μ : FractionField R (1 : Rˣ) ω' ≃ₐ[R] FractionField R (1 : Rˣ) ω}
    (h : IsQuantumXMutation 1 (1 : Rˣ) d ε k 1 X X' μ) {i : ι} (hi : i ≠ k) (hε : ε i k ≤ 0) :
    μ (X' i) = X i * (1 + X k) ^ (-ε i k) := by
  have h1 := (h.one_left.2.2.2.2.2.2 i hi).1 hε
  rw [h1, ← Int.ofNat_natAbs_of_nonpos hε, zpow_natCast]
  simp

/-- The classical limit for a nonnegative entry: for `q = 1` and `q_k = 1` the mutated
coordinate is sent to `X i * (1 + (X k)⁻¹) ^ (-ε i k)`, the mutation formula of cluster
X-coordinates. -/
theorem classical_of_nonneg {X : ι → FractionField R (1 : Rˣ) ω}
    {X' : ι → FractionField R (1 : Rˣ) ω'}
    {μ : FractionField R (1 : Rˣ) ω' ≃ₐ[R] FractionField R (1 : Rˣ) ω}
    (h : IsQuantumXMutation 1 (1 : Rˣ) d ε k 1 X X' μ) {i : ι} (hi : i ≠ k) (hε : 0 ≤ ε i k) :
    μ (X' i) = X i * (1 + (X k)⁻¹) ^ (-ε i k) := by
  have h1 := (h.one_left.2.2.2.2.2.2 i hi).2 hε
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hε
  rw [h1, hm, zpow_neg, zpow_natCast]
  simp

omit [CommRing R] [IsDomain R] in
/-- The mutation of a skew-symmetrizable matrix is skew-symmetrizable with the same
multipliers. -/
theorem symmetrizable_matrixMutation (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (k i j : ι) :
    matrixMutation id ε k i j * d i = -(matrixMutation id ε k j i * d j) := by
  by_cases h : i = k ∨ j = k
  · rw [matrixMutation_of_eq id _ k i j h, matrixMutation_of_eq id _ k j i h.symm]
    linear_combination -hε i j
  · rw [not_or] at h
    rw [matrixMutation_of_ne id _ k i j h.1 h.2, matrixMutation_of_ne id _ k j i h.2 h.1]
    simp only [id]
    have e : ∀ a, max (ε a k) 0 * (d a : ℤ) = max (-ε k a) 0 * d k := fun a => by
      rw [max_mul_of_nonneg _ _ (Int.natCast_nonneg _),
        max_mul_of_nonneg _ _ (Int.natCast_nonneg _), zero_mul, zero_mul]
      congr 1
      linear_combination hε a k
    linear_combination hε i j + ε k j * e i + ε k i * e j + max (-ε k j) 0 * hε i k +
      max (-ε k i) 0 * hε j k

/-- The quantum mutation is unique, for every denominator `N` of the form: two isomorphisms that
are quantum mutations for the same cluster coordinates and the same parameter are equal, as the
mutated coordinates generate their skew field. -/
theorem unique {N : ℕ} {μ' : FractionField R q ω' ≃ₐ[R] FractionField R q ω}
    (h : IsQuantumXMutation N q d ε k qk X X' μ) (h' : IsQuantumXMutation N q d ε k qk X X' μ') :
    μ = μ' := by
  obtain ⟨-, hd, -, hs, -, hX', hk, hf⟩ := h
  obtain ⟨-, -, -, -, -, -, hk', hf'⟩ := h'
  obtain ⟨G', hG'⟩ := hX'.exists_mul_eq
  obtain ⟨hfin, b, hb, hbX⟩ := hX'
  have hskew' : ∀ i j, (N • matrixMutation id ε k) i j * d i =
      -((N • matrixMutation id ε k) j i * d j) := fun i j => by
    simp only [Matrix.smul_apply, nsmul_eq_mul]
    linear_combination (N : ℤ) * symmetrizable_matrixMutation hs k i j
  have hX : IsSeedCoordinates q d (N • matrixMutation id ε k) X' :=
    ⟨hfin, b, hb, hbX⟩
  have hcl := seedCoordinates_closure hX hd hskew'
  have hsub : ∀ y ∈ Subfield.closure
      (Set.range (algebraMap R (FractionField R q ω')) ∪ Set.range X'), μ y = μ' y := by
    intro y hy
    induction hy using Subfield.closure_induction with
    | mem y hy =>
      rcases hy with ⟨r, rfl⟩ | ⟨i, rfl⟩
      · simp
      · by_cases hi : i = k
        · rw [hi, hk, hk']
        · rcases le_total (ε i k) 0 with hε | hε
          · rw [(hf i hi).1 hε, (hf' i hi).1 hε]
          · rw [(hf i hi).2 hε, (hf' i hi).2 hε]
    | one => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
    | neg a _ ha => rw [map_neg, map_neg, ha]
    | inv a _ ha => rw [map_inv₀, map_inv₀, ha]
    | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]
  exact AlgEquiv.ext fun y => hsub y (hcl ▸ Subfield.mem_top y)

/-- The mutation of a skew-symmetrizable exchange matrix of a quantum mutation is
skew-symmetrizable with the same multipliers. -/
theorem matrixMutation_symmetrizable (h : IsQuantumXMutation 1 q d ε k qk X X' μ) (i j : ι) :
    matrixMutation id ε k i j * d i = -(matrixMutation id ε k j i * d j) :=
  symmetrizable_matrixMutation h.one_left.2.2.1 k i j

/-- The inverse of a quantum mutation is the quantum mutation back: that of the mutated seed,
whose exchange matrix is the mutation of the exchange matrix, in the same direction and with
the same parameter. -/
theorem symm (h : IsQuantumXMutation 1 q d ε k qk X X' μ) :
    IsQuantumXMutation 1 q d (matrixMutation id ε k) k qk X' X μ.symm := by
  obtain ⟨G, hG⟩ := h.one_left.2.2.2.1.exists_mul_eq
  obtain ⟨G', hG'⟩ := h.one_left.2.2.2.2.1.exists_mul_eq
  have hc := XChart.symm (h.isXChartMutation hG)
  rw [matrixMutation_smul_eq h.one_left.1 k hG hG'] at hc
  refine isQuantumXMutation_of_isXChartMutation h.one_left.1 h.one_left.2.1 (matrixMutation_symmetrizable h)
    h.one_left.2.2.2.2.1 ?_ hG' hc
  rw [matrixMutation_matrixMutation]
  exact h.one_left.2.2.2.1

/-- The values on the mutated coordinates are determined: two quantum mutations of the same
seed in the same direction with the same parameter, to any two mutated seeds, take the same
values on the mutated coordinates. -/
theorem apply_eq_apply {Λ'' : Type*} [AddCommGroup Λ''] [UniqueSums Λ''] {ω'' : Λ'' →+ Λ'' →+ ℤ}
    {X'' : ι → FractionField R q ω''} {μ' : FractionField R q ω'' ≃ₐ[R] FractionField R q ω}
    (h : IsQuantumXMutation 1 q d ε k qk X X' μ) (h' : IsQuantumXMutation 1 q d ε k qk X X'' μ')
    (i : ι) : μ (X' i) = μ' (X'' i) := by
  by_cases hi : i = k
  · rw [hi, h.one_left.2.2.2.2.2.1, h'.one_left.2.2.2.2.2.1]
  · by_cases hε : ε i k ≤ 0
    · rw [(h.one_left.2.2.2.2.2.2 i hi).1 hε, (h'.one_left.2.2.2.2.2.2 i hi).1 hε]
    · rw [(h.one_left.2.2.2.2.2.2 i hi).2 (le_of_not_ge hε), (h'.one_left.2.2.2.2.2.2 i hi).2 (le_of_not_ge hε)]

/-- Mutating twice in the same direction gives back the coordinates: the composite of the
quantum mutation of the mutated seed and that of the seed fixes them. -/
theorem apply_apply_eq {Λ'' : Type*} [AddCommGroup Λ''] [UniqueSums Λ''] {ω'' : Λ'' →+ Λ'' →+ ℤ}
    {X'' : ι → FractionField R q ω''} {μ' : FractionField R q ω'' ≃ₐ[R] FractionField R q ω'}
    (h : IsQuantumXMutation 1 q d ε k qk X X' μ)
    (h' : IsQuantumXMutation 1 q d (matrixMutation id ε k) k qk X' X'' μ') (i : ι) :
    μ (μ' (X'' i)) = X i := by
  rw [apply_eq_apply h' (symm h) i, AlgEquiv.apply_symm_apply]

/-- The image of a mutated coordinate is fixed by the anti-involution of the quantum torus that
fixes the coordinates and inverts `q_k`: for a nonpositive entry the image
`X i * ((1 + q_k X k) ⋯ (1 + q_k ^ (2 |ε i k| - 1) X k))` is also
`((1 + q_k⁻¹ X k) ⋯ (1 + q_k ^ (1 - 2 |ε i k|) X k)) * X i`. -/
theorem map_eq_prod_mul_of_nonpos (h : IsQuantumXMutation 1 q d ε k qk X X' μ) {i : ι}
    (hi : i ≠ k) (hε : ε i k ≤ 0) :
    μ (X' i) = ((List.range (ε i k).natAbs).map fun a : ℕ =>
      1 + ((qk⁻¹ : Rˣ) : R) ^ (2 * a + 1) • X k).prod * X i := by
  obtain ⟨G, hG⟩ := h.one_left.2.2.2.1.exists_mul_eq
  have hcol : (d k • G) i k = ε i k := by rw [Matrix.smul_apply, nsmul_eq_mul, mul_comm, hG]
  have h1 := XChart.map_eq_prod_mul_of_nonpos (h.isXChartMutation hG) hi (by rwa [hcol])
  rwa [hcol] at h1

/-- The same invariance for a nonnegative entry: the image
`X i * ((1 + q_k (X k)⁻¹) ⋯ (1 + q_k ^ (2 |ε i k| - 1) (X k)⁻¹))⁻¹` is also
`((1 + q_k⁻¹ (X k)⁻¹) ⋯ (1 + q_k ^ (1 - 2 |ε i k|) (X k)⁻¹))⁻¹ * X i`. -/
theorem map_eq_inv_prod_mul_of_nonneg (h : IsQuantumXMutation 1 q d ε k qk X X' μ)
    {i : ι} (hi : i ≠ k) (hε : 0 ≤ ε i k) :
    μ (X' i) = (((List.range (ε i k).natAbs).map fun a : ℕ =>
      1 + ((qk⁻¹ : Rˣ) : R) ^ (2 * a + 1) • (X k)⁻¹).prod)⁻¹ * X i := by
  obtain ⟨G, hG⟩ := h.one_left.2.2.2.1.exists_mul_eq
  have hcol : (d k • G) i k = ε i k := by rw [Matrix.smul_apply, nsmul_eq_mul, mul_comm, hG]
  have h1 := XChart.map_eq_inv_prod_mul_of_nonneg (h.isXChartMutation hG) hi (by rwa [hcol])
  rwa [hcol] at h1

/-- The quantum mutation is a homomorphism of `∗`-algebras (Lemma 3.3 of Fock and Goncharov):
it commutes with antihomomorphisms of the two skew fields that fix the cluster coordinates and
are semilinear over a map of the scalars sending `q_k` to `q_k⁻¹`. -/
theorem star_comm (h : IsQuantumXMutation 1 q d ε k qk X X' μ) (σ : R →+* R)
    (hσ : σ (qk : R) = ((qk⁻¹ : Rˣ) : R))
    (s : FractionField R q ω →+* (FractionField R q ω)ᵐᵒᵖ)
    (s' : FractionField R q ω' →+* (FractionField R q ω')ᵐᵒᵖ)
    (hs : ∀ (r : R) (x : FractionField R q ω), s (r • x) = σ r • s x)
    (hs' : ∀ (r : R) (x : FractionField R q ω'), s' (r • x) = σ r • s' x)
    (hX : ∀ i, s (X i) = MulOpposite.op (X i)) (hX' : ∀ i, s' (X' i) = MulOpposite.op (X' i))
    (y : FractionField R q ω') : s (μ y) = MulOpposite.op (μ (MulOpposite.unop (s' y))) := by
  obtain ⟨G, hG⟩ := h.one_left.2.2.2.1.exists_mul_eq
  exact XChart.star_comm (h.isXChartMutation hG) σ hσ s s' hs hs' hX hX' y

/-- The `∗`-structures exist: for an injective ring endomorphism `σ` of the scalars with
`σ q_k = q_k⁻¹`, the two skew fields of a quantum mutation carry ring antihomomorphisms that are
semilinear over `σ` and fix the cluster coordinates, and the quantum mutation commutes with
them. -/
theorem exists_antiHom_comm (h : IsQuantumXMutation 1 q d ε k qk X X' μ)
    (σ : R →+* R) (hσi : Function.Injective σ) (hσ : σ (qk : R) = ((qk⁻¹ : Rˣ) : R)) :
    ∃ (s : FractionField R q ω →+* (FractionField R q ω)ᵐᵒᵖ)
      (s' : FractionField R q ω' →+* (FractionField R q ω')ᵐᵒᵖ),
      (∀ (r : R) (x : FractionField R q ω), s (r • x) = σ r • s x) ∧
      (∀ (r : R) (x : FractionField R q ω'), s' (r • x) = σ r • s' x) ∧
      (∀ i, s (X i) = MulOpposite.op (X i)) ∧ (∀ i, s' (X' i) = MulOpposite.op (X' i)) ∧
      ∀ y, s (μ y) = MulOpposite.op (μ (MulOpposite.unop (s' y))) := by
  obtain ⟨G, hG⟩ := h.one_left.2.2.2.1.exists_mul_eq
  have := h.one_left.2.2.2.1.1
  have := Fintype.ofFinite ι
  exact XChart.exists_antiHom_comm qk (h.isXChartMutation hG) σ hσi hσ

/-- The decomposition of the quantum mutation into a monomial change of coordinates and the
conjugation by the quantum dilogarithm, formulas (55) and (56) of Fock and Goncharov: for a
nonnegative entry `n = ε i k`, the image of the mutated coordinate is
`q_k ^ (- n ^ 2) • (X i * ((1 + q_k⁻¹ X k) ⋯ (1 + q_k ^ (1 - 2 n) X k))⁻¹ * X k ^ n)`, the
conjugate of the monomial `q_k ^ (- n ^ 2) • (X i * X k ^ n)`. -/
theorem map_eq_smul_mul_inv_prod_mul_pow (h : IsQuantumXMutation 1 q d ε k qk X X' μ)
    {i : ι} (hi : i ≠ k) (hε : 0 ≤ ε i k) :
    μ (X' i) = ((qk⁻¹ : Rˣ) : R) ^ ((ε i k).natAbs ^ 2) •
      (X i * (((List.range (ε i k).natAbs).map fun a : ℕ =>
        1 + ((qk⁻¹ : Rˣ) : R) ^ (2 * a + 1) • X k).prod)⁻¹ * X k ^ (ε i k).natAbs) := by
  rw [(h.one_left.2.2.2.2.2.2 i hi).2 hε, inv_prod_one_add_smul_inv qk (coordinate_ne_zero h k).1,
    mul_smul_comm, mul_assoc]

/-- For `ε i k = -1` the quantum mutation does not fix the coordinate: the change of the
basis of the lattice alone is not the quantum mutation. -/
theorem map_ne_of_eq_neg_one (h : IsQuantumXMutation 1 q d ε k qk X X' μ) {i : ι} (hi : i ≠ k)
    (h1 : ε i k = -1) : μ (X' i) ≠ X i := by
  intro h2
  rw [map_of_eq_neg_one h hi h1, mul_add, mul_one, add_eq_left, mul_smul_comm] at h2
  have h3 : X i * X k ≠ 0 := mul_ne_zero (coordinate_ne_zero h i).1 (coordinate_ne_zero h k).1
  refine h3 ?_
  have h4 := congrArg (fun y => ((qk⁻¹ : Rˣ) : R) • y) h2
  simpa [smul_smul] using h4

/-- Between the cluster coordinates of a seed with positive multipliers and a skew-symmetrizable
exchange matrix and those of a mutated seed there is exactly one quantum mutation, for every
root `q_k` of `q`. -/
theorem existsUnique_isQuantumXMutation (hd : ∀ i, 0 < d i) (hq : qk ^ d k = q)
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (hX : IsSeedCoordinates q d ε X)
    (hX' : IsSeedCoordinates q d (matrixMutation id ε k) X') :
    ∃! μ : FractionField R q ω' ≃ₐ[R] FractionField R q ω,
      IsQuantumXMutation 1 q d ε k qk X X' μ := by
  obtain ⟨G, hG⟩ := hX.exists_mul_eq
  obtain ⟨h1, h2, h3⟩ := isXChart_of_isSeedCoordinates hd hq hε hX hX' hG
  have := hX.1
  have := Fintype.ofFinite ι
  obtain ⟨μ, hμ, huniq⟩ := XChart.existsUnique_isXChartMutation qk h1 k h2 h3
  exact ⟨μ, isQuantumXMutation_of_isXChartMutation hd hq hε hX hX' hG hμ,
    fun μ' hμ' => huniq μ' (hμ'.isXChartMutation hG)⟩

/-- The notion does not depend on the labelling: a quantum mutation relabelled along a
bijection of the index sets is a quantum mutation for the relabelled matrix and multipliers. -/
theorem relabel {ι' : Type*} [DecidableEq ι'] (σ : ι' ≃ ι) (j : ι')
    (h : IsQuantumXMutation 1 q d ε (σ j) qk X X' μ) :
    IsQuantumXMutation 1 q (d ∘ σ) (ε.submatrix σ σ) j qk (X ∘ σ) (X' ∘ σ) μ := by
  have hm : matrixMutation id (ε.submatrix σ σ) j =
      (matrixMutation id ε (σ j)).submatrix σ σ := by
    ext a b
    simp [matrixMutation]
  obtain ⟨hd, hq, hε, hX, hX', hk, hform⟩ := h.one_left
  refine isQuantumXMutation_one_left_iff.2 ⟨fun i => hd (σ i), hq, fun a b => hε (σ a) (σ b), seedCoordinates_relabel σ hX, ?_,
    hk, fun i hi => hform (σ i) fun hij => hi (σ.injective hij)⟩
  rw [hm]
  exact seedCoordinates_relabel σ hX'

/-- For multipliers `1` the notion is the quantum mutation of a skew-symmetric matrix between
skew fields with cluster coordinates: the formulas of the quantum mutation for the parameter
`q` and the matrix `ε`, between the cluster coordinates of two seeds. -/
theorem isQuantumXMutation_one_iff :
    IsQuantumXMutation 1 q 1 ε k q X X' μ ↔ (∀ i j, ε i j = -ε j i) ∧
      IsSeedCoordinates q 1 ε X ∧ IsSeedCoordinates q 1 (matrixMutation id ε k) X' ∧
      IsXChartMutation q ε k X X' μ := by
  have hG : ∀ i j, ε i j * ((1 : ι → ℕ) j : ℤ) = ε i j := fun i j => by simp
  have hd : ∀ i, 0 < (1 : ι → ℕ) i := fun _ => one_pos
  have hq : q ^ (1 : ι → ℕ) k = q := by simp
  constructor
  · intro h
    have h1 := h.isXChartMutation hG
    rw [Pi.one_apply, one_smul] at h1
    exact ⟨h1.1, h.one_left.2.2.2.1, h.one_left.2.2.2.2.1, h1⟩
  · rintro ⟨hε, hX, hX', h⟩
    refine isQuantumXMutation_of_isXChartMutation hd hq (fun i j => ?_) hX hX' hG ?_
    · simp [hε i j]
    · rwa [Pi.one_apply, one_smul]

/-- The quantum mutation is not a monomial change of coordinates: if some entry `ε i k` is `-1`,
the images of the mutated coordinates are not the cluster coordinates of any seed, as
`X i * (1 + q_k X k)` is not a generator of the quantum torus. -/
theorem not_isSeedCoordinates_map (h : IsQuantumXMutation 1 q d ε k qk X X' μ) {i : ι}
    (hi : i ≠ k) (h1 : ε i k = -1) {d₂ : ι → ℕ} {ε₂ : Matrix ι ι ℤ} :
    ¬ IsSeedCoordinates q d₂ ε₂ fun j => μ (X' j) := by
  rintro ⟨-, b₂, -, hb₂⟩
  obtain ⟨-, b, -, hXb⟩ := h.one_left.2.2.2.1
  have h2 : μ (X' i) = toFractionField q ω (e q ω (b₂ i)) := hb₂ i
  rw [map_of_eq_neg_one h hi h1, hXb i, hXb k, ← map_smul, ← map_one (toFractionField q ω),
    ← map_add, ← map_mul] at h2
  have h3 := toFractionField_injective h2
  rw [mul_add, mul_one, mul_smul_comm, e_mul_e, smul_smul] at h3
  have h4 := congrArg (coeff q ω) h3
  rw [map_add, map_smul, coeff_e, coeff_e, coeff_e] at h4
  have hne : b i + b k ≠ b i := fun hh => b.ne_zero k (by simpa using hh)
  by_cases hb : b₂ i = b i
  · have h5 := DFunLike.congr_fun h4 (b i + b k)
    simp [hb, hne] at h5
  · have h5 := DFunLike.congr_fun h4 (b i)
    simp [hb, hne.symm] at h5

/-- The formulas alone do not make a quantum mutation: for a quantum mutation `μ` with an entry
`ε i k = -1`, the identity of the skew field of the seed takes the values of the formulas on
the family of the images `μ (X' j)`, but it is not a quantum mutation, as this family does not
consist of the cluster coordinates of a seed. -/
theorem not_isQuantumXMutation_refl_map (h : IsQuantumXMutation 1 q d ε k qk X X' μ) {i : ι}
    (hi : i ≠ k) (h1 : ε i k = -1) :
    (AlgEquiv.refl : FractionField R q ω ≃ₐ[R] FractionField R q ω) (μ (X' k)) = (X k)⁻¹ ∧
      (AlgEquiv.refl : FractionField R q ω ≃ₐ[R] FractionField R q ω) (μ (X' i)) =
        X i * (1 + (qk : R) • X k) ∧
      ¬ IsQuantumXMutation 1 q d ε k qk X (fun j => μ (X' j)) AlgEquiv.refl :=
  ⟨h.one_left.2.2.2.2.2.1, map_of_eq_neg_one h hi h1,
    fun h' => not_isSeedCoordinates_map h hi h1 h'.one_left.2.2.2.2.1⟩

end General

section OneLattice

open Skein

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} [DecidableEq ι] [Finite ι]
  {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {q qk : Rˣ} {N : ℕ} {d : ι → ℕ} {ε : Matrix ι ι ℤ} {k : ι}

/-- The mutated seed in the lattice of the seed, as Fock and Goncharov define it (their formula
(7) and Lemma 1.7): for a basis `b` with `ω (b i) (b j) * d j = N * ε i j`, positive multipliers
and a skew-symmetrizable matrix, the generators attached to the basis
`b' i = b i + [ε i k]₊ • b k`, `b' k = -b k` of the same lattice are the cluster coordinates of
a seed with the mutated exchange matrix and the same form, in the same skew field. -/
theorem isSeedCoordinates_mutatedBasis (hd : ∀ i, 0 < d i)
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (b : Module.Basis ι ℤ Λ)
    (hb : ∀ i j, ω (b i) (b j) * d j = (N • ε) i j) (k : ι) :
    IsSeedCoordinates q d (N • matrixMutation id ε k)
      (fun i => toFractionField (R := R) q ω (e q ω (mutatedBasis b ε k i))) :=
  ⟨‹Finite ι›, mutatedBasis b ε k, form_mutatedBasis_nsmul hd hε b hb k, fun _ => rfl⟩

/-- The notion gives the quantum mutation of Fock and Goncharov back, for every seed with a
rational form `ω / N`.  Between the cluster coordinates of a basis `b` and those of the mutated
basis in the same lattice, an automorphism `μ` of the skew field is a quantum mutation exactly
when it is conjugation by the quantum dilogarithm of `X k` with the parameter `q_k`, their
definition of the quantum mutation: `μ` sends every generator `e y` to `e y * G (-m)`, where `m`
is the integer `d k * ω y (b k) / N` and `G m` is the ratio
`Ψ (q_k ^ (2 m) X k) * (Ψ (X k))⁻¹` of quantum dilogarithms, `Skein.dilogRatio`; for `m ≥ 0`
it is `(1 + q_k X k) (1 + q_k ^ 3 X k) ⋯ (1 + q_k ^ (2 m - 1) X k)`. -/
theorem isQuantumXMutation_iff_conj (hN : 0 < N) (hd : ∀ i, 0 < d i)
    (hr : ∀ a b : ℕ, a * N = b * d k → qk ^ a = q ^ b)
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (b : Module.Basis ι ℤ Λ)
    (hb : ∀ i j, ω (b i) (b j) * d j = (N • ε) i j)
    {μ : FractionField R q ω ≃ₐ[R] FractionField R q ω} :
    IsQuantumXMutation N q d ε k qk (fun i => toFractionField q ω (e q ω (b i)))
        (fun i => toFractionField q ω (e q ω (mutatedBasis b ε k i))) μ ↔
      ∀ (y : Λ) (m : ℤ), m * N = d k * ω y (b k) →
        μ (toFractionField q ω (e q ω y)) = toFractionField q ω (e q ω y) *
          dilogRatio qk (toFractionField q ω (e q ω (b k))) (-m) := by
  have hdir := isDirection_column (R := R) hN hd hr hε b hb
  have hℓ : 0 < (b.coord k).toAddMonoidHom (b k) := by simp
  have h₀ := isQuantumXMutation_of_conj hN hd hr hε b hb
    (mutationEquiv_symm_e (b k) hdir _ hℓ (b.ne_zero k))
  refine ⟨fun h y m hm => ?_, fun h => isQuantumXMutation_of_conj hN hd hr hε b hb fun y =>
    h y _ (columnFunctional_mul b hb k y)⟩
  have hm' : m = columnFunctional b ε k y :=
    mul_right_cancel₀ (Int.natCast_ne_zero.2 hN.ne')
      (hm.trans (columnFunctional_mul b hb k y).symm)
  rw [unique h h₀, hm']
  exact mutationEquiv_symm_e (b k) hdir _ hℓ (b.ne_zero k) y

/-- The quantum mutation of Fock and Goncharov exists in the lattice of every seed with a
rational form, for every root `q_k`, and is unique: there is exactly one automorphism of the
skew field that is the quantum mutation between the cluster coordinates of the mutated basis
and those of the basis. -/
theorem existsUnique_isQuantumXMutation_mutatedBasis (hN : 0 < N) (hd : ∀ i, 0 < d i)
    (hr : ∀ a b : ℕ, a * N = b * d k → qk ^ a = q ^ b)
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (b : Module.Basis ι ℤ Λ)
    (hb : ∀ i j, ω (b i) (b j) * d j = (N • ε) i j) :
    ∃! μ : FractionField R q ω ≃ₐ[R] FractionField R q ω,
      IsQuantumXMutation N q d ε k qk (fun i => toFractionField q ω (e q ω (b i)))
        (fun i => toFractionField q ω (e q ω (mutatedBasis b ε k i))) μ := by
  have hdir := isDirection_column (R := R) hN hd hr hε b hb
  have hℓ : 0 < (b.coord k).toAddMonoidHom (b k) := by simp
  have h₀ := isQuantumXMutation_of_conj hN hd hr hε b hb
    (mutationEquiv_symm_e (b k) hdir _ hℓ (b.ne_zero k))
  exact ⟨_, h₀, fun μ h => unique h h₀⟩

omit [Finite ι] in
/-- Only the multiplier of the direction enters a quantum mutation: for other positive
multipliers `d'` with `d' k = d k`, and the exchange matrix `ε'` that they give to the same form,
a quantum mutation stays one.  So multiplying the multipliers of frozen vectors by an integer
changes nothing, and a seed whose entries `ε i j` between frozen vectors are fractions is given
by multipliers that clear their denominators. -/
theorem change_multipliers {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ']
    {ω' : Λ' →+ Λ' →+ ℤ} {X : ι → FractionField R q ω} {X' : ι → FractionField R q ω'}
    {μ : FractionField R q ω' ≃ₐ[R] FractionField R q ω}
    (h : IsQuantumXMutation N q d ε k qk X X' μ) {d' : ι → ℕ} {ε' : Matrix ι ι ℤ}
    (hd' : ∀ i, 0 < d' i) (hk : d' k = d k) (hε' : ∀ i j, ε' i j * d j = ε i j * d' j) :
    IsQuantumXMutation N q d' ε' k qk X X' μ := by
  obtain ⟨hN, hd, hr, hs, hX, hX', hμ⟩ := h
  have hpos : ∀ j, (d j : ℤ) ≠ 0 := fun j => Int.natCast_ne_zero.2 (hd j).ne'
  have hcol : ∀ i, ε' i k = ε i k := fun i => by
    have h1 := hε' i k
    rw [hk] at h1
    exact mul_right_cancel₀ (hpos k) h1
  have hskew : ∀ i j, ε' i j * d' i = -(ε' j i * d' j) := fun i j => by
    refine mul_right_cancel₀ (mul_ne_zero (hpos i) (hpos j)) ?_
    linear_combination (d i : ℤ) * d' i * hε' i j + (d j : ℤ) * d' j * hε' j i +
      (d' i : ℤ) * d' j * hs i j
  have hmut : ∀ i j, matrixMutation id ε' k i j * d j = matrixMutation id ε k i j * d' j := by
    intro i j
    by_cases hij : i = k ∨ j = k
    · rw [matrixMutation_of_eq id _ k i j hij, matrixMutation_of_eq id _ k i j hij]
      linear_combination -hε' i j
    · rw [not_or] at hij
      rw [matrixMutation_of_ne id _ k i j hij.1 hij.2, matrixMutation_of_ne id _ k i j hij.1 hij.2]
      simp only [id, hcol]
      have h1 : max (-ε' k j) 0 * (d j : ℤ) = max (-ε k j) 0 * (d' j : ℤ) := by
        rw [max_mul_of_nonneg _ _ (Int.natCast_nonneg _),
          max_mul_of_nonneg _ _ (Int.natCast_nonneg _), zero_mul, zero_mul, neg_mul, neg_mul,
          hε' k j]
      linear_combination hε' i j + max (ε i k) 0 * hε' k j + ε i k * h1
  have hseed : ∀ {A A' : Matrix ι ι ℤ}, (∀ i j, A' i j * d j = A i j * d' j) →
      ∀ {c : Matrix ι ι ℤ}, (∀ i j, c i j * (d j : ℤ) = (N • A) i j) →
        ∀ i j, c i j * (d' j : ℤ) = (N • A') i j := by
    intro A A' hA c hc i j
    refine mul_right_cancel₀ (hpos j) ?_
    have h1 := hc i j
    simp only [Matrix.smul_apply, nsmul_eq_mul] at h1 ⊢
    linear_combination (d' j : ℤ) * h1 - (N : ℤ) * hA i j
  obtain ⟨hfin, b, hb, hbX⟩ := hX
  obtain ⟨-, b', hb', hbX'⟩ := hX'
  refine ⟨hN, hd', fun a c hac => hr a c (hk ▸ hac), hskew,
    ⟨hfin, b, hseed hε' (c := Matrix.of fun i j => ω (b i) (b j)) hb, hbX⟩,
    ⟨hfin, b', hseed hmut (c := Matrix.of fun i j => ω' (b' i) (b' j)) hb', hbX'⟩, hμ.1,
    fun i hi => ?_⟩
  rw [hcol]
  exact hμ.2 i hi

/-- A seed with two frozen vectors `e 1`, `e 2` for which `(e 1, e 2) = 1 / 2` and so
`ε 1 2 = 1 / 2` for multipliers `1`, and one mutable vector `e 0` with `(e 1, e 0) = -1`.  Its
form is half the form of the matrix `(0, 2, 0; -2, 0, 1; 0, -1, 0)`; doubling the two frozen
multipliers gives the exchange matrix `(0, 2, 0; -1, 0, 1; 0, -1, 0)`.  For `q = t ^ 2` it has
exactly one quantum mutation in the direction `0`, with `q_k = q`, and this sends the mutated
coordinate of `e 1` to `X 1 * (1 + q X 0)`. -/
theorem existsUnique_isQuantumXMutation_frozen (t : Rˣ) :
    let ω : (Fin 3 → ℤ) →+ (Fin 3 → ℤ) →+ ℤ :=
      TorusModel.form !![0, 2, 0; -2, 0, 1; 0, -1, 0]
    let ε : Matrix (Fin 3) (Fin 3) ℤ := !![0, 2, 0; -1, 0, 1; 0, -1, 0]
    let X : Fin 3 → FractionField R t ω := fun i =>
      toFractionField t ω (e t ω (Pi.single i 1))
    let X' : Fin 3 → FractionField R t ω := fun i =>
      toFractionField t ω (e t ω (mutatedBasis (Pi.basisFun ℤ (Fin 3)) ε 0 i))
    (∃! μ, IsQuantumXMutation 2 t ![1, 2, 2] ε 0 (t ^ 2) X X' μ) ∧
      ∀ μ, IsQuantumXMutation 2 t ![1, 2, 2] ε 0 (t ^ 2) X X' μ →
        μ (X' 1) = X 1 * (1 + ((t ^ 2 : Rˣ) : R) • X 0) := by
  intro ω ε X X'
  refine ⟨?_, fun μ h => map_of_eq_neg_one h (by decide) rfl⟩
  have hX : X = fun i => toFractionField t ω (e t ω (Pi.basisFun ℤ (Fin 3) i)) := by
    funext i
    rw [Pi.basisFun_apply]
  rw [hX]
  refine existsUnique_isQuantumXMutation_mutatedBasis two_pos (fun i => ?_) (fun a b hab => ?_)
    (fun i j => ?_) _ fun i j => ?_
  · fin_cases i <;> simp
  · simp only [cons_val_zero, mul_one] at hab
    rw [← hab, ← pow_mul, mul_comm]
  · fin_cases i <;> fin_cases j <;> simp [ε]
  · rw [Pi.basisFun_apply, Pi.basisFun_apply, Matrix.smul_apply]
    show TorusModel.form _ _ _ * _ = _
    rw [TorusModel.form_single]
    fin_cases i <;> fin_cases j <;> simp [ε]

end OneLattice

section Commutation

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} [DecidableEq ι]
  {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {Λ₁ : Type*} [AddCommGroup Λ₁] [UniqueSums Λ₁] {ω₁ : Λ₁ →+ Λ₁ →+ ℤ}
  {Λ₂ : Type*} [AddCommGroup Λ₂] [UniqueSums Λ₂] {ω₂ : Λ₂ →+ Λ₂ →+ ℤ}
  {Λ₁₂ : Type*} [AddCommGroup Λ₁₂] [UniqueSums Λ₁₂] {ω₁₂ : Λ₁₂ →+ Λ₁₂ →+ ℤ}
  {Λ₂₁ : Type*} [AddCommGroup Λ₂₁] [UniqueSums Λ₂₁] {ω₂₁ : Λ₂₁ →+ Λ₂₁ →+ ℤ}

/-- Quantum mutations in two directions `i`, `j` with `ε i j = 0` commute, for multipliers `1`:
mutating first in the direction `i` and then in the direction `j`, or in the other order, gives
the same coordinates. -/
theorem comm_of_eq_zero {q : Rˣ} {ε : Matrix ι ι ℤ} {i j : ι} (hij : i ≠ j) (h0 : ε i j = 0)
    {X : ι → FractionField R q ω} {X₁ : ι → FractionField R q ω₁}
    {X₂ : ι → FractionField R q ω₂} {X₁₂ : ι → FractionField R q ω₁₂}
    {X₂₁ : ι → FractionField R q ω₂₁}
    {μ₁ : FractionField R q ω₁ ≃ₐ[R] FractionField R q ω}
    {μ₁₂ : FractionField R q ω₁₂ ≃ₐ[R] FractionField R q ω₁}
    {μ₂ : FractionField R q ω₂ ≃ₐ[R] FractionField R q ω}
    {μ₂₁ : FractionField R q ω₂₁ ≃ₐ[R] FractionField R q ω₂}
    (h₁ : IsQuantumXMutation 1 q 1 ε i q X X₁ μ₁)
    (h₁₂ : IsQuantumXMutation 1 q 1 (matrixMutation id ε i) j q X₁ X₁₂ μ₁₂)
    (h₂ : IsQuantumXMutation 1 q 1 ε j q X X₂ μ₂)
    (h₂₁ : IsQuantumXMutation 1 q 1 (matrixMutation id ε j) i q X₂ X₂₁ μ₂₁) (l : ι) :
    μ₁ (μ₁₂ (X₁₂ l)) = μ₂ (μ₂₁ (X₂₁ l)) :=
  XChart.comm_of_eq_zero hij h0 (isQuantumXMutation_one_iff.1 h₁).2.2.2
    (isQuantumXMutation_one_iff.1 h₁₂).2.2.2 (isQuantumXMutation_one_iff.1 h₂).2.2.2
    (isQuantumXMutation_one_iff.1 h₂₁).2.2.2 l

end Commutation

section Pentagon

variable {R : Type*} [CommRing R] [IsDomain R]
  {Λ : Fin 6 → Type*} [∀ n, AddCommGroup (Λ n)] [∀ n, UniqueSums (Λ n)]
  {ω : ∀ n, Λ n →+ Λ n →+ ℤ}

/-- The exchange matrix `(0, 1; -1, 0)` of the seed of type `A₂` with multipliers `1`. -/
abbrev A₂ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- The pentagon relation: five quantum mutations of a seed of type `A₂` with multipliers `1`,
alternately in the two directions, compose to the exchange of the two coordinates.  The six
seeds along the way are indexed by `Fin 6`, the quantum mutation `μ n` goes from the skew field
of the seed `n + 1` to that of the seed `n`, and the exchange matrices of the seeds are
`(0, 1; -1, 0)` and its opposite alternately. -/
theorem pentagon (q : Rˣ) {X : ∀ n, Fin 2 → FractionField R q (ω n)}
    {μ : ∀ n : Fin 5, FractionField R q (ω n.succ) ≃ₐ[R] FractionField R q (ω n.castSucc)}
    (h : ∀ n : Fin 5, IsQuantumXMutation 1 q 1 (![A₂, -A₂, A₂, -A₂, A₂] n) (![0, 1, 0, 1, 0] n) q
      (X n.castSucc) (X n.succ) (μ n)) :
    μ 0 (μ 1 (μ 2 (μ 3 (μ 4 (X 5 0))))) = X 0 1 ∧
      μ 0 (μ 1 (μ 2 (μ 3 (μ 4 (X 5 1))))) = X 0 0 := by
  have e : (-A₂ : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have h₀ : IsQuantumXMutation 1 q 1 !![0, 1; -1, 0] 0 q (X 0) (X 1) (μ 0) := h 0
  have h₁ : IsQuantumXMutation 1 q 1 (-A₂) 1 q (X 1) (X 2) (μ 1) := h 1
  have h₂ : IsQuantumXMutation 1 q 1 !![0, 1; -1, 0] 0 q (X 2) (X 3) (μ 2) := h 2
  have h₃ : IsQuantumXMutation 1 q 1 (-A₂) 1 q (X 3) (X 4) (μ 3) := h 3
  have h₄ : IsQuantumXMutation 1 q 1 !![0, 1; -1, 0] 0 q (X 4) (X 5) (μ 4) := h 4
  rw [e] at h₁ h₃
  obtain ⟨e1, e2, e3, e4, -⟩ := XChart.pentagonMatrix_eq
  have e0 : XChart.pentagonMatrix 0 = !![0, 1; -1, 0] := rfl
  have c₀ := h₀.isXChartMutation (G := !![0, 1; -1, 0]) (by simp)
  have c₁ := h₁.isXChartMutation (G := !![0, -1; 1, 0]) (by simp)
  have c₂ := h₂.isXChartMutation (G := !![0, 1; -1, 0]) (by simp)
  have c₃ := h₃.isXChartMutation (G := !![0, -1; 1, 0]) (by simp)
  have c₄ := h₄.isXChartMutation (G := !![0, 1; -1, 0]) (by simp)
  rw [Pi.one_apply, one_smul] at c₀ c₁ c₂ c₃ c₄
  rw [← e0] at c₀
  rw [← e1] at c₁
  rw [← e2] at c₂
  rw [← e3] at c₃
  rw [← e4] at c₄
  exact XChart.pentagon q c₀ c₁ c₂ c₃ c₄

end Pentagon

section RankTwo

variable {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- The two generators of the skew field of fractions of the quantum torus of the lattice
`ℤ × ℤ` with `n` times the determinant form are the cluster coordinates of the seed of rank two
with exchange matrix `(0, n; -n, 0)` and multipliers `1`. -/
theorem isSeedCoordinates_coord (n : ℤ) :
    IsSeedCoordinates q 1 !![0, n; -n, 0] (coord (R := R) q n) := by
  refine ⟨inferInstance, Module.Basis.finTwoProd ℤ, fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [form_apply]
  · fin_cases i
    · simpa using coord_zero (R := R) q n
    · simpa using coord_one (R := R) q n

/-- The example of rank two: for every natural number `n`, the quantum mutation of Fock and
Goncharov of the seed with exchange matrix `(0, n; -n, 0)` and multipliers `1` in the direction
of the first index, built from the quantum dilogarithm, is a quantum mutation.  Here the entry
`ε 1 0` is nonpositive, and the second coordinate is multiplied by
`(1 + q X 0) (1 + q ^ 3 X 0) ⋯ (1 + q ^ (2 n - 1) X 0)`. -/
theorem isQuantumXMutation_mutationEquiv (n : ℕ) :
    IsQuantumXMutation 1 q 1 !![0, (n : ℤ); -(n : ℤ), 0] 0 q (coord q n)
      (coord q (-(n : ℤ))) (mutationEquiv R q n) := by
  refine isQuantumXMutation_of_isXChartMutation (fun _ => one_pos) (pow_one q) ?_
    (isSeedCoordinates_coord q n) ?_ (G := !![0, (n : ℤ); -(n : ℤ), 0]) (by simp) ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [XChart.matrixMutation_example]
    simpa using isSeedCoordinates_coord (R := R) q (-(n : ℤ))
  · rw [Pi.one_apply, one_smul]
    exact XChart.isXChartMutation_mutationEquiv q n

/-- The example in the other direction: the inverse of the quantum mutation of the example is
the quantum mutation of the mutated seed, with exchange matrix `(0, -n; n, 0)`.  Here the entry
`ε 1 0` is nonnegative, and the second coordinate is divided by
`(1 + q (X 0)⁻¹) (1 + q ^ 3 (X 0)⁻¹) ⋯ (1 + q ^ (2 n - 1) (X 0)⁻¹)`. -/
theorem isQuantumXMutation_mutationEquiv_symm (n : ℕ) :
    IsQuantumXMutation 1 q 1 !![0, -(n : ℤ); (n : ℤ), 0] 0 q (coord q (-(n : ℤ)))
      (coord q n) (mutationEquiv R q n).symm := by
  have h := symm (isQuantumXMutation_mutationEquiv (R := R) q n)
  rwa [XChart.matrixMutation_example] at h

/-- The values of the inverse of the quantum mutation of the example: it inverts the first
coordinate and divides the second by
`(1 + q (X 0)⁻¹) (1 + q ^ 3 (X 0)⁻¹) ⋯ (1 + q ^ (2 n - 1) (X 0)⁻¹)`. -/
theorem mutationEquiv_symm_coord (n : ℕ) :
    (mutationEquiv R q n).symm (coord q n 0) = (coord q (-(n : ℤ)) 0)⁻¹ ∧
      (mutationEquiv R q n).symm (coord q n 1) = coord q (-(n : ℤ)) 1 *
        (((List.range n).map fun a : ℕ =>
          1 + (q : R) ^ (2 * a + 1) • (coord q (-(n : ℤ)) 0)⁻¹).prod)⁻¹ := by
  have h := isQuantumXMutation_mutationEquiv_symm (R := R) q n
  refine ⟨h.one_left.2.2.2.2.2.1, ?_⟩
  have h1 := (h.one_left.2.2.2.2.2.2 1 (by decide)).2 (by simp)
  simpa using h1

/-- In the example the quantum mutation of Fock and Goncharov is the only quantum mutation. -/
theorem eq_mutationEquiv (n : ℕ)
    (μ : FractionField R q (form (-(n : ℤ))) ≃ₐ[R] FractionField R q (form n))
    (h : IsQuantumXMutation 1 q 1 !![0, (n : ℤ); -(n : ℤ), 0] 0 q (coord q n)
      (coord q (-(n : ℤ))) μ) : μ = mutationEquiv R q n :=
  unique h (isQuantumXMutation_mutationEquiv q n)

end RankTwo

section B2

section Seeds

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The seed of type `B₂`: the two generators of the skew field of fractions of the quantum
torus of the determinant form on `ℤ × ℤ` are the cluster coordinates of the seed with
multipliers `(2, 1)` and exchange matrix `(0, 1; -2, 0)`. -/
theorem isSeedCoordinates_coord_one (q : Rˣ) :
    IsSeedCoordinates q ![2, 1] !![0, 1; -2, 0] (coord (R := R) q 1) := by
  refine ⟨inferInstance, Module.Basis.finTwoProd ℤ, fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [form_apply]
  · fin_cases i <;> simp [coord]

/-- The mutated seed of type `B₂`: the generators for the opposite form are the cluster
coordinates of the seed with multipliers `(2, 1)` and the mutated exchange matrix. -/
theorem isSeedCoordinates_coord_neg_one (q : Rˣ) :
    IsSeedCoordinates q ![2, 1] (matrixMutation id !![0, 1; -2, 0] 0)
      (coord (R := R) q (-1)) := by
  refine ⟨inferInstance, Module.Basis.finTwoProd ℤ, fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [form_apply, matrixMutation]
  · fin_cases i <;> simp [coord]


end Seeds

/-- The parameter `q = 4` of the example of type `B₂`. -/
abbrev q₄ : ℚˣ := Units.mk0 4 four_ne_zero

/-- The root `q_k = 2` of `q = 4` of the example of type `B₂`. -/
abbrev q₂ : ℚˣ := Units.mk0 2 two_ne_zero

/-- The example of type `B₂`, with a multiplier `2` in the direction of the mutation: for the
seed with multipliers `(2, 1)` and exchange matrix `(0, 1; -2, 0)`, the parameter `q = 4` and
its square root `q_k = 2`, there is exactly one quantum mutation in the direction of the first
index between the skew fields of fractions of the quantum tori of the two determinant forms. -/
theorem existsUnique_isQuantumXMutation_B2 :
    ∃! μ : FractionField ℚ q₄ (form (-1)) ≃ₐ[ℚ] FractionField ℚ q₄ (form 1),
      IsQuantumXMutation 1 q₄ ![2, 1] !![0, 1; -2, 0] 0 q₂ (coord q₄ 1) (coord q₄ (-1)) μ := by
  refine existsUnique_isQuantumXMutation (fun i => ?_) ?_ (fun i j => ?_)
    (isSeedCoordinates_coord_one q₄) (isSeedCoordinates_coord_neg_one q₄)
  · fin_cases i <;> simp
  · ext
    simp
    norm_num
  · fin_cases i <;> fin_cases j <;> simp

/-- In the example of type `B₂` the quantum mutation sends the second mutated coordinate to
`X 1 * ((1 + 2 X 0) * (1 + 8 X 0))`: two factors in `q_k = 2`, not one factor in `q = 4`. -/
theorem map_coord_B2 {μ : FractionField ℚ q₄ (form (-1)) ≃ₐ[ℚ] FractionField ℚ q₄ (form 1)}
    (h : IsQuantumXMutation 1 q₄ ![2, 1] !![0, 1; -2, 0] 0 q₂ (coord q₄ 1) (coord q₄ (-1)) μ) :
    μ (coord q₄ (-1) 1) =
      coord q₄ 1 1 * ((1 + (2 : ℚ) • coord q₄ 1 0) * (1 + (8 : ℚ) • coord q₄ 1 0)) := by
  have h1 := map_of_eq_neg_two h (i := 1) (by decide) (by simp)
  rw [h1]
  norm_num

end B2

section Examples

variable {R : Type*} [CommRing R] [IsDomain R] (q : Rˣ)

/-- The general example with multipliers `1`: for every skew-symmetric exchange matrix on a
finite index set and every direction, the quantum mutation of Fock and Goncharov, the monomial
isomorphism followed by the twist by the quantum dilogarithm, from the skew field of fractions
of the quantum torus of the mutated matrix onto that of the matrix, is a quantum mutation. -/
theorem isQuantumXMutation_xMutation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ε : Matrix ι ι ℤ} (hε : ∀ i j, ε i j = -ε j i) (k : ι) :
    IsQuantumXMutation 1 q 1 ε k q (xCoord q ε) (xCoord q (matrixMutation id ε k))
      (xMutation R q hε k) := by
  refine isQuantumXMutation_of_isXChartMutation (fun _ => one_pos) (pow_one q)
    (by simpa using hε) (Cluster.isSeedCoordinates_xCoord q 1 (by simp))
    (Cluster.isSeedCoordinates_xCoord q 1 (by simp)) (G := ε) (by simp) ?_
  rw [Pi.one_apply, one_smul]
  exact XChart.isXChartMutation_xMutation q hε k

/-- In the general example the quantum mutation of Fock and Goncharov is the only quantum
mutation. -/
theorem eq_xMutation {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : Matrix ι ι ℤ}
    (hε : ∀ i j, ε i j = -ε j i) (k : ι)
    (μ : FractionField R q (TorusModel.form (matrixMutation id ε k)) ≃ₐ[R]
      FractionField R q (TorusModel.form ε))
    (h : IsQuantumXMutation 1 q 1 ε k q (xCoord q ε) (xCoord q (matrixMutation id ε k)) μ) :
    μ = xMutation R q hε k :=
  unique h (isQuantumXMutation_xMutation q hε k)

/-- Quantum mutations exist for every seed with multipliers: for a skew-symmetric integer
matrix `ε̂` on a finite index set, positive multipliers `d`, a direction `k` and a unit `q_k`
with `q_k ^ d k = q`, the seed with exchange matrix `ε i j = ε̂ i j * d j` on the quantum torus of
`ε̂` has a mutated seed, on the quantum torus of a matrix `ε̂'`, and a quantum mutation. -/
theorem exists_isQuantumXMutation {ι : Type*} [Fintype ι] [DecidableEq ι] {qk : Rˣ}
    {d : ι → ℕ} (hd : ∀ i, 0 < d i) {G : Matrix ι ι ℤ} (hG : ∀ i j, G i j = -G j i) (k : ι)
    (hq : qk ^ d k = q) :
    ∃ (G' : Matrix ι ι ℤ) (μ : FractionField R q (TorusModel.form G') ≃ₐ[R]
      FractionField R q (TorusModel.form G)),
      IsQuantumXMutation 1 q d (Matrix.of fun i j => G i j * d j) k qk (xCoord q G)
        (xCoord q G') μ := by
  obtain ⟨G', hG'⟩ := exists_mul_eq_matrixMutation d (ε := Matrix.of fun i j => G i j * d j)
    (G := G) k fun _ _ => rfl
  have hε : ∀ i j, (Matrix.of fun i j => G i j * (d j : ℤ)) i j * d i =
      -((Matrix.of fun i j => G i j * (d j : ℤ)) j i * d j) := by
    intro i j
    rw [Matrix.of_apply, Matrix.of_apply, hG i j]
    ring
  obtain ⟨μ, hμ, -⟩ := existsUnique_isQuantumXMutation (qk := qk) hd hq hε
    (isSeedCoordinates_xCoord (R := R) q d G) (Cluster.isSeedCoordinates_xCoord q d hG')
  exact ⟨G', μ, hμ⟩

/-- The formal variable `t` of the Laurent polynomials `ℤ[t, t⁻¹]`, as a unit. -/
noncomputable abbrev formalUnit : (LaurentPolynomial ℤ)ˣ := (LaurentPolynomial.isUnit_T 1).unit

/-- The scalars of the source: over the Laurent polynomials with integer coefficients in a
formal variable `t`, every seed with multipliers, with `q_k = t` and `q = t ^ d k`, so that
`q_k` is the formal root `q ^ (1 / d k)`, has a mutated seed and a quantum mutation. -/
theorem exists_isQuantumXMutation_formal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℕ} (hd : ∀ i, 0 < d i) {G : Matrix ι ι ℤ} (hG : ∀ i j, G i j = -G j i) (k : ι) :
    ∃ (G' : Matrix ι ι ℤ) (μ : FractionField (LaurentPolynomial ℤ) (formalUnit ^ d k)
        (TorusModel.form G') ≃ₐ[LaurentPolynomial ℤ]
      FractionField (LaurentPolynomial ℤ) (formalUnit ^ d k) (TorusModel.form G)),
      IsQuantumXMutation 1 (formalUnit ^ d k) d (Matrix.of fun i j => G i j * d j) k formalUnit
        (xCoord (formalUnit ^ d k) G) (xCoord (formalUnit ^ d k) G') μ :=
  exists_isQuantumXMutation (formalUnit ^ d k) hd hG k rfl

/-- The seed of type `B₂`: exchange matrix `(0, 1; -2, 0)` and multipliers `(2, 1)`, on the
quantum torus of the matrix `(0, 1; -1, 0)`.  In the direction `0`, whose multiplier is `2`,
every square root `q_k` of `q` gives a mutated seed and a quantum mutation: it inverts the
coordinate of the direction and multiplies the other one by `(1 + q_k X 0) (1 + q_k ^ 3 X 0)`. -/
theorem exists_isQuantumXMutation_B2_zero {qk : Rˣ} (hq : qk ^ 2 = q) :
    ∃ (G' : Matrix (Fin 2) (Fin 2) ℤ) (μ : FractionField R q (TorusModel.form G') ≃ₐ[R]
      FractionField R q (TorusModel.form !![0, 1; -1, 0])),
      IsQuantumXMutation 1 q ![2, 1] !![0, 1; -2, 0] 0 qk (xCoord q !![0, 1; -1, 0])
        (xCoord q G') μ ∧
      μ (xCoord q G' 0) = (xCoord q !![0, 1; -1, 0] 0)⁻¹ ∧
      μ (xCoord q G' 1) = xCoord q !![0, 1; -1, 0] 1 *
        ((1 + (qk : R) • xCoord q !![0, 1; -1, 0] 0) *
          (1 + (qk : R) ^ 3 • xCoord q !![0, 1; -1, 0] 0)) := by
  obtain ⟨G', μ, h⟩ := exists_isQuantumXMutation q (qk := qk) (d := ![2, 1])
    (fun i => by fin_cases i <;> simp) (G := !![0, 1; -1, 0])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp) 0 (by simpa using hq)
  have hε : (Matrix.of fun i j => (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j *
      ((![2, 1] : Fin 2 → ℕ) j : ℤ)) = !![0, 1; -2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hε] at h
  exact ⟨G', μ, h, h.one_left.2.2.2.2.2.1, map_of_eq_neg_two h (by decide) rfl⟩

/-- The seed of type `B₂` in the direction `1`, whose multiplier is `1`: the parameter is `q`,
and the quantum mutation inverts the coordinate of the direction and divides the other one by
`1 + q (X 1)⁻¹`. -/
theorem exists_isQuantumXMutation_B2_one :
    ∃ (G' : Matrix (Fin 2) (Fin 2) ℤ) (μ : FractionField R q (TorusModel.form G') ≃ₐ[R]
      FractionField R q (TorusModel.form !![0, 1; -1, 0])),
      IsQuantumXMutation 1 q ![2, 1] !![0, 1; -2, 0] 1 q (xCoord q !![0, 1; -1, 0])
        (xCoord q G') μ ∧
      μ (xCoord q G' 1) = (xCoord q !![0, 1; -1, 0] 1)⁻¹ ∧
      μ (xCoord q G' 0) = xCoord q !![0, 1; -1, 0] 0 *
        (1 + (q : R) • (xCoord q !![0, 1; -1, 0] 1)⁻¹)⁻¹ := by
  obtain ⟨G', μ, h⟩ := exists_isQuantumXMutation q (qk := q) (d := ![2, 1])
    (fun i => by fin_cases i <;> simp) (G := !![0, 1; -1, 0])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp) 1 (by simp)
  have hε : (Matrix.of fun i j => (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j *
      ((![2, 1] : Fin 2 → ℕ) j : ℤ)) = !![0, 1; -2, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hε] at h
  exact ⟨G', μ, h, h.one_left.2.2.2.2.2.1, map_of_eq_one h (by decide) rfl⟩

/-- The parameter of the direction is part of the data: for the seed of type `B₂` over a domain
in which `20 ≠ 0`, the quantum mutations in the direction `0` for the two square roots `2` and
`-2` of `q = 4`, between the same cluster coordinates, are different. -/
theorem ne_of_root_ne {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
    {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ} (h20 : (20 : R) ≠ 0)
    {q r r' : Rˣ} (hr : (r : R) = 2) (hr' : (r' : R) = -2) {X : Fin 2 → FractionField R q ω}
    {X' : Fin 2 → FractionField R q ω'} {μ μ' : FractionField R q ω' ≃ₐ[R] FractionField R q ω}
    (h : IsQuantumXMutation 1 q ![2, 1] !![0, 1; -2, 0] 0 r X X' μ)
    (h' : IsQuantumXMutation 1 q ![2, 1] !![0, 1; -2, 0] 0 r' X X' μ') : μ ≠ μ' := by
  intro hμ
  have h1 := map_of_eq_neg_two h (i := 1) (by decide) rfl
  have h2 := map_of_eq_neg_two h' (i := 1) (by decide) rfl
  rw [← hμ, h1, hr, hr'] at h2
  have h3 := mul_left_cancel₀ (coordinate_ne_zero h 1).1 h2
  have h4 : (20 : R) • X 0 = (1 + (2 : R) • X 0) * (1 + (2 : R) ^ 3 • X 0) -
      (1 + (-2 : R) • X 0) * (1 + (-2 : R) ^ 3 • X 0) := by
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module
  rw [h3, sub_self] at h4
  obtain ⟨-, b, -, hX⟩ := h.one_left.2.2.2.1
  rw [hX 0, ← zero_smul R (toFractionField (R := R) q ω (e q ω (b 0)))] at h4
  exact h20 (smul_toFractionField_e_injective q ω (b 0) h4)

/-- The exchange matrix of an ideal triangulation of the once-punctured torus, with multipliers
`1`: its entries are `0`, `2` and `-2`. -/
abbrev torusMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![0, 2, -2; -2, 0, 2; 2, -2, 0]

/-- The exchange matrix of the once-punctured torus is skew-symmetric. -/
theorem torusMatrix_skew : ∀ i j, torusMatrix i j = -torusMatrix j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The flip of an edge of an ideal triangulation of the once-punctured torus: the quantum
mutation of Fock and Goncharov inverts the coordinate of the flipped edge. -/
theorem xMutation_torus_zero :
    xMutation R q torusMatrix_skew 0 (xCoord q (matrixMutation id torusMatrix 0) 0) =
      (xCoord q torusMatrix 0)⁻¹ :=
  (isQuantumXMutation_xMutation q torusMatrix_skew 0).one_left.2.2.2.2.2.1

/-- The flip of an edge of the once-punctured torus, at the second edge, where the entry
`ε 1 0` is `-2`: the quantum mutation of Fock and Goncharov multiplies its coordinate by
`(1 + q X 0) (1 + q ^ 3 X 0)`. -/
theorem xMutation_torus_one :
    xMutation R q torusMatrix_skew 0 (xCoord q (matrixMutation id torusMatrix 0) 1) =
      xCoord q torusMatrix 1 * ((1 + (q : R) • xCoord q torusMatrix 0) *
        (1 + (q : R) ^ 3 • xCoord q torusMatrix 0)) :=
  map_of_eq_neg_two (isQuantumXMutation_xMutation q torusMatrix_skew 0) (by decide) rfl

/-- The flip of an edge of the once-punctured torus, at the third edge, where the entry `ε 2 0`
is `2`: the quantum mutation of Fock and Goncharov divides its coordinate by
`(1 + q (X 0)⁻¹) (1 + q ^ 3 (X 0)⁻¹)`, so that both formulas occur in one seed. -/
theorem xMutation_torus_two :
    xMutation R q torusMatrix_skew 0 (xCoord q (matrixMutation id torusMatrix 0) 2) =
      xCoord q torusMatrix 2 * ((1 + (q : R) • (xCoord q torusMatrix 0)⁻¹) *
        (1 + (q : R) ^ 3 • (xCoord q torusMatrix 0)⁻¹))⁻¹ :=
  map_of_eq_two (isQuantumXMutation_xMutation q torusMatrix_skew 0) (by decide) rfl

end Examples

section RationalForm

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} [DecidableEq ι]
  {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ}
  {t qk : Rˣ} {d : ι → ℕ} {ε : Matrix ι ι ℤ} {k : ι}
  {X : ι → FractionField R t ω} {X' : ι → FractionField R t ω'}
  {μ : FractionField R t ω' ≃ₐ[R] FractionField R t ω}

omit [DecidableEq ι] in
/-- Scaling the multipliers and the exchange matrix by a positive integer leaves the cluster
coordinates those of the same lattice and form. -/
theorem isSeedCoordinates_scale_iff {Γ : Type*} [AddCommGroup Γ] [UniqueSums Γ]
    {β : Γ →+ Γ →+ ℤ} {N : ℕ} (hN : 0 < N) (A : Matrix ι ι ℤ)
    (Y : ι → FractionField R t β) :
    IsSeedCoordinates t (fun i => N * d i) (N • A) Y ↔ IsSeedCoordinates t d A Y := by
  refine and_congr_right fun _ => exists_congr fun b => and_congr_left fun _ =>
    forall₂_congr fun i j => ?_
  rw [Matrix.smul_apply, nsmul_eq_mul, Nat.cast_mul, mul_left_comm,
    mul_right_inj' (Int.natCast_ne_zero.2 hN.ne')]

/-- Scaling the seed by a positive integer `N`: the form divided by `N` with the multipliers
multiplied by `N` has the same exchange matrix, and its parameter `q = t ^ N` gives the same
`q_k` and the same quantum tori.  So a quantum mutation for the integer form `ω`, the
multipliers `d` and the parameter `t` is one for the rational form `ω / N`, the multipliers
`N * d` and the parameter `t ^ N`, and conversely. -/
theorem isQuantumXMutation_scale_iff {N : ℕ} (hN : 0 < N) :
    IsQuantumXMutation N t (fun i => N * d i) ε k qk X X' μ ↔
      IsQuantumXMutation 1 t d ε k qk X X' μ := by
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [isQuantumXMutation_one_left_iff]
  refine ⟨fun ⟨_, hd, hr, hs, hX, hX', hf⟩ => ?_, fun ⟨hd, hr, hs, hX, hX', hf⟩ => ?_⟩
  · refine ⟨fun i => Nat.pos_of_ne_zero fun h0 => by simpa [h0] using hd i, ?_, fun i j => ?_,
      (isSeedCoordinates_scale_iff hN ε X).1 hX, (isSeedCoordinates_scale_iff hN _ X').1 hX', hf⟩
    · simpa using hr (d k) 1 (by ring)
    · refine mul_left_cancel₀ hN' ?_
      have h1 := hs i j
      push_cast at h1
      linear_combination h1
  · refine ⟨hN, fun i => Nat.mul_pos hN (hd i), fun a b hab => ?_, fun i j => ?_,
      (isSeedCoordinates_scale_iff hN ε X).2 hX, (isSeedCoordinates_scale_iff hN _ X').2 hX', hf⟩
    · have h1 : a = b * d k :=
        Nat.eq_of_mul_eq_mul_right hN (hab.trans (by ring))
      rw [h1, mul_comm, pow_mul, hr]
    · have h1 := hs i j
      push_cast
      linear_combination (N : ℤ) * h1

/-- A seed whose form is not integral: with multipliers `(2, 2)` the exchange matrix
`(0, 1; -1, 0)` comes from the form with `(e 0, e 1) = 1 / 2`.  For `N = 2` the quantum tori are
those of the determinant form with the parameter `t`, so `X 0 * X 1 = q • (X 1 * X 0)` for
`q = t ^ 2`; the parameter `q_k = q ^ (1 / 2)` is `t`, there is exactly one quantum mutation in
the direction of the first index, it sends the second mutated coordinate to
`X 1 * (1 + t X 0)`, and no quantum mutation with an integer form has this exchange matrix and
these multipliers. -/
theorem existsUnique_isQuantumXMutation_half (t : Rˣ) :
    (∃! μ : FractionField R t (form (-1)) ≃ₐ[R] FractionField R t (form 1),
      IsQuantumXMutation 2 t ![2, 2] !![0, 1; -1, 0] 0 t (coord t 1) (coord t (-1)) μ) ∧
    coord (R := R) t 1 0 * coord t 1 1 =
      ((t ^ (2 : ℕ) : Rˣ) : R) • (coord t 1 1 * coord t 1 0) ∧
    (∀ μ : FractionField R t (form (-1)) ≃ₐ[R] FractionField R t (form 1),
      IsQuantumXMutation 2 t ![2, 2] !![0, 1; -1, 0] 0 t (coord t 1) (coord t (-1)) μ →
        μ (coord t (-1) 1) = coord t 1 1 * (1 + (t : R) • coord t 1 0)) ∧
    ∀ (s r : Rˣ) (Y : Fin 2 → FractionField R s (form 1))
      (Y' : Fin 2 → FractionField R s (form (-1)))
      (μ : FractionField R s (form (-1)) ≃ₐ[R] FractionField R s (form 1)),
      ¬ IsQuantumXMutation 1 s ![2, 2] !![0, 1; -1, 0] 0 r Y Y' μ := by
  have hd : (![2, 2] : Fin 2 → ℕ) = fun i => 2 * (1 : Fin 2 → ℕ) i := by
    funext i
    fin_cases i <;> rfl
  have hε : ∀ i j, (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) i j * ((1 : Fin 2 → ℕ) i) =
      -((!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) j i * ((1 : Fin 2 → ℕ) j)) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have hX : IsSeedCoordinates t 1 !![0, 1; -1, 0] (coord (R := R) t 1) := by
    simpa using isSeedCoordinates_coord (R := R) t 1
  have hX' : IsSeedCoordinates t 1 (matrixMutation id !![0, 1; -1, 0] 0)
      (coord (R := R) t (-1)) := by
    have h1 : matrixMutation id (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 0 =
        !![0, -1; 1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matrixMutation]
    rw [h1]
    simpa using isSeedCoordinates_coord (R := R) t (-1)
  refine ⟨?_, ?_, fun μ h => map_of_eq_neg_one h (by decide) rfl, fun s r Y Y' μ h => ?_⟩
  · simp only [hd, isQuantumXMutation_scale_iff two_pos]
    exact existsUnique_isQuantumXMutation (fun _ => one_pos) (pow_one t) hε hX hX'
  · have h1 := seedCoordinates_mul_comm hX (fun _ => one_pos) hε
      (G := !![0, 1; -1, 0]) (by simp) 0 1
    rw [← zpow_natCast]
    convert h1 using 4
    simp
  · have h1 := multiplier_dvd h 1
    simp at h1

end RationalForm

section NonExamples

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*} [DecidableEq ι]
  {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ}
  {q qk : Rˣ}

/-- The identity is never a quantum mutation: it does not invert the coordinate of the
direction. -/
theorem not_isQuantumXMutation_refl {d : ι → ℕ} {ε : Matrix ι ι ℤ} {k : ι}
    {X : ι → FractionField R q ω} :
    ¬ IsQuantumXMutation 1 q d ε k qk X X AlgEquiv.refl := by
  intro h
  have hk : X k = (X k)⁻¹ := h.one_left.2.2.2.2.2.1
  have hkk := diag_eq_zero h k
  obtain ⟨-, b, hb, hX⟩ := h.one_left.2.2.2.1
  have hd : (0 : ℤ) < d k := by exact_mod_cast h.one_left.1 k
  have h0 : ω (b k) (b k) = 0 := by
    have h1 := hb k k
    rw [hkk] at h1
    exact (mul_eq_zero.1 h1).resolve_right hd.ne'
  rw [hX k, FractionField.inv_toFractionField_e, h0, zpow_zero, Units.val_one, one_smul] at hk
  have h2 := toFractionField_e_injective (R := R) q ω hk
  have h3 := congrArg (fun v => b.repr v k) h2
  simp only [map_neg, Module.Basis.repr_self, Finsupp.coe_neg, Pi.neg_apply,
    Finsupp.single_eq_same] at h3
  omega

/-- A symmetric matrix is not skew-symmetrizable: it has no quantum mutation, for any
multipliers. -/
theorem not_isQuantumXMutation_symmetric {d : Fin 2 → ℕ} {k : Fin 2}
    {X : Fin 2 → FractionField R q ω} {X' : Fin 2 → FractionField R q ω'}
    {μ : FractionField R q ω' ≃ₐ[R] FractionField R q ω} :
    ¬ IsQuantumXMutation 1 q d !![0, 1; 1, 0] k qk X X' μ := by
  intro h
  have h1 := h.one_left.2.2.1 0 1
  have h2 := h.one_left.1 0
  have h3 := h.one_left.1 1
  simp only [of_apply, cons_val', cons_val_one, cons_val_zero, one_mul] at h1
  omega

/-- The multipliers are tied to the exchange matrix: the matrix `(0, 1; -2, 0)` of type `B₂`
has no quantum mutation with multipliers `(1, 1)` or `(1, 2)`. -/
theorem not_isQuantumXMutation_B2 {k : Fin 2} {X : Fin 2 → FractionField R q ω}
    {X' : Fin 2 → FractionField R q ω'} {μ : FractionField R q ω' ≃ₐ[R] FractionField R q ω} :
    ¬ IsQuantumXMutation 1 q 1 !![0, 1; -2, 0] k qk X X' μ ∧
      ¬ IsQuantumXMutation 1 q ![1, 2] !![0, 1; -2, 0] k qk X X' μ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h.one_left.2.2.1 0 1
    simp at h1
  · have h1 := h.one_left.2.2.1 0 1
    simp at h1

/-- The parameter of a direction with multiplier `2` is a square root of `q`: the unit `q`
itself serves only if `q = 1`. -/
theorem eq_one_of_isQuantumXMutation_B2 {X : Fin 2 → FractionField R q ω}
    {X' : Fin 2 → FractionField R q ω'} {μ : FractionField R q ω' ≃ₐ[R] FractionField R q ω}
    (h : IsQuantumXMutation 1 q ![2, 1] !![0, 1; -2, 0] 0 q X X' μ) : q = 1 := by
  have h1 := h.one_left.2.1
  simp only [cons_val_zero] at h1
  rw [sq] at h1
  exact mul_eq_left.1 h1

/-- A form has no denominator `0`: for `N = 0` the exchange matrix would not be tied to the form
of the quantum torus, so this is no seed. -/
theorem not_isQuantumXMutation_zero_left {d : ι → ℕ} {ε : Matrix ι ι ℤ} {k : ι}
    {X : ι → FractionField R q ω} {X' : ι → FractionField R q ω'}
    {μ : FractionField R q ω' ≃ₐ[R] FractionField R q ω} :
    ¬ IsQuantumXMutation 0 q d ε k qk X X' μ :=
  fun h => h.1.false

/-- The multipliers of a seed are positive: a seed with a multiplier `0` has no quantum mutation,
for any denominator of the form. -/
theorem not_isQuantumXMutation_multiplier_zero {N : ℕ} {d : ι → ℕ} {ε : Matrix ι ι ℤ} {k i : ι}
    {X : ι → FractionField R q ω} {X' : ι → FractionField R q ω'}
    {μ : FractionField R q ω' ≃ₐ[R] FractionField R q ω} (hi : d i = 0) :
    ¬ IsQuantumXMutation N q d ε k qk X X' μ :=
  fun h => (h.2.1 i).ne' hi

/-- The sign of the exchange matrix matters: a quantum mutation of a seed with a nonzero
exchange matrix is not a quantum mutation for the opposite matrix. -/
theorem not_isQuantumXMutation_neg {d : ι → ℕ} {ε : Matrix ι ι ℤ} {k : ι}
    {X : ι → FractionField R q ω} {X' : ι → FractionField R q ω'}
    {μ : FractionField R q ω' ≃ₐ[R] FractionField R q ω}
    (h : IsQuantumXMutation 1 q d ε k qk X X' μ) (hε : ε ≠ 0) :
    ¬ IsQuantumXMutation 1 q d (-ε) k qk X X' μ := by
  intro h'
  have h1 := seedCoordinates_matrix_eq h.one_left.2.2.2.1 h'.one_left.2.2.2.1
  refine hε ?_
  ext i j
  have h2 := congrFun (congrFun h1 i) j
  rw [Matrix.neg_apply] at h2
  rw [Matrix.zero_apply]
  omega

end NonExamples

end QuantumXMutationSanity

end Cluster
