import Canon.Cluster.QuantumXMutation
import Canon.Lemmas.Cluster.XChart

/-!
# Cluster coordinates of a seed and the quantum mutation with multipliers

The cluster coordinates of a seed (`Cluster.IsSeedCoordinates`), in the skew field of fractions
of the quantum torus of its lattice, make this skew field a skew field of fractions of the
quantum torus of the skew-symmetric matrix `ε̂ i j = (e i, e j)` in the sense of
`Cluster.IsXChart`, for the parameter `q` and, as `q = q_k ^ (d k)`, also of the matrix
`d k • ε̂` for the parameter `q_k`.  The mutation of the matrix `d k • ε̂` in the direction `k` is
`d k` times the matrix of the form of the mutated seed, and the column `k` of `d k • ε̂` is that
of the exchange matrix.  So the quantum mutation of a seed with multipliers
(`Cluster.IsQuantumXMutation`) is the quantum mutation of the skew-symmetric matrix `d k • ε̂`
for the parameter `q_k` (`Cluster.IsXChartMutation`), between the same skew fields with the
same coordinates: `Cluster.IsQuantumXMutation.isXChartMutation` and
`Cluster.isQuantumXMutation_of_isXChartMutation`.

## Main results

* `Cluster.IsSeedCoordinates.isXChart`: the cluster coordinates of a seed are a family
  of generators with the relations of the quantum torus of `ε̂`.
* `Cluster.matrixMutation_smul_eq`: the mutation of `d k • ε̂`.
* `Cluster.IsQuantumXMutation.isXChartMutation`,
  `Cluster.isQuantumXMutation_of_isXChartMutation`: the quantum mutation of a seed with
  multipliers in terms of the one of the skew-symmetric matrix `d k • ε̂`, and conversely.
-/

namespace Cluster

open Skein.QuantumTorus Skein.QuantumTorus.FractionField XMutationModel XChart

variable {R : Type*} [CommRing R] [IsDomain R] {ι : Type*}
  {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] {ω : Λ →+ Λ →+ ℤ}
  {Λ' : Type*} [AddCommGroup Λ'] [UniqueSums Λ'] {ω' : Λ' →+ Λ' →+ ℤ}

omit [UniqueSums Λ] in
/-- A biadditive form on a lattice with a basis is the form of its Gram matrix in the
coordinates of the basis. -/
theorem form_equivFun_symm [Fintype ι] (b : Module.Basis ι ℤ Λ) (x y : ι → ℤ) :
    ω (b.equivFun.symm x) (b.equivFun.symm y) =
      TorusModel.form (Matrix.of fun i j => ω (b i) (b j)) x y := by
  simp only [Module.Basis.equivFun_symm_apply, map_sum, AddMonoidHom.finsetSum_apply, map_zsmul,
    AddMonoidHom.smul_apply, smul_eq_mul, TorusModel.form_apply, dotProduct, Matrix.mulVec,
    Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

omit [UniqueSums Λ] in
/-- The coordinates of a basis vector in its basis. -/
theorem equivFun_symm_single [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ Λ) (i : ι) :
    b.equivFun.symm (Pi.single i 1) = b i := by
  rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single i (fun j _ hj => by
    rw [Pi.single_eq_of_ne hj, zero_smul]) (fun h => absurd (Finset.mem_univ i) h),
    Pi.single_eq_same, one_smul]

/-- The images of the vectors of a basis of the lattice in the skew field of fractions of the
quantum torus, when the Gram matrix `G` of the form in the basis is skew-symmetric: they satisfy
the relations of the quantum torus of `G`, their ordered Laurent monomials are linearly
independent, and they generate the skew field. -/
theorem isXChart_of_basis [Finite ι] (q : Rˣ) (b : Module.Basis ι ℤ Λ) {G : Matrix ι ι ℤ}
    (hG : ∀ i j, G i j = ω (b i) (b j)) (hskew : ∀ i j, G i j = -G j i) :
    IsXChart q G fun i => toFractionField (R := R) q ω (e q ω (b i)) := by
  classical
  have := Fintype.ofFinite ι
  obtain rfl : G = Matrix.of fun i j => ω (b i) (b j) := by
    ext i j
    exact hG i j
  have hN : ∀ x y : ι → ℤ, ω (b.equivFun.symm.toAddEquiv x) (b.equivFun.symm.toAddEquiv y) =
      TorusModel.form (Matrix.of fun i j => ω (b i) (b j)) x y := form_equivFun_symm b
  have h1 := isXChart_map (monomialEquiv (R := R) (q := q) b.equivFun.symm.toAddEquiv hN)
    (isXChart_xCoord q hskew)
  have h2 : (fun i => monomialEquiv (R := R) (q := q) b.equivFun.symm.toAddEquiv hN
      (xCoord q (Matrix.of fun i j => ω (b i) (b j)) i)) =
      fun i => toFractionField (R := R) q ω (e q ω (b i)) := by
    funext i
    rw [xCoord, monomialEquiv_e]
    congr 2
    exact equivFun_symm_single b i
  rwa [h2] at h1

omit [IsDomain R] in
/-- A family with the relations of the quantum torus of a matrix `ε` for the parameter
`q = q_k ^ n` has those of the matrix `n • ε` for the parameter `q_k`. -/
theorem IsXChart.nsmul {D : Type*} [DivisionRing D] [Algebra R D] {q qk : Rˣ} {n : ℕ}
    (hq : qk ^ n = q) {ε : Matrix ι ι ℤ} {X : ι → D} (h : IsXChart q ε X) :
    IsXChart qk (n • ε) X := by
  refine ⟨fun i j => ?_, h.2⟩
  rw [h.1 i j, ← hq, Matrix.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul]
  congr 3
  ring

/-- The mutation of the matrix `d k • ε̂`, for the skew-symmetric matrix `ε̂ i j = ε i j / d j`
of a seed with multipliers `d`, in the direction `k`: it is `d k` times the matrix `ε̂'` of the
mutated seed. -/
theorem matrixMutation_smul_eq [DecidableEq ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    {ε G G' : Matrix ι ι ℤ} (k : ι) (hG : ∀ i j, G i j * d j = ε i j)
    (hG' : ∀ i j, G' i j * d j = matrixMutation id ε k i j) :
    matrixMutation id (d k • G) k = d k • G' := by
  ext i j
  have hdj : (0 : ℤ) < d j := by exact_mod_cast hd j
  have hdk : (0 : ℤ) ≤ d k := Int.natCast_nonneg _
  refine mul_right_cancel₀ hdj.ne' ?_
  rw [Matrix.smul_apply, nsmul_eq_mul, mul_assoc, hG']
  by_cases h : i = k ∨ j = k
  · rw [matrixMutation_of_eq id _ k i j h, matrixMutation_of_eq id _ k i j h, Matrix.smul_apply,
      nsmul_eq_mul, ← hG i j]
    ring
  · rw [not_or] at h
    rw [matrixMutation_of_ne id _ k i j h.1 h.2, matrixMutation_of_ne id _ k i j h.1 h.2]
    simp only [id, Matrix.smul_apply, nsmul_eq_mul, ← hG]
    have h1 : max ((d k : ℤ) * G i k) 0 = d k * max (G i k) 0 := by
      rw [mul_max_of_nonneg _ _ hdk, mul_zero]
    have h2 : max (-((d k : ℤ) * G k j)) 0 = d k * max (-G k j) 0 := by
      rw [mul_max_of_nonneg _ _ hdk, mul_zero, mul_neg]
    have h3 : max (G i k * (d k : ℤ)) 0 = d k * max (G i k) 0 := by
      rw [mul_max_of_nonneg _ _ hdk, mul_zero, mul_comm]
    have h4 : max (-(G k j * (d j : ℤ))) 0 = d j * max (-G k j) 0 := by
      rw [mul_max_of_nonneg _ _ hdj.le, mul_zero, mul_neg, mul_comm]
    rw [h1, h2, h3, h4]
    ring

omit [IsDomain R] [UniqueSums Λ] in
/-- The matrix `ε̂ i j = ε i j / d j` of a skew-symmetrizable matrix `ε` with positive multipliers
`d` is skew-symmetric. -/
theorem skew_of_mul_eq {d : ι → ℕ} (hd : ∀ i, 0 < d i) {ε G : Matrix ι ι ℤ}
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (hG : ∀ i j, G i j * d j = ε i j) (i j : ι) :
    G i j = -G j i := by
  have h1 := hε i j
  rw [← hG i j, ← hG j i] at h1
  have hdi : (0 : ℤ) < d i := by exact_mod_cast hd i
  have hdj : (0 : ℤ) < d j := by exact_mod_cast hd j
  have h2 : (G i j + G j i) * ((d i : ℤ) * d j) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h | h
  · omega
  · exact absurd h (mul_pos hdi hdj).ne'

/-- The matrix `ε̂'` of the mutated seed: for a matrix `ε` with `ε i j = ε̂ i j * d j` and
nonnegative multipliers `d`, the mutation of `ε` in the direction `k` is `ε̂' i j * d j` for an
explicit integer matrix `ε̂'`. -/
theorem exists_mul_eq_matrixMutation [DecidableEq ι] (d : ι → ℕ) {ε G : Matrix ι ι ℤ} (k : ι)
    (hG : ∀ i j, G i j * d j = ε i j) :
    ∃ G' : Matrix ι ι ℤ, ∀ i j, G' i j * d j = matrixMutation id ε k i j := by
  refine ⟨Matrix.of fun i j => if i = k ∨ j = k then -G i j
    else G i j + d k * (max (G i k) 0 * G k j + G i k * max (-G k j) 0), fun i j => ?_⟩
  have hdj : (0 : ℤ) ≤ d j := Int.natCast_nonneg _
  have hdk : (0 : ℤ) ≤ d k := Int.natCast_nonneg _
  by_cases h : i = k ∨ j = k
  · rw [matrixMutation_of_eq id _ k i j h, Matrix.of_apply, if_pos h, ← hG i j, neg_mul]
  · rw [Matrix.of_apply, if_neg h]
    rw [not_or] at h
    rw [matrixMutation_of_ne id _ k i j h.1 h.2]
    simp only [id, ← hG]
    have h3 : max (G i k * (d k : ℤ)) 0 = d k * max (G i k) 0 := by
      rw [mul_max_of_nonneg _ _ hdk, mul_zero, mul_comm]
    have h4 : max (-(G k j * (d j : ℤ))) 0 = d j * max (-G k j) 0 := by
      rw [mul_max_of_nonneg _ _ hdj, mul_zero, mul_neg, mul_comm]
    rw [h3, h4]
    ring

section Seed

variable {q : Rˣ} {d : ι → ℕ} {ε : Matrix ι ι ℤ} {X : ι → FractionField R q ω}

/-- The exchange matrix of a seed is `ε i j = ε̂ i j * d j` for an integer matrix `ε̂`, the matrix
of the form in the basis. -/
theorem IsSeedCoordinates.exists_mul_eq (h : IsSeedCoordinates q d ε X) :
    ∃ G : Matrix ι ι ℤ, ∀ i j, G i j * d j = ε i j := by
  obtain ⟨-, b, hb, -⟩ := h
  exact ⟨Matrix.of fun i j => ω (b i) (b j), hb⟩

/-- The cluster coordinates of a seed with positive multipliers and a skew-symmetrizable
exchange matrix satisfy the relations of the quantum torus of the skew-symmetric matrix `ε̂`,
their ordered Laurent monomials are linearly independent, and they generate the skew field. -/
theorem IsSeedCoordinates.isXChart (h : IsSeedCoordinates q d ε X) (hd : ∀ i, 0 < d i)
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) {G : Matrix ι ι ℤ}
    (hG : ∀ i j, G i j * d j = ε i j) : IsXChart q G X := by
  obtain ⟨hfin, b, hb, hXb⟩ := h
  have hdpos : ∀ j, (0 : ℤ) < d j := fun j => by exact_mod_cast hd j
  have hGb : ∀ i j, G i j = ω (b i) (b j) := fun i j =>
    mul_right_cancel₀ (hdpos j).ne' ((hG i j).trans (hb i j).symm)
  have h1 := isXChart_of_basis (R := R) q b hGb (skew_of_mul_eq hd hε hG)
  rwa [show (fun i => toFractionField (R := R) q ω (e q ω (b i))) = X from
    (funext hXb).symm] at h1

/-- The generators of the skew field of fractions of the quantum torus of a matrix `ε̂` are the
cluster coordinates of the seed with the standard basis of the lattice, for every choice of
multipliers `d`: its exchange matrix is `ε i j = ε̂ i j * d j`. -/
theorem isSeedCoordinates_xCoord [Fintype ι] [DecidableEq ι] (q : Rˣ) (d : ι → ℕ)
    {ε G : Matrix ι ι ℤ} (hG : ∀ i j, G i j * d j = ε i j) :
    IsSeedCoordinates q d ε (xCoord (R := R) q G) := by
  refine ⟨inferInstance, Pi.basisFun ℤ ι, fun i j => ?_, fun i => ?_⟩
  · rw [Pi.basisFun_apply, Pi.basisFun_apply, TorusModel.form_single, hG]
  · rw [xCoord, Pi.basisFun_apply]

/-- The generators `e a` of a quantum torus have different images in the skew field of
fractions. -/
theorem toFractionField_e_injective (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) :
    Function.Injective fun a : Λ => toFractionField (R := R) q ω (e q ω a) :=
  toFractionField_injective.comp (linearIndependent_e (R := R) (q := q) (ω := ω)).injective

/-- A scalar multiple of the image of a generator determines the scalar. -/
theorem smul_toFractionField_e_injective (q : Rˣ) (ω : Λ →+ Λ →+ ℤ) (a : Λ) :
    Function.Injective fun c : R => c • toFractionField (R := R) q ω (e q ω a) :=
  ((linearIndependent_e (R := R) (q := q) (ω := ω)).map_injOn (toFractionField q ω).toLinearMap
    toFractionField_injective.injOn).smul_left_injective a

/-- The exchange matrix of a seed is determined by its cluster coordinates and multipliers. -/
theorem IsSeedCoordinates.matrix_eq {ε₂ : Matrix ι ι ℤ} (h : IsSeedCoordinates q d ε X)
    (h₂ : IsSeedCoordinates q d ε₂ X) : ε = ε₂ := by
  obtain ⟨-, b, hb, hXb⟩ := h
  obtain ⟨-, b₂, hb₂, hXb₂⟩ := h₂
  have hbb : ∀ i, b i = b₂ i := fun i =>
    toFractionField_e_injective (R := R) q ω ((hXb i).symm.trans (hXb₂ i))
  ext i j
  rw [← hb i j, ← hb₂ i j, hbb i, hbb j]

end Seed

section Bridge

variable [DecidableEq ι] {q qk : Rˣ} {d : ι → ℕ} {ε : Matrix ι ι ℤ} {k : ι}
  {X : ι → FractionField R q ω} {X' : ι → FractionField R q ω'}
  {μ : FractionField R q ω' ≃ₐ[R] FractionField R q ω}

/-- The quantum mutation for an integer-valued form, `N = 1`: the parameter of the quantum tori
is `q` itself and `ω (b i) (b j) * d j = ε i j`. -/
theorem isQuantumXMutation_one_left_iff :
    IsQuantumXMutation 1 q d ε k qk X X' μ ↔
      (∀ i, 0 < d i) ∧ qk ^ d k = q ∧ (∀ i j, ε i j * d i = -(ε j i * d j)) ∧
      IsSeedCoordinates q d ε X ∧ IsSeedCoordinates q d (matrixMutation id ε k) X' ∧
      μ (X' k) = (X k)⁻¹ ∧ ∀ i : ι, i ≠ k →
        (ε i k ≤ 0 → μ (X' i) = X i *
          ((List.range (ε i k).natAbs).map fun a : ℕ => 1 + (qk : R) ^ (2 * a + 1) • X k).prod) ∧
        (0 ≤ ε i k → μ (X' i) = X i *
          (((List.range (ε i k).natAbs).map fun a : ℕ =>
            1 + (qk : R) ^ (2 * a + 1) • (X k)⁻¹).prod)⁻¹) := by
  have hroot : (∀ a b : ℕ, a * 1 = b * d k → qk ^ a = q ^ b) ↔ qk ^ d k = q :=
    ⟨fun h => by simpa using h (d k) 1 (by simp), fun h a b hab => by
      rw [Nat.mul_one] at hab
      rw [hab, mul_comm, pow_mul, h]⟩
  simp only [IsQuantumXMutation, hroot, one_smul, Nat.one_pos, true_and]

/-- The components of a quantum mutation for an integer-valued form. -/
theorem IsQuantumXMutation.one_left (h : IsQuantumXMutation 1 q d ε k qk X X' μ) :
    (∀ i, 0 < d i) ∧ qk ^ d k = q ∧ (∀ i j, ε i j * d i = -(ε j i * d j)) ∧
      IsSeedCoordinates q d ε X ∧ IsSeedCoordinates q d (matrixMutation id ε k) X' ∧
      μ (X' k) = (X k)⁻¹ ∧ ∀ i : ι, i ≠ k →
        (ε i k ≤ 0 → μ (X' i) = X i *
          ((List.range (ε i k).natAbs).map fun a : ℕ => 1 + (qk : R) ^ (2 * a + 1) • X k).prod) ∧
        (0 ≤ ε i k → μ (X' i) = X i *
          (((List.range (ε i k).natAbs).map fun a : ℕ =>
            1 + (qk : R) ^ (2 * a + 1) • (X k)⁻¹).prod)⁻¹) :=
  isQuantumXMutation_one_left_iff.1 h

/-- The cluster coordinates of two seeds with positive multipliers `d`, for a skew-symmetrizable
exchange matrix `ε` and for its mutation in the direction `k`, make the two skew fields skew
fields of fractions of the quantum tori of the skew-symmetric matrix `d k • ε̂` and of its
mutation, for the parameter `q_k`. -/
theorem isXChart_of_isSeedCoordinates (hd : ∀ i, 0 < d i) (hq : qk ^ d k = q)
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (hX : IsSeedCoordinates q d ε X)
    (hX' : IsSeedCoordinates q d (matrixMutation id ε k) X') {G : Matrix ι ι ℤ}
    (hG : ∀ i j, G i j * d j = ε i j) :
    (∀ i j, (d k • G) i j = -(d k • G) j i) ∧ IsXChart qk (d k • G) X ∧
      IsXChart qk (matrixMutation id (d k • G) k) X' := by
  obtain ⟨hfin, b, hb, hXb⟩ := hX
  obtain ⟨-, b', hb', hXb'⟩ := hX'
  obtain ⟨G', hG'⟩ : ∃ G' : Matrix ι ι ℤ, ∀ i j, G' i j = ω' (b' i) (b' j) :=
    ⟨Matrix.of fun i j => ω' (b' i) (b' j), fun _ _ => rfl⟩
  have hdpos : ∀ j, (0 : ℤ) < d j := fun j => by exact_mod_cast hd j
  have hGb : ∀ i j, G i j = ω (b i) (b j) := fun i j =>
    mul_right_cancel₀ (hdpos j).ne' ((hG i j).trans (hb i j).symm)
  have hskew := skew_of_mul_eq hd hε hG
  have hmut : matrixMutation id (d k • G) k = d k • G' :=
    matrixMutation_smul_eq hd k hG fun i j => by rw [hG', hb']
  have hskewk : ∀ i j, (d k • G) i j = -(d k • G) j i := fun i j => by
    rw [Matrix.smul_apply, Matrix.smul_apply, hskew i j, smul_neg]
  have hskew' : ∀ i j, G' i j = -G' j i := by
    intro i j
    have h1 := matrixMutation_skew hskewk k i j
    rw [hmut, Matrix.smul_apply, Matrix.smul_apply, nsmul_eq_mul, nsmul_eq_mul, ← mul_neg] at h1
    exact mul_left_cancel₀ (hdpos k).ne' h1
  refine ⟨hskewk, ?_, ?_⟩
  · have h1 := (isXChart_of_basis (R := R) q b hGb hskew).nsmul hq
    rwa [show (fun i => toFractionField (R := R) q ω (e q ω (b i))) = X from
      (funext hXb).symm] at h1
  · rw [hmut]
    have h1 := (isXChart_of_basis (R := R) q b' hG' hskew').nsmul hq
    rwa [show (fun i => toFractionField (R := R) q ω' (e q ω' (b' i))) = X' from
      (funext hXb').symm] at h1

/-- A quantum mutation of a seed with multipliers `d`, in the direction `k` and with the
parameter `q_k`, is a quantum mutation for the skew-symmetric matrix `d k • ε̂` and the parameter
`q_k`. -/
theorem IsQuantumXMutation.isXChartMutation (h : IsQuantumXMutation 1 q d ε k qk X X' μ)
    {G : Matrix ι ι ℤ} (hG : ∀ i j, G i j * d j = ε i j) :
    IsXChartMutation qk (d k • G) k X X' μ := by
  obtain ⟨hd, hq, hε, hX, hX', hk, hform⟩ := h.one_left
  obtain ⟨h1, h2, h3⟩ := isXChart_of_isSeedCoordinates hd hq hε hX hX' hG
  refine ⟨h1, h2, h3, hk, fun i hi => ?_⟩
  rw [Matrix.smul_apply, nsmul_eq_mul, mul_comm, hG]
  exact hform i hi

/-- Conversely, between the cluster coordinates of two seeds with multipliers, a quantum
mutation for the skew-symmetric matrix `d k • ε̂` and the parameter `q_k` is a quantum mutation
of the seed. -/
theorem isQuantumXMutation_of_isXChartMutation (hd : ∀ i, 0 < d i) (hq : qk ^ d k = q)
    (hε : ∀ i j, ε i j * d i = -(ε j i * d j)) (hX : IsSeedCoordinates q d ε X)
    (hX' : IsSeedCoordinates q d (matrixMutation id ε k) X') {G : Matrix ι ι ℤ}
    (hG : ∀ i j, G i j * d j = ε i j) (h : IsXChartMutation qk (d k • G) k X X' μ) :
    IsQuantumXMutation 1 q d ε k qk X X' μ := by
  refine isQuantumXMutation_one_left_iff.2 ⟨hd, hq, hε, hX, hX', h.2.2.2.1, fun i hi => ?_⟩
  have h1 := h.2.2.2.2 i hi
  rwa [Matrix.smul_apply, nsmul_eq_mul, mul_comm, hG] at h1

end Bridge

end Cluster
