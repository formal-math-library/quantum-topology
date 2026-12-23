/-
The lattices spanned by multiples of the standard basis vectors of the plane, and the matrices
of determinant one that map a lattice onto itself.
-/
import Canon.Lemmas.BruhatTits.Plane
import Canon.Lemmas.Matrix.TraceFinTwo
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The lattices `R ϖ^a e₁ + R ϖ^b e₂`, and matrices of determinant one

For a discrete valuation ring `R` with fraction field `K` and a uniformiser `ϖ`, the lattices
`diagLattice ϖ a b = R ϖ^a e₁ + R ϖ^b e₂` of the plane `K²`, for integers `a` and `b`, are
the lattices of the standard apartment. Their inclusions, homotheties and neighbours are
computed in terms of the exponents. The same lattices, and their images `R ϖ^a f₁ + R ϖ^b f₂`
for a basis `f₁`, `f₂` of the plane, are also given by their generators.

The second part is about `g` in `SL₂(K)`:

* `g` maps the standard lattice `R²` onto itself exactly when its entries lie in `R`;
* `g` maps the lattice `R e₁ + R ϖ e₂` onto itself exactly when its diagonal entries, `ϖ` times
  its upper right entry and `ϖ⁻¹` times its lower left entry lie in `R`;
* if `g L` is homothetic to a lattice `L`, then `g L = L`;
* `g` maps some lattice onto itself exactly when its trace lies in `R`.

As in `Canon.Lemmas.BruhatTits.Plane`, nothing here depends on the definitions of
`Canon.BruhatTits.Tree`.
-/

open scoped Pointwise

namespace BruhatTitsB

section General

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]

/-- The lattice `R ϖ^a e₁ + R ϖ^b e₂` of the plane `K²`, for integers `a` and `b`: the image
of the standard lattice under the diagonal matrix with entries `ϖ^a` and `ϖ^b`. -/
def diagLattice (ϖ : R) (a b : ℤ) : Submodule R (Fin 2 → K) :=
  mapMat (Matrix.diagonal ![algebraMap R K ϖ ^ a, algebraMap R K ϖ ^ b]) (stdLattice R K)

/-- The lattice `R ϖ^0 e₁ + R ϖ^0 e₂` is the standard lattice. -/
theorem diagLattice_zero_zero (ϖ : R) : diagLattice (K := K) ϖ 0 0 = stdLattice R K := by
  have : Matrix.diagonal ![algebraMap R K ϖ ^ (0 : ℤ), algebraMap R K ϖ ^ (0 : ℤ)] =
      (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [diagLattice, this, mapMat_one]

/-- A vector lies in `R ϖ^a e₁ + R ϖ^b e₂` exactly when its coordinates, divided by `ϖ^a` and
`ϖ^b`, lie in the image of `R`. -/
theorem mem_diagLattice {ϖ : R} (hϖ : algebraMap R K ϖ ≠ 0) {a b : ℤ} {v : Fin 2 → K} :
    v ∈ diagLattice ϖ a b ↔
      algebraMap R K ϖ ^ (-a) * v 0 ∈ Set.range (algebraMap R K) ∧
        algebraMap R K ϖ ^ (-b) * v 1 ∈ Set.range (algebraMap R K) := by
  rw [diagLattice, mem_mapMat]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_stdLattice] at hw
    have h0 : algebraMap R K ϖ ^ (-a) * (algebraMap R K ϖ ^ a * w 0) = w 0 := by
      rw [← mul_assoc, ← zpow_add₀ hϖ, neg_add_cancel, zpow_zero, one_mul]
    have h1 : algebraMap R K ϖ ^ (-b) * (algebraMap R K ϖ ^ b * w 1) = w 1 := by
      rw [← mul_assoc, ← zpow_add₀ hϖ, neg_add_cancel, zpow_zero, one_mul]
    simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [h0, h1]
    exact ⟨hw 0, hw 1⟩
  · rintro ⟨h0, h1⟩
    refine ⟨![algebraMap R K ϖ ^ (-a) * v 0, algebraMap R K ϖ ^ (-b) * v 1], ?_, ?_⟩
    · rw [mem_stdLattice]
      exact Fin.forall_fin_two.2 ⟨by simpa using h0, by simpa using h1⟩
    · refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
      · simp only [Matrix.mulVec_diagonal, Matrix.cons_val_zero]
        rw [← mul_assoc, ← zpow_add₀ hϖ, add_neg_cancel, zpow_zero, one_mul]
      · simp only [Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← mul_assoc, ← zpow_add₀ hϖ, add_neg_cancel, zpow_zero, one_mul]

/-- The lattice `R ϖ^a e₁ + R ϖ^b e₂` is finitely generated and spans the plane. -/
theorem isLattice_diagLattice {ϖ : R} (hϖ : algebraMap R K ϖ ≠ 0) (a b : ℤ) :
    (diagLattice (K := K) ϖ a b).IsLattice K := by
  have hdet : (Matrix.diagonal ![algebraMap R K ϖ ^ a, algebraMap R K ϖ ^ b]).det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    exact mul_ne_zero (zpow_ne_zero _ hϖ) (zpow_ne_zero _ hϖ)
  exact isLattice_mapMat (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet) isLattice_stdLattice

/-- Multiplication by `ϖ^k` shifts both exponents of `R ϖ^a e₁ + R ϖ^b e₂` by `k`. -/
theorem zpow_smul_diagLattice {ϖ : R} (hϖ : algebraMap R K ϖ ≠ 0) (k a b : ℤ) :
    algebraMap R K ϖ ^ k • diagLattice (K := K) ϖ a b = diagLattice ϖ (a + k) (b + k) := by
  ext v
  rw [mem_smul_iff₀ (zpow_ne_zero _ hϖ), mem_diagLattice hϖ, mem_diagLattice hϖ]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← zpow_neg, ← zpow_add₀ hϖ, ← zpow_add₀ hϖ, neg_add, neg_add]

/-! ### Lattices given by a basis -/

/-- The submodule spanned by two vectors `f₁`, `f₂` is the image of the standard lattice under
the matrix with columns `f₁`, `f₂`. -/
theorem span_pair_eq_mapMat (f₁ f₂ : Fin 2 → K) :
    Submodule.span R {f₁, f₂} = mapMat (Matrix.of ![f₁, f₂]).transpose (stdLattice R K) := by
  rw [stdLattice, mapMat_span, ← Set.range_comp]
  congr 1
  have : (Matrix.of ![f₁, f₂]).transpose.mulVec ∘ (Pi.basisFun K (Fin 2)) = ![f₁, f₂] := by
    funext j
    ext i
    fin_cases j <;> simp [Matrix.mulVec_single]
  rw [this, Matrix.range_cons_cons_empty]

/-- The standard lattice is spanned by the standard basis vectors `(1, 0)` and `(0, 1)`. -/
theorem span_pair_eq_stdLattice :
    Submodule.span R {![(1 : K), 0], ![0, 1]} = stdLattice R K := by
  have : (Matrix.of ![![(1 : K), 0], ![0, 1]]).transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [span_pair_eq_mapMat, this, mapMat_one]

/-- The submodule spanned by `ϖ^a f₁` and `ϖ^b f₂` is the image of the lattice
`R ϖ^a e₁ + R ϖ^b e₂` under the matrix with columns `f₁`, `f₂`. -/
theorem span_pair_smul_eq_mapMat (ϖ : R) (a b : ℤ) (f₁ f₂ : Fin 2 → K) :
    Submodule.span R {algebraMap R K ϖ ^ a • f₁, algebraMap R K ϖ ^ b • f₂} =
      mapMat (Matrix.of ![f₁, f₂]).transpose (diagLattice ϖ a b) := by
  have : (Matrix.of ![algebraMap R K ϖ ^ a • f₁, algebraMap R K ϖ ^ b • f₂]).transpose =
      (Matrix.of ![f₁, f₂]).transpose *
        Matrix.diagonal ![algebraMap R K ϖ ^ a, algebraMap R K ϖ ^ b] := by
    ext i j
    fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [span_pair_eq_mapMat, this, mapMat_mul, diagLattice]

/-- Multiplying both vectors of a pair by `ϖ` multiplies the module that they span by `ϖ`. -/
theorem span_pair_zpow_one_smul (ϖ : R) (f₁ f₂ : Fin 2 → K) :
    Submodule.span R {algebraMap R K ϖ ^ (1 : ℤ) • f₁, algebraMap R K ϖ ^ ((0 : ℤ) + 1) • f₂} =
      algebraMap R K ϖ • Submodule.span R {f₁, f₂} := by
  rw [zero_add, zpow_one, Submodule.smul_span, Set.smul_set_insert, Set.smul_set_singleton]

/-- The lattice `R ϖ^a e₁ + R ϖ^b e₂` is spanned by the vectors `(ϖ^a, 0)` and `(0, ϖ^b)`. -/
theorem span_pair_eq_diagLattice (ϖ : R) (a b : ℤ) :
    Submodule.span R {![algebraMap R K ϖ ^ a, 0], ![0, algebraMap R K ϖ ^ b]} =
      diagLattice ϖ a b := by
  have : (Matrix.of ![![algebraMap R K ϖ ^ a, 0], ![0, algebraMap R K ϖ ^ b]]).transpose =
      Matrix.diagonal ![algebraMap R K ϖ ^ a, algebraMap R K ϖ ^ b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [span_pair_eq_mapMat, this, diagLattice]

/-- The lattice `R e₁ + R ϖ e₂` is spanned by the vectors `(1, 0)` and `(0, ϖ)`. -/
theorem span_pair_eq_diagLattice_zero_one (ϖ : R) :
    Submodule.span R {![(1 : K), 0], ![0, algebraMap R K ϖ]} = diagLattice ϖ 0 1 := by
  have := span_pair_eq_diagLattice (K := K) ϖ 0 1
  rwa [zpow_zero, zpow_one] at this

/-- The lattice `R e₁ + R ϖ² e₂` is spanned by the vectors `(1, 0)` and `(0, ϖ²)`. -/
theorem span_pair_eq_diagLattice_zero_two (ϖ : R) :
    Submodule.span R {![(1 : K), 0], ![0, algebraMap R K ϖ ^ 2]} = diagLattice ϖ 0 2 := by
  have := span_pair_eq_diagLattice (K := K) ϖ 0 2
  rwa [zpow_zero, zpow_ofNat] at this

/-- Two linearly independent vectors of the plane are the columns of an invertible matrix. -/
theorem exists_gl_eq_of_linearIndependent {f₁ f₂ : Fin 2 → K}
    (hf : LinearIndependent K ![f₁, f₂]) :
    ∃ g : GL (Fin 2) K, (g : Matrix (Fin 2) (Fin 2) K) = (Matrix.of ![f₁, f₂]).transpose := by
  have h1 : IsUnit (Matrix.of ![f₁, f₂]) := Matrix.linearIndependent_rows_iff_isUnit.1 hf
  have h2 : IsUnit (Matrix.of ![f₁, f₂]).transpose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact h1
  exact ⟨h2.unit, rfl⟩

/-- Two vectors of the plane whose determinant is not zero are the columns of an invertible
matrix. -/
theorem exists_gl_eq_of_det_ne_zero {f₁ f₂ : Fin 2 → K}
    (hf : (Matrix.of ![f₁, f₂]).det ≠ 0) :
    ∃ g : GL (Fin 2) K, (g : Matrix (Fin 2) (Fin 2) K) = (Matrix.of ![f₁, f₂]).transpose := by
  have h2 : IsUnit (Matrix.of ![f₁, f₂]).transpose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact Ne.isUnit hf
  exact ⟨h2.unit, rfl⟩

end General

section DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- A power `ϖ^k` of a uniformiser, with `k` an integer, lies in the image of `R` exactly when
`k` is not negative. -/
theorem zpow_mem_range_iff {ϖ : R} (hϖ : Irreducible ϖ) (k : ℤ) :
    algebraMap R K ϖ ^ k ∈ Set.range (algebraMap R K) ↔ 0 ≤ k := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  constructor
  · intro h
    by_contra hk
    rw [not_le] at hk
    obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat hk.le
    obtain ⟨r, hr⟩ := h
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hn
      omega
    have h1 : algebraMap R K (r * ϖ ^ n) = 1 := by
      rw [map_mul, hr, hn, map_pow, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hϖ')]
    have h2 : r * ϖ ^ n = 1 := by
      apply IsFractionRing.injective R K
      rw [h1, map_one]
    have h3 : IsUnit (ϖ ^ n) := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h2)
    exact hϖ.not_isUnit ((isUnit_pow_iff hn0).1 h3)
  · intro hk
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    exact ⟨ϖ ^ n, by rw [map_pow, zpow_natCast]⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- The standard lattice is not the whole plane. -/
theorem stdLattice_ne_top {ϖ : R} (hϖ : Irreducible ϖ) : stdLattice R K ≠ ⊤ := by
  intro h
  have h1 : (algebraMap R K ϖ)⁻¹ • stdLattice R K ≤ stdLattice R K := by
    rw [h]
    exact le_top
  rw [smul_stdLattice_le_iff, ← zpow_neg_one, zpow_mem_range_iff hϖ] at h1
  omega

/-- The multiple of a lattice by the image of a unit of `R` is the lattice itself. -/
theorem unit_smul_eq {L : Submodule R (Fin 2 → K)} (hL : L.IsLattice K) (u : Rˣ) :
    algebraMap R K u • L = L := by
  have hu : algebraMap R K u ≠ 0 := by
    have : IsUnit (algebraMap R K u) := (algebraMap R K).isUnit_map u.isUnit
    exact this.ne_zero
  refine (smul_eq_self_iff hL hu).2 ⟨⟨u, rfl⟩, ⟨((u⁻¹ : Rˣ) : R), ?_⟩⟩
  rw [eq_comm, inv_eq_iff_eq_inv, eq_comm]
  refine inv_eq_of_mul_eq_one_left ?_
  rw [← map_mul, Units.mul_inv, map_one]

/-- Every non-zero scalar of `K` is the image of a unit of `R` times an integer power of a
uniformiser. -/
theorem exists_unit_mul_zpow_eq {ϖ : R} (hϖ : Irreducible ϖ) {c : K} (hc : c ≠ 0) :
    ∃ (u : Rˣ) (k : ℤ), c = algebraMap R K u * algebraMap R K ϖ ^ k := by
  obtain ⟨k, u, h⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ hc
  exact ⟨u, k, by rw [h, Units.smul_def, Algebra.smul_def]⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- Inclusions among the lattices `R ϖ^a e₁ + R ϖ^b e₂`, in terms of the exponents. -/
theorem diagLattice_le_diagLattice_iff {ϖ : R} (hϖ : Irreducible ϖ) {a b a' b' : ℤ} :
    diagLattice (K := K) ϖ a b ≤ diagLattice ϖ a' b' ↔ a' ≤ a ∧ b' ≤ b := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  constructor
  · intro h
    constructor
    · have hmem : (![algebraMap R K ϖ ^ a, 0] : Fin 2 → K) ∈ diagLattice (K := K) ϖ a b := by
        rw [mem_diagLattice hϖ']
        refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩
        · simp only [Matrix.cons_val_zero]
          rw [map_one, ← zpow_add₀ hϖ', neg_add_cancel, zpow_zero]
        · simp
      have := ((mem_diagLattice hϖ').1 (h hmem)).1
      simp only [Matrix.cons_val_zero] at this
      rw [← zpow_add₀ hϖ', zpow_mem_range_iff hϖ] at this
      omega
    · have hmem : (![0, algebraMap R K ϖ ^ b] : Fin 2 → K) ∈ diagLattice (K := K) ϖ a b := by
        rw [mem_diagLattice hϖ']
        refine ⟨⟨0, ?_⟩, ⟨1, ?_⟩⟩
        · simp
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
          rw [map_one, ← zpow_add₀ hϖ', neg_add_cancel, zpow_zero]
      have := ((mem_diagLattice hϖ').1 (h hmem)).2
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      rw [← zpow_add₀ hϖ', zpow_mem_range_iff hϖ] at this
      omega
  · rintro ⟨ha, hb⟩ v hv
    rw [mem_diagLattice hϖ'] at hv ⊢
    constructor
    · have h1 : algebraMap R K ϖ ^ (-a') * v 0 =
          algebraMap R K ϖ ^ (a - a') * (algebraMap R K ϖ ^ (-a) * v 0) := by
        rw [← mul_assoc, ← zpow_add₀ hϖ']
        congr 2
        ring
      rw [h1]
      exact Subring.mul_mem (algebraMap R K).range
        ((zpow_mem_range_iff hϖ _).2 (by omega)) hv.1
    · have h1 : algebraMap R K ϖ ^ (-b') * v 1 =
          algebraMap R K ϖ ^ (b - b') * (algebraMap R K ϖ ^ (-b) * v 1) := by
        rw [← mul_assoc, ← zpow_add₀ hϖ']
        congr 2
        ring
      rw [h1]
      exact Subring.mul_mem (algebraMap R K).range
        ((zpow_mem_range_iff hϖ _).2 (by omega)) hv.2

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- Equality among the lattices `R ϖ^a e₁ + R ϖ^b e₂`, in terms of the exponents. -/
theorem diagLattice_eq_diagLattice_iff {ϖ : R} (hϖ : Irreducible ϖ) {a b a' b' : ℤ} :
    diagLattice (K := K) ϖ a b = diagLattice ϖ a' b' ↔ a = a' ∧ b = b' := by
  rw [le_antisymm_iff, diagLattice_le_diagLattice_iff hϖ, diagLattice_le_diagLattice_iff hϖ]
  omega

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- Strict inclusions among the lattices `R ϖ^a e₁ + R ϖ^b e₂`, in terms of the exponents. -/
theorem diagLattice_lt_diagLattice_iff {ϖ : R} (hϖ : Irreducible ϖ) {a b a' b' : ℤ} :
    diagLattice (K := K) ϖ a b < diagLattice ϖ a' b' ↔
      a' ≤ a ∧ b' ≤ b ∧ (a' < a ∨ b' < b) := by
  rw [lt_iff_le_not_ge, diagLattice_le_diagLattice_iff hϖ, diagLattice_le_diagLattice_iff hϖ]
  omega

/-- Every multiple of `R ϖ^a e₁ + R ϖ^b e₂` by a non-zero scalar of `K` is the lattice with
both exponents shifted by one integer. -/
theorem exists_smul_diagLattice_eq {ϖ : R} (hϖ : Irreducible ϖ) {c : K} (hc : c ≠ 0)
    (a b : ℤ) : ∃ k : ℤ, c • diagLattice (K := K) ϖ a b = diagLattice ϖ (a + k) (b + k) := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  obtain ⟨u, k, rfl⟩ := exists_unit_mul_zpow_eq hϖ hc
  refine ⟨k, ?_⟩
  rw [← smul_smul, zpow_smul_diagLattice hϖ', unit_smul_eq (isLattice_diagLattice hϖ' _ _)]

/-- Two of the lattices `R ϖ^a e₁ + R ϖ^b e₂` are homothetic exactly when the differences of
their exponents agree. -/
theorem exists_smul_diagLattice_eq_iff {ϖ : R} (hϖ : Irreducible ϖ) {a b a' b' : ℤ} :
    (∃ c : K, c ≠ 0 ∧ diagLattice (K := K) ϖ a b = c • diagLattice ϖ a' b') ↔
      b - a = b' - a' := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨k, hk⟩ := exists_smul_diagLattice_eq hϖ hc a' b'
    rw [hk, diagLattice_eq_diagLattice_iff hϖ] at h
    omega
  · intro h
    refine ⟨algebraMap R K ϖ ^ (a - a'), zpow_ne_zero _ hϖ', ?_⟩
    rw [zpow_smul_diagLattice hϖ', diagLattice_eq_diagLattice_iff hϖ]
    omega

/-- Two of the lattices `R ϖ^a e₁ + R ϖ^b e₂` have multiples `L` and `L'` with
`ϖ L' < L < L'` exactly when the differences of their exponents differ by one. -/
theorem exists_smul_diagLattice_between_iff {ϖ : R} (hϖ : Irreducible ϖ) {a b a' b' : ℤ} :
    (∃ c : K, c ≠ 0 ∧
        algebraMap R K ϖ • diagLattice (K := K) ϖ a' b' < c • diagLattice ϖ a b ∧
        c • diagLattice (K := K) ϖ a b < diagLattice ϖ a' b') ↔
      (b - a) - (b' - a') = 1 ∨ (b - a) - (b' - a') = -1 := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  have hsmul : algebraMap R K ϖ • diagLattice (K := K) ϖ a' b' =
      diagLattice ϖ (a' + 1) (b' + 1) := by
    have := zpow_smul_diagLattice (K := K) hϖ' 1 a' b'
    rwa [zpow_one] at this
  rw [hsmul]
  constructor
  · rintro ⟨c, hc, h1, h2⟩
    obtain ⟨k, hk⟩ := exists_smul_diagLattice_eq hϖ hc a b
    rw [hk, diagLattice_lt_diagLattice_iff hϖ] at h1 h2
    omega
  · intro h
    rcases h with h | h
    · refine ⟨algebraMap R K ϖ ^ (a' - a), zpow_ne_zero _ hϖ', ?_⟩
      rw [zpow_smul_diagLattice hϖ', diagLattice_lt_diagLattice_iff hϖ,
        diagLattice_lt_diagLattice_iff hϖ]
      omega
    · refine ⟨algebraMap R K ϖ ^ (a' - a + 1), zpow_ne_zero _ hϖ', ?_⟩
      rw [zpow_smul_diagLattice hϖ', diagLattice_lt_diagLattice_iff hϖ,
        diagLattice_lt_diagLattice_iff hϖ]
      omega

/-- The images under an invertible matrix `g` of two of the lattices `R ϖ^a e₁ + R ϖ^b e₂`,
that is, two lattices `R ϖ^a f₁ + R ϖ^b f₂` for the basis `f = (g e₁, g e₂)`, are homothetic
exactly when the differences of their exponents agree. -/
theorem exists_smul_mapMat_diagLattice_eq_iff {ϖ : R} (hϖ : Irreducible ϖ) (g : GL (Fin 2) K)
    {a b a' b' : ℤ} :
    (∃ c : K, c ≠ 0 ∧ mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice (K := K) ϖ a b) =
        c • mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ a' b')) ↔
      b - a = b' - a' := by
  rw [← exists_smul_diagLattice_eq_iff (K := K) hϖ]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [← mapMat_smul]
  exact (mapMat_injective g).eq_iff

/-- The images under an invertible matrix `g` of two of the lattices `R ϖ^a e₁ + R ϖ^b e₂`
have multiples `L` and `L'` with `ϖ L' < L < L'` exactly when the differences of their
exponents differ by one. -/
theorem exists_smul_mapMat_diagLattice_between_iff {ϖ : R} (hϖ : Irreducible ϖ)
    (g : GL (Fin 2) K) {a b a' b' : ℤ} :
    (∃ c : K, c ≠ 0 ∧
        algebraMap R K ϖ • mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice (K := K) ϖ a' b') <
          c • mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ a b) ∧
        c • mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice (K := K) ϖ a b) <
          mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ a' b')) ↔
      (b - a) - (b' - a') = 1 ∨ (b - a) - (b' - a') = -1 := by
  rw [← exists_smul_diagLattice_between_iff (K := K) hϖ]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [← mapMat_smul, ← mapMat_smul, mapMat_lt_mapMat_iff, mapMat_lt_mapMat_iff]

end DVR

/-! ### Matrices of determinant one -/

section General

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]

/-- A matrix of determinant one and its inverse act on submodules as mutually inverse maps. -/
theorem mapMat_inv_mapMat_sl (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (L : Submodule R (Fin 2 → K)) :
    mapMat ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
      (mapMat (g : Matrix (Fin 2) (Fin 2) K) L) = L := by
  rw [← mapMat_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, mapMat_one]

/-- A matrix of determinant one and its inverse act on submodules as mutually inverse maps. -/
theorem mapMat_mapMat_inv_sl (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (L : Submodule R (Fin 2 → K)) :
    mapMat (g : Matrix (Fin 2) (Fin 2) K)
      (mapMat ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) L) = L := by
  rw [← mapMat_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, mapMat_one]

/-- If a matrix of determinant one and its inverse both map a submodule into itself, they map
it onto itself. -/
theorem mapMat_eq_of_le_of_inv_le (g : Matrix.SpecialLinearGroup (Fin 2) K)
    {L : Submodule R (Fin 2 → K)} (h : mapMat (g : Matrix (Fin 2) (Fin 2) K) L ≤ L)
    (h' : mapMat ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) L ≤ L) :
    mapMat (g : Matrix (Fin 2) (Fin 2) K) L = L := by
  refine le_antisymm h ?_
  have := mapMat_mono (g : Matrix (Fin 2) (Fin 2) K) h'
  rwa [mapMat_mapMat_inv_sl] at this

/-- The entries of the inverse of a matrix of determinant one with entries in the image of `R`
lie in the image of `R`. -/
theorem inv_apply_mem_range (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (h : ∀ i j, (g : Matrix (Fin 2) (Fin 2) K) i j ∈ Set.range (algebraMap R K)) (i j : Fin 2) :
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) i j ∈
      Set.range (algebraMap R K) := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have hneg : ∀ x : K, x ∈ Set.range (algebraMap R K) → -x ∈ Set.range (algebraMap R K) :=
    fun x hx => Subring.neg_mem (algebraMap R K).range hx
  fin_cases i <;> fin_cases j
  · simpa using h 1 1
  · simpa using hneg _ (h 0 1)
  · simpa using hneg _ (h 1 0)
  · simpa using h 0 0

/-- A matrix of determinant one with entries in the image of `R` maps the standard lattice
onto itself. -/
theorem mapMat_stdLattice_eq_of_apply_mem_range (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (h : ∀ i j, (g : Matrix (Fin 2) (Fin 2) K) i j ∈ Set.range (algebraMap R K)) :
    mapMat (g : Matrix (Fin 2) (Fin 2) K) (stdLattice R K) = stdLattice R K :=
  mapMat_eq_of_le_of_inv_le g (mapMat_stdLattice_le_iff.2 h)
    (mapMat_stdLattice_le_iff.2 (inv_apply_mem_range g h))

/-- A matrix of determinant one maps the standard lattice onto itself exactly when its entries
lie in the image of `R`. -/
theorem mapMat_stdLattice_eq_iff (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    mapMat (g : Matrix (Fin 2) (Fin 2) K) (stdLattice R K) = stdLattice R K ↔
      ∀ i j, (g : Matrix (Fin 2) (Fin 2) K) i j ∈ Set.range (algebraMap R K) :=
  ⟨fun h => mapMat_stdLattice_le_iff.1 h.le, mapMat_stdLattice_eq_of_apply_mem_range g⟩

/-- A matrix maps the lattice `R e₁ + R ϖ e₂` into itself exactly when its diagonal entries,
`ϖ` times its upper right entry and `ϖ⁻¹` times its lower left entry lie in the image of `R`. -/
theorem mapMat_diagLattice_zero_one_le_iff {ϖ : R} (hϖ : algebraMap R K ϖ ≠ 0)
    {g : Matrix (Fin 2) (Fin 2) K} :
    mapMat g (diagLattice ϖ 0 1) ≤ diagLattice ϖ 0 1 ↔
      g 0 0 ∈ Set.range (algebraMap R K) ∧
        algebraMap R K ϖ * g 0 1 ∈ Set.range (algebraMap R K) ∧
        (algebraMap R K ϖ)⁻¹ * g 1 0 ∈ Set.range (algebraMap R K) ∧
        g 1 1 ∈ Set.range (algebraMap R K) := by
  have h : mapMat g (diagLattice (K := K) ϖ 0 1) =
      Submodule.span R {g.mulVec ![(1 : K), 0], g.mulVec ![0, algebraMap R K ϖ]} := by
    rw [← span_pair_eq_diagLattice_zero_one, mapMat_span, Set.image_pair]
  have h1 : algebraMap R K ϖ ^ (-(1 : ℤ)) * (g 1 1 * algebraMap R K ϖ) = g 1 1 := by
    rw [zpow_neg_one]
    field_simp
  rw [h, Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    SetLike.mem_coe, mem_diagLattice hϖ, mem_diagLattice hϖ]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add, neg_zero, zpow_zero, one_mul, h1]
  rw [zpow_neg_one, mul_comm (g 0 1)]
  tauto

/-- A matrix of determinant one maps the lattice `R e₁ + R ϖ e₂` onto itself exactly when its
diagonal entries, `ϖ` times its upper right entry and `ϖ⁻¹` times its lower left entry lie in
the image of `R`. -/
theorem mapMat_diagLattice_zero_one_eq_iff {ϖ : R} (hϖ : algebraMap R K ϖ ≠ 0)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ 0 1) = diagLattice ϖ 0 1 ↔
      (g : Matrix (Fin 2) (Fin 2) K) 0 0 ∈ Set.range (algebraMap R K) ∧
        algebraMap R K ϖ * (g : Matrix (Fin 2) (Fin 2) K) 0 1 ∈ Set.range (algebraMap R K) ∧
        (algebraMap R K ϖ)⁻¹ * (g : Matrix (Fin 2) (Fin 2) K) 1 0 ∈ Set.range (algebraMap R K) ∧
        (g : Matrix (Fin 2) (Fin 2) K) 1 1 ∈ Set.range (algebraMap R K) := by
  refine ⟨fun h => (mapMat_diagLattice_zero_one_le_iff hϖ).1 h.le, fun h => ?_⟩
  refine mapMat_eq_of_le_of_inv_le g ((mapMat_diagLattice_zero_one_le_iff hϖ).2 h)
    ((mapMat_diagLattice_zero_one_le_iff hϖ).2 ?_)
  have hneg : ∀ x : K, x ∈ Set.range (algebraMap R K) → -x ∈ Set.range (algebraMap R K) :=
    fun x hx => Subring.neg_mem (algebraMap R K).range hx
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  refine ⟨by simpa using h.2.2.2, by simpa using hneg _ h.2.1, by simpa using hneg _ h.2.2.1,
    by simpa using h.1⟩

/-- The image of a submodule under a multiple `c g` of a matrix is the multiple by `c` of its
image under `g`. -/
theorem smul_mapMat (c : K) (g : Matrix (Fin 2) (Fin 2) K) (L : Submodule R (Fin 2 → K)) :
    mapMat (c • g) L = c • mapMat g L := by
  ext v
  simp only [mem_mapMat, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨g.mulVec w, ⟨w, hw, rfl⟩, by rw [Matrix.smul_mulVec]⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, by rw [Matrix.smul_mulVec]⟩

/-- The trace of a matrix that maps the standard lattice into itself lies in the image of
`R`. -/
theorem trace_mem_range_of_mapMat_stdLattice_le {g : Matrix (Fin 2) (Fin 2) K}
    (h : mapMat g (stdLattice R K) ≤ stdLattice R K) :
    Matrix.trace g ∈ Set.range (algebraMap R K) := by
  rw [Matrix.trace_fin_two]
  have h' := mapMat_stdLattice_le_iff.1 h
  exact Subring.add_mem (algebraMap R K).range (h' 0 0) (h' 1 1)

/-- Cayley–Hamilton for a matrix `g` of determinant one, applied to a vector:
`g v = (tr g) v - g⁻¹ v`. -/
theorem mulVec_eq_trace_smul_sub (g : Matrix.SpecialLinearGroup (Fin 2) K) (v : Fin 2 → K) :
    (g : Matrix (Fin 2) (Fin 2) K).mulVec v =
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) • v -
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec v := by
  have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M.mulVec v)
    (Matrix.add_adjugate_fin_two (g : Matrix (Fin 2) (Fin 2) K))
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  rw [Matrix.SpecialLinearGroup.coe_inv, ← h, add_sub_cancel_right]

/-- If the trace of a matrix `g` of determinant one lies in the image of `R`, then `g` maps the
submodule `L + g L` into itself, for every submodule `L` of the plane. -/
theorem mapMat_sup_mapMat_le (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (h : Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) ∈ Set.range (algebraMap R K))
    (L : Submodule R (Fin 2 → K)) :
    mapMat (g : Matrix (Fin 2) (Fin 2) K) (L ⊔ mapMat (g : Matrix (Fin 2) (Fin 2) K) L) ≤
      L ⊔ mapMat (g : Matrix (Fin 2) (Fin 2) K) L := by
  obtain ⟨t, ht⟩ := h
  rw [mapMat_sup]
  refine sup_le le_sup_right ?_
  intro w hw
  obtain ⟨w', hw', rfl⟩ := mem_mapMat.1 hw
  obtain ⟨v, hv, rfl⟩ := mem_mapMat.1 hw'
  rw [mulVec_eq_trace_smul_sub g, ← ht, algebraMap_smul K t, Matrix.mulVec_mulVec,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_mulVec]
  exact Submodule.sub_mem _
    (Submodule.mem_sup_right (Submodule.smul_mem _ t (mulVec_mem_mapMat _ hv)))
    (Submodule.mem_sup_left hv)

/-- If the trace of a matrix `g` of determinant one lies in the image of `R`, then `g⁻¹` maps
the submodule `L + g L` into itself, for every submodule `L` of the plane. -/
theorem mapMat_inv_sup_mapMat_le (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (h : Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) ∈ Set.range (algebraMap R K))
    (L : Submodule R (Fin 2 → K)) :
    mapMat ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
        (L ⊔ mapMat (g : Matrix (Fin 2) (Fin 2) K) L) ≤
      L ⊔ mapMat (g : Matrix (Fin 2) (Fin 2) K) L := by
  obtain ⟨t, ht⟩ := h
  rw [mapMat_sup, mapMat_inv_mapMat_sl]
  refine sup_le ?_ le_sup_left
  intro w hw
  obtain ⟨v, hv, rfl⟩ := mem_mapMat.1 hw
  have hcomm := mulVec_eq_trace_smul_sub g v
  have hw' : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).mulVec v =
      t • v - (g : Matrix (Fin 2) (Fin 2) K).mulVec v := by
    rw [hcomm, ← ht, algebraMap_smul K t, sub_sub_cancel]
  rw [hw']
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ t hv))
    (Submodule.mem_sup_right (mulVec_mem_mapMat _ hv))

/-- If the trace of a matrix `g` of determinant one lies in the image of `R`, then `g` maps the
submodule `L + g L` onto itself, for every submodule `L` of the plane. -/
theorem mapMat_sup_mapMat_eq (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (h : Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) ∈ Set.range (algebraMap R K))
    (L : Submodule R (Fin 2 → K)) :
    mapMat (g : Matrix (Fin 2) (Fin 2) K) (L ⊔ mapMat (g : Matrix (Fin 2) (Fin 2) K) L) =
      L ⊔ mapMat (g : Matrix (Fin 2) (Fin 2) K) L :=
  mapMat_eq_of_le_of_inv_le g (mapMat_sup_mapMat_le g h L) (mapMat_inv_sup_mapMat_le g h L)

end General

section DVR

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The trace of a matrix that maps a lattice of the plane into itself lies in the image of
`R`. -/
theorem trace_mem_range_of_mapMat_le {L : Submodule R (Fin 2 → K)} (hL : L.IsLattice K)
    {g : Matrix (Fin 2) (Fin 2) K} (h : mapMat g L ≤ L) :
    Matrix.trace g ∈ Set.range (algebraMap R K) := by
  obtain ⟨a, rfl⟩ := exists_mapMat_eq hL
  have h' := mapMat_mono ((a⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) h
  rw [mapMat_inv_mapMat, ← mapMat_mul, ← mapMat_mul] at h'
  have := trace_mem_range_of_mapMat_stdLattice_le h'
  rwa [Matrix.trace_mul_comm, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    one_mul] at this

/-- The determinant of a matrix that maps a lattice of the plane into itself lies in the image
of `R`. -/
theorem det_mem_range_of_mapMat_le {L : Submodule R (Fin 2 → K)} (hL : L.IsLattice K)
    {g : Matrix (Fin 2) (Fin 2) K} (h : mapMat g L ≤ L) :
    g.det ∈ Set.range (algebraMap R K) := by
  obtain ⟨a, rfl⟩ := exists_mapMat_eq hL
  have h' := mapMat_mono ((a⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) h
  rw [mapMat_inv_mapMat, ← mapMat_mul, ← mapMat_mul] at h'
  have hent := mapMat_stdLattice_le_iff.1 h'
  have hdet : (((a⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * g *
      (a : Matrix (Fin 2) (Fin 2) K)).det ∈ Set.range (algebraMap R K) := by
    rw [Matrix.det_fin_two]
    exact Subring.sub_mem (algebraMap R K).range
      (Subring.mul_mem (algebraMap R K).range (hent 0 0) (hent 1 1))
      (Subring.mul_mem (algebraMap R K).range (hent 0 1) (hent 1 0))
  rwa [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul] at hdet

/-- A scalar of `K` whose square lies in the image of `R` lies in the image of `R`. -/
theorem mem_range_of_sq_mem_range {c : K} (hc : c ≠ 0)
    (h : c ^ 2 ∈ Set.range (algebraMap R K)) : c ∈ Set.range (algebraMap R K) := by
  rcases mem_range_or_inv_mem_range (R := R) c with h' | h'
  · exact h'
  · have : c = c ^ 2 * c⁻¹ := by
      field_simp
    rw [this]
    exact Subring.mul_mem (algebraMap R K).range h h'

/-- If a matrix `g` of determinant one maps a lattice `L` of the plane into a multiple `c L`,
then `c⁻¹` lies in the image of `R`. -/
theorem inv_mem_range_of_mapMat_le_smul {L : Submodule R (Fin 2 → K)} (hL : L.IsLattice K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) {c : K} (hc : c ≠ 0)
    (h : mapMat (g : Matrix (Fin 2) (Fin 2) K) L ≤ c • L) :
    c⁻¹ ∈ Set.range (algebraMap R K) := by
  have hle : mapMat (c⁻¹ • (g : Matrix (Fin 2) (Fin 2) K)) L ≤ L := by
    rw [smul_mapMat, ← le_smul_iff₀ hc]
    exact h
  have hdet := det_mem_range_of_mapMat_le hL hle
  rw [Matrix.det_smul, Matrix.SpecialLinearGroup.det_coe, mul_one, Fintype.card_fin] at hdet
  exact mem_range_of_sq_mem_range (inv_ne_zero hc) hdet

/-- If a matrix `g` of determinant one maps a lattice `L` of the plane onto a multiple `c L`,
then `g L = L`: the scalar `c` is a unit of `R`. -/
theorem mapMat_eq_of_mapMat_eq_smul {L : Submodule R (Fin 2 → K)} (hL : L.IsLattice K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) {c : K} (hc : c ≠ 0)
    (h : mapMat (g : Matrix (Fin 2) (Fin 2) K) L = c • L) :
    mapMat (g : Matrix (Fin 2) (Fin 2) K) L = L := by
  have h1 : c⁻¹ ∈ Set.range (algebraMap R K) := inv_mem_range_of_mapMat_le_smul hL g hc h.le
  have h2 : mapMat ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) L =
      c⁻¹ • L := by
    have := congrArg
      (mapMat ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) h
    rw [mapMat_inv_mapMat_sl, mapMat_smul] at this
    conv_rhs => rw [this, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h3 : c ∈ Set.range (algebraMap R K) := by
    simpa using inv_mem_range_of_mapMat_le_smul hL g⁻¹ (inv_ne_zero hc) h2.le
  rw [h]
  exact (smul_eq_self_iff hL hc).2 ⟨h3, h1⟩

/-- The trace criterion: a matrix of determinant one maps some lattice of the plane onto
itself exactly when its trace lies in the image of `R`. -/
theorem exists_isLattice_mapMat_eq_iff (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    (∃ L : Submodule R (Fin 2 → K), L.IsLattice K ∧
        mapMat (g : Matrix (Fin 2) (Fin 2) K) L = L) ↔
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) K) ∈ Set.range (algebraMap R K) := by
  constructor
  · rintro ⟨L, hL, h⟩
    exact trace_mem_range_of_mapMat_le hL h.le
  · intro h
    refine ⟨stdLattice R K ⊔ mapMat (g : Matrix (Fin 2) (Fin 2) K) (stdLattice R K), ?_,
      mapMat_sup_mapMat_eq g h _⟩
    have h1 : (stdLattice R K).IsLattice K := isLattice_stdLattice
    have h2 : (mapMat (g : Matrix (Fin 2) (Fin 2) K) (stdLattice R K)).IsLattice K :=
      isLattice_mapMat (Matrix.SpecialLinearGroup.toGL g) isLattice_stdLattice
    infer_instance

end DVR

end BruhatTitsB
