/-
Neighbouring lattices of the plane: the steps behind connectedness and the absence of
circuits in the Bruhat–Tits tree.
-/
import Canon.Lemmas.BruhatTits.Apartment
import Mathlib.Data.Int.LeastGreatest
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Neighbouring lattices of the plane

Let `R` be a discrete valuation ring with fraction field `K` and uniformiser `ϖ`. Two lattices
`L`, `L'` of the plane `K²` are neighbours when `ϖ L' < L < L'`. This file holds the facts on
submodules behind the main properties of the Bruhat–Tits tree:

* no multiple of a lattice is a neighbour of it, and a matrix of determinant one does not move a
  lattice to a multiple of a neighbour;
* any lattice contains a multiple `ϖ^n L` of any other lattice `L`, and the step from `L'` to
  `L' + ϖ L` brings a sublattice `L'` of `L` nearer to `L`;
* the lattices `M ≤ L` with `M + ϖ L = L'`, for a fixed neighbour `L' < L`, are closed under
  passing to neighbours, except for the step from `L'` to `L`;
* the parity of the valuation of `det g` is the same for homothetic lattices `g R²`, and
  changes between neighbours;
* every lattice has three neighbours below it;
* elementary divisors: two lattices have bases `v`, `w` and `v`, `ϖ^j w`, up to a multiple;
* diagonal matrices and the exchange of the basis vectors act on the lattices
  `R ϖ^a e₁ + R ϖ^b e₂` through the exponents, and correct an invertible matrix to one of
  determinant one with the same effect on the edge between `R²` and `R e₁ + R ϖ e₂`.

As in `Canon.Lemmas.BruhatTits.Plane`, nothing here depends on the definitions of
`Canon.BruhatTits.Tree`.
-/

open scoped Pointwise

namespace BruhatTitsB

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- No multiple `c L` of a lattice lies strictly between `ϖ L` and `L`. -/
theorem not_smul_lt_and_smul_lt {ϖ : R} (hϖ : Irreducible ϖ) {L : Submodule R (Fin 2 → K)}
    (hL : L.IsLattice K) {c : K} (hc : c ≠ 0) :
    ¬(algebraMap R K ϖ • L < c • L ∧ c • L < L) := by
  rintro ⟨h1, h2⟩
  rcases smul_trichotomy hϖ hL hc with h | h | h
  · exact h1.not_ge h
  · exact h2.ne h
  · exact lt_irrefl _ (lt_of_lt_of_le h2 (h.trans (algebraMap_smul_le ϖ (c • L))))

/-- If `ϖ L < L' < L` for a lattice `L`, then no multiple `d L` satisfies `d L ≤ L` and
`d L + ϖ L = L'`. -/
theorem not_smul_le_and_sup_eq {ϖ : R} (hϖ : Irreducible ϖ) {L L' : Submodule R (Fin 2 → K)}
    (hL : L.IsLattice K) (h1 : algebraMap R K ϖ • L < L') (h2 : L' < L) {d : K} (hd : d ≠ 0) :
    ¬(d • L ≤ L ∧ d • L ⊔ algebraMap R K ϖ • L = L') := by
  rintro ⟨h3, h4⟩
  have key : d • L = L → False := by
    intro h
    rw [h, sup_eq_left.2 (algebraMap_smul_le ϖ L)] at h4
    exact h2.ne h4.symm
  rcases smul_trichotomy hϖ hL hd with h | h | h
  · rw [sup_eq_right.2 h] at h4
    exact h1.ne h4
  · exact key h
  · exact key (le_antisymm h3 (h.trans (algebraMap_smul_le ϖ _)))

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- A matrix that maps the standard lattice into itself and whose determinant is a unit of `R`
maps the standard lattice onto itself. -/
theorem mapMat_stdLattice_eq_of_le_of_inv_det {h : Matrix (Fin 2) (Fin 2) K}
    (hle : mapMat h (stdLattice R K) ≤ stdLattice R K) (hdet : h.det ≠ 0)
    (hinv : (h.det)⁻¹ ∈ Set.range (algebraMap R K)) :
    mapMat h (stdLattice R K) = stdLattice R K := by
  refine le_antisymm hle ?_
  have hent := mapMat_stdLattice_le_iff.1 hle
  have hadj : mapMat ((h.det)⁻¹ • h.adjugate) (stdLattice R K) ≤ stdLattice R K := by
    rw [mapMat_stdLattice_le_iff]
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
    refine Subring.mul_mem (algebraMap R K).range hinv ?_
    fin_cases i <;> fin_cases j
    · simpa using hent 1 1
    · simpa using hent 0 1
    · simpa using hent 1 0
    · simpa using hent 0 0
  have hmul : h * ((h.det)⁻¹ • h.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have := mapMat_mono h hadj
  rwa [← mapMat_mul, hmul, mapMat_one] at this

/-- A matrix that maps a lattice of the plane into itself and whose determinant is a unit of
`R` maps the lattice onto itself. -/
theorem mapMat_eq_of_le_of_inv_det {L : Submodule R (Fin 2 → K)} (hL : L.IsLattice K)
    {h : Matrix (Fin 2) (Fin 2) K} (hle : mapMat h L ≤ L) (hdet : h.det ≠ 0)
    (hinv : (h.det)⁻¹ ∈ Set.range (algebraMap R K)) : mapMat h L = L := by
  obtain ⟨a, rfl⟩ := exists_mapMat_eq hL
  have hle' := mapMat_mono ((a⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) hle
  rw [mapMat_inv_mapMat, ← mapMat_mul, ← mapMat_mul] at hle'
  have hdet' : (((a⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * h *
      (a : Matrix (Fin 2) (Fin 2) K)).det = h.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.det_one, one_mul]
  have := mapMat_stdLattice_eq_of_le_of_inv_det hle' (by rwa [hdet']) (by rwa [hdet'])
  have h2 := congrArg (mapMat (a : Matrix (Fin 2) (Fin 2) K)) this
  rwa [← mapMat_mul, ← mul_assoc, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    one_mul, mapMat_mul] at h2

/-- A matrix `g` of determinant one does not move a lattice `L` to a lattice with a multiple
strictly between `ϖ L` and `L`. -/
theorem not_smul_mapMat_lt_and_lt {ϖ : R} (hϖ : Irreducible ϖ) {L : Submodule R (Fin 2 → K)}
    (hL : L.IsLattice K) (g : Matrix.SpecialLinearGroup (Fin 2) K) {c : K} (hc : c ≠ 0) :
    ¬(algebraMap R K ϖ • L < c • mapMat (g : Matrix (Fin 2) (Fin 2) K) L ∧
      c • mapMat (g : Matrix (Fin 2) (Fin 2) K) L < L) := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  rintro ⟨h1, h2⟩
  -- the matrix `c g` maps `L` into itself, and so does `ϖ c⁻¹ g⁻¹`
  have hle : mapMat (c • (g : Matrix (Fin 2) (Fin 2) K)) L ≤ L := by
    rw [smul_mapMat]
    exact h2.le
  have hdet : (c • (g : Matrix (Fin 2) (Fin 2) K)).det = c ^ 2 := by
    rw [Matrix.det_smul, Matrix.SpecialLinearGroup.det_coe, mul_one, Fintype.card_fin]
  set d : K := algebraMap R K ϖ * c⁻¹ with hd
  have hd0 : d ≠ 0 := mul_ne_zero hϖ' (inv_ne_zero hc)
  have hle' : mapMat (d •
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) L ≤ L := by
    have h3 := mapMat_mono
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) h1.le
    rw [mapMat_smul, mapMat_smul, mapMat_inv_mapMat_sl] at h3
    rw [smul_mapMat, hd, mul_comm, ← smul_smul, smul_le_iff₀ (inv_ne_zero hc), inv_inv]
    exact h3
  have hdet' : (d •
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).det = d ^ 2 := by
    rw [Matrix.det_smul, Matrix.SpecialLinearGroup.det_coe, mul_one, Fintype.card_fin]
  have hcR : c ∈ Set.range (algebraMap R K) :=
    mem_range_of_sq_mem_range hc (hdet ▸ det_mem_range_of_mapMat_le hL hle)
  have hdR : d ∈ Set.range (algebraMap R K) :=
    mem_range_of_sq_mem_range hd0 (hdet' ▸ det_mem_range_of_mapMat_le hL hle')
  by_cases hinv : c⁻¹ ∈ Set.range (algebraMap R K)
  · -- `c` is a unit: `c g L = L`
    have hinv2 : ((c • (g : Matrix (Fin 2) (Fin 2) K)).det)⁻¹ ∈ Set.range (algebraMap R K) := by
      rw [hdet, ← inv_pow]
      exact Subring.pow_mem (algebraMap R K).range hinv 2
    have := mapMat_eq_of_le_of_inv_det hL hle (by rw [hdet]; exact pow_ne_zero 2 hc) hinv2
    rw [smul_mapMat] at this
    exact h2.ne this
  · -- `c` is a multiple of `ϖ`, so `ϖ c⁻¹` is a unit: `ϖ c⁻¹ g⁻¹ L = L`
    obtain ⟨r, rfl⟩ := hcR
    obtain ⟨s, rfl⟩ := dvd_of_inv_notMem_range hϖ hinv
    have hs0 : algebraMap R K s ≠ 0 := by
      rintro h0
      rw [map_mul, h0, mul_zero] at hc
      exact hc rfl
    have hds : d⁻¹ = algebraMap R K s := by
      rw [hd, map_mul]
      field_simp
    have hinv2 : ((d • ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K)).det)⁻¹ ∈ Set.range (algebraMap R K) := by
      rw [hdet', ← inv_pow, hds]
      exact Subring.pow_mem (algebraMap R K).range ⟨s, rfl⟩ 2
    have := mapMat_eq_of_le_of_inv_det hL hle' (by rw [hdet']; exact pow_ne_zero 2 hd0) hinv2
    rw [smul_mapMat] at this
    -- hence `c g L = ϖ L`
    have h3 := congrArg (mapMat (g : Matrix (Fin 2) (Fin 2) K)) this
    rw [mapMat_smul, mapMat_mapMat_inv_sl] at h3
    have h5 : algebraMap R K (ϖ * s) • mapMat (g : Matrix (Fin 2) (Fin 2) K) L =
        algebraMap R K ϖ • L := by
      rw [← h3, smul_smul, hd, mul_left_comm, mul_inv_cancel₀ hc, mul_one]
    exact h1.ne h5.symm

/-- For every scalar `x` of `K`, some power of a uniformiser multiplies it into the image of
`R`. -/
theorem exists_pow_mul_mem_range {ϖ : R} (hϖ : Irreducible ϖ) (x : K) :
    ∃ n : ℕ, algebraMap R K ϖ ^ n * x ∈ Set.range (algebraMap R K) := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  by_cases hx : x = 0
  · exact ⟨0, 0, by simp [hx]⟩
  · obtain ⟨u, k, rfl⟩ := exists_unit_mul_zpow_eq hϖ hx
    refine ⟨(-k).toNat, ?_⟩
    rw [mul_left_comm, ← zpow_natCast, ← zpow_add₀ hϖ']
    exact Subring.mul_mem (algebraMap R K).range ⟨u, rfl⟩
      ((zpow_mem_range_iff hϖ _).2 (by omega))

/-- Any lattice of the plane contains a multiple `ϖ^n L` of any other lattice `L`. -/
theorem exists_pow_smul_le {ϖ : R} (hϖ : Irreducible ϖ) {L L' : Submodule R (Fin 2 → K)}
    (hL : L.IsLattice K) (hL' : L'.IsLattice K) :
    ∃ n : ℕ, algebraMap R K ϖ ^ n • L ≤ L' := by
  obtain ⟨a, rfl⟩ := exists_mapMat_eq hL
  obtain ⟨b, rfl⟩ := exists_mapMat_eq hL'
  set m : Matrix (Fin 2) (Fin 2) K :=
    ((b⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) * (a : Matrix (Fin 2) (Fin 2) K) with hm
  choose n hn using fun i j => exists_pow_mul_mem_range (K := K) hϖ (m i j)
  refine ⟨n 0 0 + n 0 1 + n 1 0 + n 1 1, ?_⟩
  have key : mapMat (algebraMap R K ϖ ^ (n 0 0 + n 0 1 + n 1 0 + n 1 1) • m) (stdLattice R K) ≤
      stdLattice R K := by
    rw [mapMat_stdLattice_le_iff]
    intro i j
    have hle : n i j ≤ n 0 0 + n 0 1 + n 1 0 + n 1 1 := by
      fin_cases i <;> fin_cases j <;> simp <;> omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [Matrix.smul_apply, smul_eq_mul, hk, pow_add, mul_right_comm]
    exact Subring.mul_mem (algebraMap R K).range (hn i j) ⟨ϖ ^ k, by rw [map_pow]⟩
  rw [smul_mapMat, hm, mapMat_mul, ← mapMat_smul, mapMat_le_iff, inv_inv] at key
  exact key

omit [IsFractionRing R K] in
/-- The step towards a lattice `L` from a sublattice `L'`: either `L' = L`, or `L' ≤ ϖ L`, or
`L' + ϖ L` lies strictly between `ϖ L` and `L`. -/
theorem sup_smul_cases {ϖ : R} (hϖ : Irreducible ϖ) {L L' : Submodule R (Fin 2 → K)}
    (hL : L.IsLattice K) (hle : L' ≤ L) :
    L ≤ L' ∨ L' ≤ algebraMap R K ϖ • L ∨
      (algebraMap R K ϖ • L < L' ⊔ algebraMap R K ϖ • L ∧ L' ⊔ algebraMap R K ϖ • L < L) := by
  by_cases h1 : L ≤ L' ⊔ algebraMap R K ϖ • L
  · exact Or.inl (le_of_le_sup_smul hϖ hL.fg h1)
  · by_cases h2 : L' ≤ algebraMap R K ϖ • L
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr ⟨lt_of_le_not_ge le_sup_right fun h => h2 (le_sup_left.trans h),
        lt_of_le_not_ge (sup_le hle (algebraMap_smul_le ϖ L)) h1⟩)

/-- The lattices `M ≤ L` with `M + ϖ L = L'`, for `ϖ L < L' < L`, are closed under passing to
neighbours, except for the step from `L'` to `L`: if `ϖ M < N < M`, then `N`, or `ϖ⁻¹ N`, is
again such a lattice, or `ϖ⁻¹ N = L` and `M = L'`. -/
theorem sup_smul_eq_step {ϖ : R} (hϖ : Irreducible ϖ) {L L' M N : Submodule R (Fin 2 → K)}
    (hL : L.IsLattice K) (h1 : algebraMap R K ϖ • L < L') (h2 : L' < L) (hM : M ≤ L)
    (hM' : M ⊔ algebraMap R K ϖ • L = L') (hN1 : algebraMap R K ϖ • M < N) (hN2 : N < M) :
    (N ≤ L ∧ N ⊔ algebraMap R K ϖ • L = L') ∨
      ((algebraMap R K ϖ)⁻¹ • N ≤ L ∧
        (algebraMap R K ϖ)⁻¹ • N ⊔ algebraMap R K ϖ • L = L') ∨
      ((algebraMap R K ϖ)⁻¹ • N = L ∧ M = L') := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  have hNL : N ≤ L := hN2.le.trans hM
  have hc1 := smul_covBy_of_smul_lt_of_lt hϖ hL h1 h2
  have hc2 := covBy_of_smul_lt_of_lt hϖ hL h1 h2
  have hle1 : N ⊔ algebraMap R K ϖ • L ≤ L' := by
    rw [← hM']
    exact sup_le_sup_right hN2.le _
  rcases hc1.eq_or_eq le_sup_right hle1 with h | h
  · -- `N ≤ ϖ L`
    have hN : N ≤ algebraMap R K ϖ • L := le_sup_left.trans h.le
    have hN' : (algebraMap R K ϖ)⁻¹ • N ≤ L := by
      rw [smul_le_iff₀ (inv_ne_zero hϖ'), inv_inv]
      exact hN
    have hMN : M ≤ (algebraMap R K ϖ)⁻¹ • N := by
      rw [le_smul_iff₀ (inv_ne_zero hϖ'), inv_inv]
      exact hN1.le
    have hle2 : L' ≤ (algebraMap R K ϖ)⁻¹ • N ⊔ algebraMap R K ϖ • L := by
      rw [← hM']
      exact sup_le_sup_right hMN _
    have hle3 : (algebraMap R K ϖ)⁻¹ • N ⊔ algebraMap R K ϖ • L ≤ L :=
      sup_le hN' (algebraMap_smul_le ϖ L)
    rcases hc2.eq_or_eq hle2 hle3 with h' | h'
    · exact Or.inr (Or.inl ⟨hN', h'⟩)
    · -- `ϖ⁻¹ N = L` by Nakayama's lemma, so `ϖ L < M < L` and `M = L'`
      have hNL' : (algebraMap R K ϖ)⁻¹ • N = L :=
        le_antisymm hN' (le_of_le_sup_smul hϖ hL.fg h'.ge)
      refine Or.inr (Or.inr ⟨hNL', ?_⟩)
      have hN'' : N = algebraMap R K ϖ • L := by
        rw [← hNL', smul_smul, mul_inv_cancel₀ hϖ', one_smul]
      rw [← hM', eq_comm, sup_eq_left]
      rw [hN''] at hN2
      exact hN2.le
  · exact Or.inl ⟨hNL, h⟩

/-- A submodule covered by a lattice `L'` of the plane lies strictly above `ϖ L'`. -/
theorem smul_lt_of_covBy {ϖ : R} (hϖ : Irreducible ϖ) {L L' : Submodule R (Fin 2 → K)}
    (hL' : L'.IsLattice K) (h : L ⋖ L') : algebraMap R K ϖ • L' < L := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  have hle : algebraMap R K ϖ • L' ≤ L := by
    by_contra hcon
    have h1 : L < L ⊔ algebraMap R K ϖ • L' := lt_of_le_not_ge le_sup_left fun h' =>
      hcon (le_sup_right.trans h')
    have h2 : L ⊔ algebraMap R K ϖ • L' ≤ L' := sup_le h.le (algebraMap_smul_le ϖ L')
    rcases h2.lt_or_eq with h3 | h3
    · exact h.2 h1 h3
    · exact h.lt.not_ge (le_of_le_sup_smul hϖ hL'.fg h3.ge)
  refine lt_of_le_of_ne hle ?_
  rintro rfl
  -- a lattice strictly between `ϖ L'` and `L'`
  obtain ⟨a, rfl⟩ := exists_mapMat_eq hL'
  have h1 : diagLattice (K := K) ϖ 1 1 < diagLattice ϖ 0 1 := by
    rw [diagLattice_lt_diagLattice_iff hϖ]
    omega
  have h2 : diagLattice (K := K) ϖ 0 1 < diagLattice ϖ 0 0 := by
    rw [diagLattice_lt_diagLattice_iff hϖ]
    omega
  have h3 : algebraMap R K ϖ • stdLattice R K = diagLattice ϖ 1 1 := by
    have := zpow_smul_diagLattice (K := K) hϖ' 1 0 0
    rwa [zpow_one, diagLattice_zero_zero] at this
  rw [diagLattice_zero_zero] at h2
  rw [← h3] at h1
  refine h.2 (c := mapMat (a : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ 0 1)) ?_ ?_
  · rw [← mapMat_smul, mapMat_lt_mapMat_iff]
    exact h1
  · rw [mapMat_lt_mapMat_iff]
    exact h2

/-- Two homothetic lattices `N` and `c N` that both lie strictly between `ϖ L` and `L` are
equal. -/
theorem smul_eq_of_between {ϖ : R} (hϖ : Irreducible ϖ) {L N : Submodule R (Fin 2 → K)}
    (hN : N.IsLattice K) {c : K} (hc : c ≠ 0) (h1 : algebraMap R K ϖ • L < N) (h2 : N < L)
    (h1' : algebraMap R K ϖ • L < c • N) (h2' : c • N < L) : c • N = N := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  rcases smul_trichotomy hϖ hN hc with h | h | h
  · exact absurd (lt_of_le_of_lt h ((smul_lt_smul_iff₀ hϖ').2 h2)) h1'.asymm
  · exact h
  · exact absurd (lt_of_le_of_lt h ((smul_lt_smul_iff₀ hϖ').2 h2')) h1.asymm

/-! ### Determinants and the type of a lattice -/

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- The image of a unit of `R` in `K` is not zero. -/
theorem algebraMap_unit_ne_zero (u : Rˣ) : algebraMap R K u ≠ 0 :=
  ((algebraMap R K).isUnit_map u.isUnit).ne_zero

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- The exponent `m` of a scalar `u ϖ^m`, with `u` a unit of `R` and `ϖ` a uniformiser, is
determined by the scalar. -/
theorem zpow_exponent_unique {ϖ : R} (hϖ : Irreducible ϖ) {u u' : Rˣ} {m m' : ℤ}
    (h : algebraMap R K u * algebraMap R K ϖ ^ m = algebraMap R K u' * algebraMap R K ϖ ^ m') :
    m = m' := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  have key : ∀ {v v' : Rˣ} {k k' : ℤ},
      algebraMap R K v * algebraMap R K ϖ ^ k = algebraMap R K v' * algebraMap R K ϖ ^ k' →
      k' ≤ k := by
    intro v v' k k' h
    have h1 : algebraMap R K ϖ ^ (k - k') = algebraMap R K ((v⁻¹ * v' : Rˣ) : R) := by
      rw [zpow_sub₀ hϖ', Units.val_mul, map_mul, div_eq_iff (zpow_ne_zero _ hϖ')]
      have hv : algebraMap R K ((v⁻¹ : Rˣ) : R) * algebraMap R K v = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      calc algebraMap R K ϖ ^ k
          = algebraMap R K ((v⁻¹ : Rˣ) : R) * (algebraMap R K v * algebraMap R K ϖ ^ k) := by
            rw [← mul_assoc, hv, one_mul]
        _ = _ := by rw [h]; ring
    have h2 := (zpow_mem_range_iff hϖ (k - k')).1 ⟨_, h1.symm⟩
    omega
  exact le_antisymm (key h.symm) (key h)

/-- If an invertible matrix maps the standard lattice onto itself, its determinant is the image
of a unit of `R`. -/
theorem exists_unit_det_eq_of_mapMat_stdLattice_eq {h : Matrix (Fin 2) (Fin 2) K}
    (hdet : h.det ≠ 0) (heq : mapMat h (stdLattice R K) = stdLattice R K) :
    ∃ u : Rˣ, h.det = algebraMap R K u := by
  obtain ⟨r, hr⟩ := det_mem_range_of_mapMat_le isLattice_stdLattice heq.le
  have hinv : mapMat h⁻¹ (stdLattice R K) ≤ stdLattice R K := by
    have h1 : h⁻¹ * h = 1 := Matrix.nonsing_inv_mul h (Ne.isUnit hdet)
    have h2 := congrArg (mapMat (R := R) h⁻¹) heq
    rw [← mapMat_mul, h1, mapMat_one] at h2
    exact h2.ge
  obtain ⟨s, hs⟩ := det_mem_range_of_mapMat_le isLattice_stdLattice hinv
  have h3 : r * s = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, hr, hs, map_one, ← Matrix.det_mul, Matrix.mul_nonsing_inv h (Ne.isUnit hdet),
      Matrix.det_one]
  exact ⟨⟨r, s, h3, by rw [mul_comm]; exact h3⟩, hr.symm⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- If `u ϖ^j`, with `u` a unit of `R` and `ϖ` a uniformiser, lies in the image of `R`, then
`j` is not negative. -/
theorem zpow_exponent_nonneg {ϖ : R} (hϖ : Irreducible ϖ) {u : Rˣ} {j : ℤ}
    (h : algebraMap R K u * algebraMap R K ϖ ^ j ∈ Set.range (algebraMap R K)) : 0 ≤ j := by
  refine (zpow_mem_range_iff (K := K) hϖ j).1 ?_
  obtain ⟨r, hr⟩ := h
  refine ⟨((u⁻¹ : Rˣ) : R) * r, ?_⟩
  rw [map_mul, hr, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- A matrix of non-zero determinant that maps the standard lattice onto itself has determinant
`u ϖ^j` only for `j = 0`. -/
theorem det_exponent_eq_zero {ϖ : R} (hϖ : Irreducible ϖ) {h : Matrix (Fin 2) (Fin 2) K}
    {u : Rˣ} {j : ℤ} (hdet : h.det = algebraMap R K u * algebraMap R K ϖ ^ j)
    (heq : mapMat h (stdLattice R K) = stdLattice R K) : j = 0 := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  have hne : h.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (algebraMap_unit_ne_zero u) (zpow_ne_zero _ hϖ')
  obtain ⟨w, hw⟩ := exists_unit_det_eq_of_mapMat_stdLattice_eq hne heq
  refine zpow_exponent_unique (K := K) hϖ (u := u) (u' := w) ?_
  rw [← hdet, hw, zpow_zero, mul_one]

/-- A matrix that maps the standard lattice `R²` to a lattice strictly between `ϖ R²` and `R²`
has determinant `u ϖ^j` only for `j = 1`. -/
theorem det_exponent_eq_one {ϖ : R} (hϖ : Irreducible ϖ) {h : Matrix (Fin 2) (Fin 2) K}
    {u : Rˣ} {j : ℤ} (hdet : h.det = algebraMap R K u * algebraMap R K ϖ ^ j)
    (h1 : algebraMap R K ϖ • stdLattice R K < mapMat h (stdLattice R K))
    (h2 : mapMat h (stdLattice R K) < stdLattice R K) : j = 1 := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  have hu := algebraMap_unit_ne_zero (K := K) u
  have hne : h.det ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero hu (zpow_ne_zero _ hϖ')
  have hinvmul : h⁻¹ * h = 1 := Matrix.nonsing_inv_mul h (Ne.isUnit hne)
  have hmulinv : h * h⁻¹ = 1 := Matrix.mul_nonsing_inv h (Ne.isUnit hne)
  have hdetinv : h⁻¹.det = (h.det)⁻¹ := by
    have h3 : h⁻¹.det * h.det = 1 := by rw [← Matrix.det_mul, hinvmul, Matrix.det_one]
    exact eq_inv_of_mul_eq_one_left h3
  -- the matrix `ϖ h⁻¹` maps the standard lattice into itself
  have hle : mapMat (algebraMap R K ϖ • h⁻¹) (stdLattice R K) ≤ stdLattice R K := by
    have h3 := mapMat_mono (R := R) h⁻¹ h1.le
    rwa [← mapMat_mul, hinvmul, mapMat_one, mapMat_smul, ← smul_mapMat] at h3
  have hdet' : (algebraMap R K ϖ • h⁻¹).det =
      algebraMap R K ((u⁻¹ : Rˣ) : R) * algebraMap R K ϖ ^ (2 - j) := by
    have hu' : algebraMap R K ((u⁻¹ : Rˣ) : R) = (algebraMap R K u)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, Units.inv_mul, map_one]
    rw [Matrix.det_smul, Fintype.card_fin, hdetinv, hdet, hu', zpow_sub₀ hϖ', zpow_ofNat]
    field_simp
  -- `0 ≤ j ≤ 2`
  have hj0 : 0 ≤ j := zpow_exponent_nonneg (K := K) hϖ
    (hdet ▸ det_mem_range_of_mapMat_le isLattice_stdLattice h2.le)
  have hj2 : 0 ≤ 2 - j := zpow_exponent_nonneg (K := K) hϖ
    (hdet' ▸ det_mem_range_of_mapMat_le isLattice_stdLattice hle)
  -- `j ≠ 0`
  have hj0' : j ≠ 0 := by
    rintro rfl
    refine h2.ne (mapMat_stdLattice_eq_of_le_of_inv_det h2.le hne ?_)
    refine ⟨((u⁻¹ : Rˣ) : R), ?_⟩
    rw [hdet, zpow_zero, mul_one]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, Units.inv_mul, map_one]
  -- `j ≠ 2`
  have hj2' : j ≠ 2 := by
    rintro rfl
    have hne' : (algebraMap R K ϖ • h⁻¹).det ≠ 0 := by
      rw [hdet']
      exact mul_ne_zero (algebraMap_unit_ne_zero _) (zpow_ne_zero _ hϖ')
    have h3 := mapMat_stdLattice_eq_of_le_of_inv_det hle hne' (by
      refine ⟨(u : R), ?_⟩
      rw [hdet', sub_self, zpow_zero, mul_one]
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, Units.mul_inv, map_one])
    have h4 := congrArg (mapMat (R := R) h) h3
    rw [← mapMat_mul, Matrix.mul_smul, hmulinv, smul_mapMat, mapMat_one] at h4
    exact h1.ne h4
  omega

/-- If the lattices `g R²` and `g' R²` are homothetic, the exponents of `ϖ` in the determinants
of `g` and `g'` differ by an even number. -/
theorem exists_det_exponent_of_smul_eq {ϖ : R} (hϖ : Irreducible ϖ) (g g' : GL (Fin 2) K)
    {c : K} (hc : c ≠ 0) {u u' : Rˣ} {m m' : ℤ}
    (heq : mapMat (g : Matrix (Fin 2) (Fin 2) K) (stdLattice R K) =
      c • mapMat (g' : Matrix (Fin 2) (Fin 2) K) (stdLattice R K))
    (hg : (g : Matrix (Fin 2) (Fin 2) K).det = algebraMap R K u * algebraMap R K ϖ ^ m)
    (hg' : (g' : Matrix (Fin 2) (Fin 2) K).det = algebraMap R K u' * algebraMap R K ϖ ^ m') :
    ∃ k : ℤ, m = m' + 2 * k := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  obtain ⟨v, k, rfl⟩ := exists_unit_mul_zpow_eq (K := K) hϖ hc
  refine ⟨k, ?_⟩
  have hu' := algebraMap_unit_ne_zero (K := K) u'
  have hv := algebraMap_unit_ne_zero (K := K) v
  set c : K := algebraMap R K v * algebraMap R K ϖ ^ k with hcdef
  -- the matrix `c⁻¹ g'⁻¹ g` maps the standard lattice onto itself
  have hmap : mapMat (c⁻¹ • (((g'⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
      (g : Matrix (Fin 2) (Fin 2) K))) (stdLattice R K) = stdLattice R K := by
    rw [smul_mapMat, mapMat_mul, heq, mapMat_smul, mapMat_inv_mapMat, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  have hdet : (c⁻¹ • (((g'⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
      (g : Matrix (Fin 2) (Fin 2) K))).det =
      algebraMap R K ((u'⁻¹ * (v⁻¹ * v⁻¹) * u : Rˣ) : R) *
        algebraMap R K ϖ ^ (m - m' - (k + k)) := by
    have h1 : ((g'⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det =
        ((g' : Matrix (Fin 2) (Fin 2) K).det)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
    have h2 : ∀ w : Rˣ, algebraMap R K ((w⁻¹ : Rˣ) : R) = (algebraMap R K w)⁻¹ := by
      intro w
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, Units.inv_mul, map_one]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, h1, hg, hg', hcdef, Units.val_mul,
      Units.val_mul, Units.val_mul, map_mul, map_mul, map_mul, h2, h2, zpow_sub₀ hϖ',
      zpow_sub₀ hϖ', zpow_add₀ hϖ']
    field_simp
  have := det_exponent_eq_zero hϖ hdet hmap
  omega

/-- If a multiple of the lattice `g R²` lies strictly between `ϖ g' R²` and `g' R²`, the
exponents of `ϖ` in the determinants of `g` and `g'` differ by an odd number. -/
theorem exists_det_exponent_of_between {ϖ : R} (hϖ : Irreducible ϖ) (g g' : GL (Fin 2) K)
    {c : K} (hc : c ≠ 0) {u u' : Rˣ} {m m' : ℤ}
    (h1 : algebraMap R K ϖ • mapMat (g' : Matrix (Fin 2) (Fin 2) K) (stdLattice R K) <
      c • mapMat (g : Matrix (Fin 2) (Fin 2) K) (stdLattice R K))
    (h2 : c • mapMat (g : Matrix (Fin 2) (Fin 2) K) (stdLattice R K) <
      mapMat (g' : Matrix (Fin 2) (Fin 2) K) (stdLattice R K))
    (hg : (g : Matrix (Fin 2) (Fin 2) K).det = algebraMap R K u * algebraMap R K ϖ ^ m)
    (hg' : (g' : Matrix (Fin 2) (Fin 2) K).det = algebraMap R K u' * algebraMap R K ϖ ^ m') :
    ∃ k : ℤ, m + 2 * k = m' + 1 := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  obtain ⟨v, k, rfl⟩ := exists_unit_mul_zpow_eq (K := K) hϖ hc
  refine ⟨k, ?_⟩
  have hu' := algebraMap_unit_ne_zero (K := K) u'
  have hv := algebraMap_unit_ne_zero (K := K) v
  set c : K := algebraMap R K v * algebraMap R K ϖ ^ k with hcdef
  -- the matrix `c g'⁻¹ g` maps the standard lattice strictly between `ϖ R²` and `R²`
  have hmap : mapMat (c • (((g'⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
      (g : Matrix (Fin 2) (Fin 2) K))) (stdLattice R K) =
      mapMat ((g'⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)
        (c • mapMat (g : Matrix (Fin 2) (Fin 2) K) (stdLattice R K)) := by
    rw [smul_mapMat, mapMat_mul, mapMat_smul]
  have h1' : algebraMap R K ϖ • stdLattice R K <
      mapMat (c • (((g'⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
        (g : Matrix (Fin 2) (Fin 2) K))) (stdLattice R K) := by
    have := (mapMat_lt_mapMat_iff (g'⁻¹ : GL (Fin 2) K)).2 h1
    rwa [mapMat_smul, mapMat_inv_mapMat, ← hmap] at this
  have h2' : mapMat (c • (((g'⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
      (g : Matrix (Fin 2) (Fin 2) K))) (stdLattice R K) < stdLattice R K := by
    have := (mapMat_lt_mapMat_iff (g'⁻¹ : GL (Fin 2) K)).2 h2
    rwa [mapMat_inv_mapMat, ← hmap] at this
  have hdet : (c • (((g'⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
      (g : Matrix (Fin 2) (Fin 2) K))).det =
      algebraMap R K ((u'⁻¹ * (v * v) * u : Rˣ) : R) *
        algebraMap R K ϖ ^ (m - m' + (k + k)) := by
    have h3 : ((g'⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det =
        ((g' : Matrix (Fin 2) (Fin 2) K).det)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
    have h4 : ∀ w : Rˣ, algebraMap R K ((w⁻¹ : Rˣ) : R) = (algebraMap R K w)⁻¹ := by
      intro w
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, Units.inv_mul, map_one]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, h3, hg, hg', hcdef, Units.val_mul,
      Units.val_mul, Units.val_mul, map_mul, map_mul, map_mul, h4, zpow_add₀ hϖ',
      zpow_sub₀ hϖ', zpow_add₀ hϖ']
    field_simp
  have := det_exponent_eq_one hϖ hdet h1' h2'
  omega

/-! ### Three neighbours -/

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- There are three lattices strictly between `ϖ R²` and the standard lattice `R²`: those
spanned over `ϖ R²` by the vectors `e₁`, `e₂` and `e₁ + e₂`. -/
theorem exists_three_between_stdLattice {ϖ : R} (hϖ : Irreducible ϖ) :
    ∃ N₁ N₂ N₃ : Submodule R (Fin 2 → K),
      (N₁.IsLattice K ∧ algebraMap R K ϖ • stdLattice R K < N₁ ∧ N₁ < stdLattice R K) ∧
      (N₂.IsLattice K ∧ algebraMap R K ϖ • stdLattice R K < N₂ ∧ N₂ < stdLattice R K) ∧
      (N₃.IsLattice K ∧ algebraMap R K ϖ • stdLattice R K < N₃ ∧ N₃ < stdLattice R K) ∧
      N₁ ≠ N₂ ∧ N₁ ≠ N₃ ∧ N₂ ≠ N₃ := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  have hstd : stdLattice R K = diagLattice ϖ 0 0 := (diagLattice_zero_zero ϖ).symm
  have hsmul : algebraMap R K ϖ • stdLattice R K = diagLattice ϖ 1 1 := by
    have := zpow_smul_diagLattice (K := K) hϖ' 1 0 0
    rwa [zpow_one, zero_add, ← hstd] at this
  -- the matrix with columns `e₁ + e₂` and `e₂`
  let s' : Matrix.SpecialLinearGroup (Fin 2) K :=
    ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  let s : GL (Fin 2) K := Matrix.SpecialLinearGroup.toGL s'
  have hs : (s : Matrix (Fin 2) (Fin 2) K) = !![1, 0; 1, 1] := rfl
  have hsstd : mapMat (s : Matrix (Fin 2) (Fin 2) K) (stdLattice R K) = stdLattice R K := by
    refine mapMat_stdLattice_eq_of_apply_mem_range s' fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact ⟨1, by simp [s']⟩
    · exact ⟨0, by simp [s']⟩
    · exact ⟨1, by simp [s']⟩
    · exact ⟨1, by simp [s']⟩
  have h1 : algebraMap R K ϖ • stdLattice R K < diagLattice (K := K) ϖ 0 1 := by
    rw [hsmul, diagLattice_lt_diagLattice_iff hϖ]
    omega
  have h1' : diagLattice (K := K) ϖ 0 1 < stdLattice R K := by
    rw [hstd, diagLattice_lt_diagLattice_iff hϖ]
    omega
  have h2 : algebraMap R K ϖ • stdLattice R K < diagLattice (K := K) ϖ 1 0 := by
    rw [hsmul, diagLattice_lt_diagLattice_iff hϖ]
    omega
  have h2' : diagLattice (K := K) ϖ 1 0 < stdLattice R K := by
    rw [hstd, diagLattice_lt_diagLattice_iff hϖ]
    omega
  have h3 : algebraMap R K ϖ • stdLattice R K <
      mapMat (s : Matrix (Fin 2) (Fin 2) K) (diagLattice (K := K) ϖ 0 1) := by
    have := (mapMat_lt_mapMat_iff s).2 h1
    rwa [mapMat_smul, hsstd] at this
  have h3' : mapMat (s : Matrix (Fin 2) (Fin 2) K) (diagLattice (K := K) ϖ 0 1) <
      stdLattice R K := by
    have := (mapMat_lt_mapMat_iff s).2 h1'
    rwa [hsstd] at this
  -- the vector `e₁ + e₂` lies in the third lattice only
  have hmem : (![1, 1] : Fin 2 → K) ∈
      mapMat (s : Matrix (Fin 2) (Fin 2) K) (diagLattice (K := K) ϖ 0 1) := by
    have h0 : (![1, 0] : Fin 2 → K) ∈ diagLattice (K := K) ϖ 0 1 := by
      rw [mem_diagLattice hϖ']
      exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
    have := mulVec_mem_mapMat (s : Matrix (Fin 2) (Fin 2) K) h0
    have hv : (s : Matrix (Fin 2) (Fin 2) K).mulVec ![1, 0] = ![1, 1] := by
      rw [hs]
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rwa [hv] at this
  have hnot : ¬(algebraMap R K ϖ ^ (-1 : ℤ) * 1 ∈ Set.range (algebraMap R K)) := by
    rw [mul_one, zpow_mem_range_iff hϖ]
    omega
  refine ⟨diagLattice ϖ 0 1, diagLattice ϖ 1 0,
    mapMat (s : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ 0 1),
    ⟨isLattice_diagLattice hϖ' _ _, h1, h1'⟩, ⟨isLattice_diagLattice hϖ' _ _, h2, h2'⟩,
    ⟨isLattice_mapMat s (isLattice_diagLattice hϖ' _ _), h3, h3'⟩, ?_, ?_, ?_⟩
  · rw [Ne, diagLattice_eq_diagLattice_iff hϖ]
    omega
  · intro h
    rw [← h, mem_diagLattice hϖ'] at hmem
    exact hnot (by simpa using hmem.2)
  · intro h
    rw [← h, mem_diagLattice hϖ'] at hmem
    exact hnot (by simpa using hmem.1)

/-- There are three lattices strictly between `ϖ L` and a lattice `L` of the plane. -/
theorem exists_three_between {ϖ : R} (hϖ : Irreducible ϖ) {L : Submodule R (Fin 2 → K)}
    (hL : L.IsLattice K) :
    ∃ N₁ N₂ N₃ : Submodule R (Fin 2 → K),
      (N₁.IsLattice K ∧ algebraMap R K ϖ • L < N₁ ∧ N₁ < L) ∧
      (N₂.IsLattice K ∧ algebraMap R K ϖ • L < N₂ ∧ N₂ < L) ∧
      (N₃.IsLattice K ∧ algebraMap R K ϖ • L < N₃ ∧ N₃ < L) ∧
      N₁ ≠ N₂ ∧ N₁ ≠ N₃ ∧ N₂ ≠ N₃ := by
  obtain ⟨g, rfl⟩ := exists_mapMat_eq hL
  obtain ⟨N₁, N₂, N₃, h1, h2, h3, h12, h13, h23⟩ := exists_three_between_stdLattice (K := K) hϖ
  have key : ∀ N : Submodule R (Fin 2 → K),
      (N.IsLattice K ∧ algebraMap R K ϖ • stdLattice R K < N ∧ N < stdLattice R K) →
      (mapMat (g : Matrix (Fin 2) (Fin 2) K) N).IsLattice K ∧
        algebraMap R K ϖ • mapMat (g : Matrix (Fin 2) (Fin 2) K) (stdLattice R K) <
          mapMat (g : Matrix (Fin 2) (Fin 2) K) N ∧
        mapMat (g : Matrix (Fin 2) (Fin 2) K) N <
          mapMat (g : Matrix (Fin 2) (Fin 2) K) (stdLattice R K) := by
    rintro N ⟨hN, hlt, hlt'⟩
    refine ⟨isLattice_mapMat g hN, ?_, (mapMat_lt_mapMat_iff g).2 hlt'⟩
    rw [← mapMat_smul]
    exact (mapMat_lt_mapMat_iff g).2 hlt
  exact ⟨_, _, _, key N₁ h1, key N₂ h2, key N₃ h3, (mapMat_injective g).ne h12,
    (mapMat_injective g).ne h13, (mapMat_injective g).ne h23⟩

/-! ### Elementary divisors: two lattices have a common adapted basis -/

/-- Any lattice `M` of the plane has a multiple `ϖ^k M`, with `k` an integer, that lies in a
given lattice `L` and not in `ϖ L`. -/
theorem exists_zpow_smul_le_not_le {ϖ : R} (hϖ : Irreducible ϖ) {L M : Submodule R (Fin 2 → K)}
    (hL : L.IsLattice K) (hM : M.IsLattice K) :
    ∃ k : ℤ, algebraMap R K ϖ ^ k • M ≤ L ∧ ¬algebraMap R K ϖ ^ k • M ≤ algebraMap R K ϖ • L := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  obtain ⟨n, hn⟩ := exists_pow_smul_le hϖ hM hL
  obtain ⟨n', hn'⟩ := exists_pow_smul_le hϖ hL hM
  have hbdd : ∀ k : ℤ, algebraMap R K ϖ ^ k • M ≤ L → -(n' : ℤ) ≤ k := by
    intro k hk
    have h1 : algebraMap R K ϖ ^ (k + n') • L ≤ L := by
      rw [zpow_add₀ hϖ', zpow_natCast, ← smul_smul]
      exact le_trans ((smul_le_smul_iff₀ (zpow_ne_zero k hϖ')).2 hn') hk
    have h2 := (zpow_mem_range_iff hϖ _).1 ((smul_le_self_iff hL).1 h1)
    omega
  obtain ⟨k, hk, hmin⟩ := Int.exists_least_of_bdd
    (P := fun k : ℤ => algebraMap R K ϖ ^ k • M ≤ L) ⟨-(n' : ℤ), hbdd⟩
    ⟨(n : ℤ), by rw [zpow_natCast]; exact hn⟩
  refine ⟨k, hk, fun h => ?_⟩
  have h1 : algebraMap R K ϖ ^ (k - 1) • M ≤ L := by
    rw [zpow_sub₀ hϖ', zpow_one, div_eq_inv_mul, ← smul_smul, smul_le_iff₀ (inv_ne_zero hϖ'),
      inv_inv]
    exact h
  have := hmin _ h1
  omega

/-- Elementary divisors for a pair of lattices of the plane: if `M` lies in `L` and not in
`ϖ L`, then `L` has a basis `v`, `w` such that `v` and `ϖ^j w` form a basis of `M`, for some
natural number `j`. -/
theorem exists_span_pair_of_le {ϖ : R} (hϖ : Irreducible ϖ) {L M : Submodule R (Fin 2 → K)}
    (hL : L.IsLattice K) (hM : M.IsLattice K) (hle : M ≤ L)
    (hnot : ¬M ≤ algebraMap R K ϖ • L) :
    ∃ (v w : Fin 2 → K) (j : ℕ), L = Submodule.span R {v, w} ∧
      M = Submodule.span R {v, algebraMap R K ϖ ^ j • w} := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  obtain ⟨v, hvM, hv⟩ := SetLike.not_le_iff_exists.1 hnot
  have hvL : v ∈ L := hle hvM
  -- a second basis vector
  have hw : ∃ w ∈ L, L ≤ Submodule.span R {v, w} := by
    by_contra hcon
    have h1 : L ≤ Submodule.span R {v} ⊔ algebraMap R K ϖ • L := by
      intro w hwL
      obtain ⟨r, hr⟩ := (lattice_dichotomy hϖ hL hvL hwL hv).resolve_right
        fun h => hcon ⟨w, hwL, h⟩
      have h2 : w = r • v + (w - r • v) := by abel
      rw [h2]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ r (Submodule.mem_span_singleton_self v)) hr
    have h2 : L ≤ Submodule.span R {v} := le_of_le_sup_smul hϖ hL.fg h1
    have h3 : (⊤ : Submodule K (Fin 2 → K)) ≤ Submodule.span K {v} := by
      rw [← hL.span_eq_top]
      refine Submodule.span_le.2 fun x hx => ?_
      have := h2 hx
      rw [Submodule.mem_span_singleton] at this
      obtain ⟨r, rfl⟩ := this
      rw [← algebraMap_smul K r v]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
      (h3 (Submodule.mem_top : (Pi.single 0 1 : Fin 2 → K) ∈ ⊤))
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1
      (h3 (Submodule.mem_top : (Pi.single 1 1 : Fin 2 → K) ∈ ⊤))
    have hc0 := congrFun hc 0
    have hc1 := congrFun hc 1
    have hd1 := congrFun hd 1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, ne_eq, one_ne_zero,
      not_false_eq_true, Pi.single_eq_of_ne] at hc0 hc1 hd1
    have hcne : c ≠ 0 := by
      rintro rfl
      simp at hc0
    have hv1 : v 1 = 0 := by
      rcases mul_eq_zero.1 hc1 with h | h
      · exact absurd h hcne
      · exact h
    rw [hv1, mul_zero] at hd1
    exact zero_ne_one hd1
  obtain ⟨w, hwL, hLw⟩ := hw
  have hLeq : L = Submodule.span R {v, w} := by
    refine le_antisymm hLw (Submodule.span_le.2 ?_)
    rintro x (rfl | rfl)
    · exact hvL
    · exact hwL
  -- the ideal of the scalars that multiply `w` into `M`
  obtain ⟨n, hn⟩ := exists_pow_smul_le hϖ hL hM
  set J : Ideal R := M.comap (LinearMap.toSpanSingleton R (Fin 2 → K) w) with hJdef
  have hJmem : ∀ β : R, β ∈ J ↔ β • w ∈ M := fun β => by
    rw [hJdef, Submodule.mem_comap, LinearMap.toSpanSingleton_apply]
  have hsmul : ∀ (m : ℕ) (x : Fin 2 → K), (ϖ ^ m : R) • x = algebraMap R K ϖ ^ m • x := by
    intro m x
    rw [← algebraMap_smul K (ϖ ^ m) x, map_pow]
  have hJne : J ≠ ⊥ := by
    intro h
    have h1 : ϖ ^ n ∈ J := by
      rw [hJmem, hsmul]
      refine hn ?_
      rw [mem_smul_iff₀ (pow_ne_zero n hϖ'), inv_smul_smul₀ (pow_ne_zero n hϖ')]
      exact hwL
    rw [h, Ideal.mem_bot] at h1
    exact pow_ne_zero n hϖ.ne_zero h1
  obtain ⟨j, hj⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hJne hϖ
  refine ⟨v, w, j, hLeq, le_antisymm ?_ (Submodule.span_le.2 ?_)⟩
  · intro x hx
    obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 (hLeq ▸ hle hx)
    have hβ : β ∈ J := by
      rw [hJmem]
      have := M.sub_mem hx (M.smul_mem α hvM)
      rwa [add_sub_cancel_left] at this
    rw [hj, Ideal.mem_span_singleton'] at hβ
    obtain ⟨γ, rfl⟩ := hβ
    refine Submodule.mem_span_pair.2 ⟨α, γ, ?_⟩
    rw [← hsmul, smul_smul]
  · rintro x (rfl | rfl)
    · exact hvM
    · show algebraMap R K ϖ ^ j • w ∈ M
      rw [← hsmul, ← hJmem, hj]
      exact Ideal.mem_span_singleton_self _

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- A basis of a lattice of the plane is linearly independent over `K`. -/
theorem linearIndependent_of_span_pair_isLattice {v w : Fin 2 → K}
    (h : (Submodule.span R {v, w}).IsLattice K) : LinearIndependent K ![v, w] := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp)
  rw [Matrix.range_cons_cons_empty, ← h.span_eq_top, Submodule.span_span_of_tower]

/-- Elementary divisors for two lattices `L` and `M` of the plane: `L` has a basis `v`, `w`
such that `v` and `ϖ^j w` form a basis of a multiple `ϖ^k M` of `M`. -/
theorem exists_span_pair_of_isLattice {ϖ : R} (hϖ : Irreducible ϖ)
    {L M : Submodule R (Fin 2 → K)} (hL : L.IsLattice K) (hM : M.IsLattice K) :
    ∃ (v w : Fin 2 → K) (k : ℤ) (j : ℕ), LinearIndependent K ![v, w] ∧
      L = Submodule.span R {v, w} ∧
      algebraMap R K ϖ ^ k • M = Submodule.span R {v, algebraMap R K ϖ ^ j • w} := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  obtain ⟨k, hk, hk'⟩ := exists_zpow_smul_le_not_le hϖ hL hM
  have hM' : (algebraMap R K ϖ ^ k • M).IsLattice K :=
    Submodule.IsLattice.smul K M (Units.mk0 _ (zpow_ne_zero k hϖ'))
  obtain ⟨v, w, j, h1, h2⟩ := exists_span_pair_of_le hϖ hL hM' hk hk'
  exact ⟨v, w, k, j, linearIndependent_of_span_pair_isLattice (h1 ▸ hL), h1, h2⟩

/-! ### Diagonal matrices and the swap on the standard apartment -/

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- A diagonal matrix whose entries are images of units of `R` maps the standard lattice onto
itself. -/
theorem mapMat_diagonal_unit_stdLattice (u₁ u₂ : Rˣ) :
    mapMat (Matrix.diagonal ![algebraMap R K u₁, algebraMap R K u₂]) (stdLattice R K) =
      stdLattice R K := by
  have h2 : ∀ w : Rˣ, algebraMap R K ((w⁻¹ : Rˣ) : R) = (algebraMap R K w)⁻¹ := by
    intro w
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, Units.inv_mul, map_one]
  have hdet : (Matrix.diagonal ![algebraMap R K u₁, algebraMap R K u₂]).det =
      algebraMap R K ((u₁ * u₂ : Rˣ) : R) := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two, Units.val_mul, map_mul]
    rfl
  refine mapMat_stdLattice_eq_of_le_of_inv_det ?_ ?_ ?_
  · rw [mapMat_stdLattice_le_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨u₁, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨u₂, by simp⟩
  · rw [hdet]
    exact algebraMap_unit_ne_zero _
  · rw [hdet, ← h2]
    exact ⟨_, rfl⟩

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- The diagonal matrix with entries `u₁ ϖ^k₁` and `u₂ ϖ^k₂`, for units `u₁`, `u₂` of `R`, maps
the lattice `R ϖ^a e₁ + R ϖ^b e₂` onto `R ϖ^(a + k₁) e₁ + R ϖ^(b + k₂) e₂`. -/
theorem mapMat_diagonal_diagLattice {ϖ : R} (hϖ : algebraMap R K ϖ ≠ 0) (u₁ u₂ : Rˣ)
    (k₁ k₂ a b : ℤ) :
    mapMat (Matrix.diagonal ![algebraMap R K u₁ * algebraMap R K ϖ ^ k₁,
        algebraMap R K u₂ * algebraMap R K ϖ ^ k₂]) (diagLattice ϖ a b) =
      diagLattice ϖ (a + k₁) (b + k₂) := by
  have h : Matrix.diagonal ![algebraMap R K u₁ * algebraMap R K ϖ ^ k₁,
        algebraMap R K u₂ * algebraMap R K ϖ ^ k₂] *
      Matrix.diagonal ![algebraMap R K ϖ ^ a, algebraMap R K ϖ ^ b] =
      Matrix.diagonal ![algebraMap R K ϖ ^ (a + k₁), algebraMap R K ϖ ^ (b + k₂)] *
        Matrix.diagonal ![algebraMap R K u₁, algebraMap R K u₂] := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      rw [zpow_add₀ hϖ]
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [zpow_add₀ hϖ]
      ring
  rw [diagLattice, ← mapMat_mul, h, mapMat_mul, mapMat_diagonal_unit_stdLattice, diagLattice]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- The matrix that exchanges the two basis vectors maps `R ϖ^a e₁ + R ϖ^b e₂` onto
`R ϖ^b e₁ + R ϖ^a e₂`. -/
theorem mapMat_swap_diagLattice (ϖ : R) (a b : ℤ) :
    mapMat !![0, 1; 1, 0] (diagLattice (K := K) ϖ a b) = diagLattice ϖ b a := by
  have h : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) *
      Matrix.diagonal ![algebraMap R K ϖ ^ a, algebraMap R K ϖ ^ b] =
      Matrix.diagonal ![algebraMap R K ϖ ^ b, algebraMap R K ϖ ^ a] * !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hstd : mapMat (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) (stdLattice R K) =
      stdLattice R K := by
    have h1 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K).mulVec ![1, 0] = ![0, 1] := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h2 : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K).mulVec ![0, 1] = ![1, 0] := by
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [← span_pair_eq_stdLattice, mapMat_span, Set.image_pair, h1, h2, Set.pair_comm]
  rw [diagLattice, ← mapMat_mul, h, mapMat_mul, hstd, diagLattice]

/-- For every non-zero `d` of `K` there is a matrix of determinant `d` that maps every lattice
`R ϖ^a e₁ + R ϖ^b e₂` to a multiple of itself, or every such lattice to a multiple of
`R ϖ^b e₁ + R ϖ^(a + 1) e₂`, according to the parity of the valuation of `d`. -/
theorem exists_det_eq_mapMat_diagLattice {ϖ : R} (hϖ : Irreducible ϖ) {d : K} (hd : d ≠ 0) :
    ∃ (T : Matrix (Fin 2) (Fin 2) K) (k : ℤ), T.det = d ∧
      ((∀ a b : ℤ, mapMat T (diagLattice ϖ a b) = algebraMap R K ϖ ^ k • diagLattice ϖ a b) ∨
        (∀ a b : ℤ, mapMat T (diagLattice ϖ a b) =
          algebraMap R K ϖ ^ k • diagLattice ϖ b (a + 1))) := by
  have hϖ' := algebraMap_irreducible_ne_zero (K := K) hϖ
  obtain ⟨u, m, hm⟩ := exists_unit_mul_zpow_eq (K := K) hϖ hd
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
  · refine ⟨Matrix.diagonal ![algebraMap R K ((1 : Rˣ) : R) * algebraMap R K ϖ ^ k,
      algebraMap R K (u : R) * algebraMap R K ϖ ^ k], k, ?_, Or.inl fun a b => ?_⟩
    · rw [Matrix.det_diagonal, Fin.prod_univ_two, hm]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, map_one, one_mul]
      rw [two_mul, zpow_add₀ hϖ']
      ring
    · rw [mapMat_diagonal_diagLattice hϖ', zpow_smul_diagLattice hϖ']
  · refine ⟨Matrix.diagonal ![algebraMap R K ((1 : Rˣ) : R) * algebraMap R K ϖ ^ k,
      algebraMap R K ((-u : Rˣ) : R) * algebraMap R K ϖ ^ (k + 1)] * !![0, 1; 1, 0], k, ?_,
      Or.inr fun a b => ?_⟩
    · rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.det_fin_two_of, hm]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, map_one, one_mul,
        Units.val_neg, map_neg]
      rw [zpow_add₀ hϖ', two_mul, zpow_add₀ hϖ', zpow_one, zpow_add₀ hϖ']
      ring
    · rw [mapMat_mul, mapMat_swap_diagLattice, mapMat_diagonal_diagLattice hϖ',
        zpow_smul_diagLattice hϖ']
      congr 1
      ring

/-- The step behind the strict transitivity of `SL₂(K)` on the tree: for invertible matrices
`g`, `g'` there is a matrix `γ` of determinant one that maps every lattice
`g (R ϖ^a e₁ + R ϖ^b e₂)` to a multiple of `g' (R ϖ^a e₁ + R ϖ^b e₂)`, or every such lattice to
a multiple of `g' (R ϖ^b e₁ + R ϖ^(a + 1) e₂)`. -/
theorem exists_sl_mapMat_apartment {ϖ : R} (hϖ : Irreducible ϖ) (g g' : GL (Fin 2) K) :
    ∃ (γ : Matrix.SpecialLinearGroup (Fin 2) K) (k : ℤ),
      (∀ a b : ℤ, mapMat (γ : Matrix (Fin 2) (Fin 2) K)
          (mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ a b)) =
        algebraMap R K ϖ ^ k • mapMat (g' : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ a b)) ∨
      (∀ a b : ℤ, mapMat (γ : Matrix (Fin 2) (Fin 2) K)
          (mapMat (g : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ a b)) =
        algebraMap R K ϖ ^ k •
          mapMat (g' : Matrix (Fin 2) (Fin 2) K) (diagLattice ϖ b (a + 1))) := by
  have hdet : (g : Matrix (Fin 2) (Fin 2) K).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  have hdet' : (g' : Matrix (Fin 2) (Fin 2) K).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 g'.isUnit).ne_zero
  obtain ⟨T, k, hT, h⟩ := exists_det_eq_mapMat_diagLattice (K := K) hϖ
    (mul_ne_zero hdet (inv_ne_zero hdet'))
  have hγ : ((g' : Matrix (Fin 2) (Fin 2) K) * T *
      ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)).det = 1 := by
    have h1 : ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K).det *
        (g : Matrix (Fin 2) (Fin 2) K).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, hT]
    field_simp
    rw [mul_comm]
    exact h1
  have key : ∀ X : Submodule R (Fin 2 → K),
      mapMat ((g' : Matrix (Fin 2) (Fin 2) K) * T *
          ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K))
        (mapMat (g : Matrix (Fin 2) (Fin 2) K) X) =
      mapMat (g' : Matrix (Fin 2) (Fin 2) K) (mapMat T X) := by
    intro X
    rw [mapMat_mul, mapMat_inv_mapMat, mapMat_mul]
  refine ⟨⟨_, hγ⟩, k, ?_⟩
  rcases h with h | h
  · refine Or.inl fun a b => ?_
    show mapMat ((g' : Matrix (Fin 2) (Fin 2) K) * T *
      ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) _ = _
    rw [key, h, mapMat_smul]
  · refine Or.inr fun a b => ?_
    show mapMat ((g' : Matrix (Fin 2) (Fin 2) K) * T *
      ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K)) _ = _
    rw [key, h, mapMat_smul]

end BruhatTitsB
