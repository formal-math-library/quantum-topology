import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Majorana.Chain

open Complex Matrix

noncomputable section

namespace MajoranaNumberWidening

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- The degree-0 Fredholm term of any matrix is `1`.

See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (132), §C.3.3, p. 56.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem fredholmCoeff_zero_eq (K : Matrix ι ι 𝕜) : K.fredholmCoeff 0 = 1 := by
  rw [fredholmCoeff, tsum_eq_single (default : Fin 0 → ι)
    fun b hb => absurd (Subsingleton.elim b _) hb]
  simp

/-- The degree-1 Fredholm term of a `2 × 2` matrix is its trace.

See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (132), §C.3.3, p. 56.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem fredholmCoeff_one_fin_two (K : Matrix (Fin 2) (Fin 2) 𝕜) :
    K.fredholmCoeff 1 = K 0 0 + K 1 1 := by
  rw [fredholmCoeff, tsum_fintype, ← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]
  simp [Fin.sum_univ_two]

/-- The degree-2 Fredholm term of a `2 × 2` matrix is its determinant.

See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (132), §C.3.3, p. 56.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem fredholmCoeff_two_fin_two (K : Matrix (Fin 2) (Fin 2) 𝕜) :
    K.fredholmCoeff 2 = K 0 0 * K 1 1 - K 0 1 * K 1 0 := by
  rw [fredholmCoeff, tsum_fintype, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp]
  simp only [det_fin_two, submatrix_apply]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- The Fredholm terms of degree at least `3` of a `2 × 2` matrix vanish.

See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (132), §C.3.3, p. 56.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem fredholmCoeff_fin_two_of_three_le (K : Matrix (Fin 2) (Fin 2) 𝕜) (n : ℕ) (hn : 3 ≤ n) :
    K.fredholmCoeff n = 0 := by
  rw [fredholmCoeff, tsum_fintype]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
  obtain ⟨a, b, hab, h⟩ := Fintype.exists_ne_map_eq_of_card_lt j (by simp; omega)
  exact det_zero_of_row_eq hab (by ext c; simp [h])

/-- When the Fredholm terms of `K` stop at degree `2` and `d_2 = d_1² / 4`, the square-root
series `∑_n q_n(K)` is `1 + d_1 / 2`.

See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (138), §C.4.1, p. 57.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem tsum_fredholmSqrtCoeff (K : Matrix ι ι 𝕜)
    (h2 : K.fredholmCoeff 2 = K.fredholmCoeff 1 ^ 2 / 4) (h3 : ∀ n, 3 ≤ n → K.fredholmCoeff n = 0) :
    ∑' n, K.fredholmSqrtCoeff n = 1 + K.fredholmCoeff 1 / 2 := by
  have h1 : K.fredholmSqrtCoeff 1 = K.fredholmCoeff 1 / 2 := by
    rw [fredholmSqrtCoeff]; simp
  have hz : ∀ n, 2 ≤ n → K.fredholmSqrtCoeff n = 0 := by
    intro n hn
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [fredholmSqrtCoeff]
      rcases Nat.lt_or_ge m 2 with hm | hm
      · obtain rfl : m = 1 := by omega
        simp [h1, h2]
        ring
      · have hs : ∑ i : Fin m, K.fredholmSqrtCoeff (i + 1) * K.fredholmSqrtCoeff (m - i) = 0 :=
          Finset.sum_eq_zero fun i _ => by
            have := i.isLt
            rcases Nat.lt_or_ge (i : ℕ) 1 with hi | hi
            · rw [ih (m - i) (by omega) (by omega), mul_zero]
            · rw [ih (i + 1) (by omega) (by omega), zero_mul]
        rw [hs, h3 (m + 1) (by omega)]
        simp
  rw [tsum_eq_sum (s := Finset.range 2) fun n hn => hz n (by simp at hn; omega)]
  have h0 : K.fredholmSqrtCoeff 0 = 1 := by rw [fredholmSqrtCoeff]
  simp [Finset.sum_range_succ, h1, h0]

/-- The square-root series of `t • 1` on two sites is `1 + t`.

See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (138), §C.4.1, p. 57.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem tsum_fredholmSqrtCoeff_smul_one (t : 𝕜) :
    ∑' n, (t • (1 : Matrix (Fin 2) (Fin 2) 𝕜)).fredholmSqrtCoeff n = 1 + t := by
  rw [tsum_fredholmSqrtCoeff _
    (by rw [fredholmCoeff_two_fin_two, fredholmCoeff_one_fin_two]; simp; ring)
    (fredholmCoeff_fin_two_of_three_le _), fredholmCoeff_one_fin_two]
  simp

/-- The standard pairing `J = [[0, 1], [-1, 0]]` of two Majorana operators.

See more: Kitaev, Anyons in an exactly solved model and beyond, p. 50, prose.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
def pairJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- On two sites, with the diagonal entries `ε₀, ε₁` of `V = 1 - 2Π^S`, the Majorana number of
`c J` is `1 + (ε₀ ε₁ - 1) c²`.

See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (142), §C.4.2, p. 58.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem majoranaNumber_smul_pairJ (S : Set (Fin 2)) (c ε₀ ε₁ : ℝ)
    (h0 : (1 - 2 • siteProjector S : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = ε₀)
    (h1 : (1 - 2 • siteProjector S : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = ε₁) :
    majoranaNumber S (c • pairJ) = 1 + (ε₀ * ε₁ - 1) * c ^ 2 := by
  have hK : ∀ j k, ∑' l, ((1 - 2 • siteProjector S : Matrix (Fin 2) (Fin 2) ℝ) j j *
      (c • pairJ) j l * (1 - 2 • siteProjector S : Matrix (Fin 2) (Fin 2) ℝ) l l -
      (c • pairJ) j l) * -(c • pairJ) l k =
      (((ε₀ * ε₁ - 1) * c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) j k := by
    simp only [Fin.forall_fin_two, tsum_fintype, Fin.sum_univ_two, h0, h1]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [pairJ] <;> ring
  have hM : majoranaNumber S (c • pairJ) =
      ∑' n, (((ε₀ * ε₁ - 1) * c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).fredholmSqrtCoeff n := by
    simp only [majoranaNumber]
    congr 1; funext n; congr 1
    ext j k; rw [of_apply]; exact hK j k
  rw [hM, tsum_fredholmSqrtCoeff_smul_one]

/-- The diagonal entry of `V = 1 - 2Π^S` at a site of `S` is `-1`.

See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (142), §C.4.2, p. 58.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem cutSign_of_mem {Λ : Type*} [DecidableEq Λ] {S : Set Λ} {j : Λ} (h : j ∈ S) :
    (1 - 2 • siteProjector S : Matrix Λ Λ ℝ) j j = -1 := by
  norm_num [siteProjector, h]

/-- The diagonal entry of `V = 1 - 2Π^S` at a site outside `S` is `1`.

See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (142), §C.4.2, p. 58.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem cutSign_of_not_mem {Λ : Type*} [DecidableEq Λ] {S : Set Λ} {j : Λ} (h : j ∉ S) :
    (1 - 2 • siteProjector S : Matrix Λ Λ ℝ) j j = 1 := by
  simp [siteProjector, h]

/-- The cut `S = {1} = Set.Ici 1` separates the two sites: `V = diag(1, -1)`.

See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (142), §C.4.2, p. 58.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem cutSign_Ici_one :
    (1 - 2 • siteProjector (Set.Ici (1 : Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 ∧
      (1 - 2 • siteProjector (Set.Ici (1 : Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -1 := by
  exact ⟨cutSign_of_not_mem (by simp), cutSign_of_mem (by simp)⟩

/-- The instance `2 J` is real skew-symmetric; it sits on the two sites `Fin 2`, not the chain `ℤ`,
and of the source's conditions on the matrix it negates
`B² = -1`.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 50, prose.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem transpose_two_smul_pairJ : ((2 : ℝ) • pairJ)ᵀ = -((2 : ℝ) • pairJ) := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [pairJ]

/-- The source's standing assumption `B² = -1` fails at `B = 2 J`: its square, with the product
taken entrywise as a `tsum` as in the module, is `-4` on the diagonal. The statement negates exactly
the assumption `B² = -1` that the declaration drops.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 50, prose.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem not_sq_eq_neg_one_two_smul_pairJ :
    ¬ ∀ j k, ∑' l, ((2 : ℝ) • pairJ) j l * ((2 : ℝ) • pairJ) l k =
      -(1 : Matrix (Fin 2) (Fin 2) ℝ) j k := by
  intro h
  have h00 := h 0 0
  simp [tsum_fintype, Fin.sum_univ_two, pairJ] at h00
  norm_num at h00

/-- The declaration evaluated outside the source's regime: at `B = 2 J` on two sites (where
`B² = -4`) and the cut between the sites, the Majorana number is `1 + (-1 - 1) · 2² = -7`.
See more: Kitaev, Anyons in an exactly solved model and beyond, Eq. (142), §C.4.2, p. 58.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem majoranaNumber_two_smul_pairJ :
    majoranaNumber (Set.Ici (1 : Fin 2)) ((2 : ℝ) • pairJ) = -7 := by
  rw [majoranaNumber_smul_pairJ (Set.Ici 1) 2 1 (-1) cutSign_Ici_one.1 cutSign_Ici_one.2]
  norm_num

/-- Outside the regime the source's conclusion `M_η(B) = ±1` fails: at `B = 2 J` the value is
neither `1` nor `-1`.
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 50, prose.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem majoranaNumber_two_smul_pairJ_ne_one_ne_neg_one :
    majoranaNumber (Set.Ici (1 : Fin 2)) ((2 : ℝ) • pairJ) ≠ 1 ∧
      majoranaNumber (Set.Ici (1 : Fin 2)) ((2 : ℝ) • pairJ) ≠ -1 := by
  rw [majoranaNumber_two_smul_pairJ]
  norm_num

/-- The two-site case inside `B² = -1` (sites `Fin 2`, not the chain `ℤ`): `J` satisfies `J² = -1`
(entrywise `tsum`).
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 50, prose.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem sq_pairJ :
    ∀ j k, ∑' l, pairJ j l * pairJ l k = -(1 : Matrix (Fin 2) (Fin 2) ℝ) j k := by
  intro j k
  fin_cases j <;> fin_cases k <;> simp [tsum_fintype, Fin.sum_univ_two, pairJ]

/-- The two-site case inside `B² = -1` (sites `Fin 2`, not the chain `ℤ`): the cut between the two
sites of `J` breaks the one pair, and
`M_S(J) = -1` at the cut `S = Set.Ici 1` (Figure 14(b) in its smallest instance).
See more: Kitaev, Anyons in an exactly solved model and beyond, p. 50, prose.
Catalogue: qt-def-cutting-obstruction-m-b-of-a-quasidiagonal-skew-symmetric-ma. -/
theorem majoranaNumber_pairJ : majoranaNumber (Set.Ici (1 : Fin 2)) pairJ = -1 := by
  rw [← one_smul ℝ pairJ,
    majoranaNumber_smul_pairJ (Set.Ici 1) 1 1 (-1) cutSign_Ici_one.1 cutSign_Ici_one.2]
  norm_num

end MajoranaNumberWidening

end
