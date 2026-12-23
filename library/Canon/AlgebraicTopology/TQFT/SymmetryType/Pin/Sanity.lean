import Canon.AlgebraicTopology.TQFT.SymmetryType.Pin
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

open Matrix CliffordAlgebra SymmetryType

noncomputable section

namespace SymmetryType.PinSanity

/-- `2` is invertible in `ℝ` (for `equivExterior`). -/
abbrev invTwo : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

attribute [local instance] invTwo

/-- The form `∑ xᵢ²` of `Cliff⁺ₙ`. -/
abbrev Qn (n : ℕ) := QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ)

/-- The form `-x²` of `Cliff⁻₁`. -/
abbrev Qm := QuadraticMap.weightedSumSquares ℝ fun _ : Fin 1 => (-1 : ℝ)

/-- The unit vector `e₀ ∈ ℝ¹`. -/
def e0 : Fin 1 → ℝ := fun _ => 1

theorem Qn_e0 : Qn 1 e0 = 1 := by
  simp only [QuadraticMap.weightedSumSquares_apply, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, e0, mul_one, smul_eq_mul, Finset.sum_const, Finset.card_singleton, one_smul]

theorem Qm_e0 : Qm e0 = -1 := by
  simp only [QuadraticMap.weightedSumSquares_apply, Finset.univ_unique, Fin.default_eq_zero,
    Fin.isValue, e0, mul_one, smul_eq_mul, Finset.sum_singleton]

theorem ι_e0_sq : ι (Qn 1) e0 * ι (Qn 1) e0 = 1 := by rw [ι_sq_scalar, Qn_e0, map_one]

theorem ιm_e0_sq : ι Qm e0 * ι Qm e0 = -1 := by rw [ι_sq_scalar, Qm_e0, map_neg, map_one]

theorem ιInv_ι {n : ℕ} (w : Fin n → ℝ) :
    ExteriorAlgebra.ιInv (equivExterior (Qn n) (ι (Qn n) w)) = w := by
  show ExteriorAlgebra.ιInv (changeForm changeForm.associated_neg_proof (ι (Qn n) w)) = w
  rw [changeForm_ι]; exact ExteriorAlgebra.ι_leftInverse w

/-- `e₀ ∈ Pin⁺₁` (its own inverse). -/
def gamma : pinPlus 1 :=
  ⟨⟨ι (Qn 1) e0, ι (Qn 1) e0, ι_e0_sq, ι_e0_sq⟩,
    Subgroup.subset_closure (Or.inr ⟨e0, rfl, Or.inl Qn_e0⟩)⟩

/-- `e₀ ∈ Pin⁻₁` (inverse `-e₀`). -/
def gammaMinus : pinGroupOfUnitVectors Qm :=
  ⟨⟨ι Qm e0, -ι Qm e0, by rw [mul_neg, ιm_e0_sq, neg_neg], by rw [neg_mul, ιm_e0_sq, neg_neg]⟩,
    Subgroup.subset_closure (Or.inr ⟨e0, rfl, Or.inr Qm_e0⟩)⟩

/-- `-1 ∈ O₁`. -/
def m1 : orthogonalGroup (Fin 1) ℝ := ⟨-1, by
  rw [mem_orthogonalGroup_iff]; simp only [transpose_neg, transpose_one, mul_neg, mul_one, neg_neg]⟩

/-- `diag(a, b) ∈ O₂` for `a² = b² = 1`. -/
def diag2 (a b : ℝ) (ha : a * a = 1) (hb : b * b = 1) : orthogonalGroup (Fin 2) ℝ :=
  ⟨diagonal ![a, b], by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext i; fin_cases i <;> simp [ha, hb]⟩

/-- The time reflection `diag(-1, 1)` (time is coordinate `0`). -/
def timeFlip : orthogonalGroup (Fin 2) ℝ := diag2 (-1) 1 (by norm_num) (by norm_num)

/-- The space reflection `diag(1, -1)`. -/
def spaceFlip : orthogonalGroup (Fin 2) ℝ := diag2 1 (-1) (by norm_num) (by norm_num)

theorem pinPlusCover_gamma :
    ((pinPlusCover 1 gamma : orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = -1 := by
  ext i j
  change ExteriorAlgebra.ιInv (equivExterior (Qn 1)
    (involute (ι (Qn 1) e0) * ι (Qn 1) (Pi.single j 1) * ι (Qn 1) e0)) i = _
  have hs : (Pi.single j 1 : Fin 1 → ℝ) = e0 := by
    funext k; fin_cases j; fin_cases k; simp only [Fin.zero_eta, Fin.isValue, Pi.single_eq_same, e0]
  rw [hs, involute_ι, neg_mul, neg_mul, ι_e0_sq, one_mul, ← map_neg, ιInv_ι]
  fin_cases i; fin_cases j
  simp only [Fin.zero_eta, Fin.isValue, Pi.neg_apply, e0, Matrix.neg_apply, one_apply_eq]

theorem neg_ne_self (u : (CliffordAlgebra (Qn 1))ˣ) : -(u : CliffordAlgebra (Qn 1)) ≠ u :=
  fun h => Units.ne_zero u (by
    have h2 : (2 : ℝ) • (u : CliffordAlgebra (Qn 1)) = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero)

theorem neg_one_ne_one_pinPlus (n : ℕ) : ((pinPlusNegOne n).1 : pinPlus n) ≠ 1 := fun h =>
  (show -(1 : CliffordAlgebra (Qn n)) ≠ 1 from fun h' => one_ne_zero (α := CliffordAlgebra (Qn n))
    (by
      have h2 : (2 : ℝ) • (1 : CliffordAlgebra (Qn n)) = 0 := by
        rw [two_smul]; nth_rewrite 1 [← h']; exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero))
    (congrArg (fun x : pinPlus n => ((x : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n))) h)

/-- `{1, c}` for a central involution `c`. -/
def centralPair {G : Type*} [Group G] (c : G) (h2 : c * c = 1) : Subgroup G where
  carrier := {g | g = 1 ∨ g = c}
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul c)
    · exact Or.inr (mul_one c)
    · exact Or.inl h2
  inv_mem' {a} ha := by
    rcases ha with ha | ha <;> rw [ha]
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_right h2)

/-- A class `b` survives the quotient by the normal closure of a central involution `c`
unless `b ∈ {1, c}`. -/
theorem mk_ne_one_of_central {G : Type*} [Group G] {s : Set G} (c : G)
    (hc : ∀ g, c * g = g * c) (h2 : c * c = 1) (hs : ∀ x ∈ s, x = c) {b : G} (hb1 : b ≠ 1)
    (hbc : b ≠ c) : (QuotientGroup.mk b : G ⧸ Subgroup.normalClosure s) ≠ 1 := fun h => by
  have : (centralPair c h2).Normal := ⟨fun x hx g => by
    rcases hx with hx | hx <;> rw [hx]
    · exact Or.inl (by rw [mul_one, mul_inv_cancel])
    · exact Or.inr (by rw [← hc g, mul_assoc, mul_inv_cancel, mul_one])⟩
  rcases Subgroup.normalClosure_le_normal (N := centralPair c h2) (fun x hx => Or.inr (hs x hx))
    ((QuotientGroup.eq_one_iff b).mp h) with h' | h'
  exacts [hb1 h', hbc h']

/-- `-1` is central in `Pin⁺ₙ`. -/
theorem negOne_comm (n : ℕ) (g : pinPlus n) : (pinPlusNegOne n).1 * g = g * (pinPlusNegOne n).1 :=
  Subtype.ext (Units.ext (show -1 * _ = _ * -1 by rw [neg_one_mul, mul_neg_one]))

/-- `A` sits in the lower-right block. Fails for the `stabilize` convention `A ↦ diag(A, I)` and for
`A ↦ diag(I, Aᵀ)`. Catalogue: qt-not-standard-block-embedding-of-orthogonal-groups. -/
theorem blockEmbedding_natAdd (j k : ℕ) (A : orthogonalGroup (Fin k) ℝ) (a b : Fin k) :
    (orthogonalGroup.blockEmbedding j k A : Matrix (Fin (j + k)) (Fin (j + k)) ℝ)
      (Fin.natAdd j a) (Fin.natAdd j b) = (A : Matrix (Fin k) (Fin k) ℝ) a b := by
  simp only [orthogonalGroup.blockEmbedding, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply,
    submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂]

/-- The identity sits in the upper-left block. Fails for `A ↦ diag(A, I)` (at `j = k = 1`,
`A = -1`, entry `(0, 0)` would be `-1`).
Catalogue: qt-not-standard-block-embedding-of-orthogonal-groups. -/
theorem blockEmbedding_castAdd (j k : ℕ) (A : orthogonalGroup (Fin k) ℝ) (a b : Fin j) :
    (orthogonalGroup.blockEmbedding j k A : Matrix (Fin (j + k)) (Fin (j + k)) ℝ)
      (Fin.castAdd k a) (Fin.castAdd k b) = (1 : Matrix (Fin j) (Fin j) ℝ) a b := by
  simp only [orthogonalGroup.blockEmbedding, MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply,
    submatrix_apply, finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁]

/-- The flip `Fin (1 + m) ≃ Fin (m + 1)` after the cast `Fin (m + 1) ≃ Fin (1 + m)` is the inverse
of the cyclic rotation `i ↦ i + 1` of `Fin (m + 1)`. -/
theorem finAddFlip_comp_finCongr (m : ℕ) :
    (finAddFlip : Fin (1 + m) ≃ Fin (m + 1)) ∘ (finCongr (Nat.add_comm 1 m)).symm =
      ⇑(finRotate (m + 1))⁻¹ := by
  funext i
  apply (finRotate (m + 1)).injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, finRotate_succ]
  simp only [Function.comp_apply, Equiv.trans_apply, finAddFlip, Equiv.symm_apply_apply,
    Equiv.sumComm_apply, Sum.swap_swap, Equiv.apply_symm_apply]

/-- The cyclic permutation matrix of `Fin (m + 1)` has determinant `(-1)ᵐ`: it lies in `Oₘ₊₁`, and
in `SOₘ₊₁` only for `m` even. -/
theorem det_cyclicPermutation (m : ℕ) :
    ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix (finRotate (m + 1)).symm id).det =
      (-1) ^ m := by
  rw [det_permute, det_one, mul_one, Equiv.Perm.sign_symm, sign_finRotate, Nat.add_sub_cancel]
  push_cast
  rfl

/-- Dictionary: `diag(1, A)` of (2.18) is `diag(A, 1)` of `stabilize` with rows and columns
permuted by the flip `Fin (1 + m) ≃ Fin (m + 1)`. Fails if the two conventions were taken equal.
Catalogue: qt-not-standard-block-embedding-of-orthogonal-groups. -/
theorem blockEmbedding_one_eq_submatrix_stabilize (m : ℕ) (A : orthogonalGroup (Fin m) ℝ) :
    (orthogonalGroup.blockEmbedding 1 m A : Matrix (Fin (1 + m)) (Fin (1 + m)) ℝ) =
      (orthogonalGroup.stabilize m A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix
        finAddFlip finAddFlip := by
  ext p q
  obtain ⟨p, rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨q, rfl⟩ := finSumFinEquiv.surjective q
  rcases p with p | p <;> rcases q with q | q <;>
    simp only [orthogonalGroup.blockEmbedding, orthogonalGroup.stabilize, Matrix.stabilize,
      MonoidHom.coe_mk, OneHom.coe_mk, reindex_apply, submatrix_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      MonoidHom.codRestrict_apply, MonoidHom.coe_comp, Submonoid.coe_subtype, Function.comp_apply]

/-- Dictionary: on `Fin (m + 1)`, the embedding (2.18) `A ↦ diag(1, A)` is `A ↦ diag(A, 1)`
conjugated by the cyclic permutation matrix `P` of `i ↦ i - 1` (`det P = (-1)ᵐ`, so the
conjugation is by an element of `Oₘ₊₁`, not always of `SOₘ₊₁`).
Catalogue: qt-not-standard-block-embedding-of-orthogonal-groups. -/
theorem reindex_blockEmbedding_one (m : ℕ) (A : orthogonalGroup (Fin m) ℝ) :
    reindex (finCongr (Nat.add_comm 1 m)) (finCongr (Nat.add_comm 1 m))
        (orthogonalGroup.blockEmbedding 1 m A : Matrix (Fin (1 + m)) (Fin (1 + m)) ℝ) =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix (finRotate (m + 1)).symm id *
        (orthogonalGroup.stabilize m A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *
        ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix (finRotate (m + 1)).symm id)ᵀ := by
  have hP : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix (finRotate (m + 1)).symm id =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).submatrix (finRotate (m + 1)).symm
        (Equiv.refl _) := rfl
  rw [hP, transpose_submatrix, transpose_one, one_submatrix_mul, mul_submatrix_one,
    submatrix_submatrix, reindex_apply, blockEmbedding_one_eq_submatrix_stabilize,
    submatrix_submatrix, finAddFlip_comp_finCongr]
  rfl

/-- Dictionary for the towers: conjugation by the reversal permutation `i ↦ m - 1 - i` on each
`Oₘ` carries the tower of (2.18) into the tower of `stabilize`: reversing `diag(1, A)` gives
`diag(A', 1)` with `A'` the reversal of `A`. So a system over the embeddings (2.18) becomes one
over `stabilize` by conjugating every `ρₘ` by the reversal matrix.
Catalogue: qt-not-standard-block-embedding-of-orthogonal-groups. -/
theorem blockEmbedding_one_rev (m : ℕ) (A : orthogonalGroup (Fin m) ℝ) :
    (reindex (finCongr (Nat.add_comm 1 m)) (finCongr (Nat.add_comm 1 m))
        (orthogonalGroup.blockEmbedding 1 m A : Matrix (Fin (1 + m)) (Fin (1 + m)) ℝ)).submatrix
          Fin.rev Fin.rev =
      Matrix.stabilize 1 ((A : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev Fin.rev) := by
  have h0 : (finCongr (Nat.add_comm 1 m)).symm (Fin.rev (Fin.last m)) = Fin.castAdd m 0 :=
    Fin.ext (by
      rw [Fin.rev_last, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      rfl)
  have hs (k : Fin m) : (finCongr (Nat.add_comm 1 m)).symm (Fin.rev (Fin.castSucc k)) =
      Fin.natAdd 1 (Fin.rev k) :=
    Fin.ext (by
      rw [Fin.rev_castSucc, finCongr_symm, finCongr_apply, Fin.val_cast, Fin.val_succ,
        Fin.val_natAdd]
      omega)
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [submatrix_apply, reindex_apply, h0, hs, orthogonalGroup.blockEmbedding,
      MonoidHom.coe_mk, OneHom.coe_mk, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castSucc,
      finSumFinEquiv_symm_last, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.stabilize, Matrix.zero_apply]

/-- `det(-1 ∈ O₁) = -1`. Fails for a trivial (or absolute-value) determinant.
Catalogue: qt-def-canonical-central-element-and-z-2z-grading-on-the-nonrelativ. -/
theorem det_m1 : ((orthogonalGroup.det 1 m1 : unitary ℝ) : ℝ) = -1 := by
  show (-1 : Matrix (Fin 1) (Fin 1) ℝ).det = -1
  rw [det_unique, neg_apply, one_apply_eq]

/-- The time reflection fixes space pointwise, so lies in `O₁ × {id}`. Fails if the pointwise-fixed
factor is time (`{id} × O_{n-1}`) or if the kernel is taken. Catalogue:
qt-con-the-nonrelativistic-internal-symmetry-group-in-and-its-stabi. -/
theorem timeFlip_mem : timeFlip ∈ orthogonalGroup.timeReflections 2 := by
  show ∀ v : Fin 2 → ℝ, (∀ i : Fin 2, (i : ℕ) = 0 → v i = 0) →
    (timeFlip : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = v
  intro v hv
  funext i
  fin_cases i
  · simp [timeFlip, diag2, mulVec_diagonal, hv 0 rfl]
  · simp [timeFlip, diag2, mulVec_diagonal]

/-- Non-instance: the space reflection moves `e₁`, so is not in `O₁ × {id}`. Fails for `⊤`, for the
time-fixing `{id} × O_{n-1}`.
Catalogue: qt-con-the-nonrelativistic-internal-symmetry-group-in-and-its-stabi. -/
theorem spaceFlip_not_mem : spaceFlip ∉ orthogonalGroup.timeReflections 2 := by
  intro h
  have h' : ∀ v : Fin 2 → ℝ, (∀ i : Fin 2, (i : ℕ) = 0 → v i = 0) →
      (spaceFlip : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = v := h
  have h1 := congrFun (h' ![0, 1] fun i hi => by fin_cases i <;> simp_all) 1
  norm_num [spaceFlip, diag2, mulVec_diagonal] at h1

/-- For `H₂ = O₂`, `ρ = id`, the time reflection lies in `I₂`. Fails for `Iₙ = ker ρₙ = K`.
Catalogue: qt-con-the-nonrelativistic-internal-symmetry-group-in-and-its-stabi. -/
theorem timeFlip_mem_internal :
    timeFlip ∈ nonrelativisticInternalGroup (MonoidHom.id (orthogonalGroup (Fin 2) ℝ)) :=
  Subgroup.mem_comap.mpr timeFlip_mem

/-- For `H₂ = O₂`, the space reflection is not in `I₂`. Fails for `Iₙ = Hₙ`.
Catalogue: qt-con-the-nonrelativistic-internal-symmetry-group-in-and-its-stabi. -/
theorem spaceFlip_not_mem_internal :
    spaceFlip ∉ nonrelativisticInternalGroup (MonoidHom.id (orthogonalGroup (Fin 2) ℝ)) :=
  fun h => spaceFlip_not_mem (Subgroup.mem_comap.mp h)

/-- Time reversal is odd, `φ(diag(-1, 1)) = -1`. Fails for a trivial grading (e.g. the
determinant of the spatial block). Catalogue:
qt-def-canonical-central-element-and-z-2z-grading-on-the-nonrelativ. -/
theorem grading_timeFlip :
    ((nonrelativisticGrading (MonoidHom.id (orthogonalGroup (Fin 2) ℝ))
      ⟨timeFlip, timeFlip_mem_internal⟩ : unitary ℝ) : ℝ) = -1 := by
  show (diagonal ![(-1 : ℝ), 1]).det = -1
  simp [det_diagonal, Fin.prod_univ_two]

/-- Degenerate case: in dimension one there is no space, so `O₁ × {id} = O₁`. Fails if the fixed
factor is time. Catalogue: qt-con-the-nonrelativistic-internal-symmetry-group-in-and-its-stabi. -/
theorem timeReflections_one : orthogonalGroup.timeReflections 1 = ⊤ := by
  refine eq_top_iff.mpr fun A _ v hv => ?_
  have hv0 : v = 0 := funext fun i => by rw [Subsingleton.elim i 0]; exact hv 0 rfl
  rw [hv0, mulVec_zero]

/-- On `Iₙ₊₁` the grading is trivial exactly on `K = ker ρ`: an element of `O₁ × {id}` is
`diag(±1, 1, …, 1)`, with determinant its time entry. Fails for a grading by the spatial block.
Catalogue: qt-def-canonical-central-element-and-z-2z-grading-on-the-nonrelativ. -/
theorem nonrelativisticGrading_eq_one_iff {n : ℕ} {H : Type*} [Group H]
    (ρ : H →* orthogonalGroup (Fin (n + 1)) ℝ) (h : nonrelativisticInternalGroup ρ) :
    nonrelativisticGrading ρ h = 1 ↔ ρ h = 1 := by
  refine ⟨fun hφ => ?_, fun hρ => by
    change orthogonalGroup.det _ (ρ h) = 1
    rw [hρ, map_one]⟩
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    ((ρ h : orthogonalGroup (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) with hAdef
  have hfix : ∀ v : Fin (n + 1) → ℝ, (∀ i : Fin (n + 1), (i : ℕ) = 0 → v i = 0) → A *ᵥ v = v :=
    h.2
  have hcol : ∀ i j : Fin (n + 1), j ≠ 0 → A i j = (1 : Matrix _ _ ℝ) i j := fun i j hj => by
    have := congrFun (hfix (Pi.single j 1) fun k hk => by
      rw [Pi.single_apply, if_neg (fun e => hj (e.symm.trans (Fin.ext hk)))]) i
    rw [mulVec_single_one] at this
    change A i j = _ at this
    rw [this, Pi.single_apply, one_apply]
  have horth : Aᵀ * A = 1 := (mem_orthogonalGroup_iff' _ _).1 (ρ h).2
  have hrow : ∀ k : Fin (n + 1), k ≠ 0 → A k 0 = 0 := fun k hk => by
    have := congrFun (congrFun horth k) 0
    rw [mul_apply, Finset.sum_eq_single k (fun i _ hik => by
      rw [transpose_apply, hcol i k hk, one_apply_ne hik, zero_mul]) (by simp),
      transpose_apply, hcol k k hk, one_apply_eq, one_mul, one_apply_ne hk] at this
    exact this
  have hdiag : A = diagonal (Function.update 1 0 (A 0 0)) := by
    ext i j
    by_cases hj : j = 0
    · subst hj
      by_cases hi : i = 0
      · subst hi; simp
      · rw [hrow i hi, diagonal_apply_ne _ hi]
    · rw [hcol i j hj, one_apply, diagonal_apply]
      split_ifs with e
      · subst e; rw [Function.update_of_ne hj]; rfl
      · rfl
  have hdet : A.det = A 0 0 := by
    rw [hdiag, det_diagonal, Fin.prod_univ_succ, Function.update_self]
    simp only [ne_eq, Fin.succ_ne_zero, not_false_eq_true, Function.update_of_ne, Pi.one_apply,
      Finset.prod_const_one, mul_one]
    rw [← hdiag]
  have h00 : A 0 0 = 1 := by
    rw [← hdet]
    exact congrArg (fun u : unitary ℝ => (u : ℝ)) hφ
  refine Subtype.ext ?_
  change A = 1
  rw [hdiag, h00, show Function.update (1 : Fin (n + 1) → ℝ) 0 1 = 1 from
    Function.update_eq_self_iff.mpr rfl]
  exact diagonal_one

/-- The element is `-1`. Fails for `1 ∈ ker(Pin⁺ₙ → Oₙ)`.
Catalogue: qt-con-reconstruction-of-the-symmetry-type-hn-n-from-in-k0. -/
theorem pinPlusNegOne_val (n : ℕ) :
    (((pinPlusNegOne n : pinPlus n) : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) = -1 :=
  rfl

/-- `-1 ≠ 1` in `Pin⁺₁`: the kernel element is nontrivial. Fails for `1`.
Catalogue: qt-con-reconstruction-of-the-symmetry-type-hn-n-from-in-k0. -/
theorem pinPlusNegOne_ne_one : (pinPlusNegOne 1 : pinPlus 1) ≠ 1 := fun h =>
  neg_ne_self 1 (by
    rw [Units.val_one]
    exact congrArg
      (fun x : pinPlus 1 => ((x : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1))) h)

/-- `spinNegOne` is `-1`. Fails for `1 ∈ Spinₙ`.
Catalogue: qt-def-canonical-central-element-and-z-2z-grading-on-the-nonrelativ. -/
theorem spinNegOne_val (n : ℕ) :
    ((((spinNegOne n : spinOfPinPlus n) : pinPlus n) : (CliffordAlgebra (Qn n))ˣ) :
      CliffordAlgebra (Qn n)) = -1 :=
  rfl

/-- Twisted conjugation `v ↦ α(x) v x⁻¹` by an element of `Pin(Q)` preserves `V ⊂ Cl(Q)`. -/
theorem involute_mul_ι_mul_inv_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) {x : (CliffordAlgebra Q)ˣ} (hx : x ∈ pinGroupOfUnitVectors Q)
    (v : V) : ∃ w, involute (x : CliffordAlgebra Q) * ι Q v * ↑x⁻¹ = ι Q w := by
  have hinv (x : (CliffordAlgebra Q)ˣ) (v₀ : V) (hx : (x : CliffordAlgebra Q) = ι Q v₀)
      (h₀ : Q v₀ = 1 ∨ Q v₀ = -1) :
      ((x⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q (Q v₀ • v₀) :=
    Units.inv_eq_of_mul_eq_one_right (by
      rw [hx, map_smul, mul_smul_comm, ι_sq_scalar, Algebra.smul_def, ← map_mul]
      rcases h₀ with h | h <;> rw [h] <;> norm_num)
  have hgen (x : (CliffordAlgebra Q)ˣ) (v₀ : V) (hx : (x : CliffordAlgebra Q) = ι Q v₀)
      (h₀ : Q v₀ = 1 ∨ Q v₀ = -1) (v : V) :
      ∃ w, involute (x : CliffordAlgebra Q) * ι Q v * ↑x⁻¹ = ι Q w :=
    ⟨Q v₀ • -(QuadraticMap.polar Q v₀ v • v₀ - Q v₀ • v), by
      rw [hinv x v₀ hx h₀, hx, involute_ι, map_smul, map_smul, map_neg, ← ι_mul_ι_mul_ι,
        mul_smul_comm, neg_mul, neg_mul]⟩
  have hneg (v : V) : involute ((-1 : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q v *
      ↑(-1 : (CliffordAlgebra Q)ˣ)⁻¹ = ι Q v := by
    simp only [Units.val_neg, Units.val_one, map_neg, map_one, neg_mul, one_mul, inv_neg,
      inv_one, mul_neg, mul_one, neg_neg]
  refine Subgroup.closure_induction'' (p := fun (x : (CliffordAlgebra Q)ˣ) _ => ∀ v, ∃ w,
    involute (x : CliffordAlgebra Q) * ι Q v *
        ((x⁻¹ : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = ι Q w) ?_ ?_ ?_ ?_ hx v
  · rintro x (rfl | ⟨v₀, hv, h₀⟩) v
    · exact ⟨v, hneg v⟩
    · exact hgen x v₀ hv h₀ v
  · rintro x (rfl | ⟨v₀, hv, h₀⟩) v
    · exact ⟨v, by rw [inv_neg, inv_one]; exact hneg v⟩
    · refine hgen x⁻¹ (Q v₀ • v₀) (hinv x v₀ hv h₀) ?_ v
      rw [QuadraticMap.map_smul]
      rcases h₀ with h | h <;> rw [h] <;> norm_num
  · exact fun v => ⟨v, by simp only [Units.val_one, map_one, one_mul, inv_one, mul_one]⟩
  · intro x y _ _ hx hy v
    obtain ⟨w₁, h₁⟩ := hy v
    obtain ⟨w₂, h₂⟩ := hx w₁
    exact ⟨w₂, by
      rw [← h₂, ← h₁, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, map_mul]
      simp only [mul_assoc]⟩

/-- An element `k` of `Pin(Q)` fixing every vector under twisted conjugation commutes with every
even element of `Pin(Q)`. -/
theorem commute_of_involute_mul_ι_mul_inv {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (k : pinGroupOfUnitVectors Q)
    (hk : ∀ v, involute ((k : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * ι Q v *
      ↑(k : (CliffordAlgebra Q)ˣ)⁻¹ = ι Q v)
    (z : pinGroupOfUnitVectors Q)
    (hz : involute ((z : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = (z : (CliffordAlgebra Q)ˣ)) :
    Commute z k := by
  set a : CliffordAlgebra Q := ((k : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  set b : CliffordAlgebra Q := involute a
  have hb (v : V) : b * ι Q v = ι Q v * a := calc
    b * ι Q v = b * ι Q v * ↑(k : (CliffordAlgebra Q)ˣ)⁻¹ * a := by
      rw [mul_assoc (b * ι Q v), Units.inv_mul, mul_one]
    _ = ι Q v * a := by rw [hk v]
  have ha (v : V) : a * ι Q v = ι Q v * b := by
    have h := congrArg involute (hb v)
    rw [map_mul, map_mul, involute_involute, involute_ι, mul_neg, neg_mul, neg_inj] at h
    exact h
  let P : (CliffordAlgebra Q)ˣ → Prop := fun x =>
    (involute (x : CliffordAlgebra Q) = x ∧ a * x = x * a ∧ b * x = x * b) ∨
      (involute (x : CliffordAlgebra Q) = -x ∧ a * x = x * b ∧ b * x = x * a)
  have hι (x : (CliffordAlgebra Q)ˣ) (v : V) (hx : (x : CliffordAlgebra Q) = ι Q v) : P x :=
    Or.inr ⟨by rw [hx, involute_ι], by rw [hx, ha], by rw [hx, hb]⟩
  have hm1 : P (-1) := Or.inl ⟨by simp only [Units.val_neg, Units.val_one, map_neg, map_one],
    by simp only [Units.val_neg, Units.val_one, mul_neg, neg_mul, mul_one, one_mul],
    by simp only [Units.val_neg, Units.val_one, mul_neg, neg_mul, mul_one, one_mul]⟩
  have hP : P z := by
    refine Subgroup.closure_induction'' (p := fun x _ => P x) ?_ ?_ ?_ ?_ z.2
    · rintro x (rfl | ⟨v₀, hv, -⟩)
      · exact hm1
      · exact hι x v₀ hv
    · rintro x (rfl | ⟨v₀, hv, h₀⟩)
      · rw [inv_neg, inv_one]; exact hm1
      · refine hι x⁻¹ (Q v₀ • v₀) (Units.inv_eq_of_mul_eq_one_right ?_)
        rw [hv, map_smul, mul_smul_comm, ι_sq_scalar, Algebra.smul_def, ← map_mul]
        rcases h₀ with h | h <;> rw [h] <;> norm_num
    · exact Or.inl ⟨by rw [Units.val_one, map_one], by rw [Units.val_one, mul_one, one_mul],
        by rw [Units.val_one, mul_one, one_mul]⟩
    · intro x y _ _ hx hy
      rcases hx with ⟨hx, hax, hbx⟩ | ⟨hx, hax, hbx⟩ <;>
        rcases hy with ⟨hy, hay, hby⟩ | ⟨hy, hay, hby⟩
      · exact Or.inl ⟨by rw [Units.val_mul, map_mul, hx, hy],
          by rw [Units.val_mul, ← mul_assoc, hax, mul_assoc, hay, mul_assoc],
          by rw [Units.val_mul, ← mul_assoc, hbx, mul_assoc, hby, mul_assoc]⟩
      · exact Or.inr ⟨by rw [Units.val_mul, map_mul, hx, hy, mul_neg],
          by rw [Units.val_mul, ← mul_assoc, hax, mul_assoc, hay, mul_assoc],
          by rw [Units.val_mul, ← mul_assoc, hbx, mul_assoc, hby, mul_assoc]⟩
      · exact Or.inr ⟨by rw [Units.val_mul, map_mul, hx, hy, neg_mul],
          by rw [Units.val_mul, ← mul_assoc, hax, mul_assoc, hby, mul_assoc],
          by rw [Units.val_mul, ← mul_assoc, hbx, mul_assoc, hay, mul_assoc]⟩
      · exact Or.inl ⟨by rw [Units.val_mul, map_mul, hx, hy, neg_mul_neg],
          by rw [Units.val_mul, ← mul_assoc, hax, mul_assoc, hby, mul_assoc],
          by rw [Units.val_mul, ← mul_assoc, hbx, mul_assoc, hay, mul_assoc]⟩
  refine Subtype.ext (Units.ext ?_)
  change ((z : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) * a =
    a * ((z : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)
  rcases hP with ⟨-, h, -⟩ | ⟨h, -, -⟩
  · exact h.symm
  · have h0 : ((z : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 0 := by
      have h2 : (2 : ℝ) • ((z : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 0 := by
        rw [two_smul]; nth_rewrite 1 [← hz, h]; exact neg_add_cancel _
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [h0, zero_mul, mul_zero]

/-- Elements of `ker(Pin⁺ₙ → Oₙ)` fix every vector under twisted conjugation. -/
theorem involute_mul_ι_mul_inv_of_mem_ker {n : ℕ} {k : pinPlus n}
    (hk : k ∈ (pinPlusCover n).ker) (v : Fin n → ℝ) :
    involute ((k : (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) * ι (Qn n) v *
      ↑(k : (CliffordAlgebra (Qn n))ˣ)⁻¹ = ι (Qn n) v := by
  obtain ⟨w, hw⟩ := involute_mul_ι_mul_inv_mem (Qn n) k.2 v
  have hT : ExteriorAlgebra.ιInv ∘ₗ (equivExterior (Qn n)).toLinearMap ∘ₗ
      LinearMap.mulRight ℝ (↑(k : (CliffordAlgebra (Qn n))ˣ)⁻¹ : CliffordAlgebra (Qn n)) ∘ₗ
      LinearMap.mulLeft ℝ (involute ((k : (CliffordAlgebra (Qn n))ˣ) :
        CliffordAlgebra (Qn n))) ∘ₗ ι (Qn n) = LinearMap.id :=
    LinearMap.toMatrix'.injective ((congrArg Subtype.val (MonoidHom.mem_ker.mp hk)).trans
      LinearMap.toMatrix'_id.symm)
  have h := LinearMap.congr_fun hT v
  change ExteriorAlgebra.ιInv (equivExterior (Qn n) (involute ((k : (CliffordAlgebra (Qn n))ˣ) :
    CliffordAlgebra (Qn n)) * ι (Qn n) v * ↑(k : (CliffordAlgebra (Qn n))ˣ)⁻¹)) = v at h
  rw [hw, ιInv_ι] at h
  rw [hw, h]

/-- The inclusion `Spinₙ ⊂ Pin⁺ₙ`, a lift of `Spinₙ → SOₙ` along `ρₙ = Pin⁺ₙ → Oₙ`; its image
centralises `ker ρₙ = {±1}`. -/
def spinInclusion (n : ℕ) : SpinLift (pinPlusCover n) :=
  ⟨(spinOfPinPlus n).subtype, fun _ => rfl, fun z k hk =>
    commute_of_involute_mul_ι_mul_inv (Qn n) k (involute_mul_ι_mul_inv_of_mem_ker hk) z
      (Units.ext_iff.mp z.2)⟩

/-- The lift of Cor. 2.12 for the Pin⁺ symmetry type in spacetime dimension four:
`H₄ = Pin⁺₄`, `s : Spin₄ ⊂ Pin⁺₄` the inclusion. -/
def spinLiftPinPlusFour : SpinLift (pinPlusCover 4) := spinInclusion 4

/-- For `Hₙ = Pin⁺ₙ` with `s` the inclusion of `Spinₙ`, `k₀ = -1 = (-1)^F`. Fails for
`k₀ = 1`. Catalogue: qt-def-canonical-central-element-and-z-2z-grading-on-the-nonrelativ. -/
theorem canonicalCentralElement_pinPlus (n : ℕ) :
    (((canonicalCentralElement (pinPlusCover n) (spinInclusion n) : pinPlus n) :
      (CliffordAlgebra (Qn n))ˣ) : CliffordAlgebra (Qn n)) = -1 :=
  rfl

/-- `k₀ ∈ K = ker ρₙ` for every lift `s` of Cor. 2.12. Fails if the lift hypothesis is dropped
(then `s = 1` is allowed, or `s` need not cover `Spinₙ → SOₙ`).
Catalogue: qt-def-canonical-central-element-and-z-2z-grading-on-the-nonrelativ. -/
theorem canonicalCentralElement_mem_ker {n : ℕ} {H : Type*} [Group H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ) (s : SpinLift ρ) :
    canonicalCentralElement ρ s ∈ ρ.ker := by
  rw [MonoidHom.mem_ker, canonicalCentralElement, s.ρ_toHom]
  exact (pinPlusNegOne n).2

/-- For `Hₙ = Pin⁺ₙ`, `k₀ ≠ 1`. Fails for `k₀ = s(1)`.
Catalogue: qt-def-canonical-central-element-and-z-2z-grading-on-the-nonrelativ. -/
theorem canonicalCentralElement_pinPlus_ne_one (n : ℕ) :
    canonicalCentralElement (pinPlusCover n) (spinInclusion n) ≠ 1 :=
  neg_one_ne_one_pinPlus n

/-- The basis vector `eᵢ ∈ ℝ³`. -/
abbrev e3 (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

theorem Qn_e3 (i : Fin 3) : Qn 3 (e3 i) = 1 := by
  simp only [QuadraticMap.weightedSumSquares_apply, e3, smul_eq_mul, one_mul]
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
    (by simp), Pi.single_eq_same, mul_one]

theorem ι_e3_sq (i : Fin 3) : ι (Qn 3) (e3 i) * ι (Qn 3) (e3 i) = 1 := by
  rw [ι_sq_scalar, Qn_e3, map_one]

theorem ι_e3_anticomm {i j : Fin 3} (h : i ≠ j) :
    ι (Qn 3) (e3 i) * ι (Qn 3) (e3 j) = -(ι (Qn 3) (e3 j) * ι (Qn 3) (e3 i)) := by
  refine ι_mul_ι_comm_of_isOrtho ?_
  show Qn 3 (e3 i + e3 j) = Qn 3 (e3 i) + Qn 3 (e3 j)
  rw [Qn_e3, Qn_e3]
  simp only [QuadraticMap.weightedSumSquares_apply, e3, smul_eq_mul, one_mul, Pi.add_apply]
  fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_three, Pi.single_apply]

/-- The even element `eᵢ eⱼ ∈ Spin₃`. -/
def spinPair (i j : Fin 3) : spinOfPinPlus 3 :=
  ⟨⟨⟨ι (Qn 3) (e3 i), ι (Qn 3) (e3 i), ι_e3_sq i, ι_e3_sq i⟩,
      Subgroup.subset_closure (Or.inr ⟨e3 i, rfl, Or.inl (Qn_e3 i)⟩)⟩ *
    ⟨⟨ι (Qn 3) (e3 j), ι (Qn 3) (e3 j), ι_e3_sq j, ι_e3_sq j⟩,
      Subgroup.subset_closure (Or.inr ⟨e3 j, rfl, Or.inl (Qn_e3 j)⟩)⟩,
    Units.ext (by
      change involute (ι (Qn 3) (e3 i) * ι (Qn 3) (e3 j)) = ι (Qn 3) (e3 i) * ι (Qn 3) (e3 j)
      rw [map_mul, involute_ι, involute_ι, neg_mul_neg])⟩

theorem spinPair_val (i j : Fin 3) :
    (((spinPair i j : pinPlus 3) : (CliffordAlgebra (Qn 3))ˣ) : CliffordAlgebra (Qn 3)) =
      ι (Qn 3) (e3 i) * ι (Qn 3) (e3 j) :=
  rfl

/-- `Spin₃` is not commutative: `e₀e₁` and `e₁e₂` do not commute. -/
theorem spinPair_not_comm : spinPair 0 1 * spinPair 1 2 ≠ spinPair 1 2 * spinPair 0 1 := by
  intro h
  have h1 := congrArg (fun x : spinOfPinPlus 3 =>
    (((x : pinPlus 3) : (CliffordAlgebra (Qn 3))ˣ) : CliffordAlgebra (Qn 3))) h
  simp only [Subgroup.coe_mul, Units.val_mul, spinPair_val] at h1
  set a := ι (Qn 3) (e3 0)
  set b := ι (Qn 3) (e3 1)
  set c := ι (Qn 3) (e3 2)
  have hbb : b * b = 1 := ι_e3_sq 1
  have hcc : c * c = 1 := ι_e3_sq 2
  have haa : a * a = 1 := ι_e3_sq 0
  have hca : c * a = -(a * c) := ι_e3_anticomm (by decide)
  have hba : b * a = -(a * b) := ι_e3_anticomm (by decide)
  have hcb : c * b = -(b * c) := ι_e3_anticomm (by decide)
  have hl : a * b * (b * c) = a * c := by rw [mul_assoc, ← mul_assoc b, hbb, one_mul]
  have hr : b * c * (a * b) = -(a * c) := by
    rw [mul_assoc, ← mul_assoc c, hca, neg_mul, mul_neg, mul_assoc a, hcb, mul_neg, mul_neg,
      neg_neg, ← mul_assoc, ← mul_assoc, hba, neg_mul, neg_mul, mul_assoc (a * b), hl]
  rw [hl, hr] at h1
  have h2 : (1 : CliffordAlgebra (Qn 3)) = -1 := by
    have h3 : a * c * (c * a) = 1 := by rw [mul_assoc, ← mul_assoc c, hcc, one_mul, haa]
    calc (1 : CliffordAlgebra (Qn 3)) = a * c * (c * a) := h3.symm
      _ = -(a * c) * (c * a) := by rw [← h1]
      _ = -1 := by rw [neg_mul, h3]
  exact neg_one_ne_one_pinPlus 3 (Subtype.ext (Units.ext h2.symm))

/-- `k₀` commutes with every `k ∈ K = ker ρₙ`, for every lift `s` of Cor. 2.12. Fails if the
centralising condition on `s` is dropped (then `s(-1)` need not be central: the lift
`z ↦ (z, (z, 1))` into `Spin₃ × ((SU(2) × SU(2)) ⋊ ℤ/2)` is a counterexample).
Catalogue: qt-def-canonical-central-element-and-z-2z-grading-on-the-nonrelativ. -/
theorem canonicalCentralElement_commute_ker {n : ℕ} {H : Type*} [Group H]
    (ρ : H →* orthogonalGroup (Fin n) ℝ) (s : SpinLift ρ) (k : H) (hk : k ∈ ρ.ker) :
    Commute (canonicalCentralElement ρ s) k :=
  s.commute_ker _ k hk

/-- Non-instance: for `H = Spin₃ × Spin₃` with `ρ = (Pin⁺₃ → O₃) ∘ fst`, the diagonal
`z ↦ (z, z)` covers `Spin₃ → SO₃` but is not the lift of Cor. 2.12: `{1} × Spin₃ ⊂ ker ρ` and
`Spin₃` is not commutative (its `s(-1) = (-1, -1)` is not the source's `k₀ = (-1, 1)`). Fails if
the centralising condition on `s` is dropped.
Catalogue: qt-def-canonical-central-element-and-z-2z-grading-on-the-nonrelativ. -/
theorem spinLift_toHom_ne_diagonal (s : SpinLift ((pinPlusCover 3).comp
    ((spinOfPinPlus 3).subtype.comp (MonoidHom.fst (spinOfPinPlus 3) (spinOfPinPlus 3))))) :
    s.toHom ≠ (MonoidHom.id _).prod (MonoidHom.id _) := fun h => by
  have hk : ((1 : spinOfPinPlus 3), spinPair 1 2) ∈ ((pinPlusCover 3).comp
      ((spinOfPinPlus 3).subtype.comp (MonoidHom.fst _ _))).ker := by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.coe_fst,
      map_one, map_one]
  have hc := (s.commute_ker (spinPair 0 1) _ hk).eq
  rw [h] at hc
  exact spinPair_not_comm (congrArg Prod.snd hc)

/-- Non-instance: a generator of `ℤ/4` is not a `k₀` (order must divide two). Fails if `k₀² = 1`
is dropped. Catalogue: qt-def-canonical-central-element-and-z-2z-grading-on-the-nonrelativ. -/
theorem internalSymmetryData_k₀_ne_generator (D : InternalSymmetryData (Multiplicative (ZMod 4))) :
    D.k₀ ≠ Multiplicative.ofAdd 1 := fun h => by
  have h2 := D.k₀_sq
  rw [h] at h2
  exact absurd h2 (by decide)

/-- Non-instance: the non-central transposition `(0 1) ∈ S₃` is not a `k₀`. Fails if centrality is
dropped. Catalogue: qt-def-canonical-central-element-and-z-2z-grading-on-the-nonrelativ. -/
theorem internalSymmetryData_k₀_ne_swap (D : InternalSymmetryData (Equiv.Perm (Fin 3))) :
    D.k₀ ≠ Equiv.swap 0 1 := fun h => by
  have h2 := Subgroup.mem_center_iff.mp D.k₀_mem_center (Equiv.swap 1 2)
  rw [h] at h2
  exact absurd h2 (by decide)

/-- `k₀ ∈ K = ker φ`: with `φ = id` on `O₁ = {±1}`, `k₀ = 1`. Fails if `φ k₀ = 1` is dropped.
Catalogue: qt-def-canonical-central-element-and-z-2z-grading-on-the-nonrelativ. -/
theorem internalSymmetryData_k₀_eq_one (D : InternalSymmetryData (unitary ℝ))
    (h : D.φ = MonoidHom.id _) : D.k₀ = 1 := by
  have h2 := D.φ_k₀
  rw [h] at h2
  exact h2

/-- `(Pin⁺₁, -1, det ∘ ρ₁)`: the triple of `Hₙ = Pin⁺ₙ` (the hypotheses are jointly satisfiable).
Catalogue: qt-def-canonical-central-element-and-z-2z-grading-on-the-nonrelativ. -/
def pinOneData : InternalSymmetryData (pinPlus 1) where
  k₀ := (pinPlusNegOne 1).1
  k₀_mem_center := Subgroup.mem_center_iff.mpr fun g => (negOne_comm 1 g).symm
  k₀_sq := by
    rw [pow_two]
    exact Subtype.ext (Units.ext (show (-1 : CliffordAlgebra (Qn 1)) * -1 = 1 by
      rw [neg_mul_neg, one_mul]))
  φ := (orthogonalGroup.det 1).comp (pinPlusCover 1)
  φ_k₀ := by rw [MonoidHom.comp_apply, MonoidHom.mem_ker.mp (pinPlusNegOne 1).2, map_one]

/-- `α̂` is the grading involution. Fails for `α̂ = id`.
Catalogue: qt-def-extended-pin-group-pin-hat-n. -/
theorem pinHatAutomorphism_val {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    (x : pinGroupOfUnitVectors Q) :
    (((pinHatAutomorphism Q x : pinGroupOfUnitVectors Q) : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q) = involute ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) :=
  rfl

/-- `α̂(e₀) = -e₀` for the odd `e₀ ∈ Pin⁺₁`. Fails for `α̂ = id`.
Catalogue: qt-def-extended-pin-group-pin-hat-n. -/
theorem pinHatAutomorphism_gamma :
    (((pinHatAutomorphism (Qn 1) gamma : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) :
      CliffordAlgebra (Qn 1)) = -ι (Qn 1) e0 := by
  show involute (ι (Qn 1) e0) = _
  rw [involute_ι]

/-- The generator of `µ₂` acts by `α̂`. Fails for the trivial action (`µ₂ × Pin`).
Catalogue: qt-def-extended-pin-group-pin-hat-n. -/
theorem pinHatAction_neg_one {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    (x : pinGroupOfUnitVectors Q) :
    (((pinHatAction Q (-1) x : pinGroupOfUnitVectors Q) : (CliffordAlgebra Q)ˣ) :
      CliffordAlgebra Q) = involute ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := by
  show ((if (-1 : ℤˣ) = 1 then 1 else pinHatAutomorphism Q) x : pinGroupOfUnitVectors Q).1.1 = _
  rw [if_neg (by decide)]
  rfl

/-- `Pin-hat⁻₁ ∋ (e₀, 1)` with `e₀² = -1` (the Pin⁻ sign). Fails for `µ₂ ⋉ Pin⁺ₙ`.
Catalogue: qt-def-extended-pin-group-pin-hat-n. -/
theorem pinHatMinus_sq_neg_one :
    ∃ x : PinHatMinus 1, x.left.1.1 * x.left.1.1 = -1 :=
  ⟨⟨gammaMinus, 1⟩, ιm_e0_sq⟩

theorem pinHatAction_neg_one_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) : pinHatAction Q (-1) = pinHatAutomorphism Q := by
  show (if (-1 : ℤˣ) = 1 then 1 else pinHatAutomorphism Q) = _
  exact if_neg (by decide)

/-- `α̂` is the identity on the even part (`Spin`). Fails for `α̂ = -id` on everything.
Catalogue: qt-def-extended-pin-group-pin-hat-n. -/
theorem pinHatAutomorphism_of_even {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (x : pinGroupOfUnitVectors Q)
    (hx : ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ∈ evenOdd Q 0) :
    pinHatAutomorphism Q x = x :=
  Subtype.ext (Units.ext (involute_eq_of_mem_even hx))

/-- `α̂² = 1`. Fails for an automorphism of order other than two.
Catalogue: qt-def-extended-pin-group-pin-hat-n. -/
theorem pinHatAutomorphism_mul_self {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) : pinHatAutomorphism Q * pinHatAutomorphism Q = 1 :=
  MulEquiv.ext fun _ => Subtype.ext (Units.ext (involute_involute _))

/-- The action of `µ₂` on `Pin⁺₁` is nontrivial (`e₀ ↦ -e₀`). Fails for `µ₂ × Pin`.
Catalogue: qt-def-extended-pin-group-pin-hat-n. -/
theorem pinHatAction_ne_one : pinHatAction (Qn 1) (-1) ≠ 1 := fun h => by
  have h1 := congrArg (fun f : MulAut (pinPlus 1) =>
    (((f gamma : pinPlus 1) : (CliffordAlgebra (Qn 1))ˣ) : CliffordAlgebra (Qn 1))) h
  rw [pinHatAction_neg_one] at h1
  change involute (ι (Qn 1) e0) = ι (Qn 1) e0 at h1
  rw [involute_ι] at h1
  exact neg_ne_self ⟨ι (Qn 1) e0, ι (Qn 1) e0, ι_e0_sq, ι_e0_sq⟩ h1

/-- In `Pin-hat⁻ₙ`, conjugation by the generator of `µ₂` acts on `Pin⁻ₙ` by `α̂`. Fails for
`µ₂ × Pin⁻ₙ`. Catalogue: qt-def-extended-pin-group-pin-hat-n. -/
theorem pinHatMinus_conj (n : ℕ) (x : pinGroupOfUnitVectors
    (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (-1 : ℝ))) :
    (SemidirectProduct.inr (-1) * SemidirectProduct.inl x * (SemidirectProduct.inr (-1))⁻¹ :
      PinHatMinus n) = SemidirectProduct.inl (pinHatAutomorphism _ x) := by
  rw [← map_inv, ← SemidirectProduct.inl_aut]
  congr 1

/-- Degenerate case `n = 0`: `Pin⁻₀ = {±1}` is even, `α̂ = id`, and `Pin-hat⁻₀ = Pin⁻₀ × µ₂`, so the
generator of `µ₂` is central. Fails if `α̂` negates everything.
Catalogue: qt-def-extended-pin-group-pin-hat-n. -/
theorem pinHatMinus_zero_comm (y : PinHatMinus 0) :
    SemidirectProduct.inr (-1) * y = y * SemidirectProduct.inr (-1) := by
  have hinv : (involute : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ
      fun _ : Fin 0 => (-1 : ℝ)) →ₐ[ℝ] _) = AlgHom.id ℝ _ :=
    CliffordAlgebra.hom_ext (LinearMap.ext fun v => by
      rw [Subsingleton.elim v 0]; simp only [map_zero])
  have hα : ∀ u : ℤˣ, pinHatAction (QuadraticMap.weightedSumSquares ℝ
      fun _ : Fin 0 => (-1 : ℝ)) u = 1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact map_one _
    · refine MulEquiv.ext fun x => ?_
      rw [pinHatAction_neg_one_eq]
      refine Subtype.ext (Units.ext ?_)
      change involute _ = _
      rw [hinv]
      rfl
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, hα, MulAut.one_apply, map_one, one_mul, mul_one]
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.right_inr]
    exact mul_comm _ _

/-- `µ₄ → µ₂` sends the generator to `-1`. Fails for the trivial homomorphism.
Catalogue: qt-def-extended-pin-group-pin-hat-n-2. -/
theorem muFourToMuTwo_ofAdd_one : muFourToMuTwo (Multiplicative.ofAdd 1) = -1 := by decide

/-- `µ₄ → µ₂` kills `2`, so `T²` acts trivially on `Pin⁺ₙ`. Fails for a lift to `ℤ/4`-values that
does not factor through `ℤ/2`. Catalogue: qt-def-extended-pin-group-pin-hat-n-2. -/
theorem muFourToMuTwo_ofAdd_two : muFourToMuTwo (Multiplicative.ofAdd 2) = 1 := by decide

theorem pinHatAction_negOne (n : ℕ) (u : ℤˣ) :
    pinHatAction _ u (pinPlusNegOne n).1 = (pinPlusNegOne n).1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [map_one, MulAut.one_apply]
  · rw [pinHatAction_neg_one_eq]
    exact Subtype.ext (Units.ext (show involute (-1 : CliffordAlgebra (Qn n)) = -1 by
      rw [map_neg, map_one]))

/-- The generator `(-1, 2)` of the kernel of `µ₄ ⋉ Pin⁺ₙ → Pin-hat⁺ₙ`. -/
abbrev pinHatPlusKernel (n : ℕ) :
    pinPlus n ⋊[(pinHatAction _).comp muFourToMuTwo] Multiplicative (ZMod 4) :=
  ⟨(pinPlusNegOne n).1, Multiplicative.ofAdd 2⟩

theorem pinHatPlusKernel_comm (n : ℕ) (g : pinPlus n ⋊[(pinHatAction _).comp muFourToMuTwo]
    Multiplicative (ZMod 4)) : pinHatPlusKernel n * g = g * pinHatPlusKernel n := by
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, MonoidHom.comp_apply, muFourToMuTwo_ofAdd_two,
      pinHatAction_negOne, map_one, MulAut.one_apply]
    exact negOne_comm n g.left
  · exact mul_comm _ _

theorem pinHatPlusKernel_mul_self (n : ℕ) : pinHatPlusKernel n * pinHatPlusKernel n = 1 := by
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, MonoidHom.comp_apply, pinHatAction_negOne,
      SemidirectProduct.one_left]
    exact Subtype.ext (Units.ext (show (-1 : CliffordAlgebra (Qn n)) * -1 = 1 by
      rw [neg_mul_neg, one_mul]))
  · show Multiplicative.ofAdd (2 : ZMod 4) * Multiplicative.ofAdd 2 = 1
    decide

/-- `T² = (-1)^F` in `Pin-hat⁺ₙ`: the square of the class of `T = (1, 1 ∈ ℤ/4)` is the class
of `(-1, 0)`. Fails for `Pin-hat⁺ₙ = µ₄ ⋉ Pin⁺ₙ / ⟨(1, 2)⟩` (`T² = 1`).
Catalogue: qt-def-extended-pin-group-pin-hat-n-2. -/
theorem pinHatPlus_T_sq (n : ℕ) :
    (QuotientGroup.mk ⟨1, Multiplicative.ofAdd 1⟩ : PinHatPlus n) ^ 2 =
      QuotientGroup.mk ⟨(pinPlusNegOne n).1, 1⟩ := by
  have h : (⟨1, Multiplicative.ofAdd 1⟩ : pinPlus n ⋊[(pinHatAction _).comp muFourToMuTwo]
      Multiplicative (ZMod 4)) ^ 2 = ⟨(pinPlusNegOne n).1, 1⟩ * pinHatPlusKernel n := by
    refine SemidirectProduct.ext ?_ ?_
    · simp only [pow_two, SemidirectProduct.mul_left, MonoidHom.comp_apply, map_one, mul_one,
        muFourToMuTwo_ofAdd_one, MulAut.one_apply]
      exact Subtype.ext (Units.ext (show (1 : CliffordAlgebra (Qn n)) = -1 * -1 by
        rw [neg_mul_neg, one_mul]))
    · simp only [pow_two, SemidirectProduct.mul_right]
      show Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd 1 = 1 * Multiplicative.ofAdd 2
      decide
  have hk : (QuotientGroup.mk (pinHatPlusKernel n) : PinHatPlus n) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure
      (show (pinHatPlusKernel n).left = _ ∧ (pinHatPlusKernel n).right = _ from ⟨rfl, rfl⟩))
  rw [← QuotientGroup.mk_pow, h, QuotientGroup.mk_mul, hk, mul_one]

/-- `(-1)^F` survives in `Pin-hat⁺ₙ`: the class of `(-1, 0)` is `≠ 1`. Fails for a quotient by
`(-1, 0)` itself, or by everything.
Catalogue: qt-def-extended-pin-group-pin-hat-n-2. -/
theorem pinHatPlus_negOne_ne_one (n : ℕ) :
    (QuotientGroup.mk ⟨(pinPlusNegOne n).1, 1⟩ : PinHatPlus n) ≠ 1 :=
  mk_ne_one_of_central (pinHatPlusKernel n) (pinHatPlusKernel_comm n) (pinHatPlusKernel_mul_self n)
    (fun x hx => SemidirectProduct.ext hx.1 hx.2)
    (fun h => neg_one_ne_one_pinPlus n (congrArg SemidirectProduct.left h))
    (fun h => absurd (congrArg SemidirectProduct.right h)
      (show (1 : Multiplicative (ZMod 4)) ≠ Multiplicative.ofAdd 2 by decide))

/-- `Spinₙ ⊂ Pin⁺ₙ ⊂ Pin-hat⁺ₙ`: `Pin⁺ₙ` (hence `Spinₙ`) injects into `Pin-hat⁺ₙ`. Fails
for a quotient meeting `Pin⁺ₙ`, e.g. by `(-1, 0)`.
Catalogue: qt-def-extended-pin-group-pin-hat-n-2. -/
theorem pinPlus_injective_pinHatPlus (n : ℕ) :
    Function.Injective ((QuotientGroup.mk' _ : _ →* PinHatPlus n).comp
      (SemidirectProduct.inl.comp (spinOfPinPlus n).subtype)) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  by_contra hne
  refine mk_ne_one_of_central (pinHatPlusKernel n) (pinHatPlusKernel_comm n)
    (pinHatPlusKernel_mul_self n) (fun x hx => SemidirectProduct.ext hx.1 hx.2)
    (b := SemidirectProduct.inl (z : pinPlus n)) (fun h => hne (Subtype.ext
      (SemidirectProduct.inl_injective (h.trans (map_one _).symm))))
    (fun h => absurd (congrArg SemidirectProduct.right h) (by
      rw [SemidirectProduct.right_inl]
      show (1 : Multiplicative (ZMod 4)) ≠ Multiplicative.ofAdd 2
      decide)) hz

/-- In `(ℤˣ × ℤˣ)/⟨(-1, -1)⟩` (trivial `G`, eq. 2.8) the class of `(-1, 1)` is nontrivial.
Fails for a quotient by `(m, 1)` or by everything. Catalogue:
qt-con-reconstruction-of-the-symmetry-type-hn-n-from-in-k0. -/
theorem fiberQuotient_negOne_one_ne_one :
    (QuotientGroup.mk ⟨((-1 : ℤˣ), (1 : ℤˣ)), rfl⟩ :
      fiberQuotient (1 : ℤˣ →* ℤˣ) (1 : ℤˣ →* ℤˣ) (-1) (-1)) ≠ 1 := by
  intro h
  rw [QuotientGroup.eq_one_iff] at h
  refine absurd (MonoidHom.mem_ker.mp (Subgroup.normalClosure_le_normal (N := (mulMonoidHom.comp
    (MonoidHom.eqLocus ((1 : ℤˣ →* ℤˣ).comp (MonoidHom.fst ℤˣ ℤˣ)) ((1 : ℤˣ →* ℤˣ).comp
      (MonoidHom.snd ℤˣ ℤˣ))).subtype).ker) (fun x hx => ?_) h)) ?_
  · show mulMonoidHom (x : ℤˣ × ℤˣ) = 1
    rw [show (x : ℤˣ × ℤˣ) = (-1, -1) from hx]
    decide
  · show ¬ ((-1 : ℤˣ) * 1 = 1)
    decide

/-- Non-instance: the even `1 ∈ I` does not pair with the odd `e₀ ∈ Pin⁺₁` in `Ĩ = I ×_{O₁} Pin⁺₁`.
Fails if the Pin⁺₁ factor is unconstrained. Catalogue:
qt-con-reconstruction-of-the-symmetry-type-hn-n-from-in-k0. -/
theorem one_gamma_not_mem_pinCover {I : Type*} [Group I] (D : InternalSymmetryData I) :
    ((1 : I), gamma) ∉ D.pinCover := fun h => by
  have h' : D.φ 1 = orthogonalGroup.det 1 (pinPlusCover 1 gamma) := h
  have h2 := congrArg (fun u : unitary ℝ => (u : ℝ)) h'
  change ((D.φ 1 : unitary ℝ) : ℝ) = ((pinPlusCover 1 gamma : Matrix (Fin 1) (Fin 1) ℝ)).det at h2
  rw [map_one, pinPlusCover_gamma, det_unique, neg_apply, one_apply_eq] at h2
  norm_num at h2

/-- An odd `i` (`φ i = -1`) pairs with the odd `e₀ ∈ Pin⁺₁` in `Ĩ`. Fails if the Pin⁺₁
factor is compared with the trivial grading.
Catalogue: qt-con-reconstruction-of-the-symmetry-type-hn-n-from-in-k0. -/
theorem odd_gamma_mem_pinCover {I : Type*} [Group I] (D : InternalSymmetryData I) (i : I)
    (hi : ((D.φ i : unitary ℝ) : ℝ) = -1) : (i, gamma) ∈ D.pinCover := by
  show D.φ i = orthogonalGroup.det 1 (pinPlusCover 1 gamma)
  refine Subtype.ext ?_
  rw [hi]
  show -1 = ((pinPlusCover 1 gamma : Matrix (Fin 1) (Fin 1) ℝ)).det
  rw [pinPlusCover_gamma, det_unique, neg_apply, one_apply_eq]

/-- `(-1, k₀) = 1` in the reconstructed `Hₙ` (eq. 2.11). Fails for a quotient by `(-1, 1)` alone.
Catalogue: qt-con-reconstruction-of-the-symmetry-type-hn-n-from-in-k0. -/
theorem symmetryGroup_negOne_k₀ {I : Type*} [Group I] (D : InternalSymmetryData I) (n : ℕ) :
    (QuotientGroup.mk ⟨((pinPlusNegOne n : pinPlus n), QuotientGroup.mk ⟨(D.k₀, 1),
      show D.φ D.k₀ = orthogonalGroup.det 1 (pinPlusCover 1 1) by rw [D.φ_k₀, map_one, map_one]⟩),
      show orthogonalGroup.det n (pinPlusCover n (pinPlusNegOne n)) = D.φ D.k₀ by
        rw [MonoidHom.mem_ker.mp (pinPlusNegOne n).2, map_one, D.φ_k₀]⟩ : D.symmetryGroup n) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure rfl)

/-- `ρₙ` is induced by `Pin⁺ₙ → Oₙ` on the first factor. Fails for a trivial `ρₙ`.
Catalogue: qt-con-reconstruction-of-the-symmetry-type-hn-n-from-in-k0. -/
theorem symmetryHom_comp_mk {I : Type*} [Group I] (D : InternalSymmetryData I) (n : ℕ) :
    (D.symmetryHom n).comp (QuotientGroup.mk' _) =
      (pinPlusCover n).comp ((MonoidHom.fst _ _).comp (MonoidHom.eqLocus _ _).subtype) :=
  rfl

/-- `J` grades an odd pair `(i, e₀)` by `-1`. Fails for a trivial grading on `J`.
Catalogue: qt-con-reconstruction-of-the-symmetry-type-hn-n-from-in-k0. -/
theorem gradingJ_odd {I : Type*} [Group I] (D : InternalSymmetryData I) (i : I)
    (hi : ((D.φ i : unitary ℝ) : ℝ) = -1) :
    ((D.gradingJ (QuotientGroup.mk ⟨(i, gamma), odd_gamma_mem_pinCover D i hi⟩) : unitary ℝ) :
      ℝ) = -1 :=
  hi

/-- `ρ₁` sends the class of the odd pair `(e₀, [i, e₀])` to `-1 ∈ O₁`. Fails for a trivial `ρₙ`.
Catalogue: qt-con-reconstruction-of-the-symmetry-type-hn-n-from-in-k0. -/
theorem symmetryHom_gamma {I : Type*} [Group I] (D : InternalSymmetryData I) (i : I)
    (hi : ((D.φ i : unitary ℝ) : ℝ) = -1) :
    ((D.symmetryHom 1 (QuotientGroup.mk ⟨(gamma, QuotientGroup.mk ⟨(i, gamma),
      odd_gamma_mem_pinCover D i hi⟩), (odd_gamma_mem_pinCover D i hi).symm⟩) :
        orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) = -1 :=
  pinPlusCover_gamma

/-- `(k₀, 1) ∈ Ĩ`. -/
def k₀Pair {I : Type*} [Group I] (D : InternalSymmetryData I) : D.pinCover :=
  ⟨(D.k₀, 1), show D.φ D.k₀ = orthogonalGroup.det 1 (pinPlusCover 1 1) by
    rw [D.φ_k₀, map_one, map_one]⟩

theorem pinCover_k₀_comm {I : Type*} [Group I] (D : InternalSymmetryData I) (g : D.pinCover) :
    k₀Pair D * g = g * k₀Pair D := by
  apply Subtype.ext
  apply Prod.ext
  · exact (Subgroup.mem_center_iff.mp D.k₀_mem_center _).symm
  · exact (one_mul _).trans (mul_one _).symm

theorem k₀Pair_mul_self {I : Type*} [Group I] (D : InternalSymmetryData I) :
    k₀Pair D * k₀Pair D = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · show D.k₀ * D.k₀ = 1
    rw [← pow_two]; exact D.k₀_sq
  · exact mul_one _

/-- The class of `(k₀, 1)` is nontrivial in `J` when `k₀ ≠ 1`. -/
theorem k₀_class_ne_one {I : Type*} [Group I] (D : InternalSymmetryData I) (hk : D.k₀ ≠ 1) :
    (QuotientGroup.mk (k₀Pair D) : D.pinCover ⧸ Subgroup.normalClosure
        {x : D.pinCover | (x : I × pinPlus 1) = (D.k₀, (pinPlusNegOne 1).1)}) ≠ 1 := by
  have hm : (D.k₀, (pinPlusNegOne 1).1) ∈ D.pinCover := by
    show D.φ D.k₀ = orthogonalGroup.det 1 (pinPlusCover 1 (pinPlusNegOne 1).1)
    rw [D.φ_k₀, MonoidHom.mem_ker.mp (pinPlusNegOne 1).2, map_one]
  refine mk_ne_one_of_central (⟨_, hm⟩ : D.pinCover) ?_ ?_ (fun x hx => Subtype.ext hx) ?_ ?_
  · intro g
    apply Subtype.ext
    apply Prod.ext
    · exact (Subgroup.mem_center_iff.mp D.k₀_mem_center _).symm
    · exact negOne_comm 1 _
  · apply Subtype.ext
    apply Prod.ext
    · show D.k₀ * D.k₀ = 1
      rw [← pow_two]; exact D.k₀_sq
    · show (pinPlusNegOne 1).1 * (pinPlusNegOne 1).1 = 1
      rw [← pow_two]; exact pinOneData.k₀_sq
  · intro h
    exact hk (congrArg (fun x : D.pinCover => (x : I × pinPlus 1).1) h)
  · intro h
    exact neg_one_ne_one_pinPlus 1 (congrArg (fun x : D.pinCover => (x : I × pinPlus 1).2) h).symm

/-- `J = Ĩ/Spin₁`, the domain of `D.gradingJ`. -/
abbrev JQuot {I : Type*} [Group I] (D : InternalSymmetryData I) :=
  D.pinCover ⧸ Subgroup.normalClosure
    {x : D.pinCover | (x : I × pinPlus 1) = (D.k₀, (pinPlusNegOne 1).1)}

/-- `Pin⁺ₙ ×_{±1} J`, the group `D.symmetryGroup n` is a quotient of. -/
abbrev fiberPinJ {I : Type*} [Group I] (D : InternalSymmetryData I) (n : ℕ) :
    Subgroup (pinPlus n × JQuot D) :=
  MonoidHom.eqLocus (((orthogonalGroup.det n).comp (pinPlusCover n)).comp (MonoidHom.fst _ _))
    (D.gradingJ.comp (MonoidHom.snd _ _))

/-- `(-1, j) ∈ Pin⁺ₙ ×_{±1} J` for every even `j ∈ J`. -/
theorem negOne_mem_fiber {I : Type*} [Group I] (D : InternalSymmetryData I) (n : ℕ)
    {j : JQuot D} (hj : D.gradingJ j = 1) :
    ((pinPlusNegOne n : pinPlus n), j) ∈ fiberPinJ D n := by
  change orthogonalGroup.det n (pinPlusCover n (pinPlusNegOne n)) = D.gradingJ j
  rw [MonoidHom.mem_ker.mp (pinPlusNegOne n).2, map_one, hj]

/-- `(-1, 1) ∈ Pin⁺ₙ ×_{±1} J`, the fermion parity `(-1)^F`. -/
def negOneOne {I : Type*} [Group I] (D : InternalSymmetryData I) (n : ℕ) :
    fiberPinJ D n :=
  ⟨((pinPlusNegOne n : pinPlus n), 1), negOne_mem_fiber D n (map_one _)⟩

/-- `(-1, [k₀, 1]) ∈ Pin⁺ₙ ×_{±1} J`, the element the reconstruction divides by. -/
def negOneK₀ {I : Type*} [Group I] (D : InternalSymmetryData I) (n : ℕ) :
    fiberPinJ D n :=
  ⟨((pinPlusNegOne n : pinPlus n), QuotientGroup.mk (k₀Pair D)), negOne_mem_fiber D n D.φ_k₀⟩

/-- The reconstruction does not kill the fermion parity: for `k₀ ≠ 1` the class of
`(-1, 1)` in `Hₙ` is `≠ 1` (in particular for `φ = 1`, eq. 2.8). Fails for a quotient by
`(-1, 1)`, or by `(-1, 1)` and `(-1, k₀)` together.
Catalogue: qt-con-reconstruction-of-the-symmetry-type-hn-n-from-in-k0. -/
theorem symmetryGroup_negOne_one_ne_one {I : Type*} [Group I] (D : InternalSymmetryData I)
    (hk : D.k₀ ≠ 1) (n : ℕ) :
    (QuotientGroup.mk (negOneOne D n) : D.symmetryGroup n) ≠ 1 := by
  refine mk_ne_one_of_central (negOneK₀ D n) ?_ ?_ (fun x hx => Subtype.ext hx) ?_ ?_
  · intro g
    apply Subtype.ext
    apply Prod.ext
    · exact negOne_comm n _
    · change QuotientGroup.mk (k₀Pair D) * (g : pinPlus n × JQuot D).2 =
        (g : pinPlus n × JQuot D).2 * QuotientGroup.mk (k₀Pair D)
      induction (g : pinPlus n × JQuot D).2 using QuotientGroup.induction_on with
      | H y => rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, pinCover_k₀_comm]
  · apply Subtype.ext
    rw [Subgroup.coe_mul, OneMemClass.coe_one]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_mul, Prod.fst_one]
      exact Subtype.ext (Units.ext (show (-1 : CliffordAlgebra (Qn n)) * -1 = 1 by
        rw [neg_mul_neg, one_mul]))
    · rw [Prod.snd_mul, Prod.snd_one]
      change QuotientGroup.mk (k₀Pair D) * QuotientGroup.mk (k₀Pair D) = (1 : JQuot D)
      rw [← QuotientGroup.mk_mul, k₀Pair_mul_self, QuotientGroup.mk_one]
  · intro h
    have h1 := congrArg (fun x : fiberPinJ D n => (x : pinPlus n × JQuot D).1) h
    rw [OneMemClass.coe_one, Prod.fst_one] at h1
    exact neg_one_ne_one_pinPlus n h1
  · intro h
    have h2 := congrArg (fun x : fiberPinJ D n => (x : pinPlus n × JQuot D).2) h
    exact k₀_class_ne_one D hk h2.symm

/-- For the `I = Pin⁺₁` data (`k₀ = -1`), `(-1)^F ≠ 1` in the reconstructed `Hₙ`.
Catalogue: qt-con-reconstruction-of-the-symmetry-type-hn-n-from-in-k0. -/
theorem pinOneData_symmetryGroup_negOne_ne_one (n : ℕ) :
    (QuotientGroup.mk (negOneOne pinOneData n) : pinOneData.symmetryGroup n) ≠ 1 :=
  symmetryGroup_negOne_one_ne_one pinOneData (neg_one_ne_one_pinPlus 1) n

/-- `ρ : P̃ → GLₙℝ` is `(S, x) ↦ S ρₙ(x)`. Fails for `ρₙ(x) S`.
Catalogue: qt-con-noncompact-spin-and-pin-groups-via-bundle-lifting. -/
theorem proj_apply {n : ℕ} (p : NoncompactPinBundle n) :
    NoncompactPinBundle.proj p =
      (p.1 : Matrix (Fin n) (Fin n) ℝ) * (pinPlusCover n p.2 : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

/-- `ρ` lands in `GLₙℝ`. Fails if `Pos_n` is replaced by positive semidefinite matrices.
Catalogue: qt-con-noncompact-spin-and-pin-groups-via-bundle-lifting. -/
theorem isUnit_det_proj {n : ℕ} (p : NoncompactPinBundle n) :
    IsUnit (NoncompactPinBundle.proj p).det := by
  rw [NoncompactPinBundle.proj, det_mul]
  exact p.1.2.det_pos.ne'.isUnit.mul
    (isUnit_det_of_right_inverse ((mem_orthogonalGroup_iff _ _).1 (pinPlusCover n p.2).2))

/-- Only `g = 1` is covered by the identity of `P̃`. Fails if the covering condition is dropped.
Catalogue: qt-con-noncompact-spin-and-pin-groups-via-bundle-lifting. -/
theorem mem_noncompactPinPlus_one_iff (n : ℕ) (g : GL (Fin n) ℝ) :
    (g, 1) ∈ noncompactPinPlus n ↔ g = 1 := by
  refine ⟨fun h => ?_, fun h => by subst h; exact (noncompactPinPlus n).one_mem⟩
  have h2 : NoncompactPinBundle.proj ((⟨1, PosDef.one⟩, 1) : NoncompactPinBundle n) =
      (g : Matrix _ _ ℝ) *
        NoncompactPinBundle.proj ((⟨1, PosDef.one⟩, 1) : NoncompactPinBundle n) :=
    h.2 _
  simp only [NoncompactPinBundle.proj, map_one, OneMemClass.coe_one, Matrix.mul_one] at h2
  exact Units.ext h2.symm

/-- `Spin̄ₙ ⊂ Pin̄⁺ₙ`. Fails for a `Spin̄ₙ` not cut out of `Pin̄⁺ₙ`.
Catalogue: qt-con-noncompact-spin-and-pin-groups-via-bundle-lifting. -/
theorem noncompactSpin_le (n : ℕ) : noncompactSpin n ≤ noncompactPinPlus n := inf_le_left

/-- Non-instance: nothing over `-1 ∈ GL₁ℝ` (`det < 0`) lies in `Spin̄₁`. Fails for
`Spin̄ₙ = Pin̄⁺ₙ` (the lift `(S, x) ↦ (S, e₀ x)` of `-1` is in `Pin̄⁺₁`).
Catalogue: qt-con-noncompact-spin-and-pin-groups-via-bundle-lifting. -/
theorem neg_one_not_mem_noncompactSpin (F : NoncompactPinBundle 1 ≃ₜ NoncompactPinBundle 1) :
    ((-1 : GL (Fin 1) ℝ), F) ∉ noncompactSpin 1 := fun h => by
  have h2 : 0 < ((-1 : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).det := h.2
  rw [Units.val_neg, Units.val_one, det_unique, neg_apply, one_apply_eq] at h2
  norm_num at h2

/-- The deck transformation `(S, x) ↦ (S, -x)` lies in `Pin̄⁺ₙ` over `1`. Fails if the deck
transformation is not `x ↦ -x` on the fibre.
Catalogue: qt-con-noncompact-spin-and-pin-groups-via-bundle-lifting. -/
theorem deck_mem_noncompactPinPlus (n : ℕ) (F : NoncompactPinBundle n ≃ₜ NoncompactPinBundle n)
    (hF : ∀ p, F p = (p.1, (pinPlusNegOne n).1 * p.2)) :
    ((1 : GL (Fin n) ℝ), F) ∈ noncompactPinPlus n := by
  have : F = NoncompactPinBundle.deck n := Homeomorph.ext fun p => hF p
  rw [this]
  exact (noncompactPinPlusNegOne n).2

/-- The deck transformation is not `1`: the kernel of `Pin̄⁺ₙ → GLₙℝ` is nontrivial. Fails for
`-1 = 1` (deck transformation the identity).
Catalogue: qt-con-noncompact-spin-and-pin-groups-via-bundle-lifting. -/
theorem noncompactPinPlusNegOne_ne_one (n : ℕ) : noncompactPinPlusNegOne n ≠ 1 := fun h =>
  neg_one_ne_one_pinPlus n ((mul_one _).symm.trans (congrArg (fun g : noncompactPinPlus n =>
    ((g : GL (Fin n) ℝ × (NoncompactPinBundle n ≃ₜ NoncompactPinBundle n)).2
      (⟨1, PosDef.one⟩, 1)).2) h))

/-- `sign det (-1 ∈ GL₁ℝ) = -1`. Fails for a trivial grading.
Catalogue: qt-con-noncompact-spin-and-pin-groups-via-bundle-lifting. -/
theorem detSign_neg_one : ((GeneralLinearGroup.detSign 1 (-1) : unitary ℝ) : ℝ) = -1 := by
  change ((-1 : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).det /
    |((-1 : GL (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ).det| = -1
  rw [Units.val_neg, Units.val_one, det_unique, neg_apply, one_apply_eq]
  norm_num

/-- `(-1, k₀) = 1` in the noncompact `H̄ₙ` (C.7). Fails for a quotient by `(-1, 1)` alone.
Catalogue: qt-con-noncompact-spin-and-pin-groups-via-bundle-lifting. -/
theorem noncompactSymmetryGroup_negOne_k₀ {I : Type*} [Group I] (D : InternalSymmetryData I)
    (n : ℕ) :
    (QuotientGroup.mk ⟨(noncompactPinPlusNegOne n, QuotientGroup.mk ⟨(D.k₀, 1),
      show D.φ D.k₀ = orthogonalGroup.det 1 (pinPlusCover 1 1) by rw [D.φ_k₀, map_one, map_one]⟩),
      show GeneralLinearGroup.detSign n 1 = D.φ D.k₀ by rw [map_one, D.φ_k₀]⟩ :
        D.noncompactSymmetryGroup n) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure rfl)

/-- `Pin̄⁺ₙ ×_{±1} J`, the group `D.noncompactSymmetryGroup n` is a quotient of. -/
abbrev noncompactFiber {I : Type*} [Group I] (D : InternalSymmetryData I) (n : ℕ) :
    Subgroup (noncompactPinPlus n × JQuot D) :=
  MonoidHom.eqLocus (((GeneralLinearGroup.detSign n).comp
      ((MonoidHom.fst _ _).comp (noncompactPinPlus n).subtype)).comp (MonoidHom.fst _ _))
    (D.gradingJ.comp (MonoidHom.snd _ _))

/-- `ρ̄ₙ` sends the class of `((g, F), j)` to `g`. Fails for a trivial `ρ̄ₙ`.
Catalogue: qt-con-noncompact-spin-and-pin-groups-via-bundle-lifting. -/
theorem noncompactSymmetryHom_mk {I : Type*} [Group I] (D : InternalSymmetryData I) (n : ℕ)
    (x : noncompactFiber D n) :
    D.noncompactSymmetryHom n (QuotientGroup.mk x) = (x : noncompactPinPlus n × JQuot D).1.1.1 :=
  rfl

/-- The deck transformation is central in `Pin̄⁺ₙ`: every `F` is `Pin⁺ₙ`-equivariant. -/
theorem noncompactPinPlusNegOne_comm (n : ℕ) (g : noncompactPinPlus n) :
    noncompactPinPlusNegOne n * g = g * noncompactPinPlusNegOne n := by
  apply Subtype.ext
  refine Prod.ext (show 1 * g.1.1 = g.1.1 * 1 by rw [one_mul, mul_one])
    (Homeomorph.ext fun p => ?_)
  change ((g.1.2 p).1, (pinPlusNegOne n).1 * (g.1.2 p).2) =
    g.1.2 (p.1, (pinPlusNegOne n).1 * p.2)
  rw [negOne_comm, negOne_comm, g.2.1 p]

/-- The deck transformation squares to `1` in `Pin̄⁺ₙ`. -/
theorem noncompactPinPlusNegOne_mul_self (n : ℕ) :
    noncompactPinPlusNegOne n * noncompactPinPlusNegOne n = 1 := by
  refine Subtype.ext (Prod.ext (mul_one _) (Homeomorph.ext fun p => ?_))
  change (p.1, (pinPlusNegOne n).1 * ((pinPlusNegOne n).1 * p.2)) = p
  rw [← mul_assoc, show (pinPlusNegOne n).1 * (pinPlusNegOne n).1 = 1 from
    Subtype.ext (Units.ext (show (-1 : CliffordAlgebra (Qn n)) * -1 = 1 by
      rw [neg_mul_neg, one_mul])), one_mul]

/-- `(-1, 1) ∈ Pin̄⁺ₙ ×_{±1} J`: the deck transformation with the trivial `j`. -/
def deckOne {I : Type*} [Group I] (D : InternalSymmetryData I) (n : ℕ) : noncompactFiber D n :=
  ⟨(noncompactPinPlusNegOne n, 1), show GeneralLinearGroup.detSign n 1 = D.gradingJ 1 by
    rw [map_one, map_one]⟩

/-- `(-1, [k₀, 1]) ∈ Pin̄⁺ₙ ×_{±1} J`, the element `H̄ₙ` divides by. -/
def deckK₀ {I : Type*} [Group I] (D : InternalSymmetryData I) (n : ℕ) : noncompactFiber D n :=
  ⟨(noncompactPinPlusNegOne n, QuotientGroup.mk (k₀Pair D)),
    show GeneralLinearGroup.detSign n 1 = D.φ D.k₀ by rw [map_one, D.φ_k₀]⟩

/-- The class of the deck transformation `(-1, 1)` lies over `1 ∈ GLₙℝ`, yet for `k₀ ≠ 1`
it is `≠ 1` in `H̄ₙ`: `ρ̄ₙ` has a nontrivial kernel (C.7). Fails for a `ρ̄ₙ` not killing the
generator, or for an `H̄ₙ` that also divides by `(-1, 1)`.
Catalogue: qt-con-noncompact-spin-and-pin-groups-via-bundle-lifting. -/
theorem noncompactSymmetryHom_deckOne {I : Type*} [Group I] (D : InternalSymmetryData I)
    (hk : D.k₀ ≠ 1) (n : ℕ) :
    D.noncompactSymmetryHom n (QuotientGroup.mk (deckOne D n)) = 1 ∧
      (QuotientGroup.mk (deckOne D n) : D.noncompactSymmetryGroup n) ≠ 1 := by
  refine ⟨rfl, mk_ne_one_of_central (deckK₀ D n) ?_ ?_ (fun x hx => Subtype.ext hx) ?_ ?_⟩
  · intro g
    apply Subtype.ext
    apply Prod.ext
    · exact noncompactPinPlusNegOne_comm n _
    · change QuotientGroup.mk (k₀Pair D) * (g : noncompactPinPlus n × JQuot D).2 =
        (g : noncompactPinPlus n × JQuot D).2 * QuotientGroup.mk (k₀Pair D)
      induction (g : noncompactPinPlus n × JQuot D).2 using QuotientGroup.induction_on with
      | H y => rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, pinCover_k₀_comm]
  · apply Subtype.ext
    refine Prod.ext (noncompactPinPlusNegOne_mul_self n) ?_
    change QuotientGroup.mk (k₀Pair D) * QuotientGroup.mk (k₀Pair D) = (1 : JQuot D)
    rw [← QuotientGroup.mk_mul, k₀Pair_mul_self, QuotientGroup.mk_one]
  · intro h
    have h1 : noncompactPinPlusNegOne n = 1 :=
      congrArg (fun x : noncompactFiber D n => (x : noncompactPinPlus n × JQuot D).1) h
    exact noncompactPinPlusNegOne_ne_one n h1
  · intro h
    have h2 : (1 : JQuot D) = QuotientGroup.mk (k₀Pair D) :=
      congrArg (fun x : noncompactFiber D n => (x : noncompactPinPlus n × JQuot D).2) h
    exact k₀_class_ne_one D hk h2.symm

theorem neg_one_ne_one_lorentz (n : ℕ) :
    (-1 : CliffordAlgebra (Lorentz.complexMinkowskiForm n)) ≠ 1 := fun h => by
  let : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  have h2 : algebraMap ℂ (CliffordAlgebra (Lorentz.complexMinkowskiForm n)) (-1) =
      algebraMap ℂ _ 1 := by rw [map_neg, map_one]; exact h
  have h3 := (algebraMap ℂ (CliffordAlgebra (Lorentz.complexMinkowskiForm n))).injective h2
  norm_num at h3

/-- Non-instance: `(1, j)` with `j` odd is not in `H̃ = P ×_{±1} J`. Fails if `H̃ = P × J`.
Catalogue: qt-con-alpha-and-beta-extensions-of-a-lorentz-signature-symmetry-gr. -/
theorem one_odd_not_mem_parityFiberProduct {n : ℕ}
    (P : Subgroup (CliffordAlgebra (Lorentz.complexMinkowskiForm n))ˣ) {J : Type*} [Group J]
    (φ : J →* unitary ℝ) (j : J) (hj : ((φ j : unitary ℝ) : ℝ) = -1) :
    ((1 : P), j) ∉ Lorentz.parityFiberProduct P φ := fun h => by
  have h' : involute (1 : CliffordAlgebra (Lorentz.complexMinkowskiForm n)) =
      algebraMap ℝ _ (φ j : ℝ) * 1 := h
  rw [hj, map_one, map_neg, map_one, neg_one_mul] at h'
  exact neg_one_ne_one_lorentz n h'.symm

/-- An odd `x` pairs with an odd `j` in `H̃`. Fails if `H̃` keeps only even `x`.
Catalogue: qt-con-alpha-and-beta-extensions-of-a-lorentz-signature-symmetry-gr. -/
theorem odd_mem_parityFiberProduct {n : ℕ}
    (P : Subgroup (CliffordAlgebra (Lorentz.complexMinkowskiForm n))ˣ) {J : Type*} [Group J]
    (φ : J →* unitary ℝ) (x : P) (j : J)
    (hx : involute ((x : (CliffordAlgebra (Lorentz.complexMinkowskiForm n))ˣ) :
      CliffordAlgebra (Lorentz.complexMinkowskiForm n)) = -x.1.1)
    (hj : ((φ j : unitary ℝ) : ℝ) = -1) : (x, j) ∈ Lorentz.parityFiberProduct P φ := by
  show involute _ = algebraMap ℝ _ (φ j : ℝ) * _
  rw [hx, hj, map_neg, map_one, neg_one_mul]

theorem negOne_mem_signedPinGroup (n : ℕ) :
    (-1 : (CliffordAlgebra (Lorentz.complexMinkowskiForm (n + 1)))ˣ) ∈
      signedPinGroup (Lorentz.complexMinkowskiForm (n + 1)) 1 := by
  set Q := Lorentz.complexMinkowskiForm (n + 1)
  set e : Fin (n + 1) → ℂ := Pi.single 0 1
  have he : Q e = 1 := by
    simp [Q, e, Lorentz.complexMinkowskiForm, QuadraticMap.weightedSumSquares_apply,
      Pi.single_apply]
  have hsq : ∀ v, Q v = 1 → ι Q v * ι Q v = 1 := fun v hv => by rw [ι_sq_scalar, hv, map_one]
  have hn : Q (-e) = 1 := by rw [QuadraticMap.map_neg, he]
  let u₁ : (CliffordAlgebra Q)ˣ := ⟨ι Q e, ι Q e, hsq e he, hsq e he⟩
  let u₂ : (CliffordAlgebra Q)ˣ := ⟨ι Q (-e), ι Q (-e), hsq _ hn, hsq _ hn⟩
  have : (-1 : (CliffordAlgebra Q)ˣ) = u₁ * u₂ := Units.ext (by
    show -1 = ι Q e * ι Q (-e)
    rw [map_neg, mul_neg, hsq e he])
  rw [this]
  exact mul_mem (Subgroup.subset_closure ⟨e, he, rfl⟩) (Subgroup.subset_closure ⟨-e, hn, rfl⟩)

theorem negOne_mem_twistedStabilizer (n : ℕ)
    (S : Set (CliffordAlgebra (Lorentz.complexMinkowskiForm n))) :
    (-1 : (CliffordAlgebra (Lorentz.complexMinkowskiForm n))ˣ) ∈
      twistedStabilizer (AlgHom.id ℂ _) S := by
  change (fun a => AlgHom.id ℂ _ (-1 : CliffordAlgebra _) * a * star (-1 : CliffordAlgebra _)) ''
    S = S
  simp only [AlgHom.id_apply, star_neg, star_one, neg_mul, one_mul, mul_neg, mul_one, neg_neg,
    Set.image_id']

theorem negOne_mem_alpha (n : ℕ) : (-1 : (CliffordAlgebra (Lorentz.complexMinkowskiForm (n + 1)))ˣ)
    ∈ Lorentz.pinCoverAlphaPlus (n + 1) :=
  ⟨negOne_mem_signedPinGroup n, negOne_mem_twistedStabilizer _ _⟩

theorem negOne_mem_beta (n : ℕ) : (-1 : (CliffordAlgebra (Lorentz.complexMinkowskiForm (n + 1)))ˣ)
    ∈ Lorentz.pinCoverBetaPlus (n + 1) :=
  ⟨Subgroup.mem_sup_left (negOne_mem_signedPinGroup n), negOne_mem_twistedStabilizer _ _⟩

theorem negOne_mem_parityFiberProduct {n : ℕ}
    (P : Subgroup (CliffordAlgebra (Lorentz.complexMinkowskiForm n))ˣ) (hP : -1 ∈ P)
    {J : Type*} [Group J] (φ : J →* unitary ℝ) (j : J) (hj : φ j = 1) :
    ((⟨-1, hP⟩ : P), j) ∈ Lorentz.parityFiberProduct P φ := by
  show involute (((-1 : (CliffordAlgebra (Lorentz.complexMinkowskiForm n))ˣ)) :
      CliffordAlgebra (Lorentz.complexMinkowskiForm n)) =
    algebraMap ℝ _ (φ j : ℝ) * (((-1 : (CliffordAlgebra (Lorentz.complexMinkowskiForm n))ˣ)) :
      CliffordAlgebra (Lorentz.complexMinkowskiForm n))
  rw [hj, OneMemClass.coe_one, map_one, one_mul, Units.val_neg, Units.val_one, map_neg, map_one]

/-- In `H̃/⟨(-1, k₀)⟩` over any `P ∋ -1`, the class of `(-1, 1)` is `≠ 1` when `k₀ ≠ 1`. -/
theorem symmetryExtension_negOne_one_ne_one {n : ℕ}
    (P : Subgroup (CliffordAlgebra (Lorentz.complexMinkowskiForm n))ˣ) (hP : -1 ∈ P)
    {J : Type*} [Group J] (D : InternalSymmetryData J) (hk : D.k₀ ≠ 1) :
    (QuotientGroup.mk ⟨(⟨-1, hP⟩, 1), negOne_mem_parityFiberProduct P hP D.φ 1 (map_one _)⟩ :
      Lorentz.symmetryExtension P D) ≠ 1 :=
  mk_ne_one_of_central ⟨(⟨-1, hP⟩, D.k₀), negOne_mem_parityFiberProduct P hP D.φ D.k₀ D.φ_k₀⟩
    (fun g => Subtype.ext (Prod.ext (Subtype.ext (Units.ext (by
      change (-1 : CliffordAlgebra (Lorentz.complexMinkowskiForm n)) *
          ((((g : P × J).1 : P) : (CliffordAlgebra (Lorentz.complexMinkowskiForm n))ˣ) :
            CliffordAlgebra (Lorentz.complexMinkowskiForm n)) =
        ((((g : P × J).1 : P) : (CliffordAlgebra (Lorentz.complexMinkowskiForm n))ˣ) :
            CliffordAlgebra (Lorentz.complexMinkowskiForm n)) * -1
      rw [neg_one_mul, mul_neg_one])))
      ((Subgroup.mem_center_iff.mp D.k₀_mem_center _).symm)))
    (Subtype.ext (Prod.ext (Subtype.ext (Units.ext
      (show (-1 : CliffordAlgebra (Lorentz.complexMinkowskiForm n)) * -1 = 1 by
        rw [neg_mul_neg, one_mul])))
      (show D.k₀ * D.k₀ = 1 by rw [← pow_two]; exact D.k₀_sq)))
    (fun x hx => Subtype.ext (Prod.ext (Subtype.ext hx.1) hx.2))
    (fun h => neg_one_ne_one_lorentz n (congrArg (fun x =>
      ((((Subtype.val x).1 : P) : (CliffordAlgebra (Lorentz.complexMinkowskiForm n))ˣ) :
        CliffordAlgebra (Lorentz.complexMinkowskiForm n))) h))
    (fun h => hk (congrArg (fun x => (Subtype.val x).2) h).symm)

/-- `(-1, k₀) = 1` in the α-extension (A.17). Fails for a quotient by `(-1, 1)`, or for an
α-extension not over `Õ^α`.
Catalogue: qt-con-alpha-and-beta-extensions-of-a-lorentz-signature-symmetry-gr. -/
theorem alphaExtension_negOne_k₀ (n : ℕ) {J : Type*} [Group J] (D : InternalSymmetryData J) :
    (QuotientGroup.mk ⟨(⟨-1, negOne_mem_alpha n⟩, D.k₀),
      negOne_mem_parityFiberProduct _ _ D.φ D.k₀ D.φ_k₀⟩ : Lorentz.alphaExtension (n + 1) D) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨rfl, rfl⟩)

/-- The `{±1}` of the α-extension is not collapsed: for `k₀ ≠ 1` the class of `(-1, 1)` is `≠ 1`.
Fails for a quotient by `(-1, 1)`, or for an α-extension not over `Õ^α`.
Catalogue: qt-con-alpha-and-beta-extensions-of-a-lorentz-signature-symmetry-gr. -/
theorem alphaExtension_negOne_one_ne_one (n : ℕ) {J : Type*} [Group J]
    (D : InternalSymmetryData J) (hk : D.k₀ ≠ 1) :
    (QuotientGroup.mk ⟨(⟨-1, negOne_mem_alpha n⟩, 1),
      negOne_mem_parityFiberProduct _ _ D.φ 1 (map_one _)⟩ :
        Lorentz.alphaExtension (n + 1) D) ≠ 1 :=
  symmetryExtension_negOne_one_ne_one _ _ D hk

/-- `(-1, k₀) = 1` in the β-extension (A.17). Fails for a quotient by `(-1, 1)`, or for a
β-extension not over `Õ^β`.
Catalogue: qt-con-alpha-and-beta-extensions-of-a-lorentz-signature-symmetry-gr. -/
theorem betaExtension_negOne_k₀ (n : ℕ) {J : Type*} [Group J] (D : InternalSymmetryData J) :
    (QuotientGroup.mk ⟨(⟨-1, negOne_mem_beta n⟩, D.k₀),
      negOne_mem_parityFiberProduct _ _ D.φ D.k₀ D.φ_k₀⟩ : Lorentz.betaExtension (n + 1) D) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨rfl, rfl⟩)

/-- The `{±1}` of the β-extension is not collapsed: for `k₀ ≠ 1` the class of `(-1, 1)` is `≠ 1`.
Fails for a quotient by `(-1, 1)`, or for a β-extension not over `Õ^β`.
Catalogue: qt-con-alpha-and-beta-extensions-of-a-lorentz-signature-symmetry-gr. -/
theorem betaExtension_negOne_one_ne_one (n : ℕ) {J : Type*} [Group J]
    (D : InternalSymmetryData J) (hk : D.k₀ ≠ 1) :
    (QuotientGroup.mk ⟨(⟨-1, negOne_mem_beta n⟩, 1),
      negOne_mem_parityFiberProduct _ _ D.φ 1 (map_one _)⟩ :
        Lorentz.betaExtension (n + 1) D) ≠ 1 :=
  symmetryExtension_negOne_one_ne_one _ _ D hk

end SymmetryType.PinSanity
