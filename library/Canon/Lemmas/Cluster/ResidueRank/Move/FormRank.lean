/-
Ranks of matrices over an algebra read through a functional, and their minors.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Ranks of forms of minors

A matrix `Q` over a finite-dimensional algebra `A` with a functional `l` gives the form
`(u, v) ↦ l (u Q v)` over the field. Its rank only drops under `Q ↦ C Q D`; this applies to the
matrices of all minors of a given size, and a further diagonal entry one multiplies the
generating series of their ranks by `1 + X`.

## Main results

* `Cluster.ResidueRank.formRank_le`: monotonicity.
* `Cluster.ResidueRank.minorSeries_padOne`: a further one on the diagonal.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace Cluster.ResidueRank

/-- The matrix `M` is obtained from `M'` by multiplying on both sides. -/
def IsPullback {A : Type*} [CommRing A] {I J I' J' : Type*} [Fintype I'] [Fintype J']
    (M : Matrix I J A) (M' : Matrix I' J' A) : Prop :=
  ∃ (C : Matrix I I' A) (D : Matrix J' J A), M = C * M' * D

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] [FiniteDimensional K A]
  (l : A →ₗ[K] K)

/-- The pairing `(w, v) ↦ l (∑ w y v y)`. -/
def dotForm (Y : Type*) [Fintype Y] : (Y → A) →ₗ[K] Module.Dual K (Y → A) :=
  LinearMap.mk₂ K (fun w v => l (w ⬝ᵥ v)) (fun w w' v => by simp [add_dotProduct])
    (fun c w v => by simp [smul_dotProduct]) (fun w v v' => by simp [dotProduct_add])
    (fun c w v => by simp [dotProduct_smul])

/-- The form of a matrix. -/
def formMap {X Y : Type*} [Fintype X] [Fintype Y] (Q : Matrix X Y A) :
    (X → A) →ₗ[K] Module.Dual K (Y → A) :=
  dotForm l Y ∘ₗ (Q.vecMulLinear.restrictScalars K)

omit [FiniteDimensional K A] in
/-- The value of the form of a matrix. -/
theorem formMap_apply {X Y : Type*} [Fintype X] [Fintype Y] (Q : Matrix X Y A) (u : X → A)
    (v : Y → A) : formMap l Q u v = l (u ᵥ* Q ⬝ᵥ v) :=
  rfl

/-- The rank of the form of a matrix. -/
def formRank {X Y : Type*} [Fintype X] [Fintype Y] (Q : Matrix X Y A) : ℕ :=
  Module.finrank K (LinearMap.range (formMap l Q))

/-- The rank does not grow under multiplication on both sides. -/
theorem formRank_le {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    {Q : Matrix X Y A} {Q' : Matrix X' Y' A} (h : IsPullback Q Q') :
    formRank l Q ≤ formRank l Q' := by
  obtain ⟨C, D, rfl⟩ := h
  have h : formMap l (C * Q' * D) =
      (D.mulVecLin.restrictScalars K).dualMap ∘ₗ formMap l Q' ∘ₗ
        C.vecMulLinear.restrictScalars K :=
    LinearMap.ext fun u => LinearMap.ext fun v => by
      simp [formMap_apply, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]
  rw [formRank, formRank, h, LinearMap.range_comp]
  exact (Submodule.finrank_map_le _ _).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

/-- The rank of a block-diagonal matrix is the sum. -/
theorem formRank_fromBlocks {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X']
    [Fintype Y'] (Q : Matrix X Y A) (Q' : Matrix X' Y' A) :
    formRank l (fromBlocks Q 0 0 Q') = formRank l Q + formRank l Q' := by
  set e := LinearEquiv.sumArrowLequivProdArrow Y Y' K A
  set e' := LinearEquiv.sumArrowLequivProdArrow X X' K A
  have h : formMap l (fromBlocks Q 0 0 Q') = (e.dualMap.toLinearMap ∘ₗ
      (Module.dualProdDualEquivDual K (Y → A) (Y' → A)).toLinearMap) ∘ₗ
        (formMap l Q).prodMap (formMap l Q') ∘ₗ e'.toLinearMap := by
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    simp [formMap_apply, e, e', vecMul_fromBlocks, dotProduct, Fintype.sum_sum_type,
      Module.dualProdDualEquivDual, Function.comp_def]
    rfl
  have hi : Function.Injective (e.dualMap.toLinearMap ∘ₗ
      (Module.dualProdDualEquivDual K (Y → A) (Y' → A)).toLinearMap) :=
    e.dualMap.injective.comp (LinearEquiv.injective _)
  rw [formRank, h, LinearMap.range_comp,
    ← (Submodule.equivMapOfInjective _ hi _).finrank_eq,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range e'), LinearMap.range_prodMap,
    formRank, formRank]
  set p := LinearMap.range (formMap l Q)
  set q := LinearMap.range (formMap l Q')
  have : Module.Free K p := Module.Free.of_basis (Module.Basis.ofVectorSpace K p)
  have : Module.Free K q := Module.Free.of_basis (Module.Basis.ofVectorSpace K q)
  have hpq : p.prod q = LinearMap.range (p.subtype.prodMap q.subtype) := by
    rw [LinearMap.range_prodMap, Submodule.range_subtype, Submodule.range_subtype]
  rw [hpq, LinearMap.finrank_range_of_inj (p.injective_subtype.prodMap q.injective_subtype),
    Module.finrank_prod]

section Pullback

variable {I J I' J' I'' J'' : Type*}

/-- Pullbacks compose. -/
theorem IsPullback.trans [Fintype I'] [Fintype J'] [Fintype I''] [Fintype J'']
    {M : Matrix I J A} {M' : Matrix I' J' A} {M'' : Matrix I'' J'' A} (h : IsPullback M M')
    (h' : IsPullback M' M'') : IsPullback M M'' := by
  obtain ⟨C, D, rfl⟩ := h
  obtain ⟨C', D', rfl⟩ := h'
  exact ⟨C * C', D' * D, by simp [Matrix.mul_assoc]⟩

/-- A submatrix is a pullback. -/
theorem isPullback_submatrix [Fintype I'] [Fintype J'] [DecidableEq I'] [DecidableEq J']
    (M : Matrix I' J' A) (f : I → I') (g : J → J') : IsPullback (M.submatrix f g) M :=
  ⟨(1 : Matrix I' I' A).submatrix f id, (1 : Matrix J' J' A).submatrix id g, by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]⟩

/-- The transpose of a pullback. -/
theorem IsPullback.transpose [Fintype I'] [Fintype J'] {M : Matrix I J A}
    {M' : Matrix I' J' A} (h : IsPullback M M') : IsPullback Mᵀ M'ᵀ := by
  obtain ⟨C, D, rfl⟩ := h
  exact ⟨Dᵀ, Cᵀ, by simp [Matrix.mul_assoc]⟩

/-- Kronecker products of pullbacks. -/
theorem IsPullback.kronecker_left {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] [Fintype I'] [Fintype J'] (F : Matrix X Y A) {M : Matrix I J A}
    {M' : Matrix I' J' A} (h : IsPullback M M') : IsPullback (F ⊗ₖ M) (F ⊗ₖ M') := by
  obtain ⟨C, D, rfl⟩ := h
  exact ⟨(1 : Matrix X X A) ⊗ₖ C, (1 : Matrix Y Y A) ⊗ₖ D, by
    simp [← mul_kronecker_mul]⟩

/-- A matrix whose rows are multiples of some of them is a pullback of those. -/
theorem isPullback_of_rows [Fintype I'] [Fintype J] [DecidableEq I'] [DecidableEq J]
    {M : Matrix I J A} (f : I' → I) (h : ∀ i, ∃ (c : A) (i' : I'), M i = c • M (f i')) :
    IsPullback M (M.submatrix f id) := by
  choose c i' hc using h
  refine ⟨Matrix.of fun i => Pi.single (i' i) (c i), 1, ?_⟩
  ext i j
  simp [Matrix.mul_apply, Pi.single_apply, Matrix.one_apply, hc i]

end Pullback

section Minors

variable {I J I' J' : Type*}

/-- The matrix of all minors of size `k`, rows and columns indexed by tuples. -/
def minorMatrix (k : ℕ) (M : Matrix I J A) : Matrix (Fin k → I) (Fin k → J) A :=
  Matrix.of fun f g => (M.submatrix f g).det

/-- The minors of the transpose. -/
theorem minorMatrix_transpose (k : ℕ) (M : Matrix I J A) :
    minorMatrix k Mᵀ = (minorMatrix k M)ᵀ :=
  Matrix.ext fun f g => by
    rw [Matrix.transpose_apply, minorMatrix, minorMatrix, Matrix.of_apply, Matrix.of_apply,
      ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_transpose]

/-- Minors of a product, by multilinearity in the rows. -/
theorem minorMatrix_mul [Fintype I'] [DecidableEq I'] (k : ℕ) (C : Matrix I I' A)
    (M : Matrix I' J A) :
    minorMatrix k (C * M) =
      (Matrix.of fun f h => ∏ b, C (f b) (h b) : Matrix (Fin k → I) (Fin k → I') A) *
        minorMatrix k M := by
  ext f g
  rw [Matrix.mul_apply, minorMatrix, Matrix.of_apply]
  have hrow : (C * M).submatrix f g =
      fun b => ∑ i, C (f b) i • fun c => M i (g c) := by
    funext b c
    simp [Matrix.mul_apply]
  change Matrix.detRowAlternating _ = _
  rw [hrow, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [MultilinearMap.map_smul_univ]
  rfl

/-- Minors of a pullback form a pullback. -/
theorem IsPullback.minorMatrix [Fintype I'] [Fintype J'] (k : ℕ) {M : Matrix I J A}
    {M' : Matrix I' J' A} (h : IsPullback M M') :
    IsPullback (minorMatrix k M) (minorMatrix k M') := by
  classical
  obtain ⟨C, D, rfl⟩ := h
  refine ⟨Matrix.of fun f h => ∏ b, C (f b) (h b),
    (Matrix.of fun g h => ∏ b, Dᵀ (g b) (h b))ᵀ, ?_⟩
  rw [Matrix.mul_assoc C M' D, minorMatrix_mul, Matrix.mul_assoc,
    ← Matrix.transpose_transpose (M' * D), minorMatrix_transpose, Matrix.transpose_mul,
    minorMatrix_mul, Matrix.transpose_mul, minorMatrix_transpose, Matrix.transpose_transpose]

/-- A matrix with a further one on the diagonal. -/
def padOne (M : Matrix I J A) : Matrix (I ⊕ Unit) (J ⊕ Unit) A :=
  fromBlocks M 0 0 1

/-- The tuples of `I ⊕ Unit` without the new index, and those with it in front. -/
def padTuple {k : ℕ} : (Fin (k + 1) → I) ⊕ (Fin k → I) → Fin (k + 1) → I ⊕ Unit :=
  Sum.elim (fun f => Sum.inl ∘ f) fun f => Fin.cons (Sum.inr ()) (Sum.inl ∘ f)

/-- The minors of a padded matrix at the chosen tuples. -/
theorem minorMatrix_padOne_submatrix {k : ℕ} (M : Matrix I J A) :
    (minorMatrix (k + 1) (padOne M)).submatrix padTuple padTuple =
      fromBlocks (minorMatrix (k + 1) M) 0 0 (minorMatrix k M) := by
  ext (f | f) (g | g)
  · simp only [Matrix.submatrix_apply, fromBlocks_apply₁₁, minorMatrix, Matrix.of_apply]
    rfl
  · simp only [Matrix.submatrix_apply, fromBlocks_apply₁₂, Matrix.zero_apply, minorMatrix,
      Matrix.of_apply]
    exact Matrix.det_eq_zero_of_column_eq_zero 0 fun b => by simp [padTuple, padOne]
  · simp only [Matrix.submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply, minorMatrix,
      Matrix.of_apply]
    exact Matrix.det_eq_zero_of_row_eq_zero 0 fun b => by simp [padTuple, padOne]
  · simp only [Matrix.submatrix_apply, fromBlocks_apply₂₂, minorMatrix, Matrix.of_apply]
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
    · simp only [Matrix.submatrix_submatrix, padTuple, padOne, Sum.elim_inr,
        Matrix.submatrix_apply, Fin.cons_zero, fromBlocks_apply₂₂, Matrix.one_apply_eq,
        Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      rfl
    · intro b _ hb
      obtain ⟨c, rfl⟩ := Fin.exists_succ_eq.2 hb
      simp [padTuple, padOne]
    · simp

/-- Every tuple of `I ⊕ Unit` gives a row that is a multiple of a chosen one. -/
theorem exists_row_minorMatrix_padOne {k : ℕ} (M : Matrix I J A) (f : Fin (k + 1) → I ⊕ Unit) :
    (∃ (c : A) (f' : (Fin (k + 1) → I) ⊕ (Fin k → I)), minorMatrix (k + 1) (padOne M) f =
      c • minorMatrix (k + 1) (padOne M) (padTuple f')) ∨
      minorMatrix (k + 1) (padOne M) f = 0 := by
  by_cases h : ∀ b, ∃ i, f b = Sum.inl i
  · choose f' hf' using h
    exact Or.inl ⟨1, Sum.inl f', by rw [one_smul, padTuple, funext hf']; rfl⟩
  push Not at h
  obtain ⟨p, hp⟩ := h
  replace hp : f p = Sum.inr () := by
    rcases e : f p with i | _
    · exact absurd e (hp i)
    · rfl
  by_cases h2 : ∀ b, b ≠ p → ∃ i, f b = Sum.inl i
  · set e := Equiv.swap 0 p
    have h3 : ∀ c : Fin k, ∃ i, f (e c.succ) = Sum.inl i := fun c => h2 _ fun he =>
      Fin.succ_ne_zero c (e.injective (he.trans (Equiv.swap_apply_left 0 p).symm))
    choose f' hf' using h3
    refine Or.inl ⟨(Equiv.Perm.sign e : A), Sum.inr f', funext fun g => ?_⟩
    have hfe : f ∘ e = padTuple (Sum.inr f') := by
      funext b
      refine Fin.cases ?_ (fun c => ?_) b
      · simp [padTuple, e, hp]
      · simp [padTuple, hf' c]
    rw [Pi.smul_apply, ← hfe, minorMatrix, Matrix.of_apply, Matrix.of_apply, smul_eq_mul]
    change _ = _ * ((padOne M).submatrix (f ∘ e) g).det
    rw [show (padOne M).submatrix (f ∘ e) g = ((padOne M).submatrix f g).submatrix e id from rfl,
      Matrix.det_permute, ← mul_assoc, ← Int.cast_mul,
      ← Units.val_mul, Int.units_mul_self]
    simp
  · push Not at h2
    obtain ⟨b, hb, hb'⟩ := h2
    refine Or.inr (funext fun g => Matrix.det_zero_of_row_eq hb (funext fun c => ?_))
    rcases e : f b with i | _
    · exact absurd e (hb' i)
    · simp [e, hp]

variable [Fintype I] [Fintype J] {X Y : Type*} [Fintype X] [Fintype Y]

/-- The generating series of the ranks of minors, tensored with a fixed matrix. -/
def minorSeries (F : Matrix X Y A) (M : Matrix I J A) : PowerSeries ℕ :=
  PowerSeries.mk fun k => formRank l (F ⊗ₖ minorMatrix k M)

/-- Pullbacks both ways leave the series. -/
theorem minorSeries_eq [Fintype I'] [Fintype J'] (F : Matrix X Y A) {M : Matrix I J A}
    {M' : Matrix I' J' A} (h : IsPullback M M') (h' : IsPullback M' M) :
    minorSeries l F M = minorSeries l F M' := by
  classical
  ext k
  simp only [minorSeries, PowerSeries.coeff_mk]
  exact (formRank_le l ((h.minorMatrix k).kronecker_left F)).antisymm
    (formRank_le l ((h'.minorMatrix k).kronecker_left F))

/-- A further one on the diagonal. -/
theorem minorSeries_padOne (F : Matrix X Y A) (M : Matrix I J A) :
    minorSeries l F (padOne M) = (1 + PowerSeries.X) * minorSeries l F M := by
  classical
  ext k
  cases k with
  | zero =>
    simp only [minorSeries, add_mul, one_mul, map_add, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_X_mul, add_zero]
    have h1 : minorMatrix 0 (padOne M) =
        (minorMatrix 0 M).submatrix (fun _ => Fin.elim0) fun _ => Fin.elim0 :=
      Matrix.ext fun f g => by simp [minorMatrix]
    have h2 : minorMatrix 0 M =
        (minorMatrix 0 (padOne M)).submatrix (fun _ => Fin.elim0) fun _ => Fin.elim0 :=
      Matrix.ext fun f g => by simp [minorMatrix]
    exact (formRank_le l ((h1 ▸ isPullback_submatrix _ _ _ :
      IsPullback (minorMatrix 0 (padOne M)) (minorMatrix 0 M)).kronecker_left F)).antisymm
      (formRank_le l ((h2 ▸ isPullback_submatrix _ _ _ :
      IsPullback (minorMatrix 0 M) (minorMatrix 0 (padOne M))).kronecker_left F))
  | succ k =>
    simp only [minorSeries, add_mul, one_mul, map_add, PowerSeries.coeff_mk,
      PowerSeries.coeff_succ_X_mul]
    set Q := minorMatrix (k + 1) (padOne M)
    set D := fromBlocks (minorMatrix (k + 1) M) 0 0 (minorMatrix k M)
    have h1 : IsPullback D Q := by
      rw [show D = Q.submatrix padTuple padTuple from (minorMatrix_padOne_submatrix M).symm]
      exact isPullback_submatrix _ _ _
    have h2 : IsPullback Q D := by
      rw [show D = Q.submatrix padTuple padTuple from (minorMatrix_padOne_submatrix M).symm]
      have hr : IsPullback Q (Q.submatrix padTuple id) := by
        by_cases hI : Nonempty ((Fin (k + 1) → I) ⊕ (Fin k → I))
        · refine isPullback_of_rows _ fun f => ?_
          rcases exists_row_minorMatrix_padOne M f with ⟨c, f', h⟩ | h
          · exact ⟨c, f', h⟩
          · exact ⟨0, hI.some, h.trans (zero_smul A _).symm⟩
        · refine ⟨0, 0, Matrix.ext fun f g => ?_⟩
          rcases exists_row_minorMatrix_padOne M f with ⟨c, f', h⟩ | h
          · exact absurd ⟨f'⟩ hI
          · simpa [Q] using congrFun h g
      have hc : IsPullback (Q.submatrix padTuple id)ᵀ
          ((Q.submatrix padTuple id)ᵀ.submatrix padTuple id) := by
        have hQ : Qᵀ = minorMatrix (k + 1) (padOne Mᵀ) := by
          rw [← minorMatrix_transpose]
          simp only [padOne, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
            Matrix.transpose_one]
        by_cases hJ : Nonempty ((Fin (k + 1) → J) ⊕ (Fin k → J))
        · refine isPullback_of_rows _ fun g => ?_
          rcases exists_row_minorMatrix_padOne Mᵀ g with ⟨c, g', h⟩ | h
          · exact ⟨c, g', funext fun f => by simpa [← hQ] using congrFun h (padTuple f)⟩
          · exact ⟨0, hJ.some, funext fun f => by simpa [← hQ] using congrFun h (padTuple f)⟩
        · refine ⟨0, 0, Matrix.ext fun g f => ?_⟩
          rcases exists_row_minorMatrix_padOne Mᵀ g with ⟨c, g', h⟩ | h
          · exact absurd ⟨g'⟩ hJ
          · simpa [← hQ] using congrFun h (padTuple f)
      exact hr.trans hc.transpose
    have h3 : F ⊗ₖ D = (fromBlocks (F ⊗ₖ minorMatrix (k + 1) M) 0 0
        (F ⊗ₖ minorMatrix k M)).submatrix (Equiv.prodSumDistrib _ _ _)
          (Equiv.prodSumDistrib _ _ _) :=
      Matrix.ext fun ⟨x, f⟩ ⟨y, g⟩ => by rcases f with f | f <;> rcases g with g | g <;> simp [D]
    have h4 : fromBlocks (F ⊗ₖ minorMatrix (k + 1) M) 0 0 (F ⊗ₖ minorMatrix k M) =
        (F ⊗ₖ D).submatrix (Equiv.prodSumDistrib _ _ _).symm
          (Equiv.prodSumDistrib _ _ _).symm := by
      rw [h3, Matrix.submatrix_submatrix]
      simp
    rw [← formRank_fromBlocks]
    exact le_antisymm
      ((formRank_le l (h2.kronecker_left F)).trans
        (formRank_le l (by rw [h3]; exact isPullback_submatrix _ _ _)))
      ((formRank_le l (by rw [h4]; exact isPullback_submatrix _ _ _)).trans
        (formRank_le l (h1.kronecker_left F)))

end Minors

end Cluster.ResidueRank

end
