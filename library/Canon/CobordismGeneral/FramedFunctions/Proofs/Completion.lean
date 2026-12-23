import Canon.CobordismGeneral.FramedFunctions.Proofs.FlagIndex
import Canon.CobordismGeneral.Generation.Proofs.Classes.Splitting
import Canon.Lemmas.CobordismGeneral.FramedFunctions.DominantColumns
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Completing an adapted label to covectors which frame the negative directions

Data adapted to the flag order and orient their negative directions by one covector `ω`.  They are
completed by `n` covectors when, for each flag vector of count `q` and each negative projection of
rank above `q`, the `q`-th covector read on the projection agrees in sign with `ω` on the vector
and outweighs the sum of the others below any rank of a negative projection.  This is an open
condition on data and covectors, convex in the covectors and met by some covectors at adapted
data; there it makes the data those of a framed critical point in the sense of the generation by
handles: the matrix of the covectors on the projected flag is dominant by columns.

## Main definitions

* `CobordismGeneral.FramedFunctions.IsCompleted H ω w`.

## Main results

* `CobordismGeneral.FramedFunctions.isOpen_setOf_isCompleted`, `convex_setOf_isCompleted`.
* `CobordismGeneral.FramedFunctions.IsAdapted.exists_isCompleted`: existence at adapted data.
* `CobordismGeneral.FramedFunctions.exists_birthVector`: the vector orienting the kernel at a
  birth.
* `CobordismGeneral.FramedFunctions.IsAdapted.isInFiltration`: adapted completed data are framed.
-/

open Set Filter Metric Module Matrix
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n : ℕ}

/-- The matrix of a form in the standard coordinates. -/
def formMatrix (H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i l ↦ H (Pi.single i 1) (Pi.single l 1)

/-- The covectors `w` complete the label `ω`: on each projected flag vector of count `q` the
`q`-th one has the sign of `ω` there and outweighs the others in use. -/
def IsCompleted (H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (ω : (Fin n → ℝ) →L[ℝ] ℝ)
    (w : Fin n → Fin n → ℝ) : Prop :=
  ∀ (j q : Fin n) (r r' : Fin (n + 1)) (u : Fin n → ℝ), u ≠ 0 → IsFlagVector H j q u →
    ∀ R R', IsNegativeProjection (formMatrix H) r R → IsNegativeProjection (formMatrix H) r' R' →
      (q : ℕ) < r → ∑ p ∈ {p : Fin n | (p : ℕ) < r' ∧ p ≠ q}, |ω u * (w p ⬝ᵥ R *ᵥ u)| <
        ω u * (w q ⬝ᵥ R *ᵥ u)

variable {H : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ}
  {T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ}
  {ω : (Fin n → ℝ) →L[ℝ] ℝ}

/-- The matrix reads the form. -/
theorem dotProduct_formMatrix (u v : Fin n → ℝ) : u ⬝ᵥ formMatrix H *ᵥ v = H u v := by
  conv_rhs => rw [pi_eq_sum_univ' u, pi_eq_sum_univ' v]
  simp only [dotProduct, mulVec, formMatrix, of_apply, Finset.mul_sum, map_sum, map_smul,
    _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- The matrix of a form is that of its bilinear form in Mathlib. -/
theorem formMatrix_eq_toMatrix₂' : formMatrix H = LinearMap.toMatrix₂' ℝ H.toBilinForm := by
  ext i l
  simp [formMatrix, LinearMap.toMatrix₂'_apply]

/-- The matrix of the opposite form. -/
theorem formMatrix_neg : formMatrix (-H) = -formMatrix H := by
  ext i l
  simp [formMatrix]

/-- The range of a negative projection of the matrix of a form has its rank as dimension. -/
theorem finrank_range_mulVecLin {R : Matrix (Fin n) (Fin n) ℝ} {r : ℕ}
    (h : IsNegativeProjection (formMatrix H) r R) :
    finrank ℝ (LinearMap.range R.mulVecLin) = r := by
  have := CriticalData.trace_eq_finrank_range (P := R.mulVecLin) fun u ↦ by
    simp [mulVec_mulVec, h.mul_self]
  rw [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin', h.trace_eq] at this
  exact_mod_cast this.symm

/-- The rank of a negative projection is at most the number of nonpositive directions. -/
theorem rank_add_posIndex_le {R : Matrix (Fin n) (Fin n) ℝ} {r : ℕ}
    (h : IsNegativeProjection (formMatrix H) r R) : r + posIndex H n ≤ n := by
  obtain ⟨V, -, hd, hpos⟩ := exists_posIndex H n
  have hdisj : Disjoint (LinearMap.range R.mulVecLin) V :=
    Submodule.disjoint_def.2 fun x ⟨y, hy⟩ hx ↦ by
      by_contra h0
      have := h.nonpos y
      rw [show R *ᵥ y = x from hy, dotProduct_formMatrix] at this
      exact (hpos x hx h0).not_ge this
  simpa [hd, finrank_range_mulVecLin h] using Submodule.finrank_add_finrank_le_of_disjoint hdisj

/-- The negative index is at most the rank of a negative projection. -/
theorem posIndex_neg_le_rank {R : Matrix (Fin n) (Fin n) ℝ} {r : ℕ}
    (h : IsNegativeProjection (formMatrix H) r R) : posIndex (-H) n ≤ r := by
  classical
  have h' : IsNegativeProjection (formMatrix (-H)) (n - r) (1 - R) := by
    simpa [formMatrix_neg] using h.compl
  have := rank_add_posIndex_le h
  have := rank_add_posIndex_le h'
  omega

/-- A negative projection negative on its range has the negative index as rank. -/
theorem rank_eq_posIndex_neg {R : Matrix (Fin n) (Fin n) ℝ} {r : ℕ}
    (h : IsNegativeProjection (formMatrix H) r R) (hneg : IsNegativeOn (formMatrix H) R) :
    r = posIndex (-H) n := by
  refine le_antisymm ?_ (posIndex_neg_le_rank h)
  rw [← finrank_range_mulVecLin h]
  refine finrank_le_posIndex (fun x _ ↦ mem_flag_of_le le_rfl x) ?_
  rintro x ⟨y, rfl⟩ hne
  have := hneg (R *ᵥ y) (by simp [mulVec_mulVec, h.mul_self]) hne
  rw [dotProduct_formMatrix] at this
  simpa using this

variable (hsymm : ∀ v z, H v z = H z v)
include hsymm

/-- The matrix kills the kernel of the form. -/
theorem formMatrix_mulVec_eq_zero {v : Fin n → ℝ} (hv : H v = 0) : formMatrix H *ᵥ v = 0 :=
  funext fun i ↦ by
    rw [← one_mul ((formMatrix H *ᵥ v) i), ← single_dotProduct, dotProduct_formMatrix, hsymm, hv]
    simp

/-- A projection negative on its range kills the kernel of the form. -/
theorem mulVec_eq_zero_of_kernel {R : Matrix (Fin n) (Fin n) ℝ} {r : ℕ}
    (h : IsNegativeProjection (formMatrix H) r R) (hneg : IsNegativeOn (formMatrix H) R)
    {v : Fin n → ℝ} (hv : H v = 0) : R *ᵥ v = 0 := by
  by_contra h0
  have := hneg (R *ᵥ v) (by simp [mulVec_mulVec, h.mul_self]) h0
  rw [mulVec_mulVec v (formMatrix H) R, h.commute, ← mulVec_mulVec,
    formMatrix_mulVec_eq_zero hsymm hv, mulVec_zero, dotProduct_zero] at this
  exact lt_irrefl _ this

/-- A projection off which the form is positive fixes the kernel of the form. -/
theorem mulVec_eq_self_of_kernel {R : Matrix (Fin n) (Fin n) ℝ} {r : ℕ}
    (h : IsNegativeProjection (formMatrix H) r R) (hpos : IsPositiveOff (formMatrix H) R)
    {v : Fin n → ℝ} (hv : H v = 0) : R *ᵥ v = v := by
  by_contra hne
  have := hpos (v - R *ᵥ v) (by simp [mulVec_sub, mulVec_mulVec, h.mul_self])
    fun e ↦ hne (sub_eq_zero.1 e).symm
  rw [mulVec_sub, formMatrix_mulVec_eq_zero hsymm hv, mulVec_mulVec, h.commute, ← mulVec_mulVec,
    formMatrix_mulVec_eq_zero hsymm hv] at this
  simp at this

/-- The matrix of a symmetric form is symmetric. -/
theorem isHermitian_formMatrix : (formMatrix H).IsHermitian :=
  Matrix.IsHermitian.ext fun i l ↦ by simp [formMatrix, hsymm (Pi.single l 1)]

/-- The projection on the negative directions. -/
theorem exists_negProjection :
    ∃ R, IsNegativeProjection (formMatrix H) (posIndex (-H) n) R ∧
      IsNegativeOn (formMatrix H) R := by
  classical
  let hH := isHermitian_formMatrix hsymm
  obtain ⟨R, hR, -, hneg⟩ := exists_isNegativeProjection hH
    {i | hH.eigenvalues i < 0} (fun i hi ↦ (Finset.mem_filter.1 hi).2.le)
    fun i hi ↦ not_lt.1 fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
  have hn := hneg fun i hi ↦ (Finset.mem_filter.1 hi).2
  exact ⟨R, rank_eq_posIndex_neg hR hn ▸ hR, hn⟩

set_option maxSynthPendingDepth 3 in
/-- The projection on the nonpositive directions. -/
theorem exists_nonposProjection :
    ∃ R, IsNegativeProjection (formMatrix H) (n - posIndex H n) R ∧
      IsPositiveOff (formMatrix H) R := by
  classical
  let hH := isHermitian_formMatrix hsymm
  obtain ⟨R, hR, hpos, -⟩ := exists_isNegativeProjection hH
    {i | hH.eigenvalues i ≤ 0} (fun i hi ↦ (Finset.mem_filter.1 hi).2)
    fun i hi ↦ (not_le.1 fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)).le
  have hp := hpos fun i hi ↦ not_le.1 fun h ↦ hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
  have h' : IsNegativeProjection (formMatrix (-H))
      (n - Finset.card {i | hH.eigenvalues i ≤ 0}) (1 - R) := by
    simpa [formMatrix_neg] using hR.compl
  have hneg' : IsNegativeOn (formMatrix (-H)) (1 - R) := fun v hv hv0 ↦ by
    rw [sub_mulVec, one_mulVec, sub_eq_self] at hv
    rw [formMatrix_neg, neg_mulVec, dotProduct_neg]
    exact neg_lt_zero.2 (hp v hv hv0)
  have := rank_eq_posIndex_neg h' hneg'
  rw [neg_neg] at this
  have := rank_add_posIndex_le hR
  rw [show n - posIndex H n = Finset.card {i | hH.eigenvalues i ≤ 0} by omega]
  exact ⟨R, hR, hp⟩

/-- A form nonnegative off a projection has, among the vectors killed by it, only kernel vectors
of value zero. -/
theorem eq_zero_of_mulVec_eq_zero {R : Matrix (Fin n) (Fin n) ℝ} {r : ℕ}
    (h : IsNegativeProjection (formMatrix H) r R) {z : Fin n → ℝ} (hz : R *ᵥ z = 0)
    (hzz : H z z ≤ 0) : H z = 0 := by
  have h0 : H z z = 0 := le_antisymm hzz (dotProduct_formMatrix z z ▸ h.nonneg_of_eq_zero hz)
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hrange : H z (R *ᵥ x) = 0 := by
    rw [← dotProduct_formMatrix, mulVec_mulVec, h.commute, ← mulVec_mulVec, dotProduct_mulVec,
      ← mulVec_transpose, h.transpose_eq, hz, zero_dotProduct]
  have hker : H z (x - R *ᵥ x) = 0 := by
    have key : ∀ t : ℝ, 0 ≤ 2 * t * H z (x - R *ᵥ x) +
        t ^ 2 * H (x - R *ᵥ x) (x - R *ᵥ x) := fun t ↦ by
      have := h.nonneg_of_eq_zero (v := z + t • (x - R *ᵥ x)) (by
        simp [mulVec_add, mulVec_smul, mulVec_sub, mulVec_mulVec, h.mul_self, hz])
      rw [dotProduct_formMatrix] at this
      simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h0,
        hsymm (x - R *ᵥ x) z] at this
      linarith
    have hb : 0 ≤ H (x - R *ᵥ x) (x - R *ᵥ x) :=
      dotProduct_formMatrix (H := H) _ _ ▸ h.nonneg x
    generalize H z (x - R *ᵥ x) = a at key ⊢
    generalize H (x - R *ᵥ x) (x - R *ᵥ x) = b at key hb
    have := key (-a / (b + 1))
    field_simp at this
    nlinarith [sq_nonneg a, sq_nonneg (a * b)]
  rw [← sub_add_cancel x (R *ᵥ x), map_add, hker, hrange, add_zero, _root_.zero_apply]

variable (hA : IsAdapted H T ω)
include hA

/-- Adapted data have at most one null direction. -/
theorem IsAdapted.le_posIndex_add_succ : n ≤ posIndex H n + posIndex (-H) n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have := hA.le_posIndex_succ_add hsymm ⟨n - 1, by omega⟩
  have := posIndex_mono (H := -H) (show n - 1 ≤ n by omega)
  simp only [show n - 1 + 1 = n by omega] at *
  omega

/-- Negative projections of adapted data have the negative index as rank, or that of the
nonpositive directions. -/
theorem IsAdapted.rank_eq {R : Matrix (Fin n) (Fin n) ℝ} {r : ℕ}
    (h : IsNegativeProjection (formMatrix H) r R) :
    r = posIndex (-H) n ∨ r = n - posIndex H n := by
  have := posIndex_neg_le_rank h
  have := rank_add_posIndex_le h
  have := hA.le_posIndex_add_succ hsymm
  omega

set_option maxSynthPendingDepth 3 in
omit hA in
/-- A kernel vector is the flag vector of the last level with the negative index as count. -/
theorem isFlagVector_of_kernel {z : Fin n → ℝ} (hz : H z = 0) (hne : z ≠ 0) :
    IsFlagVector H (n - 1) (posIndex (-H) n) z ∧ posIndex H n + posIndex (-H) n < n := by
  have hn : 0 < n := by
    by_contra! hn
    exact hne (funext fun i ↦ absurd i.2 (by omega))
  have hlt : posIndex H n + posIndex (-H) n < n := by
    have := posIndex_add_posIndex_neg_add_radical H (le_refl n)
    have : 0 < finrank ℝ (blockForm H n).toQuadraticMap.radical :=
      finrank_pos_iff_exists_ne_zero.2 ⟨⟨⟨z, mem_flag_of_le le_rfl z⟩,
        (mem_radical_blockForm_iff hsymm).2 fun v _ ↦ by simp [hz]⟩,
        fun h0 ↦ hne (by simpa using congrArg (fun y ↦ y.1.1) h0)⟩
    omega
  refine ⟨⟨⟨mem_flag_of_le (by omega) z, fun v _ ↦ by simp [hz]⟩, by simp [hz],
    posIndex_mono (by omega), ?_⟩, hlt⟩
  rw [show n - 1 + 1 = n by omega]
  exact hlt

/-- Representatives of the counts: pairwise orthogonal nonpositive vectors, independent, to which
every flag vector of their count is proportional. -/
theorem IsAdapted.exists_flagBasis {N : ℕ} (hN : N + posIndex H n ≤ n) :
    ∃ u : Fin N → Fin n → ℝ, LinearIndependent ℝ u ∧ (∀ q l, q ≠ l → H (u q) (u l) = 0) ∧
      (∀ q, H (u q) (u q) ≤ 0 ∧ ω (u q) ≠ 0) ∧
      ∀ (q : Fin N) (j : Fin n) (v : Fin n → ℝ), IsFlagVector H j q v → v ≠ 0 →
        ∃ c : ℝ, c ≠ 0 ∧ v = c • u q := by
  choose j u hu huj using fun q : Fin N ↦ hA.exists_isFlagVector hsymm (q := q) (by omega)
  have hne : ∀ q, u q ≠ 0 := fun q h0 ↦ by simpa [h0] using huj q
  have hj : Function.Injective j := fun q l h ↦ Fin.ext <| by
    rw [(hu q).eq_posIndex_neg hA hsymm, (hu l).eq_posIndex_neg hA hsymm, h]
  refine ⟨u, Fintype.linearIndependent_iff.2 fun c hc q ↦ ?_, fun q l hql ↦ ?_, fun q ↦
    ⟨(hu q).2.1, hA.1 _ (j q).2 _ (hne q) (hu q).1 (hu q).2.1⟩,
    fun q l v hv hv0 ↦ hA.exists_smul_eq_of_isFlagVector hsymm (hu q) (hne q) hv hv0⟩
  · by_contra hq
    obtain ⟨l, hl, hmax⟩ := ({l | c l ≠ 0} : Finset (Fin N)).exists_max_image j
      ⟨q, by simp [hq]⟩
    have hsum := congrFun hc (j l)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hsum
    rw [Finset.sum_eq_single l] at hsum
    · simp only [huj, mul_one] at hsum
      simp [hsum] at hl
    · intro i _ hil
      rcases eq_or_ne (c i) 0 with h0 | h0
      · simp [h0]
      · have : j i < j l := (hmax i (by simp [h0])).lt_of_ne fun e ↦ hil (hj e)
        simp [(hu i).1.1 (j l) this]
    · simp
  · rcases lt_or_gt_of_ne (fun e ↦ hql (hj e)) with h | h
    · rw [hsymm]
      exact (hu l).1.2 _ (flag_mono (Nat.succ_le_of_lt h) (hu q).1.1)
    · exact (hu q).1.2 _ (flag_mono (Nat.succ_le_of_lt h) (hu l).1.1)

set_option maxSynthPendingDepth 3 in
omit hA in
/-- Where there are more nonpositive than negative directions the vector of the last count is in
the kernel. -/
theorem map_eq_zero_of_count {u : Fin n → ℝ}
    (hu : ∀ (j : Fin n) (v : Fin n → ℝ), IsFlagVector H j (posIndex (-H) n) v → v ≠ 0 →
      ∃ c : ℝ, c ≠ 0 ∧ v = c • u)
    (hlt : posIndex H n + posIndex (-H) n < n) : H u = 0 := by
  have := posIndex_add_posIndex_neg_add_radical H (le_refl n)
  obtain ⟨z, hz⟩ := finrank_pos_iff_exists_ne_zero.1
    (show 0 < finrank ℝ (blockForm H n).toQuadraticMap.radical by omega)
  have hzk : H z.1.1 = 0 := ContinuousLinearMap.ext fun v ↦
    (mem_radical_blockForm_iff hsymm).1 z.2 v (mem_flag_of_le le_rfl v)
  have hz0 : z.1.1 ≠ 0 := fun e ↦ hz (Subtype.ext (Subtype.ext e))
  obtain ⟨d, hd, hzd⟩ := hu ⟨n - 1, by omega⟩ _
    (isFlagVector_of_kernel hsymm hzk hz0).1 hz0
  rw [hzd, map_smul, smul_eq_zero] at hzk
  exact hzk.resolve_left hd

/-- A negative projection keeps the flag vectors of the counts below its rank independent. -/
theorem IsAdapted.linearIndependent_projection {N : ℕ} {u : Fin N → Fin n → ℝ}
    (hu : LinearIndependent ℝ u) (horth : ∀ q l, q ≠ l → H (u q) (u l) = 0)
    (hnon : ∀ q, H (u q) (u q) ≤ 0)
    (hcount : ∀ (q : Fin N) (j : Fin n) (v : Fin n → ℝ), IsFlagVector H j q v → v ≠ 0 →
      ∃ c : ℝ, c ≠ 0 ∧ v = c • u q)
    {R : Matrix (Fin n) (Fin n) ℝ} {r : ℕ} (hR : IsNegativeProjection (formMatrix H) r R)
    (hN : N + posIndex H n = n) (hr : r ≤ N) :
    LinearIndependent ℝ fun q : Fin r ↦ R *ᵥ u (q.castLE hr) := by
  refine Fintype.linearIndependent_iff.2 fun c hc ↦ ?_
  set z := ∑ q, c q • u (q.castLE hr) with hz
  have hRz : R *ᵥ z = 0 := by simpa [hz, mulVec_sum, mulVec_smul] using hc
  have hzz : H z z ≤ 0 := by
    have : H z z = ∑ q, c q ^ 2 * H (u (q.castLE hr)) (u (q.castLE hr)) := by
      simp only [hz, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single q (fun l _ hl ↦ by
        simp [horth _ _ fun e ↦ hl (Fin.castLE_injective hr e)]) (by simp)]
      ring
    rw [this]
    exact Finset.sum_nonpos fun q _ ↦ mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hnon _)
  have hind : LinearIndependent ℝ fun q : Fin r ↦ u (q.castLE hr) :=
    hu.comp _ (Fin.castLE_injective hr)
  refine Fintype.linearIndependent_iff.1 hind c ?_
  by_contra hne
  have hker := eq_zero_of_mulVec_eq_zero hsymm hR hRz hzz
  obtain ⟨hflag, hlt⟩ := isFlagVector_of_kernel hsymm hker hne
  rcases hA.rank_eq hsymm hR with hrM | hrN
  · obtain ⟨d, hd, hzd⟩ := hcount ⟨posIndex (-H) n, by omega⟩ ⟨n - 1, by omega⟩ z hflag hne
    have hi := Fintype.linearIndependent_iff.1 (hu.comp _
      (Fin.castLE_injective (show r + 1 ≤ N by omega))) (Fin.snoc c (-d)) (by
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_def]
        have e : (Fin.last r).castLE (show r + 1 ≤ N by omega) = ⟨posIndex (-H) n, by omega⟩ :=
          Fin.ext hrM
        rw [e, neg_smul, ← hzd]
        exact add_neg_cancel z) (Fin.last r)
    simp [hd] at hi
  · obtain ⟨Q, hQ, hpos⟩ := exists_nonposProjection hsymm
    subst hrN
    obtain rfl := hQ.eq_of_isPositiveOff hR hpos
    exact hpos z hRz hne |>.not_ge (by rw [dotProduct_formMatrix]; exact hzz)

/-- A negative projection of adapted data is the one on the negative directions or the one on the
nonpositive directions. -/
theorem IsAdapted.eq_negProjection_or_eq_nonposProjection {P Q R : Matrix (Fin n) (Fin n) ℝ}
    (hPM : IsNegativeProjection (formMatrix H) (posIndex (-H) n) P)
    (hneg : IsNegativeOn (formMatrix H) P)
    (hQN : IsNegativeProjection (formMatrix H) (n - posIndex H n) Q)
    (hpos : IsPositiveOff (formMatrix H) Q) {r : ℕ}
    (hR : IsNegativeProjection (formMatrix H) r R) :
    (r = posIndex (-H) n ∧ R = P) ∨ (r = n - posIndex H n ∧ R = Q) := by
  rcases hA.rank_eq hsymm hR with h | h
  · exact .inl ⟨h, hPM.eq_of_isNegativeOn (h ▸ hR) hneg⟩
  · exact .inr ⟨h, hQN.eq_of_isPositiveOff (h ▸ hR) hpos⟩

/-- At adapted data the projection on the negative directions lies in every negative projection. -/
theorem IsAdapted.negProjection_mul {P R : Matrix (Fin n) (Fin n) ℝ}
    (hPM : IsNegativeProjection (formMatrix H) (posIndex (-H) n) P)
    (hneg : IsNegativeOn (formMatrix H) P) {r : ℕ}
    (hR : IsNegativeProjection (formMatrix H) r R) : P * R = P := by
  obtain ⟨Q, hQN, hpos⟩ := exists_nonposProjection hsymm
  rcases hA.eq_negProjection_or_eq_nonposProjection hsymm hPM hneg hQN hpos hR with
    ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact hR.mul_self
  · simpa [transpose_mul, hR.transpose_eq, hPM.transpose_eq] using
      congrArg transpose (hR.mul_eq_of_isPositiveOff hPM hpos)

omit hA hsymm in
/-- Completion is checked on representatives of the counts. -/
theorem isCompleted_of_flagBasis {N : ℕ} (hN : n ≤ N + posIndex H n) {u : Fin N → Fin n → ℝ}
    (hcount : ∀ (q : Fin N) (j : Fin n) (v : Fin n → ℝ), IsFlagVector H j q v → v ≠ 0 →
      ∃ c : ℝ, c ≠ 0 ∧ v = c • u q) {w : Fin n → Fin n → ℝ}
    (h : ∀ (q : Fin n) (hq : (q : ℕ) < N) (r r' : Fin (n + 1)) (R R' : Matrix (Fin n) (Fin n) ℝ),
      IsNegativeProjection (formMatrix H) r R → IsNegativeProjection (formMatrix H) r' R' →
        (q : ℕ) < r → ∑ p ∈ {p : Fin n | (p : ℕ) < r' ∧ p ≠ q},
          |ω (u ⟨q, hq⟩) * (w p ⬝ᵥ R *ᵥ u ⟨q, hq⟩)| <
            ω (u ⟨q, hq⟩) * (w q ⬝ᵥ R *ᵥ u ⟨q, hq⟩)) :
    IsCompleted H ω w := by
  intro j q r r' v hv0 hv R R' hR hR' hqr
  have hq : (q : ℕ) < N := by
    have := rank_add_posIndex_le hR
    omega
  obtain ⟨c, hc, rfl⟩ := hcount ⟨q, hq⟩ j v hv hv0
  have hscale : ∀ p, ω (c • u ⟨q, hq⟩) * (w p ⬝ᵥ R *ᵥ (c • u ⟨q, hq⟩)) =
      c ^ 2 * (ω (u ⟨q, hq⟩) * (w p ⬝ᵥ R *ᵥ u ⟨q, hq⟩)) := fun p ↦ by
    rw [map_smul, smul_eq_mul, mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  simp only [hscale, abs_mul (c ^ 2), abs_of_nonneg (sq_nonneg c), ← Finset.mul_sum]
  exact mul_lt_mul_of_pos_left (h q hq r r' R R' hR hR' hqr) (sq_pos_of_ne_zero hc)

/-- **Covectors exist.** Adapted data are completed by some covectors. -/
theorem IsAdapted.exists_isCompleted : ∃ w, IsCompleted H ω w := by
  classical
  set M := posIndex (-H) n with hM
  set N := n - posIndex H n with hN
  have hP := posIndex_add_posIndex_neg_le H (le_refl n)
  have hle := hA.le_posIndex_add_succ hsymm
  have hMN : M ≤ N := by omega
  obtain ⟨u, hu, horth, hnon, hcount⟩ := hA.exists_flagBasis hsymm (N := N) (by omega)
  obtain ⟨P, hPM, hneg⟩ := exists_negProjection hsymm
  obtain ⟨Q, hQN, hpos⟩ := exists_nonposProjection hsymm
  choose a ha using fun p : Fin M ↦ exists_dotProduct_eq
    (hA.linearIndependent_projection hsymm hu horth (fun q ↦ (hnon q).1) hcount hPM (by omega)
      hMN) fun q ↦ if q = p then ω (u (q.castLE hMN)) else 0
  -- the last covector: along the kernel, small
  let κ : Fin n → ℝ := if h : M < N then ω (u ⟨M, h⟩) • u ⟨M, h⟩ else 0
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_forall_mul_lt (ι := Fin N)
    (fun q ↦ |ω (u q) * (κ ⬝ᵥ P *ᵥ u q)| + |ω (u q) * (κ ⬝ᵥ Q *ᵥ u q)|)
    fun q ↦ sq_pos_of_ne_zero (hnon q).2
  let w : Fin n → Fin n → ℝ := fun p ↦
    if hp : (p : ℕ) < M then P *ᵥ a ⟨p, hp⟩ else if (p : ℕ) = M then ε • κ else 0
  refine ⟨w, isCompleted_of_flagBasis (by omega) hcount fun q hqN r r' R R' hR hR' hqr ↦ ?_⟩
  set x := u ⟨q, hqN⟩ with hx
  have hsq : 0 < ω x ^ 2 := sq_pos_of_ne_zero (hnon _).2
  have hread := hA.eq_negProjection_or_eq_nonposProjection hsymm hPM hneg hQN hpos hR
  have hlow : ∀ (p : Fin n) (hp : (p : ℕ) < M), w p ⬝ᵥ R *ᵥ x = a ⟨p, hp⟩ ⬝ᵥ P *ᵥ x := by
    intro p hp
    rw [show w p = P *ᵥ a ⟨p, hp⟩ from dif_pos hp, hPM.dotProduct_comm_mulVec, mulVec_mulVec,
      hA.negProjection_mul hsymm hPM hneg hR]
  have hmid : ∀ p : Fin n, (p : ℕ) = M → w p ⬝ᵥ R *ᵥ x = ε * (κ ⬝ᵥ R *ᵥ x) := fun p hp ↦ by
    rw [show w p = ε • κ by simp [w, hp], smul_dotProduct, smul_eq_mul]
  have hr' := rank_add_posIndex_le hR'
  rcases lt_or_ge (q : ℕ) M with hqM | hqM
  · have hxq : P *ᵥ x = P *ᵥ u ((⟨q, hqM⟩ : Fin M).castLE hMN) := rfl
    have hdiag : ω x * (w q ⬝ᵥ R *ᵥ x) = ω x ^ 2 := by
      rw [hlow q hqM, hxq, ha, if_pos rfl, sq]
      rfl
    rw [hdiag]
    have hterm : ∀ p : Fin n, p ≠ q → (p : ℕ) < r' → |ω x * (w p ⬝ᵥ R *ᵥ x)| =
        if (p : ℕ) = M then ε * |ω x * (κ ⬝ᵥ R *ᵥ x)| else 0 := fun p hpq hpr ↦ by
      rcases lt_or_ge (p : ℕ) M with hp | hp
      · rw [hlow p hp, hxq, ha, if_neg (show ¬(⟨q, hqM⟩ : Fin M) = ⟨p, hp⟩ from
          fun e ↦ hpq (Fin.ext (Fin.mk.inj e).symm)),
          if_neg hp.ne, mul_zero, abs_zero]
      · rw [if_pos (show (p : ℕ) = M by omega), hmid p (by omega), ← mul_assoc, mul_comm (ω x),
          mul_assoc, abs_mul, abs_of_pos hε]
    rw [Finset.sum_congr rfl fun p hp ↦
      hterm p (Finset.mem_filter.1 hp).2.2 (Finset.mem_filter.1 hp).2.1]
    refine (sum_ite_val_eq_le_max M _).trans_lt (max_lt hsq ?_)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hε.le) (hsmall ⟨q, hqN⟩)
    rcases hread with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [le_add_of_nonneg_right (abs_nonneg _), le_add_of_nonneg_left (abs_nonneg _)]
  · -- the column of the kernel
    obtain ⟨hrN', rfl⟩ : (r : ℕ) = N ∧ R = Q := hread.resolve_left fun ⟨h, _⟩ ↦ by omega
    have hqeq : (q : ℕ) = M := by omega
    have hxk : H x = 0 := map_eq_zero_of_count hsymm
      (fun l v hl ↦ hcount ⟨q, hqN⟩ l v (show IsFlagVector H l q v by rwa [hqeq])) (by omega)
    rw [Finset.sum_eq_zero fun p hp ↦ ?_]
    · rw [hmid q hqeq]
      have hx' : κ = ω x • x := by simp [κ, show M < N by omega, hx, hqeq]
      rw [mulVec_eq_self_of_kernel hsymm hR hpos hxk, hx', smul_dotProduct, smul_eq_mul]
      have hxx : 0 < x ⬝ᵥ x := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
        fun e ↦ (hu.ne_zero _) (dotProduct_self_eq_zero.1 e.symm)
      calc (0 : ℝ) < ε * ω x ^ 2 * (x ⬝ᵥ x) := by positivity
        _ = _ := by ring
    · have hpM : (p : ℕ) < M := by
        obtain ⟨-, hp1, hp2⟩ := Finset.mem_filter.1 hp
        have := Fin.val_ne_of_ne hp2
        omega
      rw [hlow p hpM, mulVec_eq_zero_of_kernel hsymm hPM hneg hxk, dotProduct_zero, mul_zero,
        abs_zero]

omit hsymm hA

/-- **The vector of a birth.** Covectors which are dominant on vectors read on a projection and on
one more vector killed by it pair some vector, whose part off the projection is a positive
multiple of the last vector times its label, to the unit vector of the last place. -/
theorem exists_birthVector {M r : ℕ} (hMn : M < n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : IsNegativeProjection (formMatrix H) r P) {v : Fin n → ℝ} (hPv : P *ᵥ v = 0)
    {x : Fin M → Fin n → ℝ} {w : Fin n → Fin n → ℝ}
    (hx : ∀ q : Fin M, ∑ p ∈ {p : Fin n | (p : ℕ) < M + 1 ∧ p ≠ q.castLE hMn.le},
      |ω (x q) * (w p ⬝ᵥ P *ᵥ x q)| < ω (x q) * (w (q.castLE hMn.le) ⬝ᵥ P *ᵥ x q))
    (hv : ∑ p ∈ {p : Fin n | (p : ℕ) < M + 1 ∧ p ≠ ⟨M, hMn⟩}, |ω v * (w p ⬝ᵥ v)| <
      ω v * (w ⟨M, hMn⟩ ⬝ᵥ v)) :
    ∃ (z : Fin n → ℝ) (y : ℝ), 0 < y ∧
      (∀ p : Fin (M + 1),
        w (p.castLE hMn) ⬝ᵥ z = (Pi.single (Fin.last M) 1 : Fin (M + 1) → ℝ) p) ∧
      z - P *ᵥ z = (y * ω v) • v ∧ z ⬝ᵥ v = y * ω v * (v ⬝ᵥ v) := by
  let e : Fin (M + 1) → Fin n → ℝ := Fin.snoc (fun q ↦ P *ᵥ x q) v
  let s : Fin (M + 1) → ℝ := Fin.snoc (fun q ↦ ω (x q)) (ω v)
  obtain ⟨y, hy, hyz⟩ := exists_dotProduct_eq_single_of_dominant
    (b := fun p : Fin (M + 1) ↦ w (p.castLE hMn)) (e := e) (s := s) (fun q ↦ by
      induction q using Fin.lastCases with
      | last =>
        simp only [e, s, Fin.snoc_last]
        exact (sum_erase_castLE (Nat.succ_le_of_lt hMn) (fun p ↦ |ω v * (w p ⬝ᵥ v)|)
          (Fin.last M)).trans_lt hv
      | cast q =>
        simp only [e, s, Fin.snoc_castSucc]
        exact (sum_erase_castLE (Nat.succ_le_of_lt hMn)
          (fun p ↦ |ω (x q) * (w p ⬝ᵥ P *ᵥ x q)|) q.castSucc).trans_lt (hx q))
    (Fin.last M)
  refine ⟨_, y (Fin.last M), hy, hyz, ?_⟩
  set z' := ∑ q : Fin M, (y q.castSucc * ω (x q)) • P *ᵥ x q with hz'
  have hsum : ∑ q, (y q * s q) • e q = z' + (y (Fin.last M) * ω v) • v := by
    simp only [Fin.sum_univ_castSucc, e, s, Fin.snoc_castSucc, Fin.snoc_last, hz']
  have hPz : P *ᵥ z' = z' := by simp [hz', mulVec_sum, mulVec_smul, mulVec_mulVec, hP.mul_self]
  have hzv : z' ⬝ᵥ v = 0 := by rw [← hPz, hP.dotProduct_comm_mulVec, hPv, dotProduct_zero]
  rw [hsum, mulVec_add, mulVec_smul, hPz, hPv, smul_zero, add_zero, add_sub_cancel_left,
    add_dotProduct, hzv, zero_add, smul_dotProduct, smul_eq_mul]
  exact ⟨rfl, rfl⟩

include hsymm hA

/-- Completed data are dominant on representatives of the counts. -/
theorem IsAdapted.sum_lt_of_isCompleted {N : ℕ} (hN : N + posIndex H n ≤ n)
    {u : Fin N → Fin n → ℝ} (hu : ∀ q, H (u q) (u q) ≤ 0 ∧ u q ≠ 0)
    (hcount : ∀ (q : Fin N) (j : Fin n) (v : Fin n → ℝ), IsFlagVector H j q v → v ≠ 0 →
      ∃ c : ℝ, c ≠ 0 ∧ v = c • u q)
    {w : Fin n → Fin n → ℝ} (hw : IsCompleted H ω w) {r r' : ℕ}
    {R R' : Matrix (Fin n) (Fin n) ℝ} (hR : IsNegativeProjection (formMatrix H) r R)
    (hR' : IsNegativeProjection (formMatrix H) r' R') (q : Fin N) (hqr : (q : ℕ) < r) :
    ∑ p ∈ {p : Fin n | (p : ℕ) < r' ∧ p ≠ q.castLE (by omega)},
      |ω (u q) * (w p ⬝ᵥ R *ᵥ u q)| < ω (u q) * (w (q.castLE (by omega)) ⬝ᵥ R *ᵥ u q) := by
  obtain ⟨j, v, hv, hvj⟩ := hA.exists_isFlagVector hsymm (q := q) (by omega)
  obtain ⟨c, hc, rfl⟩ := hcount q j v hv fun h0 ↦ by simp [h0] at hvj
  have h₁ := rank_add_posIndex_le hR
  have h₂ := rank_add_posIndex_le hR'
  exact hw j (q.castLE (by omega)) ⟨r, by omega⟩ ⟨r', by omega⟩ _ (hu q).2
    ⟨(isPivot_smul_iff hc).1 hv.1, (hu q).1, hv.2.2⟩ R R' hR hR' hqr

/-- **Adapted completed data are framed**, as the generation by handles asks. -/
theorem IsAdapted.isAllowed {w : Fin n → Fin n → ℝ} (hw : IsCompleted H ω w)
    (slope : (Fin n → ℝ) → Fin n → ℝ) :
    (CriticalData.mk (fun v z ↦ H v z) (fun v ↦ T v v v) slope w).IsAllowed n := by
  classical
  set M := posIndex (-H) n with hM
  have hP := posIndex_add_posIndex_neg_le H (le_refl n)
  have hle := hA.le_posIndex_add_succ hsymm
  obtain ⟨P, hPM, hneg⟩ := exists_negProjection hsymm
  obtain ⟨Q, hQN, hpos⟩ := exists_nonposProjection hsymm
  obtain ⟨u, hu, -, hnon, hcount⟩ := hA.exists_flagBasis hsymm
    (N := n - posIndex H n) (by omega)
  have hdom := fun {r r' : ℕ} {R R' : Matrix (Fin n) (Fin n) ℝ}
      (hR : IsNegativeProjection (formMatrix H) r R)
      (hR' : IsNegativeProjection (formMatrix H) r' R') ↦
    hA.sum_lt_of_isCompleted hsymm (by omega) (fun q ↦ ⟨(hnon q).1, hu.ne_zero q⟩) hcount hw
      hR hR'
  have hform : ∀ v z, v ⬝ᵥ formMatrix H *ᵥ z = H v z := dotProduct_formMatrix
  have hsplit : (CriticalData.mk (fun v z ↦ H v z) (fun v ↦ T v v v) slope w).IsSplitting M
      (Matrix.toLin' P) :=
    CriticalData.isSplitting_toLin' ⟨fun v z ↦ (hform v z).symm,
      Matrix.ext fun i l ↦ hsymm _ _, fun t v ↦ by simp; ring⟩ hPM hneg
  -- the covectors frame the negative directions
  have hMn : M ≤ n := by omega
  have hindep : LinearIndependent ℝ fun i : Fin M ↦ P *ᵥ w (i.castLE hMn) := by
    refine linearIndependent_of_dominant (e := fun q ↦ u (q.castLE (by omega)))
      (s := fun q ↦ ω (u (q.castLE (by omega)))) fun q ↦ ?_
    simp only [hPM.dotProduct_comm_mulVec]
    exact (sum_erase_castLE hMn (fun p ↦ |ω (u (q.castLE (by omega))) *
      (w p ⬝ᵥ P *ᵥ u (q.castLE (by omega)))|) q).trans_lt (hdom hPM hPM (q.castLE (by omega)) q.2)
  rcases eq_or_lt_of_le (show posIndex H n + M ≤ n by omega) with hMorse | hBirth
  · refine .inl ⟨M, hMn, hMn, Matrix.toLin' P, hsplit, fun x hx hx0 ↦ ?_, hindep⟩
    obtain rfl : P = Q := hQN.eq_of_isPositiveOff
      (by rwa [show n - posIndex H n = M by omega]) hpos
    have := hpos x hx hx0
    rwa [hform] at this
  have hN : n - posIndex H n = M + 1 := by omega
  have hMN : M < n - posIndex H n := by omega
  set v := u ⟨M, hMN⟩ with hv
  have hker : H v = 0 := map_eq_zero_of_count hsymm (hcount ⟨M, hMN⟩) (by omega)
  have hv0 : v ≠ 0 := hu.ne_zero _
  have hPv : P *ᵥ v = 0 := mulVec_eq_zero_of_kernel hsymm hPM hneg hker
  have hQv : Q *ᵥ v = v := mulVec_eq_self_of_kernel hsymm hQN hpos hker
  have hQN' : IsNegativeProjection (formMatrix H) (M + 1) Q := hN ▸ hQN
  obtain ⟨z, y, hy, hwz, hz, hzv⟩ := exists_birthVector (ω := ω) (show M < n by omega) hPM hPv
    (x := fun q ↦ u (q.castLE hMN.le)) (w := w)
    (fun q ↦ hdom hPM hQN' (q.castLE hMN.le) q.2) (by
      have h := hdom hQN' hQN' ⟨M, hMN⟩ (Nat.lt_succ_self M)
      rw [← hv, hQv] at h
      exact h)
  refine .inr ⟨M, by omega, show M < n by omega, Matrix.toLin' P, v, z, hsplit, hPv, hv0,
    fun x ↦ by simp [hker], fun x hx hxv hx0 ↦ ?_, hindep, ⟨_, hz⟩, fun i ↦ ?_, ?_, ?_⟩
  · by_contra! hneg'
    have hxk := eq_zero_of_mulVec_eq_zero hsymm hPM hx hneg'
    obtain ⟨d, -, hxd⟩ := hcount ⟨M, hMN⟩ ⟨n - 1, by omega⟩ x
      (isFlagVector_of_kernel hsymm hxk hx0).1 hx0
    rw [← hv] at hxd
    have : x ⬝ᵥ x = 0 := by
      conv_lhs => arg 2; rw [hxd]
      rw [dotProduct_smul, hxv, smul_zero]
    exact hx0 (dotProduct_self_eq_zero.1 this)
  · have := hwz i.castSucc
    simpa using this
  · have := hwz (Fin.last M)
    simp only [Pi.single_eq_same] at this
    exact this
  · rw [hzv]
    have hvv : 0 < v ⬝ᵥ v := lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
      fun e ↦ hv0 (dotProduct_self_eq_zero.1 e.symm)
    calc (0 : ℝ) < y * (v ⬝ᵥ v) * (T v v v * ω v) :=
          mul_pos (mul_pos hy hvv) (hA.2 v hv0 hker)
      _ = _ := by ring

omit hsymm hA

/-- In a space of dimension `n + 1` adapted completed data lie in the last class of the filtration
by index. -/
theorem IsAdapted.isInFiltration {H : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    {T : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ}
    {ω : (Fin (n + 1) → ℝ) →L[ℝ] ℝ} (hsymm : ∀ v z, H v z = H z v) (hA : IsAdapted H T ω)
    {w : Fin (n + 1) → Fin (n + 1) → ℝ} (hw : IsCompleted H ω w)
    (slope : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) :
    (CriticalData.mk (fun v z ↦ H v z) (fun v ↦ T v v v) slope w).IsInFiltration (n + 2) :=
  (CriticalData.isInFiltration_succ _).2 (hA.isAllowed hsymm hw slope)

/-- Completion is convex in the covectors. -/
theorem convex_setOf_isCompleted : Convex ℝ {w | IsCompleted H ω w} := by
  intro w hw w' hw' a b ha hb hab j q r r' u hu0 hu R R' hR hR' hqr
  have h := hw j q r r' u hu0 hu R R' hR hR' hqr
  have h' := hw' j q r r' u hu0 hu R R' hR hR' hqr
  have e : ∀ p, ω u * ((a • w + b • w') p ⬝ᵥ R *ᵥ u) =
      a * (ω u * (w p ⬝ᵥ R *ᵥ u)) + b * (ω u * (w' p ⬝ᵥ R *ᵥ u)) := fun p ↦ by
    simp [add_dotProduct, smul_dotProduct]
    ring
  simp only [e]
  refine lt_of_le_of_lt (Finset.sum_le_sum
    (g := fun p ↦ a * |ω u * (w p ⬝ᵥ R *ᵥ u)| + b * |ω u * (w' p ⬝ᵥ R *ᵥ u)|)
    fun p _ ↦ (abs_add_le _ _).trans_eq
      (by rw [abs_mul a, abs_mul b, abs_of_nonneg ha, abs_of_nonneg hb])) ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    simpa [hab] using h'
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha')
      (mul_le_mul_of_nonneg_left h'.le hb)

set_option maxSynthPendingDepth 3 in
/-- **Completion is open** in the data and the covectors. -/
theorem isOpen_setOf_isCompleted :
    IsOpen {z : FlagJet n × (Fin n → Fin n → ℝ) | IsCompleted z.1.1 z.1.2.2 z.2} := by
  simp only [IsCompleted, ofPred_forall]
  refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun q ↦
    isOpen_iInter_of_finite fun r ↦ isOpen_iInter_of_finite fun r' ↦ ?_
  simp only [← ofPred_forall]
  refine isOpen_setOf_forall_ne_zero (p := fun (z : FlagJet n × (Fin n → Fin n → ℝ)) u ↦
    IsFlagVector z.1.1 j q u → ∀ R R', IsNegativeProjection (formMatrix z.1.1) r R →
      IsNegativeProjection (formMatrix z.1.1) r' R' → (q : ℕ) < r →
      ∑ p ∈ {p : Fin n | (p : ℕ) < r' ∧ p ≠ q}, |z.1.2.2 u * (z.2 p ⬝ᵥ R *ᵥ u)| <
        z.1.2.2 u * (z.2 q ⬝ᵥ R *ᵥ u)) ?_ fun z u c hc h hu R R' hR hR' hqr ↦ ?_
  · refine isOpen_iff_mem_nhds.2 fun ⟨z₀, u₀⟩ h₀ ↦ ?_
    have hcl : IsClosed {y : (FlagJet n × (Fin n → Fin n → ℝ)) × (Fin n → ℝ) |
        IsFlagVector y.1.1.1 j q y.2} := by
      simp only [IsFlagVector, ofPred_and]
      have c₁ : Continuous fun y : (FlagJet n × (Fin n → Fin n → ℝ)) × (Fin n → ℝ) ↦ y.1.1.1 := by
        fun_prop
      refine .inter ((isClosed_setOf_isPivot (j : ℕ)).preimage (f := fun y :
          (FlagJet n × (Fin n → Fin n → ℝ)) × (Fin n → ℝ) ↦ (y.1.1, y.2)) (by fun_prop))
        (.inter (isClosed_le (α := ℝ)
          (f := fun y : (FlagJet n × (Fin n → Fin n → ℝ)) × (Fin n → ℝ) ↦
          y.1.1.1 y.2 y.2) (by fun_prop) continuous_const) (.inter ?_ ?_))
      · refine isOpen_compl_iff.1 ?_
        convert (isOpen_setOf_lt_posIndex (n := n) j q).preimage c₁.neg using 1
        ext y
        simp only [mem_compl_iff, mem_ofPred_eq, mem_preimage, not_le]
        rfl
      · rcases lt_or_ge (j : ℕ) q with hjq | hjq
        · convert isClosed_empty using 1
          exact eq_empty_of_forall_notMem fun y hy ↦ by
            simp only [mem_ofPred_eq] at hy
            omega
        · refine isOpen_compl_iff.1 ?_
          convert (isOpen_setOf_lt_posIndex (n := n) (j + 1) (j - q)).preimage c₁ using 1
          ext y
          simp only [mem_compl_iff, mem_ofPred_eq, mem_preimage]
          omega
    have hcm : Continuous fun y : (FlagJet n × (Fin n → Fin n → ℝ)) × (Fin n → ℝ) ↦
        formMatrix y.1.1.1 :=
      continuous_matrix fun i l ↦ by simp only [formMatrix, Matrix.of_apply]; fun_prop
    by_cases hf : IsFlagVector z₀.1.1 j q u₀
    swap
    · exact mem_of_superset (hcl.isOpen_compl.mem_nhds (x := (z₀, u₀)) hf)
        fun y hy hy' ↦ absurd hy' hy
    by_cases hex : ∃ R', IsNegativeProjection (formMatrix z₀.1.1) r' R'
    swap
    · refine mem_of_superset (eventually_forall_isNegativeProjection (r := (r' : ℕ))
        hcm.continuousAt (R := fun _ _ ↦ False) fun P hP ↦ absurd ⟨P, hP⟩ hex) ?_
      exact fun y hy _ _ R' _ hR' _ ↦ (hy R' hR').elim
    obtain ⟨R', hR'⟩ := hex
    by_cases hqr : (q : ℕ) < r
    swap
    · exact Eventually.of_forall fun y _ _ _ _ _ h ↦ absurd h hqr
    have hev := eventually_forall_isNegativeProjection (r := (r : ℕ)) (hcm.continuousAt
      (x := (z₀, u₀))) (R := fun y R ↦ ∑ p ∈ {p : Fin n | (p : ℕ) < r' ∧ p ≠ q},
        |y.1.1.2.2 y.2 * (y.1.2 p ⬝ᵥ R *ᵥ y.2)| < y.1.1.2.2 y.2 * (y.1.2 q ⬝ᵥ R *ᵥ y.2))
      fun R hR ↦ ContinuousAt.eventually_lt (by fun_prop) (by fun_prop)
        (h₀ hf R R' hR hR' hqr)
    exact mem_of_superset hev fun y hy _ R _ hR _ _ ↦ hy R hR
  · have hu' : IsFlagVector z.1.1 j q u := by
      refine ⟨(isPivot_smul_iff hc).1 hu.1, ?_, hu.2.2⟩
      have := hu.2.1
      simp only [map_smul, _root_.smul_apply, smul_eq_mul, ← mul_assoc] at this
      exact nonpos_of_mul_nonpos_right this (mul_self_pos.2 hc)
    have := mul_lt_mul_of_pos_left (h hu' R R' hR hR' hqr) (sq_pos_of_ne_zero hc)
    rw [Finset.mul_sum] at this
    refine lt_of_eq_of_lt (Finset.sum_congr rfl fun p _ ↦ ?_) (this.trans_eq ?_)
    · simp only [map_smul, smul_eq_mul, mulVec_smul, dotProduct_smul]
      rw [show c * z.1.2.2 u * (c * (z.2 p ⬝ᵥ R *ᵥ u)) =
        c ^ 2 * (z.1.2.2 u * (z.2 p ⬝ᵥ R *ᵥ u)) by ring, abs_mul, abs_of_nonneg (sq_nonneg c)]
    · simp only [map_smul, smul_eq_mul, mulVec_smul, dotProduct_smul]
      ring

end CobordismGeneral.FramedFunctions
