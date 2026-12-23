import Canon.Lemmas.ComplementaryLemmas.PresentationIdeal.TraceClosure
import Canon.Lemmas.ComplementaryLemmas.PresentationIdeal.WordSubstitution

/-!
# Generators of the ideal of a presented group in the invariant matrices

Over a field of characteristic zero, an invariant matrix of polynomials whose entries are in the
ideal of the representation scheme of a presented group is obtained from the matrices `det A_i - 1`
and `w(A) - 1`, for the generators `i` and the relators `w`, by addition, by multiplication by
invariant matrices and by taking traces.
-/

open Matrix MvPolynomial Skein Published3.CharacterVariety

namespace ComplementaryLemmas.PresentationIdeal

section Ring

variable {R : Type*} [CommRing R] {n : ℕ} {I : Type*} {g : GL (Fin n) R}

/-- A scalar matrix is invariant if the scalar is. -/
theorem polyMatrixConjAction_smul_one {p : MvPolynomial (I × Fin n × Fin n) R}
    (hp : polyConjAction R n I g p = p) :
    polyMatrixConjAction R n I g (p • 1) = p • (1 : Matrix (Fin n) (Fin n) _) := by
  rw [polyMatrixConjAction_eq_iff, Matrix.map_smul' _ _ _ (map_mul _),
    Matrix.map_one _ (map_zero _) (map_one _), hp, Matrix.mul_smul, Matrix.smul_mul, mul_one,
    Units.inv_mul]

variable {M N : Matrix (Fin n) (Fin n) (MvPolynomial (I × Fin n × Fin n) R)}

/-- The trace of an invariant matrix is invariant. -/
theorem polyConjAction_trace (hM : polyMatrixConjAction R n I g M = M) :
    polyConjAction R n I g M.trace = M.trace := by
  rw [AddMonoidHom.map_trace (polyConjAction R n I g), polyMatrixConjAction_eq_iff.1 hM,
    trace_mul_cycle, Units.mul_inv, one_mul]

/-- The determinant of an invariant matrix is invariant. -/
theorem polyConjAction_det (hM : polyMatrixConjAction R n I g M = M) :
    polyConjAction R n I g M.det = M.det := by
  rw [AlgHom.map_det, AlgHom.mapMatrix_apply, polyMatrixConjAction_eq_iff.1 hM, det_mul_right_comm,
    Units.inv_mul, one_mul]

/-- A product of invariant matrices is invariant. -/
theorem polyMatrixConjAction_mul (hM : polyMatrixConjAction R n I g M = M)
    (hN : polyMatrixConjAction R n I g N = N) :
    polyMatrixConjAction R n I g (M * N) = M * N := by
  rw [polyMatrixConjAction_eq_iff] at hM hN ⊢
  rw [Matrix.map_mul, hM, hN]
  simp only [mul_assoc, Units.mul_inv_cancel_left]

/-- A difference of invariant matrices is invariant. -/
theorem polyMatrixConjAction_sub (hM : polyMatrixConjAction R n I g M = M)
    (hN : polyMatrixConjAction R n I g N = N) :
    polyMatrixConjAction R n I g (M - N) = M - N := by
  rw [polyMatrixConjAction_eq_iff] at hM hN ⊢
  rw [Matrix.map_sub _ (map_sub _), hM, hN, Matrix.mul_sub, Matrix.sub_mul]

/-- The generic matrices are invariant. -/
theorem generatorMatrix_invariant (i : I) (g : GL (Fin n) R) :
    polyMatrixConjAction R n I g (generatorMatrix R n i) = generatorMatrix R n i := by
  have h1 := polyMatrixConjAction_wordMatrix (n := n) g [(i, true)]
  simpa [wordMatrix] using h1

end Ring

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {I : Type*} {rels : Set (FreeGroup I)}

/-- **Generators of the ideal of a presented group.** Let `J` be a group of matrices of polynomials
which is stable under multiplication by invariant matrices, and which contains the scalar matrix of
the trace of each of its members. If `J` contains the matrices `det A_i - 1` and `w(A) - 1` for the
generators `i` and the relators `w`, then it contains every invariant matrix whose entries are in
the ideal of the representation scheme. -/
theorem mem_of_entries_mem {M : Matrix (Fin n) (Fin n) (MvPolynomial (I × Fin n × Fin n) K)}
    (hM : ∀ g, polyMatrixConjAction K n I g M = M)
    (hentry : ∀ i j, M i j ∈ representationIdeal K n rels)
    {J : AddSubgroup (Matrix (Fin n) (Fin n) (MvPolynomial (I × Fin n × Fin n) K))}
    (hl : ∀ N, (∀ g, polyMatrixConjAction K n I g N = N) → ∀ x ∈ J, N * x ∈ J)
    (hr : ∀ N, (∀ g, polyMatrixConjAction K n I g N = N) → ∀ x ∈ J, x * N ∈ J)
    (ht : ∀ x ∈ J, x.trace • (1 : Matrix (Fin n) (Fin n) _) ∈ J)
    (hdet : ∀ i : I, ((generatorMatrix K n i).det - 1) • (1 : Matrix (Fin n) (Fin n) _) ∈ J)
    (hrel : ∀ w, FreeGroup.mk w ∈ rels → wordMatrix K n w - 1 ∈ J) : M ∈ J := by
  let P := MvPolynomial (I × Fin n × Fin n) K
  let G : Submonoid (Matrix (Fin n) (Fin n) P) :=
    { carrier := {N | ∀ g, polyMatrixConjAction K n I g N = N}
      mul_mem' := fun hM hN g ↦ polyMatrixConjAction_mul (hM g) (hN g)
      one_mem' := fun g ↦ polyMatrixConjAction_wordMatrix g [] }
  have hsmul : ∀ p : P, (∀ g, polyConjAction K n I g p = p) → ∀ x ∈ J, p • x ∈ J := by
    intro p hp x hx
    rw [← one_mul x, ← Matrix.smul_mul]
    exact hl _ (fun g ↦ polyMatrixConjAction_smul_one (hp g)) x hx
  let J' : Submodule K (Matrix (Fin n) (Fin n) P) :=
    { J with
      smul_mem' := fun c x hx ↦ by
        have h1 : c • x = (algebraMap K P c) • x := (algebraMap_smul P c x).symm
        rw [h1]
        exact hsmul _ (fun g ↦ AlgHom.commutes _ _) x hx }
  let r : I ⊕ {w : List (I × Bool) // FreeGroup.mk w ∈ rels} → Matrix (Fin n) (Fin n) P :=
    Sum.elim (fun i ↦ ((generatorMatrix K n i).det - 1) • 1) fun w ↦ wordMatrix K n w.1 - 1
  have hrinv : ∀ i g, polyMatrixConjAction K n I g (r i) = r i := by
    rintro (i | w) g
    · exact polyMatrixConjAction_smul_one (by
        rw [map_sub, map_one, polyConjAction_det (generatorMatrix_invariant i g)])
    · exact polyMatrixConjAction_sub (polyMatrixConjAction_wordMatrix g w.1)
        (polyMatrixConjAction_wordMatrix g [])
  have hconj : ∀ N : Matrix (Fin n) (Fin n) P, (∀ g, polyMatrixConjAction K n I g N = N) →
      ∀ g : GL (Fin n) K, N.map (polyConjAction K n I g⁻¹) =
        g.1.map (algebraMap K P) * N * (g⁻¹).1.map (algebraMap K P) := by
    intro N hN g
    rw [polyMatrixConjAction_eq_iff.1 (hN g⁻¹), ← map_inv, inv_inv]
    rfl
  refine TraceClosure.mem_of_invariant (J := J') G.subtype r (fun g ↦ polyConjAction K n I g⁻¹) ?_
    (fun g h ↦ hconj _ h.2 g) (fun g i ↦ hconj _ (hrinv i) g) (hconj M hM) (fun i j ↦ ?_) ?_
    (fun h x hx ↦ hl _ h.2 x hx) (fun h x hx ↦ hr _ h.2 x hx) ht
    fun h x hx ↦ hsmul _ (fun g ↦ polyConjAction_trace (h.2 g)) x hx
  · rw [eq_top_iff, ← adjoin_range_X]
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨(⟨generatorMatrix K n x.1, generatorMatrix_invariant x.1⟩, x.2.1, x.2.2), rfl⟩
  · refine Ideal.span_le.2 ?_ (hentry i j)
    rintro _ (⟨l, rfl⟩ | ⟨w, hw, a, b, rfl⟩)
    · exact Ideal.subset_span ⟨(Sum.inl l, i, i), by simp [r]⟩
    · exact Ideal.subset_span ⟨(Sum.inr ⟨w, hw⟩, a, b), rfl⟩
  · rintro (i | w)
    · exact hdet i
    · exact hrel w.1 w.2

end ComplementaryLemmas.PresentationIdeal
