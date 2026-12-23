/-
Windows of lattices spanned by columns, and their orthogonals.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Band

/-!
# Column spans in windows

For a matrix `A` with inverse `A'`, both with poles of order at most `N`, the truncations of the
vectors `tⁱ A e_b` span the window of the lattice `A k⟦t⟧^n`; the vectors orthogonal to this span
for the residue pairing, which reverses the degrees of the window, form that of the dual lattice.

## Main results

* `LaurentSeries.mem_span_truncatedColumns_iff`: the span.
* `LaurentSeries.forall_dotProduct_truncatedColumns_iff`: its orthogonal.
-/

noncomputable section

open Matrix

namespace LaurentSeries

variable {k : Type*} [Field k] {n : ℕ}

/-- The truncation of `tⁱ A e_b` to the window. -/
def truncatedColumn (N : ℕ) (A : Matrix (Fin n) (Fin n) (LaurentSeries k)) (bi : Fin n × ℕ) :
    Fin n × Fin (2 * N) → k :=
  fun p => (A p.1 bi.1).coeff ((p.2 : ℤ) - N - bi.2)

/-- The span of the truncated columns is the window of the lattice. -/
theorem mem_span_truncatedColumns_iff {N : ℕ} {A A' : Matrix (Fin n) (Fin n) (LaurentSeries k)}
    (h : A * A' = 1) (h' : A' * A = 1) (hA : ∀ i j, A i j ∈ degreeGE (-N : ℤ))
    (hA' : ∀ i j, A' i j ∈ degreeGE (-N : ℤ)) {y : Fin n × Fin (2 * N) → k} :
    y ∈ Submodule.span k (Set.range (truncatedColumn N A)) ↔ A' *ᵥ windowVec N y ∈ bound 0 := by
  constructor
  · intro hy
    have hband : InBand N ((bound 0 : Submodule k (Fin n → LaurentSeries k)).comap
        (mulVecLinear A')) := by
      refine ⟨fun v hv => mulVec_mem_bound hA' (by omega) hv, fun v hv => ?_⟩
      have h1 := mulVec_mem_bound hA (q := (-N : ℤ)) (by omega) (Submodule.mem_comap.1 hv)
      rwa [mulVecLinear_apply, Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at h1
    suffices hle : Submodule.span k (Set.range (truncatedColumn N A)) ≤
        bandWindow N ((bound 0 : Submodule k (Fin n → LaurentSeries k)).comap
          (mulVecLinear A')) from hle hy
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨b, i⟩, rfl⟩
    let v : Fin n → LaurentSeries k := A *ᵥ Pi.single b (HahnSeries.single (i : ℤ) (1 : k))
    have hv : A' *ᵥ v ∈ bound 0 := by
      rw [Matrix.mulVec_mulVec, h', Matrix.one_mulVec]
      intro l m hm
      rcases eq_or_ne l b with rfl | hl
      · rw [Pi.single_eq_same]
        exact HahnSeries.coeff_single_of_ne (by omega)
      · simp [Pi.single_eq_of_ne hl]
    have h2 := (hband.mem_iff.1 (Submodule.mem_comap.2 ((mulVecLinear_apply A' v).symm ▸ hv))).2
    have h3 : truncate N v = truncatedColumn N A (b, i) := funext fun p => by
      simp [v, truncate, truncatedColumn, Matrix.mulVec_single, HahnSeries.coeff_single_mul]
    exact h3 ▸ h2
  · intro hy
    set u : Fin n → LaurentSeries k := A' *ᵥ windowVec N y with hu
    have hz : ∀ q : Fin n × Fin (2 * (2 * N)), (q.2 : ℕ) < 2 * N →
        truncate (2 * N) u q = 0 := fun q hq => hy q.1 _ (by omega)
    have hlow : u ∈ bound (-(2 * N : ℕ) : ℤ) := bound_anti (by omega) hy
    have hdec : y = windowMatrix (2 * N) N A *ᵥ truncate (2 * N) u +
        truncate N (A *ᵥ (u - windowVec (2 * N) (truncate (2 * N) u))) := by
      rw [windowMatrix_mulVec, mulVecLinear_apply, ← map_add, ← Matrix.mulVec_add,
        add_sub_cancel, hu, Matrix.mulVec_mulVec, h, Matrix.one_mulVec, truncate_windowVec]
    have htail : truncate N (A *ᵥ (u - windowVec (2 * N) (truncate (2 * N) u))) = 0 :=
      funext fun p => mulVec_mem_bound hA (q := (N : ℤ)) (by omega)
        (sub_windowVec_truncate_mem hlow) p.1 _ (by omega)
    rw [hdec, htail, add_zero]
    have hsum : windowMatrix (2 * N) N A *ᵥ truncate (2 * N) u =
        ∑ q, truncate (2 * N) u q • fun p => windowMatrix (2 * N) N A p q :=
      funext fun p => by simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum]
    refine sum_mem fun q _ => ?_
    rcases lt_or_ge (q.2 : ℕ) (2 * N) with hq | hq
    · rw [hz q hq, zero_smul]
      exact zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(q.1, (q.2 : ℕ) - 2 * N), ?_⟩)
      funext p
      simp only [truncatedColumn, windowMatrix, Matrix.of_apply]
      congr 1
      omega

/-- The orthogonal of the truncated columns, read backwards, is the window of the dual lattice. -/
theorem forall_dotProduct_truncatedColumns_iff {N : ℕ}
    {A : Matrix (Fin n) (Fin n) (LaurentSeries k)} {z : Fin n × Fin (2 * N) → k} :
    (∀ bi, ∑ p, truncatedColumn N A bi p * z (p.1, p.2.rev) = 0) ↔
      Aᵀ *ᵥ windowVec N z ∈ bound 0 := by
  have key : ∀ b (i : ℕ), ∑ p, truncatedColumn N A (b, i) p * z (p.1, p.2.rev) =
      ((Aᵀ *ᵥ windowVec N z) b).coeff (-1 - i) := by
    intro b i
    simp only [windowVec, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Finset.mul_sum, HahnSeries.coeff_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Fintype.sum_equiv Fin.revPerm _ _ fun s => ?_
    rw [HahnSeries.coeff_mul_single, Fin.revPerm_apply, truncatedColumn]
    congr 2
    have := Fin.val_rev s
    dsimp only
    omega
  refine ⟨fun h b m hm => ?_, fun h bi => (key _ _).trans (h _ _ (by omega))⟩
  have h1 := (key b (-1 - m).toNat).symm.trans (h (b, (-1 - m).toNat))
  rwa [show -1 - (((-1 - m).toNat : ℕ) : ℤ) = m by omega] at h1

end LaurentSeries

end
