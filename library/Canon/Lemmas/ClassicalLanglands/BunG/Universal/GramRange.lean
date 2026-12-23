/-
The Gram matrix of generating sections of a self-dual bundle of a torsor.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Gram
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# The range of a Gram matrix

Let sections `v i` generate the bundle of rows of a self-paired comatrix and let `G` be their Gram
matrix. Over the torsor the matrix `V` of the sections has a left inverse, and `G` is the product
of `V` and the transpose of a permutation of `V`. So its minors of the size of the bundle generate
the unit ideal and the larger ones vanish. On the overlap of two charts the two matrices of
sections of a twist `m` differ by the power `2 m` of the coordinate.

* `HopfAlgebra.AffineTorsor.span_det_gram_eq_top`,
  `HopfAlgebra.AffineTorsor.det_gram_submatrix_eq_zero`: the minors.
* `ClassicalLanglands.BunG.TwoChartTorsor.IsGram.map_res`: the relation on the overlap.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor)

universe u

namespace Matrix

/-- The determinant of a product of an `n × a` and an `a × n` matrix is a combination of the
minors of the second. -/
theorem det_mul_eq_sum_minors {B : Type*} [CommRing B] {n a : ℕ} (W : Matrix (Fin n) (Fin a) B)
    (V : Matrix (Fin a) (Fin n) B) :
    (W * V).det = ∑ f : Fin n → Fin a, (∏ l, W l (f l)) * (V.submatrix f id).det := by
  classical
  have h : W * V = fun l ↦ ∑ i, W l i • V i := by
    ext l j
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [h]
  refine ((detRowAlternating (R := B) (n := Fin n)).toMultilinearMap.map_sum
    fun l i ↦ W l i • V i).trans (Finset.sum_congr rfl fun f _ ↦ ?_)
  exact (detRowAlternating (R := B) (n := Fin n)).toMultilinearMap.map_smul_univ
    (fun l ↦ W l (f l)) (fun l ↦ V (f l))

/-- A product through a smaller index set has determinant zero. -/
theorem det_mul_eq_zero_of_succ {B : Type*} [CommRing B] {n : ℕ}
    (V : Matrix (Fin (n + 1)) (Fin n) B) (U : Matrix (Fin n) (Fin (n + 1)) B) :
    (V * U).det = 0 := by
  let V' : Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
    Matrix.of fun i l ↦ Fin.lastCases 0 (V i) l
  let U' : Matrix (Fin (n + 1)) (Fin (n + 1)) B :=
    Matrix.of fun l j ↦ Fin.lastCases 0 (fun l ↦ U l j) l
  have h : V * U = V' * U' := by
    ext i j
    simp [V', U', Matrix.mul_apply, Fin.sum_univ_castSucc]
  rw [h, det_mul, det_eq_zero_of_column_eq_zero (A := V') (Fin.last n) (by simp [V']), zero_mul]

end Matrix

namespace HopfAlgebra.AffineTorsor

variable {k H B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  {n a : ℕ} {c : Fin n → Fin n → H} (P : AffineTorsor k H B) (v : Fin a → P.rows c)

/-- Over the torsor the matrix of generating sections has a left inverse. -/
theorem exists_inverse_rows (hc : FDComod.IsComatrix (k := k) c)
    (hv : Submodule.span B (Set.range v) = ⊤) :
    ∃ W : Matrix (Fin n) (Fin a) P, W * Matrix.of (fun i l ↦ (v i : Fin n → P) l) = 1 := by
  classical
  let V : Matrix (Fin a) (Fin n) P := Matrix.of fun i l ↦ (v i : Fin n → P) l
  have hmem : ∀ y : P.rows c, (y : Fin n → P) ∈ LinearMap.range V.vecMulLinear := fun y ↦ by
    have hy : y ∈ Submodule.span B (Set.range v) := hv ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨Pi.single i 1, (Matrix.single_one_vecMul i V).trans rfl⟩
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul b y _ hy =>
      rw [Submodule.coe_smul, ← algebraMap_smul P b (y : Fin n → P)]
      exact Submodule.smul_mem _ _ hy
  have htop : ∀ z : P ⊗[B] P.isAlgebraCoaction.equivariantRows c P.isTorsor.isInvariantOver,
      P.isTorsor.rowsMap c z ∈ LinearMap.range V.vecMulLinear :=
    fun z ↦ by
      induction z using TensorProduct.induction_on with
      | zero => rw [map_zero]; exact zero_mem _
      | add y z hy hz => rw [map_add]; exact add_mem hy hz
      | tmul x y =>
        exact (P.isTorsor.rowsMap_tmul x y).symm ▸ Submodule.smul_mem _ x (hmem y)
  have h : ∀ l, ∃ w : Fin a → P, Matrix.vecMul w V = Pi.single l 1 := fun l ↦ by
    obtain ⟨z, hz⟩ := (P.isTorsor.bijective_rowsMap hc).2 (Pi.single l 1)
    obtain ⟨w, hw⟩ := htop z
    exact ⟨w, hw.trans hz⟩
  choose w hw using h
  refine ⟨Matrix.of w, Matrix.ext fun l j ↦ ?_⟩
  rw [Matrix.one_apply]
  exact (congrFun (hw l) j).trans (by simp [Pi.single_apply, eq_comm])

variable {P v} {σ : Equiv.Perm (Fin n)} {G : Matrix (Fin a) (Fin a) B}
  (hG : ∀ i j, algebraMap B P (G i j) = ∑ l, (v i : Fin n → P) l * (v j : Fin n → P) (σ l))

include hG

/-- Over the torsor a Gram matrix is the matrix of the sections times a permutation of its
transpose. -/
theorem map_gram_eq_mul :
    G.map (algebraMap B P) = Matrix.of (fun i l ↦ (v i : Fin n → P) l) *
      Matrix.of (fun l j ↦ (v j : Fin n → P) (σ l)) :=
  Matrix.ext fun i j ↦ (hG i j).trans rfl

omit hG in
/-- A left inverse of the matrix of sections gives a right inverse of its permuted transpose. -/
theorem exists_inverse_paired (hc : FDComod.IsComatrix (k := k) c)
    (hv : Submodule.span B (Set.range v) = ⊤) :
    ∃ W' : Matrix (Fin a) (Fin n) P, Matrix.of (fun l j ↦ (v j : Fin n → P) (σ l)) * W' = 1 := by
  obtain ⟨W, hW⟩ := P.exists_inverse_rows v hc hv
  refine ⟨Matrix.of fun j l ↦ W (σ l) j, Matrix.ext fun l l' ↦ ?_⟩
  have h := congrFun (congrFun hW (σ l')) (σ l)
  simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm, σ.injective.eq_iff, eq_comm] using h

variable (hc : FDComod.IsComatrix (k := k) c) (hv : Submodule.span B (Set.range v) = ⊤)

include hc hv

/-- The minors of the size of the bundle of a Gram matrix of generating sections generate the
unit ideal. -/
theorem span_det_gram_eq_top :
    Ideal.span (Set.range fun fg : (Fin n → Fin a) × (Fin n → Fin a) ↦
      (G.submatrix fg.1 fg.2).det) = ⊤ := by
  classical
  have := P.isTorsor.faithfullyFlat
  obtain ⟨W, hW⟩ := P.exists_inverse_rows v hc hv
  obtain ⟨W', hW'⟩ := exists_inverse_paired (σ := σ) hc hv
  set J := Ideal.span (Set.range fun fg : (Fin n → Fin a) × (Fin n → Fin a) ↦
      (G.submatrix fg.1 fg.2).det)
  set V := Matrix.of fun i l ↦ (v i : Fin n → P) l
  set U := Matrix.of fun l j ↦ (v j : Fin n → P) (σ l)
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := P) J, Ideal.comap_eq_top_iff,
    Ideal.eq_top_iff_one, show (1 : P) = (W * V).det * (W'.transpose * U.transpose).det by
      rw [hW, ← Matrix.transpose_mul, hW', Matrix.transpose_one, Matrix.det_one, mul_one],
    Matrix.det_mul_eq_sum_minors, Matrix.det_mul_eq_sum_minors, Finset.sum_mul_sum]
  refine Ideal.sum_mem _ fun f _ ↦ Ideal.sum_mem _ fun g _ ↦ ?_
  rw [mul_mul_mul_comm, ← Matrix.det_transpose (U.transpose.submatrix g id), ← Matrix.det_mul]
  have h : V.submatrix f id * (U.transpose.submatrix g id).transpose =
      (G.submatrix f g).map (algebraMap B P) := by
    ext i j
    simp [V, U, Matrix.mul_apply, hG]
  rw [h, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨(f, g), rfl⟩))

omit hc hv in
/-- The minors of a Gram matrix larger than the bundle vanish. -/
theorem det_gram_submatrix_eq_zero (f g : Fin (n + 1) → Fin a) : (G.submatrix f g).det = 0 := by
  have := P.isTorsor.faithfullyFlat
  refine FaithfulSMul.algebraMap_injective B P ?_
  rw [map_zero, RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map,
    map_gram_eq_mul hG, Matrix.submatrix_mul _ _ f id g Function.bijective_id]
  exact Matrix.det_mul_eq_zero_of_succ _ _

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R] {n : ℕ}
  {c : Fin n → Fin n → H} {a : ℕ} {T : TwoChartTorsor H C R} {σ : Equiv.Perm (Fin n)} {m : ℤ}
  {v : Fin a → T.P₀.rows c × T.P₁.rows c} {G₀ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₀)}
  {G₁ : Matrix (Fin a) (Fin a) (R ⊗[k] C.A₁)}

/-- The Gram matrices of sections of the twist by `m` differ on the overlap by the power `2 m` of
the coordinate. -/
theorem IsGram.map_res (hG : T.IsGram σ v G₀ G₁) (hv : ∀ i, v i ∈ T.sections c m) (i j : Fin a) :
    C.res₀ R (G₀ i j) = (↑(C.coord R ^ (2 * m)) : R ⊗[k] C.A) * C.res₁ R (G₁ i j) := by
  have := T.P.isTorsor.faithfullyFlat
  refine FaithfulSMul.algebraMap_injective (R ⊗[k] C.A) T.P ?_
  set u : R ⊗[k] C.A := ↑(C.coord R ^ m) with hu
  have hsec : ∀ i l, T.ι₀.toAlgHom (((v i).1 : Fin n → T.P₀) l) =
      algebraMap (R ⊗[k] C.A) T.P u * T.ι₁.toAlgHom (((v i).2 : Fin n → T.P₁) l) := fun i l ↦ by
    have h := congrFun (congrArg Subtype.val (sub_eq_zero.1 (LinearMap.mem_ker.1 (hv i)))) l
    simpa [AffineTorsor.Hom.mapRows, Algebra.smul_def, hu] using h
  have h₀ : algebraMap (R ⊗[k] C.A) T.P (C.res₀ R (G₀ i j)) =
      T.ι₀.toAlgHom (algebraMap _ T.P₀ (G₀ i j)) := (T.ι₀.map_algebraMap _).symm
  have h₁ : algebraMap (R ⊗[k] C.A) T.P (C.res₁ R (G₁ i j)) =
      T.ι₁.toAlgHom (algebraMap _ T.P₁ (G₁ i j)) := (T.ι₁.map_algebraMap _).symm
  rw [two_mul, zpow_add, Units.val_mul, ← hu, map_mul, map_mul, h₀, h₁, hG.1, hG.2, map_sum,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, map_mul, hsec, hsec]
  ring

end ClassicalLanglands.BunG.TwoChartTorsor
