/-
The determinant of the rows of a torsor and a matrix of determinant one.
-/
import Canon.Lemmas.AffineGroup.Torsor.Descent
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Rows of unit determinant

For a torsor `P` over `Spec B` and a comatrix `c` of determinant one the determinant of `n` rows
is an invariant function, hence one of `B`. These volumes satisfy Cramer's rule and generate the
unit ideal.

## Main definitions

* `HopfAlgebra.AffineTorsor.volume`: the determinant of rows, in the base.

## Main results

* `HopfAlgebra.AffineTorsor.Hom.volume_mapRows`.
* `HopfAlgebra.AffineTorsor.volume_smul_eq_sum`: Cramer's rule.
* `HopfAlgebra.AffineTorsor.exists_sum_volume`: the volumes generate the unit ideal.
-/

noncomputable section

open TensorProduct Function

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {n : ℕ} {c : Fin n → Fin n → H} (hdet : (Matrix.of c).det = 1)
  (P : AffineTorsor k H B)

include hdet in
/-- The determinant of rows is a function on the base. -/
theorem exists_algebraMap_eq_det (v : Fin n → P.rows c) :
    ∃ b : B, algebraMap B P b = (Matrix.of fun i j ↦ (v i).1 j).det := by
  refine P.isTorsor.mem_range_algebraMap (RightComodule.mem_invariants.2 ?_)
  let ρ := P.isAlgebraCoaction.relAlgHom P.isTorsor.isInvariantOver
  let ι : P.A →ₐ[k] P.A ⊗[k] H := Algebra.TensorProduct.includeLeft
  let j : H →ₐ[k] P.A ⊗[k] H := Algebra.TensorProduct.includeRight
  have hmat : (Matrix.of fun a b ↦ (v a).1 b).map ρ =
      (Matrix.of fun a b ↦ (v a).1 b).map ι * (Matrix.of c).map j := by
    ext a b
    rw [Matrix.map_apply, Matrix.of_apply, RightComodule.IsAlgebraCoaction.relAlgHom_apply,
      (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 (v a).2 b, Matrix.mul_apply]
    simp [ι, j, Algebra.TensorProduct.tmul_mul_tmul]
  have h := congrArg Matrix.det hmat
  rw [Matrix.det_mul, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, ← AlgHom.mapMatrix_apply,
    ← AlgHom.map_det, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, hdet, map_one, mul_one] at h
  exact h

/-- The **volume** of `n` rows: their determinant, as a function on the base. -/
def volume (v : Fin n → P.rows c) : B :=
  (P.exists_algebraMap_eq_det hdet v).choose

/-- The defining property of the volume. -/
theorem algebraMap_volume (v : Fin n → P.rows c) :
    algebraMap B P (P.volume hdet v) = (Matrix.of fun i j ↦ (v i).1 j).det :=
  (P.exists_algebraMap_eq_det hdet v).choose_spec

/-- The base of a torsor embeds in it. -/
theorem algebraMap_injective : Function.Injective (algebraMap B P) :=
  have := P.isTorsor.faithfullyFlat
  FaithfulSMul.algebraMap_injective B P

variable {P} in
/-- Maps of torsors carry volumes to volumes. -/
theorem Hom.volume_mapRows {φ : B →ₐ[k] B'} {P' : AffineTorsor k H B'} (f : Hom φ P P')
    (v : Fin n → P.rows c) :
    P'.volume hdet (fun i ↦ f.mapRows (v i)) = φ (P.volume hdet v) := by
  apply P'.algebraMap_injective
  rw [algebraMap_volume, ← f.map_algebraMap, algebraMap_volume, AlgHom.map_det]
  rfl

/-- The rows with one replaced are the updated matrix. -/
theorem of_update_eq_updateRow (v : Fin n → P.rows c) (i : Fin n) (w : P.rows c) :
    (Matrix.of fun a b ↦ (update v i w a).1 b) =
      (Matrix.of fun a b ↦ (v a).1 b).updateRow i (w.1) := by
  ext a b
  rcases eq_or_ne a i with rfl | ha <;> simp [*, Matrix.updateRow_apply]

/-- The volume is additive in each row. -/
theorem volume_update_add (v : Fin n → P.rows c) (i : Fin n) (w w' : P.rows c) :
    P.volume hdet (update v i (w + w')) =
      P.volume hdet (update v i w) + P.volume hdet (update v i w') := by
  apply P.algebraMap_injective
  simp only [map_add, algebraMap_volume, of_update_eq_updateRow, Submodule.coe_add,
    Matrix.det_updateRow_add]

/-- The volume is homogeneous in each row. -/
theorem volume_update_smul (v : Fin n → P.rows c) (i : Fin n) (b : B) (w : P.rows c) :
    P.volume hdet (update v i (b • w)) = b * P.volume hdet (update v i w) := by
  apply P.algebraMap_injective
  rw [map_mul, algebraMap_volume, algebraMap_volume, of_update_eq_updateRow,
    of_update_eq_updateRow, Submodule.coe_smul, ← algebraMap_smul P.A b (w.1),
    Matrix.det_updateRow_smul]

/-- The volume vanishes when a row is repeated. -/
theorem volume_update_self_of_ne (v : Fin n → P.rows c) {i j : Fin n} (h : j ≠ i) :
    P.volume hdet (update v i (v j)) = 0 := by
  apply P.algebraMap_injective
  rw [map_zero, algebraMap_volume]
  exact Matrix.det_zero_of_row_eq h (funext fun b ↦ by simp [h])

/-- **Cramer's rule** for rows. -/
theorem volume_smul_eq_sum (v : Fin n → P.rows c) (w : P.rows c) :
    P.volume hdet v • w = ∑ i, P.volume hdet (update v i w) • v i := by
  classical
  refine Subtype.ext (funext fun j ↦ ?_)
  have h := congrFun (Matrix.mulVec_cramer (Matrix.of fun a b ↦ (v a).1 b).transpose w.1) j
  simp only [Matrix.mulVec, dotProduct, Matrix.cramer_transpose_apply, Matrix.transpose_apply,
    Matrix.det_transpose, Pi.smul_apply, smul_eq_mul, Matrix.of_apply] at h
  simp only [Submodule.coe_smul, Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply,
    Algebra.smul_def, Pi.mul_apply, Pi.algebraMap_apply, algebraMap_volume, of_update_eq_updateRow]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

include hdet in
/-- The volumes generate the unit ideal. -/
theorem exists_sum_volume (hc : FDComod.IsComatrix (k := k) c) :
    ∃ (m : ℕ) (b : Fin m → B) (v : Fin m → Fin n → P.rows c),
      ∑ j, b j * P.volume hdet (v j) = 1 := by
  classical
  have := P.isTorsor.faithfullyFlat
  let I : Ideal B := Ideal.span (Set.range (P.volume hdet (c := c)))
  suffices h : I = ⊤ by
    obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      ((Ideal.eq_top_iff_one I).1 h)
    let e := l.support.equivFin
    refine ⟨_, fun j ↦ l (e.symm j), fun j ↦ (e.symm j).1, ?_⟩
    rw [← hl, Finsupp.sum]
    exact (Fintype.sum_equiv e.symm _ (fun a ↦ l a.1 * P.volume hdet a.1) fun _ ↦ rfl).trans
      (Finset.sum_coe_sort l.support fun a ↦ l a * P.volume hdet a)
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := P.A) I, Ideal.comap_eq_top_iff,
    Ideal.eq_top_iff_one]
  have hmem : ∀ v : Fin n → P.rows c,
      (Matrix.of fun i j ↦ (v i).1 j).det ∈ I.map (algebraMap B P) := fun v ↦
    P.algebraMap_volume hdet v ▸ Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨v, rfl⟩)
  choose z hz using fun i : Fin n ↦
    (P.isTorsor.bijective_rowsMap hc).2 (Pi.single i (1 : P.A))
  choose S hS using fun i ↦ TensorProduct.exists_finset (z i)
  have hone : (1 : P.A) = Matrix.detRowAlternating
      fun i ↦ ∑ p : S i, p.1.1 • (p.1.2.1 : Fin n → P.A) := by
    rw [show (fun i ↦ ∑ p : S i, p.1.1 • (p.1.2.1 : Fin n → P.A)) =
        (1 : Matrix (Fin n) (Fin n) P.A) from funext fun i ↦ ?_]
    · exact Matrix.det_one.symm
    rw [Finset.sum_coe_sort (S i) fun p ↦ p.1 • (p.2.1 : Fin n → P.A)]
    refine Eq.trans ?_ ((hz i).trans (funext fun j ↦ by simp [Matrix.one_apply, Pi.single_apply,
      eq_comm]))
    rw [hS i, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ (P.isTorsor.rowsMap_tmul _ _).symm
  rw [hone, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
  refine Ideal.sum_mem _ fun r _ ↦ ?_
  rw [MultilinearMap.map_smul_univ]
  exact Ideal.mul_mem_left _ _ (hmem fun i ↦ (r i).1.2)

end HopfAlgebra.AffineTorsor
