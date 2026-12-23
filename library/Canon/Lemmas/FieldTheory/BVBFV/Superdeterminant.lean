/-
The Berezinian of a change of graded basis is the superdeterminant of its matrix.
-/
import Canon.CategoryTheory.Monoidal.Symmetric.Super
import Canon.Lemmas.FieldTheory.BVBFV.Berezinian
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The Berezinian as a superdeterminant

Two graded bases of a graded space are bases of its direct sum. Numbered with the vectors of even
degree first, the matrix of the change is a supermatrix, and its superdeterminant is the Berezinian
of the change.

## Main result

* `BVBFV.berezinian_eq_matrixBerezinian`
-/

open Module DirectSum

noncomputable section

namespace BVBFV

variable {V : ℤ → Type*} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- A vector of the basis of a direct sum. -/
private theorem basis_apply (e : GradedBasis V) (x : Σ g, Fin (finrank ℝ (V g))) :
    DFinsupp.basis e x = DFinsupp.single x.1 (e x.1 x.2) := by
  refine (DFinsupp.basis e).repr.injective (Finsupp.ext fun y => ?_)
  rw [Basis.repr_self]
  change _ = (e y.1).repr (DFinsupp.single x.1 (e x.1 x.2) y.1) y.2
  by_cases h : x.1 = y.1
  · obtain ⟨g, i⟩ := x
    obtain ⟨g', j⟩ := y
    obtain rfl : g = g' := h
    rw [DFinsupp.single_eq_same, Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    exact if_congr (by simp) rfl rfl
  · rw [DFinsupp.single_eq_of_ne (Ne.symm h), map_zero,
      Finsupp.single_eq_of_ne fun e => h (by rw [e])]
    rfl

/-- An entry of the matrix of a change of graded basis. -/
private theorem toMatrix_apply (e e' : GradedBasis V) (x y : Σ g, Fin (finrank ℝ (V g))) :
    (DFinsupp.basis e).toMatrix (DFinsupp.basis e') x y =
      (e x.1).repr (DFinsupp.single y.1 (e' y.1 y.2) x.1) x.2 := by
  rw [Basis.toMatrix_apply, basis_apply]
  rfl

/-- The determinant of the part of the matrix in some of the degrees. -/
private theorem det_submatrix (e e' : GradedBasis V) (p : ℤ → Prop) [DecidablePred p] {n : ℕ}
    (t : Fin n → Σ g, Fin (finrank ℝ (V g))) (hinj : Function.Injective t)
    (ht : ∀ x, x ∈ Set.range t ↔ p x.1) (r : Finset ℤ) (hr : ∀ g, Nontrivial (V g) → g ∈ r) :
    (((DFinsupp.basis e).toMatrix (DFinsupp.basis e')).submatrix t t).det =
      ∏ g ∈ r with p g, (e g).det (e' g) := by
  have hb : Matrix.BlockTriangular
      (((DFinsupp.basis e).toMatrix (DFinsupp.basis e')).submatrix t t) fun i => (t i).1 :=
    fun i j hij => by
    rw [Matrix.submatrix_apply, toMatrix_apply, DFinsupp.single_eq_of_ne hij.ne', map_zero]
    rfl
  rw [hb.det]
  refine Finset.prod_subset_one_on_sdiff (fun g hg => ?_) (fun g hg => ?_) fun g hg => ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
    exact Finset.mem_filter.2 ⟨hr _ ⟨e _ (t i).2, 0, (e _).ne_zero _⟩, (ht _).1 ⟨i, rfl⟩⟩
  · have : IsEmpty (Fin (finrank ℝ (V g))) := ⟨fun i => by
      obtain ⟨hg, hg'⟩ := Finset.mem_sdiff.1 hg
      obtain ⟨j, hj⟩ := (ht ⟨g, i⟩).2 (Finset.mem_filter.1 hg).2
      exact hg' (Finset.mem_image.2 ⟨j, Finset.mem_univ _, by rw [hj]⟩)⟩
    exact Matrix.det_isEmpty
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
    have hp := (ht _).1 ⟨i, rfl⟩
    choose f hf using fun j : Fin (finrank ℝ (V (t i).1)) => (ht ⟨(t i).1, j⟩).2 hp
    have hf' : Function.Bijective (fun j => (⟨f j, by rw [hf]⟩ : {a // (t a).1 = (t i).1})) := by
      refine ⟨fun a b hab => ?_, fun ⟨a, ha⟩ => ⟨ha ▸ (t a).2, Subtype.ext (hinj ?_)⟩⟩
      · have := congrArg t (congrArg Subtype.val hab)
        rw [hf, hf] at this
        simpa using this
      · rw [hf]
        exact Sigma.ext ha.symm (by simp)
    rw [← Matrix.det_submatrix_equiv_self (Equiv.ofBijective _ hf'), Basis.det_apply]
    congr 1
    ext a b
    simp only [Matrix.submatrix_apply, Equiv.ofBijective_apply, Matrix.toSquareBlock_def,
      Matrix.of_apply]
    rw [hf, hf, toMatrix_apply, DFinsupp.single_eq_same, Basis.toMatrix_apply]

/-- **The Berezinian is the superdeterminant.** Number the vectors of the graded bases `e` and `e'`
with those of even degree first. The Berezinian of the change from `e` to `e'` is that of its
matrix, for every grading that makes the real numbers a commutative superalgebra. -/
theorem berezinian_eq_matrixBerezinian {ℛ : ZMod 2 → Submodule ℝ ℝ} [GradedAlgebra ℛ]
    (h : GradedAlgebra.IsSupercommutative ℛ) (e e' : GradedBasis V) {m n : ℕ}
    (s : Fin m ⊕ Fin n ≃ Σ g, Fin (finrank ℝ (V g))) (hm : ∀ i, Even (s (.inl i)).1)
    (hn : ∀ j, Odd (s (.inr j)).1) :
    berezinian e e' =
      Matrix.berezinian h (((DFinsupp.basis e).toMatrix (DFinsupp.basis e')).submatrix s s) := by
  let _ : CommRing (ℛ 0) := h.evenCommRing
  let φ : ℛ 0 →+* ℝ :=
    { toFun := Subtype.val
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h0 (x : ℝ) : x ∈ ℛ 0 := by
    simpa using (ℛ 0).smul_mem x (SetLike.one_mem_graded ℛ)
  have hdec (x : ℝ) : φ (decompose ℛ x 0) = x := decompose_of_mem_same ℛ (h0 x)
  have hodd (x : ℝ) : (decompose ℛ x 1 : ℝ) = 0 := decompose_of_mem_ne ℛ (h0 x) zero_ne_one
  have hinv (d : ℛ 0) (hd : φ d ≠ 0) : φ (Ring.inverse d) = (φ d)⁻¹ := by
    have hu : IsUnit d := IsUnit.of_mul_eq_one ⟨(φ d)⁻¹, h0 _⟩ (Subtype.ext (mul_inv_cancel₀ hd))
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, Ring.inverse_mul_cancel d hu, map_one]
  let r : Finset ℤ := Finset.univ.image fun a => (s a).1
  have hr (g : ℤ) (hg : Nontrivial (V g)) : g ∈ r := by
    obtain ⟨i⟩ := (e g).index_nonempty
    exact Finset.mem_image.2 ⟨s.symm ⟨g, i⟩, Finset.mem_univ _, by rw [s.apply_symm_apply]⟩
  set M := (DFinsupp.basis e).toMatrix (DFinsupp.basis e')
  have hE : (M.submatrix (s ∘ Sum.inl) (s ∘ Sum.inl)).det = ∏ g ∈ r with Even g, (e g).det (e' g) :=
    det_submatrix e e' _ _ (s.injective.comp Sum.inl_injective) (fun x => by
      obtain ⟨i | j, rfl⟩ := s.surjective x
      · exact iff_of_true ⟨i, rfl⟩ (hm i)
      · exact iff_of_false (fun ⟨i, hi⟩ => Sum.inl_ne_inr (s.injective hi))
          (Int.not_even_iff_odd.2 (hn j))) r hr
  have hO : (M.submatrix (s ∘ Sum.inr) (s ∘ Sum.inr)).det =
      ∏ g ∈ r with ¬ Even g, (e g).det (e' g) :=
    det_submatrix e e' _ _ (s.injective.comp Sum.inr_injective) (fun x => by
      obtain ⟨i | j, rfl⟩ := s.surjective x
      · exact iff_of_false (fun ⟨j, hj⟩ => Sum.inr_ne_inl (s.injective hj)) (not_not.2 (hm i))
      · exact iff_of_true ⟨j, rfl⟩ (Int.not_even_iff_odd.2 (hn j))) r hr
  have hO0 : (M.submatrix (s ∘ Sum.inr) (s ∘ Sum.inr)).det ≠ 0 := by
    rw [hO]
    exact Finset.prod_ne_zero_iff.2 fun g _ h => ((e g).isUnit_det (e' g)).ne_zero h
  have hS : berezinian e e' = (M.submatrix (s ∘ Sum.inl) (s ∘ Sum.inl)).det *
      (M.submatrix (s ∘ Sum.inr) (s ∘ Sum.inr)).det⁻¹ := by
    rw [berezinian_eq_prod e e' hr, hE, hO, ← Finset.prod_inv_distrib,
      ← Finset.prod_filter_mul_prod_filter_not r fun g => Even g]
    congr 1 <;> refine Finset.prod_congr rfl fun g hg => ?_
    · rw [Int.negOnePow_even g (Finset.mem_filter.1 hg).2]
      simp
    · rw [Int.negOnePow_odd g (Int.not_even_iff_odd.1 (Finset.mem_filter.1 hg).2)]
      simp
  have hD : φ (Matrix.det fun i j => decompose ℛ (M (s (.inr i)) (s (.inr j))) 0) =
      (M.submatrix (s ∘ Sum.inr) (s ∘ Sum.inr)).det :=
    (RingHom.map_det φ _).trans (congrArg _ (Matrix.ext fun i j => hdec _))
  rw [hS]
  refine ((map_mul φ _ _).trans (congrArg₂ (· * ·) ?_ ((hinv _ (hD ▸ hO0)).trans
    (congrArg _ hD)))).symm
  refine (RingHom.map_det φ _).trans (congrArg _ (Matrix.ext fun i j => ?_))
  refine (map_sub φ _ _).trans ((congrArg₂ (· - ·) (hdec _) ?_).trans (sub_zero _))
  change ∑ a, ∑ b, (decompose ℛ (M.submatrix s s (.inl i) (.inr a)) 1 : ℝ) * _ * _ = 0
  simp only [hodd, zero_mul, Finset.sum_const_zero]

end BVBFV
