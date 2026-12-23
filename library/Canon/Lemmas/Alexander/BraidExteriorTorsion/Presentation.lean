/-
A square presentation matrix of the Alexander module of a closed braid.
-/
import Canon.Lemmas.Alexander.FoxCrowell
import Canon.Lemmas.Burau.Fox
import Canon.Lemmas.Burau.MultiFox

/-!
# A square presentation matrix of the Alexander module of a closed braid

The group of a closed braid has as many Artin relators as generators, and one relator is
redundant: the free differential of the product of all generators is a row vector of units which
kills the matrix of the relators.  For a homomorphism onto the infinite cyclic group that sends
the generator `q` to `t` the Alexander module is therefore the cokernel of a square matrix whose
determinant is the principal cofactor at `q`.  If all generators go to `t` this is the Alexander
polynomial `Burau.alexander` of the braid up to a unit.  This holds also for links, for which the
determinant may be zero.

* `Matrix.row_mem_span_of_vecMul_eq_zero`: a row with a unit coefficient in a linear relation of
  the rows is redundant.
* `Burau.exists_square_presentation_artinRelator`: the square presentation matrix.
* `Burau.associated_adjugate_multiMatrix_artinRelator_alexander`: the case of equal values.
-/

open LaurentPolynomial

namespace Matrix

variable {R : Type*} [CommRing R] {κ : Type*}

/-- If the rows of a matrix satisfy a linear relation with a unit as coefficient of the row `q`,
that row is a combination of the others. -/
theorem row_mem_span_of_vecMul_eq_zero {ι : Type*} [Fintype ι] (A : Matrix ι κ R) {l : ι → R}
    (hl : l ᵥ* A = 0) (q : ι) (hq : IsUnit (l q)) :
    A q ∈ Submodule.span R (A '' {j | j ≠ q}) := by
  classical
  obtain ⟨u, hu⟩ := hq
  have h2 : l q • A q + ∑ j ∈ Finset.univ.erase q, l j • A j = 0 := by
    rw [Finset.add_sum_erase _ (fun j => l j • A j) (Finset.mem_univ q), ← hl]
    funext t
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  rw [← hu, add_eq_zero_iff_eq_neg] at h2
  have h3 : A q = (↑u⁻¹ : R) • -∑ j ∈ Finset.univ.erase q, l j • A j := by
    rw [← h2, smul_smul, Units.inv_mul, one_smul]
  rw [h3]
  refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_))
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, (Finset.mem_erase.1 hj).1, rfl⟩)

end Matrix

namespace Burau

variable {n : ℕ} {G : Type*} [Group G]

/-- **A square presentation matrix of the Alexander module of a closed braid.**  Let `G` be
presented by the Artin relators of a braid word `w` on `n + 1` strands and let `φ` be a
homomorphism from `G` onto the infinite cyclic group that sends the generator `q` to `t`.  The
Alexander module of `(G, φ)` is the cokernel of a square matrix whose determinant is the principal
cofactor at `q` of the matrix of the free differentials of the relators. -/
theorem exists_square_presentation_artinRelator (w : List (Fin (n + 1 - 1) × Bool))
    (e : PresentedGroup (Set.range (Braid.artinRelator w)) ≃* G) (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (q : Fin (n + 1))
    (hq : φ (e (PresentedGroup.of q)) = Multiplicative.ofAdd 1) :
    ∃ P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[T;T⁻¹],
      P.det = (Alexander.multiMatrix (Braid.artinRelator w) (φ.comp (e.toMonoidHom.comp
        (PresentedGroup.mk (Set.range (Braid.artinRelator w)))))).adjugate q q ∧
      Nonempty (Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]]
        (Fin (n + 1) → ℤ[T;T⁻¹]) ⧸ LinearMap.range P.mulVecLin) := by
  classical
  set π : FreeGroup (Fin (n + 1)) →* G :=
    e.toMonoidHom.comp (PresentedGroup.mk (Set.range (Braid.artinRelator w))) with hπdef
  have hπ := Alexander.surjective_comp_presentedGroup_mk _ e
  have hker := Alexander.ker_comp_presentedGroup_mk _ e
  set χ := φ.comp π with hχdef
  have hχ : ∀ k, χ (Braid.artinRelator w k) = 1 :=
    Alexander.comp_relator_eq_one (Braid.artinRelator w) π φ hker
  set A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[T;T⁻¹] :=
    Alexander.multiMatrix (Braid.artinRelator w) χ with hA
  have hrow : ∀ u, Alexander.laurentRow χ u = Alexander.multiRow χ u := fun u => rfl
  -- the rows are dependent, with a unit at every row
  let l : Fin (n + 1) → ℤ[T;T⁻¹] := fun k => Alexander.multiRow χ (Braid.initialProd (n + 1)
    (n + 1)) k * -AddMonoidAlgebra.single (χ (FreeGroup.of k)).toAdd (1 : ℤ)
  have hl : Matrix.vecMul l A = 0 := by
    have hd : Matrix.vecMul l (Matrix.diagonal fun k : Fin (n + 1) =>
        (-AddMonoidAlgebra.single (-(χ (FreeGroup.of k)).toAdd) (1 : ℤ) : ℤ[T;T⁻¹])) =
        Alexander.multiRow χ (Braid.initialProd (n + 1) (n + 1)) := funext fun k => by
      rw [Matrix.vecMul_diagonal]
      simp only [l]
      rw [mul_assoc, neg_mul_neg, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
        ← AddMonoidAlgebra.one_def, mul_one]
    rw [hA, multiMatrix_artinRelator, ← Matrix.vecMul_vecMul, hd,
      multiRow_initialProd_vecMul_one_sub_foxMatrix w χ hχ]
  have hlq : IsUnit (l q) :=
    ((multiRow_initialProd χ (n + 1) q).1 q.isLt).mul (isUnit_single_one _).neg
  have hspan := A.row_mem_span_of_vecMul_eq_zero hl q hlq
  -- in the place of the relator `q`, the differential of its generator
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[T;T⁻¹] := A.updateRow q (Pi.single q 1)
  have hrange : Alexander.relSubmodule (Braid.artinRelator w) π φ (FreeGroup.of q) =
      LinearMap.range B.transpose.mulVecLin := by
    rw [Matrix.range_mulVecLin, Alexander.relSubmodule, Alexander.laurentRow_of,
      Matrix.col_transpose]
    have hBq : B q = Pi.single q 1 := Matrix.updateRow_self
    have hBi : ∀ i, i ≠ q → B i = A i := fun i hi => Matrix.updateRow_ne hi
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨_ | i, rfl⟩
      · exact Submodule.subset_span ⟨q, hBq⟩
      · show A i ∈ _
        by_cases hi : i = q
        · subst hi
          refine Submodule.span_mono ?_ hspan
          rintro _ ⟨j, hj, rfl⟩
          exact ⟨j, hBi j hj⟩
        · exact Submodule.subset_span ⟨i, hBi i hi⟩
    · rintro _ ⟨i, rfl⟩
      by_cases hi : i = q
      · subst hi
        exact Submodule.subset_span ⟨none, hBq.symm⟩
      · exact Submodule.subset_span ⟨some i, (hBi i hi).symm⟩
  refine ⟨B.transpose, by rw [Matrix.det_transpose, Matrix.adjugate_apply],
    ⟨(Alexander.Module.presentationEquiv (Braid.artinRelator w) π φ
      (FreeGroup.of q) hπ hker hφ hq).trans (Submodule.quotEquivOfEq _ _ hrange)⟩⟩

/-- With every generator of value `t` the principal cofactor at `0` is the Alexander polynomial
of the braid up to a unit. -/
theorem associated_adjugate_multiMatrix_artinRelator_alexander
    (w : List (Fin (n + 1 - 1) × Bool)) :
    Associated ((Alexander.multiMatrix (Braid.artinRelator w)
        (FreeGroup.lift fun _ : Fin (n + 1) => Multiplicative.ofAdd (1 : ℤ))).adjugate 0 0)
      (alexander (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w))) := by
  set β : Braid.BraidGroup (n + 1) := Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w) with hβ
  have hA : Alexander.multiMatrix (Braid.artinRelator w)
      (FreeGroup.lift fun _ : Fin (n + 1) => Multiplicative.ofAdd (1 : ℤ)) =
      (-T (-1) : ℤ[T;T⁻¹]) • (1 - ((rep (tUnit ^ (1 : ℤ)) 1 (n + 1) β :
      (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[T;T⁻¹])ˣ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[T;T⁻¹])) :=
    laurentMatrix_artinRelator 1 w
  rw [hA, Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero]
  have hsub : (((-T (-1) : ℤ[T;T⁻¹]) • (1 - ((rep (tUnit ^ (1 : ℤ)) 1 (n + 1) β :
      (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[T;T⁻¹])ˣ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[T;T⁻¹]))).submatrix Fin.succ Fin.succ).det =
      (-T (-1)) ^ Fintype.card (Fin n) * alex (tUnit ^ (1 : ℤ)) 1 β :=
    Matrix.det_smul _ _
  rw [hsub, zpow_one, alexander_eq]
  exact (associated_unit_mul_left _ _ ((isUnit_T (R := ℤ) (-1)).neg.pow _)).trans
    (associated_unit_mul_left _ _ (isUnit_T _)).symm

end Burau
