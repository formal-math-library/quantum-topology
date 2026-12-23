import Canon.LanglandsStatement.Satake.Realisation
import Canon.Lemmas.AffineGroup.MatrixEmbedding
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests of matrix realisations

They exist for groups of finite type; a point is determined by its matrices, and these multiply;
the trivial representation does not realise the multiplicative group, the standard character
does.
-/

noncomputable section

universe u

namespace LanglandsStatement.Satake.RealisationTests

open HopfAlgebra

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

/-- An affine group of finite type has a realisation. -/
theorem nonempty_realisation [Algebra.FiniteType k H] : Nonempty (MatrixRealisation k H) := by
  obtain ⟨n, c, hc, hadj⟩ := exists_comatrix_adjoin_eq_top k H
  refine ⟨⟨1, fun _ => n, fun _ => c, fun _ => hc, eq_top_iff.2 ?_⟩⟩
  rw [← hadj]
  refine Algebra.adjoin_mono ?_
  rintro _ ⟨p, rfl⟩
  exact Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨p.1, Set.mem_iUnion.2 ⟨p.2, Or.inl rfl⟩⟩⟩

variable {k H} (ρ : MatrixRealisation k H) {A : Type u} [CommRing A] [Algebra k A]

/-- The matrices of a product are the products. -/
theorem matrix_mul (g h : Points k H A) (j : Fin ρ.count) :
    ρ.matrix (g * h) j = ρ.matrix g j * ρ.matrix h j :=
  map_comatrix_convMul (ρ.isComatrix j) g.val h.val

/-- The matrix of the identity is the identity. -/
theorem matrix_one (j : Fin ρ.count) : ρ.matrix (1 : Points k H A) j = 1 :=
  map_comatrix_convOne (ρ.isComatrix j)

/-- A point is determined by its matrices and those of its inverse. -/
theorem eq_of_matrix_eq {g h : Points k H A} (hm : ∀ j, ρ.matrix g j = ρ.matrix h j)
    (hi : ∀ j a b, g.val.ofConv (antipode k (ρ.coeff j a b)) =
      h.val.ofConv (antipode k (ρ.coeff j a b))) : g = h := by
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext_of_adjoin_eq_top ρ.generates ?_))
  intro x hx
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  obtain ⟨j, a, b, rfl | rfl⟩ := hx
  · exact congrFun (congrFun (hm j) a) b
  · exact hi j a b

/-- The trivial representation of the multiplicative group is not a realisation: every
realisation of a non-trivial group has a coefficient outside the constants. -/
theorem exists_coeff_notMem_bot (ρ : MatrixRealisation k (AddMonoidAlgebra k (ULift.{u} ℤ))) :
    ∃ j a b, ρ.coeff j a b ∉ (⊥ : Subalgebra k (AddMonoidAlgebra k (ULift.{u} ℤ))) := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have h : Algebra.adjoin k (⋃ j, ⋃ a, ⋃ b, ({ρ.coeff j a b, antipode k (ρ.coeff j a b)} :
      Set (AddMonoidAlgebra k (ULift.{u} ℤ)))) ≤ ⊥ := by
    refine Algebra.adjoin_le ?_
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    obtain ⟨j, a, b, rfl | rfl⟩ := hx
    · exact hcon j a b
    · obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hcon j a b)
      refine Algebra.mem_bot.2 ⟨c, ?_⟩
      rw [← hc, Algebra.algebraMap_eq_smul_one, map_smul]
      simp
  rw [ρ.generates] at h
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1
    (h (Algebra.mem_top : AddMonoidAlgebra.single (ULift.up (1 : ℤ)) (1 : k) ∈ ⊤))
  have hc' := congrArg (fun f : AddMonoidAlgebra k (ULift.{u} ℤ) => f.coeff (ULift.up (1 : ℤ))) hc
  simp [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, (show (0 : ULift.{u} ℤ) ≠ ULift.up 1 from fun h => by simpa using congrArg ULift.down h)] at hc'

/-- The standard character alone realises the multiplicative group: `t` and its antipode `t⁻¹`
generate its ring. -/
theorem exists_realisation_standard (k : Type u) [Field k] :
    ∃ ρ : MatrixRealisation k (LaurentPolynomial k), ρ.count = 1 ∧
      ∀ j, ρ.size j = 1 ∧ ∀ a b, ρ.coeff j a b = LaurentPolynomial.T 1 := by
  refine ⟨⟨1, fun _ => 1, fun _ _ _ => LaurentPolynomial.T 1,
    fun _ => ⟨fun i j => ?_, fun i j => ?_⟩, eq_top_iff.2 fun f _ => ?_⟩, rfl,
    fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
  · rw [Fin.sum_univ_one]
    simp [LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T]
  · simp [LaurentPolynomial.T, Subsingleton.elim i j, -LaurentPolynomial.single_eq_C_mul_T]
  · have hinv : antipode k (LaurentPolynomial.T 1 : LaurentPolynomial k) =
        LaurentPolynomial.T (-1) := by
      simp [LaurentPolynomial.T, AddMonoidAlgebra.antipode_single,
        -LaurentPolynomial.single_eq_C_mul_T]
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => exact Subalgebra.add_mem _ (hp trivial) (hq trivial)
    | C_mul_T n a =>
      refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ a) ?_
      rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
      · rw [← mul_one (m : ℤ), ← LaurentPolynomial.T_pow]
        refine Subalgebra.pow_mem _ (Algebra.subset_adjoin ?_) _
        simp
      · rw [← mul_neg_one (m : ℤ), ← LaurentPolynomial.T_pow]
        refine Subalgebra.pow_mem _ (Algebra.subset_adjoin ?_) _
        simp [hinv]

end LanglandsStatement.Satake.RealisationTests

end
