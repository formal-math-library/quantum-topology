import Canon.Cluster.CartanCounterpart
import Canon.Lemmas.Checks.CartanMatrix.LieBasisProduct
import Canon.Lemmas.Cluster.FiniteType.CartanBridge
import Canon.Lemmas.FurtherNotions.MathlibLinks.CartanRootSystem
import Canon.Lemmas.RootSystem.ArtinFraction
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis

/-!
# Cartan matrices of finite type are those of semisimple Lie algebras

For Andruskiewitsch and Schneider a matrix is of finite type when it is the Cartan matrix of a
finite-dimensional semisimple Lie algebra.  In the library `Matrix.IsFiniteTypeCartan` asks for a
generalized Cartan matrix with positive principal minors.

## Main statement

* `Checks.CartanMatrix.isFiniteTypeCartan_iff_exists_isSemisimple`
-/

open LieAlgebra LieAlgebra.IsKilling Matrix QuantumGroup FurtherNotions
open FurtherNotions.QuantumGroup.CartanDatum

noncomputable section

namespace Checks.CartanMatrix

universe u v

variable {I : Type u}

section Matrices

variable [Finite I] [DecidableEq I] {A : Matrix I I ℤ}

/-- A principal submatrix of a Cartan matrix of finite type is one. -/
theorem submatrix {J : Type*} [Finite J] [DecidableEq J] (hA : A.IsFiniteTypeCartan) (f : J ↪ I) :
    (A.submatrix f f).IsFiniteTypeCartan := by
  refine ⟨⟨fun i => hA.1.diag _, fun i j hij => hA.1.nonpos _ _ (f.injective.ne hij),
    fun i j => hA.1.eq_zero_iff _ _⟩, fun s => ?_⟩
  have h := hA.2 (s.map f)
  rwa [← Matrix.det_submatrix_equiv_self (s.equivMap f), submatrix_submatrix] at h

/-- The transpose of a Cartan matrix of finite type is one. -/
theorem transpose (hA : A.IsFiniteTypeCartan) : A.transpose.IsFiniteTypeCartan :=
  ⟨⟨hA.1.diag, fun i j hij => hA.1.nonpos j i hij.symm, fun i j => hA.1.eq_zero_iff j i⟩,
    fun s => by rw [← transpose_submatrix, det_transpose]; exact hA.2 s⟩

end Matrices

variable [Fintype I] [DecidableEq I]

/-- The Cartan matrix of a Cartan datum of finite type is of finite type. -/
theorem isFiniteTypeCartan_of_isFiniteType {C : CartanDatum I} (hC : C.IsFiniteType) :
    C.cartan.IsFiniteTypeCartan := by
  refine ⟨⟨C.cartan_diag, C.cartan_nonpos, fun i j => C.cartan_eq_zero_iff i j⟩,
    fun s => Cluster.minors_pos_of_posDef (d := fun i => (C.d i : ℤ))
      (fun i => Int.natCast_pos.2 (C.d_pos i)) ?_ s⟩
  have hdet : ((Matrix.of C.pairing).map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [← Int.cast_det]
    exact_mod_cast hC.det_pairing_ne_zero
  have h := hC.posSemidef_pairing.posDef_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
  rwa [show Matrix.diagonal (fun i => (C.d i : ℤ)) * C.cartan = Matrix.of C.pairing from
    Matrix.ext fun i j => by simp [CartanDatum.pairing]]

/-- A Cartan matrix of finite type is that of a Cartan datum of finite type. -/
theorem exists_cartanDatum {A : Matrix I I ℤ} (hA : A.IsFiniteTypeCartan) :
    ∃ C : CartanDatum I, C.IsFiniteType ∧ C.cartan = A := by
  obtain ⟨d, hd, hsymm⟩ := Cluster.exists_symmetrizer_of_isFiniteType
    (Cluster.cartanMatrixIsFiniteType_of_minors_pos hA.1.diag hA.1.nonpos
      (fun i j => (hA.1.eq_zero_iff i j).1) hA.2)
  let C : CartanDatum I :=
    { cartan := A
      d := fun i => (d i).toNat
      cartan_diag := hA.1.diag
      cartan_nonpos := hA.1.nonpos
      d_pos := fun i => Int.pos_iff_toNat_pos.1 (hd i)
      symm := fun i j => by
        rw [Int.toNat_of_nonneg (hd i).le, Int.toNat_of_nonneg (hd j).le, hsymm] }
  exact ⟨C, CartanDatum.isFiniteType_of_isFiniteTypeCartan hA, rfl⟩

variable (K : Type v) [Field K] [CharZero K] [IsAlgClosed K]

/-- Every Cartan matrix of finite type is that of a system of generators of a semisimple Lie
algebra: a product of the algebras that Geck attaches to the irreducible root systems. -/
theorem exists_lieBasis (n : ℕ) : ∀ (I : Type u) [Fintype I] [DecidableEq I] (A : Matrix I I ℤ),
    A.IsFiniteTypeCartan → Fintype.card I = n →
      ∃ (L : Type (max u v)) (_ : LieRing L) (_ : LieAlgebra K L) (_ : FiniteDimensional K L)
        (_ : HasTrivialRadical K L) (H : LieSubalgebra K L) (b : LieAlgebra.Basis I H),
        b.A = A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro I _ _ A hA hn
    obtain ⟨C, hC, hCA⟩ := exists_cartanDatum (transpose hA)
    by_cases hI : C.IsIndecomposable
    · obtain ⟨i₀⟩ := hI.1
      have : Finite C.roots := hC.finite_roots
      have := Fintype.ofFinite C.roots
      have : Nonempty C.roots := ⟨C.simpleIndex i₀⟩
      have : (hC.rootPairing K).IsIrreducible := hC.isIrreducible_rootPairing_iff.2 hI
      classical
      let b := hC.baseOf (dotProductEquiv K I).toLinearMap (dotProductEquiv_simpleRoot_single K)
      refine ⟨RootPairing.GeckConstruction.lieAlgebra b, inferInstance, inferInstance,
        inferInstance, inferInstance, _,
        LieBasis.reindex (hC.supportEquiv _ (dotProductEquiv_simpleRoot_single K)).symm
          (RootPairing.GeckConstruction.basis b), Matrix.ext fun i j => ?_⟩
      exact (hC.cartanMatrix_baseOf _ (dotProductEquiv_simpleRoot_single K) i j).trans
        (congrFun (congrFun hCA j) i)
    · obtain hI₀ | hI₀ := isEmpty_or_nonempty I
      · let _ : LieRing (Matrix I I K) := LieRing.ofAssociativeRing
        have hL (N : LieSubalgebra K (Matrix I I K)) : N = ⊤ :=
          eq_top_iff.2 fun x _ => Subsingleton.elim 0 x ▸ zero_mem N
        exact ⟨Matrix I I K, inferInstance, LieAlgebra.ofAssociativeAlgebra, inferInstance,
          inferInstance, ⊤,
          { A := A
            h := isEmptyElim
            e := isEmptyElim
            f := isEmptyElim
            cartan_eq_lieSpan := (hL _).symm
            span_ef := hL _
            linInd := linearIndependent_empty_type
            nondegen := Matrix.nondegenerate_iff_det_ne_zero.2 (by simp)
            sl2 := isEmptyElim
            lie_h_h := isEmptyElim
            lie_h_e := isEmptyElim
            lie_h_f := isEmptyElim
            lie_e_f_ne := isEmptyElim }, rfl⟩
      · simp only [CartanDatum.IsIndecomposable, hI₀, true_and, not_forall] at hI
        obtain ⟨S, ⟨s, hs⟩, h0, hSu⟩ := hI
        obtain ⟨t, ht⟩ : ∃ t, t ∉ S := by
          by_contra! h
          exact hSu (Finset.eq_univ_of_forall h)
        have hA0 (i j : I) (hi : i ∈ S) (hj : j ∉ S) : A i j = 0 ∧ A j i = 0 := by
          have h : A j i = 0 := (congrFun (congrFun hCA i) j).symm.trans (h0 i hi j hj)
          exact ⟨(hA.1.eq_zero_iff i j).2 h, h⟩
        obtain ⟨L, _, _, _, _, H, b, hb⟩ := ih _
          (hn ▸ Fintype.card_subtype_lt (p := (· ∈ S)) ht) {i // i ∈ S} _
          (submatrix hA (Function.Embedding.subtype _)) rfl
        obtain ⟨M, _, _, _, _, N, c, hc⟩ := ih _
          (hn ▸ Fintype.card_subtype_lt (p := (· ∉ S)) (not_not.2 hs)) {i // i ∉ S} _
          (submatrix hA (Function.Embedding.subtype _)) rfl
        refine ⟨L × M, inferInstance, inferInstance, inferInstance,
          LieBasis.hasTrivialRadical_prod, _,
          LieBasis.reindex (Equiv.sumCompl (· ∈ S)) (LieBasis.prod b c), ?_⟩
        refine ((Matrix.reindex (Equiv.sumCompl (· ∈ S))
          (Equiv.sumCompl (· ∈ S))).eq_symm_apply).1 (Matrix.ext fun i j => ?_)
        obtain i | i := i <;> obtain j | j := j
        · exact congrFun (congrFun hb i) j
        · exact (hA0 i j i.2 j.2).1.symm
        · exact (hA0 j i j.2 i.2).2.symm
        · exact congrFun (congrFun hc i) j

/-- **Cartan matrices of finite type are those of semisimple Lie algebras.**  Let `K` be an
algebraically closed field of characteristic zero.  A square matrix of integers is a Cartan matrix
of finite type, in the sense of positive principal minors, exactly when it is the Cartan matrix of
a base of the root system of a finite-dimensional semisimple Lie algebra over `K`. -/
theorem isFiniteTypeCartan_iff_exists_isSemisimple (A : Matrix I I ℤ) :
    A.IsFiniteTypeCartan ↔
      ∃ (L : Type (max u v)) (_ : LieRing L) (_ : LieAlgebra K L) (_ : FiniteDimensional K L)
        (_ : IsSemisimple K L) (H : LieSubalgebra K L) (_ : H.IsCartanSubalgebra)
        (b : (rootSystem H).Base) (e : I ≃ b.support),
        ∀ i j, A i j = b.cartanMatrix (e i) (e j) := by
  constructor
  · intro hA
    obtain ⟨L, _, _, _, _, H, b, hb⟩ := exists_lieBasis K _ I A hA rfl
    have := b.isCartanSubalgebra
    refine ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, H, inferInstance,
      b.base, b.baseSupportEquiv, fun i j => ?_⟩
    rw [b.cartanMatrix_base_eq, hb, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
  · rintro ⟨L, _, _, _, _, H, _, b, e, h⟩
    classical
    obtain ⟨C, hC, hCb⟩ := exists_cartan_eq_transpose_cartanMatrix b
    have hA := submatrix (transpose (isFiniteTypeCartan_of_isFiniteType hC)) e.toEmbedding
    rw [hCb, transpose_transpose] at hA
    convert hA
    exact Matrix.ext h

end Checks.CartanMatrix
