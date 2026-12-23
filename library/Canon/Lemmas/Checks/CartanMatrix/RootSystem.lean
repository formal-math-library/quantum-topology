import Canon.Lemmas.Checks.CartanMatrix.SemisimpleLie

/-!
# Cartan matrices of finite type are those of root systems

Fomin and Zelevinsky index the cluster algebras of finite type by the Cartan matrices of root
systems.  In the library `Matrix.IsFiniteTypeCartan` asks for a generalized Cartan matrix with
positive principal minors.

## Main statement

* `Checks.CartanMatrix.isFiniteTypeCartan_iff_exists_isRootSystem`
-/

open Matrix QuantumGroup FurtherNotions FurtherNotions.QuantumGroup.CartanDatum

namespace Checks.CartanMatrix

universe u v

/-- **Cartan matrices of finite type are those of root systems.**  Let `K` be a field of
characteristic zero, such as the real numbers.  A square matrix of integers is a Cartan matrix of
finite type, in the sense of positive principal minors, exactly when it is the Cartan matrix of a
finite reduced crystallographic root system over `K` for a numbering of the simple roots of a
base. -/
theorem isFiniteTypeCartan_iff_exists_isRootSystem (K : Type v) [Field K] [CharZero K]
    {I : Type u} [Finite I] [DecidableEq I] (A : Matrix I I ℤ) :
    A.IsFiniteTypeCartan ↔
      ∃ (ι : Type u) (_ : Finite ι) (V W : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V)
        (_ : AddCommGroup W) (_ : Module K W) (P : RootPairing ι K V W) (_ : P.IsRootSystem)
        (_ : P.IsCrystallographic) (_ : P.IsReduced) (b : P.Base) (e : I ≃ b.support),
        ∀ i j, A i j = b.cartanMatrix (e i) (e j) := by
  have := Fintype.ofFinite I
  constructor
  · intro hA
    obtain ⟨C, hC, h⟩ := exists_cartanDatum (transpose hA)
    have : Finite C.roots := hC.finite_roots
    refine ⟨C.roots, inferInstance, I → K, I → K, inferInstance, inferInstance, inferInstance,
      inferInstance, hC.rootPairing K, inferInstance, inferInstance, inferInstance,
      hC.baseOf _ (dotProductEquiv_simpleRoot_single K), hC.supportEquiv _ _, fun i j => ?_⟩
    rw [hC.cartanMatrix_baseOf _ (dotProductEquiv_simpleRoot_single K), h, transpose_apply]
  · rintro ⟨ι, _, V, W, _, _, _, _, P, _, _, _, b, e, h⟩
    classical
    obtain ⟨C, hC, hCb⟩ := exists_cartan_eq_transpose_cartanMatrix b
    have hA := submatrix (transpose (isFiniteTypeCartan_of_isFiniteType hC)) e.toEmbedding
    rw [hCb, transpose_transpose] at hA
    convert hA
    exact Matrix.ext h

end Checks.CartanMatrix
