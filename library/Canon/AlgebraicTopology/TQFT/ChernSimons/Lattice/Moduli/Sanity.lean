import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Algebra.Sanity
import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Moduli

/-!
# The algebra of functions of the lattice

* `exists_algHom_latticeAlgebra`: its coordinates satisfy the relations of the links of the lattice
  algebra, in the same order of the indices.
* `exists_segment_function`: on one edge it has the connection `!![0, 1; I, 0]` as a point.
-/

namespace LatticeModuliSanity

open TensorProduct CiliatedGraph

variable {V L : Type*} (Γ : CiliatedGraph V L) (k : Type*) [CommRing k] [StarRing k] {G : Type*}
  [Ring G] [HopfAlgebra k G] {ι : Type*} (n : ι → Type*) [∀ I, Fintype (n I)]
  [∀ I, DecidableEq (n I)] (R : G ⊗[k] G) (τ : L → ∀ I, G →ₐ[k] Matrix (n I × n I) (n I × n I) k)
  (N : ι → ι → ι →₀ ℕ) (C : V → ∀ I J K, Fin (N I J K) → Matrix (n K) (n I × n J) k)

/-- The functions map to the lattice algebra, each coordinate to the link of the same name. -/
theorem exists_algHom_latticeAlgebra :
    ∃ Φ : Γ.LatticeFunctionAlgebra k n R τ N C →ₐ[k] Γ.LatticeAlgebra k n R τ N C,
      ∀ I i, (Γ.latticeCoord k n R τ N C I i).map Φ = Γ.latticeLink k n R τ N C I i := by
  let j : FreeAlgebra k (L × Σ I, n I × n I) →ₐ[k] FreeAlgebra k ((L × Σ I, n I × n I) ⊕ G) :=
    FreeAlgebra.lift k fun x => FreeAlgebra.ι k (Sum.inl x)
  refine ⟨RingQuot.liftAlgHom k ⟨(RingQuot.mkAlgHom k _).comp j,
    fun x y h => RingQuot.mkAlgHom_rel k (s := Γ.latticeRel k n R τ N C) h⟩, fun I i => ?_⟩
  ext a b
  exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans
    (congrArg _ (FreeAlgebra.lift_ι_apply _ _))

open LatticeAlgebraSanity in
/-- On one edge the algebra of functions is not zero: the connection `!![0, 1; I, 0]`, with its
inverse on the reversed link, is a point of it. -/
theorem exists_segment_function :
    ∃ F : LatticeAlgebraSanity.segment.LatticeFunctionAlgebra ℂ (fun _ : Unit => Fin 2)
        (1 : ℂ ⊗[ℂ] ℂ) (fun _ _ => Algebra.ofId ℂ _) segmentMult segmentCG →ₐ[ℂ] ℂ,
      (LatticeAlgebraSanity.segment.latticeCoord ℂ (fun _ : Unit => Fin 2) (1 : ℂ ⊗[ℂ] ℂ)
        (fun _ _ => Algebra.ofId ℂ _) segmentMult segmentCG () true).map F =
          !![0, 1; Complex.I, 0] ∧
      (LatticeAlgebraSanity.segment.latticeCoord ℂ (fun _ : Unit => Fin 2) (1 : ℂ ⊗[ℂ] ℂ)
        (fun _ _ => Algebra.ofId ℂ _) segmentMult segmentCG () false).map F =
          !![0, -Complex.I; 1, 0] := by
  obtain ⟨Φ, hΦ⟩ := exists_algHom_latticeAlgebra LatticeAlgebraSanity.segment ℂ
    (fun _ : Unit => Fin 2) (1 : ℂ ⊗[ℂ] ℂ) (fun _ _ => Algebra.ofId ℂ _) segmentMult segmentCG
  obtain ⟨F, hF, hF'⟩ := exists_segment_connection
  refine ⟨F.comp Φ, ?_, ?_⟩
  · rw [← hF, ← hΦ, Matrix.map_map]; rfl
  · rw [← hF', ← hΦ, Matrix.map_map]; rfl

end LatticeModuliSanity
