import Canon.AlgebraicTopology.DoldKan.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

open CategoryTheory Simplicial

namespace DoldKanBasicWidening

/-- The assumption that is dropped fails: the category of types is not preadditive, so it is not
an (idempotent complete) additive category.
See more: Lurie, Higher Algebra, Remark 1.2.3.16, pdf p. 60.
Catalogue: ht-con-dual-cokernel-description-of-the-normalized-chain-complex-an. -/
theorem types_isEmpty_preadditive : IsEmpty (Preadditive (Type)) :=
  ⟨fun _ => ((0 : PUnit.{1} ⟶ PEmpty.{1}) PUnit.unit).elim⟩

/-- The declaration evaluated at `Δ[1]`: the degeneracy `s_0` of `Δ[1]` sends every vertex to an
edge with equal endpoints, so no vertex is sent to the nondegenerate edge `𝟙 [1]`.
See more: Lurie, Higher Algebra, Remark 1.2.3.16, pdf p. 60.
Catalogue: ht-con-dual-cokernel-description-of-the-normalized-chain-complex-an. -/
theorem stdSimplex_one_σ_zero_const (v : Δ[1] _⦋0⦌) :
    (Δ[1].σ (0 : Fin 1) v) 0 = (Δ[1].σ (0 : Fin 1) v) 1 :=
  rfl

/-- The degeneracy `s_0 : Δ[1]_0 → Δ[1]_1` of a simplicial set is defined, and it misses the
nondegenerate edge of `Δ[1]`, while `Type` admits no preadditive structure: the declaration
admits an instance that the source's standing assumption excludes.
See more: Lurie, Higher Algebra, Remark 1.2.3.16, pdf p. 60.
Catalogue: ht-con-dual-cokernel-description-of-the-normalized-chain-complex-an. -/
theorem σ_types_not_additive :
    IsEmpty (Preadditive (Type)) ∧
      ∀ v : Δ[1] _⦋0⦌, Δ[1].σ (0 : Fin 1) v ≠
        SSet.stdSimplex.objMk (n := ⦋1⦌) (m := Opposite.op ⦋1⦌) OrderHom.id := by
  refine ⟨types_isEmpty_preadditive, fun v h => ?_⟩
  have h0 := stdSimplex_one_σ_zero_const v
  rw [h] at h0
  exact absurd h0 (by decide)

end DoldKanBasicWidening
