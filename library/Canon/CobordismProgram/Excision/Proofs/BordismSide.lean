import Canon.CobordismLow.Structured.Proofs.Assembly.CellularBase
import Canon.CobordismLow.Structured.Proofs.Assembly.Deform
import Canon.CobordismLow.Structured.Proofs.Assembly.ExcisionBase
import Canon.CobordismLow.Structured.Proofs.Tower.RobustAll
import Canon.CobordismProgram.Excision.Proofs.Comparison

/-!
# Excision for bordisms with structure, in the base

For a principal bundle of the orthogonal group over a CW complex the bordisms with fields of
classes over the subsets of the base form an excisive family: they glue along two open sets by
the tower of locally small bordisms, are invariant under equivariant deformations and are
exhausted by the finite subcomplexes.

## Main results

* `CobordismProgram.Excision.isLocal_valuesOver_cover`
* `CobordismProgram.Excision.isExcisive_valuesOver`
-/

open CategoryTheory Simplicial Opposite Set Topology Canon.Bordism CobordismLow
open Topology.RelCWComplex (cell)

namespace CobordismProgram.Excision

variable {n : ℕ} {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] {π : C(P, X)}

/-- The bordisms over the traces of two open sets include locally in those over a set that they
cover. -/
theorem isLocal_valuesOver_cover
    (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p) {T U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hT : T ⊆ U ∪ V) :
    Local.IsLocal (Local.Sub.homOfLE (valuesOver_cover_le (π := π) (hπ := hπ) U V T)) :=
  isLocal_valuesOver_cover_le π hπ U V T
    (Tower.isLocal_stageTowerι_of_isOpen (fun i => isOpen_coverValues π hπ hU hV i)
      fun σ p => exists_coverValues π hπ hT
        ((σ.str : Canon.Bordism.TangentField _ σ.family.total).isAdmissible p).2)

variable [T2Space X] [CWComplex (univ : Set X)]

/-- The bordisms with fields of classes over the subsets of the base are an excisive family. -/
theorem isExcisive_valuesOver (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π) :
    IsExcisive (Matrix.orthogonalGroup (Fin n) ℝ) π (valuesOver (n := n) π h.map_smul) where
  mono _ _ hST := valuesOver_mono π h.map_smul hST
  inter := valuesOver_inter π h.map_smul
  cover _ _ _ hU hV hT _ := isLocal_valuesOver_cover h.map_smul hU hV hT
  deform A V := by
    rintro ⟨hAV, L, hLc, hL, hV, h₀, h₁, hA⟩ hle
    have key : ∀ {p q : (structureClassType n P).Value → Prop}
        (hpq : Opens.valueSub (structureClassType n P) p ≤ Opens.valueSub _ q),
        p = classesOver (overSet π h.map_smul A) → q = classesOver (overSet π h.map_smul V) →
          Local.IsLocal (Local.Sub.homOfLE hpq) := by
      rintro p q hpq rfl rfl
      exact Local.isLocal_of_levelwise fun d => isWeakEquivalence_valueSub_of_deformation h.map_smul
        hAV hLc hL hV h₀ h₁ hA d hpq
    exact key hle (classesOver_overSet h.map_smul A).symm (classesOver_overSet h.map_smul V).symm
  exhaust := Tower.isLocal_finiteSubι (classBase π h.map_smul)

end CobordismProgram.Excision
