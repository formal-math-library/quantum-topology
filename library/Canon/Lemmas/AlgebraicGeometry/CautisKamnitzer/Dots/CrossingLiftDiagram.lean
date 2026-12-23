/-
Deformed crossings on the deformed diagrams.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.FlatCover
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CrossingFlat
import Canon.AlgebraicGeometry.CautisKamnitzer.KernelSheaves
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DeformedLocusDiagram

/-!
# Deformed crossings on the deformed diagrams

On the product of the deformed varieties in the directions `c` and `c ∘ (i, i + 1)` the deformed
crossing is an equivariant closed subscheme.  On every product of opens it is flat over the
parameter and its special fibre is the crossing, as is needed to lift the sheaves of crossings.

## Main results

* `CautisKamnitzer.isEquivariantRelation_deformedCrossing`
* `CautisKamnitzer.deformedCrossingFamily_flat`
-/

noncomputable section

open DualNumber TrivSqZeroExt AlgebraicGeometry GradedRingDiagram Submodule Algebra.TensorProduct

open scoped TensorProduct

namespace CautisKamnitzer

open Chain

variable (N n a : ℕ)

/-- The deformed crossing is equivariant. -/
theorem isEquivariantRelation_deformedCrossing :
    IsEquivariantRelation (N := N) n n (deformedCrossingRelation N n a) where
  map _ _ _ _ _ _ f _ _ _ h := fun k hk hka => congrArg (coordMap f.toRingHom) (h k hk hka)
  scale _ _ _ u _ _ _ _ _ h := fun k hk hka =>
    congrArg (Submodule.map (scaleEquiv u).toLinearMap) (h k hk hka)
  congr _ _ _ _ _ _ _ _ hM hL h := fun k hk hka =>
    ((hM k hk).symm.trans (h k hk hka)).trans (hL k hk)

variable {N n}

/-- The direction of the chains on the other side of a crossing. -/
abbrev swapDirection (i : Fin (n + 1)) (c : Fin (n + 2) → ℂ) : Fin (n + 2) → ℂ :=
  c ∘ Equiv.swap ⟨i, by omega⟩ ⟨(i : ℕ) + 1, by omega⟩

variable (hn₂ : n + 2 < N) (i : Fin (n + 1)) (c : Fin (n + 2) → ℂ)

/-- **The deformed crossing is flat, and deforms the crossing.** -/
theorem deformedCrossingFamily_flat (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    let J := deformedFamilyIdeal hn₂ hn₂ c (swapDirection i c)
      (deformedCrossingRelation N (n + 2) i) U
    J.map (reduceBoth (chartOverlap hn₂.le U.1) (chartOverlap hn₂.le U.2)) =
        locusIdeal hn₂.le hn₂.le (fun _ _ L L' => InCrossingLocus i L L') U ∧
      ∀ g, epsLeft _ _ * g ∈ J → g ∈ J ⊔ Ideal.span {epsLeft _ _} := by
  intro J
  have := isDomain_chartOverlap hn₂.le U.1
  have hU := isUniversalDeformed_chartDeformedChain hn₂ c U.1
  have hV := isUniversalDeformed_chartDeformedChain hn₂ (swapDirection i c) U.2
  have hT : (chartFrames hn₂.le U.2).Nonempty := U.2.2.image (wordFrame hn₂.le)
  refine ⟨Ideal.ext fun y => ?_, fun g hg => ?_⟩
  · exact ((mem_map_deformedCrossingIdeal_iff hU.2.1 (U.1.2.image (wordFrame hn₂.le)) hV.2.1 hT
      (fun _ hk => coordMap_fst_chartDeformedChain hn₂ c U.1 hk)
      (fun _ hk => coordMap_fst_chartDeformedChain hn₂ (swapDirection i c) U.2 hk) y).symm.trans
      ⟨fun h A _ _ φ hφ => h A φ hφ, fun h A _ _ φ hφ => h A φ hφ⟩)
  · exact mem_sup_span_of_eps_mul_mem hn₂.le (isUniversalFor_chartChain hn₂.le U.1)
      (isUniversalFor_chartChain hn₂.le U.2) hT hU hV (show (i : ℕ) + 2 ≤ n + 2 by omega) rfl
      (fun _ hk => coordMap_fst_chartDeformedChain hn₂ c U.1 hk)
      (fun _ hk => coordMap_fst_chartDeformedChain hn₂ (swapDirection i c) U.2 hk)
      (stackFrame_chartWord_mem hn₂ U.1) hg

end CautisKamnitzer

end
