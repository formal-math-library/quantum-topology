import Canon.Kontsevich.LoopExpansion.Proofs.NullType.CircleFunctional
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.RelativeIotaDegree
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.RelativePairings
import Canon.Kontsevich.LoopExpansion.Proofs.NullType.RelativeSymmetry

/-!
# The value with the second circle kept

The part of degree `d ≤ n` of the map `ι_n` on circles with the second circle kept reads series
symmetrically in the other circles, compatibly with reversals, and does not see the doubling of
the first circle.

## Main definitions

* `SkeinStructure.NullType.keptMap`: the map.

## Main results

* `SkeinStructure.NullType.isSymmetricBeside_keptMap`,
  `SkeinStructure.NullType.isReversalCompatible_keptMap`,
  `SkeinStructure.NullType.isDoublingInvariant_keptMap`.
-/

noncomputable section

namespace SkeinStructure.NullType

open Jacobi Jacobi.TangleSpace

variable (k n d : ℕ)

/-- The part of degree `d` of the map `ι_n` on `k + 2` circles with the second one kept. -/
def keptMap : TangleSpace ℂ (fun _ : Fin (k + 2) => SiteKind.circle) →ₗ[ℂ]
    TangleSpace ℂ (fun _ : Unit => SiteKind.circle) :=
  degreeComponent ℂ (fun _ : Unit => SiteKind.circle) d ∘ₗ
    relativeIota ℂ (fun _ : Fin (k + 1 + 1) => SiteKind.circle) 1 (-(2 * n : ℂ)) n
      fun _ => Or.inr rfl

/-- The value does not depend on the numbering of the circles not kept. -/
theorem isSymmetricBeside_keptMap : IsSymmetricBeside (seriesValue (keptMap k n d)) :=
  fun π hπ J => funext fun j => congrArg (degreeComponent ℂ (fun _ : Unit => SiteKind.circle) d)
    (congrFun (isSymmetricBeside_relativeIota (-(2 * n : ℂ)) n π hπ J) j)

/-- Taking the part of a degree commutes with reversing a single site. -/
theorem degreeComponent_reverseKept (c : SiteKind)
    (hc : c = SiteKind.interval ∨ c = SiteKind.circle)
    (v : TangleSpace ℂ (fun _ : Unit => c)) :
    degreeComponent ℂ (fun _ : Unit => c) d (reverseKept ℂ c hc v) =
      reverseKept ℂ c hc (degreeComponent ℂ (fun _ : Unit => c) d v) := by
  refine LinearMap.congr_fun (f := degreeComponent ℂ _ d ∘ₗ reverseKept ℂ c hc)
    (g := reverseKept ℂ c hc ∘ₗ degreeComponent ℂ _ d) (TangleSpace.hom_ext fun D => ?_) v
  simp only [LinearMap.comp_apply, reverseKept_of, map_smul, degreeComponent_of,
    apply_ite (reverseKept ℂ c hc), map_zero, smul_ite, smul_zero]
  rfl

/-- Reversing circles acts on the value through the kept one alone. -/
theorem isReversalCompatible_keptMap :
    IsReversalCompatible (seriesValue (keptMap k n d))
      fun v j => reverseKept ℂ SiteKind.circle (Or.inr rfl) (v j) := by
  intro r J
  funext j
  refine (congrArg (degreeComponent ℂ (fun _ : Unit => SiteKind.circle) d)
    (congrFun (isReversalCompatible_relativeIota (-(2 * n : ℂ)) n r J) j)).trans ?_
  split_ifs with h
  · exact degreeComponent_reverseKept d _ _ _
  · rfl

variable {n d}

/-- **The value does not see the doubling of the first circle**, if `d ≤ n`. -/
theorem isDoublingInvariant_keptMap (hd : d ≤ n) :
    IsDoublingInvariant (seriesValue (keptMap k n d)) := by
  refine isDoublingInvariant_seriesValue (fun D hD => ?_)
    (killsPairings_degreeComponent_comp_relativeIota (R := ℂ)
      (κ := fun _ : Fin (k + 1 + 1) => SiteKind.circle) 1 (fun _ => Or.inr rfl) hd)
  rw [LinearMap.comp_apply, relativeIota_of_eq_zero 1 _ n _ D 0 ?_, map_zero]
  rwa [show (1 : Fin (k + 1 + 1)).succAbove 0 = 0 from
    Fin.succAbove_of_castSucc_lt _ _ (by simp)]

end SkeinStructure.NullType

end
