/-
The class of a chain of Hopf links on a knot.
-/
import Canon.Aarhus.Proofs.RationalSurgery.ChainClosure
import Canon.Aarhus.Proofs.RationalSurgery.KnotSeries
import Canon.Lemmas.Jacobi.GaussianParts.Integral
import Canon.Lemmas.Jacobi.GaussianParts.StrutFree

/-!
# The class of a chain on a knot

The modified integral of a knot with a chain of meridians closes like `exp (Λ/2)` times the series
of the knot at the first end and a wheels element at the last one. So its class is that of the
formal Gaussian integral of the wheeled series.

## Main definitions and results

* `Aarhus.knotChainSeries a K`: the series with the knot and the wheels element at the two ends.
* `Aarhus.wheeledKnotChain a K`: its image, times `exp (Λ/2)`, under the wheeling maps.
* `Aarhus.iotaClass_chainSeries`: the class.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Jacobi.GaussianParts Kontsevich GradedCompletion

variable {l : ℕ} (a : Fin (l + 1) → ℤ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)

/-- The series of a knot at the first end of a chain and a wheels element at the last one. -/
def knotChainSeries (l : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    GradedCompletion (TangleSpace.degreePart ℂ (colourKinds (l + 1))) :=
  wheelsColour ℂ (Fin.last l) *
    GradedCompletion.map (atColour ℂ 0) (atColour_mem_degreePart 0) (knotSeries K)

/-- The series of a chain on a knot under the wheeling maps at all colours. -/
def wheeledKnotChain : GradedCompletion (TangleSpace.degreePart ℂ (colourKinds (l + 1))) :=
  GradedCompletion.mk _ fun d =>
    ⟨wheelingOver ℂ (colourKinds (l + 1)) (List.finRange (l + 1)) (fun _ _ => Or.inl rfl)
        (component _ d (quadraticExp (complexChain a) * knotChainSeries l K)),
      wheelingOver_mem_degreePart ℂ _ _ _ (component_mem d _)⟩

/-- The terms of the wheeled series are those of the operator of the wheels elements. -/
theorem component_wheeledKnotChain (d : ℕ) :
    component _ d (wheeledKnotChain a K) = ∑ i ∈ Finset.range (2 * d + 1),
      colouredDiffOp ℂ (component _ i ((List.finRange (l + 1)).map (wheelsColour ℂ)).prod)
        (component _ d (quadraticExp (complexChain a) * knotChainSeries l K)) := by
  rw [wheeledKnotChain, component_mk]
  exact wheelingOver_eq_sum _ _ (component_mem d _)

/-- The series of a knot at a colour has no strut. -/
theorem component_map_atColour_knotSeries_mem (e : ℕ) :
    component _ e (GradedCompletion.map (atColour ℂ (0 : Colour (l + 1)))
        (atColour_mem_degreePart 0) (knotSeries K)) ∈ strutFreePart ℂ (l + 1) := by
  rw [component_map, ← recolourHom_atColour (fun _ : Colour 1 => (0 : Colour (l + 1))) 0]
  exact recolourHom_mem_strutFreePart _ (atColour_knotSeries_mem_strutFreePart K e)

/-- The wheeled series of a chain on a knot is Gaussian. -/
theorem isGaussian_wheeledKnotChain : IsGaussian (complexChain a) (wheeledKnotChain a K) := by
  refine isGaussian_of_colouredDiffOp_of_strutFree ((Matrix.chain_isSymm a).map _)
    (prod_wheelsColour_mem_balancedSeries _) (fun e => ?_) (component_wheeledKnotChain a K)
  rw [knotChainSeries, component_mul]
  exact Submodule.sum_mem _ fun x _ => mul_mem_strutFreePart
    (balancedPart_le_strutFreePart _ (wheelsColour_mem_balancedSeries _ x.1))
    (component_map_atColour_knotSeries_mem K x.2)

variable {H₀ : ChordDiagram.Space.Completed ℂ 2}
  (hH : ∀ d, (wheeledSymmetrization ℂ 2 (doubledColours ℂ (halfStrutPower ℂ d)),
    (ChordDiagram.Space.Completed.connectedSum 0 (framedIntegral.expTheta (1 / 2))
      (ChordDiagram.Space.Completed.connectedSum 1 (framedIntegral.expTheta (1 / 2)) H₀) d :
        ChordDiagram.Space ℂ 2)) ∈ closurePairs 2)

include hH in
/-- **The class of a chain on a knot** is `det (-Λ)^n` times that of the Gaussian integral of the
wheeled series. -/
theorem iotaClass_chainSeries (hdet : IsUnit (complexChain a).det) (n : ℕ) :
    LMO.omega.iotaClass ℂ n ((List.finRange (l + 1)).foldr
        (fun i x => ChordDiagram.Space.Completed.connectedSum i LMO.modifiedIntegral.nu x)
        (chainSeries (ChordDiagram.Space.Completed.connectedSum 0
          (Ring.inverse (finalFramedIntegral hump 0)) H₀) a
          (framedLinkIntegral ⟨K, fun _ => 0⟩))) =
      (-complexChain a).det ^ n •
        Space.Completed.toTruncated ℂ n
          (gaussianIntegral (complexChain a) (wheeledKnotChain a K)) := by
  have hν : LMO.modifiedIntegral.nu = finalFramedIntegral hump 0 := by
    rw [finalFramedIntegral_eq_inverse_of_isotopic_unknot hump Invariance.isMorse_hump
      Invariance.unknot_isotopic_hump.symm, ← framedIntegral_hump_zero_eq_toFramed]
    rfl
  obtain ⟨Y, hY, hcl⟩ := exists_closesLikeSeries_chain hH (b := knotSeries K)
    (fun e y => connSum_framedLinkIntegral K 0 e y) a
  have h := hcl.connectedSum (Fin.last l) (b := wheelsElement ℂ)
    (x := finalFramedIntegral hump 0) fun e y => connSum_finalFramedIntegral_hump _ y e
  rw [map_atColour_wheelsElement, ← hY] at h
  have hW : quadraticExp (complexChain a) * knotChainSeries l K =
      wheelsColour ℂ (Fin.last l) * (quadraticExp (complexChain a) *
        GradedCompletion.map (atColour ℂ 0) (atColour_mem_degreePart 0) (knotSeries K)) := by
    rw [knotChainSeries, ← mul_assoc, coloured_mul_comm (quadraticExp _), mul_assoc]
  rw [Space.Completed.toTruncated_apply,
    ← sum_closedValue_eq_integral (isGaussian_wheeledKnotChain a K) hdet n, hν,
    LMO.omega.iotaClass, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hWd : component _ d (wheeledKnotChain a K) =
      wheelingOver ℂ (colourKinds (l + 1)) (List.finRange (l + 1)) (fun _ _ => Or.inl rfl)
        (component _ d (wheelsColour ℂ (Fin.last l) * (quadraticExp (complexChain a) *
          GradedCompletion.map (atColour ℂ 0) (atColour_mem_degreePart 0) (knotSeries K)))) :=
    (component_mk _ d).trans (congrArg (fun z => wheelingOver ℂ (colourKinds (l + 1))
      (List.finRange (l + 1)) (fun _ _ => Or.inl rfl) (component _ d z)) hW)
  rw [hWd, LMO.iota, ← h.jMap_eq (-2 * (n : ℂ)) n d, neg_mul]
  rfl

end Aarhus

end
