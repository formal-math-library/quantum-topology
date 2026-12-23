/-
Scaling tamed families over the triangle towards the complex structure.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ScaledRep
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Class

/-!
# Scaling tamed families over the triangle

Scaling a tamed family keeps it tamed, and moves a representative over a class to one over the
same class.  Scaled by one, the operator is the old one.

## Main results

* `FarFloer.Signs.IsTamedTriangleFamily.scaled`: scaling keeps tamed families.
* `FarFloer.Signs.IsTamedTriangleFamily.isOverTriangle_scaled`: the moved representative.
* `FarFloer.Signs.IsTamedTriangleFamily.triangleOperator_scaled_one`: scaling by one.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.ContactIndependence (triangleStrip IsOverTriangle triangleOperator)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {c : ℝ}

namespace IsTamedTriangleFamily

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A family scaled by one is the family. -/
theorem scaledFamily_one_apply (hK : IsTamedTriangleFamily Tα Tβ Tγ K) {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) (q : X) :
    GLUB.flatPath (fun _ => scaledFamily 1 K (stripPoint p)) 0 q =
      GLUB.flatPath (fun _ => K (stripPoint p)) 0 q := by
  obtain ⟨β, hβ, -⟩ := hK.exists_form q
  exact Scaling.scaleToI_one (hβ p hp).sq ((hβ p hp).isUnit (right_mem_Icc.2 zero_le_one)).1

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- In a frame, a family scaled by one is the family. -/
theorem frameStructure_scaled_one (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (r : StripRep d X)
    {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    ContactIndependence.frameStructure r (scaledFamily 1 K) p =
      ContactIndependence.frameStructure r K p :=
  congrArg (fun J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => (r.coframe p).comp (J.comp (r.frame p)))
    (hK.scaledFamily_one_apply hp (r.map p))

/-- **Scaled by one** the operator is that of the representative. -/
theorem triangleOperator_scaled_one (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) :
    triangleOperator (scaledTriangleRep r K 1) (scaledFamily 1 K) = triangleOperator r K := by
  funext ξ p
  by_cases hp : p ∈ triangleStrip
  · simp only [triangleOperator, if_pos hp]
    rw [scaledTriangleRep_potential_of_eq (hK.frameStructure_scaled_one r hp)
      (hK.frameStructure_mul_self hr hp)]
    show _ • (_ + ContactIndependence.frameStructure r (scaledFamily 1 K) p _ + _) = _
    rw [hK.frameStructure_scaled_one r hp]
  · simp [triangleOperator, hp]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]

/-- **Scaling keeps tamed families.** -/
theorem scaled (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hc : c ∈ Icc (0 : ℝ) 1) :
    IsTamedTriangleFamily Tα Tβ Tγ (scaledFamily c K) := by
  refine ⟨fun z a ha => ?_, fun p hp q w => ?_, fun q => ?_, ?_⟩
  · have hu := fun (b : (ℝ × ℝ) × (Fin d → ℂ))
        (hb : b ∈ triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target) =>
      hK.isUnit hb.1 ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm b.2) hc
    have hval := fun (b : (ℝ × ℝ) × (Fin d → ℂ))
        (hb : b ∈ triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target) =>
      Scaling.coefficients_scaledPath (J := fun _ => K (stripPoint b.1)) (ρ := fun _ _ => c) z
        (s := 0) hb.2 (hu b hb).1 (hu b hb).2
    refine (ContDiffAt.comp_contDiffWithinAt
      (g := fun w : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => Scaling.scaleToI w.1 w.2)
      (f := fun b : (ℝ × ℝ) × (Fin d → ℂ) =>
        (c, coefficients (fun _ => K (stripPoint b.1)) z (0, b.2))) a
      (Scaling.contDiffAt_scaleToI (hval a ha).1 (hval a ha).2.1)
      (contDiffWithinAt_const.prodMk (hK.contDiffOn z a ha))).congr
      (fun b hb => (hval b hb).2.2) (hval a ha).2.2
  · exact DFunLike.congr_fun
      (Scaling.scaleToI_mul_self (hK.isUnit hp q hc).2) w
  · obtain ⟨β, hβ, hiso⟩ := hK.exists_form q
    exact ⟨β, (hβ (1, 0) ⟨⟨by simp, mem_univ _⟩, by simp⟩).form,
      fun p hp w hw => ((hβ p hp).scale hc).pos w hw, hiso⟩
  · obtain ⟨R, hR, hs⟩ := hK.static
    refine ⟨R, hR, fun s hs' t ht => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hs s hs' t ht
    exact ⟨congrArg (fun J : ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin d → ℂ) q => scaledFamily c (fun _ => J) 0) h1,
      congrArg (fun J : ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin d → ℂ) q => scaledFamily c (fun _ => J) 0) h2,
      congrArg (fun J : ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin d → ℂ) q => scaledFamily c (fun _ => J) 0) h3⟩

/-- **The moved representative** lies over the class for the scaled family. -/
theorem isOverTriangle_scaled (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) (hc : c ∈ Icc (0 : ℝ) 1) :
    IsOverTriangle (scaledTriangleRep r K c) (scaledFamily c K) ψ := by
  exact isOverTriangle_scaledTriangleRep hr (hK.contDiffOn_frameStructure hr)
    ((hK.scaled hc).contDiffOn_frameStructure hr)
    fun p hp => (hK.scaled hc).frameStructure_mul_self hr hp

end IsTamedTriangleFamily

end FarFloer.Signs
