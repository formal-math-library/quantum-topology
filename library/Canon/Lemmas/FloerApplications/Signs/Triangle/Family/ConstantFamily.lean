/-
The constant family of a representative over a class of triangles.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOperator
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Ends

/-!
# The constant family of a representative on the triangle

A representative with an end settles uniformly as a constant family, so one over a class whose
structures settle in its frames at the three ends is a continuous family.

## Main results

* `FarFloer.Signs.hasUniformEnd_const_of_hasEnd`: a constant family settles at an end.
* `FarFloer.Signs.isContinuousTriangleFamily_const`: the constant family.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- **A constant family settles at an end** of its representative. -/
theorem hasUniformEnd_const_of_hasEnd {r : StripRep d X} {z : X} {σ : ℤˣ} (h : r.HasEnd z σ) :
    StripRep.HasUniformEnd (fun _ => r) z σ := by
  obtain ⟨l, l', -, -, ⟨R₀, hR₀⟩, hm, hf, hp⟩ := h
  refine Orientation.hasUniformEnd_of_near (a := extChartAt 𝓘(ℝ, Fin d → ℂ) z z) (l := l)
    (m := fun s => (l' s).comp (derivWithin l (Icc 0 1) s)) fun ε hε => ?_
  obtain ⟨T, hT⟩ := Orientation.exists_norm_sub_le_of_convergesAtEnd hm hε
  obtain ⟨T', hT'⟩ := Orientation.exists_norm_sub_le_of_convergesAtEnd hf hε
  obtain ⟨T'', hT''⟩ := Orientation.exists_norm_sub_le_of_convergesAtEnd hp hε
  refine ⟨max (max R₀ T) (max T' T''), fun τ _ p hps hpR => ?_⟩
  simp only [max_le_iff] at hpR
  exact ⟨hR₀ p hps hpR.1.1, hT p hps hpR.1.2, hT' p hps hpR.2.1, hT'' p hps hpR.2.2⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}

/-- **The constant family** of a representative over a class whose structures settle at the three
ends is continuous. -/
theorem isContinuousTriangleFamily_const {r : StripRep d X}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ x y v}
    (hr : IsOverTriangle r K ψ) (hx : HasUniformStructure (fun _ => r) (fun _ => K) id (-1))
    (hv : HasUniformStructure (fun _ => r) (fun _ => K) id 1)
    (hy : HasUniformStructure (fun _ => r) (fun _ => K) cornerPoint (-1)) :
    IsContinuousTriangleFamily (fun _ => r) (fun _ => K) x y v :=
  ⟨hr.2.2.1.continuousOn.comp continuous_snd.continuousOn fun _ ha => ha.2,
    hr.2.2.2.1.continuousOn.comp continuous_snd.continuousOn fun _ ha => ha.2,
    hasUniformEnd_const_of_hasEnd hr.2.2.2.2.2.1, hasUniformEnd_const_of_hasEnd hr.2.2.2.2.2.2.1,
    hasUniformEnd_const_of_hasEnd hr.2.2.2.2.2.2.2, hx, hv, hy⟩

end FarFloer.Signs

end
