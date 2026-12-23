/-
Torres' relation for the potential functions of numbered diagrams.
-/
import Canon.Bridge.Proofs.Export.Knot.ConwayPotential
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorresRelation

/-!
# Torres' relation on numbered diagrams

Where the variable of one component is one, the potential of a link is that of the other
components times the bracket of their linking numbers with that component, provided that there
is another component.

## Main results

* `Export.conwayPotential_apply_of_component_one`: the relation with at least two components.
-/

noncomputable section

open Complex
open scoped Manifold

namespace Export

open Diagram Canon

variable {m n : ℕ}

/-- **Torres' relation.**  `ι` numbers the components other than `k₀`. -/
theorem conwayPotential_apply_of_component_one
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (ι : Fin n ↪ Fin m)
    {k₀ : Fin m} (hk₀ : ∀ j, j ≠ k₀ ↔ j ∈ Set.range ι) (hn : 0 < n)
    {P : PD} {o : P.Orientation} {e : P.Component ≃ Fin m}
    (hP : P.IsNumberedDiagramOfSphere o K e)
    {P' : PD} {o' : P'.Orientation} {e' : P'.Component ≃ Fin n}
    (hP' : P'.IsNumberedDiagramOfSphere o' (K.sublink ι) e')
    {v : Fin m → ℂ} (hv₀ : v k₀ = 0) (hv : ∀ i, exp (v (ι i)) ≠ exp (-v (ι i))) :
    LinkPoly.conwayPotential P o (fun a => Units.mk0 (exp (v (e a))) (exp_ne_zero _)) =
      (exp (∑ i, (K.sphereLinkingNumber (ι i) k₀ : ℂ) * v (ι i)) -
          exp (-∑ i, (K.sphereLinkingNumber (ι i) k₀ : ℂ) * v (ι i))) *
        LinkPoly.conwayPotential P' o'
          (fun a => Units.mk0 (exp (v (ι (e' a)))) (exp_ne_zero _)) := by
  obtain ⟨L₀, hL₀⟩ := K.exists_isotopic_toSphere
  have hL₁ : (K.sublink ι).IsotopicB (L₀.sublink ι).toSphere := hL₀.sublink ι
  obtain ⟨F, hF⟩ := L₀.toPeriodOne.exists_isAlexanderConwayFunction
    (show m ≠ 0 from fun h0 => by subst h0; exact k₀.elim0)
  obtain ⟨F', hF'⟩ := (L₀.sublink ι).toPeriodOne.exists_isAlexanderConwayFunction
    (show n ≠ 0 from hn.ne')
  have i₀ : Fin n := ⟨0, hn⟩
  rw [conwayPotential_eq_of_isAlexanderConwayFunction hP hL₀ hF (hv i₀),
    conwayPotential_eq_of_isAlexanderConwayFunction (v := fun i => v (ι i)) hP' hL₁ hF' (hv i₀)]
  refine Canon.Link.IsAlexanderConwayFunction.apply_of_component_one
    (L := (L₀.sublink ι).toPeriodOne) (L' := L₀.toPeriodOne) hF' hF ι.injective k₀ hk₀
    (fun i => rfl) (fun i => K.sphereLinkingNumber (ι i) k₀) (fun i hi => ?_) hv₀ hv
  rw [Knot.Link.linkingNumber_toPeriodOne L₀ hi,
    Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hL₀]

end Export

end
