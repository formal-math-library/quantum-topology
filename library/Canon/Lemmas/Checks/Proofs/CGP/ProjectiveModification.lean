/-
The value of the invariant `N` on the local modifications along an edge with a projective colour.
-/
import Canon.Bridge.Proofs.Export.CGP.TripleValue

/-!
# Local modifications along an edge with a projective colour

In the source a compatible triple with an edge of projective colour is modified locally: a part of
the edge is replaced by a graph `Γ_α` with a component of colour `V_α`.  The modified triple has a
computable surgery presentation, its invariant `N` does not depend on `Γ_α`, and it is the invariant
of the given triple when the latter has a computable presentation itself.  This is proved here for
`CGP.IsProjectiveModification`.

## Main results

* `Checks.ProjectiveModification.existsUnique_isSurgeryValue`: there are modifications, and all of
  them have one and the same value of `N`.
* `Checks.ProjectiveModification.isSurgeryValue_iff`: it is the value of the given triple when the
  class is not integral.
-/

open CategoryTheory AlgebraicTopology QuantumGroup UnrolledSl2 RibbonGraphB CGP
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ProjectiveModification

variable {r : ℕ} [NeZero r] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X] [BoundarylessManifold (𝓡∂ (2 + 1)) X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X} {T : InManifold (WeightModuleB r) o}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

/-- **The modified triples have one value.**  For a compatible triple on a closed connected oriented
3-manifold with an edge of projective colour there is one and only one number that is the value of
`N` on a local modification of the triple: modifications exist, they have computable surgery
presentations, and the number depends neither on the edge nor on the graph `Γ_α` put in. -/
theorem existsUnique_isSurgeryValue (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) (hc : IsCompatible r T w)
    (hp : ∃ z ∈ T.strands, Projective z.2.2.2) :
    ∃! x : ℂ, ∃ (T' : InManifold (WeightModuleB r) o)
      (w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1),
      IsProjectiveModification T w T' w' ∧ IsSurgeryValue r T' w' x := by
  have : r.AtLeastTwo := ⟨hr⟩
  have hadm : IsAdmissible r T w := by
    obtain ⟨z, hz, hP⟩ := hp
    refine ⟨hc, fun x => Or.inr ⟨z, hz, ?_, hP⟩⟩
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  obtain ⟨C, f, T₀, w₀, hf⟩ := Export.CGPTriple.exists_closedTriple T w
  have : ConnectedSpace C.carrier := f.surjective.connectedSpace f.continuous
  obtain ⟨P, rfl⟩ := T₀.exists_graph_eq
  obtain ⟨z, hz, hP⟩ := Export.CGPTriple.exists_projective_of_carries hf hp
  obtain ⟨ρ, hρ⟩ := Export.CGPTriple.exists_ribbon_of_mem_strands P hz
  obtain ⟨T₁, w₁, hmod₁⟩ := exists_isModelModification (X₀ := C) (hf.isCompatible_iff.2 hc) P rfl ρ
    (hρ ▸ hP)
  obtain ⟨T', w', hmod, hf'⟩ := hf.exists_isProjectiveModification_of_isModelModification hmod₁
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc'⟩ := id hmod
  obtain ⟨x, hx⟩ :=
    hf'.exists_isSurgeryValue_of_notIntegral h4 hc' hmod.exists_circle_not_integral
  refine ⟨x, ⟨T', w', hmod, hx⟩, ?_⟩
  rintro y ⟨T'', w'', hmod', hy⟩
  by_cases hloop : ∃ γ : C(Circle, ↥(T.support)ᶜ), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop γ) w ≠ ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  · exact Export.CGPTriple.isSurgeryValue_unique
      (Export.CGPTriple.isSurgeryValue_of_isProjectiveModification hc hloop hmod' hy)
      (Export.CGPTriple.isSurgeryValue_of_isProjectiveModification hc hloop hmod hx)
  · push Not at hloop
    have hint := singularCohomologyB.exists_int_eq_evalLoop_of_circle hloop
    exact Export.CGPTriple.isTripleValue_unique h4 hadm (Or.inr ⟨hint, _, _, hmod', hy⟩)
      (Or.inr ⟨hint, _, _, hmod, hx⟩)

/-- **The invariant of the modified triple is that of the triple.**  If the class of a compatible
triple is not integral, then the values of `N` on a local modification along an edge of projective
colour are those on the triple itself. -/
theorem isSurgeryValue_iff (hr : 2 ≤ r) (hc : IsCompatible r T w)
    (hw : ∃ (y : ↥(T.support)ᶜ) (γ : Path y y), ∀ k : ℤ,
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) γ w ≠
        ((k : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
    {T' : InManifold (WeightModuleB r) o}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (hmod : IsProjectiveModification T w T' w') (x : ℂ) :
    IsSurgeryValue r T' w' x ↔ IsSurgeryValue r T w x := by
  have : r.AtLeastTwo := ⟨hr⟩
  have hloop := Export.CGPTriple.exists_circle_of_loop hw
  refine ⟨Export.CGPTriple.isSurgeryValue_of_isProjectiveModification hc hloop hmod, fun hx => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc'⟩ := id hmod
  obtain ⟨C, f, T₀, w₀, hf⟩ := Export.CGPTriple.exists_closedTriple T' w'
  have : ConnectedSpace C.carrier := f.surjective.connectedSpace f.continuous
  obtain ⟨y, hy⟩ :=
    hf.exists_isSurgeryValue_of_notIntegral hx.1 hc' hmod.exists_circle_not_integral
  rwa [Export.CGPTriple.isSurgeryValue_unique hx
    (Export.CGPTriple.isSurgeryValue_of_isProjectiveModification hc hloop hmod hy)]

end Checks.ProjectiveModification
