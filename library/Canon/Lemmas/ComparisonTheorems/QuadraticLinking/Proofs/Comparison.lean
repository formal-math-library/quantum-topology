/-
The quadratic linking function of a 3-manifold, by 4-manifolds and by surgery presentations.
-/
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.Main
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.DualityOnto
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.FillingNumber
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.Proofs.PresentationValue
import Canon.Lemmas.ComparisonTheorems.QuadraticLinking.TwoHandlebody
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.PositiveFrame
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.DualClass

/-!
# The values of the quadratic linking function

All 4-manifolds with the given boundary give one value of the quadratic linking function, and the
handlebody of a surgery presentation is one of them.  So this value is the one that all surgery
presentations give.

## Main results

* `ComparisonTheorems.QuadraticLinking.eq_of_isLinkingValue`: there is at most one value.
* `ComparisonTheorems.QuadraticLinking.exists_isLinkingValue`: there is a value.
* `ComparisonTheorems.QuadraticLinking.isLinkingValue_iff`: it is given by any products in the handlebody
  of a surgery.
* `ComparisonTheorems.QuadraticLinking.isLinkingFunctionValue_iff_isLinkingValue`: it is the value of the
  surgery presentations.
-/

open AlgebraicTopology FurtherNotions.QuadraticCorrection CGP.IsQuadraticLinkingValue
open scoped Manifold ContDiff

namespace ComparisonTheorems.QuadraticLinking

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {τ : SmoothEulerStructure (𝓡 3) M}
  {u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) 1}
  {x x' : SecondHomology M (ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ))}
  {q q' : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)}

/-- **All 4-manifolds give one value** at the Poincaré duals of a class. -/
theorem eq_of_isLinkingValue (hx : IsPoincareDual o u x) (hx' : IsPoincareDual o u x')
    (h : IsLinkingValue o τ x q) (h' : IsLinkingValue o τ x' q') : q = q' := by
  obtain ⟨e, he⟩ := FloerAnalysis.exists_isPositiveFrame { carrier := M, orientation := o }
  obtain ⟨W, _, _, _, _, _, oW, z, j, S, c, v, y, hz, hj, hS, hc, hv, hy, rfl⟩ := h
  obtain ⟨W', _, _, _, _, _, oW', z', j', S', c', v', y', hz', hj', hS', hc', hv', hy', rfl⟩ := h'
  obtain rfl := eq_of_isPoincareDual hv hx
  obtain rfl := eq_of_isPoincareDual hv' hx'
  obtain ⟨m, hm⟩ := exists_products_sub_eq_two_mul he hj hz hS hc hy hj' hz' hS' hc' hy'
  refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-m, ?_⟩)
  rw [zsmul_one, Int.cast_neg]
  simp only [intersection]
  linear_combination (1 / 2 : ℂ) * hm

/-- **There is a value**, by the handlebody of a surgery presentation. -/
theorem exists_isLinkingValue (hx : IsPoincareDual o u x) : ∃ q, IsLinkingValue o τ x q :=
  let ⟨_, _, _, _, _, _, h⟩ := exists_isPresentation_of_manifold o τ u
  ⟨_, isLinkingValue_of_isPresentation h hx⟩

/-- **The value by products** in the handlebody of a surgery. -/
theorem isLinkingValue_iff {p r : ℂ} (h : FurtherNotions.HasSurgeryProducts o τ u p r)
    (hx : IsPoincareDual o u x) : IsLinkingValue o τ x q ↔
      q = ((-(1 / 2) * (p - r) : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (1 : ℂ)) := by
  obtain ⟨W, _, _, _, _, _, oW, z, j, S, c, y, hz, hj, hS, hc, hy, rfl, rfl⟩ :=
    exists_filling_of_hasSurgeryProducts h
  have h' : IsLinkingValue o τ x _ :=
    ⟨W, _, ‹_›, ‹_›, _, ‹_›, oW, z, j, S, c, u, y, hz, hj, hS, hc, hx, hy, rfl⟩
  exact ⟨fun hq => eq_of_isLinkingValue hx hx hq h', fun hq => hq ▸ h'⟩

/-- **The value by surgery presentations** is that of the 4-manifolds with the given boundary. -/
theorem isLinkingFunctionValue_iff_isLinkingValue :
    IsLinkingFunctionValue o τ x q ↔ IsLinkingValue o τ x q := by
  refine ⟨fun ⟨⟨u, n, L, T, g, β, c, hu, h⟩, hall⟩ => ?_, fun h => ⟨?_, fun u n L T g β c hu h' =>
    eq_of_isLinkingValue hu hu h (isLinkingValue_of_isPresentation h' hu)⟩⟩
  · exact hall u n L T g β c hu h ▸ isLinkingValue_of_isPresentation h hu
  · obtain ⟨u, hu⟩ := exists_isPoincareDual_eq o x
    obtain ⟨n, L, T, g, β, c, h'⟩ := exists_isPresentation_of_manifold o τ u
    exact ⟨u, n, L, T, g, β, c, hu, h'⟩

end ComparisonTheorems.QuadraticLinking
