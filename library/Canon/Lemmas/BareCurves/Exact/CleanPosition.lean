/-
Lemmas only: clean curves are those without defects and nodes.
-/
import Canon.Lemmas.BareCurves.Chain.Generic
import Canon.Lemmas.BareCurves.ChartMaps
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps

/-!
# Clean curves and their defects

## Main results

* `BareCurves.IsClean.defects_eq_empty`: clean curves have no defects.
* `BareCurves.isClean_of_nodes_eq_empty`: curves without defects and nodes are clean.
-/

open Function Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {i : M → X} {u : BareMap (range i)}

/-- **Clean curves have no defects.** -/
theorem IsClean.defects_eq_empty (hu : IsClean E u) (j : ℕ) :
    defects (E := E) i u.toFun j = ∅ := by
  refine eq_empty_of_forall_notMem fun Q hQ => ?_
  match j, hQ with
  | 0, ⟨p, _, _, hp⟩ => exact hu.curveDeriv_ne_zero p hp
  | 1, ⟨p, _, hp⟩ => exact hu.curveDeriv_ne_zero p hp
  | 2, ⟨p, _, q, _, _, hpq, h, _⟩ => exact hpq (hu.2.1 h)
  | 3, ⟨p, hp, q, hq, _, h⟩ =>
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 hp (hu.2.1 h ▸ hq)
  | 4, ⟨p, hp, q, _, _, h, hpq⟩ =>
    obtain ⟨m, hm, -⟩ := hpq (hu.2.1 h)
    exact hu.2.2.2 p hp ⟨m, hm⟩
  | 5, ⟨P, hP, _, _, h⟩ => exact absurd (hP (hu.2.1 (h 1))) (by decide)

/-- **Curves without defects and nodes are clean.** -/
theorem isClean_of_nodes_eq_empty [IsManifold 𝓘(ℝ, E) ∞ X] {J' : u.carrier → EndoField E X}
    (hJ' : ∀ p x, (J' p x).comp (J' p x) = -ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x))
    (hu : u.IsHolomorphic J') (h1 : defects (E := E) i u.toFun 1 = ∅)
    (h : nodes i u.toFun = ∅) : IsClean E u := by
  refine ⟨hu.1, fun p q hpq => by_contra fun hne => ?_, fun p => ?_, fun p hp hpi => ?_⟩
  · exact h.le (.inl ⟨q, Ne.symm hne, hpq.symm⟩ : p ∈ nodes i u.toFun)
  · refine (injective_curveDeriv_or_eq_zero fun b =>
      hu.curveDeriv_turn (hJ' p _) b).resolve_right fun hp => ?_
    exact h1.le (⟨p, rfl, hp⟩ : {p} ∈ defects (E := E) i u.toFun 1)
  · exact h.le (.inr ⟨hp, hpi⟩ : p ∈ nodes i u.toFun)

end BareCurves
