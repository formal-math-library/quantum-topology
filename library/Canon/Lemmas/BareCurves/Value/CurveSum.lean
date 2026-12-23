/-
Lemmas only: area and Euler characteristic of disjoint unions of curves.
-/
import Canon.Lemmas.BareCurves.Value.AddedCurve
import Canon.Lemmas.Manifold.CompactHomologyFinite

/-!
# Disjoint unions of curves

## Main results

* `BareCurves.area_sum`, `BareCurves.eulerCharacteristic_sum`: area and Euler characteristic of a
  disjoint union.
* `BareCurves.isHolomorphic_sum`, `BareCurves.isHolomorphic_of_sum`: disjoint unions of holomorphic
  curves are holomorphic, and so are their parts.
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {L : Set X} {u v : BareMap L}

omit [ChartedSpace E X] in
/-- **The Euler characteristic** of a disjoint union is the sum. -/
theorem eulerCharacteristic_sum (u v : BareMap L) : eulerCharacteristic (u.sum v).carrier =
    eulerCharacteristic u.carrier + eulerCharacteristic v.carrier := by
  obtain ⟨n, hn⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) u.carrier
  obtain ⟨m, hm⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) v.carrier
  exact ((hn.mono (le_max_left n m)).sum (hm.mono (le_max_right n m))).2

/-- **Disjoint unions** of holomorphic curves are holomorphic. -/
theorem isHolomorphic_sum {J : EndoField E X} (hu : u.IsHolomorphic fun _ => J)
    (hv : v.IsHolomorphic fun _ => J) : (u.sum v).IsHolomorphic fun _ => J := by
  refine ⟨hu.1.sumElim hv.1, ?_⟩
  rintro (p | p)
  · have h1 := hu.2 p
    rw [← mfderiv_sum_inl (v := v)] at h1
    exact h1
  · have h1 := hv.2 p
    rw [← mfderiv_sum_inr (u := u)] at h1
    exact h1

/-- The parts of a holomorphic disjoint union are holomorphic. -/
theorem isHolomorphic_of_sum {J : (u.sum v).carrier → EndoField E X}
    (h : (u.sum v).IsHolomorphic J) :
    (u.IsHolomorphic fun p => J (.inl p)) ∧ v.IsHolomorphic fun p => J (.inr p) := by
  refine ⟨⟨h.1.comp ContMDiff.inl, fun p => ?_⟩, ⟨h.1.comp ContMDiff.inr, fun p => ?_⟩⟩
  · have h1 := h.2 (.inl p)
    rw [mfderiv_sum_inl] at h1
    exact h1
  · have h1 := h.2 (.inr p)
    rw [mfderiv_sum_inr] at h1
    exact h1

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **The area** of a disjoint union is the sum. -/
theorem area_sum (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) (σ : SymplecticForm 𝓘(ℝ, E) X) :
    area (u.sum v) σ = area u σ + area v σ :=
  integral_pullback_sumElim
    (StatementNotions.CurveArea.isSmoothForm_and_extDeriv_eq_zero σ).1 hu hv

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type}
  [TopologicalSpace X'] [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type}
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o' : Orientation (𝓡 3) M'} {o : Orientation (𝓡 3) M}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {σ' : SymplecticForm 𝓘(ℝ, E') X'}
  {J' : EndoField E' X'} {i' : M' → X'} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {i : M → X} {φ : X' → X} {ψ : M' → M}

/-- A disjoint union of curves in an open part. -/
theorem IsOpenPart.push_sum (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ)
    (u v : BareMap (range i')) : h.push (u.sum v) = (h.push u).sum (h.push v) := by
  have h1 : φ ∘ Sum.elim u.toFun v.toFun = Sum.elim (φ ∘ u.toFun) (φ ∘ v.toFun) :=
    Sum.comp_elim _ _ _
  simp only [IsOpenPart.push, BareMap.sum, h1]
  rfl

end BareCurves
