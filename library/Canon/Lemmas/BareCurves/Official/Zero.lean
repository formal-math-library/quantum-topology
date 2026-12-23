/-
Lemmas only: classes without curves do not count.
-/
import Canon.Lemmas.BareCurves.Value.Brane

/-!
# Classes without curves do not count

## Main result

* `BareCurves.IsBraneSeries.eq_zero`: the count of a class without curves is zero.
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : EndoField E X} {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {σ : SymplecticForm 𝓘(ℝ, E) X} {hJ : IsAlmostComplexStructure J}

/-- If there are no curves of a class without closed components, **then its count is zero**. -/
theorem IsBraneSeries.eq_zero
    {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {x : CompletedSkein F}
    (hx : IsBraneSeries B σ hJ A x) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ u ∈ BareMap.reduced (range i), ∀ J' : u.carrier → EndoField E X,
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) →
        u.IsHolomorphic J' → ¬ HasClass (range i) u.toFun A) : x = 0 := by
  refine Subtype.ext (funext fun N => ?_)
  obtain ⟨n, rfl⟩ : ∃ n, N = 1 - n := ⟨1 - N, (sub_sub_cancel 1 N).symm⟩
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (x.1 (1 - n))
  obtain ⟨f, -, hf⟩ := (hx n y).2 hy.symm
  refine (hx n 0).1 ⟨0, ⟨ε, hε, fun u J' hJ' hu _ hA _ _ _ =>
    ⟨fun hr => (h u hr J' hJ' hu hA).elim, fun _ => rfl⟩⟩, fun V _ _ π hπ => ?_⟩
  simpa using (hf V π hπ).map (0 : V →ₗ[ℚ] V)

end BareCurves
