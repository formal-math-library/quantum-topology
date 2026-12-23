import Canon.AlgebraicTopology.Manifold.IntersectionForm
import Canon.AlgebraicTopology.Manifold.IntersectionForm.KirbySiebenmann

open scoped Manifold ContDiff

namespace HT.Witnesses.AlgebraicTopology.Manifold.IntersectionForm

/-- `M × ℝ` admits a boundaryless `C^∞` atlas on some model space (the right-hand side of
`Manifold.KirbySiebenmannInvariant.eq_zero_iff`). -/
def ProductSmoothable (M : Type) [TopologicalSpace M] : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (H : Type)
    (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (_ : I.Boundaryless)
    (_ : ChartedSpace H (M × ℝ)), IsManifold I ∞ (M × ℝ)

/-- Reduction: a Kirby–Siebenmann invariant exists once every connected closed topological
4-manifold `M` with `M × ℝ` non-smoothable has a nonzero class in `H⁴(M; ℤ/2)`. -/
theorem nonempty_kirbySiebenmannInvariant_of_ne_zero
    (h : ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
      [CompactSpace M] [T2Space M] [ConnectedSpace M], ¬ ProductSmoothable M →
        ∃ x : (TopCat.of M).singularCohomology (ZMod 2) 4, x ≠ 0) :
    Nonempty Manifold.KirbySiebenmannInvariant := by
  classical
  refine ⟨{ toFun := fun M _ _ _ _ _ =>
              if hs : ProductSmoothable M then 0 else (h M hs).choose
            eq_zero_iff := fun M _ _ _ _ _ => ?_ }⟩
  by_cases hs : ProductSmoothable M
  · simp only [dif_pos hs, true_iff]
    exact hs
  · simp only [dif_neg hs]
    exact iff_of_false (h M hs).choose_spec hs

end HT.Witnesses.AlgebraicTopology.Manifold.IntersectionForm
