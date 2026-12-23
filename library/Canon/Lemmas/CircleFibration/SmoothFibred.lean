import Canon.Lemmas.CircleFibration.SurfaceFibre
import Canon.Lemmas.CircleFibration.Smooth
import Canon.Lemmas.Manifold.FibreOrientation
import Canon.Lemmas.Bordism.CompactSurface

/-!
# Smooth fibrations of 3-manifolds over the circle are fibrations

A smooth fibre bundle `f : N → S¹` of a compact oriented 3-manifold, possibly with boundary, has
compact orientable surfaces as fibres: the fibre of a smooth local trivialisation is a compact
smooth surface with boundary, it is orientable because `N` and the circle are, and a compact
oriented smooth surface with boundary is a finite union of surfaces of finite type.  So `f`
realises its class in the sense of `Manifold3.FibersOverCircle`.

## Main result

* `Manifold3.fibersOverCircle_of_smooth`: the class induced by a smooth fibre bundle of a compact
  oriented 3-manifold over the circle fibers over the circle.
-/

open Bundle
open scoped Manifold ContDiff

namespace Manifold3

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]

/-- **The class of a smooth fibre bundle over the circle is fibred.**  Let `N` be a compact
oriented smooth 3-manifold, possibly with boundary, and `f : N → S¹` a smooth fibre bundle whose
fibres are smooth surfaces with boundary: every point of the circle lies in the base set `U` of
a local trivialisation `f⁻¹(U) ≅ U × F` that is smooth in both directions.  Then the class that
`f` induces on fundamental groups fibers over the circle in the sense of
`Manifold3.FibersOverCircle`: the fibres of `f` are compact orientable surfaces. -/
theorem fibersOverCircle_of_smooth [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) {x₀ : N} (f : C(N, Circle))
    (h : ∀ b : Circle, ∃ (F : Type) (_ : TopologicalSpace F)
        (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F)
        (e : Trivialization F f), b ∈ e.baseSet ∧
        ContMDiffOn (𝓡∂ 3) ((𝓡 1).prod (𝓡∂ 2)) ∞ e e.source ∧
        ContMDiffOn ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞ e.toOpenPartialHomeomorph.symm e.target)
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    (hφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) :
    FibersOverCircle φ := by
  refine fibersOverCircle_iff_forall_hasChiMinus.2
    ⟨f, Topology.CircleBundle.exists_trivialization_of_smooth f h, fun b => ?_, hφ⟩
  obtain ⟨F, _, _, _, e, hb, he, he'⟩ := h b
  have : T2Space F := e.t2Space_fiber ⟨_, hb⟩
  have : CompactSpace F := e.compactSpace_fiber f.continuous ⟨_, hb⟩
  obtain ⟨oF⟩ := nonempty_orientation_fibre o f e ⟨_, hb⟩ he he'
  obtain ⟨c, hc⟩ := BordismB.exists_hasChiMinus_of_compact oF
  exact ⟨c, hc.of_homeomorph (e.preimageSingletonHomeomorph hb).symm⟩

end Manifold3
