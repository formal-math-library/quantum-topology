/-
Families of cut surfaces closed under shifts and surgery.
-/
import Canon.Bridge.Proofs.Manifold3.AnnularSurgery.Parallel
import Canon.Bridge.Proofs.Manifold3.TopSurface.Existence

/-!
# Families of surfaces closed under surgery

A least surface is least among the cut surfaces, or at the first level among those whose class is
not fibred. Both families contain the levels of the slabs of their members, and a component of
every injective bounded surface off which each map to the circle lifts that lifts off a member.

## Main definitions

* `NormalSurfaces.Haken.Hierarchy.IsSurgeryClosed`

## Main results

* `NormalSurfaces.Haken.Hierarchy.isSurgeryClosed_isCutSurface`
* `NormalSurfaces.Haken.Hierarchy.isSurgeryClosed_isTopCutSurface`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken.Hierarchy

open Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- A family of cut surfaces with the levels of the slabs of its members and, of every injective
bounded surface that inherits the lifts of a member, a component. -/
structure IsSurgeryClosed (Q : Set M → Prop) : Prop where
  isCutSurface : ∀ {U : Set M}, Q U → IsCutSurface U
  levelSurface : ∀ {U : Set M}, Q U → ∀ (D : CutFrame U) {r : ℝ}, |r| ≤ 3 / 2 →
    Q (D.levelSurface r)
  component : ∀ {U : Set M}, Q U → ∀ {T : Set M}, IsSmoothTwoSidedSurface T → IsPi1Injective T →
    (∀ x ∈ T, (connectedComponentIn T x ∩ manifoldBoundary 3 M).Nonempty) →
    (∀ (f : C(M, Circle)) (θ : M → ℝ), ContinuousOn θ Uᶜ → (∀ x ∉ U, Circle.exp (θ x) = f x) →
      ∃ θ' : M → ℝ, ContinuousOn θ' Tᶜ ∧ ∀ x ∉ T, Circle.exp (θ' x) = f x) →
    ∃ x ∈ T, Q (connectedComponentIn T x)

/-- The cut surfaces are such a family. -/
theorem isSurgeryClosed_isCutSurface : IsSurgeryClosed (IsCutSurface (M := M)) where
  isCutSurface := id
  levelSurface hU D _ hr := D.isCutSurface_levelSurface hU hr
  component := by
    rintro U ⟨-, -, -, -, f, ⟨θ, hθ, hθf⟩, hno⟩ T hT hTi hTb hlift
    obtain ⟨θ', hθ', hθ'f⟩ := hlift f θ hθ hθf
    exact exists_component_isCutSurface hT hTi hTb f hθ' hθ'f hno

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A map that is not fibred stays so after a homeomorphism. -/
theorem IsNonFibredMap.comp_homeomorph {f : C(M, Circle)} (hf : IsNonFibredMap f) {X : Type}
    [TopologicalSpace X] (G : X ≃ₜ M) :
    IsNonFibredMap (f.comp ⟨G, G.continuous⟩) := fun x hfg => hf (G x) <| by
  let Φ : FundamentalGroup X x →* FundamentalGroup M (G x) :=
    FundamentalGroup.map ⟨G, G.continuous⟩ x
  have hΦ : Surjective Φ := fun γ => by
    induction γ using Path.Homotopic.Quotient.ind with | mk l => ?_
    refine ⟨Path.Homotopic.Quotient.mk
      ((l.map G.symm.continuous).cast (G.symm_apply_apply x).symm (G.symm_apply_apply x).symm),
      ?_⟩
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    exact G.apply_symm_apply (l t)
  have hker : (windingHom f (G x)).ker = (windingHom (f.comp ⟨G, G.continuous⟩) x).ker.map Φ := by
    refine le_antisymm (fun γ hγ => ?_) ?_
    · obtain ⟨δ, rfl⟩ := hΦ γ
      exact ⟨δ, (windingHom_map f ⟨G, G.continuous⟩ x δ).trans hγ, rfl⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact (windingHom_map f ⟨G, G.continuous⟩ x δ).symm.trans hδ
  rw [hker, Subgroup.fg_iff_submonoid_fg]
  exact ((Subgroup.fg_iff_submonoid_fg _).1 hfg).map _

/-- The levels of the slab of a cut surface whose class is not fibred are such surfaces. -/
theorem IsTopCutSurface.levelSurface {S : Set M} (hS : IsTopCutSurface S) (D : CutFrame S)
    {r : ℝ} (hr : |r| ≤ 3 / 2) : IsTopCutSurface (D.levelSurface r) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := D.isCutSurface_levelSurface hS.isCutSurface hr
  obtain ⟨hsm, -, -, -, f, ⟨θ, hθ, hθf⟩, hno, hf⟩ := hS
  obtain ⟨G, hbd, hG⟩ := D.exists_slide hsm.1 hr
  refine ⟨h1, h2, h3, h4, f.comp ⟨G, G.continuous⟩,
    ⟨θ ∘ G, hθ.comp G.continuous.continuousOn fun y hy h => hy ((hG y).1 h),
      fun y hy => hθf _ fun h => hy ((hG y).1 h)⟩,
    fun ⟨L, hL', hLf⟩ => hno ⟨L ∘ G.symm, hL'.comp G.symm.continuous.continuousOn fun z hz =>
      (hbd _).1 (by rwa [G.apply_symm_apply]), fun z hz => ?_⟩, hf.comp_homeomorph G⟩
  exact (hLf _ ((hbd _).1 (by rwa [G.apply_symm_apply]))).trans
    (congrArg f (G.apply_symm_apply z))

/-- The cut surfaces whose class is not fibred are such a family. -/
theorem isSurgeryClosed_isTopCutSurface [ConnectedSpace M] :
    IsSurgeryClosed (IsTopCutSurface (M := M)) where
  isCutSurface := IsTopCutSurface.isCutSurface
  levelSurface hU D _ hr := hU.levelSurface D hr
  component := by
    rintro U ⟨-, -, -, -, f, ⟨θ, hθ, hθf⟩, hno, hf⟩ T hT hTi hTb hlift
    obtain ⟨θ', hθ', hθ'f⟩ := hlift f θ hθ hθf
    exact exists_component_isTopCutSurface hT hTi hTb f hθ' hθ'f hno hf

end NormalSurfaces.Haken.Hierarchy

end
