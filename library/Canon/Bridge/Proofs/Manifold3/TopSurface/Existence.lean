/-
Cut surfaces whose class is not fibred.
-/
import Canon.Bridge.Proofs.Manifold3.TopSurface.Class
import Canon.Manifold3.Hierarchy.Proofs.Bounded.ComponentCut

/-!
# Cut surfaces whose class is not fibred

The first surface of the hierarchy in hyperbolisation has a map to the circle, lifting off it and
not on the boundary, whose degree has a kernel that is not finitely generated.  If such a map lifts
off a surface then one of the components is such a surface: a component whose class has finitely
generated kernel carries that kernel, and as the given map kills its loops it would share it.
So surgery stays among these surfaces, and one of least complexity exists.

## Main definitions

* `NormalSurfaces.Haken.Hierarchy.IsNonFibredMap`
* `NormalSurfaces.Haken.Hierarchy.IsTopCutSurface`

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_component_isTopCutSurface`
* `NormalSurfaces.Haken.Hierarchy.exists_isTopCutSurface_minimal`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken.Hierarchy

open Canon

variable {M : Type} [TopologicalSpace M]

/-- A map to the circle is not fibred if at no point is the kernel of its degree finitely
generated. -/
def IsNonFibredMap (f : C(M, Circle)) : Prop := ∀ x : M, ¬ (windingHom f x).ker.FG

/-- The kernel of the degree is finitely generated at every point if at one. -/
theorem isNonFibredMap_of_exists [PathConnectedSpace M] {f : C(M, Circle)} {x : M}
    (h : ¬ (windingHom f x).ker.FG) : IsNonFibredMap f := fun y hy => h <| by
  let Φ := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath y x)
  have hmap : (windingHom f x).ker = (windingHom f y).ker.map Φ.toMonoidHom := by
    ext g
    rw [Subgroup.mem_map_equiv, MonoidHom.mem_ker, MonoidHom.mem_ker, windingHom_conj_path]
  rw [hmap, Subgroup.fg_iff_submonoid_fg]
  exact ((Subgroup.fg_iff_submonoid_fg _).1 hy).map _

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A connected bounded injective two-sided surface with a map to the circle that is not fibred,
lifts off the surface and has no lift on the boundary. -/
def IsTopCutSurface (S : Set M) : Prop :=
  IsSmoothTwoSidedSurface S ∧ IsPi1Injective S ∧ IsConnected S ∧
    (S ∩ manifoldBoundary 3 M).Nonempty ∧
    ∃ f : C(M, Circle),
      (∃ θ : M → ℝ, ContinuousOn θ Sᶜ ∧ ∀ x ∉ S, Circle.exp (θ x) = f x) ∧
      (¬ ∃ L : M → ℝ, ContinuousOn L (manifoldBoundary 3 M) ∧
        ∀ x ∈ manifoldBoundary 3 M, Circle.exp (L x) = f x) ∧ IsNonFibredMap f

omit [T2Space M] [CompactSpace M] in
/-- Such a surface is a cut surface. -/
theorem IsTopCutSurface.isCutSurface {S : Set M} (h : IsTopCutSurface S) : IsCutSurface S := by
  obtain ⟨h1, h2, h3, h4, f, h5, h6, -⟩ := h
  exact ⟨h1, h2, h3, h4, f, h5, h6⟩

variable [ConnectedSpace M]

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- A map without lift on the boundary has non-trivial degree at each point. -/
theorem windingHom_ne_one_of_no_lift (f : C(M, Circle))
    (hno : ¬ ∃ L : M → ℝ, ContinuousOn L (manifoldBoundary 3 M) ∧
      ∀ x ∈ manifoldBoundary 3 M, Circle.exp (L x) = f x) (x : M) :
    windingHom f x ≠ 1 := fun h => by
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨θ, hθ⟩ := exists_circleLift_of_windingHom_eq_one f x h
  exact hno ⟨θ, θ.continuous.continuousOn, fun y _ => hθ y⟩

/-- **A component of a surface of a map that is not fibred is a surface of this kind.** -/
theorem exists_component_isTopCutSurface {S₀ : Set M}
    (hS₀ : IsSmoothTwoSidedSurface S₀) (hinj₀ : IsPi1Injective S₀)
    (hS₀b : ∀ x ∈ S₀, (connectedComponentIn S₀ x ∩ manifoldBoundary 3 M).Nonempty)
    (f : C(M, Circle)) {θ : M → ℝ} (hθ : ContinuousOn θ S₀ᶜ)
    (hθf : ∀ x ∉ S₀, Circle.exp (θ x) = f x)
    (hno : ¬ ∃ L : M → ℝ, ContinuousOn L (manifoldBoundary 3 M) ∧
      ∀ x ∈ manifoldBoundary 3 M, Circle.exp (L x) = f x)
    (hf : IsNonFibredMap f) :
    ∃ x ∈ S₀, IsTopCutSurface (connectedComponentIn S₀ x) := by
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M)
  obtain ⟨a, ha, hC, hCi, hCc, hCb, g, ⟨θ', hθ', hθ'g⟩, hgno⟩ :=
    exists_component_isCutSurface hS₀ hinj₀ hS₀b f hθ hθf hno
  refine ⟨a, ha, hC, hCi, hCc, hCb, g, ⟨θ', hθ', hθ'g⟩, hgno, fun x hfg => hf x ?_⟩
  obtain ⟨E, hE⟩ := hC.isTwoSided.exists_twoSidedCut hC.1.isCompact
  obtain ⟨E₀, hE₀⟩ := hS₀.isTwoSided.exists_twoSidedCut hS₀.1.isCompact
  have hsub : E.surface ⊆ E₀.surface := by
    rw [hE, hE₀]
    exact connectedComponentIn_subset _ _
  have hpc : IsPathConnected E.surface := by
    have : ConnectedSpace E.surface := isConnected_iff_connectedSpace.1 (hE ▸ hCc)
    have : LocallyPathConnectedSpace E.surface := E.locallyPathConnectedSpace_surface
    exact isPathConnected_iff_pathConnectedSpace.2
      (pathConnectedSpace_iff_connectedSpace.2 inferInstance)
  have hgE : KillsSetLoops (windingHom g x) E.surfaceᶜ := by
    rw [hE]
    exact killsSetLoops_of_lift g hθ' hθ'g
  have hfE₀ : KillsSetLoops (windingHom f x) E₀.surface := E₀.killsSetLoops_surface <| by
    rw [hE₀]
    exact killsSetLoops_of_lift f hθ hθf
  have hfE : KillsSetLoops (windingHom f x) E.surface := fun w γ k hk =>
    hfE₀.apply_eq_one (v := Piece.ofSubset hsub (Piece.of w.2 (Path.Homotopic.Quotient.mk γ)))
      (by rw [← Piece.ofSubset_smul, (Piece.smul_mk_eq_iff k w.2 γ).2 hk])
  exact E.fg_ker_of_killsSetLoops hloc (windingHom_ne_one_of_no_lift g hgno x) hfg hgE hpc
    (windingHom_ne_one_of_no_lift f hno x) hfE

/-- A map without lift on the boundary, such that the maps that agree with it there are not
fibred, gives a surface of this kind, and one least for any well-ordered value. -/
theorem exists_isTopCutSurface_minimal (f₀ : C(M, Circle))
    (hno : ¬ ∃ L : M → ℝ, ContinuousOn L (manifoldBoundary 3 M) ∧
      ∀ x ∈ manifoldBoundary 3 M, Circle.exp (L x) = f₀ x)
    (hf₀ : ∀ f : C(M, Circle), EqOn f f₀ (manifoldBoundary 3 M) → IsNonFibredMap f)
    {α : Type*} [LinearOrder α] [WellFoundedLT α] (μ : Set M → α) :
    ∃ S : Set M, IsTopCutSurface S ∧ ∀ T, IsTopCutSurface T → μ S ≤ μ T := by
  obtain ⟨S₀, f, hS₀, hinj₀, hS₀b, hf, θ, hθ, hθf⟩ := exists_boundedSurface f₀
    fun ⟨θ, hθ⟩ => hno ⟨θ, θ.continuous.continuousOn, fun x _ => hθ x⟩
  obtain ⟨x, -, hx⟩ := exists_component_isTopCutSurface hS₀ hinj₀ hS₀b f hθ hθf
    (fun ⟨L, hL, hLf⟩ => hno ⟨L, hL, fun x hx => (hLf x hx).trans (hf hx)⟩) (hf₀ f hf)
  obtain ⟨_, ⟨S, hS, rfl⟩, hmin⟩ :=
    wellFounded_lt.has_min (μ '' {S | IsTopCutSurface S}) ⟨_, _, hx, rfl⟩
  exact ⟨S, hS, fun T hT => not_lt.1 (hmin _ ⟨T, hT, rfl⟩)⟩

end NormalSurfaces.Haken.Hierarchy

end
