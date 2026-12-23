/-
A least cut surface has no band that shortcuts it.
-/
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Compression
import Canon.Bridge.Proofs.Manifold3.BandSurgery.Euler
import Canon.Bridge.Proofs.Manifold3.BandSurgery.SideDisc
import Canon.Bridge.Proofs.Manifold3.TopSurface.Existence

/-!
# Bands on least cut surfaces

If the axis of a band on a cut surface is homotopic into it, and no arc of the rim closes it up
to a null loop of the boundary, then surgery along the band and compression give a cut surface
of smaller complexity. A map that lifts off the old surface has a lift on the new one, so a
class that is not fibred survives.

## Main results

* `Canon.IsSmoothTwoSidedSurface.exists_lift_on`
* `NormalSurfaces.Haken.Hierarchy.IsCutSurface.isTopCutSurface_of_lift`
* `NormalSurfaces.Haken.Hierarchy.exists_rimArc_of_band`
* `NormalSurfaces.Haken.Hierarchy.exists_rimArc_of_homotopic_axis`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- A map to the circle with a lift off a two-sided surface has a lift on it. -/
theorem IsSmoothTwoSidedSurface.exists_lift_on (hS : IsSmoothTwoSidedSurface S) (f : C(M, Circle))
    {θ : M → ℝ} (hθ : ContinuousOn θ Sᶜ) (hθf : ∀ x ∉ S, Circle.exp (θ x) = f x) :
    ∃ L : M → ℝ, ContinuousOn L S ∧ ∀ x ∈ S, Circle.exp (L x) = f x := by
  classical
  obtain ⟨D⟩ := hS.nonempty_cutFrame
  let h : I → Ioo (-3 : ℝ) 3 := fun t =>
    ⟨1 - t, by constructor <;> linarith [t.2.1, t.2.2]⟩
  let G : C(I × S, Circle) := ⟨fun q => f (D.slab (q.2, h q.1)),
    f.continuous.comp (D.isOpenEmbedding.continuous.comp (by fun_prop))⟩
  have hoff : ∀ s : S, D.slab (s, h 0) ∉ S := fun s hs => by
    have e : D.slab (s, h 0) = D.slab (⟨_, hs⟩, ⟨0, by norm_num⟩) :=
      (D.slab_zero ⟨_, hs⟩).symm
    have := congrArg (fun p : S × Ioo (-3 : ℝ) 3 => (p.2 : ℝ)) (D.isOpenEmbedding.injective e)
    simp [h] at this
  let top : C(S, ℝ) := ⟨fun s => θ (D.slab (s, h 0)),
    hθ.comp_continuous (D.isOpenEmbedding.continuous.comp (by fun_prop)) hoff⟩
  have h0 : ∀ s, G (0, s) = Circle.exp (top s) := fun s => (hθf _ (hoff s)).symm
  let K := Circle.isCoveringMap_exp.liftHomotopy G top h0
  have hK : ∀ q, Circle.exp (K q) = G q :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts G top h0)
  let L : M → ℝ := extend Subtype.val (fun s : S => K (1, s)) 0
  have hLs : ∀ s : S, L s = K (1, s) := fun s => Subtype.val_injective.extend_apply _ _ s
  refine ⟨L, continuousOn_iff_continuous_domRestrict.2 ?_, fun x hx => ?_⟩
  · exact (K.continuous.comp (by fun_prop)).congr fun s => (hLs s).symm
  · rw [hLs ⟨x, hx⟩, hK]
    show f (D.slab (⟨x, hx⟩, h 1)) = f x
    rw [show h 1 = ⟨0, by norm_num⟩ from Subtype.ext (by simp [h]), D.slab_zero]

end Canon

namespace NormalSurfaces.Haken.Hierarchy

open Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- A cut surface with a lift on it of a map that is not fibred and has no lift on the boundary
is a top cut surface. -/
theorem IsCutSurface.isTopCutSurface_of_lift [ConnectedSpace M] (h : IsCutSurface S)
    (f : C(M, Circle)) {L : M → ℝ} (hL : ContinuousOn L S)
    (hLf : ∀ x ∈ S, Circle.exp (L x) = f x)
    (hno : ¬ ∃ L : M → ℝ, ContinuousOn L (manifoldBoundary 3 M) ∧
      ∀ x ∈ manifoldBoundary 3 M, Circle.exp (L x) = f x)
    (hf : IsNonFibredMap f) : IsTopCutSurface S := by
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := M)
  obtain ⟨hS, hinj, hc, hb, g, ⟨θ, hθ, hθg⟩, hgno⟩ := h
  refine ⟨hS, hinj, hc, hb, g, ⟨θ, hθ, hθg⟩, hgno, fun x hfg => hf x ?_⟩
  obtain ⟨E, hE⟩ := hS.isTwoSided.exists_twoSidedCut hS.1.isCompact
  have hpc : IsPathConnected E.surface := by
    have : ConnectedSpace E.surface := isConnected_iff_connectedSpace.1 (hE ▸ hc)
    have : LocallyPathConnectedSpace E.surface := E.locallyPathConnectedSpace_surface
    exact isPathConnected_iff_pathConnectedSpace.2
      (pathConnectedSpace_iff_connectedSpace.2 inferInstance)
  have hgE : KillsSetLoops (windingHom g x) E.surfaceᶜ := by
    rw [hE]
    exact killsSetLoops_of_lift g hθ hθg
  have hfE : KillsSetLoops (windingHom f x) E.surface := by
    rw [hE]
    exact killsSetLoops_of_lift f hL hLf
  exact E.fg_ker_of_killsSetLoops hloc (windingHom_ne_one_of_no_lift g hgno x) hfg hgE hpc
    (windingHom_ne_one_of_no_lift f hno x) hfE

/-- **Least cut surfaces have no shortcuts.** If the axis of a band on a least cut surface in a
manifold with incompressible boundary is homotopic into the surface, an arc of the rim closes it
up to a null loop of the boundary. -/
theorem exists_rimArc_of_band [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (hS : IsCutSurface S)
    (hinc : ∀ γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, manifoldBoundary 3 M),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 M, M)).comp γ).Nullhomotopic →
        γ.Nullhomotopic)
    (hmin : ∀ U : Set M, IsCutSurface U → (IsTopCutSurface S → IsTopCutSurface U) →
      surfaceComplexity S ≤ surfaceComplexity U)
    (B : SlabBand S) (τ : Path (B.foot₁ : M) B.foot₀) (hτ : ∀ t, τ t ∈ S)
    (hnull : ((B.axis.map continuous_subtype_val).trans τ).Homotopic (Path.refl _)) :
    ∃ β : Path B.foot₁ B.foot₀, Injective β ∧ (∀ t, (β t : M) ∈ S) ∧
      (B.axis.trans β).Homotopic (Path.refl _) := by
  by_contra! hband
  have hS' := hS
  obtain ⟨hSs, hinj, hc, ⟨x, hxS, hxb⟩, f, ⟨θ, hθ, hθf⟩, hno⟩ := hS'
  obtain ⟨g₁, n₁, htype⟩ := hSs.exists_isOfType o hc
  have := htype.compactSpace
  have := htype.connectedSpace
  obtain ⟨g, b, ht, -, -⟩ :=
    htype.isOrientableManifold_other.exists_isSurfaceOfType (⟨x, hxS⟩ : S)
  have hb : 0 < b := by
    obtain ⟨circ⟩ := ht.boundaryComponents
    exact Fin.pos (circ (ConnectedComponents.mk ⟨⟨x, hxS⟩, (hSs.mem_boundary_iff _).2 hxb⟩))
  have hF := B.isSmoothTwoSidedSurface_surface hSs.1
  obtain ⟨θ', hθ', hθ'f⟩ := B.exists_lift_surface hSs.1 hc f hθ hθf
  obtain ⟨W, H, hW, hWI, hH, hzero, hreg, F, R, hFW, hR, hRn⟩ :=
    B.exists_sideDisc hSs hinj τ hτ hnull
  obtain ⟨U, hU, hlt, hUl⟩ := exists_isCutSurface_surfaceComplexity_lt_of_sideDisc o hF
    (B.isConnected_surface hSs.1 hc) (B.hasEulerChar_surface (ht.hasEulerChar hb)) f hθ' hθ'f hno
    hW hWI hH hzero hreg F hFW R hR B.crossing hRn
    fun γ => B.nullhomotopic_crossing_comp o hSs hc hinc hband γ
  refine hlt.not_ge ?_
  rw [← surfaceComplexity_eq ht]
  refine hmin U hU fun ⟨_, _, _, _, f₁, ⟨θ₁, hθ₁, hθ₁f⟩, hno₁, hf₁⟩ => ?_
  obtain ⟨θ₁', hθ₁', hθ₁'f⟩ := B.exists_lift_surface hSs.1 hc f₁ hθ₁ hθ₁f
  obtain ⟨L, hL, hLf⟩ := hUl f₁ (hF.exists_lift_on f₁ hθ₁' hθ₁'f)
  exact hU.isTopCutSurface_of_lift f₁ hL hLf hno₁ hf₁

/-- An arc of the boundary that is homotopic into a least cut surface, and in the boundary to
the axis of a band, closes up with an arc of the rim to a null loop of the boundary. -/
theorem exists_rimArc_of_homotopic_axis [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (hS : IsCutSurface S)
    (hinc : ∀ γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, manifoldBoundary 3 M),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 M, M)).comp γ).Nullhomotopic →
        γ.Nullhomotopic)
    (hmin : ∀ U : Set M, IsCutSurface U → (IsTopCutSurface S → IsTopCutSurface U) →
      surfaceComplexity S ≤ surfaceComplexity U)
    {a b : manifoldBoundary 3 M} (δ : Path a b) (γ : Path (a : M) b) (hγ : range γ ⊆ S)
    (hhom : (δ.map continuous_subtype_val).Homotopic γ) (B : SlabBand S) (h0 : B.foot₀ = a)
    (h1 : B.foot₁ = b) (hax : (B.axis.cast h0.symm h1.symm).Homotopic δ) :
    ∃ β : Path b a, Injective β ∧ (∀ t, (β t : M) ∈ S) ∧
      (δ.trans β).Homotopic (Path.refl a) := by
  subst h0 h1
  have hax' : B.axis.Homotopic δ := hax
  let i : C(manifoldBoundary 3 M, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have h : (B.axis.map i.continuous).Homotopic γ := (hax'.map i).trans hhom
  obtain ⟨β, hβ, hβS, hnull⟩ := exists_rimArc_of_band o hS hinc hmin B γ.symm
    (fun t => hγ ⟨_, rfl⟩) ((h.hcomp (Path.Homotopic.refl γ.symm)).trans
      ⟨(Path.Homotopy.reflTransSymm γ).symm⟩)
  exact ⟨β, hβ, hβS, ((hax'.symm).hcomp (Path.Homotopic.refl β)).trans hnull⟩

end NormalSurfaces.Haken.Hierarchy

end
