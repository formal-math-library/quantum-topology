/-
Surfaces in which the boundary circle of a compact surface is one point.
-/
import Canon.Lemmas.BorderedFloer.CompactDiagram.ClockwisePolar
import Canon.Lemmas.HQFT.AbsorbCylinder

/-!
# The collapse of the boundary circle

A compact oriented surface with one boundary circle is mapped to a closed oriented surface, in which
the boundary circle is one point.  There a collar becomes a disc with its polar coordinates, and
away from the boundary nothing changes.  After the surface has been squeezed into itself along the
collar the map is an embedding, onto the complement of a round disc.

## Main definitions

* `BorderedFloer.IsCollapse`: the maps that collapse the boundary circle.

## Main results

* `BorderedFloer.IsCollapse.comp_diffeomorph`: a diffeomorphism of the target can follow.
* `BorderedFloer.IsCollapse.squeeze`: the embedding of the surface.
-/

open Set Filter Function Manifold Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace BorderedFloer

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold J' ∞ M']

/-- The map `θ` from a surface to an oriented surface collapses the boundary to a point, in the
middle of the disc `i`, in which the collar `c` has clockwise polar coordinates. -/
structure IsCollapse (o : Manifold.Orientation (𝓡∂ 2) S)
    (c : EuclideanHalfSpace 1 × Circle → S) (oM : Manifold.Orientation J M) (i : ℂ → M)
    (θ : S → M) : Prop where
  /-- The disc is a local diffeomorphism. -/
  isLocalDiffeomorph_disc : IsLocalDiffeomorph 𝓘(ℝ, ℂ) J ∞ i
  /-- The disc is embedded. -/
  injective_disc : Injective i
  /-- The disc is positive. -/
  preserves_disc : PlanarDomain.planeOrientation.Preserves oM i
  /-- The collar becomes the disc. -/
  apply_collar : ∀ p, θ (c p) = i (clockPoint p)
  /-- The map is surjective. -/
  surjective : Surjective θ
  /-- Only points of the boundary are identified. -/
  eq_or : ∀ x y, θ x = θ y → x = y ∨ (𝓡∂ 2).IsBoundaryPoint x ∧ (𝓡∂ 2).IsBoundaryPoint y
  /-- Inside the map is a positive local diffeomorphism. -/
  interior : ∀ x, (𝓡∂ 2).IsInteriorPoint x → IsLocalDiffeomorphAt (𝓡∂ 2) J ∞ θ x ∧
    o.PreservesAt oM θ x

namespace IsCollapse

variable {o : Manifold.Orientation (𝓡∂ 2) S} {c : EuclideanHalfSpace 1 × Circle → S}
  {oM : Manifold.Orientation J M} {oM' : Manifold.Orientation J' M'} {i : ℂ → M} {θ : S → M}

/-- Interior points are not identified with others. -/
theorem eq_of_isInteriorPoint (h : IsCollapse o c oM i θ) {x y : S}
    (hx : (𝓡∂ 2).IsInteriorPoint x) (hxy : θ x = θ y) : x = y :=
  (h.eq_or x y hxy).resolve_right fun h' =>
    ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx h'.1

/-- A positive diffeomorphism can follow. -/
theorem comp_diffeomorph (h : IsCollapse o c oM i θ) (Ψ : M ≃ₘ^∞⟮J, J'⟯ M')
    (hΨ : oM.Preserves oM' Ψ) : IsCollapse o c oM' (Ψ ∘ i) (Ψ ∘ θ) where
  isLocalDiffeomorph_disc u :=
    IsLocalDiffeomorphAt.comp _ _ (h.isLocalDiffeomorph_disc u) (Ψ.isLocalDiffeomorph _)
  injective_disc := Ψ.injective.comp h.injective_disc
  preserves_disc u := (hΨ _).comp (h.preserves_disc u) (Ψ.contMDiff.mdifferentiable (by simp) _)
    (h.isLocalDiffeomorph_disc.contMDiff.mdifferentiable (by simp) _)
  apply_collar p := congrArg Ψ (h.apply_collar p)
  surjective := Ψ.surjective.comp h.surjective
  eq_or x y hxy := h.eq_or x y (Ψ.injective hxy)
  interior x hx := ⟨IsLocalDiffeomorphAt.comp _ _ (h.interior x hx).1 (Ψ.isLocalDiffeomorph _),
    (hΨ _).comp (h.interior x hx).2 (Ψ.contMDiff.mdifferentiable (by simp) _)
      ((h.interior x hx).1.contMDiffAt.mdifferentiableAt (by simp))⟩

/-- **The squeezed surface is the complement of a disc.** -/
theorem squeeze [T2Space S] (h : IsCollapse o c oM i θ)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hci : Injective c)
    (hcb : ∀ x, (𝓡∂ 2).IsBoundaryPoint x ↔ ∃ z, c (halfLineMk 0, z) = x)
    (Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hmono : StrictMono Φ) (h0 : 0 < Φ 0) {R : ℝ}
    (hR : ∀ t, R ≤ t → Φ t = t) :
    ContMDiff (𝓡∂ 2) J ∞ (θ ∘ collarTwist c Φ) ∧ Injective (θ ∘ collarTwist c Φ) ∧
      o.Preserves oM (θ ∘ collarTwist c Φ) ∧
      range (θ ∘ collarTwist c Φ) = (i '' ball 0 (Φ 0))ᶜ := by
  have hΦ : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => h0.le.trans (hmono.monotone ht)
  have hd : ∀ t, deriv Φ t ≠ 0 := fun t ht => by
    have h1 : (mfderiv 𝓘(ℝ) 𝓘(ℝ) Φ t : ℝ →L[ℝ] ℝ) 1 = (mfderiv 𝓘(ℝ) 𝓘(ℝ) Φ t : ℝ →L[ℝ] ℝ) 0 := by
      rw [map_zero, mfderiv_eq_fderiv]
      exact ht
    exact (one_ne_zero : (1 : ℝ) ≠ 0)
      (((Φ.isLocalDiffeomorph t).mfderivToContinuousLinearEquiv (by simp)).injective h1)
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (collarTwist c Φ) :=
    contMDiff_collarTwist hc hci Φ.contMDiff.contDiff hΦ hR
  have hint : ∀ x, (𝓡∂ 2).IsInteriorPoint (collarTwist c Φ x) := fun x => by
    rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint, hcb]
    rintro ⟨z, hz⟩
    by_cases hx : x ∈ range c
    · obtain ⟨q, rfl⟩ := hx
      rw [collarTwist_apply hci, hci.eq_iff] at hz
      have h1 := congrArg (fun q => halfLineCoord q.1) hz
      dsimp only at h1
      rw [halfLineCoord_map (hΦ _ (halfLineCoord_nonneg _)), halfLineCoord_mk, max_self] at h1
      exact (h0.trans_le (hmono.monotone (halfLineCoord_nonneg q.1))).ne h1
    · exact hx ⟨_, hz.trans (collarTwist_of_notMem_range hx Φ)⟩
  refine ⟨fun x => ((h.interior _ (hint x)).1.contMDiffAt).comp x (hsm x), fun x y hxy => ?_,
    fun x => (h.interior _ (hint x)).2.comp
      (o.preserves_collarTwist hc hci Φ.contMDiff.contDiff hΦ hR hd x)
      ((h.interior _ (hint x)).1.contMDiffAt.mdifferentiableAt (by simp))
      (hsm.mdifferentiable (by simp) x), ?_⟩
  · refine injective_collarTwist hci hΦ hmono.injective.injOn ((h.eq_or _ _ hxy).resolve_right ?_)
    rintro ⟨h1, -⟩
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint x) h1
  · rw [range_comp, range_collarTwist_of_strictMono hci Φ hmono h0.le]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ ⟨u, hu, hux⟩
      have hu' : c (clockPolar u) ∈ c '' {q | halfLineCoord q.1 < Φ 0} := by
        refine mem_image_of_mem c ?_
        show halfLineCoord _ < _
        rw [← norm_clockPoint, clockPoint_clockPolar]
        exact mem_ball_zero_iff.1 hu
      rw [← clockPoint_clockPolar u, ← h.apply_collar] at hux
      rcases h.eq_or _ _ hux with h1 | ⟨-, h1⟩
      · exact hx (h1 ▸ hu')
      · obtain ⟨z, hz⟩ := (hcb x).1 h1
        refine hx ⟨_, ?_, hz⟩
        show halfLineCoord _ < _
        rwa [halfLineCoord_mk, max_self]
    · intro hy
      obtain ⟨x, rfl⟩ := h.surjective y
      refine ⟨x, fun ⟨q, hq, hqx⟩ => hy ⟨clockPoint q, ?_, ?_⟩, rfl⟩
      · rw [mem_ball_zero_iff, norm_clockPoint]
        exact hq
      · rw [← h.apply_collar, hqx]

end IsCollapse

end BorderedFloer

end
