/-
The tunnel number in terms of arbitrary smooth arcs and regular neighbourhoods.
-/
import Canon.Lemmas.Checks.HeegaardSpine
import Canon.Lemmas.Checks.Proofs.NeighbourhoodExterior
import Canon.Lemmas.Checks.Proofs.RegularTunnels
import Canon.Lemmas.Checks.Tunnels.AlignedFunction
import Canon.Lemmas.Checks.Tunnels.LevelFunction
import Canon.Lemmas.Checks.Tunnels.Proofs.ArcSystem
import Canon.Lemmas.Checks.Tunnels.Proofs.Orientability
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TunnelFrame

/-!
# The standard tunnel number

The regular neighbourhoods in the definition of the tunnel number are in a normal form.  In a closed
three-manifold this changes nothing: with arbitrary smooth arcs attached to a knot, and arbitrary
smooth regular neighbourhoods of their union with the knot, the same numbers of arcs have
handlebodies as exteriors.

## Main results

* `Checks.Tunnels.IsArcSystem.exists_isTunnelNeighbourhood`: if the exterior of some regular
  neighbourhood of a knot and arcs is a handlebody, then so is that of one in normal form.
* `Checks.Tunnels.tunnelNumber_eq`: the tunnel number is the standard one.
-/

open FloerAnalysis.Surgery Function Supplements Manifold3 Manifold3.TunnelFilling Set Topology
open scoped Manifold ContDiff

namespace Checks.Tunnels

section Image

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {X N : Set M} {g : ℕ}

/-- The image of a smooth regular neighbourhood of `X` under a homeomorphism that is smooth off
`X`. -/
theorem isSmoothRegularNeighbourhood_image (Φ : M ≃ₜ M)
    (hΦ : ∀ x ∉ X, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ x)
    (hN : IsSmoothRegularNeighbourhood 3 X N) :
    IsSmoothRegularNeighbourhood 3 (Φ '' X) (Φ '' N) := by
  obtain ⟨-, r, ε, hε, hr, hr0, hrX, rfl, hreg⟩ := hN
  have hinv : ∀ x ∉ X, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Φ.symm (Φ x) := fun x hx => by
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (hΦ x hx).localInverse_isLocalDiffeomorphAt ?_
    filter_upwards [(hΦ x hx).localInverse_eventuallyEq_right] with y hy
    exact Φ.injective (hy.trans (Φ.apply_symm_apply y).symm)
  have hmem : ∀ y, y ∈ Φ '' X ↔ Φ.symm y ∈ X := fun y => by
    rw [Φ.image_eq_preimage_symm]
    rfl
  have h : IsLevelFunction (Φ '' X) ε (r ∘ Φ.symm) := by
    refine ⟨hε, hr.continuous.comp Φ.symm.continuous, fun y => hr0 _, fun y =>
      (hrX _).trans (hmem y).symm, fun y hy => ?_, fun y hy hyε h => ?_⟩
    · have h1 := hinv _ (fun h => hy ((hmem y).2 h))
      rw [Φ.apply_symm_apply] at h1
      exact (hr _).comp y h1.contMDiffAt
    · have h1 := hinv _ (fun h => hy ((hmem y).2 h))
      rw [Φ.apply_symm_apply] at h1
      rw [mfderiv_comp y (hr.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))] at h
      refine hreg _ hyε (fun h => hy ((hmem y).2 h)) (ContinuousLinearMap.ext fun v => ?_)
      obtain ⟨w, rfl⟩ := (h1.mfderivToContinuousLinearEquiv (by simp)).surjective v
      exact DFunLike.congr_fun h w
  have h1 := h.isSmoothRegularNeighbourhood
  rwa [show {y | (r ∘ Φ.symm) y ≤ ε} = Φ '' {x | r x ≤ ε} by
    rw [Φ.image_eq_preimage_symm]
    rfl] at h1

end Image

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {K : Knot.Link (𝓡 3) M 1} {t : ℕ} {τ : Fin t → ℝ → M}
  {N : Set M} {g : ℕ}

/-- Arcs which may be tangent to the knot can be replaced by arcs which are not. -/
theorem IsArcSystem.exists_isSmoothSystem_isSmoothHandlebody (h : IsArcSystem K τ)
    (hN : IsSmoothRegularNeighbourhood 3 (Spine.graph K τ) N)
    (hg : IsSmoothHandlebody g (closure Nᶜ)) :
    ∃ (τ' : Fin t → ℝ → M) (N' : Set M), IsSmoothSystem K τ' ∧
      IsSmoothRegularNeighbourhood 3 (Spine.graph K τ') N' ∧
        IsSmoothHandlebody g (closure N'ᶜ) := by
  obtain ⟨o⟩ := h.nonempty_orientation hN hg
  obtain ⟨T, -⟩ := K.exists_tube_of_compactSpace o
  obtain ⟨Φ, hK, hΦ, hτ⟩ := h.exists_isSmoothSystem T
  have hgraph : Spine.graph K (fun i => Φ ∘ τ i) = Φ '' Spine.graph K τ := by
    rw [Spine.graph, Spine.graph, image_union, image_iUnion, ← range_comp,
      show Φ ∘ K 0 = K 0 from funext hK]
    simp only [image_comp]
  refine ⟨fun i => Φ ∘ τ i, Φ '' N, hτ, ?_, ?_⟩
  · rw [hgraph]
    exact isSmoothRegularNeighbourhood_image Φ (fun x hx => hΦ x fun h => hx (.inl h)) hN
  · rw [← image_compl_eq Φ.bijective, ← Φ.image_closure]
    obtain ⟨-, r, ε, hε, hr, -, hrX, rfl, -⟩ := hN
    obtain ⟨f, hf, hinj, hfN⟩ := hg
    refine ⟨Φ ∘ f, fun q => (hf q).comp _ _ (hΦ _ fun hK => ?_), Φ.injective.comp_injOn hinj, by
      rw [image_comp, hfN]⟩
    have h1 : closure {x | r x ≤ ε}ᶜ ⊆ {x | ε ≤ r x} :=
      closure_minimal (fun x (hx : ¬r x ≤ ε) => (not_le.1 hx).le)
        (isClosed_le continuous_const hr.continuous)
    have h2 : ε ≤ r (f q) := h1 (hfN ▸ mem_image_of_mem f q.2)
    rw [(hrX (f q)).2 (.inl hK)] at h2
    exact hε.not_ge h2

/-- **Every regular neighbourhood of a knot with tunnels will do.**  In a closed three-manifold let
disjoint smooth arcs meet a knot exactly in their end points.  If the closed exterior of some
regular neighbourhood of their union with the knot is a handlebody, then so is that of a
neighbourhood in the normal form of the definition of the tunnel number, and it has the same genus.
-/
theorem IsArcSystem.exists_isTunnelNeighbourhood (h : IsArcSystem K τ)
    (hN : IsSmoothRegularNeighbourhood 3 (Spine.graph K τ) N)
    (hg : IsSmoothHandlebody g (closure Nᶜ)) :
    ∃ (τ' : Fin t → ℝ → M) (N' : Set M), K.IsTunnelNeighbourhood τ' N' ∧
      IsSmoothHandlebody g (closure N'ᶜ) := by
  obtain ⟨o⟩ := h.nonempty_orientation hN hg
  obtain ⟨τ', N', hτ', hN', hg'⟩ := h.exists_isSmoothSystem_isSmoothHandlebody hN hg
  obtain ⟨N'', h1, h2⟩ := hτ'.exists_isSmoothRegularNeighbourhood o
  exact ⟨τ', N'', h1, isSmoothHandlebody_closure_compl hN' h2 hg'⟩

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [CompactSpace M] in
/-- The standard ends of tunnels are over distinct points of the knot. -/
theorem injective_apply_endPoint (K : Knot.Link (𝓡 3) M 1) (t : ℕ) :
    Injective fun k : Fin t × Bool => K 0 (endPoint k 0) := fun j k h => by
  by_contra hjk
  obtain ⟨-, m, hm⟩ := K.injective' 0 0 _ _ h
  refine pairwise_endPoint t hjk (wrap_eq_zero_iff.2 ⟨m, 0, ?_⟩)
  ext i
  fin_cases i
  · simpa [mul_comm] using hm
  · simp [endPoint]
  · simp [endPoint]

/-- **The normal form is a regular neighbourhood of smooth arcs**, up to a diffeomorphism of the
exterior. -/
theorem exists_isSmoothRegularNeighbourhood_isSmoothHandlebody
    (h : K.IsTunnelNeighbourhood τ N) (hg : IsSmoothHandlebody g (closure Nᶜ)) :
    ∃ (τ' : Fin t → ℝ → M) (N' : Set M), IsSmoothSystem K τ' ∧
      IsSmoothRegularNeighbourhood 3 (Spine.graph K τ') N' ∧
        IsSmoothHandlebody g (closure N'ᶜ) := by
  obtain ⟨o⟩ := nonempty_orientation_of_isTunnelNeighbourhood h hg
  obtain ⟨-, -, T, φ, hφ, hdis, hpre, -, rfl⟩ := h
  obtain ⟨T', φ', hT, hφ', himg, hnorm⟩ := exists_normal o T ⟨hφ, hdis, hpre⟩
  have ha : IsAligned T' φ' endPoint := ⟨hT.symm ▸ hφ', fun k => rfl, hnorm⟩
  obtain ⟨δ, r, hδ, hδ1, hr, hrN⟩ := ha.exists_isLevelFunction
  obtain ⟨τ', hτ', hτφ⟩ := ha.exists_isSmoothSystem (injective_apply_endPoint K t)
  simp only [← hτφ] at hr
  refine ⟨τ', {x | r x ≤ 1}, hτ', hr.isSmoothRegularNeighbourhood, ?_⟩
  rw [hrN]
  refine isSmoothHandlebody_thin ha.isTunnelCharts hδ hδ1 ?_
  rwa [tunnelExterior, tunnelBody, hT, union_tunnelModel_eq hφ'.2.2, funext himg,
    ← union_tunnelModel_eq hpre]

/-- **The tunnel number is the standard one.**  In a closed three-manifold the tunnel number of a
knot `K` is the least number of disjoint smooth arcs which meet `K` exactly in their end points,
such that the closed exterior of a regular neighbourhood of their union with `K` is a handlebody. -/
theorem tunnelNumber_eq (K : Knot.Link (𝓡 3) M 1) :
    K.tunnelNumber = ⨅ (t : ℕ) (_ : ∃ (τ : Fin t → ℝ → M) (N : Set M) (g : ℕ),
      IsArcSystem K τ ∧ IsSmoothRegularNeighbourhood 3 (Spine.graph K τ) N ∧
        IsSmoothHandlebody g (closure Nᶜ)), (t : ℕ∞) := by
  refine iInf_congr fun t => iInf_congr_Prop ⟨fun ⟨τ, N, h, hg⟩ => ?_,
    fun ⟨τ, N, g, h, hN, hg⟩ => ?_⟩ fun _ => rfl
  · obtain ⟨τ', N', h1, h2, h3⟩ := exists_isSmoothRegularNeighbourhood_isSmoothHandlebody h hg
    exact ⟨τ', N', _, h1.toIsArcSystem, h2, h3⟩
  · obtain ⟨o⟩ := h.nonempty_orientation hN hg
    obtain ⟨τ', N', h1, h2⟩ := h.exists_isTunnelNeighbourhood hN hg
    exact ⟨τ', N', h1, HeegaardSpine.genus_eq (HeegaardSpine.isSmoothHandlebody o h1) h2 ▸ h2⟩

end Checks.Tunnels
