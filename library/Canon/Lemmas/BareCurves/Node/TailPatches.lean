/-
The patches of surfaces with tails.
-/
import Canon.Lemmas.BareCurves.EdgePatches
import Canon.Lemmas.BareCurves.Node.Tails

/-!
# The patches of surfaces with tails

Off the node the complex structure of a surface with tails is, up to a diffeomorphism, that of the
given curve, but for a small set of interior points.  So the surface has holomorphic patches at its
boundary.

## Main result

* `BareCurves.HasSheets.eventually_exists_isPatch`
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

open Series

section Small

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ} {u : S → X} {φ : ℝ → X → Fin 3 → ℂ}
  {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S}

/-- **A small part of every component**, away from the boundary and from the sheets. -/
theorem HasSheets.exists_isOpen_closure_subset [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S]
    (h : HasSheets J' i t₀ u φ U Ω κ) : ∃ W : Set S, IsOpen W ∧
      (∀ p, ∃ q ∈ connectedComponent p, q ∈ W) ∧ closure W ⊆ (𝓡∂ 2).interior S ∧
        ∀ k, ∀ a ∈ Ω, ‖a‖ < 19 / 10 → κ k a ∉ W := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  set V := (𝓡∂ 2).interior S ∩ {p | ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 19 / 10 → p ≠ κ k a} with hV
  have hVo : IsOpen V :=
    ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).inter (h.isOpen_off (by norm_num))
  have h1 (p : S) : ∃ q ∈ connectedComponent p, q ∈ V := by
    by_cases hp : ∃ k, ∃ a ∈ Ω, κ k a ∈ connectedComponent p
    · obtain ⟨k, a, ha, hap⟩ := hp
      have h1 : (39 / 20 * Complex.I : ℂ) ∈ interior Ω := by
        rcases h.domain with rfl | rfl
        · rw [interior_halfDisc]
          constructor
          · simp
          · simp
            norm_num
        · rw [isOpen_ball.interior_eq, mem_ball_zero_iff]
          simp
          norm_num
      refine ⟨κ k (39 / 20 * Complex.I), ?_, ?_, fun l b hb hb' h2 => ?_⟩
      · rw [connectedComponent_eq hap]
        exact (h.convex.isPreconnected.image _
          (h.contMDiffOn k).continuousOn).subset_connectedComponent ⟨a, ha, rfl⟩
            ⟨_, interior_subset h1, rfl⟩
      · rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, h.mem_boundary_iff k _ (interior_subset h1)]
        exact not_not.2 h1
      · obtain ⟨rfl, rfl⟩ := h.eq_and_eq (interior_subset h1) hb h2
        norm_num at hb'
    · push Not at hp
      obtain ⟨q, hq, hq'⟩ := ((𝓡∂ 2).dense_interior (M := S)).inter_open_nonempty _
        isOpen_connectedComponent ⟨p, mem_connectedComponent⟩
      exact ⟨q, hq, hq', fun k a ha _ h => hp k a ha (h ▸ hq)⟩
  choose f hf hfV using h1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun p => connectedComponent (p : S))
    fun p _ => isOpen_connectedComponent.mem_nhds mem_connectedComponent
  obtain ⟨W, hW, htW, hWV⟩ := normal_exists_closure_subset (s := f '' t) (t := V)
    ((t.finite_toSet.image f).isClosed) hVo (by rintro _ ⟨p, -, rfl⟩; exact hfV p)
  refine ⟨W, hW, fun p => ?_, hWV.trans inter_subset_left, fun k a ha ha' h1 =>
    (hWV (subset_closure h1)).2 k a ha ha'.le rfl⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht.2 (mem_univ p))
  exact ⟨f q, connectedComponent_eq hpq ▸ hf q, htW ⟨q, hq, rfl⟩⟩

end Small

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {u : BareMap (range i)} {s : ℤˣ} {J' : ℝ → EndoField E X} {t₀ : ℝ}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → u.carrier}
  {ε : Fin n → ℂ}

/-- **Surfaces with tails have holomorphic patches** at their boundary, off the sheets. -/
theorem HasSheets.eventually_exists_isPatch (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p))
    (hJ : IsSmoothFamily J' t₀) (hσ : σ.IsTamed (J' t₀))
    (hs : HasSignFor (J' t₀) i closes u.toFun s) (h : HasSheets J' i t₀ u.toFun φ U Ω κ) :
    ∀ᶠ q in 𝓝 (t₀, 0, 0) ×ˢ nearTangent E u.toFun, IsTailed J' i φ U Ω κ ε q.1 q.2 →
      ∀ p ∈ (𝓡∂ 2).boundary u.carrier, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a) → ∃ δ ψ,
        IsPatch (J' q.1.1) q.2 ((𝓡∂ 2).boundary u.carrier) 0 δ ψ ∧ ψ 0 = p ∧
          ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ ψ (halfBall 0 δ) ∧
          Function.Injective (mfderivWithin 𝓘(ℝ, ℂ) (𝓡∂ 2) ψ (halfBall 0 δ) 0) := by
  obtain ⟨W, hW, hW', hWi, hWκ⟩ := h.exists_isOpen_closure_subset
  filter_upwards [exists_isHolomorphic hi hu hJ h hσ hs ε hW hW' hWκ univ_mem] with q hq hT p hp
    hpκ
  obtain ⟨θ, -, hθ, -⟩ := hq hT
  have hb (x) : θ x ∈ (𝓡∂ 2).boundary u.carrier ↔ x ∈ (𝓡∂ 2).boundary u.carrier :=
    Set.ext_iff.1 (θ.preimage_boundary (by simp)) x
  have hθi (x) : Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) θ x) :=
    (θ.mfderivToContinuousLinearEquiv (by simp) x).injective
  obtain ⟨x, rfl⟩ := θ.surjective p
  set N : Set u.carrier := (closure W)ᶜ ∩ θ ⁻¹' {p | ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → p ≠ κ k a} with hN
  have hNo : IsOpen N :=
    isClosed_closure.isOpen_compl.inter ((h.isOpen_off (by norm_num)).preimage θ.continuous)
  have hxN : x ∈ N := by
    refine ⟨fun h1 => ?_, hpκ⟩
    have h2 := hWi h1
    rw [← (𝓡∂ 2).compl_boundary] at h2
    exact h2 ((hb x).1 hp)
  have hd (y) (hy : y ∈ N) : Function.Injective (curveDeriv (E := E) (q.2 ∘ θ) y) := by
    have h1 := mfderiv_comp y (hT.contMDiff.mdifferentiable (by simp) (θ y))
      (θ.contMDiff.mdifferentiable (by simp) y)
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => Function.Injective L) h1).mpr
      ((hT.hasComplexPlaneAt _ hy.2).1.comp (hθi y))
  obtain ⟨δ, ψ, h1, rfl, h3, h4, h5⟩ := exists_isPatch_of_mem_boundary (J := J' q.1.1)
    (f := q.2 ∘ θ) ((hb x).1 hp) (hNo.mem_nhds hxN) (hT.contMDiff.comp θ.contMDiff) hd
    fun y hy => hθ y (fun h1 => hy.1 (subset_closure h1)) hy.2
  have h0 : (0 : ℂ) ∈ halfBall 0 δ := ⟨le_rfl, by simpa using h1.pos⟩
  refine ⟨δ, θ ∘ ψ, ⟨h1.pos, h1.im_nonneg, θ.toHomeomorph.isOpenEmbedding.comp h1.isOpenEmbedding,
      fun ζ hζ => (hb _).trans (h1.mem_iff ζ hζ), h1.contMDiffOn, h1.injective, h1.mfderiv_eq⟩,
      rfl, θ.contMDiff.comp_contMDiffOn h4, ?_⟩
  have h6 := mfderiv_comp_mfderivWithin 0 (θ.contMDiff.mdifferentiable (by simp) (ψ 0))
    ((h4 0 h0).mdifferentiableWithinAt (by simp))
    (uniqueDiffOn_halfBall 0 δ 0 h0).uniqueMDiffWithinAt
  exact (congrArg (fun L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => Function.Injective L) h6).mpr
    ((hθi _).comp h5)

end BareCurves
