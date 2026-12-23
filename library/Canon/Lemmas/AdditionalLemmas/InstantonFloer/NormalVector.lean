import Canon.AlgebraicTopology.InstantonFloer.Singular.Category
import Canon.Lemmas.InstantonFloer.ArcLinkLocus

/-!
# Vectors normal to a subset and vectors normal to a link

A function that is constant on a subset near a point kills the tangent vectors of the subset there,
so that a vector which it does not kill is normal.  At a point of a link the tangent vectors are the
multiples of the velocity.

## Main results

* `AdditionalLemmas.isNormalVector_of_mfderiv_ne_zero`: a vector that a function constant on the subset
  does not kill is normal.
* `AdditionalLemmas.isNormalVector_link_iff`: a vector at a point of a link is normal exactly when it is
  no multiple of the velocity.
-/

open Set Topology Filter InstantonFloer
open scoped Manifold ContDiff

namespace AdditionalLemmas

section General

variable {E H M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A vector that is not killed by a function which is constant on a subset near a point is normal
to the subset at this point. -/
theorem isNormalVector_of_mfderiv_ne_zero {L : Set M} {x : M} {g : M → F}
    (hg : MDifferentiableAt I 𝓘(ℝ, F) g x) (hL : ∀ᶠ y in 𝓝[L] x, g y = g x)
    {v : TangentSpace I x} (hv : (mfderiv I 𝓘(ℝ, F) g x v : F) ≠ 0) : IsNormalVector I L x v := by
  let A : TangentSpace I x →L[ℝ] F := mfderiv I 𝓘(ℝ, F) g x
  suffices h : Submodule.span ℝ {w : TangentSpace I x | ∃ γ : ℝ → M, γ 0 = x ∧ γ '' Ici 0 ⊆ L ∧
      HasMFDerivWithinAt 𝓘(ℝ) I γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} ≤
        LinearMap.ker A.toLinearMap from fun hmem => hv (h hmem)
  refine Submodule.span_le.2 ?_
  rintro w ⟨γ, rfl, hγ, hd⟩
  have h1 : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ, F) (g ∘ γ) (Ici 0) 0
      (A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight w)) := hg.hasMFDerivAt.comp_hasMFDerivWithinAt 0 hd
  have h2 : HasFDerivWithinAt (g ∘ γ) (A.comp ((1 : ℝ →L[ℝ] ℝ).smulRight w)) (Ici 0) 0 :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
  have hev : g ∘ γ =ᶠ[𝓝[Ici 0] (0 : ℝ)] fun _ => g (γ 0) :=
    (tendsto_nhdsWithin_iff.2 ⟨hd.continuousWithinAt, eventually_nhdsWithin_of_forall
      fun s hs => hγ ⟨s, hs, rfl⟩⟩).eventually hL
  have h3 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq h2
    ((hasFDerivWithinAt_const (g (γ 0)) (0 : ℝ) (Ici 0)).congr_of_eventuallyEq hev rfl)
  simpa using DFunLike.congr_fun h3 (1 : ℝ)

end General

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- **Normal vectors of a link.**  A vector at a point of a link is normal exactly when it is no
multiple of the velocity of the link. -/
theorem isNormalVector_link_iff (K : Knot.Link (𝓡 3) M n) (i : Fin n) (t : ℝ)
    {v : TangentSpace (𝓡 3) (K i t)} :
    IsNormalVector (𝓡 3) K.carrier (K i t) v ↔
      ∀ c : ℝ, v ≠ c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ) := by
  have := K.isManifold
  have := K.t2Space
  have hK := (K.contMDiff i).mdifferentiable (by simp)
  constructor
  · rintro hv c rfl
    refine hv (Submodule.smul_mem _ c (Submodule.subset_span ⟨fun s => K i (s + t), ?_, ?_, ?_⟩))
    · simp
    · rintro _ ⟨s, -, rfl⟩
      exact mem_iUnion.2 ⟨i, mem_range_self _⟩
    · have key : ∀ u, u = t → HasMFDerivAt 𝓘(ℝ) (𝓡 3) (K i) u
          (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t) := by
        rintro _ rfl
        exact (hK _).hasMFDerivAt
      have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun s : ℝ => s + t) 0 (ContinuousLinearMap.id ℝ ℝ) :=
        hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id 0).add_const t)
      exact (((key _ (zero_add t)).comp 0 h1).congr_mfderiv
        (ContinuousLinearMap.ext_ring (one_smul ℝ _).symm)).hasMFDerivWithinAt
  · intro hv
    obtain ⟨φ, hφ, hx, hx0, δ, hδ, hline⟩ :=
      Manifold.exists_chart_curve (K.contMDiff i) (K.mfderiv_ne_zero i t)
    obtain ⟨B, hB, hxB, hB'⟩ := SingularInstanton.ArcLink.exists_isClosed_link_sdiff K i t hδ
    have hφd : φ.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨fun y hy => (mdifferentiableAt_of_mem_maximalAtlas
          (IsManifold.maximalAtlas_subset_of_le (by simp) hφ) hy).mdifferentiableWithinAt,
        fun y hy => (mdifferentiableAt_symm_of_mem_maximalAtlas
          (IsManifold.maximalAtlas_subset_of_le (by simp) hφ) hy).mdifferentiableWithinAt⟩
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) φ (K i t)
    let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
      (EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2)
    have hg : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (π ∘ φ) (K i t) (π.comp D) :=
      π.hasMFDerivAt.comp (K i t) (hφd.mdifferentiableAt hx).hasMFDerivAt
    refine isNormalVector_of_mfderiv_ne_zero hg.mdifferentiableAt ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hB.isOpen_compl.mem_nhds hxB)] with y hy hyB
      obtain ⟨r, hr, rfl⟩ := hB' y hy hyB
      simp [(hline r hr).2, hx0, π]
    · rw [hg.mfderiv]
      intro h0
      have h1 : D v 1 = 0 := congrArg Prod.fst h0
      have h2 : D v 2 = 0 := congrArg Prod.snd h0
      let vel : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)
      have hvel : D vel = EuclideanSpace.single 0 1 := by
        have hd : HasFDerivAt (fun s => φ (K i s)) (D.comp
            (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))) t :=
          hasMFDerivAt_iff_hasFDerivAt.1
            ((hφd.mdifferentiableAt hx).hasMFDerivAt.comp t (hK t).hasMFDerivAt)
        have hl : HasDerivAt (fun s : ℝ => (s - t) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
            (EuclideanSpace.single 0 1) t := by
          simpa using ((hasDerivAt_id t).sub_const t).smul_const
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        refine hd.hasDerivAt.unique (hl.congr_of_eventuallyEq ?_)
        filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
        have := (hline (s - t) (by simpa [Real.dist_eq] using hs)).2
        rw [add_sub_cancel] at this
        rw [this]
        ext k
        simp
      refine hv (D v 0) (hφd.mfderiv_injective hx ?_)
      have h3 : D v = D (D v 0 • vel) := by
        rw [map_smul, hvel]
        ext k
        fin_cases k <;> simp [h1, h2]
      exact h3

end AdditionalLemmas
