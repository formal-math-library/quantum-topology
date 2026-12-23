import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Displaced
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.MemberCharts
import Canon.CobordismProgram.CobordismCategory.Proofs.Topological.Slabs
import Canon.Lemmas.Manifold.HalfSpaceImmersion

/-!
# Slabs as manifolds with boundary

The part of a long manifold between two times near which it is a product is a manifold with
boundary, the boundary being the points at the two times.

## Main results

* `CobordismProgram.Topological.IsLongFamily.exists_chartedSpace_slabPart`
-/

open Set Filter Function Manifold TopCat CobordismProgram.Submanifolds
open FurtherTheorems.TopologicalCobordism Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Topological

variable {d N : ℕ}

/-- An injective immersion of a compact manifold with boundary, perhaps empty, is an embedding. -/
theorem isSmoothEmbedding_of_compact [NeZero d] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace d) M] [IsManifold (𝓡∂ d) ∞ M] [CompactSpace M] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : M → E}
    (hf : ContMDiff (𝓡∂ d) 𝓘(ℝ, E) ∞ f) (hf' : Injective f)
    (hinj : ∀ x, Injective (mfderiv (𝓡∂ d) 𝓘(ℝ, E) f x)) :
    IsSmoothEmbedding (𝓡∂ d) 𝓘(ℝ, E) ∞ f := by
  rcases isEmpty_or_nonempty M with h | ⟨⟨x⟩⟩
  · exact ⟨⟨PUnit, inferInstance, inferInstance, fun x ↦ isEmptyElim x⟩,
      (hf.continuous.isClosedEmbedding hf').isEmbedding⟩
  · refine HalfSpace.isSmoothEmbedding_of_injective_mfderiv ?_ hf hf' hinj
    exact finrank_euclideanSpace_fin.symm.le.trans
      (LinearMap.finrank_le_finrank_of_injective (f := (mfderiv (𝓡∂ d) 𝓘(ℝ, E) f x :
        EuclideanSpace ℝ (Fin d) →L[ℝ] E).toLinearMap) (hinj x))

variable {Y : Type} [TopologicalSpace Y] {η : C(Y, infiniteGrassmannian d)}
  {T : Type} [TopologicalSpace T] {S : Set (EuclideanSpace ℝ (Fin (N + 1)) × T)} {g : S → Y}
  {a b : T → ℝ} {s₀ : T} {ε : ℝ}

/-- The displaced inclusions are locally restrictions of families smooth along the fibres. -/
theorem IsSlabMap.isLocalRestriction {δ : ℝ} {U : Set T}
    {F : EuclideanSpace ℝ (Fin (N + 1)) × T → EuclideanSpace ℝ (Fin (N + 1))}
    (hF : IsSlabMap S a b s₀ δ U F) :
    IsLocalRestriction (Subtype.val : slabPart S a b s₀ → _) fun m (s : U) ↦ F (m, s) :=
  hF.isNormalMap.isLocalRestriction Subtype.prop

variable (hg : IsLongFamily η S g)

include hg

/-- The codimension of the members of the stretched family. -/
theorem IsLongFamily.finrank_eq {q : EuclideanSpace ℝ (Fin (N + 1)) × T}
    (hq : q ∈ stretched S a b) : Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) =
      d + (Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) - d) :=
  (Nat.add_sub_of_le (le_finrank_of_isFibrewiseSubmanifold hg.isFibrewiseSubmanifold hq)).symm

/-- The charts of a slab. -/
theorem IsLongFamily.exists_slabChart [NeZero d] (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ s, a s < b s) (hε : 0 < ε) (hcol : IsCollaredAt g a b ε s₀) (x : slabPart S a b s₀) :
    ∃ c : DomainChart (𝓡∂ d) (slabPart S a b s₀), x.1 ∈ c.source ∧
      (0 < c.coord x 0 ↔ 0 < x.1 0 * (1 - x.1 0)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let π : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine (hg.isCutOut_stretched ha hb hab).exists_domainChart_sublevel (hg.finrank_eq x.2.1)
    (π.contDiff.mul (contDiff_const.sub π.contDiff)) x.2.1 x.2.2 fun h0 ↦ ?_
  have h01 : x.1 0 = 0 ∨ x.1 0 = 1 := (mul_eq_zero.1 h0).imp_right fun h ↦ (sub_eq_zero.1 h).symm
  refine ⟨EuclideanSpace.single 0 1, single_mem_tangentSpan hε fun t ht ↦ ?_, ?_⟩
  · exact (hcol _ h01 x t (by rwa [sub_self, abs_zero]) (by rwa [add_sub_cancel_left])).1.2 x.2.1
  · have hgd : HasFDerivAt (fun e ↦ π e * (1 - π e)) _ x.1 :=
      π.hasFDerivAt.mul ((hasFDerivAt_const 1 _).sub π.hasFDerivAt)
    refine ne_of_eq_of_ne (DFunLike.congr_fun hgd.fderiv _) ?_
    rcases h01 with h | h <;> simp [π, h]

/-- **Slabs are manifolds with boundary.** The boundary consists of the points at the ends. -/
theorem IsLongFamily.exists_chartedSpace_slabPart [NeZero d] (ha : Continuous a)
    (hb : Continuous b) (hab : ∀ s, a s < b s) (hε : 0 < ε) (hcol : IsCollaredAt g a b ε s₀) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace d) (slabPart S a b s₀),
      IsManifold (𝓡∂ d) ∞ (slabPart S a b s₀) ∧
      ContMDiff (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1))) ∞
        (Subtype.val : slabPart S a b s₀ → EuclideanSpace ℝ (Fin (N + 1))) ∧
      ∀ x : slabPart S a b s₀, Injective (mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1)))
        (Subtype.val : slabPart S a b s₀ → EuclideanSpace ℝ (Fin (N + 1))) x) ∧
        ((𝓡∂ d).IsBoundaryPoint x ↔ x.1 0 = 0 ∨ x.1 0 = 1) := by
  have hch := hg.exists_slabChart ha hb hab hε hcol
  have hch' : ∀ x : slabPart S a b s₀, ∃ c : DomainChart (𝓡∂ d) (slabPart S a b s₀),
    x.1 ∈ c.source := fun x ↦ ⟨_, (hch x).choose_spec.1⟩
  let _ := DomainChart.chartedSpace hch'
  refine ⟨inferInstance, DomainChart.isManifold hch', DomainChart.contMDiff_val hch', fun x ↦
    ⟨DomainChart.injective_mfderiv_val hch' x, ?_⟩⟩
  have hx := (hch x).choose_spec
  rw [(𝓡∂ d).isBoundaryPoint_iff_not_isInteriorPoint, DomainChart.isInteriorPoint_iff hch'
    (hch x).choose x hx.1, interior_range_modelWithCornersEuclideanHalfSpace]
  show ¬ 0 < (hch x).choose.coord x 0 ↔ _
  rw [hx.2, not_lt, (show 0 ≤ x.1 0 * (1 - x.1 0) from x.2.2).ge_iff_eq', mul_eq_zero,
    sub_eq_zero, eq_comm (a := (1 : ℝ))]

end CobordismProgram.Topological
