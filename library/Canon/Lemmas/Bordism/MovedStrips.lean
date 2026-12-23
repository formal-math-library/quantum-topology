import Canon.Lemmas.Bordism.ParallelStrips
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Parallel intervals in another local model

A model with corners can be moved by a vector `v`. The same charts then describe the same manifold
in the moved model: the interval is charted in the half-line that begins at `v` in place of the one
that begins at `0`.

## Main definitions

* `AdditionalLemmas.movedModel`: the moved model with corners.
* `AdditionalLemmas.HaloedStrips.movedCat`: `m` intervals in the moved model.
* `AdditionalLemmas.HaloedStrips.recharting`: they are diffeomorphic to those in the model at `0`.
-/

open Set Manifold Topology TopologicalSpace Module SmoothManifoldCat
open HaloedBordism.PointInterval
open scoped ContDiff

noncomputable section

namespace AdditionalLemmas

section Model

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- The target of the moved model is the moved range. -/
theorem movedModel_target (I : ModelWithCorners ℝ E H) (v : E) :
    (I.toPartialEquiv.trans (Equiv.addRight v).toPartialEquiv).target =
      (fun x => v + x) '' range I := by
  ext x
  constructor
  · intro hx
    have h2 : x + -v ∈ I.target := hx.2
    rw [I.target_eq] at h2
    exact ⟨x + -v, h2, by simp⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨trivial, ?_⟩
    change v + y + -v ∈ I.target
    rw [I.target_eq]
    simpa using hy

/-- The model with corners `I` moved by the vector `v`. -/
def movedModel (I : ModelWithCorners ℝ E H) (v : E) : ModelWithCorners ℝ E H :=
  ModelWithCorners.ofConvexRange (I.toPartialEquiv.trans (Equiv.addRight v).toPartialEquiv)
    (by simp)
    (by rw [movedModel_target]; exact I.convex_range.translate v)
    (by
      change Continuous (fun x => I x + v)
      exact I.continuous.add continuous_const)
    (by
      change Continuous (fun x => I.symm (x + -v))
      exact I.continuous_symm.comp (continuous_id.add continuous_const))
    (by
      rw [movedModel_target]
      have := (Homeomorph.addLeft v).image_interior (range I)
      simp only [Homeomorph.coe_addLeft] at this
      rw [← this]
      exact I.nonempty_interior.image _)

variable (I : ModelWithCorners ℝ E H) (v : E)

/-- The range of the moved model. -/
theorem range_movedModel : range (movedModel I v) = (fun x => x + -v) ⁻¹' range I := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (add_neg_cancel_right (I y) v).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, (congrArg (· + v) hy).trans (neg_add_cancel_right x v)⟩

/-- A local map is smooth in the moved model if it is smooth in the old one. -/
theorem contDiffPregroupoid_movedModel {n : ℕ∞ω} {f : H → H} {s : Set H}
    (h : (contDiffPregroupoid n I).property f s) :
    (contDiffPregroupoid n (movedModel I v)).property f s := by
  have h' : ContDiffOn ℝ n (I ∘ f ∘ I.symm) (I.symm ⁻¹' s ∩ range I) := h
  change ContDiffOn ℝ n (fun x => (I ∘ f ∘ I.symm) (x + -v) + v)
    ((movedModel I v).symm ⁻¹' s ∩ range (movedModel I v))
  refine ContDiffOn.add (h'.comp (by fun_prop) ?_) contDiffOn_const
  rintro x ⟨hx, hx'⟩
  rw [range_movedModel] at hx'
  exact ⟨hx, hx'⟩

/-- The smooth changes of charts are the same in the moved model. -/
theorem contDiffGroupoid_movedModel {n : ℕ∞ω} {e : OpenPartialHomeomorph H H}
    (h : e ∈ contDiffGroupoid n I) : e ∈ contDiffGroupoid n (movedModel I v) :=
  ⟨contDiffPregroupoid_movedModel I v h.1, contDiffPregroupoid_movedModel I v h.2⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth manifold is one in the moved model, with the same charts. -/
theorem isManifold_movedModel {n : ℕ∞ω} [hM : IsManifold I n M] : IsManifold (movedModel I v) n M :=
  { compatible := fun h h' => contDiffGroupoid_movedModel I v (hM.compatible h h') }

/-- Charts stay charts in the moved model. -/
theorem maximalAtlas_movedModel {n : ℕ∞ω} {e : OpenPartialHomeomorph M H}
    (h : e ∈ IsManifold.maximalAtlas I n M) : e ∈ IsManifold.maximalAtlas (movedModel I v) n M :=
  fun e' he' => ⟨contDiffGroupoid_movedModel I v (h e' he').1,
    contDiffGroupoid_movedModel I v (h e' he').2⟩

/-- The boundary is the same in the moved model. -/
theorem boundary_movedModel : (movedModel I v).boundary M = I.boundary M := by
  ext x
  change (movedModel I v).IsBoundaryPoint x ↔ I.IsBoundaryPoint x
  rw [ModelWithCorners.isBoundaryPoint_iff, ModelWithCorners.isBoundaryPoint_iff, range_movedModel]
  have h := (Homeomorph.addRight (-v)).preimage_frontier (range I)
  simp only [Homeomorph.coe_addRight] at h
  rw [← h, mem_preimage]
  have : extChartAt (movedModel I v) x x + -v = extChartAt I x x :=
    add_neg_cancel_right (extChartAt I x x) v
  rw [this]

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The differential of a map into a vector space is the same in the moved model. -/
theorem hasMFDerivAt_movedModel {f : M → E'} {x : M} {f' : E →L[ℝ] E'}
    (h : HasMFDerivAt I 𝓘(ℝ, E') f x f') : HasMFDerivAt (movedModel I v) 𝓘(ℝ, E') f x f' := by
  refine ⟨h.1, ?_⟩
  have h2 := h.2
  have hx : extChartAt (movedModel I v) x x = extChartAt I x x + v := rfl
  have hx' : extChartAt I x x = extChartAt (movedModel I v) x x + -v := by rw [hx]; simp
  rw [hx'] at h2
  have h3 : HasFDerivWithinAt (fun y : E => y + -v) (ContinuousLinearMap.id ℝ E)
      (range (movedModel I v)) (extChartAt (movedModel I v) x x) :=
    (hasFDerivWithinAt_id _ _).add_const _
  exact HasFDerivWithinAt.comp (f := fun y : E => y + -v) (s := range (movedModel I v))
    (t := range I) _ h2 h3 (fun y hy => by rw [range_movedModel] at hy; exact hy)

/-- A smooth embedding into a vector space is one in the moved model. -/
theorem isSmoothEmbedding_movedModel {f : M → E'} (h : IsSmoothEmbedding I 𝓘(ℝ, E') ∞ f) :
    IsSmoothEmbedding (movedModel I v) 𝓘(ℝ, E') ∞ f := by
  obtain ⟨⟨F, _, _, hF⟩, he⟩ := h
  refine ⟨⟨F, inferInstance, inferInstance, fun x => ?_⟩, he⟩
  have h := hF x
  refine IsImmersionAtOfComplement.mk_of_charts h.equiv h.domChart
    (h.codChart.trans (Homeomorph.addRight (h.equiv (v, 0))).toOpenPartialHomeomorph)
    h.mem_domChart_source (by simpa using h.mem_codChart_source)
    (maximalAtlas_movedModel I v h.domChart_mem_maximalAtlas) ?_
    (by simpa using h.source_subset_preimage_source) ?_
  · have hψ := h.codChart_mem_maximalAtlas
    have h₁ := contMDiffOn_of_mem_maximalAtlas hψ
    have h₂ := contMDiffOn_symm_of_mem_maximalAtlas hψ
    rw [contMDiffOn_iff_contDiffOn] at h₁ h₂
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · rw [contMDiffOn_iff_contDiffOn]
      simp only [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
        preimage_univ, inter_univ]
      exact h₁.add contDiffOn_const
    · rw [contMDiffOn_iff_contDiffOn]
      exact h₂.comp (g := h.codChart.symm) (f := fun y => y + -(h.equiv (v, 0))) (by fun_prop)
        fun y hy => hy.2
  · intro y hy
    have hy' : y + -v ∈ (h.domChart.extend I).target := by
      rw [OpenPartialHomeomorph.extend_target] at hy ⊢
      refine ⟨hy.1, ?_⟩
      have := hy.2
      rw [range_movedModel] at this
      exact this
    have h4 : h.codChart (f (h.domChart.symm (I.symm (y + -v)))) = h.equiv (y + -v, 0) :=
      h.writtenInCharts hy'
    change h.codChart (f (h.domChart.symm (I.symm (y + -v)))) + h.equiv (v, 0) = h.equiv (y, 0)
    rw [h4, ← map_add]
    simp

end Model

namespace HaloedStrips

attribute [local instance] finCharts finSmooth

variable {m : ℕ} (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0))

/-- `m` intervals as a manifold, with the charts of `stripsCat` in the model moved by `v`. -/
abbrev movedCat (m : ℕ) (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 0)) :
    SmoothManifoldCat where
  E := (stripsCat m).E
  H := (stripsCat m).H
  I := movedModel (stripsCat m).I v
  M := (stripsCat m).M
  isManifold := isManifold_movedModel _ v

/-- An embedding of the intervals in a vector space, in the moved model. -/
def movedEmb {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (e : InteriorEmbedding (stripsCat m) (vecCat E')) :
    InteriorEmbedding (movedCat m v) (vecCat E') :=
  ⟨e.toFun, isSmoothEmbedding_movedModel _ v e.isSmoothEmbedding, e.range_subset_interior⟩

/-- The intervals lie on the axis of the plane, in the moved model too. -/
theorem movedTopEmb_eq (p : (movedCat m v).M) : (movedEmb v (stripsTopEmb m)).toFun p =
    ((movedEmb v (stripsLowEmb m)).toFun p, 0) := stripsTopEmb_eq p

/-- The codimension is the same in the moved model. -/
theorem movedEmb_codim {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {e : InteriorEmbedding (stripsCat m) (vecCat E')} {k : ℕ}
    (h : e.codim = k) : (movedEmb v e).codim = k := h

/-- A normal frame of the intervals is one in the moved model. -/
theorem movedEmb_frame {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {e : InteriorEmbedding (stripsCat m) (vecCat E')} {k : ℕ}
    {w : Fin k → E'} (h : IsNormalFrame e w) : IsNormalFrame (movedEmb v e) w := by
  intro x
  have hd : mfderiv (movedCat m v).I 𝓘(ℝ, E') (movedEmb v e).toFun x =
      mfderiv (stripsCat m).I 𝓘(ℝ, E') e.toFun x :=
    (hasMFDerivAt_movedModel _ v ((e.isSmoothEmbedding.contMDiff.mdifferentiableAt
      (by simp)).hasMFDerivAt (x := x))).mfderiv
  let P (L : (stripsCat m).E →L[ℝ] E') : Prop :=
    LinearIndependent ℝ (fun i => (Submodule.Quotient.mk (w i) : E' ⧸ LinearMap.range
      L.toLinearMap)) ∧ ⊤ ≤ Submodule.span ℝ (range fun i =>
        (Submodule.Quotient.mk (w i) : E' ⧸ LinearMap.range L.toLinearMap))
  have hx : P (mfderiv (stripsCat m).I 𝓘(ℝ, E') e.toFun x) := h x
  have hx' : P (mfderiv (movedCat m v).I 𝓘(ℝ, E') (movedEmb v e).toFun x) := hd.symm ▸ hx
  exact hx'

/-- The identity, from the intervals in the moved model to those in the model at `0`. -/
def recharting : Diffeomorph (movedCat m v).I (stripsCat m).I (movedCat m v).M (stripsCat m).M ∞ where
  toEquiv := Equiv.refl _
  contMDiff_toFun := by
    obtain ⟨F, _, _, hF⟩ := (stripsLowEmb m).isSmoothEmbedding.isImmersion
    exact (ContMDiff.iff_comp_isImmersionOfComplement hF).2
      ⟨continuous_id, (movedEmb v (stripsLowEmb m)).isSmoothEmbedding.contMDiff⟩
  contMDiff_invFun := by
    obtain ⟨F, _, _, hF⟩ := (movedEmb v (stripsLowEmb m)).isSmoothEmbedding.isImmersion
    exact (ContMDiff.iff_comp_isImmersionOfComplement hF).2
      ⟨continuous_id, (stripsLowEmb m).isSmoothEmbedding.contMDiff⟩

end HaloedStrips

end AdditionalLemmas
