import Canon.Lemmas.AdditionalLemmas.InstantonFloer.StackedSurface
import Canon.Lemmas.InstantonFloer.CylinderSurface

/-!
# Surfaces swept out by moving curves

## Main results

* `AdditionalLemmas.isSmoothSubmanifold_moving`: a submanifold of Euclidean space of codimension two that
  is translated along a smooth path sweeps out a submanifold of the cylinder of codimension two.
* `AdditionalLemmas.isSmoothSubmanifold_moving_and_eventually`: if the submanifold is compact and the
  path rests at both ends, what is swept out is compact and a product near the two ends.
-/

open Set Topology Manifold Manifold.ProdOverHalfSpace InstantonFloer InstantonFloer.OrientedCylinder
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas

/-- Codimension two is dimension `n - 2`. -/
theorem isSmoothSubmanifold_iff {n : ℕ} {H X : Type} [TopologicalSpace H] [TopologicalSpace X]
    [ChartedSpace H X] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {L : Set X} :
    InstantonFloer.IsSmoothSubmanifold I L 2 ↔
      IsClosed L ∧ ∀ x ∈ L, ∃ φ ∈ IsManifold.maximalAtlas I ∞ X, x ∈ φ.source ∧
        ∀ y ∈ φ.source, y ∈ L ↔ ∀ i : Fin n, n - 2 ≤ (i : ℕ) → I (φ y) i = 0 := by
  simp only [InstantonFloer.IsSmoothSubmanifold, tsub_le_iff_right]

variable {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {v : ℝ → EuclideanSpace ℝ (Fin m)}

/-- A partial homeomorphism to the model space that is smooth in both directions belongs to the
maximal atlas. -/
private theorem mem_maximalAtlas_of_smooth_symm {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J ∞ M] {ψ : OpenPartialHomeomorph M H}
    (h : ContMDiffOn J J ∞ ψ ψ.source) (h' : ContMDiffOn J J ∞ ψ.symm ψ.target) :
    ψ ∈ IsManifold.maximalAtlas J ∞ M := by
  have key (f : OpenPartialHomeomorph H H) (hf : ContMDiffOn J J ∞ f f.source) :
      ContDiffOn ℝ ∞ (J ∘ f ∘ J.symm) (J.symm ⁻¹' f.source ∩ range J) := by
    intro y hy
    obtain ⟨hy, x, rfl⟩ := hy
    have hx : x ∈ f.source := by
      rwa [mem_preimage, J.left_inv] at hy
    exact (contMDiffWithinAt_iff.1 (hf x hx)).2
  have hcomp (a : OpenPartialHomeomorph H M) (b : OpenPartialHomeomorph M H)
      (ha : ContMDiffOn J J ∞ a a.source) (hb : ContMDiffOn J J ∞ b b.source) :
      ContMDiffOn J J ∞ (a.trans b) (a.trans b).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.coe_trans]
    exact hb.comp (ha.mono inter_subset_left) inter_subset_right
  have hmem (a : OpenPartialHomeomorph H M) (b : OpenPartialHomeomorph M H)
      (ha : ContMDiffOn J J ∞ a a.source) (ha' : ContMDiffOn J J ∞ a.symm a.symm.source)
      (hb : ContMDiffOn J J ∞ b b.source) (hb' : ContMDiffOn J J ∞ b.symm b.symm.source) :
      a.trans b ∈ contDiffGroupoid ∞ J := by
    have h₁ := key _ (hcomp a b ha hb)
    have h₂ := key _ (hcomp b.symm a.symm hb' ha')
    rw [← OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm] at h₂
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    exact ⟨h₁, h₂⟩
  change ∀ e ∈ atlas H M, ψ.symm.trans e ∈ contDiffGroupoid ∞ J ∧
    e.symm.trans ψ ∈ contDiffGroupoid ∞ J
  intro e he
  have hM : e ∈ IsManifold.maximalAtlas J ∞ M := IsManifold.subset_maximalAtlas he
  have hE : ContMDiffOn J J ∞ e e.source := contMDiffOn_of_mem_maximalAtlas hM
  have hE' : ContMDiffOn J J ∞ e.symm e.target := contMDiffOn_symm_of_mem_maximalAtlas hM
  exact ⟨hmem ψ.symm e h' h hE hE', hmem e.symm ψ hE' hE h h'⟩

/-- A submanifold of Euclidean space of codimension two that is translated along the smooth path `v`
sweeps out a submanifold of the cylinder of codimension two. -/
theorem isSmoothSubmanifold_moving (hm : 2 ≤ m)
    (hK : InstantonFloer.IsSmoothSubmanifold (𝓡 m) K 2) (hv : ContDiff ℝ ∞ v) :
    InstantonFloer.IsSmoothSubmanifold (𝓡∂ (m + 1))
      (toProd ⁻¹' {p : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin m) | p.2 - v p.1 ∈ K} :
        Set (Space m (EuclideanSpace ℝ (Fin m)))) 2 := by
  let D := ProdOverHalfSpace.diffeomorph m (Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin m)) ∞
  have hs (w : ℝ → EuclideanSpace ℝ (Fin m)) (hw : ContDiff ℝ ∞ w) :
      ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ fun p : Space m (EuclideanSpace ℝ (Fin m)) =>
        D ((toProd p).1, (toProd p).2 + w (toProd p).1) :=
    D.contMDiff.comp (((contMDiff_fst.prodMk (contMDiff_snd.add (hw.contMDiff.comp
      (contMDiff_subtypeVal_Icc.comp contMDiff_fst))))).comp D.symm.contMDiff)
  let σ : Space m (EuclideanSpace ℝ (Fin m)) ≃ₜ Space m (EuclideanSpace ℝ (Fin m)) :=
    { toFun := fun p => D ((toProd p).1, (toProd p).2 + -v (toProd p).1)
      invFun := fun p => D ((toProd p).1, (toProd p).2 + v (toProd p).1)
      left_inv := fun p => congrArg D (Prod.ext rfl (neg_add_cancel_right _ _))
      right_inv := fun p => congrArg D (Prod.ext rfl (add_neg_cancel_right _ _))
      continuous_toFun := (hs _ hv.neg).continuous
      continuous_invFun := (hs _ hv).continuous }
  have hσ (y) : y ∈ (toProd ⁻¹' {p : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin m) | p.2 - v p.1 ∈ K} :
      Set (Space m (EuclideanSpace ℝ (Fin m)))) ↔ σ y ∈ cylinderOver K :=
    iff_of_eq (congrArg (· ∈ K) (sub_eq_add_neg _ _))
  have hS : (toProd ⁻¹' {p : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin m) | p.2 - v p.1 ∈ K} :
      Set (Space m (EuclideanSpace ℝ (Fin m)))) = σ ⁻¹' cylinderOver K := Set.ext hσ
  have hcl : IsClosed (σ ⁻¹' cylinderOver K) :=
    (isClosed_cylinderOver hK.1).preimage σ.continuous
  have hT := isSmoothSubmanifold_cylinderOver hm hK
  rw [hS]
  have hσ₁ : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ σ := hs (fun t => -v t) hv.neg
  have hσ₂ : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ σ.symm := hs v hv
  refine ⟨hcl, fun x hx => ?_⟩
  obtain ⟨φ, hφ, hxφ, hφK⟩ := hT.2 (σ x) hx
  have h₁ : ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (φ ∘ σ) (σ ⁻¹' φ.source) :=
    (contMDiffOn_of_mem_maximalAtlas hφ).comp hσ₁.contMDiffOn (Subset.refl _)
  have h₂ : ContMDiffOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (σ.symm ∘ φ.symm) φ.target :=
    hσ₂.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ)
  exact ⟨σ.transOpenPartialHomeomorph φ,
    mem_maximalAtlas_of_smooth_symm (ψ := σ.transOpenPartialHomeomorph φ) h₁ h₂,
    hxφ, fun y hy => hφK (σ y) hy⟩

/-- A compact submanifold of Euclidean space of codimension two that is translated along a smooth
path, at rest at first and in the end, sweeps out a compact submanifold of the cylinder, which is a
product near the two ends. -/
theorem isSmoothSubmanifold_moving_and_eventually (hm : 2 ≤ m)
    (hK : InstantonFloer.IsSmoothSubmanifold (𝓡 m) K 2)
    (hc : IsCompact K) (hv : ContDiff ℝ ∞ v) (h₀ : ∀ᶠ t in 𝓝 0, v t = v 0)
    (h₁ : ∀ᶠ t in 𝓝 1, v t = v 1) :
    IsCompact {p : unitInterval × EuclideanSpace ℝ (Fin m) | p.2 - v p.1 ∈ K} ∧
      InstantonFloer.IsSmoothSubmanifold (𝓡∂ (m + 1))
        (toProd ⁻¹' {p : Icc (0 : ℝ) 1 × EuclideanSpace ℝ (Fin m) | p.2 - v p.1 ∈ K} :
          Set (Space m (EuclideanSpace ℝ (Fin m)))) 2 ∧
      (∀ᶠ t : unitInterval in 𝓝 0, {x | x - v t ∈ K} = {x | x - v 0 ∈ K}) ∧
      ∀ᶠ t : unitInterval in 𝓝 1, {x | x - v t ∈ K} = {x | x - v 1 ∈ K} := by
  have hv' : Continuous v := hv.continuous
  refine ⟨?_, isSmoothSubmanifold_moving hm hK hv, ?_, ?_⟩
  · have h : Continuous fun q : unitInterval × EuclideanSpace ℝ (Fin m) => (q.1, q.2 + v q.1) := by
      fun_prop
    convert (isCompact_univ.prod hc).image h using 1
    ext p
    refine ⟨fun hp => ⟨(p.1, p.2 - v p.1), ⟨mem_univ _, hp⟩, Prod.ext rfl (sub_add_cancel _ _)⟩, ?_⟩
    rintro ⟨q, hq, rfl⟩
    exact (congrArg (· ∈ K) (add_sub_cancel_right _ _)).mpr hq.2
  · exact ((continuous_subtype_val.tendsto (0 : unitInterval)).eventually h₀).mono
      fun t ht => by rw [ht]
  · exact ((continuous_subtype_val.tendsto (1 : unitInterval)).eventually h₁).mono
      fun t ht => by rw [ht]

end AdditionalLemmas
