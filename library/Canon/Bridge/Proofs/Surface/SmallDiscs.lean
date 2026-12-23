/-
Small discs in a surface and the complement of their interiors.
-/
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.HalfCharts
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.LevelChart
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Discs removed from a surface

Round a point of a rim of a removed disc, the squared norm in the coordinate of the disc is the
first coordinate of a chart of a manifold with boundary.

## Main results

* `Manifold.exists_smallDiscs`: small parametrised discs about finitely many points.
* `Manifold.exists_isManifold_compl_discs`: the complement of the open discs.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {n : ℕ}

/-- Finitely many points of a Hausdorff surface are the centres of parametrised planes with
disjoint ranges, each in a given neighbourhood of its centre. -/
theorem exists_smallDiscs [T2Space X] {p : Fin n → X} (hp : Injective p) {U : Fin n → Set X}
    (hU : ∀ i, IsOpen (U i) ∧ p i ∈ U i) :
    ∃ Φ : Fin n → PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) X ∞,
      (∀ i, (Φ i).source = univ ∧ Φ i 0 = p i ∧ range (Φ i) ⊆ U i) ∧
        Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j)) := by
  obtain ⟨V, hV, hVd⟩ := (finite_range p).t2_separation
  let c := fun i => chartAt (EuclideanSpace ℝ (Fin 2)) (p i)
  have hmem : ∀ i, (c i).target ∩ (c i).symm ⁻¹' (U i ∩ V (p i)) ∈ 𝓝 (c i (p i)) := fun i => by
    refine ((c i).isOpen_inter_preimage_symm ((hU i).1.inter (hV (p i)).2)).mem_nhds ?_
    refine ⟨(c i).map_source (mem_chart_source _ _), ?_⟩
    show (c i).symm (c i (p i)) ∈ U i ∩ V (p i)
    rw [(c i).left_inv (mem_chart_source _ _)]
    exact ⟨(hU i).2, (hV (p i)).1⟩
  choose r hr hball using fun i => Metric.mem_nhds_iff.1 (hmem i)
  let Q := fun i => (OpenPartialHomeomorph.univBall (c i (p i)) (r i)).trans (c i).symm
  have hsrc : ∀ i, (Q i).source = univ := fun i => eq_univ_of_forall fun z =>
    ⟨by simp, (hball i (by
      simpa [OpenPartialHomeomorph.univBall_target _ (hr i)] using
        (OpenPartialHomeomorph.univBall (c i (p i)) (r i)).map_source
          (x := z) (by simp))).1⟩
  have hsmall : ∀ i z, Q i z ∈ U i ∩ V (p i) := fun i z => (hball i (by
    simpa [OpenPartialHomeomorph.univBall_target _ (hr i)] using
      (OpenPartialHomeomorph.univBall (c i (p i)) (r i)).map_source (x := z) (by simp))).2
  let Φ := fun i =>
    ({ toPartialEquiv := (Q i).toPartialEquiv
       open_source := (Q i).open_source
       open_target := (Q i).open_target
       contMDiffOn_toFun := contMDiffOn_chart_symm.comp
         (OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).contMDiff.contMDiffOn fun z hz => hz.2
       contMDiffOn_invFun :=
         ((OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤)).contMDiffOn).comp
           (contMDiffOn_chart.mono fun y hy => hy.1) fun y hy => by
             simpa [OpenPartialHomeomorph.univBall_target _ (hr i)] using hy.2 } :
      PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) X ∞)
  refine ⟨Φ, fun i => ⟨hsrc i, ?_, range_subset_iff.2 fun z => (hsmall i z).1⟩, fun i j hij => ?_⟩
  · show (c i).symm (OpenPartialHomeomorph.univBall (c i (p i)) (r i) 0) = p i
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact (c i).left_inv (mem_chart_source _ _)
  · exact (hVd (mem_range_self i) (mem_range_self j) (hp.ne hij)).mono
      (range_subset_iff.2 fun z => (hsmall i z).2) (range_subset_iff.2 fun z => (hsmall j z).2)

variable {Φ : Fin n → PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) X ∞}

omit [IsManifold (𝓡 2) ∞ X] in
/-- A parametrisation defined on the whole plane is an open embedding. -/
theorem isOpenEmbedding_of_source_eq_univ
    {φ : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) X ∞} (h : φ.source = univ) :
    IsOpenEmbedding φ :=
  φ.toOpenPartialHomeomorph.isOpenEmbedding h

omit [IsManifold (𝓡 2) ∞ X] in
/-- A parametrisation defined on the whole plane has bijective derivative everywhere. -/
theorem bijective_mfderiv_of_source_eq_univ
    {φ : PartialDiffeomorph (𝓡 2) (𝓡 2) (EuclideanSpace ℝ (Fin 2)) X ∞} (h : φ.source = univ)
    (z : EuclideanSpace ℝ (Fin 2)) : Bijective (mfderiv (𝓡 2) (𝓡 2) φ z) :=
  IsLocalDiffeomorphAt.bijective_mfderiv ⟨φ, by simp [h], fun _ _ => rfl⟩ (by simp)

/-- The complement of open unit discs in disjoint parametrised planes is a manifold with
boundary, smoothly included with bijective derivative; its boundary points are those of the unit
circles. -/
theorem exists_isManifold_compl_discs [T2Space X] (hΦ : ∀ i, (Φ i).source = univ)
    (hd : Pairwise fun i j => Disjoint (range (Φ i)) (range (Φ j)))
    (hne : ((⋃ i, Φ i '' ball 0 1)ᶜ).Nonempty) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 2) ↥(⋃ i, Φ i '' ball 0 1)ᶜ,
      IsManifold (𝓡∂ 2) ∞ ↥(⋃ i, Φ i '' ball 0 1)ᶜ ∧
      ContMDiff (𝓡∂ 2) (𝓡 2) ∞ (Subtype.val : ↥(⋃ i, Φ i '' ball 0 1)ᶜ → X) ∧
      (∀ x : ↥(⋃ i, Φ i '' ball 0 1)ᶜ, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) Subtype.val x)) ∧
      ∀ x : ↥(⋃ i, Φ i '' ball 0 1)ᶜ,
        (𝓡∂ 2).IsBoundaryPoint x ↔ (x : X) ∈ ⋃ i, Φ i '' sphere 0 1 := by
  have hemb := fun i => isOpenEmbedding_of_source_eq_univ (hΦ i)
  -- which values of the parametrisations are kept
  have hiff : ∀ i q, Φ i q ∈ (⋃ j, Φ j '' ball 0 1)ᶜ ↔ 1 ≤ ‖q‖ := fun i q => by
    refine ⟨fun h => not_lt.1 fun hq =>
      h (mem_iUnion_of_mem i ⟨q, mem_ball_zero_iff.2 hq, rfl⟩), fun hq h => ?_⟩
    obtain ⟨j, q', hq', he⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by
      by_contra hji
      exact disjoint_left.1 (hd hji) ⟨q', rfl⟩ ⟨q, he.symm⟩
    obtain rfl := (hemb j).injective he
    exact (mem_ball_zero_iff.1 hq').not_ge hq
  have hclosed : IsClosed (⋃ i, Φ i '' closedBall 0 1) :=
    isClosed_iUnion_of_finite fun i =>
      ((isCompact_closedBall _ _).image (hemb i).continuous).isClosed
  have hopen : IsOpen (⋃ i, Φ i '' closedBall 0 1)ᶜ := hclosed.isOpen_compl
  have hout : (⋃ i, Φ i '' closedBall 0 1)ᶜ ⊆ (⋃ i, Φ i '' ball 0 1)ᶜ :=
    compl_subset_compl.2 (iUnion_mono fun i => image_mono ball_subset_closedBall)
  obtain ⟨cs, hm, hval, hint, hret⟩ := Canon.exists_isManifold_of_halfCharts (n := 2) (I := 𝓡 2)
    (L := (⋃ i, Φ i '' ball 0 1)ᶜ) (by
    intro x hx
    by_cases hxc : x ∈ ⋃ i, Φ i '' closedBall 0 1
    · -- a point of a rim
      obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hxc
      have hz1 : ‖z‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hz) ((hiff i z).1 hx)
      have hder : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) => ‖q‖ ^ 2 - 1) z ≠ 0 := by
        rw [fderiv_sub_const, fderiv_norm_sq_apply]
        intro h
        have := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => f z) h
        simp [hz1] at this
      obtain ⟨φ, hzφ, -, hφ, hφ', hφ0⟩ := Canon.exists_coordinateChange_of_fderiv_ne_zero
        isOpen_univ ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn (mem_univ z) hder
      refine ⟨(Φ i).toOpenPartialHomeomorph.symm ≫ₕ φ, ⟨(Φ i).map_source (by simp [hΦ]), ?_⟩,
        (contMDiffOn_iff_contDiffOn.2 hφ).comp ((Φ i).contMDiffOn_invFun.mono fun y hy => hy.1)
          fun y hy => hy.2,
        (Φ i).contMDiffOn_toFun.comp ((contMDiffOn_iff_contDiffOn.2 hφ').mono fun y hy => hy.1)
          fun y hy => by simp [hΦ], fun y hy => ?_⟩
      · show (Φ i).toPartialEquiv.symm (Φ i z) ∈ φ.source
        rwa [(Φ i).left_inv (by simp [hΦ])]
      · obtain ⟨q, hq, rfl⟩ : ∃ q, q ∈ φ.source ∧ Φ i q = y :=
          ⟨_, hy.2, (Φ i).right_inv hy.1⟩
        rw [hiff]
        show _ ↔ 0 ≤ φ ((Φ i).toPartialEquiv.symm (Φ i q)) 0
        rw [(Φ i).left_inv (by simp [hΦ]), hφ0 q hq, sub_nonneg, one_le_sq_iff₀ (norm_nonneg q)]
    · -- a point off the closed discs
      let c := chartAt (EuclideanSpace ℝ (Fin 2)) x
      let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 - c x
      let W : Set X := c.source ∩ c ⁻¹' {q | 0 < (q + v) 0} ∩ (⋃ i, Φ i '' closedBall 0 1)ᶜ
      have hW : IsOpen W := (c.continuousOn.isOpen_inter_preimage c.open_source
        (isOpen_lt continuous_const
          ((PiLp.continuous_apply 2 _ 0).comp (continuous_add_const v)))).inter hopen
      refine ⟨(c ≫ₕ (Homeomorph.addRight v).toOpenPartialHomeomorph).restrOpen W hW,
        ⟨⟨mem_chart_source _ _, trivial⟩, ⟨mem_chart_source _ _, ?_⟩, hxc⟩,
        ((contDiff_id.add contDiff_const).contMDiff.comp_contMDiffOn contMDiffOn_chart).mono
          fun y hy => hy.1.1,
        contMDiffOn_chart_symm.comp
          (contDiff_id.add contDiff_const).contMDiff.contMDiffOn fun q hq => hq.1.2,
        fun y hy => iff_of_true (hout hy.2.2) (le_of_lt (hy.2.1.2 : 0 < (c y + v) 0))⟩
      show 0 < (c x + v) 0
      simp [v])
  refine ⟨cs, hm, hval, fun x => ?_, fun x => ?_⟩
  · -- the derivative of the inclusion
    classical
    obtain ⟨x₀, hx₀⟩ := hne
    let r : X → ↥(⋃ i, Φ i '' ball 0 1)ᶜ :=
      fun y => if h : y ∈ (⋃ i, Φ i '' ball 0 1)ᶜ then ⟨y, h⟩ else ⟨x₀, hx₀⟩
    have hr : ∀ y : ↥(⋃ i, Φ i '' ball 0 1)ᶜ, r y = y := fun y => dif_pos y.2
    have hrd := ((hret r hr) (x : X) x.2).mdifferentiableWithinAt (by simp)
    have hcomp := mfderivWithin_comp (I := 𝓡∂ 2) (I' := 𝓡 2) (I'' := 𝓡∂ 2) x
      (f := (Subtype.val : ↥(⋃ i, Φ i '' ball 0 1)ᶜ → X)) (g := r) (s := univ) hrd
      (hval.mdifferentiable (by simp) x).mdifferentiableWithinAt (fun y _ => y.2)
      (uniqueMDiffWithinAt_univ _)
    rw [mfderivWithin_univ, mfderivWithin_univ, show r ∘ Subtype.val = id from funext hr,
      mfderiv_id] at hcomp
    have hinj : Injective (mfderiv (𝓡∂ 2) (𝓡 2)
        (Subtype.val : ↥(⋃ i, Φ i '' ball 0 1)ᶜ → X) x) := fun a b hab => by
      have ha := congrArg (fun f => f a) hcomp
      have hb := congrArg (fun f => f b) hcomp
      exact ha.trans ((congrArg
        (mfderivWithin (𝓡 2) (𝓡∂ 2) r (⋃ i, Φ i '' ball 0 1)ᶜ (x : X)) hab).trans hb.symm)
    let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv (𝓡∂ 2) (𝓡 2) (Subtype.val : ↥(⋃ i, Φ i '' ball 0 1)ᶜ → X) x).toLinearMap
    exact ⟨hinj, A.surjective_of_injective hinj⟩
  · rw [(𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint, hint]
    constructor
    · intro h
      by_contra hs
      refine h (mem_interior.2 ⟨_, hout, hopen, fun hc => hs ?_⟩)
      obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 hc
      exact mem_iUnion_of_mem i ⟨z, mem_sphere_zero_iff_norm.2
        (le_antisymm (mem_closedBall_zero_iff.1 hz) ((hiff i z).1 (hzx ▸ x.2))), hzx⟩
    · intro h hi
      obtain ⟨i, z, hz, hzx⟩ := mem_iUnion.1 h
      have hnhds : Φ i ⁻¹' (⋃ j, Φ j '' ball 0 1)ᶜ ∈ 𝓝 z :=
        (hemb i).continuous.continuousAt (hzx ▸ mem_interior_iff_mem_nhds.1 hi)
      have hcl : z ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
        rw [closure_ball _ one_ne_zero]
        exact sphere_subset_closedBall hz
      obtain ⟨q, hq, hqb⟩ := mem_closure_iff_nhds.1 hcl _ hnhds
      exact hq (mem_iUnion_of_mem i ⟨q, hqb, rfl⟩)

end Manifold
