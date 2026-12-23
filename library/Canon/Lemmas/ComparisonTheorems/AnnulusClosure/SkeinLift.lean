/-
The framed skein of an oriented three-manifold in quotients of the skein of a plane region.
-/
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.WritheScaling
import Canon.Lemmas.Homfly.Annulus.LoopTangle
import Canon.Lemmas.Links2.FramedPoints
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Bridge

/-!
# From bands to diagrams, with any value of the circle

`SkeinStructure.BandBridge.exists_planeMap` needs the parameter `z` to be invertible, because the
skein of a plane region knows the circle only up to `z`.  In a quotient of this skein where the
circle has the value `δ` no condition on `z` and `δ` is needed.

## Main results

* `ComparisonTheorems.AnnulusClosure.exists_circlePictures`: bands beside a flat ring in a cube show the
  two pictures of the circle relation.
* `ComparisonTheorems.AnnulusClosure.exists_skeinLift`: the map from the framed skein.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Function Homfly Skein SkeinStructure.BandBridge
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F : Set ℂ} {n : ℕ} {φ : R3 → R3} {b : Fin n → ℝ × ℝ → R3}

/-- The unit circle with period one. -/
theorem roundCircle_one (t : ℝ) : roundCircle 1 t = Knot.unknot 0 (2 * Real.pi * t) := by
  ext k
  fin_cases k <;> simp [roundCircle] <;> rfl

/-- The trivial circle lies in the standard cube. -/
theorem mem_standardBall_of_mem_trivialCircle {q : R3 × R3 × R3} (hq : q ∈ trivialCircle) :
    q.1 ∈ standardBall := by
  obtain ⟨t, -, a, e, c, -, -, rfl⟩ := hq
  have h := roundCircle_mem (r := 1) (by norm_num) (t / (2 * Real.pi))
  rwa [roundCircle_one, mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h

/-- The framed points of the unit circle of a chart with the vertical of the chart. -/
theorem framedPointsOn_chartCircle (hφ : Differentiable ℝ φ) :
    framedPointsOn (fun t => φ (roundCircle 1 t))
        (fun t => fderiv ℝ φ (roundCircle 1 t) vertical) univ =
      (fun q => (φ q.1, fderiv ℝ φ q.1 q.2.1, fderiv ℝ φ q.1 q.2.2)) '' trivialCircle := by
  rw [Published2.SkeinPicture.framedPointsOn_comp hφ (γ := roundCircle 1) (fun t =>
    (hasDerivAt_roundCircle 1 t).differentiableAt) fun _ => vertical, trivialCircle,
    show roundCircle 1 = _ from funext roundCircle_one]
  exact congrArg _ (AnnulusLoop.framedPointsOn_comp_mul (Knot.unknot 0) (fun _ => vertical)
    Real.two_pi_pos)

/-- **Bands beside a flat ring in a cube** show the two pictures of the circle relation. -/
theorem exists_circlePictures (hφ : IsChartIn (thickening F) φ) (hb : IsBandsIn F b)
    (hd : Disjoint (φ '' standardBall) (bandSet b))
    (hb' : IsBandsIn F (Fin.append b (circleBand φ))) :
    ∃ T T' : ClosedLink F, ShowsPicture φ ∅ T ∧ ShowsPicture φ trivialCircle T' ∧
      AgreeOff φ T T' ∧ bandClass F b hb = Quot.mk _ T ∧
      bandClass F (Fin.append b (circleBand φ)) hb' = Quot.mk _ T' := by
  obtain ⟨J, hC⟩ := exists_isCubeChart hφ.1
  have hT := hb.isCurvesIn_transverse (fun i => (hb.normal_regular i).1)
    (fun i => (hb.normal_regular i).2) fun i s => (hb.det_normal_pos i s).ne'
  have hT' := isCurvesIn_ring hC hφ.2 hb hd one_pos (by norm_num)
  have hpts : (closedCurves (ringCurves φ b 1) (ringFields φ b 1)).points =
      (closedCurves (level b 0) (normal b)).points ∪
        (fun q => (φ q.1, fderiv ℝ φ q.1 q.2.1, fderiv ℝ φ q.1 q.2.2)) '' trivialCircle := by
    rw [← framedPointsOn_chartCircle (hC.contDiff.differentiable (by simp)), points_closedCurves,
      points_closedCurves]
    ext q
    simp only [mem_union, mem_iUnion, ringCurves, ringFields]
    exact ⟨fun ⟨i, hi⟩ => i.addCases (motive := fun i => q ∈ framedPointsOn (Fin.append (level b 0)
      _ i) (Fin.append (normal b) _ i) univ → _) (fun i hi => Or.inl ⟨i, by simpa using hi⟩)
        (fun i hi => Or.inr (by simpa using hi)) hi,
      fun h => h.elim (fun ⟨i, hi⟩ => ⟨Fin.castAdd 1 i, by simpa using hi⟩)
        fun hi => ⟨Fin.natAdd n 0, by simpa using hi⟩⟩
  have hout : (closedCurves (level b 0) (normal b)).points ∩
      Prod.fst ⁻¹' (φ '' standardBall) = ∅ := by
    rw [points_closedCurves, ← disjoint_iff_inter_eq_empty, disjoint_iUnion_left]
    refine fun i => disjoint_left.2 ?_
    rintro _ ⟨s, -, a, e, c, -, -, rfl⟩ h
    exact disjoint_left.1 hd h ⟨i, s, 0, abs_zero_le_one, rfl⟩
  have hring : (fun q : R3 × R3 × R3 => (φ q.1, fderiv ℝ φ q.1 q.2.1, fderiv ℝ φ q.1 q.2.2)) ''
      trivialCircle ⊆ Prod.fst ⁻¹' (φ '' standardBall) := by
    rintro _ ⟨q, hq, rfl⟩
    exact mem_image_of_mem φ (mem_standardBall_of_mem_trivialCircle hq)
  refine ⟨⟨_, hT.isSurfaceTangle⟩, ⟨_, hT'.isSurfaceTangle⟩, ?_, ?_, ?_, bandClass_eq_normal hb,
    bandClass_append_circleBand hC hφ.2 hb hd hb'⟩
  · rw [ShowsPicture, hout, empty_inter, image_empty]
  · rw [ShowsPicture, hpts, union_inter_distrib_right, hout, empty_union, inter_eq_left.2 hring,
      inter_eq_left.2 (show trivialCircle ⊆ Prod.fst ⁻¹' standardBall from fun q hq =>
        mem_standardBall_of_mem_trivialCircle hq)]
  · rw [AgreeOff, hpts, union_sdiff_distrib, sdiff_eq_empty.2 hring, union_empty]

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] {x v : Rˣ} {z δ : R}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {j : M → R3}

/-- **From the framed skein to a quotient of the skein of a region.**  A placement of an oriented
three-manifold over `F` induces a linear map from its framed skein to every quotient of the skein
of `F` in which a circle counts as `δ`.  It takes bands to their centre lines, framed by the bands,
times `x` to the power of minus the writhe. -/
theorem exists_skeinLift (hj : IsPlacement F o j) (q : ClosedSkein F x v z →ₗ[R] N)
    (hq : ∀ (φ : R3 → R3) (D D' : ClosedLink F), IsChartIn (thickening F) φ →
      ShowsPicture φ ∅ D → ShowsPicture φ trivialCircle D' → AgreeOff φ D D' →
      q (ClosedSkein.mk x v z D') = δ • q (ClosedSkein.mk x v z D)) :
    ∃ Φ : FramedSkein o (↑v⁻¹ : R) z δ →ₗ[R] N, ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → M)
      (hb : IsBandFamily I b) (D : ClosedLink F),
      bandClass F (fun i p => j (b i p)) (hj.isBandsIn hb) = Quot.mk _ D →
      Φ (FramedSkein.mk o _ z δ b hb) =
        ((x ^ (-D.1.writhe) : Rˣ) : R) • q (ClosedSkein.mk x v z D) := by
  obtain ⟨S, hS⟩ := exists_writheScaling F x v z
  set f : ClosedSkein F 1 v z →ₗ[R] N := q ∘ₗ S
  have hf : ∀ D, f (ClosedSkein.mk 1 v z D) =
      ((x ^ (-D.1.writhe) : Rˣ) : R) • q (ClosedSkein.mk x v z D) := fun D => by
    rw [LinearMap.comp_apply, hS, map_smul]
  refine ⟨FramedSkein.lift (fun c => f (linkValue hj v z c)) (fun _ _ _ _ _ hp hm hz h => ?_)
    (fun _ _ _ _ hb hc h => ?_) fun n b φ hb hb' hφ hd => ?_, fun n b hb D hD => ?_⟩
  · rw [← map_sub, linkValue_triple hj hp hm hz h, map_smul]
  · rw [linkValue_twist hj hb hc h, map_smul]
  · have e : (fun i p => j (Fin.append b (circleBand φ) i p)) =
        Fin.append (fun i p => j (b i p)) (circleBand (j ∘ φ)) := by
      funext i p
      induction i using Fin.addCases <;> simp [circleBand]
    have h1 : IsBandsIn F (Fin.append (fun i p => j (b i p)) (circleBand (j ∘ φ))) :=
      e ▸ hj.isBandsIn hb'
    have hdis : Disjoint ((j ∘ φ) '' standardBall) (bandSet fun i p => j (b i p)) := by
      rw [image_comp, bandSet_comp]
      exact (disjoint_image_iff hj.injective).2 hd
    obtain ⟨T, T', hT, hT', ha, hc, hc'⟩ :=
      exists_circlePictures (hj.isChartIn hφ) (hj.isBandsIn hb) hdis h1
    have hv : linkValue hj v z (OrientedLinkClass.mk b hb) = ClosedSkein.mk 1 v z T :=
      congrArg (classValue F v z) hc
    have hv' : linkValue hj v z (OrientedLinkClass.mk _ hb') = ClosedSkein.mk 1 v z T' :=
      congrArg (classValue F v z) ((bandClass_reindex _ h1 (Equiv.refl _) fun i =>
        (congrFun e i).symm).trans hc')
    rw [hv, hv', hf, hf, hq _ T T' (hj.isChartIn hφ) hT hT' ha,
      writhe_eq_of_trivialCircle (hj.isChartIn hφ).1 hT hT' ha, smul_comm]
  · rw [FramedSkein.lift_mk, linkValue_mk, ← hf]
    exact congrArg (fun c => f (classValue F v z c)) hD

end ComparisonTheorems.AnnulusClosure
