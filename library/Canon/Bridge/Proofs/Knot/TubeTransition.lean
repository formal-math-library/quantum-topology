/-
Orientation-preserving tubes of one knot in a complement: their boundary tori are homotopic.
-/
import Canon.Bridge.Proofs.Knot.TopologicalTube
import Canon.Knot.PositiveTube
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Knot.PeripheralHomology
import Canon.Other.Proofs.Lemmas.Knot.Tube.Comparison

/-!
# Two tubes of one component inside a link complement

Let `C` be a subset of the 3-sphere containing a knot `K`, and let `ν`, `ν'` be positive tubes of
`K` that meet `C` only in `K`, whose cores run in the same direction and whose parallels vanish in
the homology of the knot complement. Then one path of the complement of `C` carries the meridian
and the parallel of the one tube to those of the other. The proof compares the tubes by a
transition map near the core; no uniqueness of tubular neighbourhoods is used.

## Main results

* `Knot.IsPositiveTube.exists_openTube`: a positive tube contains an open tube around the same
  core, along the same rays.
* `Knot.IsPositiveTube.exponents_of_homotopic`: the comparison of two tubes.
-/

noncomputable section

open Set Metric Topology Filter
open scoped unitInterval

namespace Knot

namespace IsPositiveTube

variable {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {ν ν' : Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- A positive tube preserves orientation in the stereographic chart. -/
theorem isTopologicalTube (h : IsPositiveTube K ν) : Canon.IsTopologicalTube ν := by
  refine h.isTube.isTopologicalTube fun u hu0 hu => (h.isOrientationPreservingAt u hu0 hu).congr ?_
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 4) | v 2 ^ 2 + v 3 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  filter_upwards [hopen.mem_nhds hu] with v hv
  rw [solidTorusCone, if_pos (le_of_lt hv)]

/-- A positive tube contains an open tube with the same core, along the same rays, that preserves
orientation in the stereographic chart. -/
theorem exists_openTube (h : IsPositiveTube K ν) :
    ∃ f : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsOpenEmbedding f ∧
      (∀ z w, ‖((1 / 2) / √(1 + 2 * ‖w‖ ^ 2)) • w‖ < 1 ∧
        f (z, w) = Canon.solidTorusExtend ν (z, ((1 / 2) / √(1 + 2 * ‖w‖ ^ 2)) • w)) ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), f (Circle.exp (v 0), ⟨v 1, v 2⟩) ≠ Canon.SphereThree.northPole →
        Canon.IsOrientationPreservingAt
          (fun u => Canon.ofSphereThree (f (Circle.exp (u 0), ⟨u 1, u 2⟩))) v := by
  have hτ := h.isTopologicalTube
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  let g : Circle × ℂ → Circle × ℂ := Canon.squeezeTube (1 / 2) ∘ Canon.squeezeTube 1
  have hgo : IsOpenEmbedding g :=
    (Canon.isOpenEmbedding_squeezeTube _).comp (Canon.isOpenEmbedding_squeezeTube 1)
  have hlt : ∀ x, ‖(g x).2‖ < 1 := fun x =>
    (Canon.norm_squeezeTube_lt hr _).trans (by norm_num)
  let F : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Canon.solidTorusExtend ν ∘ g
  have hFc : Continuous F :=
    (Canon.continuousOn_solidTorusExtend hτ.isEmbedding).comp_continuous hgo.continuous
      fun x => (hlt x).le
  have hFi : Function.Injective F := fun x y e => by
    have hx := Canon.solidTorusExtend_apply ν
      ((g x).1, ⟨(g x).2, mem_closedBall_zero_iff.2 (hlt x).le⟩)
    have hy := Canon.solidTorusExtend_apply ν
      ((g y).1, ⟨(g y).2, mem_closedBall_zero_iff.2 (hlt y).le⟩)
    have he := hτ.isEmbedding.injective (hx.symm.trans (e.trans hy))
    exact hgo.injective (Prod.ext (congrArg (fun q : Canon.SolidTorus => q.1) he)
      (congrArg (fun q : Canon.SolidTorus => (q.2 : ℂ)) he))
  refine ⟨F, Canon.CompanionTorus.isOpenEmbedding_of_injective_circle_prod hFc hFi,
    fun z w => ?_, fun v hv => ?_⟩
  · refine ⟨?_, ?_⟩
    · have := hlt (z, w)
      rwa [show g (z, w) = (z, ((1 / 2) / √(1 + 2 * ‖w‖ ^ 2)) • w) from
        Canon.squeezeTube_squeezeTube hr (z, w)] at this
    · exact congrArg (Canon.solidTorusExtend ν) (Canon.squeezeTube_squeezeTube hr (z, w))
  obtain ⟨G, hG, hgG, hdet⟩ := Canon.exists_lift_squeezeTube hr
  have hgv : g (Canon.circlePlane v) = Canon.circlePlane (G v) := hgG v
  have hGlt : ‖(Canon.circlePlane (G v)).2‖ < 1 := hgv ▸ hlt _
  have hpole : Canon.solidTorusExtend ν (Canon.circlePlane (G v)) ≠ Canon.SphereThree.northPole := by
    rw [← hgv]
    exact hv
  let φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u =>
    Canon.ofSphereThree (Canon.solidTorusExtend ν (Canon.circlePlane u))
  have e : (fun u : EuclideanSpace ℝ (Fin 3) =>
      Canon.ofSphereThree (F (Circle.exp (u 0), ⟨u 1, u 2⟩))) = φ ∘ G :=
    funext fun u => congrArg (fun x => Canon.ofSphereThree (Canon.solidTorusExtend ν x)) (hgG u)
  rw [e]
  let B : Set (EuclideanSpace ℝ (Fin 3)) := {u | ‖(Canon.circlePlane u).2‖ < 1}
  have hB : IsOpen B := isOpen_lt Canon.circlePlane.continuous.snd.norm continuous_const
  have hc : ContinuousOn (fun u => Canon.solidTorusExtend ν (Canon.circlePlane u)) B :=
    (Canon.continuousOn_solidTorusExtend hτ.isEmbedding).comp
      Canon.circlePlane.continuous.continuousOn fun u (hu : ‖(Canon.circlePlane u).2‖ < 1) => hu.le
  let D : Set (EuclideanSpace ℝ (Fin 3)) :=
    B ∩ (fun u => Canon.solidTorusExtend ν (Canon.circlePlane u)) ⁻¹'
      {Canon.SphereThree.northPole}ᶜ
  have hD : IsOpen D := hc.isOpen_inter_preimage hB isOpen_compl_singleton
  have hφc : ContinuousOn φ D :=
    Canon.continuousOn_ofSphereThree.comp (hc.mono inter_subset_left) fun _ hu => hu.2
  have hd : LinearMap.det (fderiv ℝ G v : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)) ≠ 0 := (hdet v).ne'
  have hL : HasFDerivAt G ((LinearMap.equivOfDetNeZero _ hd).toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) v :=
    ((hG.differentiable (by simp)) v).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun _ => rfl)
  refine Canon.IsOrientationPreservingAt.comp (hτ.orientation (G v) hGlt hpole)
    ((Canon.isOrientationPreservingAt_iff_det_pos hL
      (Eventually.of_forall fun _ => hG.continuous.continuousAt)).2 ?_)
    hG.continuous.continuousAt ?_ ?_
  · exact hdet v
  · filter_upwards [hD.mem_nhds ⟨hGlt, hpole⟩] with y hy using
      hφc.continuousAt (hD.mem_nhds hy)
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [hD.mem_nhds ⟨hGlt, hpole⟩, ball_mem_nhds (G v) Real.pi_pos] with y hy hyb hne e
    refine hne (Canon.injOn_circlePlane (G v) hyb (mem_ball_self Real.pi_pos) ?_)
    have h' := congrArg Canon.toSphereThree e
    rw [Canon.toSphereThree_ofSphereThree hy.2, Canon.toSphereThree_ofSphereThree hpole] at h'
    have hx := Canon.solidTorusExtend_apply ν
      ((Canon.circlePlane y).1, ⟨(Canon.circlePlane y).2, mem_closedBall_zero_iff.2 hy.1.le⟩)
    have hy' := Canon.solidTorusExtend_apply ν
      ((Canon.circlePlane (G v)).1,
        ⟨(Canon.circlePlane (G v)).2, mem_closedBall_zero_iff.2 hGlt.le⟩)
    have he := hτ.isEmbedding.injective (hx.symm.trans (h'.trans hy'))
    exact Prod.ext (congrArg (fun q : Canon.SolidTorus => q.1) he)
      (congrArg (fun q : Canon.SolidTorus => (q.2 : ℂ)) he)

/-- Points of a tube that meets `C` in its core only lie off `C`, apart from the core. -/
theorem solidTorusExtend_notMem {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsPositiveTube K ν) (hν : range ν ∩ C ⊆ K) {z : Circle} {w : ℂ} (hw : w ≠ 0)
    (hw1 : ‖w‖ ≤ 1) : Canon.solidTorusExtend ν (z, w) ∉ C := by
  rw [Canon.solidTorusExtend_apply ν (z, ⟨w, mem_closedBall_zero_iff.2 hw1⟩)]
  intro hC
  have hK := hν ⟨⟨_, rfl⟩, hC⟩
  rw [← h.isTube.2.1] at hK
  obtain ⟨q, hq, hqp⟩ := hK
  have hq0 : (q.2 : ℂ) = 0 := hq
  rw [h.isTube.1.injective hqp] at hq0
  exact hw hq0

/-- The boundary torus of a positive tube is homotopic, off `C`, to that of the open tube inside
it at every radius. -/
theorem homotopic_torus_openTube {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : IsPositiveTube K ν) (hν : range ν ∩ C ⊆ K) {T : C(Circle × Circle, ↥Cᶜ)}
    (hT : ∀ p, (T p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ν (torusInclusion p))
    {f : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : ∀ z w, ‖((1 / 2) / √(1 + 2 * ‖w‖ ^ 2)) • w‖ < 1 ∧
      f (z, w) = Canon.solidTorusExtend ν (z, ((1 / 2) / √(1 + 2 * ‖w‖ ^ 2)) • w))
    {r : ℝ} (hr : 0 < r) :
    ∃ R : C(Circle × Circle, ↥Cᶜ),
      (∀ p, (R p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = f (p.1, r • (p.2 : ℂ))) ∧
        T.Homotopic R := by
  let c : ℝ := (1 / 2) / √(1 + 2 * r ^ 2) * r
  have hc0 : 0 < c := by positivity
  have hnorm : ∀ w : Circle, ‖r • (w : ℂ)‖ = r := fun w => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
  have hc1 : c ≤ 1 := by
    have h1 := (hf 1 (r • ((1 : Circle) : ℂ))).1
    rw [hnorm, smul_smul, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hc0.le] at h1
    exact h1.le
  have hs : ∀ t : I, 0 < (1 - (t : ℝ)) + t * c ∧ (1 - (t : ℝ)) + t * c ≤ 1 := fun t => by
    refine ⟨?_, by nlinarith [t.2.1]⟩
    rcases t.2.2.lt_or_eq with ht | ht
    · nlinarith [t.2.1]
    · rw [ht]; linarith
  have hmem : ∀ x : I × Circle × Circle,
      Canon.solidTorusExtend ν (x.2.1, ((1 - (x.1 : ℝ)) + x.1 * c) • (x.2.2 : ℂ)) ∈ Cᶜ := fun x =>
    h.solidTorusExtend_notMem hν (smul_ne_zero (hs x.1).1.ne' (Circle.coe_ne_zero _))
      (by rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (hs x.1).1.le]
          exact (hs x.1).2)
  let H : C(I × Circle × Circle, ↥Cᶜ) :=
    ⟨fun x => ⟨_, hmem x⟩, ((Canon.continuousOn_solidTorusExtend h.isTube.1).comp_continuous
      (by fun_prop) fun x => by
        show ‖((1 - (x.1 : ℝ)) + x.1 * c) • (x.2.2 : ℂ)‖ ≤ 1
        rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (hs x.1).1.le]
        exact (hs x.1).2).subtype_mk _⟩
  refine ⟨H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _)), fun p => ?_,
    ⟨⟨H, fun p => Subtype.ext ?_, fun _ => rfl⟩⟩⟩
  · rw [(hf p.1 _).2, hnorm, smul_smul]
    change Canon.solidTorusExtend ν (p.1, ((1 - ((1 : I) : ℝ)) + ((1 : I) : ℝ) * c) • (p.2 : ℂ)) = _
    simp [c]
  · change Canon.solidTorusExtend ν (p.1, ((1 - ((0 : I) : ℝ)) + ((0 : I) : ℝ) * c) • (p.2 : ℂ)) = _
    rw [hT]
    simpa [torusInclusion] using Canon.solidTorusExtend_apply ν (torusInclusion p)

/-- Homotopic maps induce the same homomorphism up to a change of base point, with the base point
of the first named. -/
theorem _root_.FundamentalGroup.exists_map_eq_mulEquivOfPath_mapOfEq {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f f' : C(X, Y)} (H : f.Homotopic f') {x : X}
    {y : Y} (hy : f x = y) :
    ∃ δ : Path y (f' x), ∀ g, FundamentalGroup.map f' x g =
      FundamentalGroup.fundamentalGroupMulEquivOfPath δ (FundamentalGroup.mapOfEq f hy g) := by
  subst hy
  obtain ⟨H⟩ := H
  exact ⟨H.evalAt x, fun g => by
    rw [FundamentalGroup.mapOfEq_rfl_apply, FundamentalGroup.map_eq_mulEquivOfPath_evalAt H]⟩

/-- The torus map `(z, w) ↦ (z, z ^ c * w ^ d)`. -/
theorem torusMatrixMap_one_zero_apply (c d : ℤ) (p : Circle × Circle) :
    Canon.torusMatrixMap 1 0 c d p = (p.1, p.1 ^ c * p.2 ^ d) := by
  simp [Canon.torusMatrixMap, Canon.torusCharacter]

/-- An integer power of a point of the circle given by an angle. -/
theorem exp_zpow (n : ℤ) (t : ℝ) : Circle.exp t ^ n = Circle.exp (n * t) := by
  rw [← zsmul_eq_mul, Circle.exp_zsmul]

/-- In the homology of the knot complement a tube homotopic, through `(z, w) ↦ (z, z ^ c w ^ d)`,
to a second one has `d = ± 1`, and `c = 0` when both parallels vanish. -/
theorem exponents_of_homotopic (h : IsPositiveTube K ν) (h' : IsPositiveTube K ν') {c d : ℤ}
    (H : (h.isTube.boundaryTorus.comp (Canon.torusMatrixMap 1 0 c d)).Homotopic
      h'.isTube.boundaryTorus)
    (hpar : Abelianization.of (h.isTube.parallel (1, 1)) = 1)
    (hpar' : Abelianization.of (h'.isTube.parallel (1, 1)) = 1) :
    c = 0 ∧ (d = 1 ∨ d = -1) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hM : Canon.torusMatrixMap 1 0 c d ((1 : Circle), (1 : Circle)) = (1, 1) := by
    simp [torusMatrixMap_one_zero_apply]
  have hy : (h.isTube.boundaryTorus.comp (Canon.torusMatrixMap 1 0 c d)) (1, 1) =
      h.isTube.boundaryTorus (1, 1) := congrArg h.isTube.boundaryTorus hM
  obtain ⟨δ, hδ⟩ := FundamentalGroup.exists_map_eq_mulEquivOfPath_mapOfEq H hy
  have hm : FundamentalGroup.mapOfEq _ hy
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusMeridianLoop (1, 1)))) =
      h.isTube.parallel (1, 1) ^ (0 : ℤ) * h.isTube.meridian (1, 1) ^ d := by
    rw [FundamentalGroup.mapOfEq_apply]
    refine FundamentalGroup.torus_eq_zpow_mul_zpow (f := h.isTube.boundaryTorus)
      h.isTube.boundaryTorus.continuous 1 1 0 d
      ((torusParallelLoop (1, 1)).map h.isTube.boundaryTorus.continuous)
      ((torusMeridianLoop (1, 1)).map h.isTube.boundaryTorus.continuous)
      (((torusMeridianLoop (1, 1)).map
        (h.isTube.boundaryTorus.comp (Canon.torusMatrixMap 1 0 c d)).continuous).cast hy.symm
          hy.symm)
      (fun _ => rfl) (fun _ => rfl) (fun t => congrArg h.isTube.boundaryTorus ?_)
    rw [torusMatrixMap_one_zero_apply]
    simp only [torusMeridianLoop, Path.coe_mk_mk, exp_zpow, one_zpow, one_mul, Int.cast_zero,
      zero_mul, mul_zero, Circle.exp_zero]
    ring_nf
  have hl : FundamentalGroup.mapOfEq _ hy
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusParallelLoop (1, 1)))) =
      h.isTube.parallel (1, 1) ^ (1 : ℤ) * h.isTube.meridian (1, 1) ^ c := by
    rw [FundamentalGroup.mapOfEq_apply]
    refine FundamentalGroup.torus_eq_zpow_mul_zpow (f := h.isTube.boundaryTorus)
      h.isTube.boundaryTorus.continuous 1 1 1 c
      ((torusParallelLoop (1, 1)).map h.isTube.boundaryTorus.continuous)
      ((torusMeridianLoop (1, 1)).map h.isTube.boundaryTorus.continuous)
      (((torusParallelLoop (1, 1)).map
        (h.isTube.boundaryTorus.comp (Canon.torusMatrixMap 1 0 c d)).continuous).cast hy.symm
          hy.symm)
      (fun _ => rfl) (fun _ => rfl) (fun t => congrArg h.isTube.boundaryTorus ?_)
    rw [torusMatrixMap_one_zero_apply]
    simp only [torusParallelLoop, Path.coe_mk_mk, exp_zpow, one_zpow, one_mul, mul_one,
      Int.cast_one]
    ring_nf
  let e := MulEquiv.abelianizationCongr
    (FundamentalGroup.fundamentalGroupMulEquivOfPath δ)
  have hem : Abelianization.of (h'.isTube.meridian (1, 1)) =
      e (Abelianization.of (h.isTube.meridian (1, 1)) ^ d) := by
    have := congrArg Abelianization.of ((hδ _).trans (congrArg _ hm))
    rw [zpow_zero, one_mul] at this
    rw [← map_zpow Abelianization.of]
    exact this
  have hel : Abelianization.of (h'.isTube.parallel (1, 1)) =
      e (Abelianization.of (h.isTube.meridian (1, 1)) ^ c) := by
    have := congrArg Abelianization.of ((hδ _).trans (congrArg _ hl))
    rw [show Abelianization.of (h.isTube.meridian (1, 1)) ^ c =
      Abelianization.of (h.isTube.parallel (1, 1) ^ (1 : ℤ) * h.isTube.meridian (1, 1) ^ c) by
        rw [map_mul, map_zpow, map_zpow, hpar, one_zpow, one_mul]]
    exact this
  have hinj := h.isTube.zpow_abelianization_meridian_injective (1, 1)
  constructor
  · rw [hpar', eq_comm, EmbeddingLike.map_eq_one_iff] at hel
    exact hinj (hel.trans (zpow_zero _).symm)
  · have hgen : e (Abelianization.of (h.isTube.meridian (1, 1))) ∈
        Subgroup.zpowers (Abelianization.of (h'.isTube.meridian (1, 1))) := by
      rw [h'.isTube.zpowers_abelianization_meridian (1, 1)]
      exact Subgroup.mem_top _
    obtain ⟨k, hk⟩ := hgen
    change Abelianization.of (h'.isTube.meridian (1, 1)) ^ k = _ at hk
    rw [hem, ← map_zpow e, e.injective.eq_iff, ← zpow_mul] at hk
    exact Int.eq_one_or_neg_one_of_mul_eq_one (hinj (hk.trans (zpow_one _).symm))

/-- **Two tubes of one component in a complement.** If two positive tubes of `K` meet `C` only in
`K`, their cores run in the same direction and their parallels vanish in the homology of the knot
complement, then their boundary tori are homotopic in the complement of `C`. -/
theorem homotopic_boundaryTori {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hKC : K ⊆ C) (h : IsPositiveTube K ν) (h' : IsPositiveTube K ν')
    (hν : range ν ∩ C ⊆ K) (hν' : range ν' ∩ C ⊆ K) {T T' : C(Circle × Circle, ↥Cᶜ)}
    (hT : ∀ p, (T p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ν (torusInclusion p))
    (hT' : ∀ p, (T' p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ν' (torusInclusion p))
    (θ θ' : ℝ ≃o ℝ) (hθ : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi)
    (hθ' : ∀ t, θ' (t + 2 * Real.pi) = θ' t + 2 * Real.pi)
    (hcore : ∀ t, ν (Circle.exp (θ t), ⟨0, mem_closedBall_self zero_le_one⟩) =
      ν' (Circle.exp (θ' t), ⟨0, mem_closedBall_self zero_le_one⟩))
    (hpar : Abelianization.of (h.isTube.parallel (1, 1)) = 1)
    (hpar' : Abelianization.of (h'.isTube.parallel (1, 1)) = 1) :
    T.Homotopic T' := by
  obtain ⟨f, hf, hfν, hfo⟩ := h.exists_openTube
  obtain ⟨f', hf', hfν', hfo'⟩ := h'.exists_openTube
  have hzero : ∀ z, f (z, 0) = ν (z, ⟨0, mem_closedBall_self zero_le_one⟩) := fun z => by
    rw [(hfν z 0).2, smul_zero]
    exact Canon.solidTorusExtend_apply ν (z, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hzero' : ∀ z, f' (z, 0) = ν' (z, ⟨0, mem_closedBall_self zero_le_one⟩) := fun z => by
    rw [(hfν' z 0).2, smul_zero]
    exact Canon.solidTorusExtend_apply ν' (z, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hrange : Set.range (fun z => f' (z, 0)) = Set.range (fun z => f (z, 0)) := by
    simp only [hzero, hzero']
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := (⟨_, Circle.exp_arg z⟩ : ∃ t, Circle.exp t = z)
      exact ⟨Circle.exp (θ (θ'.symm t)), by
        change ν _ = ν' _
        rw [hcore, θ'.apply_symm_apply]⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ := (⟨_, Circle.exp_arg z⟩ : ∃ t, Circle.exp t = z)
      exact ⟨Circle.exp (θ' (θ.symm t)), by
        change ν' _ = ν _
        rw [← hcore, θ.apply_symm_apply]⟩
  obtain ⟨ε, hε, G, hfG, hG⟩ := Canon.exists_tubeTransition hf hf' hrange
  -- the transition on the torus
  let Φ := Canon.transitionTorusMap G hε.ne' hG
  have hΦT : (T.comp Φ).Homotopic T' := by
    obtain ⟨R, hR, hTR⟩ := h.homotopic_torus_openTube hν hT hfν one_pos
    obtain ⟨R', hR', hTR'⟩ := h'.homotopic_torus_openTube hν' hT' hfν' hε
    refine ((hTR.comp (ContinuousMap.Homotopic.refl Φ)).trans ?_).trans hTR'.symm
    let W : Circle × Circle → Circle × ℂ := fun p => G (p.1, ε • (p.2 : ℂ))
    have hW : ∀ p, (W p).2 ≠ 0 := fun p => by simp [W, hG, hε.ne', Circle.coe_ne_zero]
    have hWc : Continuous W := by fun_prop
    have hs : ∀ (t : I) p, 0 < t + (1 - (t : ℝ)) * ‖(W p).2‖⁻¹ := fun t p => by
      have := inv_pos.2 (norm_pos_iff.2 (hW p))
      rcases t.2.1.lt_or_eq with ht | ht
      · nlinarith [t.2.2]
      · rw [← ht]; linarith
    have hmem : ∀ x : I × Circle × Circle,
        f ((W x.2).1, ((x.1 : ℝ) + (1 - (x.1 : ℝ)) * ‖(W x.2).2‖⁻¹) • (W x.2).2) ∈ Cᶜ := by
      intro x
      rw [(hfν _ _).2]
      exact h.solidTorusExtend_notMem hν
        (smul_ne_zero (by positivity) (smul_ne_zero (hs x.1 x.2).ne' (hW x.2))) (hfν (W x.2).1 _).1.le
    refine ⟨⟨⟨fun x => ⟨_, hmem x⟩, ?_⟩, fun p => Subtype.ext ?_, fun p => Subtype.ext ?_⟩⟩
    · refine (hf.continuous.comp (Continuous.prodMk (by fun_prop) ?_)).subtype_mk _
      exact ((show Continuous fun x : I × (Circle × Circle) => (x.1 : ℝ) by fun_prop).add
        ((continuous_const.sub (by fun_prop)).mul ((hWc.comp continuous_snd).snd.norm.inv₀
          fun x => norm_ne_zero_iff.2 (hW x.2)))).smul (hWc.comp continuous_snd).snd
    · change f ((W p).1, (((0 : I) : ℝ) + (1 - ((0 : I) : ℝ)) * ‖(W p).2‖⁻¹) • (W p).2) =
        (R (Φ p)).1
      rw [hR, Set.Icc.coe_zero, zero_add, sub_zero, one_mul, one_smul,
        ← Canon.Manifold.CollaredDisc.coe_direction (hW p)]
      rfl
    · change f ((W p).1, (((1 : I) : ℝ) + (1 - ((1 : I) : ℝ)) * ‖(W p).2‖⁻¹) • (W p).2) = (R' p).1
      rw [hR', Set.Icc.coe_one, sub_self, zero_mul, add_zero, one_smul]
      exact hfG _ _ (by rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hε.le])
  -- degree along the core
  let k : C(Circle, Circle) := ⟨fun z => (G (z, 0)).1, by fun_prop⟩
  obtain ⟨η, a, hk⟩ := Canon.exists_eq_exp_mul_zpow k
  have ha : a = 1 := by
    have hkt : ∀ t, k (Circle.exp (θ' t)) = Circle.exp (θ t) := fun t => by
      have h1 := hfG (Circle.exp (θ' t)) 0 (by simp [hε.le])
      have h2 : G (Circle.exp (θ' t), 0) = ((G (Circle.exp (θ' t), 0)).1, 0) :=
        Prod.ext rfl ((hG _ 0).2 rfl)
      rw [hzero', ← hcore, ← hzero, h2] at h1
      exact congrArg Prod.fst (hf.injective h1)
    let D : ℝ → ℝ := fun t => η (Circle.exp (θ' t)) + a * θ' t - θ t
    have hD : Continuous D := by
      have := θ.continuous
      have := θ'.continuous
      fun_prop
    have hDexp : ∀ t, Circle.exp (D t) = 1 := fun t => by
      have h3 := hkt t
      rw [hk, ← Circle.exp_zsmul, ← Circle.exp_add, zsmul_eq_mul] at h3
      rw [Circle.exp_sub, h3, div_self']
    have hconst := Circle.isCoveringMap_exp.const_of_comp hD (fun s t => by
      rw [hDexp, hDexp]) (0 + 2 * Real.pi) 0
    have hper : D (0 + 2 * Real.pi) = D 0 + ((a : ℝ) - 1) * (2 * Real.pi) := by
      simp only [D, hθ, hθ', Circle.exp_add, Circle.exp_two_pi, mul_one]
      ring
    rw [hper] at hconst
    have : ((a : ℝ) - 1) * (2 * Real.pi) = 0 := by linarith
    rw [mul_eq_zero, sub_eq_zero] at this
    exact_mod_cast this.resolve_right Real.two_pi_pos.ne'
  subst ha
  obtain ⟨a', b, c, d, hM⟩ := Canon.exists_homotopic_torusMatrixMap Φ
  have hka : (k.comp ContinuousMap.fst).Homotopic (Canon.torusCharacter 1 0) :=
    ⟨⟨⟨fun x => Circle.exp ((1 - (x.1 : ℝ)) * η x.2.1) * x.2.1 ^ (1 : ℤ), by fun_prop⟩,
      fun p => by simp [hk], fun p => by simp [Canon.torusCharacter]⟩⟩
  obtain ⟨rfl, rfl⟩ := Canon.torusCharacter_inj
    ((((ContinuousMap.Homotopic.refl ContinuousMap.fst).comp hM).symm.trans
      (Canon.homotopic_fst_transitionTorusMap hε.ne' hG)).trans hka)
  have hMT : (T.comp (Canon.torusMatrixMap 1 0 c d)).Homotopic T' :=
    ((ContinuousMap.Homotopic.refl T).comp hM.symm).trans hΦT
  -- the exponents, read in the knot complement
  let j : C(↥Cᶜ, ↥Kᶜ) := ⟨fun y => ⟨y.1, fun hy => y.2 (hKC hy)⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hj : j.comp T = h.isTube.boundaryTorus := ContinuousMap.ext fun p => Subtype.ext (hT p)
  have hj' : j.comp T' = h'.isTube.boundaryTorus := ContinuousMap.ext fun p => Subtype.ext (hT' p)
  have hMK := (ContinuousMap.Homotopic.refl j).comp hMT
  rw [← ContinuousMap.comp_assoc, hj, hj'] at hMK
  obtain ⟨rfl, hd⟩ := h.exponents_of_homotopic h' hMK hpar hpar'
  obtain rfl : (1 : ℤ) = d := Canon.eq_of_orientation hf hf' hfo hfo' hε hfG hG hk (Or.inl rfl) hd
    ((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp hM)
  convert hMT using 2
  exact ContinuousMap.ext fun p => by simp [torusMatrixMap_one_zero_apply]

end IsPositiveTube

end Knot
