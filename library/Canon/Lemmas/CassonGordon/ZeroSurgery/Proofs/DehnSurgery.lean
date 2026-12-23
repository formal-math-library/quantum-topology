/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.CassonGordon.ZeroSurgeryExists
import Canon.Lemmas.CassonGordon.ZeroSurgery.Uniqueness
import Canon.Lemmas.Knot.ClaspCurve.Basic
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.OrientedSurgeryDual
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph

/-!
# The zero surgery along the lift of a knot is a Dehn surgery

For the cyclic cover `p : M → S³` branched along a knot `K`, the knot over `K` has a tube whose
parallel is null-homologous in the complement of that knot.  The Dehn surgery with coefficient zero
along any such tube is the zero surgery of `M` along the lift, and there is no other.

## Main results

* `Knot.Tube.isZeroFramed_iff_map_parallelCurve`: zero framing in the first singular homology.
* `Knot.IsSmoothCyclicBranchedCover.isZeroSurgeryOfLift`: Dehn surgeries are zero surgeries.
* `Knot.isZeroSurgeryOfLift_iff_isOrientedDehnSurgery`: zero surgeries are Dehn surgeries.
-/

open scoped Manifold ContDiff Topology
open Set Metric AlgebraicTopology SingularHomology CassonGordon

noncomputable section

namespace Knot

namespace Tube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Link (𝓡 3) M 1}

/-- A tube of a knot is zero-framed exactly when its parallel is null-homologous in the complement
of the knot. -/
theorem isZeroFramed_iff_map_parallelCurve (T : Tube L) {S : Set M} [PathConnectedSpace S]
    (hS : S = (range (L 0))ᶜ) (hrel : ∀ q, T.circleTubeMap q ∈ S ↔ q.2 ≠ 0) :
    T.IsZeroFramed ↔ integralH1.map (parallelCurve hrel) integralH1.circleGenerator = 0 := by
  have h1 : ∀ s : unitInterval, (FundamentalGroup.circleLoop (parallelCurve hrel) s : M) =
      T 0 (2 * Real.pi * s, 1) := fun s => by
    show T.circleTubeMap (Circle.exp (2 * Real.pi * s), ((1 : Circle) : ℂ)) = _
    rw [circleTubeMap_exp, Circle.coe_one]
  have h2 := Hurewicz.loopClass_eq_iff (coeffEquiv.{0} ℤ) (parallelCurve hrel 1)
    (FundamentalGroup.circleClass (parallelCurve hrel)) 1
  rw [IsZeroFramed, Fin.forall_fin_one, T.parallelHomology_eq_one_iff 0 hS _ h1,
    integralH1.map_circleGenerator]
  rw [ofMul_one, map_zero, MonoidHom.map_one] at h2
  exact h2.symm

end Tube

open IsZeroSurgeryOfLift

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M N : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {L : Link (𝓡 3) M 1} {T : Tube L}

namespace IsSmoothCyclicBranchedCover

/-- A knot that lifts the parametrisation of `K` is the whole preimage. -/
theorem carrier_eq_preimage (h : IsSmoothCyclicBranchedCover n K o p)
    (hL : ∀ s, p (L 0 s) = K 0 s) : L.carrier = p ⁻¹' K.carrier := by
  have hK : ∀ s, L 0 s ∈ p ⁻¹' K.carrier := fun s =>
    mem_preimage.2 (K.carrier_fin_one ▸ ⟨s, (hL s).symm⟩)
  rw [L.carrier_fin_one]
  refine Subset.antisymm (range_subset_iff.2 hK) fun x hx => ?_
  obtain ⟨s, hs⟩ : p x ∈ range (K 0) := K.carrier_fin_one ▸ hx
  exact ⟨s, h.injOn_preimage_carrier (hK s) hx ((hL s).trans hs)⟩

/-- A zero-framed tube of the lift, taken up to radius one. -/
theorem exists_isZeroFramedTube (h : IsSmoothCyclicBranchedCover n K o p)
    (hL : ∀ s, p (L 0 s) = K 0 s) (hT : T.PreservesOrientation o) (hz : T.IsZeroFramed) :
    ∃ ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞,
      IsZeroFramedTube K o p ν ∧ ∀ q, ν q = T.circleTubeMap q := by
  have := h.pathConnectedSpace_preimage_compl
  have hcarr := h.carrier_eq_preimage hL
  have hrel : ∀ q, T.circleTubeMap q ∈ (p ⁻¹' K.carrier)ᶜ ↔ q.2 ≠ 0 := fun q =>
    hcarr ▸ T.circleTubeMap_notMem_carrier_iff q
  -- the parallel at radius one half
  let γ : C(Circle, ↥((p ⁻¹' K.carrier)ᶜ)) :=
    ⟨fun u => ⟨T.circleTubeMap (u, (2 : ℂ)⁻¹), (hrel _).2 (by norm_num)⟩, by fun_prop⟩
  have h0 : integralH1.map γ integralH1.circleGenerator = 0 := by
    refine Eq.trans ?_ ((T.isZeroFramed_iff_map_parallelCurve
      (by rw [← hcarr, L.carrier_fin_one]) hrel).1 hz)
    refine DFunLike.congr_fun (integralH1.map_eq_of_homotopic ?_) _
    refine ⟨⟨⟨fun z => ⟨T.circleTubeMap (z.2, (((1 + z.1) / 2 : ℝ) : ℂ)),
      (hrel _).2 (Complex.ofReal_ne_zero.2 (by linarith [z.1.2.1]))⟩, by fun_prop⟩,
      fun u => Subtype.ext (by simp [γ]), fun u => Subtype.ext ?_⟩⟩
    show T.circleTubeMap _ = T.circleTubeMap (u, ((1 : Circle) : ℂ))
    simp
  rw [← integralH1.chainClass_circleSimplex] at h0
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ 1 _ (by
    rw [isCycle_succ_iff, ← singularChainLinearEquivFinsupp_symm_singularChainBoundary,
      singularChainBoundary_circleSimplex, map_zero]) h0
  refine ⟨IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (f := T.circleTubeMap)
    (U := univ ×ˢ ball (0 : ℂ) 1) (fun x => T.isLocalDiffeomorph_circleTubeMap x)
    T.isOpenEmbedding_circleTubeMap.injective.injOn (isOpen_univ.prod isOpen_ball),
    ⟨rfl, fun s => ?_, fun s => ?_, fun q _ hq => (hrel q).2 hq, γ,
      singularChainLinearEquivFinsupp ℤ _ 2 y, fun u => rfl, ?_⟩, fun q => rfl⟩
  · show p (T.circleTubeMap (Circle.exp s, 0)) = _
    rw [Tube.circleTubeMap_exp, T.core, hL]
  · show (Manifold.Orientation.euclidean 3).PreservesAt o (fun y : EuclideanSpace ℝ (Fin 3) =>
      T.circleTubeMap (Circle.exp (y 0), (y 1 : ℂ) + y 2 * Complex.I)) _
    rw [show (fun y : EuclideanSpace ℝ (Fin 3) =>
      T.circleTubeMap (Circle.exp (y 0), (y 1 : ℂ) + y 2 * Complex.I)) =
      T 0 ∘ IsZeroFramedTube.lineDiscCoord from funext fun y => T.circleTubeMap_exp _ _]
    exact (hT 0 _).comp (IsZeroFramedTube.preserves_lineDiscCoord _)
      ((T.contMDiff_self 0).mdifferentiableAt (by simp))
      IsZeroFramedTube.lineDiscCoord.differentiableAt.mdifferentiableAt
  · apply (singularChainLinearEquivFinsupp ℤ _ 1).symm.injective
    rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, LinearEquiv.symm_apply_apply]
    exact hy

/-- **Surgery along a zero-framed tube of the lift is the zero surgery.** -/
theorem isZeroSurgeryOfLift [T2Space M] (h : IsSmoothCyclicBranchedCover n K o p)
    (hL : ∀ s, p (L 0 s) = K 0 s) (hz : T.IsZeroFramed)
    (hN : Manifold3.IsOrientedDehnSurgery o T (fun _ => 0) (fun _ => 1) oN) :
    IsZeroSurgeryOfLift K o p oN := by
  have := h.1.compactSpace
  have hcarr := h.carrier_eq_preimage hL
  obtain ⟨φ, hN2, hT, g, r, s, he, hes, heo, hgs, hgo, hcov, hdet, hglue, -⟩ :=
    (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap o T _ _ oN).1 hN
  obtain ⟨ν, hν, hνT⟩ := h.exists_isZeroFramedTube hL hT hz
  have hgb := fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hgo i x)
  have := Manifold3.SurgeryData.compactSpace he.isEmbedding hgs hgb hcov hdet hglue
  obtain ⟨K', T', hT'⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hgs hgb hdet hglue
  have hr : r 0 = -1 := by linarith [hdet 0]
  have hn : 0 < n := (h.2.2.1 (L 0 0) (hcarr.subset (mem_iUnion.2 ⟨0, 0, rfl⟩))).1
  have : Nonempty M := ⟨L 0 0⟩
  have hU : (L.complement : Set M) = (p ⁻¹' K.carrier)ᶜ := congrArg compl hcarr
  -- the old part
  obtain ⟨oU, hoU, hoe⟩ := heo
  let ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) M N ∞ :=
    IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (f := φ) (U := (L.complement : Set M))
      (fun x => (Manifold.isLocalDiffeomorph_subtype_val L.complement ⟨x.1, x.2⟩).of_comp_right
        (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
          BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hes y)
          (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hoe ⟨x.1, x.2⟩))))
      (fun x hx y hy e => congrArg Subtype.val (he.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) e))
      L.complement.isOpen
  -- the new solid torus
  let ι : (ℂ × Circle) ≃ₘ^∞⟮𝓘(ℝ, ℂ).prod (𝓡 1), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) :=
    { toFun := fun q => (q.2⁻¹, q.1)
      invFun := fun q => (q.2, q.1⁻¹)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      contMDiff_toFun := contMDiff_snd.inv.prodMk contMDiff_fst
      contMDiff_invFun := contMDiff_snd.prodMk contMDiff_fst.inv }
  let S := T'.twist fun _ => -s 0
  let ν' : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) (ℂ × Circle) N ∞ :=
    IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (f := S.circleTubeMap ∘ ι)
      (U := ball (0 : ℂ) 1 ×ˢ univ) (fun x => IsLocalDiffeomorphAt.comp (𝓡 3) N
        (ι.isLocalDiffeomorph x) (S.isLocalDiffeomorph_circleTubeMap _))
      (S.isOpenEmbedding_circleTubeMap.injective.comp ι.injective).injOn
      (isOpen_ball.prod isOpen_univ)
  refine ⟨⟨n, hn, h⟩, ν, ψ, hν, hN2, inferInstance, hU, ν', rfl, ?_, fun x hx => ?_,
    fun u v t ht => ?_⟩
  · have hK' : ∀ i t, K' i t = g i (t, 0) := fun i t => by rw [← T'.core, hT']
    have hcore : (S.circleTubeMap ∘ ι) '' ({0} ×ˢ univ) = K'.carrier := by
      rw [K'.carrier_fin_one]
      ext x
      constructor
      · rintro ⟨⟨w, v⟩, ⟨rfl : w = 0, -⟩, rfl⟩
        obtain ⟨t, ht⟩ := Circle.exp_surjective v⁻¹
        exact ⟨t, by rw [← S.core, ← S.circleTubeMap_exp, ht]; rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨(0, (Circle.exp t)⁻¹), ⟨rfl, mem_univ _⟩, by
          rw [← S.core, ← S.circleTubeMap_exp]
          exact congrArg (fun u => S.circleTubeMap (u, 0)) (inv_inv (Circle.exp t))⟩
    show φ '' (L.complement : Set M) = ((S.circleTubeMap ∘ ι) '' ({0} ×ˢ univ))ᶜ
    rw [hcore, image_eq_range]
    exact Manifold3.SurgeryData.range_eq_complement he.isInducing (fun i => (hgs i).continuous)
      hcov hglue hK'
  · exact Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
      (w := (⟨x, hx⟩ : L.complement)) (hoU _) (hoe _)
      ((ψ.contMDiffOn_toFun.contMDiffAt (L.complement.isOpen.mem_nhds hx)).mdifferentiableAt
        (by simp)) ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  · obtain ⟨a, rfl⟩ := Circle.exp_surjective u
    obtain ⟨b, rfl⟩ := Circle.exp_surjective v
    have hsc : ∀ c : ℝ, t • (Circle.exp c : ℂ) =
        Complex.exp ((Real.log t : ℂ) + (c : ℂ) * Complex.I) := fun c => by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ht.1, Circle.coe_exp,
        Complex.real_smul]
    show φ (ν (Circle.exp a, t • (Circle.exp b : ℂ))) =
      S.circleTubeMap ((Circle.exp b)⁻¹, t • (Circle.exp a : ℂ))
    rw [hνT, ← Circle.exp_neg, Tube.circleTubeMap_exp, Tube.circleTubeMap_exp, hsc, hsc,
      Tube.twist_apply_exp, hT']
    refine hglue 0 ⟨_, T.mem_complement 0 a (Complex.exp_ne_zero _)⟩ (-b) (Real.log t) _ ?_
    simp [hr]

end IsSmoothCyclicBranchedCover

/-- A zero surgery comes with the inclusion of the complement of the lift and the meridian. -/
theorem IsZeroSurgeryOfLift.exists_isLiftMeridian (h : IsZeroSurgeryOfLift K o p oN) :
    ∃ (f : C(↥((p ⁻¹' K.carrier)ᶜ), N)) (μ : integralH1 N), IsLiftMeridian K o p oN f μ := by
  obtain ⟨hq, ν, ψ, hν, hψ⟩ := h
  have hmem : ∀ v : Circle, ((1, (2 : ℂ)⁻¹ * v) : Circle × ℂ) ∈ ν.source := fun v =>
    hν.1.symm.subset ⟨mem_univ _, by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe]
      norm_num⟩
  exact ⟨⟨fun x => ψ x, ψ.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
    fun x => hψ.2.2.1.symm.subset x.2⟩, _, hq, ν, ψ,
    ⟨fun v => ⟨ν (1, (2 : ℂ)⁻¹ * v), hν.2.2.2.1 _ (hmem v) (by simp)⟩,
      (ν.contMDiffOn_toFun.continuousOn.comp_continuous (by fun_prop) hmem).subtype_mk _⟩,
    hν, hψ, fun _ => rfl, fun _ => rfl, rfl⟩

/-- **The zero surgery along the lift of a knot is a Dehn surgery.**  For a cyclic branched cover
`p : M → S³` along `K`, an oriented manifold is the zero surgery of `M` along the lift of `K`
exactly when it is the Dehn surgery with coefficient zero along a zero-framed tube of the knot of
`M` that lies over `K`. -/
theorem isZeroSurgeryOfLift_iff_isOrientedDehnSurgery [T2Space M]
    (h : IsSmoothCyclicBranchedCover n K o p) :
    IsZeroSurgeryOfLift K o p oN ↔ ∃ (L : Link (𝓡 3) M 1) (T : Tube L),
      (∀ s, p (L 0 s) = K 0 s) ∧ T.IsZeroFramed ∧
        Manifold3.IsOrientedDehnSurgery o T (fun _ => 0) (fun _ => 1) oN := by
  refine ⟨fun hN => ?_, fun ⟨L, T, hL, hz, hN⟩ => h.isZeroSurgeryOfLift hL hz hN⟩
  have := h.pathConnectedSpace_preimage_compl
  obtain ⟨L, T, hrel, hL, hcarr, hT, hpar⟩ := h.exists_zeroFramedKnotTube
  have hz : T.IsZeroFramed := (T.isZeroFramed_iff_map_parallelCurve
    (by rw [← hcarr, L.carrier_fin_one]) hrel).2 hpar
  obtain ⟨oD, hD⟩ := Manifold3.exists_isOrientedDehnSurgery o T hT (p := fun _ => 0)
    (q := fun _ => 1) (r := fun _ => -1) (s := fun _ => 0) fun _ => by norm_num
  obtain ⟨f, μ, h1⟩ := (h.isZeroSurgeryOfLift hL hz hD).exists_isLiftMeridian
  obtain ⟨f', μ', h2⟩ := hN.exists_isLiftMeridian
  obtain ⟨H, hH, -⟩ := h.exists_diffeomorph_zeroSurgery h1 h2
  obtain ⟨φ, hφ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap o T _ _ oD).1 hD
  exact ⟨L, T, hL, hz, (hφ.comp_diffeomorph H hH).isOrientedDehnSurgery⟩

end Knot
