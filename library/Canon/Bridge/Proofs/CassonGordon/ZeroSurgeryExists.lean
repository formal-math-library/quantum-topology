/-
Existence of the zero surgery along the lift of a knot.
-/
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.CassonGordon.Uniqueness.GluedCopies
import Canon.Lemmas.CassonGordon.ZeroSurgery.LiftTube
import Canon.Lemmas.CassonGordon.ZeroSurgery.ParallelClass
import Canon.Lemmas.Knot.CharacterPair
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.OrientedSurgeryExists
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph

/-!
# Existence of the zero surgery along the lift of a knot

The lift of the knot has a tube, and a twist of it makes the parallel null in the complement, as
the parallel is a multiple of the meridian.  Regluing this tube with its two circles exchanged,
one of them reversed so that orientation is kept, gives the zero surgery.

## Main results

* `Knot.IsSmoothCyclicBranchedCover.exists_zeroFramedKnotTube`: the tube.
* `Knot.IsSmoothCyclicBranchedCover.exists_isLiftMeridian`: the surgery.
-/

open scoped Manifold ContDiff Topology
open Set Metric AlgebraicTopology SingularHomology CassonGordon

noncomputable section

namespace Knot

namespace Tube

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Link (𝓡 3) M 1}

/-- The parametrisation of a tube is a local diffeomorphism. -/
theorem isLocalDiffeomorph_self (T : Tube L) (i : Fin 1) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T i) := fun q => by
  have h : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T i) q :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => (T.contMDiff_self i).contMDiffAt)
      (T.mfderiv_self_bijective i q)
  rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h

/-- A tube on `S¹ × ℂ` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_circleTubeMap (T : Tube L) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T.circleTubeMap := by
  rintro ⟨u, w⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  refine IsLocalDiffeomorphAt.of_comp_right (p := Prod.map Circle.exp id) (x := (t, w))
    ((Manifold.isLocalDiffeomorph_circleExp.prodMap
      (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph) (t, w)) ?_
  rw [show ⇑T.circleTubeMap ∘ Prod.map Circle.exp id = T 0 from
    funext fun q => T.circleTubeMap_exp q.1 q.2]
  exact T.isLocalDiffeomorph_self 0 _

omit [IsManifold (𝓡 3) ∞ M] in
/-- The twist of a tube on `S¹ × ℂ`. -/
theorem circleTubeMap_twist (T : Tube L) (k : ℤ) (u : Circle) (w : ℂ) :
    (T.twist fun _ => k).circleTubeMap (u, w) =
      T.circleTubeMap (u, ((u ^ k : Circle) : ℂ) * w) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  rw [circleTubeMap_exp, twist_apply, ← Circle.exp_zsmul, circleTubeMap_exp]
  congr 3
  rw [Circle.coe_exp]
  congr 1
  push_cast [zsmul_eq_mul]
  ring

end Tube

namespace IsSmoothCyclicBranchedCover

open IsZeroSurgeryOfLift

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **A zero-framed tube of the lift.** -/
theorem exists_zeroFramedKnotTube (h : IsSmoothCyclicBranchedCover n K o p) :
    ∃ (L : Link (𝓡 3) M 1) (T : Tube L)
      (hrel : ∀ q, T.circleTubeMap q ∈ (p ⁻¹' K.carrier)ᶜ ↔ q.2 ≠ 0),
      (∀ s, p (L 0 s) = K 0 s) ∧ L.carrier = p ⁻¹' K.carrier ∧
      (∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).Preserves o (T i)) ∧
      integralH1.map (parallelCurve hrel) integralH1.circleGenerator = 0 := by
  have := h.1.compactSpace
  have := h.1.t2Space
  obtain ⟨L, hL, hcarr⟩ := h.exists_liftedKnot
  obtain ⟨T, hT⟩ := L.exists_tube_of_compactSpace o
  have hrel : ∀ (T : Tube L) (q), T.circleTubeMap q ∈ (p ⁻¹' K.carrier)ᶜ ↔ q.2 ≠ 0 := fun T q =>
    hcarr ▸ T.circleTubeMap_notMem_carrier_iff q
  obtain ⟨k, hk⟩ := h.exists_parallel_eq_zsmul_meridian T.isOpenEmbedding_circleTubeMap (hrel T)
    fun x hx => T.carrier_subset_range_circleTubeMap (hcarr.symm ▸ not_not.1 hx)
  refine ⟨L, T.twist fun _ => -k, hrel _, hL, hcarr, fun i => Tube.twist_preserves _ (hT i), ?_⟩
  let diag : C(Circle, Circle × Circle) :=
    ⟨fun u => (u, u ^ (-k)), continuous_id.prodMk (Circle.zpowMap (-k)).continuous⟩
  have hcurve : parallelCurve (hrel (T.twist fun _ => -k)) =
      (punctureMap (hrel T)).comp (torusIn.comp diag) := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    show (T.twist fun _ => -k).circleTubeMap (u, ((1 : Circle) : ℂ)) = _
    rw [Tube.circleTubeMap_twist, Circle.coe_one, mul_one]
    rfl
  have hfst : (FundamentalGroup.sliceLeft (1 : Circle)).comp
      ((ContinuousMap.fst : C(Circle × Circle, Circle)).comp diag) =
        FundamentalGroup.sliceLeft (1 : Circle) := rfl
  have hsnd : (ContinuousMap.snd : C(Circle × Circle, Circle)).comp diag = Circle.zpowMap (-k) :=
    ContinuousMap.ext fun _ => rfl
  rw [hcurve, integralH1.map_comp_apply, integralH1.map_comp_apply,
    ← integralH1.map_fst_add_map_snd (integralH1.map diag integralH1.circleGenerator)]
  simp only [← integralH1.map_comp_apply, ContinuousMap.comp_assoc, hfst, hsnd]
  rw [integralH1.map_comp_apply (FundamentalGroup.sliceRight (1 : Circle)) (Circle.zpowMap (-k)),
    integralH1.map_zpowMap_circleGenerator,
    map_zsmul, map_add, map_zsmul, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply]
  change integralH1.map (parallelCurve (hrel T)) integralH1.circleGenerator +
    (-k) • integralH1.map (meridianCurve (hrel T)) integralH1.circleGenerator = 0
  rw [hk, ← add_zsmul, add_neg_cancel, zero_zsmul]

/-- **Every smooth cyclic branched cover has a zero surgery along the lift of the knot.** -/
theorem exists_isLiftMeridian (h : IsSmoothCyclicBranchedCover n K o p) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N)
      (f : C(↥((p ⁻¹' K.carrier)ᶜ), N))
      (μ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)),
      IsLiftMeridian K o p oN f μ := by
  have := h.1.compactSpace
  have := h.1.t2Space
  obtain ⟨L, T, hrel, hL, hcarr, hT, hpar⟩ := h.exists_zeroFramedKnotTube
  have hdet : ∀ i : Fin 1, (0 : Fin 1 → ℤ) i * (0 : Fin 1 → ℤ) i -
      (1 : Fin 1 → ℤ) i * (-1 : Fin 1 → ℤ) i = 1 := fun i => by simp
  set D := Manifold3.surgeryRegluing T 0 1 (-1) 0 hdet
  have hD := Manifold3.isSmooth_surgeryRegluing T 0 1 (-1) 0 hdet
  have hU : (D.U : Set M) = (p ⁻¹' K.carrier)ᶜ := congrArg compl hcarr
  have : Nonempty M := ⟨L 0 0⟩
  -- the tube
  have hmemS : ∀ q, q ∈ (univ : Set Circle) ×ˢ ball (0 : ℂ) 1 → q.2 ≠ 0 →
      p (T.circleTubeMap q) ∉ K.carrier := fun q _ hq => (hrel q).2 hq
  let ν : PartialDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (Circle × ℂ) M ∞ :=
    IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn
      (f := T.circleTubeMap) (U := (univ : Set Circle) ×ˢ ball (0 : ℂ) 1)
      (fun x => T.isLocalDiffeomorph_circleTubeMap x)
      T.isOpenEmbedding_circleTubeMap.injective.injOn
      (isOpen_univ.prod isOpen_ball)
  -- the old part
  have hval : ∀ a : D.U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ D.inU a := fun a =>
    (isLocalDiffeomorphAt_comp_inl_iff).2
      (Manifold.Regluing.isLocalDiffeomorph_proj hD (Sum.inl a))
  let ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) M D.Space ∞ :=
    IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn
      (f := fun x => (⟨x⟩ : D.Space)) (U := (D.U : Set M))
      (fun x => (Manifold.isLocalDiffeomorph_subtype_val D.U ⟨x.1, x.2⟩).of_comp_right
        (hval ⟨x.1, x.2⟩))
      (fun _ _ _ _ e => congrArg Manifold.Regluing.Space.val e) D.U.isOpen
  -- the new solid torus
  have hZ : ∀ q : ℂ × Circle, T.circleTubeMap (q.2⁻¹, q.1) ∈ D.Z := fun q => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective q.2⁻¹
    exact (Manifold3.mem_tubeOpens T).2 ⟨0, (t, q.1), by rw [← ht, Tube.circleTubeMap_exp]⟩
  let g : ℂ × Circle → D.Space := fun q => D.inZ ⟨_, hZ q⟩
  have hgc : Continuous g := D.continuous_inZ.comp
    ((T.circleTubeMap.continuous.comp (continuous_snd.inv.prodMk continuous_fst)).subtype_mk hZ)
  have hg : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) ∞ g := by
    rintro ⟨w, v⟩
    obtain ⟨b, rfl⟩ := Circle.exp_surjective v
    refine IsLocalDiffeomorphAt.of_comp_right (p := Prod.map id Circle.exp) (x := (w, b))
      (((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph.prodMap
        Manifold.isLocalDiffeomorph_circleExp) (w, b)) ?_
    let e : (ℂ × ℝ) ≃L[ℝ] ℝ × ℂ := (ContinuousLinearEquiv.prodComm ℝ ℂ ℝ).trans
      ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ))
    let j : ℂ × ℝ → D.Z := fun x => ⟨T 0 (-x.2, x.1), (Manifold3.mem_tubeOpens T).2 ⟨0, _, rfl⟩⟩
    have hcomp : g ∘ Prod.map id Circle.exp = D.inZ ∘ j := funext fun x => by
      refine congrArg D.inZ (Subtype.ext ?_)
      show T.circleTubeMap ((Circle.exp x.2)⁻¹, x.1) = T 0 (-x.2, x.1)
      rw [← Circle.exp_neg, Tube.circleTubeMap_exp]
    have he : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ e (w, b) := by
      rw [← modelWithCornersSelf_prod, ← modelWithCornersSelf_prod, chartedSpaceSelf_prod,
        chartedSpaceSelf_prod]
      exact e.toDiffeomorph.isLocalDiffeomorph _
    have hj : IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j (w, b) := by
      have hjc : ContinuousAt j (w, b) :=
        (((T.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _).continuousAt
      exact IsLocalDiffeomorphAt.of_comp_left hjc
        (Manifold.isLocalDiffeomorph_subtype_val D.Z (j (w, b)))
        (IsLocalDiffeomorphAt.comp (𝓡 3) M he
          (T.isLocalDiffeomorph_self 0 _))
    rw [hcomp]
    exact IsLocalDiffeomorphAt.comp (𝓡 3) D.Space hj ((isLocalDiffeomorphAt_comp_inr_iff).2
      (Manifold.Regluing.isLocalDiffeomorph_proj hD (Sum.inr (j (w, b)))))
  have hgi : Function.Injective g := fun q q' e => by
    have e' := T.isOpenEmbedding_circleTubeMap.injective (congrArg Subtype.val (D.inZ_injective e))
    exact Prod.ext (congrArg Prod.snd e') (inv_injective (congrArg Prod.fst e'))
  let ν' : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) (ℂ × Circle) D.Space ∞ :=
    IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn
      (f := g) (U := ball (0 : ℂ) 1 ×ˢ (univ : Set Circle)) (fun x => hg x) hgi.injOn
      (isOpen_ball.prod isOpen_univ)
  -- orientations
  have hD1 : D.IsSmooth (𝓡 3) 1 :=
    ⟨fun y hU hZ => (hD.1 y hU hZ).of_le (by simp), fun y hU hZ => (hD.2 y hU hZ).of_le (by simp)⟩
  have hσ : ∀ y, y ∈ D.U → y ∈ D.Z → o.PreservesAt o D.σ y := fun y hy1 hy2 => by
    obtain ⟨i, x, rfl⟩ := (Manifold3.mem_complement_and_mem_tubeOpens_iff T).1 ⟨hy1, hy2⟩
    exact Manifold3.preservesAt_surgeryMap T hT (fun _ => by simp) i x
  obtain ⟨oN, hoU, -⟩ := Manifold.Regluing.exists_orientation hD1 o hσ
  -- the inclusion, the longitude and the meridian
  let f : C(↥((p ⁻¹' K.carrier)ᶜ), D.Space) :=
    ⟨fun x => ψ x, ψ.contMDiffOn_toFun.continuousOn.comp_continuous continuous_subtype_val
      fun x => hU.symm.subset x.2⟩
  have h2 : ‖(2 : ℂ)⁻¹‖ < 1 := by norm_num
  let γl : C(Circle, ↥((p ⁻¹' K.carrier)ᶜ)) :=
    ⟨fun u => ⟨T.circleTubeMap (u, (2 : ℂ)⁻¹), (hrel _).2 (by norm_num)⟩, by fun_prop⟩
  let γm : C(Circle, ↥((p ⁻¹' K.carrier)ᶜ)) :=
    ⟨fun v => ⟨T.circleTubeMap (1, (2 : ℂ)⁻¹ * v),
      (hrel _).2 (mul_ne_zero (by norm_num) (Circle.coe_ne_zero v))⟩, by fun_prop⟩
  obtain ⟨c, hc⟩ : ∃ c, singularChainBoundary ↥((p ⁻¹' K.carrier)ᶜ) 2 c =
      Finsupp.single (circleSimplex γl) 1 := by
    have h0 : integralH1.map γl integralH1.circleGenerator = 0 := by
      refine Eq.trans ?_ hpar
      refine DFunLike.congr_fun (integralH1.map_eq_of_homotopic ?_) _
      refine ⟨⟨⟨fun z => ⟨T.circleTubeMap (z.2, (((1 - (z.1 : ℝ)) * 2⁻¹ + z.1 : ℝ) : ℂ)),
        (hrel _).2 (Complex.ofReal_ne_zero.2 ?_)⟩, by fun_prop⟩, fun u => ?_, fun u => ?_⟩⟩
      · have := z.1.2.1
        have := z.1.2.2
        nlinarith
      · exact Subtype.ext (by simp [γl])
      · refine Subtype.ext ?_
        show T.circleTubeMap _ = T.circleTubeMap (u, ((1 : Circle) : ℂ))
        simp
    rw [← integralH1.chainClass_circleSimplex] at h0
    have hcyc : IsCycle ℤ (singularChainComplexB ℤ _) 1
        ((singularChainLinearEquivFinsupp ℤ _ 1).symm (Finsupp.single (circleSimplex γl) 1)) := by
      rw [isCycle_succ_iff, ← singularChainLinearEquivFinsupp_symm_singularChainBoundary,
        singularChainBoundary_circleSimplex, map_zero]
    obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ 1 _ hcyc h0
    refine ⟨singularChainLinearEquivFinsupp ℤ _ 2 y, ?_⟩
    apply (singularChainLinearEquivFinsupp ℤ _ 1).symm.injective
    rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, LinearEquiv.symm_apply_apply]
    exact hy
  have hn : 0 < n := (h.2.2.1 (T.circleTubeMap (Circle.exp 0, 0)) (mem_iUnion.2 ⟨0, 0, by
    rw [Tube.circleTubeMap_exp, T.core, hL]⟩)).1
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, oN, f, _, ⟨n, hn, h⟩, ν, ψ, γm,
    ⟨rfl, fun s => ?_, fun s => ?_, hmemS, γl, c, fun u => rfl, hc⟩,
    ⟨inferInstance, inferInstance, hU, ν', rfl, ?_, fun x hx => ?_, fun u v s hs => ?_⟩,
    fun x => rfl, fun v => rfl, rfl⟩
  · show p (T.circleTubeMap (Circle.exp s, 0)) = _
    rw [Tube.circleTubeMap_exp, T.core, hL]
  · have hfun : (fun y : EuclideanSpace ℝ (Fin 3) =>
        T.circleTubeMap (Circle.exp (y 0), (y 1 : ℂ) + y 2 * Complex.I)) =
        T 0 ∘ IsZeroFramedTube.lineDiscCoord :=
      funext fun y => T.circleTubeMap_exp _ _
    show (Manifold.Orientation.euclidean 3).PreservesAt o (fun y : EuclideanSpace ℝ (Fin 3) =>
      T.circleTubeMap (Circle.exp (y 0), (y 1 : ℂ) + y 2 * Complex.I)) _
    rw [hfun]
    exact Manifold.Orientation.PreservesAt.comp (hT 0 _)
      (IsZeroFramedTube.preserves_lineDiscCoord _)
      ((T.contMDiff_self 0).mdifferentiableAt (by simp))
      IsZeroFramedTube.lineDiscCoord.differentiableAt.mdifferentiableAt
  · -- the old part is the complement of the new core
    show (fun x => (⟨x⟩ : D.Space)) '' (D.U : Set M) = (g '' ({0} ×ˢ univ))ᶜ
    have hcore : ∀ v : Circle, g (0, v) = ⟨T.circleTubeMap (v⁻¹, 0)⟩ := fun v =>
      congrArg Manifold.Regluing.Space.mk (D.σ_of_notMem _ fun hh =>
        (T.circleTubeMap_notMem_carrier_iff _).1 (show _ ∈ L.carrierᶜ from hh.1) rfl)
    ext ⟨x⟩
    constructor
    · rintro ⟨x', hx', e⟩ ⟨⟨w, v⟩, ⟨rfl : w = 0, -⟩, e'⟩
      obtain rfl : x' = x := congrArg Manifold.Regluing.Space.val e
      rw [hcore] at e'
      obtain rfl : T.circleTubeMap (v⁻¹, 0) = x' := congrArg Manifold.Regluing.Space.val e'
      exact (T.circleTubeMap_notMem_carrier_iff _).1 hx' rfl
    · intro hx
      refine ⟨x, fun hxc => hx ?_, rfl⟩
      obtain ⟨⟨u, w⟩, rfl⟩ := T.carrier_subset_range_circleTubeMap hxc
      have hw : w = 0 := not_not.1 fun hw => (T.circleTubeMap_notMem_carrier_iff (u, w)).2 hw hxc
      exact ⟨(0, u⁻¹), ⟨rfl, mem_univ _⟩, by rw [hcore, inv_inv, hw]⟩
  · have hx' : x ∈ D.U := hx
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val) (w := ⟨x, hx'⟩)
      (o.restrictOpens_preserves D.U _) (hoU ⟨x, hx'⟩)
      ((ψ.contMDiffOn_toFun.contMDiffAt (D.U.isOpen.mem_nhds hx')).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  · -- the regluing rule
    obtain ⟨a, rfl⟩ := Circle.exp_surjective u
    obtain ⟨b, rfl⟩ := Circle.exp_surjective v
    refine congrArg Manifold.Regluing.Space.mk ?_
    have hsc : ∀ a : ℝ, s • (Circle.exp a : ℂ) =
        Complex.exp ((Real.log s : ℂ) + (a : ℂ) * Complex.I) := fun a => by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hs.1, Circle.coe_exp,
        Complex.real_smul]
    show T.circleTubeMap (Circle.exp a, s • (Circle.exp b : ℂ)) =
      Manifold3.surgeryMap T 0 1 (-1) 0 (T.circleTubeMap ((Circle.exp b)⁻¹, s • (Circle.exp a : ℂ)))
    rw [← Circle.exp_neg, Tube.circleTubeMap_exp, Tube.circleTubeMap_exp, hsc, hsc]
    refine Eq.trans ?_ (Manifold3.surgeryMap_apply T 0 1 (-1) 0 0
      (-b, (Real.log s : ℂ) + (a : ℂ) * Complex.I)).symm
    rw [Manifold3.expCoord_angleChange]
    simp

end IsSmoothCyclicBranchedCover

end Knot
