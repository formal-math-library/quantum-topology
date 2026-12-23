/-
A meridian added in the two parts of the library.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Bridge.Proofs.Skein.SameImage
import Canon.Bridge.Proofs.Skein.TrivialUnion
import Canon.Bridge.Proofs.Skein.Union
import Canon.Lemmas.Skein.MeridianBand
import Canon.Other.Proofs.Lemmas.Skein.MeridianExtension

/-!
# Adding a meridian in the two parts of the library

Let a diffeomorphism `g` of the sphere carry a knot `K` onto the image of a knot `K'` of the other
part of the library.  A framed link in the complement of `K'` has a meridian extension whose thickening is the
thickening of the link together with the image of a band around the meridian circle of a tube of
`K`.  The framing of the extension is radial and that of the band longitudinal; both are
transversal to the meridian circle, so their thickenings agree.

## Main results

* `Knot.Tube.exists_smul_disc`: the discs of a tube may be scaled.
* `Skein.OtherBridge.exists_meridianExtension_linkClass`
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A tube with its discs scaled by a factor that is not zero is a tube. -/
theorem exists_smul_disc (T : Tube L) {r : ℝ} (hr : r ≠ 0) :
    ∃ T' : Tube L, ∀ i p, T' i p = T i (p.1, r • p.2) := by
  let A : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, r • p.2)
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ A :=
    contMDiff_fst.prodMk ((contDiff_id.const_smul r).contMDiff.comp contMDiff_snd)
  refine ⟨{ toFun := fun i p => T i (A p)
            contMDiff' := fun i => (T.contMDiff i).comp hA
            periodic' := fun i t w => T.periodic i t _
            mfderiv_injective' := fun i p => ?_
            injective' := fun i j s t w w' h => ?_
            core' := fun i t => by simp only [A, smul_zero, T.core] }, fun i p => rfl⟩
  · have h : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) A p
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((r • ContinuousLinearMap.id ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) :=
      (hasMFDerivAt_fst p).prodMk
        (((hasFDerivAt_id p.2).const_smul r).hasMFDerivAt.comp p (hasMFDerivAt_snd p))
    rw [show (fun p => T i (A p)) = T i ∘ A from rfl,
      mfderiv_comp p ((T.contMDiff i).mdifferentiableAt (by simp))
        (hA.mdifferentiableAt (by simp)), h.mfderiv]
    refine (T.mfderiv_injective i _).comp fun v w hvw => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hvw
    exact Prod.ext h1 (smul_right_injective ℂ hr h2)
  · obtain ⟨h1, h2, h3⟩ := T.injective h
    exact ⟨h1, smul_right_injective ℂ hr h2, h3⟩

end Knot.Tube

namespace Skein.OtherBridge

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {K' : Canon.Knot}

/-- The circle form of a tube of `K`, carried by `g`, is a smooth tube of the image knot. -/
theorem isSmoothTube_comp_circleTube
    (g : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hg : g '' K.carrier = K'.1.sphereImage) (T : Knot.Tube K) :
    K'.IsSmoothTube (g ∘ T.circleTube 0) := by
  have hl := T.isLocalDiffeomorph_circleTube 0
  refine ⟨g.toHomeomorph.isOpenEmbedding.comp (T.isOpenEmbedding_circleTube 0),
    g.contMDiff.comp hl.contMDiff, fun p => ?_, ?_⟩
  · rw [mfderiv_comp p (g.mdifferentiable (by simp) _) (hl.contMDiff.mdifferentiableAt (by simp))]
    exact ((g.mfderivToContinuousLinearEquiv (by simp) (T.circleTube 0 p)).injective).comp
      ((hl p).mfderivToContinuousLinearEquiv (by simp)).injective
  · rw [show (fun z : Circle => (g ∘ T.circleTube 0) (z, 0)) =
      g ∘ fun z => T.circleTube 0 (z, 0) from rfl, range_comp, T.range_circleTube_core, ← hg]
    refine congrArg _ (Subset.antisymm (subset_iUnion (fun i => range (K i)) 0) ?_)
    exact iUnion_subset fun i => by rw [Subsingleton.elim i 0]

/-- The disc map that squeezes the plane into the unit disc. -/
theorem univBall_zero_one_apply (v : ℂ) :
    OpenPartialHomeomorph.univBall (0 : ℂ) 1 v = (√(1 + ‖v‖ ^ 2))⁻¹ • v := by
  rw [OpenPartialHomeomorph.univBall, dif_pos one_pos]
  simp [OpenPartialHomeomorph.trans', OpenPartialHomeomorph.univUnitBall_apply,
    OpenPartialHomeomorph.unitBallBall_apply, PartialEquiv.trans']

/-- The derivative of the squeezing map at a vector, along that vector, is a multiple of it. -/
theorem exists_fderiv_univBall_apply_self (v : ℂ) :
    ∃ α : ℝ, fderiv ℝ (OpenPartialHomeomorph.univBall (0 : ℂ) 1) v v = α • v := by
  set b := OpenPartialHomeomorph.univBall (0 : ℂ) 1
  have hb : ContDiff ℝ ∞ b := OpenPartialHomeomorph.contDiff_univBall
  let φ : ℝ → ℝ := fun r => (√(1 + ‖r • v‖ ^ 2))⁻¹ * r
  have hline : HasDerivAt (fun r : ℝ => r • v) v 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
  have hφ : DifferentiableAt ℝ φ 1 := by
    have h0 : DifferentiableAt ℝ (fun r : ℝ => 1 + ‖r • v‖ ^ 2) 1 :=
      (differentiableAt_const _).add (hline.differentiableAt.norm_sq ℝ)
    exact ((h0.sqrt (by positivity)).inv (by positivity)).mul differentiableAt_id
  refine ⟨deriv φ 1, ?_⟩
  have e : (fun r : ℝ => b (r • v)) = fun r => φ r • v := funext fun r => by
    rw [univBall_zero_one_apply, smul_smul]
  have h1 : HasDerivAt (fun r : ℝ => b (r • v)) (fderiv ℝ b v v) 1 := by
    have := (hb.differentiable (by simp) ((1 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 1 hline
    simpa [Function.comp_def] using this
  exact h1.unique (e ▸ hφ.hasDerivAt.smul_const v)

/-- The inclusion of an open subset does not change the differential of a map into it. -/
theorem mfderiv_comp_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] (U : TopologicalSpace.Opens
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) {f : N → U} {x : N}
    (hf : MDifferentiableAt J (𝓡 3) f x) (v : TangentSpace J x) :
    (mfderiv J (𝓡 3) (fun y => (f y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) x v :
        EuclideanSpace ℝ (Fin 3)) =
      mfderiv J (𝓡 3) f x v := by
  rw [show (fun y => (f y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) = Subtype.val ∘ f from
      rfl,
    mfderiv_comp x ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) hf,
    Manifold.mfderiv_opens_subtype_val]
  rfl

/-- **A meridian extension and a meridian band.**  Every link of the complement of `K'` has a
meridian extension whose thickening is a thickening of the link with the image of the band around
the meridian circle of a tube of `K` outside whose closed tube the link lies. -/
theorem exists_meridianExtension_linkClass
    (g : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hg : g '' K.carrier = K'.1.sphereImage) (L : Canon.FramedLink (𝓡 3) K'.sphereComplement) :
    ∃ (U : Canon.FramedLink (𝓡 3) K'.sphereComplement) (T : Knot.Tube K) (δ : ℝ)
      (L₁ L₂ : FramedLink (𝓡 3) K'.sphereComplement),
      K'.IsMeridianExtension L U ∧ 0 < δ ∧ δ < Real.pi ∧
      linkClass L = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) K'.sphereComplement) L₁ ∧
      linkClass U = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) K'.sphereComplement) L₂ ∧
      Disjoint (g.symm '' (Subtype.val '' (L₁ : Set K'.sphereComplement))) T.closedTube ∧
      g.symm '' (Subtype.val '' (L₂ : Set K'.sphereComplement)) =
        g.symm '' (Subtype.val '' (L₁ : Set K'.sphereComplement)) ∪
          T 0 '' (Icc (-δ) δ ×ˢ sphere (0 : ℂ) 1) := by
  classical
  -- a tube of `K` that misses the link
  have hScl : IsClosed (g.symm '' (Subtype.val '' L.image)) := by
    refine ((IsCompact.image ?_ continuous_subtype_val).image g.symm.continuous).isClosed
    rw [L.image_eq_iUnion]
    exact isCompact_iUnion fun i =>
      Function.Periodic.compact_of_continuous (L.periodic_curve i) one_ne_zero
        (L.contMDiff_curve i).continuous
  obtain ⟨T, hT⟩ := Knot.Tube.exists_closedTube_subset_sphere K hScl.isOpen_compl (by
    rintro x hx ⟨-, ⟨y, -, rfl⟩, rfl⟩
    refine y.2 (hg ▸ ⟨_, hx, ?_⟩)
    exact g.apply_symm_apply _)
  set σ := OpenPartialHomeomorph.univBall (0 : ℂ) 1 with hσ
  have hσlt : ∀ v, ‖σ v‖ < 1 := fun v => by
    have h := σ.map_source (by rw [hσ, OpenPartialHomeomorph.univBall_source]; trivial :
      v ∈ σ.source)
    rw [hσ, OpenPartialHomeomorph.univBall_target (0 : ℂ) one_pos, mem_ball_zero_iff] at h
    exact h
  set f : Circle × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun (p : Circle × ℂ) => g
      (T.circleTube 0 (p.1, σ p.2)) with hfdef
  have hf : K'.IsSmoothTube f := (isSmoothTube_comp_circleTube g hg T).squash one_pos
  have hmem : ∀ p : Circle × ℂ, T.circleTube 0 (p.1, σ p.2) ∈ T.closedTube := fun p =>
    mem_iUnion.2 ⟨0, (Complex.arg (p.1 : ℂ), σ p.2),
      ⟨mem_univ _, mem_closedBall_zero_iff.2 (hσlt _).le⟩, rfl⟩
  have hdisj : Disjoint (Subtype.val '' L.image) (range f) := by
    refine disjoint_left.2 fun x hx ⟨p, hp⟩ => hT (hmem p) ⟨x, hx, ?_⟩
    rw [← hp, hfdef]
    exact g.symm_apply_apply _
  have hd : Disjoint L.image hf.meridianLink.image := by
    refine disjoint_left.2 fun x hx hxμ => ?_
    rw [hf.meridianLink.image_eq_iUnion, mem_iUnion] at hxμ
    obtain ⟨i, t, rfl⟩ := hxμ
    refine hdisj.notMem_of_mem_left ⟨_, hx, rfl⟩ ?_
    rw [show hf.meridianLink.curve i t = _ from hf.curve_meridianLink i t]
    exact ⟨_, rfl⟩
  set U := L.union hf.meridianLink hd with hU
  have hext : K'.IsMeridianExtension L U :=
    ⟨f, hf, hdisj, hf.meridianLink, L.isDisjointUnion_union _ hd, hf.image_support_meridianLink⟩
  -- the tube through the meridian of `f`
  set c₀ : ℝ := (√(1 + (1 / 2) ^ 2))⁻¹ with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  obtain ⟨T', hT'⟩ := T.exists_smul_disc (r := c₀ / 2) (by positivity)
  have hc₀le : c₀ ≤ 1 := by
    rw [hc₀]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
  have hsub : T'.closedTube ⊆ T.closedTube := by
    refine iUnion_subset fun i => ?_
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    refine mem_iUnion.2 ⟨i, (t, (c₀ / 2) • w), ⟨mem_univ _, ?_⟩, (hT' i (t, w)).symm⟩
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [norm_nonneg w]
  have hσhalf : ∀ e : ℂ, ‖e‖ = 1 → σ ((1 / 2 : ℂ) * e) = (c₀ / 2) • e := fun e he => by
    rw [hσ, univBall_zero_one_apply, norm_mul, he, hc₀, Complex.real_smul, Complex.real_smul]
    norm_num
    ring
  -- the band around its meridian, in the complement of `K'`
  have hgU : ∀ x ∉ K.carrier, g x ∈ K'.sphereComplement := fun x hx (h : g x ∈ K'.1.sphereImage) => by
    obtain ⟨y, hy, e⟩ := hg.ge h
    exact hx (g.injective e ▸ hy)
  let cb : Fin 1 → ℝ × ℝ → K'.sphereComplement := fun _ p =>
    ⟨g (meridianBand T' 0 1 p), hgU _ (meridianBand_notMem_carrier T' 0 1 p)⟩
  have hπ : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  have hcb : IsBandFamily (𝓡 3) cb := IsBandFamily.of_subtype_val
    ((isBandFamily_meridianBand T' 0 one_pos hπ).comp_of_injOn g.contMDiff g.injective.injOn
      (fun x _ => (g.mfderivToContinuousLinearEquiv (by simp) x).injective)
      fun _ _ => BoundarylessManifold.isInteriorPoint)
  have hcbmem : ∀ i p, g.symm (cb i p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      meridianBand T' 0 1 p := fun i p =>
    g.symm_apply_apply _
  have hcbcore : ∀ i s, meridianBand T' 0 1 (s, 0) ∈ T.closedTube := fun (i : Fin 1) s =>
    hsub (bandSet_meridianBand_subset_closedTube T' 0 one_pos ⟨i, s, 0, by simp, rfl⟩)
  -- a germ along the link, and the germ of the union
  obtain ⟨bL, hbL⟩ := exists_isGermOf (L := L) fun _ _ => BoundarylessManifold.isInteriorPoint
  have hne : ∀ i j s s', bL i (s, 0) ≠ cb j (s', 0) := fun i j s s' he => by
    refine hT (hcbcore j s') ⟨_, ⟨_, L.proj_band_mem_image i s, rfl⟩, ?_⟩
    rw [show (L.band i s).proj = bL i (s, 0) from (hbL.core i s).symm, he]
    exact hcbmem j _
  have hg₀ := isBandGerm_append hbL.1 hcb.isBandGerm hne
  -- the class of the extension
  have hUclass : linkClass U = germClass (I := 𝓡 3) (Fin.append bL cb) := by
    refine linkClass_eq_germClass_of_image (fun _ _ => BoundarylessManifold.isInteriorPoint) hg₀
      ?_ fun i => ⟨1, Or.inl rfl, ?_⟩
    · -- the cores
      have hμ : hf.meridianLink.image = {x | ∃ s, cb 0 (s, 0) = x} := by
        ext x
        have key : ∀ s, (cb 0 (s, 0) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = f
            (1, (1 / 2 : ℂ) * CircleBand.curve s) := fun s => by
          show g (T' 0 (1 * 0, CircleBand.curve s)) = g (T.circleTube 0 (1, σ _))
          rw [← Circle.exp_zero, T.circleTube_exp, hT', hσhalf _ (CircleBand.norm_curve s),
            mul_zero]
        rw [hf.meridianLink.image_eq_iUnion, mem_iUnion, mem_ofPred_eq]
        have hcur : ∀ i t, hf.meridianLink.curve i t = cb 0 (t, 0) := fun i t => by
          rw [show hf.meridianLink.curve i t = _ from hf.curve_meridianLink i t]
          refine Subtype.ext ((key t).trans ?_).symm
          simp [Canon.Knot.IsSmoothTube.meridianCurve,
            CircleBand.curve, Circle.coe_exp]
        exact ⟨fun ⟨i, t, ht⟩ => ⟨t, (hcur i t).symm.trans ht⟩,
          fun ⟨t, ht⟩ => ⟨(0 : Fin 1), t, (hcur _ t).trans ht⟩⟩
      rw [hU, Canon.FramedLink.image_union, hμ, L.image_eq_iUnion]
      ext x
      constructor
      · rintro ⟨i, s, rfl⟩
        induction i using Fin.addCases with
        | left i =>
          rw [Fin.append_left, hbL.core]
          exact Or.inl (mem_iUnion.2 ⟨i, s, rfl⟩)
        | right i =>
          rw [Fin.append_right, Subsingleton.elim i 0]
          exact Or.inr ⟨s, rfl⟩
      · rintro (hx | ⟨s, rfl⟩)
        · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
          exact ⟨Fin.castAdd 1 i, s, by rw [Fin.append_left, hbL.core]⟩
        · exact ⟨Fin.natAdd _ 0, s, by rw [Fin.append_right]⟩
    · -- the fields are nowhere antipodal
      intro s j r hjr u hu
      induction i using Fin.addCases with
      | left i =>
        have hproj : (U.band (Fin.castAdd _ i) s).proj = (U.band j r).proj := by
          rw [← hjr, Fin.append_left, hbL.core]
          show (Fin.append L.band _ _ s).proj = (L.band i s).proj
          rw [Fin.append_left]
        obtain ⟨rfl, k, rfl⟩ := U.isFramedLinkBand.injective _ _ _ _ hproj
        have hframe : framingVec U (Fin.castAdd _ i) (s + k) =
            coreWidth (I := 𝓡 3) bL i s := by
          have hp : U.band (Fin.castAdd _ i) (s + k) = U.band (Fin.castAdd _ i) s := by
            simpa using (Function.Periodic.int_mul (U.isFramedLinkBand.periodic _) k) s
          rw [hbL.width]; unfold framingVec; rw [hp]
          show (Fin.append L.band _ (Fin.castAdd _ i) s).2 = (L.band i s).2
          rw [Fin.append_left]
        have h1 : coreVel (I := 𝓡 3) (Fin.append bL cb) (Fin.castAdd 1 i) s =
            coreVel (I := 𝓡 3) bL i s := by
          unfold coreVel; rw [Fin.append_left]
        have h2 : coreWidth (I := 𝓡 3) (Fin.append bL cb) (Fin.castAdd 1 i) s =
            coreWidth (I := 𝓡 3) bL i s := by
          unfold coreWidth; rw [Fin.append_left]
        rw [h1, h2, one_smul, hframe, ← add_smul, sub_add_cancel, one_smul]
        exact linearIndependent_core hbL.1 i s
      | right i =>
        obtain rfl : i = 0 := Subsingleton.elim i 0
        rw [Fin.append_right] at hjr
        have hjμ : ∃ r', U.band j r = hf.meridianLink.band (0 : Fin 1) r' := by
          induction j using Fin.addCases with
          | left j =>
            refine absurd ?_ (hne j 0 r s)
            rw [hbL.core, hjr]
            show (L.band j r).proj = (Fin.append L.band _ _ r).proj
            rw [Fin.append_left]
          | right j =>
            refine ⟨r, ?_⟩
            show Fin.append L.band hf.meridianLink.band (Fin.natAdd _ j) r = _
            rw [Fin.append_right, Subsingleton.elim (α := Fin 1) j 0]
        obtain ⟨r', hr'⟩ := hjμ
        obtain ⟨w, -, hw⟩ := hf.image_support_meridianLink.le
          ⟨_, mem_iUnion.2 ⟨(0 : Fin 1), r', rfl⟩, rfl⟩
        rw [← hr'] at hw
        -- coordinates of the tube of `K`
        set e := CircleBand.curve s with he
        set F : ℝ × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun q => g (T' 0 q) with
            hF
        have hFs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ F := g.contMDiff.comp (T'.contMDiff_self 0)
        let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F (0, e)
        have hD : Injective D := by
          have h := mfderiv_comp ((0 : ℝ), e) (g.mdifferentiable (by simp) (T' 0 (0, e)))
            ((T'.contMDiff_self 0).mdifferentiableAt (by simp))
          have hinj := (g.mfderivToContinuousLinearEquiv (by simp) (T' 0 (0, e))).injective.comp
            (T'.mfderiv_self_injective 0 (0, e))
          intro x y hxy
          have hx := DFunLike.congr_fun h x
          have hy := DFunLike.congr_fun h y
          exact hinj ((hx.symm.trans hxy).trans hy)
        -- velocity and width of the band
        let ℓ : ℝ × ℝ → ℝ × ℂ := fun q => (1 * q.2, CircleBand.curve q.1)
        have hℓ : HasFDerivAt ℓ ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
            (((ContinuousLinearMap.toSpanSingleton ℝ (e * (2 * Real.pi * Complex.I)))).comp
              (ContinuousLinearMap.fst ℝ ℝ ℝ))) (s, 0) := by
          refine HasFDerivAt.prodMk ?_ ?_
          swap
          · exact (CircleBand.hasDerivAt_curve s).hasFDerivAt.comp
              (f := fun q : ℝ × ℝ => q.1) ((s, 0) : ℝ × ℝ) hasFDerivAt_fst
          simpa using (hasFDerivAt_snd : HasFDerivAt Prod.snd _ ((s, 0) : ℝ × ℝ))
        have hband : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (cb 0) (s, 0) v :
            EuclideanSpace ℝ (Fin 3)) = D (v.2, v.1 • (e * (2 * Real.pi * Complex.I))) := by
          intro v
          have h2 := mfderiv_comp ((s, 0) : ℝ × ℝ) (hFs.mdifferentiableAt (by simp) (x := ℓ (s, 0)))
            hℓ.differentiableAt.mdifferentiableAt
          rw [← mfderiv_comp_val (f := cb 0) _ ((hcb.1 0).mdifferentiableAt (by simp)) v]
          refine (DFunLike.congr_fun h2 v).trans ?_
          rw [mfderiv_eq_fderiv, hℓ.fderiv]
          have hp : ℓ (s, 0) = (0, e) := by simp [ℓ, he]
          show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F (ℓ (s, 0)) (v.2, v.1 • _) = _
          rw [hp]
          rfl
        have hvel : coreVel (I := 𝓡 3) (Fin.append bL cb) (Fin.natAdd _ 0) s =
            D (0, e * (2 * Real.pi * Complex.I)) := by
          unfold coreVel
          rw [Fin.append_right]
          refine (hband (1, 0)).trans ?_
          simp
          rfl
        have hwid : coreWidth (I := 𝓡 3) (Fin.append bL cb) (Fin.natAdd _ 0) s = D (1, 0) := by
          unfold coreWidth
          rw [Fin.append_right]
          refine (hband (0, 1)).trans ?_
          simp
          rfl
        -- the radial framing
        set m : ℂ → ℝ × ℂ := fun v => (0, (c₀ / 2)⁻¹ • σ v) with hm
        have hfm : (fun v => f (1, v)) = F ∘ m := funext fun v => by
          show g (T.circleTube 0 (1, σ v)) = g (T' 0 (0, (c₀ / 2)⁻¹ • σ v))
          rw [← Circle.exp_zero, T.circleTube_exp, hT', smul_inv_smul₀ (by positivity)]
        have hpoint : f (1, w) = F (0, e) := by
          refine (congrArg Bundle.TotalSpace.proj hw).trans ?_
          show ((U.band j r).proj : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
          rw [← hjr]
          show g (T' 0 (1 * 0, e)) = g (T' 0 (0, e))
          rw [mul_zero]
        have hwe : w = (1 / 2 : ℂ) * e := by
          have h1 : F (m w) = F (0, e) := (congrFun hfm w).symm.trans hpoint
          have h2 : (c₀ / 2)⁻¹ • σ w = e := (T'.injective (g.injective h1)).2.1
          refine σ.injOn (by simp [hσ]) (by simp [hσ]) ?_
          rw [hσhalf e (CircleBand.norm_curve s), ← h2, smul_inv_smul₀ (by positivity)]
        obtain ⟨α, hα⟩ := exists_fderiv_univBall_apply_self w
        have hσd : ContDiff ℝ ∞ σ := OpenPartialHomeomorph.contDiff_univBall
        have hmd : HasFDerivAt m ((0 : ℂ →L[ℝ] ℝ).prod ((c₀ / 2)⁻¹ • fderiv ℝ σ w)) w :=
          (hasFDerivAt_const (0 : ℝ) w).prodMk
            ((hσd.differentiable (by simp) w).hasFDerivAt.fun_const_smul _)
        have hmw : m w = (0, e) := by
          simp only [m]
          rw [hwe, hσhalf e (CircleBand.norm_curve s), inv_smul_smul₀ (by positivity)]
        have hframe : (framingVec U j r : EuclideanSpace ℝ (Fin 3)) =
            D (0, (c₀ / 2)⁻¹ • (α / 2) • e) := by
          have h1 : (tangentMap 𝓘(ℝ, ℂ) (𝓡 3) (fun v => f (1, v)) ⟨w, w⟩).2 =
              (framingVec U j r : EuclideanSpace ℝ (Fin 3)) := by
            refine (congrArg
                (fun p : TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =>
              (p.2 : EuclideanSpace ℝ (Fin 3))) hw).trans ?_
            show mfderiv (𝓡 3) (𝓡 3) Subtype.val _ (U.band j r).2 = _
            rw [Manifold.mfderiv_opens_subtype_val]
            rfl
          rw [← h1, hfm]
          show mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (F ∘ m) w w = _
          rw [mfderiv_comp w (hFs.mdifferentiableAt (by simp))
            hmd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hmd.fderiv]
          show mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F (m w) (0, (c₀ / 2)⁻¹ • fderiv ℝ σ w w) = _
          rw [hmw, hσ, hα, hwe]
          rw [show α • ((1 / 2 : ℂ) * e) = (α / 2) • e by
            rw [Complex.real_smul, Complex.real_smul]
            push_cast
            ring]
          rfl
        have hα0 : α ≠ 0 := fun h0 => by
          refine (U.isFramedLinkBand.independent j r).ne_zero 1 ?_
          show (framingVec U j r : EuclideanSpace ℝ (Fin 3)) = 0
          rw [hframe, h0]
          simp only [zero_div, zero_smul, smul_zero, Prod.mk_zero_zero]
          exact map_zero D
        have he0 : e ≠ 0 := norm_ne_zero_iff.1 (by rw [CircleBand.norm_curve]; exact one_ne_zero)
        rw [hvel, hwid, hframe, one_smul, LinearIndependent.pair_iff]
        intro a b hab
        rw [← map_smul D, ← map_smul D, ← map_smul D, ← map_add, ← map_smul D, ← map_add] at hab
        have h0 := hD (hab.trans (map_zero D).symm)
        simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero,
          smul_eq_mul, mul_zero, zero_add, add_zero, mul_one, smul_zero, Complex.real_smul] at h0
        obtain ⟨hbu, h3⟩ := h0
        push_cast at h3
        have h4 : (a : ℂ) * (2 * Real.pi * Complex.I) +
            b * (1 - u) * (((c₀ / 2)⁻¹ * (α / 2) : ℝ)) = 0 := by
          refine (mul_left_inj' he0).1 ?_
          rw [zero_mul, ← h3]
          push_cast
          ring
        have hre := congrArg Complex.re h4
        have him := congrArg Complex.im h4
        simp at hre him
        refine ⟨him, ?_⟩
        by_contra hb
        have hu0 : u = 0 := (mul_eq_zero.1 hbu).resolve_left hb
        rw [hu0, sub_zero] at hre
        rcases hre with h | h | h
        · exact h.elim hb one_ne_zero
        · exact hα0 h
        · exact hc₀pos.ne' h
  -- the thin bands
  obtain ⟨ε, hε, hthin⟩ := exists_pos_forall_isBandFamily hg₀
  obtain ⟨εL, hεL, hthinL⟩ := exists_pos_forall_isBandFamily hbL.1
  obtain ⟨η, hη, hsmall⟩ := exists_pos_forall_bandSet_thinBand_subset
    (U := {y : K'.sphereComplement | g.symm (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉
        T.closedTube})
    (fun i => (hbL.1.1 i).continuous) hbL.1.2.1
    (T.isCompact_closedTube.isClosed.isOpen_compl.preimage
      (g.symm.continuous.comp continuous_subtype_val))
    (fun i s h => hT h ⟨_, ⟨_, L.proj_band_mem_image i s, rfl⟩, by rw [hbL.core]; rfl⟩)
  set δ := min (min ε εL) (min η 1)
  have hδ : 0 < δ := lt_min (lt_min hε hεL) (lt_min hη one_pos)
  have hfam := hthin δ hδ ((min_le_left _ _).trans (min_le_left _ _))
  have hfamL := hthinL δ hδ ((min_le_left _ _).trans (min_le_right _ _))
  let L₁ : FramedLink (𝓡 3) K'.sphereComplement := ⟨bandSet (thinBand δ bL), _, _, hfamL, rfl⟩
  let L₂ : FramedLink (𝓡 3) K'.sphereComplement :=
    ⟨bandSet (thinBand δ (Fin.append bL cb)), _, _, hfam, rfl⟩
  refine ⟨U, T', δ, L₁, L₂, hext, hδ, ((min_le_right _ _).trans (min_le_right _ _)).trans_lt hπ,
    (linkClass_eq_germClass hbL).trans (germClass_eq hbL.1 hδ hfamL L₁ rfl),
    hUclass.trans (germClass_eq hg₀ hδ hfam L₂ rfl), ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨-, ⟨y, hy, rfl⟩, rfl⟩ hmem'
    exact hsmall δ hδ ((min_le_right _ _).trans (min_le_left _ _)) hy (hsub hmem')
  · show g.symm '' (Subtype.val '' bandSet (thinBand δ (Fin.append bL cb))) = _
    rw [thinBand_append, bandSet_append, image_union, image_union]
    refine congrArg (fun s => g.symm '' (Subtype.val '' bandSet (thinBand δ bL)) ∪ s) ?_
    rw [← bandSet_meridianBand T' 0 hδ, image_image, ← bandSet_comp]
    refine congrArg bandSet (funext fun i => funext fun p => ?_)
    obtain ⟨s, t⟩ := p
    rw [thinBand_apply, hcbmem i]
    simp [meridianBand]

end Skein.OtherBridge

end
