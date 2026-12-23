/-
Resolving a link of a thickened surface that is in position near a system of curves.
-/
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RegionLine

/-!
# Resolution relative to a closed set of the surface

A link of a thickened surface whose shadow is immersed and without double points over a closed
set of the surface has an isotopic link with regular shadow that lies in the same way over that
set.  Resolving its crossings writes its vector as a combination of the vectors of flat links with
the same signs and, if the closed set is the union of the curves of a diagram that the shadow
crosses transversally, with the same crossing numbers.

## Main results

* `Export.exists_isRegularShadow_rel`: general position relative to a closed set
* `Export.collarVector_mk_mem_crossingSpan_of_injOn`
* `Export.collarVector_mk_mem_crossingSpan_lt`: an inadmissible region, for any such link
-/

noncomputable section

open Set Filter Function Topology MeasureTheory
open scoped Manifold ContDiff

namespace Export

open Canon
open Canon.Skein (thickeningOrientation)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]

/-- **General position relative to a closed set.**  A link whose shadow is immersed and without
double points over a closed set `O` is isotopic to a link with regular shadow, without crossings
over `O`, with the same shadow in `O`, whose curves agree with those of the old link near every
time at which they lie over `O`. -/
theorem exists_isRegularShadow_rel (hE : Module.finrank ℝ E = 2)
    (o : Canon.ManifoldOrientation (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)) {O : Set F}
    (hO : IsClosed O) (L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval))
    (himm : ∀ i t, (L.curve i t).1 ∈ O → L.shadowVelocity I Prod.fst i t ≠ 0)
    (hinj : InjOn Prod.fst (L.image ∩ Prod.fst ⁻¹' O)) :
    ∃ L' : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval),
      L.IsIsotopic L' ∧ L'.IsRegularShadow I Prod.fst ∧
      Disjoint (L'.shadowCrossings Prod.fst) O ∧ L'.shadow ∩ O = L.shadow ∩ O ∧
      ∀ i t, (L'.curve i t).1 ∈ O →
        ∃ j, ∀ᶠ u in 𝓝 t, (L'.curve i u).1 = (L.curve j u).1 := by
  classical
  let J := I.prod 𝓘(ℝ)
  let Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle J (F × Canon.openUnitInterval) :=
    fun i r => L.band i r.2
  have hΦ : FramedLink.IsSmoothFamily Φ :=
    ⟨fun i => (L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff,
      fun _ => L.isFramedLinkBand⟩
  have hps := isIntervalBundleWithZeroSection_prod I F
  have hOc : ∀ {x : F}, x ∈ O → x ∉ Oᶜ := fun hx hx' => hx' hx
  obtain ⟨m, G, r, hG⟩ := FramedLink.exists_isRestingPerturbation hE hps o hO.isOpen_compl hΦ
    (fun i q => BoundarylessManifold.isInteriorPoint)
    (fun i t => .inr (Eventually.of_forall fun _ _ => rfl))
    (fun i t h => himm i t (not_not.1 h))
    (fun i j a b ha e hb => hinj ⟨L.proj_band_mem_image i a, not_not.1 ha⟩
      ⟨L.proj_band_mem_image j b, not_not.1 hb⟩ e)
  let G' : Fin L.numComponents → (Fin L.numComponents → Fin 3 → Fin m → E × ℝ) × ℝ →
      TangentBundle J (F × Canon.openUnitInterval) := fun i w => G i ((1, w.2), w.1)
  have hG' : ∀ i, ContMDiffOn 𝓘(ℝ, (Fin L.numComponents → Fin 3 → Fin m → E × ℝ) × ℝ) J.tangent ∞
      (G' i) (Metric.ball 0 r ×ˢ univ) := fun i =>
    (hG.smooth i).comp ((contDiff_const.prodMk contDiff_snd).prodMk
      contDiff_fst).contMDiff.contMDiffOn fun w hw => ⟨trivial, hw.1⟩
  have hzero : ∀ i t, G' i (0, t) = L.band i t := fun i t => hG.apply_zero i (1, t)
  obtain ⟨δ, hδ, hband⟩ := Metric.eventually_nhds_iff_ball.1
    ((Canon.Skein.eventually_isFramedLinkBand Metric.isOpen_ball hG'
      (fun i θ _ => hG.periodic i 1 θ) (Metric.mem_ball_self hG.radius)
      (by simpa only [hzero] using L.isFramedLinkBand)).and
      (Metric.ball_mem_nhds 0 hG.radius))
  let _ : MeasurableSpace (Fin L.numComponents → Fin 3 → Fin m → E × ℝ) := borel _
  have : BorelSpace (Fin L.numComponents → Fin 3 → Fin m → E × ℝ) := ⟨rfl⟩
  obtain ⟨θ, hθ, hgood⟩ := Canon.Skein.exists_mem_notMem_of_null Measure.addHaar Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hδ⟩
    (hG.generic (fun _ _ => (1 : ℝ)) (fun i => ⟨contDiff_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩)
      Measure.addHaar)
  have hmem : ∀ a : ℝ, Real.smoothTransition a • θ ∈ Metric.ball 0 δ := fun a =>
    (convex_ball 0 δ).smul_mem_of_zero_mem (Metric.mem_ball_self hδ) hθ
      ⟨Real.smoothTransition.nonneg a, Real.smoothTransition.le_one a⟩
  have hΨ : FramedLink.IsSmoothFamily
      fun i (w : ℝ × ℝ) => G' i (Real.smoothTransition w.1 • θ, w.2) :=
    ⟨fun i => (hG' i).comp_contMDiff
      (((Real.smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const).prodMk
        contDiff_snd).contMDiff fun w => ⟨(hband _ (hmem w.1)).2, trivial⟩,
      fun a => (hband _ (hmem a)).1⟩
  have hθr : θ ∈ Metric.ball 0 r := (hband θ hθ).2
  have hb : IsFramedLinkBand fun i t => G' i (θ, t) := (hband θ hθ).1
  have e0 : L.IsIsotopic (hΨ.member 0) :=
    FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => by
      simp [FramedLink.IsSmoothFamily.member, hzero]
      rfl
  have e1 : (hΨ.member 1).IsIsotopic ⟨_, _, hb⟩ :=
    FramedLink.isIsotopic_of_band_eq (Equiv.refl _) fun i => funext fun t => by
      simp [FramedLink.IsSmoothFamily.member]
      rfl
  have hrest : ∀ i t, (G' i (θ, t)).proj.1 ∈ O →
      (L.curve i t).1 ∈ O ∧ ∀ᶠ u in 𝓝 t, G' i (θ, u) = L.band i u := fun i t h =>
    have h0 := hG.mem i 1 t ⟨zero_le_one, le_rfl⟩ θ hθr (hOc h)
    ⟨not_not.1 h0, (hG.rest i t h0).mono fun u hu => hu 1 θ⟩
  refine ⟨⟨_, _, hb⟩, .trans _ _ _ e0 (.trans _ _ _ hΨ.isIsotopic e1),
    by_contra fun h => hgood ⟨hθr, hb, h⟩, ?_, ?_, fun i t h => ⟨i, ?_⟩⟩
  · rw [disjoint_left]
    rintro x ⟨y, hy, z, hz, hne, hyx, hzx⟩ hx
    obtain ⟨i, a, rfl⟩ := FramedLink.mem_image_iff.1 hy
    obtain ⟨j, b, rfl⟩ := FramedLink.mem_image_iff.1 hz
    obtain ⟨ha, ea⟩ := hrest i a (hyx ▸ hx)
    obtain ⟨hb', eb⟩ := hrest j b (hzx ▸ hx)
    refine hne ?_
    show (G' i (θ, a)).proj = (G' j (θ, b)).proj
    rw [ea.self_of_nhds, eb.self_of_nhds]
    refine hinj ⟨L.proj_band_mem_image i a, ha⟩ ⟨L.proj_band_mem_image j b, hb'⟩ ?_
    show (L.band i a).proj.1 = (L.band j b).proj.1
    rw [← ea.self_of_nhds, ← eb.self_of_nhds]
    exact hyx.trans hzx.symm
  · ext x
    simp only [mem_inter_iff, FramedLink.mem_shadow]
    constructor
    · rintro ⟨⟨i, t, rfl⟩, hx⟩
      exact ⟨⟨i, t, congrArg (fun z => z.proj.1) (hrest i t hx).2.self_of_nhds.symm⟩, hx⟩
    · rintro ⟨⟨i, t, rfl⟩, hx⟩
      exact ⟨⟨i, t, congrArg (fun z => z.proj.1)
        ((hG.rest i t (hOc hx)).self_of_nhds 1 θ)⟩, hx⟩
  · filter_upwards [(hrest i t h).2] with u hu
    exact congrArg (fun z => z.proj.1) hu

omit [I.Boundaryless] [FiniteDimensional ℝ E] [T2Space F] in
/-- Curves on the surface that agree near a time have there the same velocity. -/
theorem shadowVelocity_eq_of_eventuallyEq
    {L L' : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)}
    {i : Fin L.numComponents} {j : Fin L'.numComponents} {t : ℝ}
    (h : ∀ᶠ u in 𝓝 t, (L.curve i u).1 = (L'.curve j u).1) :
    L.shadowVelocity I Prod.fst i t = L'.shadowVelocity I Prod.fst j t := by
  show mfderiv 𝓘(ℝ) I (fun u => (L.curve i u).1) t (1 : ℝ) =
    mfderiv 𝓘(ℝ) I (fun u => (L'.curve j u).1) t (1 : ℝ)
  rw [Filter.EventuallyEq.mfderiv_eq (f := fun u => (L'.curve j u).1) h]
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Transversality to a curve only depends on the shadow near the points on the curve, where the
old link has no crossing. -/
theorem isShadowTransverse_of_inter_eq
    {L L' : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)}
    {γ : Canon.SimpleClosedCurve I F} (hL : L.IsShadowTransverse γ)
    (hinj : InjOn Prod.fst (L.image ∩ Prod.fst ⁻¹' γ.range)) (hL' : L'.IsFlat)
    {N : Set F} (hN : IsOpen N) (hγN : γ.range ⊆ N) (hsh : L'.shadow ∩ N = L.shadow ∩ N) :
    L'.IsShadowTransverse γ := by
  intro i s t hst
  set x := γ t with hx
  have hxγ : x ∈ γ.range := ⟨t, rfl⟩
  obtain ⟨j, w, hjw⟩ := FramedLink.mem_shadow.1
    ((Set.ext_iff.1 hsh x).1 ⟨FramedLink.mem_shadow.2 ⟨i, s, hst⟩, hγN hxγ⟩).1
  have hli : LinearIndependent ℝ (M := E) ![L.shadowVelocity I Prod.fst j w, γ.velocity t] :=
    hL j w t hjw
  have hvel : curveVelocity I (fun u => (L.curve j u).1) w ≠ 0 := hli.ne_zero 0
  obtain ⟨ψ, hψ, hleft⟩ := exists_contMDiffAt_leftInverse (L.contMDiff_curve_fst j) hvel
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hleft
  obtain ⟨C, hC, hwC, hnear⟩ := L.exists_isClosed_remote j w hδ
  have hD : IsClosed (Prod.fst '' (L.image ∩ C)) :=
    ((L.isCompact_image.inter_right hC).image continuous_fst).isClosed
  have hxD : x ∉ Prod.fst '' (L.image ∩ C) := by
    rintro ⟨y, ⟨hy, hyC⟩, hyx⟩
    have : y = L.curve j w := hinj ⟨hy, show y.1 ∈ γ.range from hyx ▸ hxγ⟩
      ⟨L.proj_band_mem_image j w, show (L.curve j w).1 ∈ γ.range from hjw ▸ hxγ⟩
      (hyx.trans hjw.symm)
    exact hwC (this ▸ hyC)
  have hcont := (L'.contMDiff_curve_fst i).continuous.continuousAt (x := s)
  have heq : ∀ᶠ u in 𝓝 s, (L.curve j (ψ (L'.curve i u).1)).1 = (L'.curve i u).1 := by
    filter_upwards [hcont.eventually_mem (hN.mem_nhds (show (L'.curve i s).1 ∈ N from hst ▸ hγN hxγ)),
      hcont.eventually_mem (hD.isOpen_compl.mem_nhds
        (show (L'.curve i s).1 ∉ _ from hst ▸ hxD))] with u huN huD
    obtain ⟨l, v, hlv⟩ := FramedLink.mem_shadow.1
      ((Set.ext_iff.1 hsh _).1 ⟨FramedLink.mem_shadow.2 ⟨i, u, rfl⟩, huN⟩).1
    obtain ⟨rfl, k, hk⟩ := hnear l v fun h => huD ⟨_, ⟨L.proj_band_mem_image l v, h⟩, hlv⟩
    have e : (L.curve l (v + k)).1 = (L'.curve i u).1 := by
      rw [show L.curve l (v + k) = L.curve l v by
        simpa using (L.periodic_curve l).int_mul k v]
      exact hlv
    rw [← e, hball (by rwa [Real.dist_eq])]
  have hψs : ψ (L'.curve i s).1 = w := by
    rw [hst, ← hjw]
    exact hleft.self_of_nhds
  have hu : ContDiffAt ℝ ∞ (fun u => ψ (L'.curve i u).1) s :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp s
      (show ContMDiffAt I 𝓘(ℝ) ∞ ψ (L'.curve i s).1 by rw [hst, ← hjw]; exact hψ)
      ((L'.contMDiff_curve_fst i).contMDiffAt))
  have hsmul : L'.shadowVelocity I Prod.fst i s =
      deriv (fun u => ψ (L'.curve i u).1) s • L.shadowVelocity I Prod.fst j w := by
    have he := curveVelocity_comp (I := I) (γ := fun u => (L.curve j u).1)
      (h := fun u => ψ (L'.curve i u).1) (t := s)
      ((L.contMDiff_curve_fst j).mdifferentiableAt (by simp))
      (hu.differentiableAt (by simp))
    rw [hψs] at he
    refine Eq.trans ?_ he
    show mfderiv 𝓘(ℝ) I (fun u => (L'.curve i u).1) s (1 : ℝ) =
      mfderiv 𝓘(ℝ) I ((fun u => (L.curve j u).1) ∘ fun u => ψ (L'.curve i u).1) s (1 : ℝ)
    rw [Filter.EventuallyEq.mfderiv_eq (f := fun u => (L'.curve i u).1)
      (show ((fun u => (L.curve j u).1) ∘ fun u => ψ (L'.curve i u).1) =ᶠ[𝓝 s]
        fun u => (L'.curve i u).1 from heq)]
    rfl
  have hd : deriv (fun u => ψ (L'.curve i u).1) s ≠ 0 := fun h0 =>
    hL'.isVerticallyFramed.curveVelocity_fst_ne_zero i s (by
      show L'.shadowVelocity I Prod.fst i s = 0
      rw [hsmul, h0, zero_smul])
  show LinearIndependent ℝ (M := E) ![L'.shadowVelocity I Prod.fst i s, γ.velocity t]
  rw [hsmul]
  rw [LinearIndependent.pair_iff] at hli ⊢
  intro a b hab
  rw [smul_smul] at hab
  obtain ⟨h1, h2⟩ := hli _ b hab
  exact ⟨(mul_eq_zero.1 h1).resolve_right hd, h2⟩

variable {genera : List ℕ} {o : Canon.ManifoldOrientation I F}
  {c : F × Canon.openUnitInterval → Canon.standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (thickeningOrientation o) (standardHandlebodyOrientation genera) c)
  (R : Type*) [CommRing R] (A : Rˣ) {P : Canon.SimpleDiagram I F}
  {L : Canon.FramedLink (I.prod 𝓘(ℝ)) (F × Canon.openUnitInterval)}

include hc in
/-- The vector of a link whose shadow crosses the curves of a diagram transversally and without
double points on them is a combination of the vectors of transversal flat links with the same
signs and the same crossing numbers. -/
theorem collarVector_mk_mem_crossingSpan_of_injOn (hE : Module.finrank ℝ E = 2)
    (htr : ∀ i, L.IsShadowTransverse (P.component i))
    (hinj : InjOn Prod.fst (L.image ∩ Prod.fst ⁻¹' P.support)) :
    collarVector hc R A (Canon.SkeinModule.mk (thickeningOrientation o) R A L) ∈
      crossingSpan hc R A P (collarSigns c L) (· = crossingNumbers P L) := by
  have hPO : ∀ e, (P.component e).range ⊆ P.support := fun e =>
    subset_iUnion (fun e => (P.component e).range) e
  have hclosed : IsClosed P.support :=
    (isCompact_iUnion fun i =>
      Periodic.compact_of_continuous (P.component i).periodic one_ne_zero
        (P.component i).contMDiff_toFun.continuous).isClosed
  obtain ⟨L', hiso, hreg, hdis, hsh, hloc⟩ := exists_isRegularShadow_rel hE
    (thickeningOrientation o) hclosed L (fun i t hit => by
      obtain ⟨e, u, hu⟩ := mem_iUnion.1 hit
      exact ((htr e) i t u hu.symm : LinearIndependent ℝ (M := E)
        ![L.shadowVelocity I Prod.fst i t, (P.component e).velocity u]).ne_zero 0) hinj
  have hinj' : InjOn Prod.fst (L'.image ∩ Prod.fst ⁻¹' P.support) := fun y hy z hz e =>
    by_contra fun hne => disjoint_left.1 hdis ⟨y, hy.1, z, hz.1, hne, rfl, e.symm⟩ hy.2
  have htr' : ∀ e, L'.IsShadowTransverse (P.component e) := fun e i s t hst => by
    obtain ⟨j, hj⟩ := hloc i s (hst ▸ hPO e ⟨t, rfl⟩)
    rw [shadowVelocity_eq_of_eventuallyEq hj]
    exact htr e j s t (hj.self_of_nhds.symm.trans hst)
  rw [Canon.SkeinModule.mk_eq_mk_of_isIsotopic hiso, collarSigns_eq_of_isIsotopic hc hiso]
  refine (show Submodule.span R _ ≤ (crossingSpan hc R A P (collarSigns c L')
    (· = crossingNumbers P L)).comap (collarVector hc R A) from Submodule.span_le.2 ?_)
    (SkeinModule.mk_mem_span_flatResolutions hE o R A hclosed L' hreg hdis)
  rintro _ ⟨K, ⟨hflat, ⟨N, hN, hON, hKN⟩, hsign⟩, rfl⟩
  have hmem : K.IsTransverseFlat P := ⟨hflat, fun e => isShadowTransverse_of_inter_eq
    (htr' e) (hinj'.mono (inter_subset_inter_right _ (preimage_mono (hPO e)))) hflat hN
    ((hPO e).trans hON) hKN⟩
  have hσ : collarSigns c K = collarSigns c L' :=
    funext fun q => hsign (fun p => BHMVPlanar.holeAngle q (c p))
      (mdifferentiable_collarAngle hc.contMDiff q)
  rw [SetLike.mem_coe, Submodule.mem_comap]
  refine collarVector_mk_mem_crossingSpan (Q := (· = crossingNumbers P L)) hc hmem hσ
    (funext fun e => ?_)
  show (K.shadow ∩ (P.component e).range).ncard = (L.shadow ∩ (P.component e).range).ncard
  rw [← inter_eq_right.2 ((hPO e).trans hON), ← inter_assoc, hKN, inter_assoc,
    inter_eq_right.2 ((hPO e).trans hON), ← inter_eq_right.2 (hPO e), ← inter_assoc, hsh,
    inter_assoc]

end General

section Inadmissible

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F]
  {o : Canon.ManifoldOrientation (𝓡 2) F} {genera : List ℕ}
  {c : F × Canon.openUnitInterval → Canon.standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (thickeningOrientation o) (standardHandlebodyOrientation genera) c)
  {K : Type*} [Field K] {A : Kˣ} {P : Canon.SimpleDiagram (𝓡 2) F}

include hc in
/-- **An inadmissible region, for a link in position only near the curves.**  If the shadow of a
link crosses the curves transversally and without double points on them and the numbers of
crossings at the three sides of a region are inadmissible, its vector is a combination of those
of transversal flat links with the same signs and fewer crossings. -/
theorem collarVector_mk_mem_crossingSpan_lt (hP : P.IsPantsDecomposition)
    (hn : 1 < P.numComponents)
    {d : Fin P.numComponents → Canon.openUnitDisc → Canon.standardHandlebodyUnion genera}
    (hd : ∀ i, IsMeridianDisc hc (P.component i) (d i)) {N : ℕ} (hN : Odd N) (hN3 : 3 ≤ N)
    (hA : IsPrimitiveRoot (A : K) N) {b₀ : Fin P.numComponents → ℝ × ℝ → F}
    (hb₀ : ∀ i, IsAnnularBand (𝓡 2) (b₀ i) ∧ ∀ t, b₀ i (t, 0) = P.component i t)
    (hbd₀ : Pairwise (Disjoint on fun i => Set.range (b₀ i)))
    {L : Canon.FramedLink ((𝓡 2).prod 𝓘(ℝ)) (F × Canon.openUnitInterval)}
    (htr : ∀ i, L.IsShadowTransverse (P.component i))
    (hinj : InjOn Prod.fst (L.image ∩ Prod.fst ⁻¹' P.support))
    (hm : ∀ i, Even (crossingNumbers P L i) ∧ crossingNumbers P L i ≤ N - 2)
    {q : Fin 3 → Fin P.numComponents × Bool} (hq : Injective q)
    (hqs : ∀ l, P.sideRegion b₀ (q l) = P.sideRegion b₀ (q 0))
    (hadm : ¬ IsAdmissibleTriple N (crossingNumbers P L (q 0).1) (crossingNumbers P L (q 1).1)
      (crossingNumbers P L (q 2).1)) :
    collarVector hc K A (Canon.SkeinModule.mk _ K A L) ∈
      crossingSpan hc K A P (collarSigns c L) (· < crossingNumbers P L) := by
  refine (show crossingSpan hc K A P (collarSigns c L) (· = crossingNumbers P L) ≤ _ from
    Submodule.span_le.2 ?_) (collarVector_mk_mem_crossingSpan_of_injOn hc K A
      finrank_euclideanSpace_fin htr hinj)
  rintro _ ⟨L', ⟨hL', hσ, hnum⟩, rfl⟩
  have := hP.mem_crossingSpan_of_not_isAdmissibleTriple hc hn hd hN hN3 hA hb₀ hbd₀ hL'
    (fun i => by rw [hnum]; exact hm i) hq hqs (by rwa [hnum])
  rwa [hσ, hnum] at this

end Inadmissible

end Export

end
