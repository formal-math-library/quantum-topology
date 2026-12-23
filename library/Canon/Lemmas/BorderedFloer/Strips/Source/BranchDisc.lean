/-
The piece of a nearby curve at a branch disc is parametrised by its surface projection.
-/
import Canon.Lemmas.BorderedFloer.DomainCount
import Canon.Lemmas.BorderedFloer.Strips.Source.SheetInjective
import Canon.Lemmas.RiemannSurface.Similarity.InjectiveImmersion
import Canon.Lemmas.SymmetricProduct.LimitPoints
import Canon.Lemmas.Topology.DiscHomogeneous

/-!
# Nearby curves at a branch disc

A point of a late nearby curve with both projections near those of a branch point has its
projection to the strip near the power of the coordinate of the surface.  So the piece of the curve
there maps properly to a disc of that coordinate.  It is not constant on any open set and has one
point over a value off the centre, so it is mapped homeomorphically, with smooth inverse.

## Main results

* `BorderedFloer.Strips.IsEmbeddedApproximationOn.exists_branchRadii`: the projections are near.
* `BorderedFloer.Strips.IsEmbeddedApproximationOn.exists_branchSheet`: the parametrisation.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis DiscBranchedCover EuclideanHalfSpace
  BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O' : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- Near an inner point the surface projection of a curve is constant, or it takes the value only
there, is open there and is simple at the other points. -/
theorem eventually_eq_or_isSimple (h : H.IsEmbeddedCurve J x y ρs Pm Pp E u v) {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {q : X}
    (hq : q ∈ (𝓡∂ 2).interior X) :
    (∀ᶠ r in 𝓝 q, u r = u q) ∨
      (∀ᶠ r in 𝓝[≠] q, u r ≠ u q ∧ DomainCount.IsSimple u r) ∧
        ∀ N ∈ 𝓝 q, u '' N ∈ 𝓝 (u q) := by
  have := h.source.2
  set e := chartAt (EuclideanHalfSpace 2) q
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ q
  have hqs : q ∈ e.source := mem_chart_source _ q
  set z₀ := EuclideanHalfSpace.toComplex (e q)
  have hz₀ : z₀ ∈ insideTarget e := toComplex_mem_insideTarget he hqs hq
  have hzq : insideParam e z₀ = q := insideParam_toComplex hqs
  rcases CauchyTransform.surface_trichotomy
    (DomainCount.isSurfaceCurveOn_chart (isSimpleCurve_of_isCurve h) hJ.1 
      (fun t ht a w hw => (hJ.2 t ht).1 a w hw) he) hz₀
    with hc | ⟨hne, hopen, hreg⟩
  · refine Or.inl ?_
    rw [← hzq, ← map_insideParam_nhds hz₀, eventually_map]
    exact hc
  refine Or.inr ⟨?_, fun N hN => ?_⟩
  · have hev : ∀ᶠ z in 𝓝 z₀, z ≠ z₀ → u (insideParam e z) ≠ u q ∧
        DomainCount.IsSimple u (insideParam e z) := by
      filter_upwards [eventually_nhdsWithin_iff.1 (hne.and hreg),
        (isOpen_insideTarget e).mem_nhds hz₀] with z hz hzt hzz
      obtain ⟨h1, ⟨N, hN, hinj⟩, hmap⟩ := hz hzz
      refine ⟨by simpa [Function.comp, hzq] using h1,
        ⟨insideParam e '' (N ∩ insideTarget e), ?_, ?_⟩, ?_⟩
      · rw [← map_insideParam_nhds hzt]
        exact image_mem_map (inter_mem hN ((isOpen_insideTarget e).mem_nhds hzt))
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
        rw [hinj ha.1 hb.1 hab]
      · rw [← map_insideParam_nhds hzt, map_map]
        exact hmap
    rw [eventually_nhdsWithin_iff]
    have : ∀ᶠ r in 𝓝 q, r ≠ q → u r ≠ u q ∧ DomainCount.IsSimple u r := by
      rw [← hzq, ← map_insideParam_nhds hz₀, eventually_map, hzq]
      filter_upwards [hev] with z hz hne'
      exact hz fun e' => hne' (by rw [e', hzq])
    exact this
  · have h1 : insideParam e ⁻¹' N ∈ 𝓝 z₀ :=
      (continuousAt_insideParam hz₀.2).preimage_mem_nhds (by rwa [hzq])
    rw [← hzq]
    exact mem_of_superset (hopen _ h1)
      (by rintro _ ⟨z, hz, rfl⟩; exact mem_image_of_mem u hz)

namespace IsEmbeddedApproximationOn

variable {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} {D : DeformationData v ι κ} {i : ι} {ϑ : OpenPartialHomeomorph ℂ ℂ} {R ρ : ℝ}

/-- **The projections are near.** Points of late curves with both projections near those of the
branch point have their projection to the strip near the power of the surface coordinate. -/
theorem exists_branchRadii (hA : IsEmbeddedApproximationOn H O' J Jn x y ρs x' y' ρs' Pm Pp E u v w
    Pmn Ppn En un vn)
    (hO : ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → StripCover.toDisc c ∈ O')
    (hc : IsBranchCoordinate J Pm Pp u D i ϑ R ρ) :
    ∃ R₁ ρ₁, 0 < R₁ ∧ R₁ ≤ R ∧ 0 < ρ₁ ∧ ρ₁ ≤ ρ ∧ R₁ ^ D.order i < ρ₁ ∧
      (∀ ζ ∈ closedBall (D.value i) ρ₁, ζ.re ∈ Ioo (0 : ℝ) 1) ∧
      ∀ δ > 0, ∀ᶠ n in atTop, ∀ y ∉ Pmn n ∪ Ppn n, ∀ z ∈ closedBall (0 : ℂ) R₁,
        ‖vn n y - D.value i‖ ≤ ρ₁ →
        un n y = (chartAt ℂ (u ((D.disc i).symm 0))).symm (ϑ z) →
          ‖vn n y - (D.value i + z ^ D.order i)‖ < δ := by
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have := fun n => (hA.curves n).source.2
  set Φ := D.disc i
  set c₀ := D.value i
  set m := D.order i
  set c := chartAt ℂ (u (Φ.symm 0))
  have hm : 0 < m := D.order_pos i
  obtain ⟨hR, -, hRs⟩ := hc.radius
  have hstrip : c₀.re ∈ Ioo (0 : ℝ) 1 := by
    have h := (hc.equation 0 (hRs (mem_closedBall_self hR.le))).1
    rwa [zero_pow (D.order_pos i).ne', add_zero] at h
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hstrip)
  set ρ₁ := min ρ r
  have hρ₁ : 0 < ρ₁ := lt_min hc.height hr
  set R₁ := min R (min (ρ₁ / 2) 1)
  have hR₁ : 0 < R₁ := lt_min hR (lt_min (half_pos hρ₁) one_pos)
  have hpow : R₁ ^ m < ρ₁ := by
    calc R₁ ^ m ≤ R₁ :=
          pow_le_of_le_one hR₁.le ((min_le_right _ _).trans (min_le_right _ _)) hm.ne'
      _ ≤ ρ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      _ < ρ₁ := half_lt_self hρ₁
  refine ⟨R₁, ρ₁, hR₁, min_le_left _ _, hρ₁, min_le_left _ _, hpow,
    fun ζ hζ => hball (closedBall_subset_closedBall (min_le_right _ _) hζ), fun δ hδ => ?_⟩
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hcon
  push Not at hbad
  choose q hqP z hz hqv hqu hfar using hbad
  have hK : IsCompact (closedBall c₀ ρ₁ ×ˢ closedBall (0 : ℂ) R₁) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨⟨ζ, z₁⟩, ⟨hζ, hz₁⟩, ψ, hψ, hlim⟩ := hK.tendsto_subseq
    (x := fun j => (vn (φ j) (q j), z j))
    (fun j => ⟨mem_closedBall_iff_norm.2 (hqv j), hz j⟩)
  have hlv : Tendsto (fun j => vn (φ (ψ j)) (q (ψ j))) atTop (𝓝 ζ) := hlim.fst_nhds
  have hlz : Tendsto (fun j => z (ψ j)) atTop (𝓝 z₁) := hlim.snd_nhds
  have hz₁R : z₁ ∈ closedBall (0 : ℂ) R := closedBall_subset_closedBall (min_le_left _ _) hz₁
  obtain ⟨hz₁t, hu₁, hϑ₁⟩ := hc.value z₁ (hRs hz₁R)
  have hlu : Tendsto (fun j => un (φ (ψ j)) (q (ψ j))) atTop (𝓝 (u (Φ.symm z₁))) := by
    refine Tendsto.congr (fun j => (hqu (ψ j)).symm) ?_
    rw [← c.left_inv hu₁, ← hϑ₁]
    exact ((c.continuousAt_symm (hc.target_subset (ϑ.map_source (hRs hz₁R)))).tendsto.comp
      ((ϑ.continuousAt (hRs hz₁R)).tendsto.comp hlz))
  have hre : ζ.re ∈ Icc (0 : ℝ) 1 :=
    Ioo_subset_Icc_self (hball (closedBall_subset_closedBall (min_le_right _ _) hζ))
  have hdisc : ContinuousAt StripCover.toDisc ζ :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (StripCover.exp_add_I_ne_zero hre)
  obtain ⟨wn, hwn, hwlim⟩ := hA.converges
  have hvn := fun n => (hA.curves n).isStripMap
  have hnorm : ∀ j, ‖StripCover.toDisc (vn (φ (ψ j)) (q (ψ j)))‖ ≤ 1 := fun j =>
    StripCover.norm_toDisc_le ((hvn _).strip _ (hqP (ψ j)))
  have hmem := SymmetricProductSpace.mem_points_of_tendsto
    ((hwlim _ (hO ζ (hball (closedBall_subset_closedBall (min_le_right _ _) hζ)))).comp
      (((hφ.comp hψ).tendsto_atTop).prodMk (tendsto_nhdsWithin_iff.2 ⟨hdisc.tendsto.comp hlv,
        Eventually.of_forall fun j => mem_closedBall_zero_iff.2 (hnorm j)⟩))) hlu
    (Eventually.of_forall fun j => ((hA.curves _).mem_fibreValues_iff
      (hwn _) (hnorm j) _).2
        ⟨q (ψ j), StripCover.IsStripMap.completion_of_notMem (hqP (ψ j)), rfl⟩)
  obtain ⟨p, hp, hpu⟩ := (hA.curve.mem_fibreValues_iff
    hA.tautological (StripCover.norm_toDisc_le hre) _).1 hmem
  obtain ⟨hpP, hpv⟩ := (Set.ext_iff.1 (hA.isStripMap.completion_fibre hre) p).1 hp
  obtain ⟨z₂, hz₂, rfl⟩ := hc.separated p hpP
    (by rw [hpv]; exact (mem_closedBall_iff_norm.1 hζ).trans (min_le_left _ _))
    (by rw [hpu]; exact hu₁) ⟨z₁, hz₁R, by rw [hpu]; exact hϑ₁⟩
  obtain ⟨hz₂t, hu₂, hϑ₂⟩ := hc.value z₂ (hRs hz₂)
  have h21 : z₂ = z₁ := ϑ.injOn (hRs hz₂) (hRs hz₁R) (by rw [hϑ₂, hϑ₁, hpu])
  subst h21
  rw [D.eq_pow i _ (Φ.map_target hz₂t), Φ.right_inv hz₂t] at hpv
  have h0 : Tendsto (fun j => ‖vn (φ (ψ j)) (q (ψ j)) - (c₀ + z (ψ j) ^ m)‖) atTop (𝓝 0) := by
    have h1 := (hlv.sub (((hlz.pow m).const_add c₀))).norm
    rwa [hpv, sub_self, norm_zero] at h1
  obtain ⟨j, hj⟩ := (h0.eventually (gt_mem_nhds hδ)).exists
  exact absurd (hfar (ψ j)) (not_le.2 hj)

/-- **The piece at a branch disc.** For late curves the surface coordinate maps the points with
both projections near those of the branch point homeomorphically to a disc, and the projection to
the strip is a smooth function of it that converges to the power. -/
theorem exists_branchSheet [Fintype ι] [Fintype κ]
    (hA : IsEmbeddedApproximationOn H O' J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    (hO : ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → StripCover.toDisc c ∈ O') {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJn : ∀ n, (Jn n : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hc : IsBranchCoordinate J Pm Pp u D i ϑ R ρ) :
    ∃ R₂ ρ₁, 0 < R₂ ∧ R₂ < R ∧ 0 < ρ₁ ∧ ρ₁ ≤ ρ ∧ R₂ ^ D.order i < ρ₁ ∧
      (∀ ζ ∈ closedBall (D.value i) ρ₁, ζ.re ∈ Ioo (0 : ℝ) 1) ∧
      (∀ᶠ n in atTop, ∃ T : OpenPartialHomeomorph (Xn n) ℂ, T.target = ball 0 R₂ ∧
        (∀ y, y ∈ T.source ↔ y ∉ Pmn n ∪ Ppn n ∧ ‖vn n y - D.value i‖ < ρ₁ ∧
          ∃ z ∈ ball (0 : ℂ) R₂, un n y = (chartAt ℂ (u ((D.disc i).symm 0))).symm (ϑ z)) ∧
        (∀ y ∈ T.source, y ∈ (𝓡∂ 2).interior (Xn n) ∧
          un n y = (chartAt ℂ (u ((D.disc i).symm 0))).symm (ϑ (T y))) ∧
        (∀ e ∈ atlas (EuclideanHalfSpace 2) (Xn n), ∀ a : ℂ, 0 < a.im →
          ofComplex a ∈ e.target → param e a ∈ T.source →
            ContDiffAt ℝ ∞ (fun b => T (param e b)) a ∧
              Function.Bijective (fderiv ℝ (fun b => T (param e b)) a)) ∧
        ContDiffOn ℝ ∞ (fun z => vn n (T.symm z)) (ball 0 R₂)) ∧
      ∀ δ > 0, ∀ᶠ n in atTop, ∀ y ∉ Pmn n ∪ Ppn n, ∀ z ∈ closedBall (0 : ℂ) R₂,
        ‖vn n y - D.value i‖ ≤ ρ₁ →
        un n y = (chartAt ℂ (u ((D.disc i).symm 0))).symm (ϑ z) →
          ‖vn n y - (D.value i + z ^ D.order i)‖ < δ := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have := fun n => (hA.curves n).source.1
  have := fun n => (hA.curves n).source.2
  have hvn := fun n => (hA.curves n).isStripMap
  obtain ⟨R₁, ρ₁, hR₁, hR₁R, hρ₁, hρ₁ρ, hpow, hstrip, hclose⟩ := hA.exists_branchRadii hO hc
  set Φ := D.disc i
  set c₀ := D.value i
  set m := D.order i
  set c := chartAt ℂ (u (Φ.symm 0))
  set R₂ := R₁ / 2
  have hR₂ : 0 < R₂ := half_pos hR₁
  have hR₂₁ : R₂ < R₁ := half_lt_self hR₁
  have hRs : closedBall (0 : ℂ) R ⊆ ϑ.source := hc.radius.2.2
  have hR₁s : closedBall (0 : ℂ) R₁ ⊆ ϑ.source :=
    (closedBall_subset_closedBall hR₁R).trans hRs
  have hR₂s : closedBall (0 : ℂ) R₂ ⊆ ϑ.source :=
    (closedBall_subset_closedBall hR₂₁.le).trans hR₁s
  have hpow₂ : R₂ ^ m < ρ₁ := (pow_le_pow_left₀ hR₂.le hR₂₁.le m).trans_lt hpow
  refine ⟨R₂, ρ₁, hR₂, hR₂₁.trans_le hR₁R, hρ₁, hρ₁ρ, hpow₂, hstrip, ?_, fun δ hδ =>
    (hclose δ hδ).mono fun n hn y hy z hz => hn y hy z (closedBall_subset_closedBall hR₂₁.le hz)⟩
  -- the coordinate read on the surface
  set G : ℂ → H.Surface := fun z => c.symm (ϑ z)
  have hGt : ∀ z ∈ ϑ.source, ϑ z ∈ c.target := fun z hz => hc.target_subset (ϑ.map_source hz)
  have hGc : ContinuousOn G ϑ.source :=
    c.continuousOn_symm.comp ϑ.continuousOn fun z hz => hGt z hz
  set L : H.Surface → ℂ := fun a => ϑ.symm (c a)
  have hLG : ∀ z ∈ ϑ.source, L (G z) = z := fun z hz => by
    simp only [L, G, c.right_inv (hGt z hz), ϑ.left_inv hz]
  have hGinj : InjOn G ϑ.source := fun a ha b hb hab => by
    rw [← hLG a ha, ← hLG b hb, hab]
  have hGs : ∀ z ∈ ϑ.source, G z ∈ c.source := fun z hz => c.map_target (hGt z hz)
  have hGopen : ∀ s ⊆ ϑ.source, IsOpen s → IsOpen (G '' s) := fun s hs hso => by
    rw [show G '' s = c.symm '' (ϑ '' s) from (image_image _ _ _).symm]
    exact c.symm.isOpen_image_of_subset_source (ϑ.isOpen_image_of_subset_source hso hs)
      (by rintro _ ⟨z, hz, rfl⟩; exact hGt z (hs hz))
  have hLc : ∀ z ∈ ϑ.source, ContinuousAt L (G z) := fun z hz => by
    refine ContinuousAt.comp (g := ϑ.symm) ?_ (c.continuousAt (hGs z hz))
    rw [show c (G z) = ϑ z from c.right_inv (hGt z hz)]
    exact ϑ.continuousAt_symm (ϑ.map_source hz)
  -- the point off the centre
  obtain ⟨z₀, hz₀, hz₀ne⟩ : ∃ z₀ ∈ ball (0 : ℂ) R₂, z₀ ≠ 0 :=
    ⟨(R₂ / 2 : ℝ), by simp [abs_of_pos hR₂, hR₂], by simp [hR₂.ne']⟩
  have hz₀R : z₀ ∈ closedBall (0 : ℂ) R :=
    closedBall_subset_closedBall (hR₂₁.le.trans hR₁R) (ball_subset_closedBall hz₀)
  obtain ⟨hz₀t, hu₀, hϑ₀⟩ := hc.value z₀ (hRs hz₀R)
  set r₀ := Φ.symm z₀
  have hG₀ : G z₀ = u r₀ := (congrArg c.symm hϑ₀).trans (c.left_inv hu₀)
  obtain ⟨N, hN, δ, hδ, hinj⟩ := hA.eventually_injOn_sheet hO hJ hJn hc hz₀R hz₀ne
  have hPc : Continuous fun z : ℂ => c₀ + z ^ m := by fun_prop
  obtain ⟨U₀, hU₀, hU₀o, hz₀U⟩ := _root_.mem_nhds_iff.1 (show ball (0 : ℂ) R₂ ∩
      (G ⁻¹' N ∩ (fun z => c₀ + z ^ m) ⁻¹' ball (c₀ + z₀ ^ m) (δ / 2)) ∈ 𝓝 z₀ from
    inter_mem (isOpen_ball.mem_nhds hz₀) (inter_mem
      ((hGc.continuousAt (ϑ.open_source.mem_nhds (hRs hz₀R))).preimage_mem_nhds
        (by rwa [hG₀]))
      (hPc.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hδ)))))
  -- some point of the late curves near the limit point
  have hr₀P : r₀ ∉ Pm ∪ Pp := fun h => D.inside i _ (Φ.map_target hz₀t)
    (hA.isStripMap.subset_boundary h)
  have hr₀simple : IsSimplePoint (StripCover.completion v Pm Pp) r₀ := by
    have hPd : HasStrictDerivAt (fun z : ℂ => c₀ + z ^ m) ((m : ℂ) * z₀ ^ (m - 1)) z₀ :=
      (hasStrictDerivAt_pow m z₀).const_add c₀
    have hm0 : (m : ℂ) * z₀ ^ (m - 1) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 (D.order_pos i).ne') (pow_ne_zero _ hz₀ne)
    set Q := (hPd.hasStrictFDerivAt_equiv hm0).toOpenPartialHomeomorph (fun z : ℂ => c₀ + z ^ m)
    have hQ : (Q : ℂ → ℂ) = fun z => c₀ + z ^ m :=
      (hPd.hasStrictFDerivAt_equiv hm0).toOpenPartialHomeomorph_coe
    refine ⟨Φ.source ∩ Φ ⁻¹' Q.source, (Φ.isOpen_inter_preimage Q.open_source).mem_nhds
      ⟨Φ.map_target hz₀t, by
        rw [mem_preimage, Φ.right_inv hz₀t]
        exact (hPd.hasStrictFDerivAt_equiv hm0).mem_toOpenPartialHomeomorph_source⟩,
      fun a ha b hb h => ?_⟩
    have hP : ∀ p ∈ Φ.source, p ∉ Pm ∪ Pp := fun p hp h' =>
      D.inside i p hp (hA.isStripMap.subset_boundary h')
    rw [StripCover.IsStripMap.completion_of_notMem (hP a ha.1),
      StripCover.IsStripMap.completion_of_notMem (hP b hb.1)] at h
    have h1 := StripCover.toDisc_inj (hA.isStripMap.strip a (hP a ha.1))
      (hA.isStripMap.strip b (hP b hb.1)) h
    rw [D.eq_pow i a ha.1, D.eq_pow i b hb.1] at h1
    exact Φ.injOn ha.1 hb.1 (Q.injOn ha.2 hb.2 (by rw [hQ]; exact h1))
  have hv₀ : v r₀ = c₀ + z₀ ^ m := by
    rw [D.eq_pow i _ (Φ.map_target hz₀t), Φ.right_inv hz₀t]
  have hnear : ‖v r₀ - c₀‖ < ρ₁ := by
    rw [hv₀, add_sub_cancel_left, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1
      (ball_subset_closedBall hz₀)) m).trans_lt hpow₂
  obtain ⟨N₀, hN₀, hN₀o, hN₀m, hev⟩ := hA.exists_nhds_existsUnique D (b := fun _ => 0)
    tendsto_const_nhds (r₀ := r₀) (by
      rw [StripCover.IsStripMap.completion_of_notMem hr₀P]
      exact hO _ (hA.isStripMap.re_mem_Ioo (D.inside i _ (Φ.map_target hz₀t))))
    hr₀simple (fun q hf hu => (eq_of_completion_eq hA.embedded hu.symm hf.symm
      fun h => D.inside i _ (Φ.map_target hz₀t) (hA.curve.punctures.2.1 (.inr h))).symm)
    (N := G '' ball 0 R₂) ((hGopen _ (ball_subset_closedBall.trans hR₂s) isOpen_ball).mem_nhds
      ⟨z₀, hz₀, hG₀⟩)
  have hexists : ∀ᶠ n in atTop, ∃ q, q ∉ Pmn n ∪ Ppn n ∧ ‖vn n q - c₀‖ < ρ₁ ∧
      un n q ∈ G '' ball 0 R₂ := by
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hev
    filter_upwards [hpa] with n hn
    obtain ⟨q, ⟨hqv, hqu⟩, -⟩ := hab hn hpb.self_of_nhds
    rw [DeformationData.deform_zero, StripCover.IsStripMap.completion_of_notMem hr₀P] at hqv
    obtain ⟨hqP, hqv'⟩ := (Set.ext_iff.1 ((hvn n).completion_fibre
      (hA.isStripMap.strip _ hr₀P)) q).1 hqv
    exact ⟨q, hqP, hqv'.symm ▸ hnear, hN₀ hqu⟩
  have hmargin : 0 < min (δ / 2) (ρ₁ - R₁ ^ m) := lt_min (half_pos hδ) (sub_pos.2 hpow)
  filter_upwards [hinj, hexists, hclose _ hmargin] with n hinjn ⟨q₀, hq₀P, hq₀v, hq₀u⟩ hcl
  set f := vn n
  set g := un n
  have hgc : Continuous g := (hA.curves n).continuous.1
  set P := Pmn n ∪ Ppn n
  set W := {q | q ∉ P ∧ ‖f q - c₀‖ < ρ₁ ∧ g q ∈ G '' ball 0 R₁}
  have hWo : IsOpen W := by
    have h1 : IsOpen (Pᶜ ∩ f ⁻¹' ball c₀ ρ₁) :=
      (hvn n).continuousOn.isOpen_inter_preimage (hvn n).finite.isClosed.isOpen_compl isOpen_ball
    convert h1.inter ((hGopen _ (ball_subset_closedBall.trans hR₁s) isOpen_ball).preimage hgc)
      using 1
    ext q
    simp [W, P, and_assoc, dist_eq_norm]
  have hWi : ∀ q ∈ W, q ∈ (𝓡∂ 2).interior (Xn n) := fun q ⟨hqP, hqv, _⟩ => by
    by_contra hb
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, not_not] at hb
    have hs := hstrip (f q) (mem_closedBall_iff_norm.2 hqv.le)
    rcases (hvn n).boundary q hb hqP with h | h
    · exact hs.1.ne' h
    · exact hs.2.ne h
  -- the points over a compact disc form a compact set
  set A := StripCover.completion f (Pmn n) (Ppn n) ⁻¹'
    (StripCover.toDisc '' closedBall c₀ ρ₁)
  have hdisc : ContinuousOn StripCover.toDisc (closedBall c₀ ρ₁) := fun ζ hζ => by
    have h : ContinuousAt StripCover.toDisc ζ := ContinuousAt.div (by fun_prop) (by fun_prop)
      (StripCover.exp_add_I_ne_zero (Ioo_subset_Icc_self (hstrip ζ hζ)))
    exact h.continuousWithinAt
  have hAcl : IsClosed A :=
    ((isCompact_closedBall _ _).image_of_continuousOn hdisc).isClosed.preimage
      (hvn n).continuous_completion
  have hAmem : ∀ q, q ∈ A ↔ q ∉ P ∧ ‖f q - c₀‖ ≤ ρ₁ := fun q => by
    refine ⟨fun ⟨ζ, hζ, hq⟩ => ?_, fun ⟨hqP, hqv⟩ => ⟨f q, mem_closedBall_iff_norm.2 hqv,
      (StripCover.IsStripMap.completion_of_notMem hqP).symm⟩⟩
    obtain ⟨h1, h2⟩ := (Set.ext_iff.1 ((hvn n).completion_fibre
      (Ioo_subset_Icc_self (hstrip ζ hζ))) q).1 hq.symm
    exact ⟨h1, by rw [show f q = ζ from h2]; exact mem_closedBall_iff_norm.1 hζ⟩
  have hinW : ∀ q ∈ A, ∀ z ∈ ball (0 : ℂ) R₁, g q = G z → q ∈ W := fun q hq z hz hqz => by
    obtain ⟨hqP, hqv⟩ := (hAmem q).1 hq
    refine ⟨hqP, ?_, z, hz, hqz.symm⟩
    have h1 := (hcl q hqP z (ball_subset_closedBall hz) hqv hqz).trans_le (min_le_right _ _)
    calc ‖f q - c₀‖ ≤ ‖f q - (c₀ + z ^ m)‖ + ‖z ^ m‖ :=
          le_of_eq_of_le (congrArg norm (by ring)) (norm_add_le _ _)
      _ < ρ₁ - R₁ ^ m + R₁ ^ m := add_lt_add_of_lt_of_le h1 (by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1
            (ball_subset_closedBall hz)) m)
      _ = ρ₁ := sub_add_cancel _ _
  have hWA : ∀ q ∈ W, q ∈ A := fun q hq => (hAmem q).2 ⟨hq.1, hq.2.1.le⟩
  -- it is constant on no open set
  have hnc : ∀ q ∈ W, ¬ ∀ᶠ r in 𝓝 q, g r = g q := by
    intro q hq hconst
    obtain ⟨z, hz, hqz⟩ := hq.2.2
    set S := {r | r ∈ W ∧ ∀ᶠ s in 𝓝 r, g s = g q}
    have hSo : IsOpen S := hWo.inter isOpen_setOfPred_eventually_nhds
    have hScl : IsClosed S := by
      refine isClosed_iff_nhds.2 fun r hr => ?_
      have hrc : r ∈ closure S := mem_closure_iff_nhds.2 hr
      have hrA : r ∈ A := hAcl.closure_subset
        (closure_mono (fun s hs => hWA s hs.1) hrc)
      have hgr : g r = g q := (isClosed_singleton (x := g q)).closure_subset
        (hgc.continuousAt.continuousWithinAt.mem_closure hrc fun s hs => hs.2.self_of_nhds)
      have hrW : r ∈ W := hinW r hrA z hz (hgr.trans hqz.symm)
      rcases eventually_eq_or_isSimple (hA.embeddeds n) (hJn n) (hWi r hrW) with hrc' | ⟨hne, -⟩
      · exact ⟨hrW, hrc'.mono fun s hs => hs.trans hgr⟩
      · obtain ⟨M, hM, hMo, hrM⟩ := _root_.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hne)
        obtain ⟨s, hsM, hs⟩ := hr M (hMo.mem_nhds hrM)
        by_cases hsr : s = r
        · exact hsr ▸ hs
        · exact absurd (hs.2.self_of_nhds.trans hgr.symm) (hM hsM hsr).1
    obtain ⟨p, hpc, hp⟩ := (hA.curves n).branchedCover.1 q
    have hpS : p ∈ S := IsClopen.connectedComponent_subset (s := S) ⟨hScl, hSo⟩ ⟨hq, hconst⟩ hpc
    exact hpS.1.1 (.inl hp)
  have hloc : ∀ q ∈ W, (∀ᶠ r in 𝓝[≠] q, g r ≠ g q ∧ DomainCount.IsSimple g r) ∧
      ∀ M ∈ 𝓝 q, g '' M ∈ 𝓝 (g q) := fun q hq =>
    (eventually_eq_or_isSimple (hA.embeddeds n) (hJn n) (hWi q hq)).resolve_left (hnc q hq)
  -- the compact piece and its bad values
  set K := A ∩ g ⁻¹' (G '' closedBall 0 R₂)
  have hK : IsCompact K := (hAcl.inter (((isCompact_closedBall _ _).image_of_continuousOn
    (hGc.mono hR₂s)).isClosed.preimage hgc)).isCompact
  have hKW : K ⊆ W := by
    rintro q ⟨hqA, z, hz, hqz⟩
    exact hinW q hqA z (closedBall_subset_ball hR₂₁ hz) hqz.symm
  set bad := {q | q ∈ K ∧ ¬ DomainCount.IsSimple g q}
  have hbad : bad.Finite := by
    obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover
      (fun q => {r | r = q ∨ DomainCount.IsSimple g r}) fun q hq => by
        filter_upwards [eventually_nhdsWithin_iff.1 (hloc q (hKW hq)).1] with r hr
        exact or_iff_not_imp_left.2 fun hrq => (hr hrq).2
    refine t.finite_toSet.subset fun q hq => ?_
    obtain ⟨q', hq', rfl | hs⟩ := mem_iUnion₂.1 (hcov hq.1)
    · exact hq'
    · exact absurd hs hq.2
  set F := (L ∘ g) '' bad
  have hF : F.Finite := hbad.image _
  set B := ball (0 : ℂ) R₂ \ F
  have hBpre : IsPreconnected B := by
    have h1 := DiscHomogeneous.isPreconnected_ball_diff
      (hF.preimage (f := fun z : ℂ => (R₂ : ℂ) * z)
        (mul_right_injective₀ (by exact_mod_cast hR₂.ne')).injOn)
    convert h1.image (fun z : ℂ => (R₂ : ℂ) * z) (by fun_prop) using 1
    ext z
    have hR₂c : (R₂ : ℂ) ≠ 0 := by exact_mod_cast hR₂.ne'
    constructor
    · rintro ⟨hz, hzF⟩
      refine ⟨z / R₂, ⟨?_, by rwa [mem_preimage, mul_div_cancel₀ _ hR₂c]⟩,
        mul_div_cancel₀ _ hR₂c⟩
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hR₂.le,
        div_lt_one hR₂]
      exact mem_ball_zero_iff.1 hz
    · rintro ⟨a, ⟨ha, haF⟩, rfl⟩
      refine ⟨?_, haF⟩
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR₂.le]
      exact mul_lt_of_lt_one_right hR₂ (mem_ball_zero_iff.1 ha)
  have hBs : B ⊆ ϑ.source := fun z hz => hR₂s (ball_subset_closedBall hz.1)
  have hsimple : ∀ q ∈ K, g q ∈ G '' B → K ∈ 𝓝 q ∧ DomainCount.IsSimple g q := by
    rintro q hq ⟨z, hz, hqz⟩
    refine ⟨?_, ?_⟩
    · filter_upwards [hWo.mem_nhds (hKW hq), hgc.continuousAt.preimage_mem_nhds
        ((hGopen _ (ball_subset_closedBall.trans hR₂s) isOpen_ball).mem_nhds
          ⟨z, hz.1, hqz⟩)] with r hrW ⟨a, ha, har⟩
      exact ⟨hWA r hrW, a, ball_subset_closedBall ha, har⟩
    · by_contra hs
      refine hz.2 ⟨q, ⟨hq, hs⟩, ?_⟩
      show L (g q) = z
      rw [← hqz, hLG z (hBs hz)]
  -- one point over one value
  obtain ⟨z₁, hz₁U, hz₁F⟩ : ∃ z ∈ U₀, z ∉ F :=
    (((infinite_of_mem_nhds z₀ (hU₀o.mem_nhds hz₀U)).sdiff hF).nonempty)
  have hz₁ : z₁ ∈ ball (0 : ℂ) R₂ := (hU₀ hz₁U).1
  have hfin : ∀ z, (K ∩ g ⁻¹' {G z}).Finite := fun z => DomainCount.finite_fibre hK hgc
    fun q hq hqz => (hloc q (hKW hq)).1.mono fun r hr => hqz ▸ hr.1
  have hle : (K ∩ g ⁻¹' {G z₁}).ncard ≤ 1 := by
    refine (ncard_le_one_iff (hfin z₁)).2 fun {q q'} hq hq' => ?_
    have hsheet : ∀ p ∈ K, g p = G z₁ →
        p ∈ {q | q ∉ P ∧ ‖f q - (c₀ + z₀ ^ m)‖ < δ ∧ g q ∈ N} := fun p hp hpz => by
      obtain ⟨hpP, hpv⟩ := (hAmem p).1 hp.1
      have h1 := (hcl p hpP z₁ (closedBall_subset_closedBall hR₂₁.le
        (ball_subset_closedBall hz₁)) hpv hpz).trans_le (min_le_left _ _)
      have h2 := mem_ball_iff_norm.1 (hU₀ hz₁U).2.2
      refine ⟨hpP, ?_, by rw [hpz]; exact (hU₀ hz₁U).2.1⟩
      calc ‖f p - (c₀ + z₀ ^ m)‖
          ≤ ‖f p - (c₀ + z₁ ^ m)‖ + ‖c₀ + z₁ ^ m - (c₀ + z₀ ^ m)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 h2
        _ = δ := add_halves δ
    exact hinjn (hsheet q hq.1 hq.2) (hsheet q' hq'.1 hq'.2) (hq.2.trans hq'.2.symm)
  have hz₁B : z₁ ∈ B := ⟨hz₁, hz₁F⟩
  have hcount : ∀ z ∈ B, (K ∩ g ⁻¹' {G z}).ncard = (K ∩ g ⁻¹' {G z₁}).ncard := fun z hz =>
    DomainCount.ncard_preimage_eq hK hgc (hBpre.image G (hGc.mono hBs)) hsimple
      ⟨z, hz, rfl⟩ ⟨z₁, hz₁B, rfl⟩
  -- every open set of the disc holds a good value
  have hgen : ∀ z ∈ ball (0 : ℂ) R₂, ∀ O ∈ 𝓝 (G z), ∃ a ∈ B, G a ∈ O := fun z hz O hO => by
    obtain ⟨a, ha, haF⟩ := (((infinite_of_mem_nhds z (inter_mem (isOpen_ball.mem_nhds hz)
      ((hGc.continuousAt (ϑ.open_source.mem_nhds
        (hR₂s (ball_subset_closedBall hz)))).preimage_mem_nhds hO))).sdiff hF).nonempty)
    exact ⟨a, ⟨ha.1, haF⟩, ha.2⟩
  set W₂ := W ∩ g ⁻¹' (G '' ball 0 R₂)
  have hW₂o : IsOpen W₂ :=
    hWo.inter ((hGopen _ (ball_subset_closedBall.trans hR₂s) isOpen_ball).preimage hgc)
  have hW₂K : ∀ q ∈ W₂, q ∈ K := fun q ⟨hq, z, hz, hqz⟩ =>
    ⟨hWA q hq, z, ball_subset_closedBall hz, hqz⟩
  have hone : ∀ z ∈ B, (K ∩ g ⁻¹' {G z}).ncard = 1 := fun z hz => by
    refine (hcount z hz).trans (le_antisymm hle ?_)
    obtain ⟨a, ha, hqa⟩ := hq₀u
    have hq₀A : q₀ ∈ A := (hAmem q₀).2 ⟨hq₀P, hq₀v.le⟩
    have hq₀W : q₀ ∈ W₂ := ⟨hinW q₀ hq₀A a (ball_subset_ball hR₂₁.le ha) hqa.symm, a, ha, hqa⟩
    obtain ⟨b, hbB, q, hqW, hqb⟩ := hgen a ha (g '' W₂)
      (by rw [hqa]; exact (hloc q₀ hq₀W.1).2 W₂ (hW₂o.mem_nhds hq₀W))
    rw [← hcount b hbB]
    exact (ncard_pos (hfin b)).2 ⟨q, hW₂K q hqW, hqb⟩
  set θ : Xn n → ℂ := fun q => L (g q)
  have hθ : ∀ q ∈ W₂, θ q ∈ ball (0 : ℂ) R₂ ∧ g q = G (θ q) := by
    rintro q ⟨-, z, hz, hqz⟩
    have : θ q = z := by
      show L (g q) = z
      rw [← hqz, hLG z (hR₂s (ball_subset_closedBall hz))]
    rw [this]
    exact ⟨hz, hqz.symm⟩
  have hinjθ : InjOn θ W₂ := by
    intro q hq q' hq' hqq
    by_contra hne
    obtain ⟨U, U', hU, hU', hqU, hq'U', hdisj⟩ := t2_separation hne
    obtain ⟨a, haB, haU, haU'⟩ := hgen (θ q) (hθ q hq).1 (g '' (W₂ ∩ U) ∩ g '' (W₂ ∩ U'))
      (inter_mem
        (by rw [← (hθ q hq).2]; exact (hloc q hq.1).2 _ ((hW₂o.inter hU).mem_nhds ⟨hq, hqU⟩))
        (by
          rw [hqq, ← (hθ q' hq').2]
          exact (hloc q' hq'.1).2 _ ((hW₂o.inter hU').mem_nhds ⟨hq', hq'U'⟩)))
    obtain ⟨p, ⟨hpW, hpU⟩, hpa⟩ := haU
    obtain ⟨p', ⟨hpW', hpU'⟩, hpa'⟩ := haU'
    obtain ⟨s, hs⟩ := ncard_eq_one.1 (hone a haB)
    have h1 : p ∈ K ∩ g ⁻¹' {G a} := ⟨hW₂K p hpW, hpa⟩
    have h2 : p' ∈ K ∩ g ⁻¹' {G a} := ⟨hW₂K p' hpW', hpa'⟩
    rw [hs, mem_singleton_iff] at h1 h2
    exact disjoint_left.1 hdisj hpU (h2.trans h1.symm ▸ hpU' : p ∈ U')
  have himage : θ '' W₂ = ball (0 : ℂ) R₂ := by
    refine Subset.antisymm (image_subset_iff.2 fun q hq => (hθ q hq).1) fun z hz => ?_
    have hzG : G z ∈ g '' K := by
      refine (hK.image hgc).isClosed.closure_subset (mem_closure_iff_nhds.2 fun O hO => ?_)
      obtain ⟨a, haB, haO⟩ := hgen z hz O hO
      obtain ⟨s, hs⟩ := ncard_eq_one.1 (hone a haB)
      obtain ⟨hsK, hsa⟩ : s ∈ K ∩ g ⁻¹' {G a} := by rw [hs]; exact mem_singleton s
      exact ⟨G a, haO, s, hsK, hsa⟩
    obtain ⟨q, hqK, hqz⟩ := hzG
    exact ⟨q, ⟨hKW hqK, z, hz, hqz.symm⟩,
      by show L (g q) = z; rw [hqz, hLG z (hR₂s (ball_subset_closedBall hz))]⟩
  have hθc : ContinuousOn θ W₂ := fun q hq => by
    refine (ContinuousAt.comp (g := L) ?_ hgc.continuousAt).continuousWithinAt
    rw [(hθ q hq).2]
    exact hLc _ (hR₂s (ball_subset_closedBall (hθ q hq).1))
  have hθo : IsOpenMap (W₂.domRestrict θ) := by
    refine IsOpenMap.of_nhds_le fun ⟨q, hq⟩ M hM => ?_
    rw [mem_map] at hM
    have h1 : {r | r ∈ W₂ ∧ θ r ∈ M} ∈ 𝓝 q := by
      have := (hW₂o.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨q, hq⟩).ge (image_mem_map hM)
      refine mem_of_superset this ?_
      rintro _ ⟨⟨r, hr⟩, hrM, rfl⟩
      exact ⟨hr, hrM⟩
    have h2 : G ⁻¹' (g '' {r | r ∈ W₂ ∧ θ r ∈ M}) ∈ 𝓝 (θ q) :=
      (hGc.continuousAt (ϑ.open_source.mem_nhds
        (hR₂s (ball_subset_closedBall (hθ q hq).1)))).preimage_mem_nhds
          (by rw [← (hθ q hq).2]; exact (hloc q hq.1).2 _ h1)
    filter_upwards [h2, isOpen_ball.mem_nhds (hθ q hq).1] with z ⟨r, ⟨hr, hrM⟩, hrz⟩ hz
    have : θ r = z := by
      show L (g r) = z
      rw [hrz, hLG z (hR₂s (ball_subset_closedBall hz))]
    exact this ▸ hrM
  have : Nonempty (Xn n) := ⟨q₀⟩
  set T := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinjθ.toPartialEquiv θ W₂) hθc hθo hW₂o
  have hTs : T.source = W₂ := rfl
  have hTt : T.target = ball (0 : ℂ) R₂ := himage
  refine ⟨T, hTt, fun q => ?_, fun q hq => ⟨hWi q hq.1, (hθ q hq).2⟩, ?_⟩
  · rw [hTs]
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · obtain ⟨⟨hqP, hqv, -⟩, z, hz, hqz⟩ := hq
      exact ⟨hqP, hqv, z, hz, hqz.symm⟩
    · obtain ⟨hqP, hqv, z, hz, hqz⟩ := hq
      exact ⟨⟨hqP, hqv, z, ball_subset_ball hR₂₁.le hz, hqz.symm⟩, z, hz, hqz.symm⟩
  -- immersed
  have himm : ∀ e ∈ atlas (EuclideanHalfSpace 2) (Xn n), ∀ a : ℂ, 0 < a.im →
      ofComplex a ∈ e.target → param e a ∈ W₂ →
      ContDiffAt ℝ ∞ (fun b => θ (param e b)) a ∧
        Function.Bijective (fderiv ℝ (fun b => θ (param e b)) a) := by
    intro e he a ha hat hq
    set q := param e a
    set s := {b : ℂ | 0 < b.im ∧ ofComplex b ∈ e.target}
    have hso : IsOpen s :=
      (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e)
    have hcurve := (hA.curves n).isSurfaceCurveOn_param (hJn n) he
    have hloc' := CauchyTransform.isCurveAt_chart hcurve (show a ∈ s from ⟨ha, hat⟩)
    set c' := chartAt ℂ (g q)
    have hqc : g q ∈ c.source := by
      rw [(hθ q hq).2]
      exact hGs _ (hR₂s (ball_subset_closedBall (hθ q hq).1))
    have hpc : ContinuousAt (param e) a :=
      (continuousOn_param e).continuousAt ((isOpen_preimage_target e).mem_nhds hat)
    have hUmem : param e ⁻¹' W₂ ∩ s ∩ (g ∘ param e) ⁻¹' c'.source ∈ 𝓝 a :=
      inter_mem (inter_mem (hpc.preimage_mem_nhds (hW₂o.mem_nhds hq)) (hso.mem_nhds ⟨ha, hat⟩))
        ((hgc.continuousAt.comp hpc).preimage_mem_nhds
          (c'.open_source.mem_nhds (mem_chart_source ℂ _)))
    have hinj' : InjOn (⇑c' ∘ g ∘ param e) (param e ⁻¹' W₂ ∩ s ∩ (g ∘ param e) ⁻¹' c'.source) := by
      rintro b ⟨⟨hb, hbs⟩, hbc⟩ b' ⟨⟨hb', hbs'⟩, hbc'⟩ hbb
      have h1 : g (param e b) = g (param e b') := c'.injOn hbc hbc' hbb
      have h2 : param e b = param e b' := hinjθ hb hb' (congrArg L h1)
      rw [← coord_param e (z := b) ⟨hbs.1.le, hbs.2⟩, h2, coord_param e ⟨hbs'.1.le, hbs'.2⟩]
    have hd := CauchyTransform.fderiv_ne_zero_of_injOn hloc' hUmem hinj'
    have hbij := (CauchyTransform.eventually_bijective_of_ne hloc').self_of_nhds hd
    have hθa := hθ q hq
    have hsmooth : ContDiffAt ℝ ∞ (fun b => θ (param e b)) a := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g ∘ param e) a :=
        (hcurve.smooth a ⟨ha, hat⟩).contMDiffAt (hso.mem_nhds ⟨ha, hat⟩)
      have h2 : ContDiffAt ℝ ∞ (⇑c ∘ g ∘ param e) a := contMDiffAt_iff_contDiffAt.1
        ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hqc).comp a h1)
      have ht : (⇑c ∘ g ∘ param e) a ∈ ϑ.target := by
        show c (g q) ∈ ϑ.target
        rw [hθa.2, c.right_inv (hGt _ (hR₂s (ball_subset_closedBall hθa.1)))]
        exact ϑ.map_source (hR₂s (ball_subset_closedBall hθa.1))
      exact (hc.smooth_symm.contDiffAt (ϑ.open_target.mem_nhds ht)).comp a h2
    refine ⟨hsmooth, ?_⟩
    have hGd : DifferentiableAt ℝ (⇑c' ∘ G) (θ q) := by
      have hts := hR₂s (ball_subset_closedBall hθa.1)
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ G (θ q) :=
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_target.mem_nhds (hGt _ hts))).comp (θ q)
            (contMDiffAt_iff_contDiffAt.2 (hc.smooth.contDiffAt (ϑ.open_source.mem_nhds hts)))
      exact (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas _) (by rw [← hθa.2]; exact mem_chart_source ℂ _)).comp
          (θ q) h1)).differentiableAt (by simp)
    have hev : (⇑c' ∘ g ∘ param e) =ᶠ[𝓝 a] (⇑c' ∘ G) ∘ fun b => θ (param e b) := by
      filter_upwards [hpc.preimage_mem_nhds (hW₂o.mem_nhds hq)] with b hb
      exact congrArg c' (hθ _ hb).2
    have hinjd : Function.Injective (fderiv ℝ (fun b => θ (param e b)) a) := by
      intro v₁ v₂ hv
      refine hbij.1 ?_
      show fderiv ℝ (⇑c' ∘ g ∘ param e) a v₁ = fderiv ℝ (⇑c' ∘ g ∘ param e) a v₂
      rw [hev.fderiv_eq, fderiv_comp a hGd (hsmooth.differentiableAt (by simp))]
      exact congrArg (fderiv ℝ (⇑c' ∘ G) (θ q)) hv
    exact ⟨hinjd, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (fun b => θ (param e b)) a).toLinearMap)).1 hinjd⟩
  refine ⟨himm, fun z hz => ?_⟩
  set q := T.symm z
  have hq : q ∈ W₂ := T.map_target (hTt.symm ▸ hz)
  set e := chartAt (EuclideanHalfSpace 2) q
  have he : e ∈ atlas (EuclideanHalfSpace 2) (Xn n) := chart_mem_atlas _ q
  have hqe : q ∈ e.source := mem_chart_source _ q
  set a := coord e q
  have ha : 0 < a.im := (coord_im_nonneg e q).lt_of_ne' fun h => by
    have hi := hWi q hq.1
    rw [← ModelWithCorners.compl_boundary] at hi
    exact hi ((coord_im_eq_zero_iff he hqe).1 h)
  have hat : ofComplex a ∈ e.target := (coord_mem_half e hqe).2
  have hpa : param e a = q := param_coord e hqe
  obtain ⟨h1, h2⟩ := himm e he a ha hat (by rw [hpa]; exact hq)
  have hst : HasStrictFDerivAt (fun b => θ (param e b))
      ((LinearEquiv.ofBijective (fderiv ℝ (fun b => θ (param e b)) a).toLinearMap
        h2).toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) a :=
    (h1.hasStrictFDerivAt (by simp)).congr_fderiv (by ext; rfl)
  set Θ := hst.toOpenPartialHomeomorph (fun b => θ (param e b))
  have hΘ : (Θ : ℂ → ℂ) = fun b => θ (param e b) := hst.toOpenPartialHomeomorph_coe
  have haΘ : a ∈ Θ.source := hst.mem_toOpenPartialHomeomorph_source
  have hΘa : Θ a = z := by
    rw [hΘ]
    show θ (param e a) = z
    rw [hpa]
    exact T.right_inv (hTt.symm ▸ hz)
  have hzt : z ∈ Θ.target := hΘa ▸ Θ.map_source haΘ
  have hΘsa : Θ.symm z = a := by rw [← hΘa, Θ.left_inv haΘ]
  have hsymm : ContDiffAt ℝ ∞ Θ.symm z :=
    Θ.contDiffAt_symm hzt (f₀' := (LinearEquiv.ofBijective
      (fderiv ℝ (fun b => θ (param e b)) a).toLinearMap h2).toContinuousLinearEquiv)
      (by rw [hΘsa, hΘ]; exact hst.hasFDerivAt) (by rw [hΘsa, hΘ]; exact h1)
  have hs : {b : ℂ | 0 < b.im ∧ ofComplex b ∈ e.target} ∈ 𝓝 a :=
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_preimage_target e)).mem_nhds ⟨ha, hat⟩
  have hf : ContDiffAt ℝ ∞ (fun b => f (param e b)) a :=
    (((((hvn n).holomorphic e he).analyticAt hs)).contDiffAt (n := ∞)).restrict_scalars ℝ
  have hnear : ∀ᶠ z' in 𝓝 z, T.symm z' = param e (Θ.symm z') := by
    have hmem : ∀ᶠ z' in 𝓝 z, param e (Θ.symm z') ∈ W₂ := by
      refine (ContinuousAt.comp (g := param e) ?_ (Θ.continuousAt_symm hzt)).preimage_mem_nhds
        (hW₂o.mem_nhds ?_)
      · rw [hΘsa]
        exact (continuousOn_param e).continuousAt ((isOpen_preimage_target e).mem_nhds hat)
      · show param e (Θ.symm z) ∈ W₂
        rw [hΘsa, hpa]
        exact hq
    filter_upwards [hmem, Θ.open_target.mem_nhds hzt] with z' hz' hzt'
    have h3 : θ (param e (Θ.symm z')) = z' := by
      have := Θ.right_inv hzt'
      rwa [hΘ] at this
    exact (congrArg T.symm h3.symm).trans (T.left_inv hz')
  exact (((show ContDiffAt ℝ ∞ (fun b => f (param e b)) (Θ.symm z) by
    rw [hΘsa]; exact hf).comp z hsymm).congr_of_eventuallyEq
    (hnear.mono fun z' h => congrArg f h)).contDiffWithinAt

end IsEmbeddedApproximationOn

end BorderedFloer.Strips
