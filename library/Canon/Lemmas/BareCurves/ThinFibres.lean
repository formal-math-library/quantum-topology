/-
The fibres of limits of nearly holomorphic maps.
-/
import Canon.Lemmas.BareCurves.HolomorphicEmbedding
import Canon.Lemmas.BareCurves.Invariance
import Canon.Lemmas.BareCurves.LimitArea

/-!
# The fibres of limits of nearly holomorphic maps

A limit of nearly holomorphic maps is continuous only, and it may be constant on a continuum.  But
almost all of its fibres, for the limit of the areas, are totally disconnected.

## Main results

* `BareCurves.IsNearlyHolomorphic.isTameMap`: the area bounds the energy.
* `BareCurves.IsLimitArea.exists_lines`: lines on which the limit has finite length.
* `BareCurves.IsLimitArea.ae_isTotallyDisconnected`: almost all fibres.
-/

open EuclideanHalfSpace Filter Manifold MeasureTheory Metric Set SkeinCount Topology
open FurtherProofs.OoguriVafa (partialDeriv)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V} {L : Set X}
  {u : BareMap L}

/-- The energy of a nearly complex pair of vectors. -/
private theorem sq_norm_add_sq_norm_le_apply {f : E [⋀^Fin 2]→L[ℝ] ℝ} {D : E →L[ℝ] V}
    {A : E →L[ℝ] E} {M : ℝ} (hM : 0 ≤ M) (hA : ∀ v, A (A v) = -v)
    (hD : ∀ v, ‖D v‖ ^ 2 ≤ M * f ![v, A v]) {a b : E} (h0 : 0 ≤ f ![b, A b])
    (h1 : 4 * f ![a - A b, A (a - A b)] ≤ f ![b, A b]) (h2 : f ![b, A b] ≤ 4 * f ![b, a]) :
    0 ≤ f ![b, a] ∧ ‖D a‖ ^ 2 + ‖D b‖ ^ 2 ≤ 14 * M * f ![b, a] := by
  have h3 : ‖D (A b)‖ ^ 2 ≤ M * f ![b, A b] := by
    refine (hD _).trans_eq ?_
    rw [hA, apply_two_neg, ← apply_two_swap]
  have h4 : ‖D a‖ ^ 2 ≤ (‖D (A b)‖ + ‖D (a - A b)‖) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) (le_trans (le_of_eq ?_) (norm_add_le _ _)) 2
    rw [← map_add, add_sub_cancel]
  have h5 := mul_le_mul_of_nonneg_left h1 hM
  have h6 := mul_le_mul_of_nonneg_left h2 hM
  refine ⟨by linarith, ?_⟩
  nlinarith [hD (a - A b), hD b, sq_nonneg (‖D (A b)‖ - ‖D (a - A b)‖)]

/-- **The area of a nearly holomorphic map** bounds its energy. -/
theorem IsNearlyHolomorphic.isTameMap (hu : IsNearlyHolomorphic σ J u)
    (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J) (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ p, ∀ v : TangentSpace 𝓘(ℝ, E) (u.toFun p),
      ‖(show V from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (u.toFun p) v)‖ ^ 2 ≤
        M * σ.toFun (u.toFun p) ![v, J _ v]) : IsTameMap σ u w (14 * M) := by
  have key (p : u.carrier) : 0 ≤ areaDensity σ u p ∧ ‖partialDeriv (w ∘ u.toFun) 0 p‖ ^ 2 +
      ‖partialDeriv (w ∘ u.toFun) 1 p‖ ^ 2 ≤ 14 * M * areaDensity σ u p := by
    have hm : areaDensity σ u p = σ.toFun (u.toFun p)
        ![mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 1 (1 : ℝ)),
          mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single 0 (1 : ℝ))] :=
      congrArg (σ.toFun (u.toFun p)) (funext fun i => by fin_cases i <;> rfl)
    have hfd (j : Fin 2) : partialDeriv (w ∘ u.toFun) j p = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) w (u.toFun p)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p (EuclideanSpace.single j (1 : ℝ))) :=
      DFunLike.congr_fun (mfderiv_comp p ((hw _).mdifferentiableAt (by simp))
        ((hu.1 _).mdifferentiableAt (by simp))) _
    rw [hm, hfd, hfd]
    exact sq_norm_add_sq_norm_le_apply (E := E) (V := V) hM
      (fun v => DFunLike.congr_fun (hJ.comp_self _) v) (h p) (apply_nonneg_of_isTamed σ ht _ _)
        (hu.apply_frame p).1 (hu.apply_frame p).2
  exact ⟨hu.1, fun p => (key p).1, fun p => (key p).2⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] {P : Finset u.carrier}
  {μ : Measure u.carrier}

/-- **Lines of finite length**: in a chart near an inner point the limit of nearly holomorphic maps
has finite length on a dense set of lines in both directions. -/
theorem IsLimitArea.exists_lines [(nearly σ J u P).NeBot] (h : IsLimitArea σ J u P μ)
    (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : IsAlmostComplexStructure J) (ht : σ.IsTamed J)
    {p : u.carrier} (hp : p ∈ (𝓡∂ 2).interior u.carrier) (hpP : p ∉ P) :
    ∃ z₀ : ℝ × ℝ, ∃ r > 0, edgePoint (chartAt (EuclideanHalfSpace 2) p) z₀ = p ∧
      (∀ z ∈ closedBall z₀ r, 0 < z.1 ∧ z ∈ edgeDomain (chartAt (EuclideanHalfSpace 2) p)) ∧
      ∀ a b, a < b →
        (Icc a b ⊆ closedBall z₀.1 r → ∃ t ∈ Icc a b, BoundedVariationOn (fun s => w (u.toFun
          (edgePoint (chartAt (EuclideanHalfSpace 2) p) (t, s)))) (closedBall z₀.2 r)) ∧
        (Icc a b ⊆ closedBall z₀.2 r → ∃ t ∈ Icc a b, BoundedVariationOn (fun s => w (u.toFun
          (edgePoint (chartAt (EuclideanHalfSpace 2) p) (s, t)))) (closedBall z₀.1 r)) := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨K, hK, hKu⟩ := exists_compact_superset (isCompact_range u.continuous_toFun)
  obtain ⟨M, hM, hMK⟩ := exists_forall_abs_le σ hJ ht hw hK
  have ha := h.eventually_area_le
  obtain ⟨h0, ν, hν, -⟩ := h
  set c := chartAt (EuclideanHalfSpace 2) p with hcp
  have hca : c ∈ atlas (EuclideanHalfSpace 2) u.carrier := chart_mem_atlas _ p
  -- a square round the point
  obtain ⟨z₀, hz₀c, hz₀⟩ := exists_edgePoint_eq (mem_chart_source (EuclideanHalfSpace 2) p)
  have hz₀0 : 0 < z₀.1 := (edgePoint_mem_interior_iff hca hz₀c).1 (hz₀ ▸ hp)
  set D : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ ofComplex ⟨-z.2, z.1⟩ ∈ c.target}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_fst).inter
    (c.open_target.preimage continuous_edge)
  have hDc : ContinuousOn (edgePoint c) D := fun z hz =>
    (continuousAt_edgePoint ⟨hz.1.le, hz.2⟩).continuousWithinAt
  obtain ⟨r, hr, hrD⟩ := nhds_basis_closedBall.mem_iff.1 ((hDc.isOpen_inter_preimage hD
    P.finite_toSet.isClosed.isOpen_compl).mem_nhds ⟨⟨hz₀0, hz₀c.2⟩, by
      rw [mem_preimage, hz₀]
      exact hpP⟩)
  set Q := edgePoint c '' closedBall z₀ r
  have hQ : IsClosed Q := ((isCompact_closedBall _ _).image_of_continuousOn
    (hDc.mono (hrD.trans inter_subset_left))).isClosed
  have hQP : ∀ p ∈ Q, p ∉ P := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hrD hz).2
  have hr2 : closedBall z₀ (r / 2) ⊆ ball z₀ r := closedBall_subset_ball (half_lt_self hr)
  have hb : ∀ z ∈ ball z₀ r, z ∈ D ∧ edgePoint c z ∈ Q := fun z hz =>
    ⟨(hrD (ball_subset_closedBall hz)).1, z, ball_subset_closedBall hz, rfl⟩
  -- the near maps in the square
  let f (q : Σ v : BareMap L, u.carrier → v.carrier) (z : ℝ × ℝ) : V :=
    w (q.1.toFun (q.2 (edgePoint c z)))
  have hid : Tendsto (fun q : Σ v : BareMap L, u.carrier → v.carrier => (⟨q.1, q.2⟩ :
    Σ v : BareMap L, u.carrier → v.carrier)) (nearly σ J u P) (u.exactApproach P) := inf_le_left
  have h1 : TendstoUniformlyOn f (fun z => w (u.toFun (edgePoint c z))) (nearly σ J u P)
      (closedBall z₀ r) := tendstoUniformlyOn_iff.2 fun ε hε => by
    filter_upwards [eventually_isHolomorphic_and_dist_lt hid hQ hQP isOpen_univ
      hw.continuous.continuousOn (mapsTo_univ _ _) hε] with q hq z hz
    exact (hq.2 _ ⟨z, hz, rfl⟩).2
  have h2 : ∀ᶠ q in nearly σ J u P, ContDiffOn ℝ 1 (f q) (ball z₀ r) ∧
      ∀ v ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)), ∫⁻ z in closedBall z₀ (r / 2),
        ENNReal.ofReal (‖fderiv ℝ (f q) z v‖ ^ 2) ≤
          ENNReal.ofReal (14 * M * (μ.real univ + 1)) := by
    have hQ' : IsOpen Qᶜ ∧ ↑P ⊆ Qᶜ := ⟨hQ.isOpen_compl, fun p hp hpQ => hQP p hpQ hp⟩
    filter_upwards [eventually_isNearlyHolomorphic, ha, eventually_forall_toFun_mem hid
      isOpen_interior fun p => hKu ⟨p, rfl⟩, hid.eventually (mem_iInf_of_mem Qᶜ (mem_iInf_of_mem hQ'
        (mem_iInf_of_mem univ (mem_iInf_of_mem ⟨isOpen_univ, fun _ => mem_univ _⟩
          (mem_principal_self _)))))] with q hq hqa hqK hqO
    obtain ⟨O, hO, hOo, hOh⟩ := hqO.1
    rw [compl_compl] at hO
    have hpO : p ∈ O := hO ⟨z₀, mem_closedBall_self hr.le, hz₀⟩
    refine ⟨?_, fun v hv => ?_⟩
    · have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (edgePoint c) (ball z₀ r) :=
        (contMDiffOn_edgePoint (IsManifold.subset_maximalAtlas hca)).mono fun z hz =>
          ⟨(hb z hz).1.1.le, (hb z hz).1.2⟩
      exact (((hw.comp hq.1).comp_contMDiffOn ((contMDiffOn_of_isHolomorphic hOo hOh).1.comp h2
        fun z hz => hO (hb z hz).2)).contDiffOn).of_le (by simp)
    · have h2 := (hq.isTameMap hJ ht hw hM fun p v =>
        (hMK _ (interior_subset (hqK p))).2 v).setLIntegral_edgePoint_le hw (by positivity)
          (hν q.1 hq) hOo hOh hpO isOpen_ball (isCompact_closedBall _ _) hr2 (fun z hz =>
            ⟨(hb z hz).1.1, ⟨(hb z hz).1.1.le, (hb z hz).1.2⟩, hO (hb z hz).2⟩)
              (f := fun _ => 1) continuous_const (fun _ => zero_le_one) hv
      simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h2
      refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
      gcongr
      exact (hν q.1 hq).real_univ.trans_le hqa
  have hr3 : closedBall z₀ (r / 2) ⊆ closedBall z₀ r := closedBall_subset_closedBall (by linarith)
  have hg : ContinuousOn (fun z => w (u.toFun (edgePoint c z))) (closedBall z₀ (r / 2)) :=
    (hw.continuous.comp u.continuous_toFun).comp_continuousOn
      (hDc.mono fun z hz => (hb z (hr2 hz)).1)
  refine ⟨z₀, r / 2, half_pos hr, hz₀, fun z hz => ?_, fun a b hab => ⟨fun hI => ?_, fun hI => ?_⟩⟩
  · have h3 := (hb z (hr2 hz)).1
    exact ⟨h3.1, h3.1.le, h3.2⟩
  · have h3 : Icc a b ×ˢ closedBall z₀.2 (r / 2) ⊆ closedBall z₀ (r / 2) :=
      (prod_mono_left hI).trans_eq (closedBall_prod_same _ _ _)
    rw [Real.closedBall_eq_Icc] at h3 ⊢
    exact exists_boundedVariationOn_of_tendstoUniformlyOn (f := f)
      (g := fun z => w (u.toFun (edgePoint c z))) hab isOpen_ball (h3.trans hr2)
      (h2.mono fun q hq => hq.1) ENNReal.ofReal_ne_top (h2.mono fun q hq =>
        (lintegral_mono_set h3).trans (hq.2 _ (by simp))) (hg.mono h3) (h1.mono (h3.trans hr3))
  · have h3 : closedBall z₀.1 (r / 2) ×ˢ Icc a b ⊆ closedBall z₀ (r / 2) :=
      (prod_mono_right hI).trans_eq (closedBall_prod_same _ _ _)
    rw [Real.closedBall_eq_Icc] at h3 ⊢
    exact exists_boundedVariationOn_of_tendstoUniformlyOn_swap (f := f)
      (g := fun z => w (u.toFun (edgePoint c z))) hab isOpen_ball (h3.trans hr2)
      (h2.mono fun q hq => hq.1) ENNReal.ofReal_ne_top (h2.mono fun q hq =>
        (lintegral_mono_set h3).trans (hq.2 _ (by simp))) (hg.mono h3) (h1.mono (h3.trans hr3))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- The coordinates `z` of the point `edgePoint c z` are continuous. -/
theorem exists_edgeCoordinates {S : Type} [TopologicalSpace S]
    (c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)) :
    ∃ κ : S → ℝ × ℝ, ContinuousOn κ c.source ∧ ∀ z ∈ edgeDomain c, κ (edgePoint c z) = z := by
  have h1 (i : Fin 2) : ContinuousOn (fun q => (c q).1 i) c.source :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val).comp_continuousOn
      c.continuousOn
  exact ⟨fun q => ((c q).1 0, -(c q).1 1), (h1 0).prodMk (h1 1).neg, fun z hz =>
    Prod.ext (congrArg Complex.im (toComplex_edgePoint hz))
      (neg_eq_iff_eq_neg.2 (congrArg Complex.re (toComplex_edgePoint hz)))⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
/-- **A connected set** with two points, one of them in a square, meets one of the given lines in
the square, if these are dense in both directions. -/
theorem exists_edgePoint_mem_of_isPreconnected {S : Type} [TopologicalSpace S] [T2Space S]
    {c : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} {z₀ : ℝ × ℝ} {r : ℝ}
    (hc : ∀ z ∈ closedBall z₀ r, 0 < z.1 ∧ z ∈ edgeDomain c) {T T' : Set ℝ}
    (hT : ∀ a b, a < b → Icc a b ⊆ closedBall z₀.1 r → (Ioo a b ∩ T).Nonempty)
    (hT' : ∀ a b, a < b → Icc a b ⊆ closedBall z₀.2 r → (Ioo a b ∩ T').Nonempty) {Z : Set S}
    (hZ : IsPreconnected Z) (hZ' : Z.Nontrivial) {z : ℝ × ℝ} (hz : z ∈ ball z₀ r)
    (hzZ : edgePoint c z ∈ Z) :
    ∃ z' ∈ closedBall z₀ r, edgePoint c z' ∈ Z ∧ (z'.1 ∈ T ∨ z'.2 ∈ T') := by
  obtain ⟨κ, hκc, hκ⟩ := exists_edgeCoordinates c
  -- a small square round the point
  obtain ⟨q, hq, hqz⟩ := hZ'.exists_ne (edgePoint c z)
  obtain ⟨δ, hδ, hδr, hδq⟩ : ∃ δ > 0, closedBall z δ ⊆ closedBall z₀ r ∧
      ∀ z' ∈ closedBall z δ, edgePoint c z' ≠ q := by
    have h1 : ContinuousAt (edgePoint c) z :=
      continuousAt_edgePoint (hc z (ball_subset_closedBall hz)).2
    obtain ⟨δ, hδ, h2⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
      (isOpen_ball.mem_nhds hz) (h1.eventually_ne hqz.symm))
    exact ⟨δ, hδ, fun z' hz' => ball_subset_closedBall (h2 hz').1, fun z' hz' => (h2 hz').2⟩
  have hB (x : ℝ × ℝ) (ρ : ℝ) : closedBall x ρ = Icc (x.1 - ρ) (x.1 + ρ) ×ˢ
      Icc (x.2 - ρ) (x.2 + ρ) := by
    rw [← Real.closedBall_eq_Icc, ← Real.closedBall_eq_Icc, closedBall_prod_same]
  have hz' := hB z δ ▸ mem_closedBall_self hδ.le
  have hI {t : ℝ} (ht : t ∈ Icc (z.1 - δ) (z.1 + δ)) : t ∈ closedBall z₀.1 r := by
    rw [hB, hB] at hδr
    rw [Real.closedBall_eq_Icc]
    exact (hδr (mk_mem_prod ht hz'.2)).1
  have hI' {t : ℝ} (ht : t ∈ Icc (z.2 - δ) (z.2 + δ)) : t ∈ closedBall z₀.2 r := by
    rw [hB, hB] at hδr
    rw [Real.closedBall_eq_Icc]
    exact (hδr (mk_mem_prod hz'.1 ht)).2
  -- its sides are on given lines
  obtain ⟨a, ha, haT⟩ := hT (z.1 - δ) z.1 (by linarith) fun t ht => hI ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨b, hb, hbT⟩ := hT z.1 (z.1 + δ) (by linarith) fun t ht => hI ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨a', ha', haT'⟩ := hT' (z.2 - δ) z.2 (by linarith) fun t ht =>
    hI' ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨b', hb', hbT'⟩ := hT' z.2 (z.2 + δ) (by linarith) fun t ht =>
    hI' ⟨by linarith [ht.1], ht.2⟩
  set R : Set (ℝ × ℝ) := Icc a b ×ˢ Icc a' b'
  have hR : R ⊆ closedBall z δ := by
    rw [hB]
    exact prod_mono (Icc_subset_Icc ha.1.le hb.2.le) (Icc_subset_Icc ha'.1.le hb'.2.le)
  have hU : IsOpen (c.source ∩ κ ⁻¹' (Ioo a b ×ˢ Ioo a' b')) :=
    hκc.isOpen_inter_preimage c.open_source (isOpen_Ioo.prod isOpen_Ioo)
  have hR' : IsClosed (edgePoint c '' R) := by
    refine ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn fun z' hz' => ?_).isClosed
    exact (continuousAt_edgePoint (hc z' (hδr (hR hz'))).2).continuousWithinAt
  have hmem {z' : ℝ × ℝ} (hz' : z' ∈ edgeDomain c) (hzR : z' ∈ Ioo a b ×ˢ Ioo a' b') :
      edgePoint c z' ∈ c.source ∩ κ ⁻¹' (Ioo a b ×ˢ Ioo a' b') :=
    ⟨edgePoint_mem_source hz', by rwa [mem_preimage, hκ _ hz']⟩
  by_contra! hno
  have h1 : Z ⊆ c.source ∩ κ ⁻¹' (Ioo a b ×ˢ Ioo a' b') ∪ (edgePoint c '' R)ᶜ := fun y hy => by
    by_cases hyR : y ∈ edgePoint c '' R
    · obtain ⟨z', hz', rfl⟩ := hyR
      have h1 := hno z' (hδr (hR hz')) hy
      refine Or.inl (hmem (hc z' (hδr (hR hz'))).2 ⟨⟨hz'.1.1.lt_of_ne ?_, hz'.1.2.lt_of_ne ?_⟩,
        hz'.2.1.lt_of_ne ?_, hz'.2.2.lt_of_ne ?_⟩)
      exacts [fun h => h1.1 (h ▸ haT), fun h => h1.1 (h ▸ hbT), fun h => h1.2 (h ▸ haT'),
        fun h => h1.2 (h ▸ hbT')]
    · exact Or.inr hyR
  obtain ⟨y, -, ⟨hy, hyR⟩, hy'⟩ := hZ _ _ hU hR'.isOpen_compl h1 ⟨_, hzZ,
    hmem (hc z (ball_subset_closedBall hz)).2 ⟨⟨ha.2, hb.1⟩, ha'.2, hb'.1⟩⟩
      ⟨q, hq, fun ⟨z', hz', h⟩ => hδq z' (hR hz') h⟩
  obtain ⟨z', hz', rfl⟩ := exists_edgePoint_eq hy
  rw [mem_preimage, hκ _ hz'] at hyR
  exact hy' ⟨z', prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hyR, rfl⟩

/-- A dense set of reals contains a countable one. -/
theorem exists_countable_inter_Ioo {G I : Set ℝ}
    (h : ∀ a b, a < b → Icc a b ⊆ I → ∃ t ∈ Icc a b, t ∈ G) :
    ∃ T ⊆ G, T.Countable ∧ ∀ a b, a < b → Icc a b ⊆ I → (Ioo a b ∩ T).Nonempty := by
  obtain ⟨T, hTG, hT, hG⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace G).exists_countable_dense_subset
  refine ⟨T, hTG, hT, fun a b hab hI => ?_⟩
  obtain ⟨a', ha, hb⟩ := exists_between hab
  obtain ⟨b', ha', hb'⟩ := exists_between hb
  obtain ⟨t, ht, htG⟩ := h a' b' ha' ((Icc_subset_Icc ha.le hb'.le).trans hI)
  exact mem_closure_iff.1 (hG htG) _ isOpen_Ioo ⟨ha.trans_le ht.1, ht.2.trans_lt hb'⟩

/-- **Almost all fibres** of a limit of nearly holomorphic maps are totally disconnected. -/
theorem IsLimitArea.ae_isTotallyDisconnected [(nearly σ J u P).NeBot] (h : IsLimitArea σ J u P μ)
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : IsAlmostComplexStructure J)
    (ht : σ.IsTamed J) (hL : IsClosed L) :
    ∀ᵐ p ∂μ, u.toFun p ∉ L → IsTotallyDisconnected (u.toFun ⁻¹' {u.toFun p}) := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) u.carrier
  -- near each inner point off `P`
  have key : ∀ p ∈ (𝓡∂ 2).interior u.carrier \ P, ∃ N ∈ 𝓝 p, ∃ A : Set u.carrier, μ A = 0 ∧
      ∀ q, u.toFun q ∉ L → ∀ Z ⊆ u.toFun ⁻¹' {u.toFun q}, IsPreconnected Z → Z.Nontrivial →
        (Z ∩ N).Nonempty → q ∈ A := by
    rintro p ⟨hp, hpP⟩
    obtain ⟨z₀, r, hr, hz₀, hc, hlines⟩ := h.exists_lines hw.contMDiff hJ ht hp hpP
    set c := chartAt (EuclideanHalfSpace 2) p
    obtain ⟨T, hT, hTc, hT'⟩ := exists_countable_inter_Ioo fun a b hab => (hlines a b hab).1
    obtain ⟨S, hS, hSc, hS'⟩ := exists_countable_inter_Ioo fun a b hab => (hlines a b hab).2
    refine ⟨edgePoint c '' ball z₀ r, ?_,
      (⋃ t ∈ T, u.toFun ⁻¹' ((fun s => u.toFun (edgePoint c (t, s))) '' closedBall z₀.2 r \ L)) ∪
      ⋃ t ∈ S, u.toFun ⁻¹' ((fun s => u.toFun (edgePoint c (s, t))) '' closedBall z₀.1 r \ L),
      ?_, ?_⟩
    · obtain ⟨κ, hκc, hκ⟩ := exists_edgeCoordinates c
      have hps := c.open_source.mem_nhds (mem_chart_source (EuclideanHalfSpace 2) p)
      have h1 : κ p = z₀ := by
        rw [← hz₀, hκ _ (hc _ (mem_closedBall_self hr.le)).2]
      have h2 : κ ⁻¹' ball z₀ r ∈ 𝓝 p := (hκc.continuousAt hps).preimage_mem_nhds (by
        rw [h1]
        exact ball_mem_nhds z₀ hr)
      filter_upwards [hps, h2] with q hq hq'
      obtain ⟨z, hz, rfl⟩ := exists_edgePoint_eq hq
      rw [mem_preimage, hκ _ hz] at hq'
      exact ⟨z, hq', rfl⟩
    · exact measure_union_null ((measure_biUnion_null_iff hTc).2 fun t ht' =>
        h.measure_preimage_eq_zero hw hJ ht hL (hT ht')) ((measure_biUnion_null_iff hSc).2
          fun t ht' => h.measure_preimage_eq_zero hw hJ ht hL (hS ht'))
    · rintro q hq Z hZq hZ hZ' ⟨_, hqZ, z, hz, rfl⟩
      obtain ⟨z', hz', hzZ, h1⟩ := exists_edgePoint_mem_of_isPreconnected hc hT' hS' hZ hZ' hz hqZ
      rw [← closedBall_prod_same] at hz'
      rcases h1 with h1 | h1
      · exact Or.inl (mem_iUnion₂.2 ⟨z'.1, h1, ⟨z'.2, hz'.2, hZq hzZ⟩, hq⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨z'.2, h1, ⟨z'.1, hz'.1, hZq hzZ⟩, hq⟩)
  choose! N hN A hA hbad using key
  obtain ⟨t, htP, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin fun p hp =>
    mem_nhdsWithin_of_mem_nhds (hN p hp)
  refine measure_mono_null (fun q hq => ?_) ((measure_biUnion_null_iff htc).2 fun p hp =>
    hA p (htP hp))
  simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp, IsTotallyDisconnected, not_forall,
    not_subsingleton_iff] at hq
  obtain ⟨hqL, Z, hZq, hZ, hZ'⟩ := hq
  -- the continuum has an inner point off `P`
  obtain ⟨y, hy, hyP⟩ := (hZ.infinite_of_nontrivial hZ').exists_notMem_finset P
  have hyi : y ∈ (𝓡∂ 2).interior u.carrier := by
    by_contra hyi
    rw [← mem_compl_iff, (𝓡∂ 2).compl_interior] at hyi
    exact hqL (hZq hy ▸ u.mapsTo_boundary hyi)
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (hcov ⟨hyi, hyP⟩)
  exact mem_iUnion₂.2 ⟨p, hp, hbad p (htP hp) q hqL Z hZq hZ hZ' ⟨y, hy, hyp⟩⟩

end BareCurves
