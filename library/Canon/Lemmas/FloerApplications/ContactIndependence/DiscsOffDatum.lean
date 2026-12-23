/-
Discs of a diagram off the disc at which a placed connected sum is formed.
-/
import Canon.Lemmas.FloerApplications.Based.Stab.GlueDomain
import Canon.Lemmas.FloerApplications.ContactIndependence.PlacedClasses
import Canon.Lemmas.FloerApplications.ContactIndependence.PlacedPair
import Canon.Lemmas.FloerApplications.Sutured.Split.Cross
import Canon.Lemmas.FloerAnalysis.BP.PairCharts
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts
import Canon.Lemmas.FurtherProofs.NeckTriangles.PushOff
import Canon.Lemmas.Sutured.Moves.StabilisationAdmissible

/-!
# Discs off the datum of a stabilisation

Let the surface of a diagram of genus at least two be summed with a torus at a disc.  Every class of
discs of the sum between generators `x × {c}` and `y × {c}` is, up to a multiple of the surface,
that of `u × {c}` for a disc `u` of the diagram whose points stay off the disc.  For a class of the
diagram with multiplicity zero on the disc has such a representative, and as two circles that cross
once bound nothing, every region of the sum meets the old surface.

## Main results

* `Supplements.ContactIndependence.closure_eq_univ_of_frontier_subset`: two circles of a pointed
  diagram that cross once bound nothing.
* `Supplements.ContactIndependence.IsAppendedPair.exists_mem_region`: the regions.
* `Supplements.ContactIndependence.exists_disk_notMem_disc`: the discs off the datum.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer FloerAnalysis
open FloerTheory.ConjugationDegree (carriesCurves_placedMap points_of_appendsCrossing)
open SymmetricProductSpace (points)

noncomputable section

namespace Supplements.ContactIndependence

section Surfaces

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- Near a point of one curve of a family the union of the family is this curve. -/
theorem eventually_mem_circleSet_iff [T2Space S] {d : ℕ} {c : Fin d → Circle → S}
    (hc : ∀ i, Continuous (c i)) (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    {i : Fin d} {x : S} (hx : x ∈ range (c i)) :
    ∀ᶠ y in 𝓝 x, y ∈ Manifold3.circleSet c ↔ y ∈ range (c i) := by
  have hev : ∀ k, ∀ᶠ y in 𝓝 x, k ≠ i → y ∉ range (c k) := fun k => by
    by_cases hk : k = i
    · exact Filter.Eventually.of_forall fun _ h => (h hk).elim
    · exact ((isCompact_range (hc k)).isClosed.isOpen_compl.eventually_mem
        fun h => disjoint_left.1 (hd hk) h hx).mono fun _ h _ => h
  filter_upwards [Filter.eventually_all.2 hev] with y hy
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨i, h⟩⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 h
  by_contra hyi
  exact hy k (fun e => hyi (e ▸ hk)) hk

/-- The frontier of a component of an open set is off this set. -/
theorem frontier_connectedComponentIn_subset [LocallyConnectedSpace S] {U : Set S} (hU : IsOpen U)
    (p : S) : frontier (connectedComponentIn U p) ⊆ Uᶜ := by
  intro z hz hzU
  obtain ⟨w, hwz, hwp⟩ := mem_closure_iff_nhds.1 hz.1 _
    (hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzU))
  refine hz.2 ?_
  rw [hU.connectedComponentIn.interior_eq, connectedComponentIn_eq hwp,
    ← connectedComponentIn_eq hwz]
  exact mem_connectedComponentIn hzU

variable [ChartedSpace ℂ S] [ChartedSpace ℂ S']

/-- **A constant point outside the image keeps the winding** of a disc that a partial
biholomorphism carries. -/
theorem hasWindingAt_of_points_eq [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S']
    {d d' : ℕ} {e : OpenPartialHomeomorph S S'} (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source)
    (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target) {c : S'} (hc : c ∉ e.target)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d')}
    (hu : ∀ z, ∀ q ∈ points (u z), q ∈ e.source)
    (hv : ∀ z, points (v z) = c ::ₘ (points (u z)).map e) {p : S} (hp : p ∈ e.source)
    (hbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → p ∉ points (u z)) {n : ℤ}
    (hn : HasWindingAt p u n) : HasWindingAt (e p) v n := by
  obtain rfl : d' = d + 1 := by
    have h := congrArg Multiset.card (hv ⟨0, mem_closedBall_self zero_le_one⟩)
    rwa [Multiset.card_cons, Multiset.card_map, SymmetricProductSpace.card_points,
      SymmetricProductSpace.card_points] at h
  have hvu : v = Stab.glueDisk e c u := ContinuousMap.ext fun z => SymmetricProductSpace.ext (by
    rw [hv, Stab.glueDisk_apply hu, Stab.points_gluePoint])
  exact hvu ▸ FarFloer.Based.hasWindingAt_glueDisk he hes (disjoint_singleton_right.2 hc)
    (mem_singleton c) hu hp hbd hn

/-- **Two circles crossing once bound nothing**: an open set bounded by them is dense. -/
theorem closure_eq_univ_of_frontier_subset (P : PointedDiagram) {i j : Fin P.d} {x₀ : P.Surface}
    (hx₀ : range (P.lower i) ∩ range (P.upper j) = {x₀}) {C : Set P.Surface} (hC : IsOpen C)
    (hne : C.Nonempty) (hdis : Disjoint C (range (P.lower i) ∪ range (P.upper j)))
    (hfr : frontier C ⊆ range (P.lower i) ∪ range (P.upper j)) : closure C = univ := by
  have ha := P.isCurveFamily_lower
  have hb := P.isCurveFamily_upper
  obtain ⟨F, hF⟩ := Isotopy.exists_cutFamily_of_circles P.lower_isSmoothEmbedding ha.disjoint
  obtain ⟨G, hG⟩ := Isotopy.exists_cutFamily_of_circles P.upper_isSmoothEmbedding hb.disjoint
  obtain ⟨hxa, hxb⟩ : x₀ ∈ range (P.lower i) ∩ range (P.upper j) := hx₀.symm.subset rfl
  obtain ⟨e, -, hxe, he0, heU, hax⟩ := BP.exists_crossing_chart P
    ⟨mem_iUnion.2 ⟨i, hxa⟩, mem_iUnion.2 ⟨j, hxb⟩⟩
    ((eventually_mem_circleSet_iff ha.continuous ha.disjoint hxa).and
      (eventually_mem_circleSet_iff hb.continuous hb.disjoint hxb))
  obtain ⟨u, hu⟩ := hxa
  obtain ⟨v, hv⟩ := hxb
  have hcl : IsClopen C ∨ IsClopen (closure C) :=
    FarFloer.Sutured.isClopen_or_isClopen_closure_of_cross (hF i ▸ F.isCut i) (hG j ▸ G.isCut j) e
      hxe he0 (fun y hy => (heU hy).1.symm.trans (hax y hy).1)
      (fun y hy => (heU hy).2.symm.trans (hax y hy).2) hx₀
      (hu ▸ (Sutured.BalancedDiagram.isPathConnected_range_sdiff_singleton
        (P.lower_isSmoothEmbedding i).isEmbedding u).isConnected.isPreconnected)
      (hv ▸ (Sutured.BalancedDiagram.isPathConnected_range_sdiff_singleton
        (P.upper_isSmoothEmbedding j).isEmbedding v).isConnected.isPreconnected) hC hdis hfr
  rcases hcl with h | h
  · rw [h.1.closure_eq, h.eq_univ hne]
  · exact h.eq_univ hne.closure

/-- **Regions and appended pairs**: a region of a pointed diagram whose circles are carried ones
with one pair appended meets the carried part. -/
theorem IsAppendedPair.exists_mem_region {P : PointedDiagram}
    {e : OpenPartialHomeomorph S P.Surface} {W A B : Set P.Surface} {c : P.Surface} {d : ℕ}
    {a b : Fin d → Circle → S} (h : IsAppendedPair e W A B c a b P.lower P.upper)
    (hs : e.source.Nonempty) {p : P.Surface}
    (hp : p ∈ offCurves (range ∘ P.lower) (range ∘ P.upper)) : ∃ q ∈ e.source,
      e q ∈ connectedComponentIn (offCurves (range ∘ P.lower) (range ∘ P.upper)) p := by
  by_contra hne
  push Not at hne
  have : LocallyConnectedSpace P.Surface := ChartedSpace.locallyConnectedSpace ℂ P.Surface
  have hU := isOpen_offCurves (a := range ∘ P.lower) (b := range ∘ P.upper)
    P.isCurveFamily_lower.isClosed_range P.isCurveFamily_upper.isClosed_range
  set C := connectedComponentIn (offCurves (range ∘ P.lower) (range ∘ P.upper)) p
  have hO : Disjoint e.target (closure C) :=
    (disjoint_left.2 fun y hy hyC => hne _ (e.map_target hy)
      ((e.right_inv hy).symm ▸ hyC)).closure_right e.open_target
  obtain ⟨i, rfl⟩ : A ∈ range (range ∘ P.lower) := h.lower_eq ▸ mem_insert _ _
  obtain ⟨j, rfl⟩ : B ∈ range (range ∘ P.upper) := h.upper_eq ▸ mem_insert _ _
  -- off the carried part only the two curves are left
  have hnew : ∀ {f : Fin P.d → Circle → P.Surface} {g : Fin d → Circle → S} {k : Fin P.d},
      range (range ∘ f) = insert ((range ∘ f) k) (range fun i => e '' range (g i)) →
      (∀ i, range (g i) ⊆ e.source) → ∀ z ∈ closure C, z ∈ curveUnion (range ∘ f) →
        z ∈ range (f k) := fun {f g k} hr hg z hz hzf => by
    rw [curveUnion, ← sUnion_range, hr] at hzf
    obtain ⟨_, rfl | ⟨i, rfl⟩, hzt⟩ := hzf
    · exact hzt
    · obtain ⟨q, hq, rfl⟩ := hzt
      exact (disjoint_left.1 hO (e.map_source (hg i hq)) hz).elim
  have hfr : frontier C ⊆ range (P.lower i) ∪ range (P.upper j) := fun z hz =>
    (not_not.1 (frontier_connectedComponentIn_subset hU p hz)).imp
      (hnew h.lower_eq h.lower_source z hz.1) (hnew h.upper_eq h.upper_source z hz.1)
  have hdis : Disjoint C (range (P.lower i) ∪ range (P.upper j)) :=
    disjoint_left.2 fun z hz hz' => connectedComponentIn_subset _ _ hz
      (hz'.imp (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨j, h⟩)
  obtain ⟨q, hq⟩ := hs
  exact disjoint_left.1 hO (e.map_source hq) ((closure_eq_univ_of_frontier_subset P h.inter_eq
    hU.connectedComponentIn ⟨p, mem_connectedComponentIn hp⟩ hdis hfr).symm.subset (mem_univ _))

end Surfaces

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {J' : D'.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
  {h : K.ConnectedSum ε ≃ₜ D'.Surface}

/-- **The domain of a full product**: off the disc the domain of `u × {c}` is that of `u`. -/
theorem domain_placedPart (hh : K.IsPlacedBy ε D' J' h) {x y : D.SymProduct} {x' y' : D'.SymProduct}
    {u : C(closedBall (0 : ℂ) 1, D.SymProduct)} {v : C(closedBall (0 : ℂ) 1, D'.SymProduct)}
    (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y u)
    (hv : IsWhitneyDisk (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) x' y' v)
    (hoff : ∀ z, ∀ q ∈ points (u z), q ∉ K.chart.symm '' closedBall 0 1)
    (huv : ∀ z, K.AppendsCrossing ε h (u z) (v z)) {f : D.Surface → ℤ} {g : D'.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u, hu⟩) f)
    (hg : IsDomain (range ∘ D'.lower) (range ∘ D'.upper) (Quot.mk _ ⟨v, hv⟩) g) {q : D.Surface}
    (hq : q ∈ (placedPart h).source) (hqo : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    g (placedPart h q) = f q := by
  have hP := isAppendedPair_placedPart hh
  obtain ⟨hqa, hqb⟩ := notMem_of_mem_offCurves hqo
  obtain ⟨hqa', hqb'⟩ := notMem_of_mem_offCurves
    ((Sheet.mem_offCurves_iff (carriesCurves_placedMap hh) hq.1).1 hqo)
  refine (hasWindingAt_of_isDomain hv hg hqa' hqb').unique (hasWindingAt_of_points_eq
    hP.contMDiffOn hP.contMDiffOn_symm
    (disjoint_right.1 hP.disjoint (hP.lower_new (hP.inter_eq.symm.subset rfl).1))
    (fun z q hz => placedPart_source.symm.subset (hoff z q hz))
    (fun z => points_of_appendsCrossing (huv z)) hq (fun z hz hm => ?_)
    (hasWindingAt_of_isDomain hu hf hqa hqb))
  rcases le_total 0 (z : ℂ).re with hre | hre
  exacts [notMem_points_of_mem_torus hqa (hu.2.2.1 z hz hre) hm,
    notMem_points_of_mem_torus hqb (hu.2.2.2 z hz hre) hm]

/-- The closed unit disc of the datum has a neighbourhood, a larger disc, off the circles. -/
theorem exists_ball_subset_offCurves (K : StabilisationDatum D J) :
    ∃ R : ℝ, 1 < R ∧ ball 0 R ⊆ K.chart.target ∧
      K.chart.symm '' ball 0 R ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  obtain ⟨ha, hb, -⟩ := RationalGrading.crossing_families D
  have hO := K.chart.isOpen_inter_preimage_symm
    (isOpen_offCurves (a := range ∘ D.lower) (b := range ∘ D.upper) ha.isClosed_range
      hb.isClosed_range)
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hO
    fun w hw => ⟨K.closedBall_subset hw, fun hc => disjoint_left.1 K.disjoint_disc
      (mem_image_of_mem _ hw) (Or.inl hc)⟩
  rw [thickening_closedBall hδ zero_le_one] at hsub
  refine ⟨δ + 1, by linarith, fun w hw => (hsub hw).1, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (hsub hw).2

/-- A class of discs of a diagram of genus at least two with multiplicity zero at the centre of the
disc of the datum has a disc whose points stay off this disc. -/
theorem exists_disk_notMem_of_eq_zero (hg : 1 < D.genus) {x y : D.SymProduct}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (h0 : f (K.chart.symm 0) = 0) :
    ∃ (u : C(closedBall (0 : ℂ) 1, D.SymProduct))
      (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y u),
      φ = Quot.mk _ ⟨u, hu⟩ ∧ ∀ z, ∀ q ∈ points (u z), q ∉ K.chart.symm '' closedBall 0 1 := by
  obtain ⟨R, hR, hRt, hRo⟩ := exists_ball_subset_offCurves K
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  have : ConnectedSpace D.Surface :=
    (AnalyticBridge.pointed D (by omega)).isOfType.connectedSpace
  obtain ⟨r, hr, hrR⟩ := exists_between hR
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  -- the chart on the larger disc, divided by `r`
  set ψ : OpenPartialHomeomorph D.Surface ℂ :=
    (K.chart.symm.restrOpen (ball 0 R) isOpen_ball).symm.transHomeomorph
      (Homeomorph.mulLeft₀ (r : ℂ)⁻¹ (inv_ne_zero hr0)) with hψ
  have hψt : ψ.target = ball 0 (R / r) := by
    ext w
    have h1 : w ∈ ψ.target ↔ (r : ℂ) * w ∈ K.chart.target ∩ ball 0 R := by
      simp [hψ, mul_comm]
    rw [h1, inter_eq_right.2 hRt, mem_ball_zero_iff, mem_ball_zero_iff, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by linarith), lt_div_iff₀' (by linarith)]
  have hψs : ∀ w, ψ.symm w = K.chart.symm (r * w) := fun w => by
    simp [hψ]
  have hoff : ∀ w ∈ ψ.target, ψ.symm w ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    intro w hw
    rw [hψs]
    refine hRo (mem_image_of_mem _ ?_)
    rw [hψt, mem_ball_zero_iff, lt_div_iff₀' (by linarith)] at hw
    rwa [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hσ := notMem_of_mem_offCurves (hRo (mem_image_of_mem _ (mem_ball_self (by linarith))))
  have hbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ∀ q ∈ points (u z), q ∉ ψ.source := by
    intro z hz q hq hqs
    obtain ⟨hqa, hqb⟩ := notMem_of_mem_offCurves (ψ.left_inv hqs ▸ hoff _ (ψ.map_source hqs))
    rcases le_total 0 (z : ℂ).re with hre | hre
    exacts [notMem_points_of_mem_torus hqa (hu.2.2.1 z hz hre) hq,
      notMem_points_of_mem_torus hqb (hu.2.2.2 z hz hre) hq]
  have hw : HasWindingAt (ψ.symm 0) u 0 := by
    have hw := hasWindingAt_of_isDomain hu hf hσ.1 hσ.2
    rwa [h0, ← mul_zero (r : ℂ), ← hψs] at hw
  obtain ⟨v, huv, hv⟩ := FurtherProofs.NeckTriangles.exists_homotopicRel_notMem_disc
    ((one_lt_div (by linarith)).2 hrR) hψt (show 2 ≤ D.genus + 1 - 1 by omega) hbd hw
  obtain ⟨hv', huv'⟩ := CLS.homotopicWith_of_homotopicRel hu huv
  refine ⟨v, hv', Quot.sound huv', fun z q hq ⟨w, hw, hwq⟩ => hv z q hq ⟨(r : ℂ)⁻¹ * w, ?_, ?_⟩⟩
  · rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      inv_mul_lt_iff₀ (by linarith)]
    linarith
  · rw [hψs, mul_inv_cancel_left₀ hr0, hwq]

/-- **Discs off the datum.**  A class of discs of the placed sum is, up to a multiple of the
surface, that of a full product with a disc of the diagram whose points stay off the disc of the
datum. -/
theorem exists_disk_notMem_disc (hh : K.IsPlacedBy ε D' J' h) (hg : 1 < D.genus)
    {x y : D.Generator} {x' y' : D'.Generator} (hx : K.AppendsCrossing ε h x.1 x'.1)
    (hy : K.AppendsCrossing ε h y.1 y'.1)
    {ψ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) (x' : D'.SymProduct) y'}
    {g : D'.Surface → ℤ} (hψ : IsDomain (range ∘ D'.lower) (range ∘ D'.upper) ψ g) :
    ∃ u : C(closedBall (0 : ℂ) 1, D.SymProduct),
      IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y u ∧
      (∀ z, ∀ q ∈ points (u z), q ∉ K.chart.symm '' closedBall 0 1) ∧
      ∀ (v : C(closedBall (0 : ℂ) 1, D'.SymProduct))
        (hv : IsWhitneyDisk (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper))
          (x' : D'.SymProduct) y' v), (∀ z, K.AppendsCrossing ε h (u z) (v z)) →
        ∀ g', IsDomain (range ∘ D'.lower) (range ∘ D'.upper) (Quot.mk _ ⟨v, hv⟩) g' →
          ∃ k : ℤ, ∀ q ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper), g' q = g q + k := by
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨ha', hb', -⟩ := RationalGrading.crossing_families D'
  have hP := (AnalyticBridge.pointed D (by omega)).isOfType
  have : CompactSpace D.Surface := hP.compactSpace
  have : ConnectedSpace D.Surface := hP.connectedSpace
  have hA := isAppendedPair_placedPart hh
  obtain ⟨i, -⟩ : h ∘ K.newPart ε '' range K.lowerCircle ∈ range (range ∘ D'.lower) :=
    hA.lower_eq ▸ mem_insert _ _
  obtain ⟨φ, f, n, hf, hfg⟩ := exists_class_of_isPlacedBy hh (by omega) hx hy hψ
  obtain ⟨φ', hf'⟩ := exists_isDomain_add_const ha hb hab (by omega) x.2 y.2 hf
    (-f (K.chart.symm 0))
  obtain ⟨u, hu, rfl, hoff⟩ := exists_disk_notMem_of_eq_zero hg hf' (add_neg_cancel _)
  refine ⟨u, hu, hoff, fun v hv huv g' hg' => ⟨n - f (K.chart.symm 0), fun q hq => ?_⟩⟩
  obtain ⟨p, hp, hpq⟩ := IsAppendedPair.exists_mem_region (P := AnalyticBridge.pointed D' i.pos) hA
    ⟨D.basepoint, placedPart_source.symm.subset
      FloerTheory.NaturalityStabilisation.basepoint_notMem_disc⟩ hq
  have hpo := (Sheet.mem_offCurves_iff (carriesCurves_placedMap hh) hp.1).2
    (connectedComponentIn_subset _ _ hpq)
  rw [← hg'.eq_of_mem_connectedComponentIn ha'.isClosed_range hb'.isClosed_range hq hpq,
    ← hψ.eq_of_mem_connectedComponentIn ha'.isClosed_range hb'.isClosed_range hq hpq,
    domain_placedPart hh hu hv hoff huv hf' hg' hp hpo, hfg p hp.1]
  exact (add_assoc _ _ _).trans (congrArg _ (sub_eq_add_neg _ _).symm)

end Supplements.ContactIndependence

end
