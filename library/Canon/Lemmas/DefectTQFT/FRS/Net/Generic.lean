/-
Almost every radius cuts a net cleanly.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Crossing
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Generic circles

* `DefectTQFT.Net.IsNet.exists_null_radii`: the squares of the radii of the circles around a
  point that do not cut a given net cleanly form a null set.
* `DefectTQFT.Net.IsNet.exists_radius`, `DefectTQFT.Net.IsNet.exists_radius_pair`: every interval
  of radii holds one that cuts cleanly one given net, or two.
-/

open Set Metric Topology Filter MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace

namespace DefectTQFT.Net

noncomputable section

/-- The critical values of a smooth function of one variable form a null set. -/
theorem volume_image_critical {g : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O)
    (hg : ContDiffOn ℝ 1 g O) :
    volume (g '' {x ∈ O | deriv g x = 0}) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) (fun x hx => ?_) fun x _ => ?_
  · have h := ((hg.contDiffAt (hO.mem_nhds hx.1)).differentiableAt (by simp)).hasDerivAt
    rw [hx.2] at h
    simpa using h.hasFDerivAt.hasFDerivWithinAt
  · simp [ContinuousLinearMap.det]

/-- The squared distance from a centre along a curve. -/
theorem hasDerivAt_norm_sub_sq {γ : ℝ → Plane} {v : Plane} {x : ℝ} (h : HasDerivAt γ v x)
    (c : Plane) : HasDerivAt (fun t => ‖γ t - c‖ ^ 2) (2 * ⟪γ x - c, v⟫) x :=
  (h.sub_const c).norm_sq

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [T2Space X]

/-- A ray of a star, read in the coordinates of another disc. -/
def readRay {n : ℕ} (D E : Disc X) (θ : Fin n → ℝ → ℝ) (j : Fin n) (ρ : ℝ) : Plane :=
  (𝓡∂ 2).extendCoordChange E.chart D.chart (polar E.centre ρ (θ j ρ))

/-- The open rays of a star that lie in the chart of `D`, as parameter sets. -/
def rayDomain {n : ℕ} (D E : Disc X) (θ : Fin n → ℝ → ℝ) (j : Fin n) : Set ℝ :=
  Ioo 0 E.radius ∩
    (fun ρ => polar E.centre ρ (θ j ρ)) ⁻¹' (E.coord.target ∩ E.coord.symm ⁻¹' D.chart.source)

omit [T2Space X] in
/-- The parameters of a ray in the chart of `D` form an open set, on which it is smooth. -/
theorem isOpen_rayDomain {n : ℕ} {G : Set X} (D : Disc X) {E : Disc X} {θ : Fin n → ℝ → ℝ}
    (h : IsStar G E θ) (j : Fin n) :
    IsOpen (rayDomain D E θ j) ∧ ContDiffOn ℝ ∞ (readRay D E θ j) (rayDomain D E θ j) := by
  set f := fun ρ => polar E.centre ρ (θ j ρ) with hf
  have hmaps : MapsTo f (Ioo 0 E.radius) (closedBall E.centre E.radius ∩ upper) := by
    intro ρ hρ
    have hm : f ρ ∈ rays E.centre θ E.radius :=
      mem_insert_of_mem _ (mem_iUnion.2 ⟨j, ρ, Ioo_subset_Icc_self hρ, rfl⟩)
    exact ⟨rays_subset_closedBall _ _ E.radius_pos.le hm, h.rays_subset_upper hm⟩
  have hcont : ContinuousOn f (Ioo 0 E.radius) :=
    ((contDiffOn_polar (h.smooth j) E.centre).continuousOn).mono Ioo_subset_Icc_self
  refine ⟨?_, ?_⟩
  · have hd : rayDomain D E θ j =
        Ioo 0 E.radius ∩ (fun ρ => E.coord.symm (f ρ)) ⁻¹' D.chart.source := by
      ext ρ
      exact ⟨fun hρ => ⟨hρ.1, hρ.2.2⟩,
        fun hρ => ⟨hρ.1, E.mem_target (hmaps hρ.1).1 (hmaps hρ.1).2, hρ.2⟩⟩
    rw [hd]
    exact (E.continuousOn_coord_symm.comp hcont hmaps).isOpen_inter_preimage isOpen_Ioo
      D.chart.open_source
  · refine ((𝓡∂ 2).contDiffOn_extendCoordChange E.chart_mem D.chart_mem).comp
      ((contDiffOn_polar (h.smooth j) E.centre).mono
        (inter_subset_left.trans Ioo_subset_Icc_self)) fun ρ hρ => ?_
    exact ⟨hρ.2.1, by
      show E.coord.symm (f ρ) ∈ (D.chart.extend (𝓡∂ 2)).source
      rw [D.chart.extend_source]
      exact hρ.2.2⟩

omit [T2Space X] in
/-- A point on an open ray, where the distance from the centre of `D` is not critical, is a clean
crossing with the circle through it. -/
theorem exists_crossing_of_ray {n : ℕ} {G : Set X} {D E : Disc X} {θ : Fin n → ℝ → ℝ}
    (h : IsStar G E θ) {j : Fin n} {ρ : ℝ} (hρ : ρ ∈ rayDomain D E θ j) {p : X}
    (hpE : p ∈ E.openPart) (hp : E.coord p = polar E.centre ρ (θ j ρ))
    (hne : deriv (fun t => ‖readRay D E θ j t - D.centre‖ ^ 2) ρ ≠ 0) :
    ∃ (F : Disc X) (η : Fin 2 → ℝ → ℝ), F.chart = D.chart ∧ F.centrePt = p ∧ IsStar G F η ∧
      0 < ⟪dir (η 0 0), D.coord p - D.centre⟫ ∧ ⟪dir (η 1 0), D.coord p - D.centre⟫ < 0 := by
  obtain ⟨hopen, hsm⟩ := isOpen_rayDomain D h j
  obtain ⟨e, he, hesub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds hρ)
  rw [Real.closedBall_eq_Icc] at hesub
  have hps : E.coord.symm (polar E.centre ρ (θ j ρ)) = p := by
    rw [← hp]
    exact E.coord.left_inv (by rw [E.coord_source]; exact hpE.1)
  have hpD : p ∈ D.chart.source := hps ▸ hρ.2.2
  set f := fun (q : Fin n × ℝ) => polar E.centre q.2 (θ q.1 q.2) with hf
  -- the rest of the star
  set B : Set Plane := insert E.centre ((⋃ i ∈ ({j}ᶜ : Set (Fin n)),
    (fun σ => f (i, σ)) '' Icc 0 E.radius) ∪
      (fun σ => f (j, σ)) '' (Icc 0 E.radius \ Ioo (ρ - e) (ρ + e))) with hB
  have hBc : IsClosed B := by
    have hfc : ∀ i, Continuous fun σ => f (i, σ) := fun i =>
      continuous_polar _ continuous_id (h.continuous i)
    exact isClosed_singleton.union (((Set.toFinite _).isClosed_biUnion fun i _ =>
      (isCompact_Icc.image (hfc i)).isClosed).union
        ((isCompact_Icc.diff isOpen_Ioo).image (hfc j)).isClosed)
  have hdist : ∀ i σ, σ ∈ Icc 0 E.radius → dist (f (i, σ)) E.centre = σ := fun i σ hσ => by
    rw [dist_polar, abs_of_nonneg hσ.1]
  have hρpos : 0 < ρ := hρ.1.1
  have hρI : ρ ∈ Icc 0 E.radius := Ioo_subset_Icc_self hρ.1
  have hzB : E.coord p ∉ B := by
    rw [hp, hB]
    rintro (hc | hc | hc)
    · have := hdist j ρ hρI
      simp only [hf, hc, dist_self] at this
      linarith
    · obtain ⟨i, hi, σ, hσ, heq⟩ := mem_iUnion₂.1 hc
      have hσρ : σ = ρ := by
        rw [← hdist i σ hσ, ← hdist j ρ hρI]; exact congrArg (dist · E.centre) heq
      subst hσρ
      exact hi (h.separated σ hσ (smul_right_injective _ hρpos.ne' (add_left_cancel heq)))
    · obtain ⟨σ, hσ, heq⟩ := hc
      have hσρ : σ = ρ := by
        rw [← hdist j σ hσ.1, ← hdist j ρ hρI]; exact congrArg (dist · E.centre) heq
      subst hσρ
      exact hσ.2 ⟨by linarith, by linarith⟩
  have hU : E.openPart ∩ E.coord ⁻¹' Bᶜ ∈ 𝓝 p :=
    ((E.continuousOn_coord.mono E.openPart_subset_carrier).isOpen_inter_preimage
      E.isOpen_openPart hBc.isOpen_compl).mem_nhds ⟨hpE, hzB⟩
  have hinI : ∀ s ∈ Icc (ρ - e) (ρ + e), s ∈ Icc 0 E.radius := fun s hs =>
    Ioo_subset_Icc_self (hesub hs).1
  have hread : ∀ s ∈ Icc (ρ - e) (ρ + e), readRay D E θ j s = D.coord (E.coord.symm (f (j, s))) :=
    fun s _ => rfl
  refine exists_crossing_of_curve D (γ := readRay D E θ j) hpD hU he (hsm.mono hesub)
    (fun s hs s' hs' heq => ?_) (fun s hs => ?_) ?_ (fun y hy => ?_) ?_
  · rw [hread s hs, hread s' hs'] at heq
    have h1 := D.coord.injOn (by rw [D.coord_source]; exact (hesub hs).2.2)
      (by rw [D.coord_source]; exact (hesub hs').2.2) heq
    have h2 := congrArg (fun y => dist y E.centre)
      (E.coord.symm.injOn (hesub hs).2.1 (hesub hs').2.1 h1)
    exact (hdist j s (hinI s hs)).symm.trans (h2.trans (hdist j s' (hinI s' hs')))
  · exact D.coord_nonneg (hesub hs).2.2
  · rw [hread ρ ⟨by linarith, by linarith⟩, show f (j, ρ) = polar E.centre ρ (θ j ρ) from rfl, hps]
  · obtain ⟨⟨hyE, hyB⟩, hyD⟩ := hy
    have hyl : E.coord.symm (E.coord y) = y :=
      E.coord.left_inv (by rw [E.coord_source]; exact hyE.1)
    rw [h.mem_iff (E.openPart_subset_carrier hyE)]
    constructor
    · intro hm
      rcases mem_insert_iff.1 hm with hm | hm
      · exact absurd (mem_insert_iff.2 (Or.inl hm)) hyB
      · obtain ⟨i, σ, hσ, heq⟩ := mem_iUnion.1 hm
        obtain rfl : i = j := by_contra fun hij => hyB <| mem_insert_of_mem _ <| Or.inl <|
          mem_iUnion₂.2 ⟨i, hij, σ, hσ, heq⟩
        have hσe : σ ∈ Ioo (ρ - e) (ρ + e) := by_contra fun hne' => hyB <|
          mem_insert_of_mem _ <| Or.inr ⟨σ, ⟨hσ, hne'⟩, heq⟩
        refine ⟨σ, Ioo_subset_Icc_self hσe, ?_⟩
        rw [hread σ (Ioo_subset_Icc_self hσe), show f (i, σ) = E.coord y from heq, hyl]
    · rintro ⟨s, hs, heq⟩
      rw [hread s hs] at heq
      have h1 := D.coord.injOn (by rw [D.coord_source]; exact hyD)
        (by rw [D.coord_source]; exact (hesub hs).2.2) heq
      rw [h1, E.coord.right_inv (hesub hs).2.1]
      exact mem_insert_of_mem _ (mem_iUnion.2 ⟨j, s, hinI s hs, rfl⟩)
  · intro h0
    refine hne ?_
    have hd : DifferentiableAt ℝ (readRay D E θ j) ρ :=
      (hsm.contDiffAt (hopen.mem_nhds hρ)).differentiableAt (by simp)
    rw [(hasDerivAt_norm_sub_sq hd.hasDerivAt D.centre).deriv, real_inner_comm,
      show readRay D E θ j ρ = D.coord p by
        rw [hread ρ ⟨by linarith, by linarith⟩,
          show f (j, ρ) = polar E.centre ρ (θ j ρ) from rfl, hps], h0, mul_zero]

/-- **Bad radii are null.** Outside a null set of squared radii, circles of a chart cut a net
cleanly. -/
theorem IsNet.exists_null_radii {M G : Set X} (hG : IsNet G) (hM : M.Finite) (D : Disc X) :
    ∃ N : Set ℝ, volume N = 0 ∧ ∀ r (hr : 0 < r) (hle : r ≤ D.radius), r ^ 2 ∉ N →
      CutsCleanly M G (D.shrink r hr hle) := by
  classical
  choose E n θ hEp hE using hG.hasStar
  have hK : IsCompact (G ∩ D.carrier) :=
    D.isCompact_carrier.of_isClosed_subset (hG.isClosed.inter D.isClosed_carrier)
      inter_subset_right
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun x : G => (E x x.2).openPart)
    (fun x => (E x x.2).isOpen_openPart) fun y hy => mem_iUnion.2 ⟨⟨y, hy.1⟩, by
      have := (E y hy.1).centrePt_mem_openPart
      rwa [hEp] at this⟩
  set g : ∀ x : G, Fin (n x x.2) → ℝ → ℝ :=
    fun x j t => ‖readRay D (E x x.2) (θ x x.2) j t - D.centre‖ ^ 2 with hg
  set crit : Set ℝ := ⋃ x ∈ T, ⋃ j, g x j ''
    {t ∈ rayDomain D (E x x.2) (θ x x.2) j | deriv (g x j) t = 0} with hcrit
  set fin : Set ℝ := (fun y => ‖D.coord y - D.centre‖ ^ 2) ''
    (M ∪ (fun x : G => (E x x.2).centrePt) '' T) with hfin
  have hfin0 : volume fin = 0 :=
    ((hM.union (T.finite_toSet.image _)).image _).countable.measure_zero _
  refine ⟨crit ∪ fin, measure_union_null ?_ hfin0, fun r hr hle hrN => ?_⟩
  · refine (measure_biUnion_null_iff T.finite_toSet.countable).2
      fun x _ => measure_iUnion_null fun j => ?_
    obtain ⟨ho, hs⟩ := isOpen_rayDomain D (hE x x.2) j
    exact volume_image_critical ho ((((hs.sub contDiffOn_const).norm_sq ℝ)).of_le (by simp))
  have hrim : ∀ {p}, p ∈ (D.shrink r hr hle).rim → ‖D.coord p - D.centre‖ ^ 2 = r ^ 2 :=
    fun {p} hp => by
      rw [← dist_eq_norm, show dist (D.coord p) D.centre = r from mem_sphere.1 hp.2]
  refine CutsCleanly.of_crossing hG.isClosed (fun p hp hpM => hrN (Or.inr ?_)) fun p hp => ?_
  · exact ⟨p, Or.inl hpM, hrim hp.2⟩
  obtain ⟨x, hxT, hpx⟩ := mem_iUnion₂.1 (hT ⟨hp.1,
    D.carrier_shrink_subset hr hle ((D.shrink r hr hle).rim_subset_carrier hp.2)⟩)
  have hm := ((hE x x.2).mem_iff ((E x x.2).openPart_subset_carrier hpx)).1 hp.1
  have hpl : (E x x.2).coord.symm ((E x x.2).coord p) = p :=
    (E x x.2).coord.left_inv (by rw [(E x x.2).coord_source]; exact hpx.1)
  rcases mem_insert_iff.1 hm with hm | hm
  · refine absurd (Or.inr ⟨(E x x.2).centrePt, Or.inr ⟨x, hxT, rfl⟩, ?_⟩) hrN
    have hpc : (E x x.2).centrePt = p := by rw [← hpl, hm]; rfl
    rw [hpc]
    exact hrim hp.2
  obtain ⟨j, ρ, hρ, heq⟩ := mem_iUnion.1 hm
  have hdom : ρ ∈ rayDomain D (E x x.2) (θ x x.2) j := by
    have hlt : dist ((E x x.2).coord p) (E x x.2).centre < (E x x.2).radius := mem_ball.1 hpx.2
    refine ⟨⟨hρ.1.lt_of_ne fun h0 => ?_, ?_⟩, ?_, ?_⟩
    · refine hrN (Or.inr ⟨(E x x.2).centrePt, Or.inr ⟨x, hxT, rfl⟩, ?_⟩)
      have hpc : (E x x.2).centrePt = p := by
        rw [← hpl, ← heq]
        simp only [← h0, polar_zero]
        rfl
      rw [hpc]
      exact hrim hp.2
    · rwa [← heq, dist_polar, abs_of_nonneg hρ.1] at hlt
    · show polar _ ρ _ ∈ (E x x.2).coord.target
      rw [show polar _ ρ _ = (E x x.2).coord p from heq]
      exact (E x x.2).coord.map_source (by rw [(E x x.2).coord_source]; exact hpx.1)
    · show (E x x.2).coord.symm (polar _ ρ _) ∈ D.chart.source
      rw [show polar _ ρ _ = (E x x.2).coord p from heq, hpl]
      exact hp.2.1
  refine exists_crossing_of_ray (D := D.shrink r hr hle) (hE x x.2) (j := j) (ρ := ρ) hdom hpx
    heq.symm fun h0 => hrN (Or.inl (mem_iUnion₂.2 ⟨x, hxT, mem_iUnion.2 ⟨j, ρ, ⟨hdom, h0⟩, ?_⟩⟩))
  show ‖D.coord ((E x x.2).coord.symm (polar _ ρ _)) - D.centre‖ ^ 2 = r ^ 2
  rw [show polar _ ρ _ = (E x x.2).coord p from heq, hpl]
  exact hrim hp.2

/-- Every interval of radii holds one outside a given null set of squares. -/
theorem exists_sq_notMem {N : Set ℝ} (hN : volume N = 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ r ∈ Ioo a b, r ^ 2 ∉ N := by
  have hlt : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha two_ne_zero
  obtain ⟨y, hy, hyN⟩ : ∃ y ∈ Ioo (a ^ 2) (b ^ 2), y ∉ N := by
    by_contra hne
    push Not at hne
    have := measure_mono (μ := volume) hne
    rw [hN, Real.volume_Ioo] at this
    simp only [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
    linarith
  have hy0 : 0 ≤ y := (sq_nonneg a).trans hy.1.le
  refine ⟨√y, ⟨?_, ?_⟩, by rwa [Real.sq_sqrt hy0]⟩
  · exact (Real.lt_sqrt ha).2 hy.1
  · exact (Real.sqrt_lt' (ha.trans_lt hab)).2 hy.2

/-- Every interval of radii holds one whose circle cuts the net cleanly. -/
theorem IsNet.exists_radius {M G : Set X} (hG : IsNet G) (hM : M.Finite) (D : Disc X) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ D.radius) :
    ∃ (r : ℝ) (hr : 0 < r) (hle : r ≤ D.radius), r ∈ Ioo a b ∧
      CutsCleanly M G (D.shrink r hr hle) := by
  obtain ⟨N, hN, h⟩ := hG.exists_null_radii hM D
  obtain ⟨r, hr, hrN⟩ := exists_sq_notMem hN ha hab
  exact ⟨r, ha.trans_lt hr.1, hr.2.le.trans hb, hr, h r _ _ hrN⟩

/-- Every interval of radii holds one whose circle cuts two nets cleanly. -/
theorem IsNet.exists_radius_pair {M G G' : Set X} (hG : IsNet G) (hG' : IsNet G') (hM : M.Finite)
    (D : Disc X) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ D.radius) :
    ∃ (r : ℝ) (hr : 0 < r) (hle : r ≤ D.radius), r ∈ Ioo a b ∧
      CutsCleanly M G (D.shrink r hr hle) ∧ CutsCleanly M G' (D.shrink r hr hle) := by
  obtain ⟨N, hN, h⟩ := hG.exists_null_radii hM D
  obtain ⟨N', hN', h'⟩ := hG'.exists_null_radii hM D
  obtain ⟨r, hr, hrN⟩ := exists_sq_notMem (measure_union_null hN hN') ha hab
  exact ⟨r, ha.trans_lt hr.1, hr.2.le.trans hb, hr, h r _ _ fun hm => hrN (Or.inl hm),
    h' r _ _ fun hm => hrN (Or.inr hm)⟩

end

end DefectTQFT.Net
