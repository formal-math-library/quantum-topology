/-
The complement of two transverse families of curves has finitely many regions.
-/
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Regions of two transverse families of closed curves

Near a point, two continuously differentiable arcs with independent velocities are the two axes
of the coordinates `(s, t) ↦ F s + G t - z`.  So a point has a neighbourhood whose part off the
curves is covered by four connected pieces, and on a compact surface finitely many points meet
every region.

## Main results

* `FloerAnalysis.Diag.exists_preconnected_cover_compl`: the four pieces at a point.
* `FloerAnalysis.Diag.exists_finite_meets_compl`: finitely many points meet every component of the
  complement of a set that is locally two such families.
* `FloerAnalysis.Diag.exists_finite_meetsEveryRegion`: a finite set of marked points off the curves
  which contains given points and meets every region.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function

noncomputable section

namespace FloerAnalysis.Diag

open HeegaardFloer

/-- The open quadrant of the plane with the given signs of the real and the imaginary part. -/
private def quadrant (σ : Bool × Bool) : Set ℂ :=
  {u | 0 < (if σ.1 then u.re else -u.re) ∧ 0 < (if σ.2 then u.im else -u.im)}

/-- An open quadrant is convex. -/
private theorem convex_quadrant (σ : Bool × Bool) : Convex ℝ (quadrant σ) := by
  obtain ⟨x, y⟩ := σ
  cases x <;> cases y <;> simp only [quadrant, Bool.false_eq_true, if_false, if_true, neg_pos] <;>
    first
      | exact (convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_lt 0)
      | exact (convex_halfSpace_re_lt 0).inter (convex_halfSpace_im_gt 0)
      | exact (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)
      | exact (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)

/-- Every point is a limit of points of a quadrant along a ray. -/
private theorem exists_ray_mem_quadrant (u : ℂ) :
    ∃ (σ : Bool × Bool) (c : ℂ), ∀ t : ℝ, 0 < t → u + t • c ∈ quadrant σ := by
  refine ⟨(decide (0 ≤ u.re), decide (0 ≤ u.im)),
    ⟨if 0 ≤ u.re then 1 else -1, if 0 ≤ u.im then 1 else -1⟩, fun t ht => ⟨?_, ?_⟩⟩
  · by_cases h : 0 ≤ u.re <;> simp [h] <;> linarith
  · by_cases h : 0 ≤ u.im <;> simp [h] <;> linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Two arcs with independent velocities in the chart at a point `p` cut a neighbourhood of `p`
into at most four connected pieces off a set `C` that near `p` lies on the two arcs. -/
theorem exists_preconnected_cover_compl {C : Set S} {p : S} {F G : ℝ → ℂ} {v w : ℂ}
    (hF : ContDiffAt ℝ 1 F 0) (hG : ContDiffAt ℝ 1 G 0) (hFv : HasDerivAt F v 0)
    (hGw : HasDerivAt G w 0) (hF0 : F 0 = chartAt ℂ p p) (hG0 : G 0 = chartAt ℂ p p)
    (hvw : (conj v * w).im ≠ 0)
    (hC : ∀ r > 0, ∀ᶠ x in 𝓝 p, x ∈ C →
      (∃ s, |s| < r ∧ chartAt ℂ p x = F s) ∨ ∃ t, |t| < r ∧ chartAt ℂ p x = G t) :
    ∃ U ∈ 𝓝 p, ∃ P : Bool × Bool → Set S,
      (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ Cᶜ) ∧ U \ C ⊆ ⋃ σ, P σ := by
  set e := chartAt ℂ p with he
  set z := e p with hz
  set Φ : ℂ → ℂ := fun u => F u.re + G u.im - z with hΦdef
  set L : ℂ →L[ℝ] ℂ := Complex.reCLM.smulRight v + Complex.imCLM.smulRight w with hL
  have hΦ : ContDiffAt ℝ 1 Φ 0 :=
    ((ContDiffAt.comp (0 : ℂ) (g := F) (by simpa using hF)
      Complex.reCLM.contDiff.contDiffAt).add
      (ContDiffAt.comp (0 : ℂ) (g := G) (by simpa using hG)
      Complex.imCLM.contDiff.contDiffAt)).sub contDiffAt_const
  have hd : HasFDerivAt Φ L 0 := by
    have h1 := HasFDerivAt.comp (0 : ℂ) (g := F) (by simpa using hFv.hasFDerivAt)
      (Complex.reCLM.hasFDerivAt (x := (0 : ℂ)))
    have h2 := HasFDerivAt.comp (0 : ℂ) (g := G) (by simpa using hGw.hasFDerivAt)
      (Complex.imCLM.hasFDerivAt (x := (0 : ℂ)))
    refine ((h1.add h2).sub_const z).congr_fderiv ?_
    ext; all_goals simp [hL]
  have hinj : Injective (L : ℂ →ₗ[ℝ] ℂ) := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have hu' : u.re • v + u.im • w = 0 := hu
    have h1 := congrArg (fun q => (conj v * q).im) hu'
    have h2 := congrArg (fun q => (conj w * q).im) hu'
    simp only [mul_add, Complex.real_smul, Complex.add_im, mul_zero, Complex.zero_im,
      Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im] at h1 h2
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hvw
    refine Complex.ext (mul_left_cancel₀ hvw ?_) (mul_left_cancel₀ hvw ?_)
    · simp only [Complex.zero_re, mul_zero]; linear_combination -h2
    · simp only [Complex.zero_im, mul_zero]; linear_combination h1
  set L' : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective (L : ℂ →ₗ[ℝ] ℂ)
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).toContinuousLinearEquiv
  have hd' : HasFDerivAt Φ (L' : ℂ →L[ℝ] ℂ) 0 := hd.congr_fderiv (by ext; all_goals rfl)
  set H := hΦ.toOpenPartialHomeomorph Φ hd' one_ne_zero with hH
  have hH0 : (0 : ℂ) ∈ H.source := hΦ.mem_toOpenPartialHomeomorph_source hd' one_ne_zero
  have hΦ0 : Φ 0 = z := by simp [hΦdef, hF0, hG0, hz, he]
  -- a square around `0` on which the coordinates are injective, inside the chart
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1
    (H.open_source.inter (isOpen_univ : IsOpen (univ : Set ℂ))) 0 ⟨hH0, trivial⟩
  have hcont : ContinuousAt Φ 0 := hΦ.continuousAt
  have hsymm : Tendsto (fun u => e.symm (Φ u)) (𝓝 0) (𝓝 p) := by
    have h := e.continuousAt_symm (e.map_source (mem_chart_source ℂ p))
    rw [ContinuousAt, e.left_inv (mem_chart_source ℂ p)] at h
    refine h.comp ?_
    simpa [ContinuousAt, hΦ0, hz] using hcont
  have htarget : ∀ᶠ u in 𝓝 0, Φ u ∈ e.target :=
    hcont.preimage_mem_nhds (e.open_target.mem_nhds
      (by rw [hΦ0]; exact e.map_source (mem_chart_source ℂ p)))
  obtain ⟨r', hr', hr's⟩ := Metric.eventually_nhds_iff.1
    ((hsymm.eventually (hC r hr)).and (htarget.and (Metric.ball_mem_nhds (0 : ℂ) hr)))
  set Q : Set ℂ := Metric.ball 0 r'
  set χ : ℂ → S := fun u => e.symm (Φ u) with hχ
  have hχcont : ContinuousOn χ Q := by
    refine e.continuousOn_symm.comp (fun u hu => ?_) fun u hu => (hr's hu).2.1
    exact (H.continuousAt (hrs (hr's hu).2.2).1).continuousWithinAt
  -- the open quadrants avoid the set
  have hoff : ∀ σ, χ '' (Q ∩ quadrant σ) ⊆ Cᶜ := by
    rintro σ _ ⟨u, ⟨huQ, huσ⟩, rfl⟩ hxC
    obtain ⟨hCu, hut, hur⟩ := hr's (show dist u 0 < r' from huQ)
    have hne : u.re ≠ 0 ∧ u.im ≠ 0 := by
      obtain ⟨h1, h2⟩ := huσ
      constructor <;> intro h0 <;> simp [h0] at h1 h2
    rcases hCu hxC with ⟨s, hs, hx⟩ | ⟨t, ht, hx⟩
    all_goals rw [e.right_inv hut] at hx
    · have hs' : (s : ℂ) ∈ H.source :=
        (hrs (by simpa [Real.norm_eq_abs] using hs)).1
      have : u = (s : ℂ) := H.injOn (hrs hur).1 hs' (by
        change Φ u = Φ s
        rw [hx]
        simp [hΦdef, hG0])
      exact hne.2 (by simp [this])
    · have ht' : (t : ℂ) * Complex.I ∈ H.source :=
        (hrs (by simpa [Real.norm_eq_abs] using ht)).1
      have : u = (t : ℂ) * Complex.I := H.injOn (hrs hur).1 ht' (by
        change Φ u = Φ (t * Complex.I)
        rw [hx]
        simp [hΦdef, hF0])
      exact hne.1 (by simp [this])
  refine ⟨χ '' Q, ?_, fun σ => Cᶜ ∩ closure (χ '' (Q ∩ quadrant σ)), fun σ => ⟨?_, inter_subset_left⟩,
    ?_⟩
  · have hQH : Q ⊆ H.source := fun u hu => (hrs (hr's hu).2.2).1
    have hopen : IsOpen (H '' Q) := H.isOpen_image_of_subset_source Metric.isOpen_ball hQH
    have hQt : H '' Q ⊆ e.target := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hr's hu).2.1
    have himg : IsOpen (e.symm '' (H '' Q)) := e.symm.isOpen_image_of_subset_source hopen hQt
    rw [image_image] at himg
    refine himg.mem_nhds ⟨0, Metric.mem_ball_self hr', ?_⟩
    change e.symm (Φ 0) = p
    rw [hΦ0, hz, e.left_inv (mem_chart_source ℂ p)]
  · exact (((convex_ball 0 r').inter (convex_quadrant σ)).isPreconnected.image _
      (hχcont.mono inter_subset_left)).subset_closure
      (subset_inter (hoff σ) subset_closure) inter_subset_right
  · rintro _ ⟨⟨u, huQ, rfl⟩, huC⟩
    obtain ⟨σ, c, hc⟩ := exists_ray_mem_quadrant u
    refine mem_iUnion.2 ⟨σ, huC, mem_closure_image ((hχcont u huQ).continuousAt
      (Metric.isOpen_ball.mem_nhds huQ)) ?_⟩
    have hray : Tendsto (fun t : ℝ => u + t • c) (𝓝[>] 0) (𝓝 u) := by
      have h : Continuous fun t : ℝ => u + t • c := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hray ?_
    filter_upwards [hray.eventually (Metric.isOpen_ball.mem_nhds huQ), self_mem_nhdsWithin]
      with t htQ ht
    exact ⟨htQ, hc t ht⟩

/-- The point `c (exp (i θ₀))` of a closed curve of a family, with the curve read in the chart
there: a differentiable arc which near the point is all of the curve. -/
private theorem exists_arc [RiemannSurface S] {d : ℕ} {c : Fin d → Circle → S}
    (hc : CurveFamily.IsCurveFamily c) {k : Fin d} {s₀ : Circle} :
    ∃ F : ℝ → ℂ, ContDiffAt ℝ 1 F 0 ∧ HasDerivAt F (velocity (c k) s₀) 0 ∧
      F 0 = chartAt ℂ (c k s₀) (c k s₀) ∧
      ∀ r > 0, ∀ᶠ x in 𝓝 (c k s₀), x ∈ ⋃ j, range (c j) →
        ∃ s, |s| < r ∧ chartAt ℂ (c k s₀) x = F s := by
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective s₀
  set p := c k (Circle.exp θ₀) with hp
  have hadd : HasDerivAt (fun s : ℝ => θ₀ + s) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add θ₀
  refine ⟨fun s => chartAt ℂ p (c k (Circle.exp (θ₀ + s))), ?_, ?_, by simp [hp], fun r hr => ?_⟩
  · exact ContDiffAt.comp (0 : ℝ) (g := fun φ : ℝ => chartAt ℂ p (c k (Circle.exp φ)))
      (f := fun s : ℝ => θ₀ + s)
      (by
        simp only [add_zero]
        exact CurveFamily.contDiffAt_chart (hc.contMDiff k) (mem_chart_source ℂ p))
      (contDiffAt_const.add contDiffAt_id)
  · simpa [Function.comp_def] using
      HasDerivAt.scomp_of_eq (0 : ℝ) (CurveFamily.hasDerivAt_velocity (hc.contMDiff k) θ₀) hadd
        (by simp)
  · set O : Set Circle := Circle.exp '' Metric.ball θ₀ r
    have hO : IsOpen O :=
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ Metric.isOpen_ball
    set Z : Set S := (c k '' Oᶜ) ∪ ⋃ j ∈ ({k}ᶜ : Set (Fin d)), range (c j) with hZ
    have hZc : IsClosed Z := by
      refine IsClosed.union ((hO.isClosed_compl.isCompact.image (hc.continuous k)).isClosed) ?_
      exact (Set.toFinite _).isClosed_biUnion fun j _ =>
        (isCompact_range (hc.continuous j)).isClosed
    have hpZ : p ∉ Z := by
      rintro (⟨s, hs, he⟩ | h)
      · rw [hc.injective k he] at hs
        exact hs ⟨θ₀, Metric.mem_ball_self hr, rfl⟩
      · obtain ⟨j, hj, hpj⟩ := mem_iUnion₂.1 h
        exact Set.disjoint_left.1 (hc.disjoint hj) hpj ⟨_, rfl⟩
    filter_upwards [hZc.isOpen_compl.mem_nhds hpZ] with x hx hxc
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hxc
    obtain rfl : j = k := by_contra fun hj => hx (Or.inr (mem_iUnion₂.2 ⟨j, hj, s, rfl⟩))
    obtain ⟨φ, hφ, rfl⟩ : s ∈ O := by_contra fun hs => hx (Or.inl ⟨s, hs, rfl⟩)
    exact ⟨φ - θ₀, by simpa [Real.dist_eq] using hφ, by rw [add_sub_cancel]⟩

/-- Near a point a set that lies there on two transverse families of closed curves cuts the
surface into pieces covered by four preconnected sets off it. -/
theorem exists_preconnected_cover_of_eventually [RiemannSurface S] {d e : ℕ}
    {a : Fin d → Circle → S} {b : Fin e → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b)
    (hab : ∀ i j s t, a i s = b j t → (conj (velocity (a i) s) * velocity (b j) t).im ≠ 0)
    {C : Set S} {p : S}
    (hC : ∀ᶠ x in 𝓝 p, x ∈ C → x ∈ (⋃ i, range (a i)) ∪ ⋃ j, range (b j)) :
    ∃ U ∈ 𝓝 p, ∃ P : Bool × Bool → Set S,
      (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ Cᶜ) ∧ U \ C ⊆ ⋃ σ, P σ := by
  set A := ⋃ i, range (a i) with hA
  set B := ⋃ j, range (b j) with hB
  set z := chartAt ℂ p p with hz
  have hclosed : ∀ {m : ℕ} {c : Fin m → Circle → S}, CurveFamily.IsCurveFamily c →
      IsClosed (⋃ j, range (c j)) := fun hc =>
    isClosed_iUnion_of_finite fun j => (isCompact_range (hc.continuous j)).isClosed
  -- the line with velocity `v` through `p` in the chart
  have hline : ∀ v : ℂ, ContDiffAt ℝ 1 (fun s : ℝ => z + s • v) 0 ∧
      HasDerivAt (fun s : ℝ => z + s • v) v 0 ∧ z + (0 : ℝ) • v = chartAt ℂ p p := fun v =>
    ⟨by fun_prop, by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z,
      by simp [hz]⟩
  by_cases hpA : p ∈ A
  · obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hpA
    obtain ⟨F, hF, hFv, hF0, hFC⟩ := exists_arc ha (k := i) (s₀ := s)
    by_cases hpB : a i s ∈ B
    · obtain ⟨j, t, hjt⟩ := mem_iUnion.1 hpB
      obtain ⟨G, hG, hGw, hG0, hGC⟩ := exists_arc hb (k := j) (s₀ := t)
      rw [hjt] at hG0 hGC
      refine exists_preconnected_cover_compl hF hG hFv hGw hF0 hG0
        (hab i j s t hjt.symm) fun r hr => ?_
      filter_upwards [hFC r hr, hGC r hr, hC] with x hxa hxb hxC hx
      exact (hxC hx).imp hxa hxb
    · set v := velocity (a i) s with hv
      obtain ⟨hG, hGw, hG0⟩ := hline (Complex.I * v)
      refine exists_preconnected_cover_compl hF hG hFv hGw hF0 hG0 ?_ fun r hr => ?_
      · have h : conj v * (Complex.I * v) = Complex.I * (Complex.normSq v : ℂ) := by
          rw [Complex.normSq_eq_conj_mul_self]; ring
        rw [h, Complex.I_mul_im, Complex.ofReal_re]
        exact Complex.normSq_eq_zero.not.2 (ha.velocity_ne_zero i s)
      · filter_upwards [hFC r hr, (hclosed hb).isOpen_compl.mem_nhds hpB, hC] with x hxa hxb hxC hx
        exact Or.inl (hxa ((hxC hx).resolve_right hxb))
  · by_cases hpB : p ∈ B
    · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hpB
      obtain ⟨G, hG, hGw, hG0, hGC⟩ := exists_arc hb (k := j) (s₀ := t)
      set w := velocity (b j) t with hw
      obtain ⟨hF, hFv, hF0⟩ := hline (Complex.I * w)
      refine exists_preconnected_cover_compl hF hG hFv hGw hF0 hG0 ?_ fun r hr => ?_
      · have h : conj (Complex.I * w) * w = -(Complex.I * (Complex.normSq w : ℂ)) := by
          rw [Complex.normSq_eq_conj_mul_self, map_mul, Complex.conj_I]; ring
        rw [h, Complex.neg_im, Complex.I_mul_im, Complex.ofReal_re, neg_ne_zero]
        exact Complex.normSq_eq_zero.not.2 (hb.velocity_ne_zero j t)
      · filter_upwards [hGC r hr, (hclosed ha).isOpen_compl.mem_nhds hpA, hC] with x hxb hxa hxC hx
        exact Or.inr (hxb ((hxC hx).resolve_left hxa))
    · obtain ⟨hF, hFv, hF0⟩ := hline 1
      obtain ⟨hG, hGw, hG0⟩ := hline Complex.I
      refine exists_preconnected_cover_compl hF hG hFv hGw hF0 hG0 (by simp) fun r hr => ?_
      filter_upwards [(hclosed ha).isOpen_compl.mem_nhds hpA,
        (hclosed hb).isOpen_compl.mem_nhds hpB, hC] with x hxa hxb hxC hx
      exact absurd (hxC hx) (not_or.2 ⟨hxa, hxb⟩)

/-- Near every point of a Riemann surface the part off two transverse families of closed curves
is covered by four preconnected sets off the curves. -/
theorem exists_preconnected_cover [RiemannSurface S] {d e : ℕ} {a : Fin d → Circle → S}
    {b : Fin e → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b)
    (hab : ∀ i j s t, a i s = b j t → (conj (velocity (a i) s) * velocity (b j) t).im ≠ 0)
    (p : S) :
    ∃ U ∈ 𝓝 p, ∃ P : Bool × Bool → Set S,
      (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ ((⋃ i, range (a i)) ∪ ⋃ j, range (b j))ᶜ) ∧
        U \ ((⋃ i, range (a i)) ∪ ⋃ j, range (b j)) ⊆ ⋃ σ, P σ :=
  exists_preconnected_cover_of_eventually ha hb hab (Filter.Eventually.of_forall fun _ h => h)

omit [ChartedSpace ℂ S] in
/-- On a compact Riemann surface finitely many points off a set `C`, containing given ones,
meet every component of its complement, when near every point this complement is covered by
finitely many preconnected sets off `C`. -/
theorem exists_finite_meets_compl [CompactSpace S] {C W : Set S}
    (hC : ∀ p : S, ∃ U ∈ 𝓝 p, ∃ P : Bool × Bool → Set S,
      (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ Cᶜ) ∧ U \ C ⊆ ⋃ σ, P σ)
    (hW : W.Finite) (hWoff : Disjoint W C) :
    ∃ B : Set S, B.Finite ∧ W ⊆ B ∧ Disjoint B C ∧
      ∀ x ∉ C, ∃ z ∈ B, z ∈ connectedComponentIn Cᶜ x := by
  classical
  choose U hU P hP hcov using hC
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover U fun p _ => hU p
  set pick : S × (Bool × Bool) → Set S := fun q =>
    if h : (P q.1 q.2).Nonempty then {h.some} else ∅ with hpick
  have hpsub : ∀ q, pick q ⊆ P q.1 q.2 := fun q => by
    simp only [hpick]
    split_ifs with h
    · exact singleton_subset_iff.2 h.some_mem
    · exact empty_subset _
  refine ⟨W ∪ ⋃ q ∈ (s ×ˢ (Finset.univ : Finset (Bool × Bool)) : Finset _), pick q,
    hW.union ((Finset.finite_toSet _).biUnion fun q _ => ?_), subset_union_left, ?_, ?_⟩
  · simp only [hpick]
    split_ifs <;> simp
  · refine disjoint_union_left.2 ⟨hWoff, disjoint_iUnion₂_left.2 fun q _ => ?_⟩
    exact disjoint_left.2 fun x hx => (hP q.1 q.2).2 (hpsub q hx)
  · intro x hx
    obtain ⟨p, hp, hxU⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    obtain ⟨σ, hxσ⟩ := mem_iUnion.1 (hcov p ⟨hxU, hx⟩)
    have hne : (P p σ).Nonempty := ⟨x, hxσ⟩
    refine ⟨hne.some, Or.inr (mem_iUnion₂.2 ⟨(p, σ), by simp [hp], by simp [hpick, hne]⟩), ?_⟩
    exact (hP p σ).1.subset_connectedComponentIn hxσ (hP p σ).2 hne.some_mem

/-- On a compact Riemann surface finitely many points off two transverse families of closed
curves, containing given ones, meet every region that the curves cut out. -/
theorem exists_finite_meetsEveryRegion [RiemannSurface S] [CompactSpace S] {d : ℕ}
    {a b : Fin d → Circle → S} (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b) {W : Set S}
    (hW : W.Finite) (hWoff : Disjoint W (⋃ k, range (a k) ∪ range (b k))) :
    ∃ B : Set S, B.Finite ∧ W ⊆ B ∧ Disjoint B (⋃ k, range (a k) ∪ range (b k)) ∧
      MeetsEveryRegion (range ∘ a) (range ∘ b) B := by
  simp only [MeetsEveryRegion]
  exact exists_finite_meets_compl (fun p => by
    rw [iUnion_union_distrib]
    exact exists_preconnected_cover ha hb hab p) hW hWoff

end FloerAnalysis.Diag
