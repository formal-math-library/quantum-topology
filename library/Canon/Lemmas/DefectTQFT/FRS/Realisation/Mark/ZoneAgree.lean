/-
Two drawn networks agree over the closed discs of the bulk fragments.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.DiscPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.RimCrossing
import Canon.Lemmas.DefectTQFT.FRS.Realisation.InRegion
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Replace.Points
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Basic

/-!
# Agreement over closed zones

Two drawn networks have the same fixed parts, so the same ribbons in the open zones.  A ribbon
which leaves a zone crosses its circle, where by continuity both have the same point and direction,
in the slice and in the colour of the algebra.  So they agree over the closed zones.

## Main results

* `DefectTQFT.FRS.exists_velocity_eq_smul_of_frequently`: directions of curves that meet in the
  same direction arbitrarily near a common point.
* `DefectTQFT.FRS.IsDrawnAlong.agreeOn_zone_carrier`: the agreement.
-/

open CategoryTheory MonoidalCategory Set Metric Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [IsManifold (𝓡∂ 2) ∞ Y]

/-- The coordinates at a point of a curve near it are moved by the differential of the chart. -/
theorem deriv_extChartAt_comp {f : ℝ → Y × ℝ} {q₀ : Y × ℝ} {u : ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1)) (hu : u ∈ Ioo (0 : ℝ) 1)
    (hsrc : f u ∈ (chartAt (ModelProd (EuclideanHalfSpace 2) ℝ) q₀).source) :
    deriv (extChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) q₀ ∘ f) u =
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)
        (extChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) q₀) (f u) (curveVelocity f u) := by
  have hn : Icc (0 : ℝ) 1 ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
  have h1 := (hf.contMDiffAt hn).mdifferentiableAt (by simp)
  have h2 := mdifferentiableAt_extChartAt (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) hsrc
  have h := mfderiv_comp u h2 h1
  rw [mfderiv_eq_fderiv] at h
  rw [curveVelocity, mfderivWithin_of_mem_nhds hn, ← fderiv_apply_one_eq_deriv, h]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ Y] in
/-- In the coordinates at its point the derivative of a curve is its velocity. -/
theorem deriv_extChartAt_comp_self {f : ℝ → Y × ℝ} {u : ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1)) (hu : u ∈ Ioo (0 : ℝ) 1) :
    deriv (extChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (f u) ∘ f) u = curveVelocity f u := by
  have hn : Icc (0 : ℝ) 1 ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
  rw [curveVelocity, mfderivWithin_of_mem_nhds hn,
    ((hf.contMDiffAt hn).mdifferentiableAt (by simp)).mfderiv]
  simp [writtenInExtChartAt, Function.comp_def]
  rfl

/-- **Directions at a common point.** If two curves with velocities meet, arbitrarily near a common
point of both, in the same direction, they have the same direction at it. -/
theorem exists_velocity_eq_smul_of_frequently {f f' : ℝ → Y × ℝ} {s w : ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1))
    (hf' : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f' (Icc 0 1))
    (hs : s ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) (he : f s = f' w)
    (hv : curveVelocity f s ≠ 0) (hv' : curveVelocity f' w ≠ 0)
    (hnear : ∀ η > (0 : ℝ), ∃ u ∈ Ioo (s - η) (s + η), ∃ t ∈ Ioo (w - η) (w + η),
      f u = f' t ∧ ∃ a > (0 : ℝ), curveVelocity f u = a • curveVelocity f' t) :
    ∃ x > (0 : ℝ), curveVelocity f s = x • curveVelocity f' w := by
  choose u hu t ht heq a ha hva using fun n : ℕ => hnear (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hlim : ∀ {z : ℕ → ℝ} {z₀ : ℝ}, (∀ n : ℕ, z n ∈ Ioo (z₀ - 1 / (n + 1)) (z₀ + 1 / (n + 1))) →
      Tendsto z atTop (𝓝 z₀) := fun {z z₀} h => by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun n => dist_nonneg) (fun n => by
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [(h n).1], by linarith [(h n).2]⟩) tendsto_one_div_add_atTop_nhds_zero_nat
  have hut := hlim hu
  have htt := hlim ht
  set φ := extChartAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (f s) with hφ
  set S := (chartAt (ModelProd (EuclideanHalfSpace 2) ℝ) (f s)).source with hS
  have hSo : IsOpen S := (chartAt _ (f s)).open_source
  -- the coordinates are continuously differentiable
  have hC : ∀ {g : ℝ → Y × ℝ} {z : ℝ},
      ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ g (Icc 0 1) → z ∈ Ioo (0 : ℝ) 1 →
      g z = f s → ContinuousAt (deriv (φ ∘ g)) z ∧
        deriv (φ ∘ g) z = curveVelocity g z ∧ ∀ᶠ y in 𝓝 z, y ∈ Ioo (0 : ℝ) 1 ∧ g y ∈ S := by
    intro g z hg hz hgz
    have hcont : ContinuousAt g z := hg.continuousOn.continuousAt (Icc_mem_nhds hz.1 hz.2)
    have hev : ∀ᶠ y in 𝓝 z, y ∈ Ioo (0 : ℝ) 1 ∧ g y ∈ S :=
      (eventually_mem_nhds_iff.2 (isOpen_Ioo.mem_nhds hz)).mono (fun _ h => mem_of_mem_nhds h)
        |>.and (hcont.eventually_mem (hSo.mem_nhds (hgz ▸ mem_chart_source _ (f s))))
    refine ⟨?_, by rw [hφ, ← hgz]; exact deriv_extChartAt_comp_self hg hz, hev⟩
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hd : ContDiffOn ℝ ∞ (φ ∘ g) (ball z ε) := fun y hy => by
      obtain ⟨hy1, hy2⟩ := hball y hy
      exact ((contMDiffAt_extChartAt' hy2).comp y
        (hg.contMDiffAt (Icc_mem_nhds hy1.1 hy1.2))).contDiffAt.contDiffWithinAt
    exact (hd.continuousOn_deriv_of_isOpen isOpen_ball (by simp)).continuousAt (ball_mem_nhds z hε)
  obtain ⟨hc, hd, hev⟩ := hC hf hs rfl
  obtain ⟨hc', hd', hev'⟩ := hC hf' hw he.symm
  set g : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ := fun n => deriv (φ ∘ f) (u n)
  set g' : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ := fun n => deriv (φ ∘ f') (t n)
  have hg : Tendsto g atTop (𝓝 (curveVelocity f s)) := hd ▸ hc.tendsto.comp hut
  have hg' : Tendsto g' atTop (𝓝 (curveVelocity f' w)) := hd' ▸ hc'.tendsto.comp htt
  have hrel : ∀ᶠ n in atTop, g n = a n • g' n := by
    filter_upwards [hut.eventually hev, htt.eventually hev'] with n hn hn'
    simp only [g, g', hφ]
    rw [deriv_extChartAt_comp hf hn.1 hn.2, deriv_extChartAt_comp hf' hn'.1 hn'.2, hva n, heq n]
    exact map_smul _ _ _
  have hq : Tendsto (fun n => ‖g n‖ / ‖g' n‖) atTop
      (𝓝 (‖curveVelocity f s‖ / ‖curveVelocity f' w‖)) :=
    hg.norm.div hg'.norm (norm_ne_zero_iff.2 hv')
  have hpos : (0 : ℝ) < ‖curveVelocity f s‖ / ‖curveVelocity f' w‖ :=
    div_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 hv')
  refine ⟨_, hpos, tendsto_nhds_unique hg ((hq.smul hg').congr' ?_)⟩
  filter_upwards [hrel, hg'.eventually_ne hv'] with n hn hn'
  rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos (ha n),
    mul_div_assoc, div_self (norm_ne_zero_iff.2 hn'), mul_one]

end

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D} {G V E G' V' E' : Set X.carrier} {disc disc' : X.carrier → Net.Disc X.carrier}
  {K K' : Network X}

namespace IsDrawnAlong

variable (hK : IsDrawnAlong P G V E disc K) {b : X.Bulk}
include hK

/-- A coupon with a point in a closed zone lies in the open one. -/
theorem plaque_subset_openPart {c : Fin K.graph.coupons} {q : ℝ × ℝ}
    (hq : q ∈ RibbonGraphB.unitSquare) (hin : K.plaque c q ∈ (P.zone b).carrier) :
    K.plaque c '' RibbonGraphB.unitSquare ⊆ (P.zone b).openPart := by
  have hne : ∀ x ∈ K.plaque c '' RibbonGraphB.unitSquare, x ∉ (P.zone b).rim := by
    rintro _ ⟨q', hq', rfl⟩ hr
    exact hK.plaque_ne_of_mem_rim hr c hq' rfl
  have hpre : _root_.IsPreconnected (K.plaque c '' RibbonGraphB.unitSquare) :=
    (isPreconnected_Icc.prod isPreconnected_Icc).image _ (K.plaque_contMDiffOn c).continuousOn
  refine hpre.subset_left_of_subset_union (P.zone b).isOpen_openPart
    (P.zone b).isClosed_carrier.isOpen_compl
    (disjoint_compl_right.mono_left (P.zone b).openPart_subset_carrier) (fun x hx => ?_)
    ⟨_, mem_image_of_mem _ hq, ((P.zone b).openPart_union_rim.symm ▸ hin).resolve_right
      (hne _ (mem_image_of_mem _ hq))⟩
  by_cases h : x ∈ (P.zone b).carrier
  · exact Or.inl (((P.zone b).openPart_union_rim.symm ▸ h).resolve_right (hne x hx))
  · exact Or.inr h

/-- A ribbon through the circle of a zone is inside it at times arbitrarily near. -/
theorem exists_time_mem_zone {r : Fin K.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hr : (K.strand r s).1 ∈ (P.zone b).rim) {η : ℝ} (hη : 0 < η) :
    ∃ u ∈ Ioo (s - η) (s + η), u ∈ Ioo (0 : ℝ) 1 ∧ (K.strand r u).1 ∈ (P.zone b).openPart := by
  obtain ⟨δ, hδ, hδ0 : (0 : ℝ) < δ⟩ := ((hK.eventually_exit b).and self_mem_nhdsWithin).exists
  set Z := P.zone b
  have hring : (K.strand r s).1 ∈ P.ring b (Icc Z.radius (Z.radius + δ)) :=
    ⟨hr.1, (show dist _ _ = Z.radius from mem_sphere.1 hr.2) ▸
      (⟨le_rfl, by linarith⟩ : Z.radius ∈ Icc Z.radius (Z.radius + δ))⟩
  rcases hδ with h | ⟨φ, σ, -, -, -, hrib⟩
  · exact absurd hring (disjoint_left.1 h (Or.inr (mem_iUnion.2 ⟨r, s, hs, rfl⟩)))
  obtain ⟨-, -, -, hs', hder⟩ := hrib r s hs hring
  set R : ℝ → ℝ := fun v => dist (Z.coord (K.strand r v).1) Z.centre with hR
  have hne : derivWithin R (Icc 0 1) s ≠ 0 := fun e => by rw [e, mul_zero] at hder; exact hder.false
  have hd : HasDerivAt R (derivWithin R (Icc 0 1) s) s :=
    ((differentiableWithinAt_of_derivWithin_ne_zero hne).hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hs'.1 hs'.2)
  have hev : ∀ᶠ v in 𝓝 s, v ∈ Ioo (s - η) (s + η) ∧ v ∈ Ioo (0 : ℝ) 1 ∧
      (K.strand r v).1 ∈ Z.chart.source :=
    (eventually_mem_set.2 (Ioo_mem_nhds (by linarith) (by linarith))).and
      ((eventually_mem_set.2 (isOpen_Ioo.mem_nhds hs')).and
        (((K.continuousOn_fst_strand r).continuousAt (Icc_mem_nhds hs'.1 hs'.2)).eventually_mem
          (Z.chart.open_source.mem_nhds hr.1)))
  by_contra hcon
  refine hne (IsLocalMin.hasDerivAt_eq_zero (hev.mono fun v hv => ?_) hd)
  by_contra hlt
  refine hcon ⟨v, hv.1, hv.2.1, hv.2.2, mem_ball.2 ?_⟩
  exact (not_le.1 hlt).trans_eq (mem_sphere.1 hr.2)

/-- **At the circle of a zone** the ribbon of one drawn network is one of the other, in the same
direction and colour. -/
theorem exists_sameAt_zone_rim (hKr : K.IsInRegion D) (hK' : IsDrawnAlong P G' V' E' disc' K')
    {r : Fin K.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hr : (K.strand r s).1 ∈ (P.zone b).rim) :
    ∃ ρ, ∃ t ∈ Icc (0 : ℝ) 1,
      SameAt (K.strand r) (K.framing r) s (K'.strand ρ) (K'.framing ρ) t ∧
        K.colouring.ribbon r = K'.colouring.ribbon ρ := by
  classical
  have hend : ∀ {N : Network X} {G V E : Set X.carrier} {d : X.carrier → Net.Disc X.carrier},
      IsDrawnAlong P G V E d N → ∀ {ρ : Fin N.graph.ribbons} {v : ℝ}, v ∈ Icc (0 : ℝ) 1 →
      (N.strand ρ v).1 ∈ (P.zone b).rim → v ∈ Ioo (0 : ℝ) 1 ∧ (N.strand ρ v).2 = 0 ∧
        N.framing ρ v = (0, 1) ∧ N.colouring.ribbon ρ = A :=
      fun {N G V E d} hN {ρ v} hv h => by
    have hd := P.one_lt_depth_of_mem_zone ((P.zone b).rim_subset_carrier h)
    obtain ⟨h1, h2⟩ := hN.slice_framing hv (by linarith) (P.notMem_zones_of_mem_rim h)
    exact ⟨⟨lt_of_le_of_ne hv.1 fun e => hN.strand_level_notMem_rim ρ false (e ▸ h),
      lt_of_le_of_ne hv.2 fun e => hN.strand_level_notMem_rim ρ true (e ▸ h)⟩, h1, h2,
      hN.colour_eq hv hd (P.notMem_zones_of_mem_rim h)⟩
  obtain ⟨hs', h0, hfr, hcol⟩ := hend hK hs hr
  -- inside the zone the points are common
  have hin : ∀ u ∈ Ioo (0 : ℝ) 1, (K.strand r u).1 ∈ (P.zone b).openPart →
      ∃ ρ, ∃ t ∈ Icc (0 : ℝ) 1, K.strand r u = K'.strand ρ t ∧
        ∃ a > (0 : ℝ), curveVelocity (K.strand r) u = a • curveVelocity (K'.strand ρ) t :=
    fun u hu hz => by
      have hmem : (⟨K.strand r u, (1 : ℝ) • curveVelocity (K.strand r) u,
          (1 : ℝ) • K.framing r u + (0 : ℝ) • curveVelocity (K.strand r) u,
          K.colouring.ribbon r⟩ : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
            TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ K.strandFigure D.height :=
        ⟨r, u, Ioo_subset_Icc_self hu, hKr.inner r u hu, 1, one_pos, 1, one_pos, 0, rfl⟩
      obtain ⟨⟨ρ, t, ht, -, a, ha, c, -, e, he⟩, -⟩ :=
        (Set.ext_iff.1 (hK.agree.trans hK'.agree.symm).1 _).1
          ⟨hmem, Or.inr (mem_iUnion.2 ⟨b, hz⟩)⟩
      obtain ⟨ep, erest⟩ := Sigma.mk.inj_iff.1 he
      have hv := congrArg Prod.fst (eq_of_heq erest)
      simp only [one_smul] at hv
      exact ⟨ρ, t, ht, ep, a, ha, hv⟩
  -- the point is one of the other network
  have hcl : IsClosed (⋃ ρ, K'.strand ρ '' Icc 0 1) := isClosed_iUnion_of_finite fun ρ =>
    (isCompact_Icc.image_of_continuousOn (K'.strand_contMDiffOn ρ).continuousOn).isClosed
  obtain ⟨ρ, w, hw, he⟩ : ∃ ρ, ∃ w ∈ Icc (0 : ℝ) 1, K'.strand ρ w = K.strand r s := by
    suffices K.strand r s ∈ ⋃ ρ, K'.strand ρ '' Icc 0 1 by simpa using this
    by_contra hn
    obtain ⟨η, hη, hsub⟩ := Metric.eventually_nhds_iff.1
      (((K.strand_contMDiffOn r).continuousOn.continuousAt
        (Icc_mem_nhds hs'.1 hs'.2)).eventually_mem (hcl.isOpen_compl.mem_nhds hn))
    obtain ⟨u, hu, huI, hz⟩ := hK.exists_time_mem_zone hs hr hη
    obtain ⟨ρ, t, ht, e, -⟩ := hin u huI hz
    exact hsub (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (mem_iUnion.2 ⟨ρ, t, ht, e.symm⟩)
  obtain ⟨hw', -, hfr', hcol'⟩ := hend hK' hw (he ▸ hr)
  refine ⟨ρ, w, hw, ⟨he.symm, hfr.trans hfr'.symm, ?_⟩, hcol.trans hcol'.symm⟩
  refine exists_velocity_eq_smul_of_frequently (K.strand_contMDiffOn r) (K'.strand_contMDiffOn ρ)
    hs' hw' he.symm ((K.isFramedCurve r).velocity_ne_zero hs)
    ((K'.isFramedCurve ρ).velocity_ne_zero hw) fun η hη => ?_
  set bad : Set (X.carrier × ℝ) := (⋃ ρ' ∈ ({ρ}ᶜ : Set (Fin K'.graph.ribbons)),
    K'.strand ρ' '' Icc 0 1) ∪ K'.strand ρ '' (Icc 0 1 \ Ioo (w - η) (w + η)) with hbad
  have hbadc : IsClosed bad := ((Set.toFinite _).isClosed_biUnion fun ρ' _ =>
      (isCompact_Icc.image_of_continuousOn (K'.strand_contMDiffOn ρ').continuousOn).isClosed).union
    ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
      ((K'.strand_contMDiffOn ρ).continuousOn.mono sdiff_subset)).isClosed
  have hnb : K.strand r s ∉ bad := by
    rintro (h | ⟨t, ht, e⟩)
    · obtain ⟨ρ', hρ', t, ht, e⟩ := mem_iUnion₂.1 h
      exact hρ' (K'.strand_injective ρ' ρ t ht w hw (e.trans he.symm)).1
    · obtain ⟨-, rfl⟩ := K'.strand_injective ρ ρ t ht.1 w hw (e.trans he.symm)
      exact ht.2 ⟨by linarith, by linarith⟩
  obtain ⟨η', hη', hsub⟩ := Metric.eventually_nhds_iff.1
    (((K.strand_contMDiffOn r).continuousOn.continuousAt
      (Icc_mem_nhds hs'.1 hs'.2)).eventually_mem (hbadc.isOpen_compl.mem_nhds hnb))
  obtain ⟨u, hu, huI, hz⟩ := hK.exists_time_mem_zone hs hr (lt_min hη hη')
  have h1 := min_le_left η η'
  have h2 := min_le_right η η'
  obtain ⟨ρ', t, ht, e, hv⟩ := hin u huI hz
  have hgood : K.strand r u ∉ bad :=
    hsub (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  obtain rfl : ρ' = ρ := by
    by_contra hne
    exact hgood (Or.inl (mem_biUnion (show ρ' ∈ ({ρ}ᶜ : Set _) from hne) ⟨t, ht, e.symm⟩))
  have ht' : t ∈ Ioo (w - η) (w + η) :=
    by_contra fun h => hgood (Or.inr ⟨t, ⟨ht, h⟩, e.symm⟩)
  exact ⟨u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, t, ht', e, hv⟩

/-- **Two drawn networks agree over the closed zones.** -/
theorem agreeOn_zone_carrier (hKr : K.IsInRegion D) (hK' : IsDrawnAlong P G' V' E' disc' K')
    (hK'r : K'.IsInRegion D) (b : X.Bulk) :
    Network.AgreeOn D.height K K' (P.zone b).carrier := by
  refine Network.AgreeOn.of_inter_of_sdiff (O := (P.zone b).openPart)
    ((hK.agree.trans hK'.agree.symm).mono fun x hx => Or.inr (mem_iUnion.2 ⟨b, hx.2⟩)) ?_
  have hrim : ∀ {x}, x ∈ (P.zone b).carrier \ (P.zone b).openPart → x ∈ (P.zone b).rim :=
    fun {x} hx => ((P.zone b).openPart_union_rim.symm ▸ hx.1).resolve_left hx.2
  refine ⟨Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩, ?_⟩
  · obtain ⟨⟨r, s, hs, ht, a, ha, c, hc, e, rfl⟩, hzS⟩ := hz
    obtain ⟨ρ, t, ht', hsame, hcol⟩ := hK.exists_sameAt_zone_rim hKr hK' hs (hrim hzS)
    exact ⟨Network.mem_strandFigure_of_sameAt ht' hsame hcol ht ha hc, hzS⟩
  · obtain ⟨⟨r, s, hs, ht, a, ha, c, hc, e, rfl⟩, hzS⟩ := hz
    obtain ⟨ρ, t, ht', hsame, hcol⟩ := hK'.exists_sameAt_zone_rim hK'r hK hs (hrim hzS)
    exact ⟨Network.mem_strandFigure_of_sameAt ht' hsame hcol ht ha hc, hzS⟩
  · have hnone : ∀ {N : Network X} {G V E : Set X.carrier} {d : X.carrier → Net.Disc X.carrier},
        IsDrawnAlong P G V E d N → {w ∈ N.couponFigure |
          ∃ q, (w.1 q).1 ∈ (P.zone b).carrier \ (P.zone b).openPart} = ∅ := fun hN => by
      refine eq_empty_of_forall_notMem ?_
      rintro w ⟨hw, q, hq⟩
      obtain ⟨c, hc⟩ := Network.exists_plaque_of_mem_couponFigure hw
      obtain ⟨q', hq', e⟩ := hc q
      rw [show (w.1 q).1 = _ from congrArg Prod.fst e] at hq
      exact hN.plaque_ne_of_mem_rim (hrim hq) c hq' rfl
    rw [hnone hK, hnone hK']

end IsDrawnAlong

end DefectTQFT.FRS

end
