import Canon.CobordismLow.DimensionOne.Proofs.Circles.Regular
import Canon.CobordismLow.DimensionOne.Proofs.Open.Curve

/-!
# The arcs of a member

The component of a point of a member is the image of the path of the framing through it.  In a
member without compact piece it is an arc which leaves every compact part of the member.  As the
time has no extremum over the outer intervals, an arc meets a window reaching into both, in a
connected set of flow times.

## Main results

* `CobordismLow.DimensionOne.exists_componentPath`: the component of a point.
* `CobordismLow.DimensionOne.exists_arc`: in an open member it is an arc.
* `CobordismLow.DimensionOne.ordConnected_time_preimage`: its part in a window is connected.
* `CobordismLow.DimensionOne.exists_time_mem_Icc`: it meets every window.
-/

open Set Filter Topology Canon.Bordism

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} {σ : BordismFamily 1 m k a.len}
  (φ : Framing σ.total) {s : Canon.TopologicalSimplex a.len}

/-- The component of a point of a member is the image of the path of the framing through it, open
and closed in the member; it is compact, or the path is injective and brings compact parts of the
member back to compact sets of times. -/
theorem exists_componentPath {e : Canon.Bordism.Ambient 1} (he : e ∈ memberAt σ s) :
    ∃ (I : Set ℝ) (γ : ℝ → Canon.Bordism.Ambient 1), IsOpen I ∧ IsPreconnected I ∧ (0 : ℝ) ∈ I ∧
      γ 0 = e ∧ IsFramingPath φ s γ I ∧ γ '' I = connectedComponentIn (memberAt σ s) e ∧
      (∃ U : Set (Canon.Bordism.Ambient 1), IsOpen U ∧ U ∩ memberAt σ s = γ '' I) ∧
      (IsCompact (γ '' I) ∨
        InjOn γ I ∧ ∀ C ⊆ memberAt σ s, IsCompact C → IsCompact (I ∩ γ ⁻¹' C)) := by
  obtain ⟨N, hN, hS⟩ := σ.isBordismFamily_total.exists_chart
  have he' := mem_preimage_inclPoint_iff hN (show (e, s) ∈ σ.total from he)
  obtain ⟨I, g, hI, hIc, h0, hg0, hg, -, ⟨U, hU, hUg⟩, hcl, hdich⟩ :=
    (isTangentField_coordField (φ := φ) hN hS).exists_componentPath he'
  let γ := fun x ↦ inclLinear 1 N (g x)
  have hpath : IsFramingPath φ s γ I := hg.isFramingPath hN
  have hγ0 : γ 0 = e := by
    change inclLinear 1 N (g 0) = e
    rw [hg0]
    exact inclLinear_projLinear_of_mem hN (show (e, s) ∈ σ.total from he)
  have hsub : γ '' I ⊆ memberAt σ s := by
    rintro _ ⟨x, hx, rfl⟩
    exact hpath.mem hx
  have hback : ∀ y ∈ memberAt σ s, projLinear 1 N y ∈ g '' I → y ∈ γ '' I := fun y hy ⟨x, hx, hxy⟩ ↦
    ⟨x, hx, (congrArg (inclLinear 1 N) hxy).trans
      (inclLinear_projLinear_of_mem hN (show (y, s) ∈ σ.total from hy))⟩
  have himg : projLinear 1 N '' (γ '' I) = g '' I := by
    rw [image_image]
    exact image_congr fun x _ ↦ projLinear_inclLinear (g x)
  have hU' : IsOpen (projLinear 1 N ⁻¹' U) := hU.preimage (projLinear 1 N).continuous
  have hUA : projLinear 1 N ⁻¹' U ∩ memberAt σ s = γ '' I := by
    refine Subset.antisymm (fun y hy ↦ hback y hy.2
      (hUg.subset ⟨hy.1, mem_preimage_inclPoint_iff hN (show (y, s) ∈ σ.total from hy.2)⟩))
      fun y hy ↦ ⟨?_, hsub hy⟩
    exact (hUg.symm.subset (himg.subset ⟨y, hy, rfl⟩)).1
  have hcl' : closure (γ '' I) ∩ memberAt σ s ⊆ γ '' I := fun y hy ↦ hback y hy.2 <|
    hcl ⟨himg ▸ image_closure_subset_closure_image (projLinear 1 N).continuous ⟨y, hy.1, rfl⟩,
      mem_preimage_inclPoint_iff hN (show (y, s) ∈ σ.total from hy.2)⟩
  refine ⟨I, γ, hI, hIc, h0, hγ0, hpath,
    eq_connectedComponentIn (hIc.image γ hpath.continuousOn) ⟨0, h0, hγ0⟩ hsub hU' hUA hcl',
    ⟨_, hU', hUA⟩, hdich.imp (fun h ↦ ?_) fun ⟨hinj, hprop⟩ ↦ ⟨fun x hx y hy hxy ↦
      hinj hx hy (Function.LeftInverse.injective projLinear_inclLinear hxy), fun C hC hCc ↦ ?_⟩⟩
  · rw [show γ '' I = inclLinear 1 N '' (g '' I) by rw [image_image]]
    exact h.image (inclLinear 1 N).continuous
  · have hCN : projLinear 1 N '' C ⊆ {y | (y, s) ∈ inclPoint N ⁻¹' σ.total} := by
      rintro _ ⟨y, hy, rfl⟩
      exact mem_preimage_inclPoint_iff hN (show (y, s) ∈ σ.total from hC hy)
    convert hprop _ hCN (hCc.image (projLinear 1 N).continuous) using 1
    ext x
    refine and_congr_right fun hx ↦ ⟨fun h ↦ ⟨γ x, h, projLinear_inclLinear (g x)⟩, ?_⟩
    rintro ⟨y, hy, hyx⟩
    change γ x ∈ C
    rwa [show γ x = y from (congrArg (inclLinear 1 N) hyx).symm.trans
      (inclLinear_projLinear_of_mem hN (show (y, s) ∈ σ.total from hC hy))]

/-- In a member without compact piece the component of a point is an arc. -/
theorem exists_arc (hσ : HasNoCompactPiece σ) {e : Canon.Bordism.Ambient 1}
    (he : e ∈ memberAt σ s) :
    ∃ (I : Set ℝ) (γ : ℝ → Canon.Bordism.Ambient 1), IsOpen I ∧ IsPreconnected I ∧ (0 : ℝ) ∈ I ∧
      γ 0 = e ∧ IsFramingPath φ s γ I ∧ γ '' I = connectedComponentIn (memberAt σ s) e ∧
      (∃ U : Set (Canon.Bordism.Ambient 1), IsOpen U ∧ U ∩ memberAt σ s = γ '' I) ∧
      InjOn γ I ∧ ∀ C ⊆ memberAt σ s, IsCompact C → IsCompact (I ∩ γ ⁻¹' C) := by
  obtain ⟨I, γ, hI, hIc, h0, hγ0, hpath, himg, ⟨U, hU, hUA⟩, hdich⟩ := exists_componentPath φ he
  refine ⟨I, γ, hI, hIc, h0, hγ0, hpath, himg, ⟨U, hU, hUA⟩, hdich.resolve_left fun hc ↦ ?_⟩
  have h := hσ s U hU (hUA ▸ hc)
  rw [hUA] at h
  exact h.subset (show e ∈ γ '' I from ⟨0, h0, hγ0⟩)

/-- A function on an open interval which is proper above the starting value, starts upwards below
a level and has no critical value below it, reaches the level. -/
theorem exists_eq_of_isCompact {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) {f f' : ℝ → ℝ} {α : ℝ} (hd : ∀ x ∈ I, HasDerivAt f (f' x) x)
    (hreg : ∀ x ∈ I, f x < α → f' x ≠ 0) (hK : IsCompact (I ∩ f ⁻¹' Icc (f x₀) α))
    (hα : f x₀ < α) (hpos : 0 < f' x₀) : ∃ x ∈ I, f x = α := by
  by_contra hne
  push Not at hne
  have hcont : ContinuousOn f I := fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt
  have hlt : ∀ x ∈ I, f x < α := fun x hx ↦ lt_of_not_ge fun hle ↦ by
    obtain ⟨y, hy, hyα⟩ := hIc.intermediate_value hx₀ hx hcont ⟨hα.le, hle⟩
    exact hne y hy hyα
  -- beyond the starting point the function stays above the starting value
  have hge : ∀ x ∈ I, x₀ ≤ x → f x₀ ≤ f x := fun x hx hle ↦ by
    by_contra hlow
    rw [not_le] at hlow
    have hne' : x₀ ≠ x := fun h ↦ by simp [h] at hlow
    have hsub : Icc x₀ x ⊆ I := hIc.ordConnected.out hx₀ hx
    obtain ⟨z, hz, hzmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hle)
      (hcont.mono hsub)
    obtain ⟨y, hy, hyval⟩ : ∃ y ∈ Ioc x₀ x, f x₀ < f y := by
      have h := (hasDerivAt_iff_tendsto_slope.1 (hd x₀ hx₀)).eventually (lt_mem_nhds hpos)
      have h' : ∀ᶠ y in 𝓝[>] x₀, 0 < slope f x₀ y ∧ y ∈ Ioc x₀ x :=
        (h.filter_mono (nhdsGT_le_nhdsNE x₀)).and (Ioc_mem_nhdsGT (hle.lt_of_ne hne'))
      obtain ⟨y, hy, hy'⟩ := h'.exists
      refine ⟨y, hy', ?_⟩
      rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.2 hy'.1)] at hy
      linarith
    have hzy : f y ≤ f z := hzmax (Ioc_subset_Icc_self hy)
    have hzI : z ∈ Ioo x₀ x :=
      ⟨hz.1.lt_of_ne fun h ↦ by subst h; linarith, hz.2.lt_of_ne fun h ↦ by subst h; linarith⟩
    exact hreg z (hsub hz) (hlt z (hsub hz))
      ((hzmax.isLocalMax (Icc_mem_nhds hzI.1 hzI.2)).hasDerivAt_eq_zero (hd z (hsub hz)))
  obtain ⟨z, hz, hzmax⟩ := hK.exists_isGreatest ⟨x₀, hx₀, le_refl (f x₀), hα.le⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hI z hz.1
  have hz' : z + ε / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  have hx₀z : x₀ ≤ z := hzmax ⟨hx₀, le_refl (f x₀), hα.le⟩
  have := hzmax ⟨hz', hge _ hz' (by linarith), (hlt _ hz').le⟩
  linarith

variable {γ : ℝ → Canon.Bordism.Ambient 1} {I : Set ℝ} {α β : ℝ}

/-- Along a path the time is not critical over one of the intervals. -/
theorem IsFramingPath.deriv_time_ne_zero (h : IsFramingPath φ s γ I) {x : ℝ} (hx : x ∈ I)
    {j : Fin (k 0 + 1)}
    (hj : (γ x).2 0 ∈ Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s)) :
    (φ.vec ⟨(γ x, s), h.mem hx⟩ 0).2 0 ≠ 0 :=
  (surjectsOntoTimesFrom_iff_vec φ ⟨(γ x, s), h.mem hx⟩).1
    (σ.isBordismFamily_total.submersive _ (h.mem hx) 0 j hj)

/-- The part of an arc in a window reaching into both outer intervals is connected. -/
theorem ordConnected_time_preimage (hIc : IsPreconnected I) (h : IsFramingPath φ s γ I)
    (hα : α ≤ (σ.intervals 0).hi 0 s) (hβ : (σ.intervals 0).lo (Fin.last _) s ≤ β) :
    OrdConnected (I ∩ (fun x ↦ (γ x).2 0) ⁻¹' Icc α β) := by
  refine ⟨fun x hx z hz y hy ↦ ?_⟩
  have hsub : Icc x z ⊆ I := hIc.ordConnected.out hx.1 hz.1
  have hd : ∀ w, ∀ hw : w ∈ Ioo x z, HasDerivAt (fun w ↦ (γ w).2 0)
      ((φ.vec ⟨(γ w, s), h.mem (hsub (Ioo_subset_Icc_self hw))⟩ 0).2 0) w := fun w hw ↦
    (h.hasDerivWithinAt_time (hsub (Ioo_subset_Icc_self hw))).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds hw.1 hw.2) (Ioo_subset_Icc_self.trans hsub))
  have hbox : ∀ w ∈ I, (γ w).2 0 ∈
      Ioo ((σ.intervals 0).lo 0 s) ((σ.intervals 0).hi (Fin.last _) s) :=
    fun w hw ↦ σ.isBordismFamily_total.mem_box _ (h.mem hw) 0
  have hcont : ContinuousOn (fun w ↦ (γ w).2 0) (Icc x z) := fun w hw ↦
    (h.hasDerivWithinAt_time (hsub hw)).continuousWithinAt.mono hsub
  refine ⟨hsub hy, le_of_not_gt fun hlt ↦ ?_, le_of_not_gt fun hlt ↦ ?_⟩
  · obtain ⟨w, hw, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨y, hy⟩ hcont
    have hwy : (γ w).2 0 < α := lt_of_le_of_lt (hmin hy) hlt
    have hw' : w ∈ Ioo x z :=
      ⟨hw.1.lt_of_ne fun e ↦ by subst e; exact hwy.not_ge hx.2.1,
        hw.2.lt_of_ne fun e ↦ by subst e; exact hwy.not_ge hz.2.1⟩
    exact h.deriv_time_ne_zero φ (hsub hw) ⟨(hbox w (hsub hw)).1.le, hwy.le.trans hα⟩
      ((hmin.isLocalMin (Icc_mem_nhds hw'.1 hw'.2)).hasDerivAt_eq_zero (hd w hw'))
  · obtain ⟨w, hw, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨y, hy⟩ hcont
    have hwy : β < (γ w).2 0 := lt_of_lt_of_le hlt (hmax hy)
    have hw' : w ∈ Ioo x z :=
      ⟨hw.1.lt_of_ne fun e ↦ by subst e; exact hwy.not_ge hx.2.2,
        hw.2.lt_of_ne fun e ↦ by subst e; exact hwy.not_ge hz.2.2⟩
    exact h.deriv_time_ne_zero φ (hsub hw) ⟨hβ.trans hwy.le, (hbox w (hsub hw)).2.le⟩
      ((hmax.isLocalMax (Icc_mem_nhds hw'.1 hw'.2)).hasDerivAt_eq_zero (hd w hw'))

/-- The part of a member in a window inside the box is compact. -/
theorem isCompact_member_window (σ : BordismFamily 1 m k a.len)
    {s : Canon.TopologicalSimplex a.len} {α β : ℝ} (hα : (σ.intervals 0).lo 0 s < α)
    (hβ : β < (σ.intervals 0).hi (Fin.last _) s) :
    IsCompact (memberAt σ s ∩ (fun e ↦ e.2 0) ⁻¹' Icc α β) := by
  let c : ℝ → (Fin 1 → ℝ) × Canon.TopologicalSimplex a.len := fun t ↦ (fun _ ↦ t, s)
  have hc : Continuous c := (continuous_pi fun _ ↦ continuous_id).prodMk continuous_const
  have hsub : c '' Icc α β ⊆ σ.intervals.box := by
    rintro _ ⟨t, ht, rfl⟩ i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact ⟨hα.trans_le ht.1, ht.2.trans_lt hβ⟩
  have he : memberAt σ s ∩ (fun e ↦ e.2 0) ⁻¹' Icc α β =
      Prod.fst '' (σ.total ∩ timeParam ⁻¹' (c '' Icc α β)) := by
    ext e
    constructor
    · rintro ⟨he, ht⟩
      exact ⟨(e, s), ⟨he, e.2 0, ht,
        Prod.ext (funext fun i ↦ congrArg e.2 (Subsingleton.elim 0 i)) rfl⟩, rfl⟩
    · rintro ⟨⟨e', s'⟩, ⟨he, t, ht, hts⟩, rfl⟩
      obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 hts
      exact ⟨he, show e'.2 0 ∈ Icc α β by rw [show e'.2 0 = t from (congrFun h₁ 0).symm]; exact ht⟩
  rw [he]
  exact (σ.isBordismFamily_total.proper _ (isCompact_Icc.image hc) hsub).image continuous_fst

/-- An arc meets every window reaching into both outer intervals. -/
theorem exists_time_mem_Icc (hI : IsOpen I) (hIc : IsPreconnected I) (hne : I.Nonempty)
    (h : IsFramingPath φ s γ I)
    (hprop : ∀ C ⊆ memberAt σ s, IsCompact C → IsCompact (I ∩ γ ⁻¹' C))
    (hα₀ : (σ.intervals 0).lo 0 s < α) (hα : α ≤ (σ.intervals 0).hi 0 s) (hαβ : α ≤ β)
    (hβ : (σ.intervals 0).lo (Fin.last _) s ≤ β)
    (hβ₀ : β < (σ.intervals 0).hi (Fin.last _) s) : ∃ x ∈ I, (γ x).2 0 ∈ Icc α β := by
  obtain ⟨x₀, hx₀⟩ := hne
  classical
  let f : ℝ → ℝ := fun x ↦ (γ x).2 0
  let v : ℝ → ℝ := fun x ↦ (framingVec φ (γ x, s)).2 0
  have hd : ∀ x ∈ I, HasDerivAt f (v x) x := fun x hx ↦ by
    have := (h.hasDerivWithinAt_time hx).hasDerivAt (hI.mem_nhds hx)
    simpa [v, framingVec_of_mem φ (h.mem hx)] using this
  have hbox : ∀ x ∈ I, f x ∈ Ioo ((σ.intervals 0).lo 0 s) ((σ.intervals 0).hi (Fin.last _) s) :=
    fun x hx ↦ σ.isBordismFamily_total.mem_box _ (h.mem hx) 0
  have hcomp : ∀ c d, (σ.intervals 0).lo 0 s < c → d < (σ.intervals 0).hi (Fin.last _) s →
      IsCompact (I ∩ f ⁻¹' Icc c d) := fun c d hc hd ↦ by
    convert hprop _ inter_subset_left (isCompact_member_window σ hc hd) using 1
    ext x
    exact and_congr_right fun hx ↦ ⟨fun hy ↦ ⟨h.mem hx, hy⟩, fun hy ↦ hy.2⟩
  have hneg : ∀ (c : Set ℝ), IsCompact c → IsCompact ((fun x ↦ -x) ⁻¹' c) := fun c hc ↦
    (Homeomorph.neg ℝ).isCompact_preimage.2 hc
  have hI' : IsOpen ((fun x ↦ -x) ⁻¹' I) := hI.preimage continuous_neg
  have hIc' : IsPreconnected ((fun x ↦ -x) ⁻¹' I) := by
    refine OrdConnected.isPreconnected ⟨fun x hx y hy z hz ↦ ?_⟩
    exact hIc.ordConnected.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
  rcases lt_or_ge (f x₀) α with hlo | hlo
  · have hreg : ∀ x ∈ I, f x < α → v x ≠ 0 := fun x hx hlt ↦ by
      have := h.deriv_time_ne_zero φ hx (j := 0) ⟨(hbox x hx).1.le, hlt.le.trans hα⟩
      simpa [v, framingVec_of_mem φ (h.mem hx)] using this
    have hK := hcomp (f x₀) α (hbox x₀ hx₀).1 (hαβ.trans_lt hβ₀)
    rcases (hreg x₀ hx₀ hlo).lt_or_gt with hv | hv
    · obtain ⟨x, hx, hxα⟩ := exists_eq_of_isCompact hI' hIc' (x₀ := -x₀) (f := fun x ↦ f (-x))
        (f' := fun x ↦ -v (-x)) (α := α) (by simpa using hx₀)
        (fun x hx ↦ by simpa [Function.comp_def] using (hd (-x) hx).comp x (hasDerivAt_neg x))
        (fun x hx hlt ↦ neg_ne_zero.2 (hreg (-x) hx hlt))
        (by simpa [preimage_preimage] using hneg _ hK) (by simpa using hlo) (by simpa using hv)
      exact ⟨-x, hx, hxα.ge, hxα.le.trans hαβ⟩
    · obtain ⟨x, hx, hxα⟩ := exists_eq_of_isCompact hI hIc hx₀ hd hreg hK hlo hv
      exact ⟨x, hx, hxα.ge, hxα.le.trans hαβ⟩
  rcases le_or_gt (f x₀) β with hhi | hhi
  · exact ⟨x₀, hx₀, hlo, hhi⟩
  · have hreg : ∀ x ∈ I, β < f x → v x ≠ 0 := fun x hx hlt ↦ by
      have := h.deriv_time_ne_zero φ hx (j := Fin.last _) ⟨hβ.trans hlt.le, (hbox x hx).2.le⟩
      simpa [v, framingVec_of_mem φ (h.mem hx)] using this
    have hK : IsCompact (I ∩ (fun x ↦ -f x) ⁻¹' Icc (-f x₀) (-β)) := by
      convert hcomp β (f x₀) (hα₀.trans_le hαβ) (hbox x₀ hx₀).2 using 1
      ext x
      simp [mem_preimage, and_comm]
    rcases (hreg x₀ hx₀ hhi).lt_or_gt with hv | hv
    · obtain ⟨x, hx, hxβ⟩ := exists_eq_of_isCompact hI hIc hx₀ (f := fun x ↦ -f x)
        (f' := fun x ↦ -v x) (α := -β) (fun x hx ↦ (hd x hx).neg)
        (fun x hx hlt ↦ neg_ne_zero.2 (hreg x hx (neg_lt_neg_iff.1 hlt))) hK
        (neg_lt_neg hhi) (neg_pos.2 hv)
      have hxβ' : f x = β := neg_injective hxβ
      exact ⟨x, hx, hαβ.trans hxβ'.ge, hxβ'.le⟩
    · obtain ⟨x, hx, hxβ⟩ := exists_eq_of_isCompact hI' hIc' (x₀ := -x₀)
        (f := fun x ↦ -f (-x)) (f' := fun x ↦ v (-x)) (α := -β) (by simpa using hx₀)
        (fun x hx ↦ by
          simpa [Function.comp_def] using ((hd (-x) hx).comp x (hasDerivAt_neg x)).fun_neg)
        (fun x hx hlt ↦ hreg (-x) hx (neg_lt_neg_iff.1 hlt))
        (by simpa [preimage_preimage] using hneg _ hK) (by simpa using neg_lt_neg hhi)
        (by simpa using hv)
      have hxβ' : f (-x) = β := neg_injective hxβ
      exact ⟨-x, hx, hαβ.trans hxβ'.ge, hxβ'.le⟩

end CobordismLow.DimensionOne
