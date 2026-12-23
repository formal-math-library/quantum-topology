/-
Disjoint strips about the arcs into all saddles of a sheet flow and the field with three saddles
in each.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.ChartCarry
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Model

/-!
# Three saddles in each of disjoint strips

The arcs into distinct saddles of a sheet flow are disjoint up to their ends on the rim, so they
lie in disjoint boxes.  In each box the field is changed by the shift of the model.

## Main definitions

* `Canon.Sutured.SheetFlow.StripFamily`
* `Canon.Sutured.SheetFlow.StripFamily.field`, `Canon.Sutured.SheetFlow.StripFamily.model`

## Main results

* `Canon.Sutured.SheetFlow.exists_stripFamily`
* `Canon.Sutured.SheetFlow.StripFamily.rateAlong_field`
-/

noncomputable section

open Set Filter Topology Function Module
open scoped Manifold ContDiff

namespace Canon.Sutured.SheetFlow

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {P : Piece N} {s : N → ℝ}
  {φ : N → ℂ} {θ : ℝ → N → N}

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinates of a strip and its sizes. -/
structure StripData (N : Type) [TopologicalSpace N] where
  /-- The end with positive coordinate. -/
  first : ℝ
  /-- The end with negative coordinate. -/
  second : ℝ
  /-- The coordinates. -/
  chart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N
  /-- The width. -/
  width : ℝ
  /-- The margin. -/
  margin : ℝ
  /-- The graph over the positive end. -/
  top : ℝ → ℝ
  /-- The graph over the negative end. -/
  bot : ℝ → ℝ

/-- Twice the box of a strip, in the manifold. -/
def StripData.region (S : StripData N) : Set N :=
  S.chart '' stripBox S.first S.second (2 * S.width) (2 * S.margin)

/-- Strips with disjoint regions about the arcs into all saddles. -/
structure StripFamily (G : SheetFlow o P.height s φ) where
  /-- The strip at each saddle. -/
  strip : Fin G.size → StripData N
  /-- Each is a strip about the arcs. -/
  isStrip : ∀ z, G.IsStrip z (strip z).first (strip z).second (strip z).chart (strip z).width
    (strip z).margin (strip z).top (strip z).bot
  /-- The regions are disjoint. -/
  disjoint : Pairwise (Disjoint on fun z => (strip z).region)

variable {G : SheetFlow o P.height s φ}

/-- A point of an arc into a saddle tends to it. -/
theorem IsBranchChart.tendsto_flow [T2Space N] {z : Fin G.size} {a b : ℝ}
    {Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) N} (hΦ : G.IsBranchChart z a b Φ)
    (hθ : IsFlowOf θ G.field) {v : ℝ} (hv : v ∈ Icc b a) :
    Tendsto (fun t => θ t (Φ (point 0 v 0))) atTop (𝓝 (G.saddle z)) := by
  have hmem : ∀ t ≥ (0 : ℝ), point 0 (v * Real.exp (-t)) 0 ∈ Φ.source := fun t ht => by
    refine hΦ.segment_subset _ ?_
    have h1 := Real.exp_pos (-t)
    have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    constructor <;> rcases le_total 0 v with h | h <;> nlinarith [hv.1, hv.2, hΦ.pos, hΦ.neg]
  set γ : ℝ → N := fun t => Φ (point 0 (v * Real.exp (-t)) 0)
  have hγ : IsMIntegralCurveOn (I := 𝓡 3) γ (fun y => G.field y) (Ici 0) := fun t ht => by
    have hd : HasDerivAt (fun r => point 0 (v * Real.exp (-r)) 0)
        (point 0 (-(v * Real.exp (-t))) 0) t := by
      have hpi : HasDerivAt (fun r => ![(0 : ℝ), v * Real.exp (-r), 0])
          ![0, -(v * Real.exp (-t)), 0] t := hasDerivAt_pi.2 fun i => by
        fin_cases i
        · exact hasDerivAt_const t (0 : ℝ)
        · exact ((hasDerivAt_neg t).exp.const_mul v).congr_deriv (by simp)
        · exact hasDerivAt_const t (0 : ℝ)
      exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t hpi
    refine HasMFDerivAt.hasMFDerivWithinAt ((((hΦ.contMDiffOn.contMDiffAt
      (Φ.open_source.mem_nhds (hmem t ht))).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
        hd.hasFDerivAt.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.ext fun r : ℝ => ?_))
    show mfderiv (𝓡 3) (𝓡 3) Φ (point 0 (v * Real.exp (-t)) 0)
      (r • point 0 (-(v * Real.exp (-t))) 0) = r • G.field (γ t)
    rw [← hΦ.field_eq _ (hmem t ht) rfl]
    exact map_smul _ r _
  have hlim : Tendsto γ atTop (𝓝 (G.saddle z)) := by
    rw [← hΦ.map_zero]
    refine (Φ.continuousAt (hΦ.segment_subset 0 ⟨hΦ.neg.le, hΦ.pos.le⟩)).tendsto.comp ?_
    have hc : Continuous fun c : ℝ => point 0 c 0 :=
      (contDiff_point (n := ∞) contDiff_const contDiff_id contDiff_const).continuous
    refine (hc.tendsto 0).comp ?_
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul v
  refine hlim.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  rw [eq_flow_Ici G.contMDiff_field hθ hγ ht]
  simp [γ]

/-- **Disjoint strips about all arcs.** -/
theorem exists_stripFamily [T2Space N] [CompactSpace N] (G : SheetFlow o P.height s φ)
    (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hθ : IsFlowOf θ G.field) :
    Nonempty (StripFamily G) := by
  choose a b Φ hΦ using fun z => G.exists_branchChart hφ hs hθ z
  choose δ₀ top bot hδ₀ hstrip using fun z =>
    (hΦ z).exists_isStrip P.isCompactSide.contMDiff hs.continuous
  -- the arcs are apart
  set K : Fin G.size → Set N := fun z => Φ z '' stripBox (a z) (b z) 0 0
  have hseg : ∀ z, ∀ p ∈ stripBox (a z) (b z) 0 0,
      p = point 0 (p 1) 0 ∧ p 1 ∈ Icc (b z) (a z) := fun z p hp => by
    obtain ⟨h0, h1, h2, h3⟩ := hp
    refine ⟨?_, by linarith, by linarith⟩
    conv_lhs => rw [← point_eta p, abs_nonpos_iff.1 h0, abs_nonpos_iff.1 h3]
  have hK : Pairwise (Disjoint on K) := fun z z' hne => Set.disjoint_left.2 fun x hx hx' => by
    obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨q, hq, hqp⟩ := hx'
    refine hne (G.injective (tendsto_nhds_unique ((hΦ z).tendsto_flow hθ (hseg z p hp).2) ?_))
    rw [← (hseg z p hp).1, ← hqp, (hseg z' q hq).1]
    exact (hΦ z').tendsto_flow hθ (hseg z' q hq).2
  have hKc : ∀ z, IsCompact (K z) := fun z =>
    (isCompact_stripBox _ _ _ _).image_of_continuousOn ((Φ z).continuousOn.mono fun p hp => by
      rw [(hseg z p hp).1]; exact (hΦ z).segment_subset _ (hseg z p hp).2)
  have hsep : ∀ z z', ∃ U V : Set N, IsOpen U ∧ IsOpen V ∧ K z ⊆ U ∧ K z' ⊆ V ∧
      (z ≠ z' → Disjoint U V) := fun z z' => by
    by_cases hne : z = z'
    · exact ⟨univ, univ, isOpen_univ, isOpen_univ, subset_univ _, subset_univ _,
        fun h => absurd hne h⟩
    · obtain ⟨U, V, h1, h2, h3, h4, h5⟩ :=
        SeparatedNhds.of_isCompact_isCompact (hKc z) (hKc z') (hK hne)
      exact ⟨U, V, h1, h2, h3, h4, fun _ => h5⟩
  choose U V hU hV hKU hKV hdis using hsep
  set O : Fin G.size → Set N := fun z => ⋂ z', U z z' ∩ V z' z
  have hO : ∀ z, IsOpen (O z) := fun z => isOpen_iInter_of_finite fun z' => (hU _ _).inter (hV _ _)
  have hKO : ∀ z, K z ⊆ O z := fun z => subset_iInter fun z' => subset_inter (hKU _ _) (hKV _ _)
  -- small enough boxes are in these open sets
  have hsmall : ∀ z, ∀ᶠ q in 𝓝 ((0 : ℝ), (0 : ℝ)),
      stripBox (a z) (b z) q.1 q.2 ⊆ (Φ z).source ∩ Φ z ⁻¹' O z := by
    intro z
    have hW : IsOpen ((Φ z).source ∩ Φ z ⁻¹' O z) := (Φ z).isOpen_inter_preimage (hO z)
    set c : ℝ × ℝ × ℝ → E3 := fun t => point t.1 t.2.1 t.2.2
    have hc : Continuous c := (contDiff_point (n := ∞) contDiff_fst (contDiff_fst.comp contDiff_snd)
      (contDiff_snd.comp contDiff_snd)).continuous
    have hsub : ({0} ×ˢ Icc (b z) (a z) ×ˢ {0} : Set (ℝ × ℝ × ℝ)) ⊆
        c ⁻¹' ((Φ z).source ∩ Φ z ⁻¹' O z) := by
      rintro ⟨u, v, w⟩ ⟨rfl, hv, rfl⟩
      exact ⟨(hΦ z).segment_subset v hv, hKO z ⟨point 0 v 0,
        show point 0 v 0 ∈ stripBox (a z) (b z) 0 0 from
          ⟨by simp, by simpa using hv.1, by simpa using hv.2, by simp⟩, rfl⟩⟩
    obtain ⟨η, hη, hηsub⟩ := (isCompact_singleton.prod (isCompact_Icc.prod
      isCompact_singleton)).exists_thickening_subset_open (hW.preimage hc) hsub
    filter_upwards [Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ)) hη] with q hq p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
      sub_zero] at hq
    rw [← point_eta p]
    refine hηsub (show (p 0, p 1, p 2) ∈ _ from Metric.mem_thickening_iff.2
      ⟨(0, max (b z) (min (p 1) (a z)), 0), ⟨rfl, ⟨le_max_left _ _, max_le ((hΦ z).neg.trans
        (hΦ z).pos).le (min_le_right _ _)⟩, rfl⟩, ?_⟩)
    have h1 := le_abs_self q.1
    have h2 := le_abs_self q.2
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    refine ⟨by linarith [hp.1], ?_, by linarith [hp.2.2.2]⟩
    rw [abs_lt]
    rcases le_total (p 1) (a z) with h | h
    · rw [min_eq_left h]
      rcases le_total (b z) (p 1) with h' | h'
      · rw [max_eq_right h']; constructor <;> linarith
      · rw [max_eq_left h']; constructor <;> linarith [hp.2.1]
    · rw [min_eq_right h, max_eq_right ((hΦ z).neg.trans (hΦ z).pos).le]
      constructor <;> linarith [hp.2.2.1]
  have hsize : ∀ z, ∃ (δ σ : ℝ), G.IsStrip z (a z) (b z) (Φ z) σ δ (top z) (bot z) ∧
      stripBox (a z) (b z) (2 * σ) (2 * δ) ⊆ (Φ z).source ∩ Φ z ⁻¹' O z := by
    intro z
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hsmall z)
    set δ := min (δ₀ z) (η / 3)
    have hδ : δ ∈ Ioc 0 (δ₀ z) := ⟨lt_min (hδ₀ z) (by linarith), min_le_left _ _⟩
    obtain ⟨σ, hσ, hσ'⟩ := ((hstrip z δ hδ).and (Ioo_mem_nhdsGT (half_pos hη))).exists
    refine ⟨δ, σ, hσ, hball (y := (2 * σ, 2 * δ)) ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff,
      abs_of_pos (by linarith [hσ'.1]), abs_of_pos (by linarith [hδ.1])]
    exact ⟨by linarith [hσ'.2], by linarith [min_le_right (δ₀ z) (η / 3)]⟩
  choose δ σ hS hbox using hsize
  refine ⟨⟨fun z => ⟨a z, b z, Φ z, σ z, δ z, top z, bot z⟩, hS, fun z z' hne => ?_⟩⟩
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, hqp⟩ := hx'
  have h1 : Φ z p ∈ U z z' := (mem_iInter.1 (hbox z hp).2 z').1
  have h2 : Φ z p ∈ V z z' := hqp ▸ (mem_iInter.1 (hbox z' hq).2 z).2
  exact Set.disjoint_left.1 (hdis z z' hne) h1 h2

namespace StripFamily

variable (F : StripFamily G)

/-- The changed field. -/
def field (ε : ℝ) (x : N) : EuclideanSpace ℝ (Fin 3) :=
  G.field x + ∑ z, carryField (F.strip z).chart (StripModel.shift (F.strip z).first
    (F.strip z).second (F.strip z).width (F.strip z).margin ε) x

/-- The changed field in the coordinates of a strip, on the plane. -/
def model (z : Fin G.size) (ε u v : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  point (ε * StripModel.speed (u / ε))
    (StripModel.lift (3 * StripModel.bound (F.strip z).first (F.strip z).second
      (F.strip z).margin) (u / ε) - v) 0

/-- A width that all shifts fit. -/
def Fits (ε : ℝ) : Prop := 0 < ε ∧ ∀ z, 4 * ε ≤ (F.strip z).width

/-- Small widths fit. -/
theorem eventually_fits : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F.Fits ε := by
  refine (eventually_mem_nhdsWithin.and (eventually_all.2 fun z => ?_))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (F.strip z).width / 4 by
    linarith [(F.isStrip z).width_pos])] with ε hε
  linarith [hε.2]

/-- In a strip only its own shift moves the field. -/
theorem field_apply {ε : ℝ} (hε : F.Fits ε) (z : Fin G.size) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ stripBox (F.strip z).first (F.strip z).second (2 * (F.strip z).width)
      (2 * (F.strip z).margin)) :
    F.field ε ((F.strip z).chart p) = G.field ((F.strip z).chart p) +
      carryField (F.strip z).chart (StripModel.shift (F.strip z).first
        (F.strip z).second (F.strip z).width (F.strip z).margin ε) ((F.strip z).chart p) := by
  rw [field, Finset.sum_eq_single z (fun z' _ hne => ?_) (by simp)]
  have h' := (F.isStrip z').width_pos
  refine carryField_eq_zero (fun q hq => StripModel.shift_eq_zero h' (F.isStrip z').margin.1 hε.1
    (by linarith [hε.1, hε.2 z']) hq) fun h => ?_
  exact Set.disjoint_left.1 (F.disjoint hne) h ⟨p, hp, rfl⟩

/-- Off the regions the field is the old one. -/
theorem field_eq {ε : ℝ} (hε : F.Fits ε) {x : N} (hx : ∀ z, x ∉ (F.strip z).region) :
    F.field ε x = G.field x := by
  rw [field, Finset.sum_eq_zero fun z _ => carryField_eq_zero (fun q hq =>
    StripModel.shift_eq_zero (F.isStrip z).width_pos (F.isStrip z).margin.1 hε.1
      (by linarith [hε.1, hε.2 z]) hq) (hx z), add_zero]

/-- The changed field is smooth. -/
theorem contMDiff_field [T2Space N] {ε : ℝ} (hε : F.Fits ε) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, F.field ε x⟩ : TangentBundle (𝓡 3) N) :=
  ContMDiff.add_section G.contMDiff_field (ContMDiff.sum_section fun z _ =>
    contMDiff_carryField (F.isStrip z).mem_atlas (isCompact_stripBox _ _ _ _)
      (F.isStrip z).box_subset StripModel.contDiff_shift.contDiffOn fun q hq =>
        StripModel.shift_eq_zero (F.isStrip z).width_pos (F.isStrip z).margin.1 hε.1
          (by linarith [hε.1, hε.2 z]) hq)

/-- On the plane of a box the field is the image of the model. -/
theorem field_eq_model {ε : ℝ} (hε : F.Fits ε) (z : Fin G.size) {u v : ℝ}
    (hu : |u| ≤ 2 * (F.strip z).width) (hv : (F.strip z).second - (F.strip z).margin ≤ v)
    (hv' : v ≤ (F.strip z).first + (F.strip z).margin) :
    F.field ε ((F.strip z).chart (point u v 0)) =
      mfderiv (𝓡 3) (𝓡 3) (F.strip z).chart (point u v 0) (F.model z ε u v) := by
  have S := F.isStrip z
  have hp : point u v 0 ∈ stripBox (F.strip z).first (F.strip z).second
      (2 * (F.strip z).width) (2 * (F.strip z).margin) :=
    ⟨hu, by simp only [point_one]; linarith [S.margin.1],
      by simp only [point_one]; linarith [S.margin.1], by simp [S.width_pos.le]⟩
  rw [F.field_apply hε z hp, carryField_apply _ (S.box_subset hp)]
  have h := S.field_eq _ (S.box_subset hp) rfl
  rw [← h, model]
  have e := StripModel.shift_add (a := (F.strip z).first) (b := (F.strip z).second) (ε := ε)
    (p := point u v 0) S.width_pos S.margin.1 hv hv' rfl
  simp only [point_zero, point_one] at e ⊢
  rw [← e]
  exact (map_add _ _ _).symm

/-- Along the changed field a function in a strip has the rate of the model. -/
theorem rateAlong_field {ε : ℝ} (hε : F.Fits ε) (z : Fin G.size) {u v : ℝ}
    (hu : |u| ≤ 2 * (F.strip z).width) (hv : (F.strip z).second - (F.strip z).margin ≤ v)
    (hv' : v ≤ (F.strip z).first + (F.strip z).margin) {g : N → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) :
    rateAlong (F.field ε) g ((F.strip z).chart (point u v 0)) =
      fderiv ℝ (fun q => g ((F.strip z).chart q)) (point u v 0) (F.model z ε u v) := by
  have S := F.isStrip z
  rw [rateAlong, F.field_eq_model hε z hu hv hv', S.toIsBranchChart.fderiv_comp hg (S.box_subset
    (show point u v 0 ∈ _ from ⟨hu, by simp only [point_one]; linarith [S.margin.1],
      by simp only [point_one]; linarith [S.margin.1], by simp [S.width_pos.le]⟩))]

/-- Where a region meets the sheet in the side, it is on the plane, and as far as the width is
between the graphs. -/
theorem coords_of_mem_region {z : Fin G.size} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ stripBox (F.strip z).first (F.strip z).second (2 * (F.strip z).width)
      (2 * (F.strip z).margin)) (hx0 : 0 ≤ P.height ((F.strip z).chart p))
    (hx1 : φ ((F.strip z).chart p) = 1) :
    p = point (p 0) (p 1) 0 ∧ (|p 0| ≤ (F.strip z).width →
      p 1 ∈ Icc ((F.strip z).bot (p 0)) ((F.strip z).top (p 0))) := by
  have S := F.isStrip z
  have h2 : p 2 = 0 := (S.sheet_iff p (S.box_subset hp) hx0).1 hx1
  have e : p = point (p 0) (p 1) 0 := by conv_lhs => rw [← point_eta p, h2]
  refine ⟨e, fun hu => ((S.height_iff (p 0) (p 1) hu hp.2.1 hp.2.2.1).2).1 ?_⟩
  rw [← e]
  exact hx0

end StripFamily

end Canon.Sutured.SheetFlow
