/-
The lens between the core of a band and a graph of a small sine, and the chart at its corner.
-/
import Canon.Lemmas.FloerAnalysis.HS.RoundRegions
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns
import Canon.Lemmas.Manifold3.CrossingChart
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# A lens in a band

In a band `G` the core and the graph of `sin / 4` bound two lenses, the image of
`0 < u < π`, `0 < y < sin u / 4` and the same set in the half turned band
`(u, y) ↦ G (u + π, -y)`.  When two sets meet the band of half width in the core and in the graph,
each lens is a component of the complement of both and a disc.  At the corner `G (0, 0)` there is a
positive chart in which the sets are the axes, and the sign of the orientation of the band tells
in which quarters the band coordinates are below and above the two curves.

## Main results

* `FloerAnalysis.Isotopy.IsBand.component_lens`, `IsBand.nonempty_homeomorph_lens`: a disc
  component.
* `FloerAnalysis.Isotopy.IsBand.exists_cornerChart`: the chart at a corner.
* `FloerAnalysis.Isotopy.IsBand.exists_quarterChart`: the quarters of the two corners.
* `FloerAnalysis.Isotopy.IsBand.isPositive_flipBand`: the half turn changes the orientation.
-/

open Set Filter Topology Metric Function HeegaardFloer Manifold3
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FloerAnalysis.Isotopy

/-- The height of the graph. -/
def lensHeight (u : ℝ) : ℝ := Real.sin u / 4

/-- The graph stays in the band of half width. -/
theorem abs_lensHeight_lt (u : ℝ) : |lensHeight u| < 1 / 2 := by
  rw [lensHeight, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith [Real.abs_sin_le_one u]

/-- The half turn reverses the height of the graph. -/
theorem lensHeight_add_pi (u : ℝ) : lensHeight (u + π) = -lensHeight u := by
  simp [lensHeight, neg_div]

/-- The model of a lens in the band coordinates. -/
def lensModel : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo 0 π ∧ 0 < p.2 ∧ p.2 < lensHeight p.1}

variable {S : Type*} [TopologicalSpace S] {G : ℝ × ℝ → S}

/-- The band after a half turn of both coordinates. -/
def flipBand (G : ℝ × ℝ → S) (p : ℝ × ℝ) : S :=
  G (p.1 + π, -p.2)

/-- The lens of a band. -/
def bandLens (G : ℝ × ℝ → S) : Set S :=
  G '' lensModel

/-- The two lenses of a band, `false` naming the half turned one. -/
def bandLenses (G : ℝ × ℝ → S) (s : Bool) : Set S :=
  if s then bandLens G else bandLens (flipBand G)

/-- The angle of a corner of the lenses, `true` naming the one at angle zero. -/
def cornerAngle (s : Bool) : ℝ :=
  if s then 0 else π

/-- The lenses in the quarters of a corner of a positively oriented band. -/
def lensQuarter : Bool → ZMod 4 → Option Bool
  | true, j => ![some true, none, some false, none] j
  | false, j => ![none, some true, none, some false] j

/-- The model of the lens is open. -/
theorem isOpen_lensModel : IsOpen lensModel :=
  (isOpen_Ioo.preimage continuous_fst).inter ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd ((Real.continuous_sin.div_const 4).comp continuous_fst)))

/-- The model of the lens is convex. -/
theorem convex_lensModel : Convex ℝ lensModel := by
  have h1 : ConcaveOn ℝ (Ioo 0 π) lensHeight := by
    have h := (strictConcaveOn_sin_Icc.concaveOn.subset Ioo_subset_Icc_self (convex_Ioo 0 π)).smul
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    have e : lensHeight = fun u => (1 / 4 : ℝ) • Real.sin u := funext fun u => by
      simp [lensHeight]; ring
    rwa [e]
  have h2 := h1.convex_strict_hypograph.inter ((convex_Ioi (0 : ℝ)).linear_preimage
    (LinearMap.snd ℝ ℝ ℝ))
  convert h2 using 1
  ext p
  simp only [lensModel, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, LinearMap.snd_apply]
  tauto

/-- The model of the lens lies in the strip of half width. -/
theorem abs_snd_lt_of_mem_lensModel {p : ℝ × ℝ} (hp : p ∈ lensModel) : |p.2| < 1 / 2 :=
  (abs_of_pos hp.2.1).trans_lt (hp.2.2.trans_le ((le_abs_self _).trans (abs_lensHeight_lt _).le))

/-- Below a positive height of the graph the angle is in the first half turn. -/
theorem mem_lensModel_of_lt {u y : ℝ} (hu : |u| < π) (hy : 0 < y) (hyh : y < lensHeight u) :
    (u, y) ∈ lensModel := by
  refine ⟨⟨?_, (abs_lt.1 hu).2⟩, hy, hyh⟩
  by_contra h
  have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 h) (abs_lt.1 hu).1.le
  rw [lensHeight] at hyh
  linarith

/-- Between the graph and the axis below it the half turn is in the model. -/
theorem turn_mem_lensModel {u y : ℝ} (hu : |u| < π) (hy : y < 0) (hyh : lensHeight u < y) :
    (u + π, -y) ∈ lensModel := by
  refine ⟨⟨by linarith [(abs_lt.1 hu).1], ?_⟩, by linarith, ?_⟩
  · by_contra h
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := u) (by linarith) (abs_lt.1 hu).2.le
    rw [lensHeight] at hyh
    linarith
  · rw [lensHeight_add_pi]
    linarith

omit [TopologicalSpace S] in
/-- The axis and the graph of the half turned band are those of the band. -/
theorem range_flipBand {k : ℝ → ℝ} (hk : ∀ u, -k u = k (u + π)) :
    range (fun u => flipBand G (u, k u)) = range fun u => G (u, k u) := by
  simp only [flipBand, hk]
  exact (Surjective.range_comp (f := fun u : ℝ => u + π) (fun v => ⟨v - π, by simp⟩)
    fun v => G (v, k v))

variable [ChartedSpace ℂ S] [RiemannSurface S]

namespace IsBand

variable (hG : IsBand G)
include hG

omit [RiemannSurface S] in
/-- The half turn of a band is a band. -/
theorem flipBand : IsBand (Isotopy.flipBand G) := by
  set e : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + π, -p.2)
  have he : ContDiff ℝ ∞ e := (contDiff_fst.add contDiff_const).prodMk contDiff_snd.neg
  refine ⟨hG.contMDiff.comp he.contMDiff, fun s t => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
  · show G (s + 2 * π + π, -t) = G (s + π, -t)
    rw [show s + 2 * π + π = s + π + 2 * π by ring, hG.periodic]
  · let E : Diffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (ℝ × ℝ) ∞ :=
      { toEquiv :=
          { toFun := e
            invFun := fun p => (p.1 - π, -p.2)
            left_inv := fun p => by simp [e]
            right_inv := fun p => by simp [e] }
        contMDiff_toFun := he.contMDiff
        contMDiff_invFun :=
          ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd.neg).contMDiff }
    exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S (E.isLocalDiffeomorph p)
      (hG.isLocalDiffeomorphAt (e p) (by simpa [e] using hp))
  · obtain ⟨h2, k, hk⟩ := hG.injective (e p) (e q) (by simpa [e] using hp) (by simpa [e] using hq) h
    exact ⟨by simpa [e] using h2, k, by simpa [e] using hk⟩

omit [RiemannSurface S] in
/-- The band is open on open sets in the strip. -/
theorem isOpen_image {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hs : ∀ p ∈ O, |p.2| < 1) :
    IsOpen (G '' O) :=
  (Isotopy.isBandSystem (n := Unit) (fun _ => hG) fun _ _ _ _ _ _ _ => rfl).isOpen_image () O hO
    fun p hp => ⟨trivial, abs_lt.1 (hs p hp)⟩

omit [RiemannSurface S] in
/-- The band is injective on a part of the strip that is narrower than a period. -/
theorem injOn {O : Set (ℝ × ℝ)} (hs : ∀ p ∈ O, |p.2| < 1)
    (hw : ∀ p ∈ O, ∀ q ∈ O, |p.1 - q.1| < 2 * π) : InjOn G O := fun p hp q hq h =>
  hG.eq_of_abs_lt (hs p hp) (hs q hq) h (hw p hp q hq)

omit [RiemannSurface S] in
/-- The lens is a disc. -/
theorem nonempty_homeomorph_lens : Nonempty (bandLens G ≃ₜ ball (0 : ℂ) 1) := by
  set e := Complex.equivRealProdCLM.toHomeomorph
  set L : Set ℂ := e ⁻¹' lensModel with hL
  obtain ⟨h⟩ := HS.nonempty_homeomorph_ball_of_convex (D := L)
    (isOpen_lensModel.preimage e.continuous)
    (convex_lensModel.linear_preimage Complex.equivRealProdCLM.toLinearMap)
    ⟨Complex.equivRealProdCLM.symm (π / 2, 1 / 8), by
      show e (e.symm (π / 2, 1 / 8)) ∈ lensModel
      rw [e.apply_symm_apply]
      refine ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, by norm_num, ?_⟩
      norm_num [lensHeight]⟩
    ((isBounded_closedBall (x := (0 : ℂ)) (r := π + 1)).subset fun z hz => by
      rw [mem_closedBall_zero_iff]
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      have h2 : (z.re, z.im) ∈ lensModel := hz
      have h3 := abs_snd_lt_of_mem_lensModel h2
      have h4 : |z.re| ≤ π := abs_le.2 ⟨by linarith [h2.1.1, Real.pi_pos], h2.1.2.le⟩
      linarith)
  have hs : ∀ p ∈ lensModel, |p.2| < 1 := fun p hp =>
    (abs_snd_lt_of_mem_lensModel hp).trans (by norm_num)
  have hinj : InjOn G lensModel := hG.injOn hs fun p hp q hq => by
    rw [abs_lt]
    constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2, Real.pi_pos]
  let f : lensModel → bandLens G := fun p => ⟨G p, mem_image_of_mem G p.2⟩
  have hf : Bijective f := ⟨fun p q h => Subtype.ext (hinj p.2 q.2 (congrArg Subtype.val h)),
    fun y => by
      obtain ⟨p, hp, hpy⟩ := y.2
      exact ⟨⟨p, hp⟩, Subtype.ext hpy⟩⟩
  have hfo : IsOpenMap f := fun O hO => by
    have h1 : IsOpen (Subtype.val '' O) := isOpen_lensModel.isOpenMap_subtype_val O hO
    refine ⟨G '' (Subtype.val '' O), hG.isOpen_image h1 fun p hp => ?_, ?_⟩
    · obtain ⟨q, -, rfl⟩ := hp
      exact hs _ q.2
    · ext y
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, he⟩
        exact ⟨q, hq, Subtype.ext he⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, ⟨q, hq, rfl⟩, rfl⟩
  exact ⟨((Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen
    ((hG.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _) hfo).symm.trans
    ((e.sets rfl).symm.trans h)⟩

variable {A B : Set S} (hA : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → (G p ∈ A ↔ p.2 = 0))
  (hB : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → (G p ∈ B ↔ p.2 = lensHeight p.1))
include hA hB

omit [RiemannSurface S] in
/-- **The lens is a component** of the complement of the two sets. -/
theorem component_lens [T2Space S] {x : S} (hx : x ∈ bandLens G) :
    bandLens G ⊆ (A ∪ B)ᶜ ∧ connectedComponentIn (A ∪ B)ᶜ x = bandLens G := by
  have hoff : bandLens G ⊆ (A ∪ B)ᶜ := by
    rintro _ ⟨p, hp, rfl⟩ (h | h)
    · exact hp.2.1.ne' ((hA p (abs_snd_lt_of_mem_lensModel hp).le).1 h)
    · exact hp.2.2.ne ((hB p (abs_snd_lt_of_mem_lensModel hp).le).1 h)
  refine ⟨hoff, Subset.antisymm ?_ ?_⟩
  swap
  · exact (convex_lensModel.isPreconnected.image G
      hG.contMDiff.continuous.continuousOn).subset_connectedComponentIn hx hoff
  set K : Set S := G '' ((fun q : ℝ × ℝ => (q.1, q.2 * lensHeight q.1)) ''
    Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) 1)
  have hK : IsClosed K := (((isCompact_Icc.prod isCompact_Icc).image
    (continuous_fst.prodMk (continuous_snd.mul
      ((Real.continuous_sin.div_const 4).comp continuous_fst)))).image
    hG.contMDiff.continuous).isClosed
  have hsub : bandLens G ⊆ K := by
    rintro _ ⟨p, hp, rfl⟩
    have hpos : 0 < lensHeight p.1 := hp.2.1.trans hp.2.2
    exact ⟨p, ⟨(p.1, p.2 / lensHeight p.1), ⟨Ioo_subset_Icc_self hp.1,
      div_nonneg hp.2.1.le hpos.le, (div_le_one hpos).2 hp.2.2.le⟩,
      Prod.ext rfl (div_mul_cancel₀ _ hpos.ne')⟩, rfl⟩
  have hlo : IsOpen (bandLens G) := hG.isOpen_image isOpen_lensModel fun p hp =>
    (abs_snd_lt_of_mem_lensModel hp).trans (by norm_num)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hlo hK.isOpen_compl
    (disjoint_compl_right.mono_left hsub) (fun y hy => ?_)
    ⟨x, mem_connectedComponentIn (hoff hx), hx⟩
  by_cases hyK : y ∈ K
  swap
  · exact Or.inr hyK
  obtain ⟨_, ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩, rfl⟩ := hyK
  left
  have hh : |s * lensHeight u| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (abs_lensHeight_lt u).le
  have hne : s * lensHeight u ≠ 0 ∧ s * lensHeight u ≠ lensHeight u :=
    ⟨fun h => connectedComponentIn_subset _ _ hy (Or.inl ((hA (u, _) hh).2 h)),
      fun h => connectedComponentIn_subset _ _ hy (Or.inr ((hB (u, _) hh).2 h))⟩
  have hh0 : 0 ≤ lensHeight u := div_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 hu.2) (by norm_num)
  refine ⟨_, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
  · refine lt_of_le_of_ne hu.1 fun h => hne.1 ?_
    simp only at h
    simp [lensHeight, ← h]
  · refine lt_of_le_of_ne hu.2 fun h => hne.1 ?_
    simp only at h
    simp [lensHeight, h]
  · exact lt_of_le_of_ne (mul_nonneg hs.1 hh0) hne.1.symm
  · exact lt_of_le_of_ne (mul_le_of_le_one_left hh0 hs.2) hne.2

omit [RiemannSurface S] in
/-- Outside the lenses a point of the band of half width is joined to an edge of it off the two
sets. -/
theorem exists_edge_mem_component {u y : ℝ} (hy : |y| < 1 / 2)
    (h : (0 < y ∧ lensHeight u < y) ∨ (y < 0 ∧ y < lensHeight u)) :
    ∃ e, |e| = 1 / 2 ∧ G (u, e) ∈ connectedComponentIn (A ∪ B)ᶜ (G (u, y)) := by
  have key : ∀ e : ℝ, (∀ t ∈ uIcc y e, |t| ≤ 1 / 2 ∧ t ≠ 0 ∧ t ≠ lensHeight u) →
      G (u, e) ∈ connectedComponentIn (A ∪ B)ᶜ (G (u, y)) := fun e he => by
    refine (isPreconnected_uIcc.image (fun t => G (u, t))
      (hG.contMDiff.continuous.comp (by fun_prop)).continuousOn).subset_connectedComponentIn
      ⟨y, left_mem_uIcc, rfl⟩ ?_ ⟨e, right_mem_uIcc, rfl⟩
    rintro _ ⟨t, ht, rfl⟩ (hm | hm)
    · exact (he t ht).2.1 ((hA (u, t) (he t ht).1).1 hm)
    · exact (he t ht).2.2 ((hB (u, t) (he t ht).1).1 hm)
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine ⟨1 / 2, by norm_num, key _ fun t ht => ?_⟩
    rw [uIcc_of_le hy2.le] at ht
    exact ⟨abs_le.2 ⟨by linarith [ht.1], ht.2⟩, (by linarith [ht.1] : 0 < t).ne',
      (h1.trans_le ht.1).ne'⟩
  · refine ⟨-(1 / 2), by norm_num, key _ fun t ht => ?_⟩
    rw [uIcc_of_ge hy1.le] at ht
    exact ⟨abs_le.2 ⟨ht.1, by linarith [ht.2]⟩, (by linarith [ht.2] : t < 0).ne,
      (ht.2.trans_lt h1).ne⟩

end IsBand

/-! ### The orientation along the core -/

/-- The band is positively oriented at the point `(s, 0)`. -/
def IsPositiveAt (G : ℝ × ℝ → S) (s : ℝ) : Prop :=
  0 < HS.bandArea G (G (s, 0)) (s, 0)

namespace IsBand

variable (hG : IsBand G)
include hG

/-- The orientation of band coordinates does not depend on the chart. -/
theorem bandArea_chart {x : S} {p : ℝ × ℝ} (hp : G p ∈ (chartAt ℂ x).source) :
    ∃ a : ℂ, HS.bandArea G x p = Complex.normSq a * HS.bandArea G (G p) p := by
  set q := G p
  set T := tangentCoordChange 𝓘(ℂ) q x q
  have hT := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℂ)) (x := q) (y := x) (z := q)
    ⟨mem_extChartAt_source q, by rw [extChartAt_source]; exact hp⟩
  simp only [mfld_simps, hasFDerivWithinAt_univ] at hT
  have hd := ((HS.contDiffAt_chart_band hG (mem_chart_source ℂ q)).differentiableAt
    one_ne_zero).hasFDerivAt
  have h1 := (hT.restrictScalars ℝ).comp p hd
  have h2 := h1.congr_of_eventuallyEq (f₁ := fun r => chartAt ℂ x (G r)) (by
    filter_upwards [hG.contMDiff.continuous.continuousAt.preimage_mem_nhds
      ((chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q))] with r hr
    simp only [comp_apply, (chartAt ℂ q).left_inv hr])
  refine ⟨T 1, ?_⟩
  have hTv : ∀ v : ℂ, T v = v * T 1 := fun v => by
    conv_lhs => rw [show v = v • (1 : ℂ) by simp]
    rw [map_smul, smul_eq_mul]
  rw [HS.bandArea, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  show signedArea (T _) (T _) = _
  rw [hTv, hTv (fderiv ℝ _ p (0, 1)), signedArea_mul_mul]
  rfl

/-- The orientation is constant along the core. -/
theorem isPositiveAt_iff (s t : ℝ) : IsPositiveAt G s ↔ IsPositiveAt G t := by
  have h : IsLocallyConstant fun s => decide (0 < HS.bandArea G (G (s, 0)) (s, 0)) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro s₀
    obtain ⟨δ, hδ, hbox⟩ := HS.exists_oriented_box hG (isClosed_empty (X := S)) (φ₀ := s₀) (by simp)
    filter_upwards [closedBall_mem_nhds s₀ hδ.1] with u hu
    obtain ⟨-, hsrc, hpos⟩ := hbox (u, 0) (by simpa [Real.dist_eq] using hu) (by simp [hδ.1.le])
    obtain ⟨a, ha⟩ := hG.bandArea_chart hsrc
    rw [ha] at hpos
    have key : 0 < HS.bandArea G (G (u, 0)) (u, 0) * HS.bandArea G (G (s₀, 0)) (s₀, 0) := by
      rw [mul_assoc] at hpos
      exact pos_of_mul_pos_right hpos (Complex.normSq_nonneg a)
    rw [decide_eq_decide]
    rcases mul_pos_iff.1 key with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact iff_of_true h1 h2
    · exact iff_of_false h1.not_gt h2.not_gt
  simpa [IsPositiveAt] using h.apply_eq_of_preconnectedSpace s t

/-- **The half turn changes the orientation** at the corner. -/
theorem isPositive_flipBand : IsPositiveAt (Isotopy.flipBand G) 0 ↔ ¬ IsPositiveAt G 0 := by
  have hp : Isotopy.flipBand G ((0 : ℝ), (0 : ℝ)) = G (π, 0) := by simp [Isotopy.flipBand]
  set Γ : ℝ × ℝ → ℂ := fun r => chartAt ℂ (G (π, 0)) (G r)
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have he : HasFDerivAt (fun p : ℝ × ℝ => (p.1 + π, -p.2)) L (0, 0) :=
    (hasFDerivAt_fst.add_const π).prodMk hasFDerivAt_snd.neg
  have hd : DifferentiableAt ℝ Γ (π, 0) :=
    (HS.contDiffAt_chart_band hG (mem_chart_source ℂ (G (π, 0)))).differentiableAt one_ne_zero
  have h1 : HasFDerivAt (fun r => Γ (r.1 + π, -r.2)) ((fderiv ℝ Γ (π, 0)).comp L) (0, 0) := by
    refine HasFDerivAt.comp (g := Γ) (0, 0) ?_ he
    simpa using hd.hasFDerivAt
  have hval : HS.bandArea (Isotopy.flipBand G) (Isotopy.flipBand G (0, 0)) (0, 0) =
      -HS.bandArea G (G (π, 0)) (π, 0) := by
    rw [hp, HS.bandArea]
    show signedArea (fderiv ℝ (fun r => Γ (r.1 + π, -r.2)) (0, 0) (1, 0))
      (fderiv ℝ (fun r => Γ (r.1 + π, -r.2)) (0, 0) (0, 1)) = _
    rw [h1.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, signedArea_map]
    simp [L, HS.bandArea, Γ]
  have hne : HS.bandArea G (G (π, 0)) (π, 0) ≠ 0 := by
    obtain ⟨δ, hδ, hbox⟩ := HS.exists_oriented_box hG (isClosed_empty (X := S)) (φ₀ := π) (by simp)
    exact left_ne_zero_of_mul (hbox (π, 0) (by simp [hδ.1.le]) (by simp [hδ.1.le])).2.2.ne'
  rw [hG.isPositiveAt_iff 0 π, IsPositiveAt, IsPositiveAt, hval, neg_pos, not_lt]
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩

variable {A B : Set S} (hA : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → (G p ∈ A ↔ p.2 = 0))
  (hB : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → (G p ∈ B ↔ p.2 = lensHeight p.1))
include hA hB

/-- **The chart at the corner** of a positively oriented band: the height of the point over the
axis has the sign of the imaginary part and its height over the graph the opposite sign to the
real part; for a negatively oriented band the first sign is reversed. -/
theorem exists_cornerChart {e : ℝ} (he : e = 1 ∨ e = -1) (hpos : IsPositiveAt G 0 ↔ e = 1) :
    ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 (G (0, 0)) Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ A ↔ (Ψ z).im = 0) ∧ (z ∈ B ↔ (Ψ z).re = 0)) ∧
      ∀ j : ZMod 4, ∃ u y, |u| < 1 ∧ |y| < 1 / 2 ∧
        quadrantPoint (CornerChart.onUniv Ψ) j = G (u, y) ∧
        0 < (-1 : ℝ) ^ (j.val / 2) * (e * y) ∧
        0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * (lensHeight u - y) := by
  set p := G (0, 0) with hp
  set D := fderiv ℝ (fun r => chartAt ℂ p (G r)) (0, 0)
  have hd : HasFDerivAt (fun r => chartAt ℂ p (G r)) D (0, 0) :=
    ((HS.contDiffAt_chart_band hG (mem_chart_source ℂ p)).differentiableAt one_ne_zero).hasFDerivAt
  have harea : 0 < e * HS.bandArea G p (0, 0) := by
    have hne : HS.bandArea G p (0, 0) ≠ 0 := by
      obtain ⟨δ, hδ, hbox⟩ := HS.exists_oriented_box hG (isClosed_empty (X := S)) (φ₀ := 0) (by simp)
      exact left_ne_zero_of_mul (hbox (0, 0) (by simp [hδ.1.le]) (by simp [hδ.1.le])).2.2.ne'
    rcases he with rfl | rfl
    · simpa [IsPositiveAt] using hpos.2 rfl
    · have : ¬ 0 < HS.bandArea G p (0, 0) := fun h => by
        have := hpos.1 h; norm_num at this
      have := lt_of_le_of_ne (not_lt.1 this) hne
      linarith
  have hhd : HasDerivAt lensHeight (1 / 4) 0 := by
    show HasDerivAt (fun u => Real.sin u / 4) (1 / 4) 0
    exact ((Real.hasDerivAt_sin 0).div_const 4).congr_deriv (by simp)
  set q₂ : ℝ → ℝ × ℝ := fun t => (e * t, lensHeight (e * t)) with hq₂
  have hq₂0 : q₂ 0 = (0, 0) := by simp [q₂, lensHeight]
  have hq₂d : HasDerivAt q₂ (e, 1 / 4 * e) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => e * t) e 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul e
    exact h1.prodMk (hhd.comp_of_eq 0 h1 (by simp))
  have hev : ∀ {q : ℝ → ℝ × ℝ}, ContDiff ℝ 1 q → q 0 = (0, 0) → ∀ᶠ t in 𝓝 (0 : ℝ),
      G (q t) ∈ (chartAt ℂ p).source ∧ ContDiffAt ℝ 1 (chartAt ℂ p ∘ fun t => G (q t)) t := by
    intro q hq h0
    filter_upwards [(hG.contMDiff.continuous.comp hq.continuous).continuousAt.preimage_mem_nhds
      ((chartAt ℂ p).open_source.mem_nhds (show G (q 0) ∈ _ by
        rw [h0]; exact mem_chart_source ℂ p))] with t ht
    exact ⟨ht, (HS.contDiffAt_chart_band hG ht).comp (f := q) t hq.contDiffAt⟩
  set W : ℝ → Set S := fun ρ => G '' (Ioo (-(min ρ 1)) (min ρ 1) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2))
  have hWo : ∀ ρ, IsOpen (W ρ) := fun ρ => hG.isOpen_image (isOpen_Ioo.prod isOpen_Ioo) fun q hq =>
    (abs_lt.2 hq.2).trans (by norm_num)
  obtain ⟨r, ρ, hr, hrρ, hρ1, Ψ, hΨ, hsub, h₁, h₂, hax⟩ := exists_straightening_pair (n := 1)
    one_ne_zero (p := p) (γ₁ := fun t => G (t, 0)) (γ₂ := fun t => G (q₂ t)) rfl (by rw [hq₂0])
    (hev (q := fun t => (t, 0)) (contDiff_id.prodMk contDiff_const) rfl)
    (hev (q := q₂) ((contDiff_const.mul contDiff_id).prodMk
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const 4)) hq₂0)
    (hd.comp_hasDerivAt_of_eq (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))) rfl)
    (hd.comp_hasDerivAt_of_eq (0 : ℝ) hq₂d hq₂0.symm)
    (by
      have h := signedArea_map D (1, 0) (e, 1 / 4 * e)
      simp only [signedArea, zero_mul, sub_zero, one_mul] at h
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      have harea' : 0 < e * signedArea (D (1, 0)) (D (0, 1)) := harea
      simp only [signedArea] at harea'
      linarith)
    (U := W) (fun ρ hρ => (hWo ρ).mem_nhds ⟨(0, 0), ⟨by simp [hρ], by norm_num⟩, rfl⟩)
    (δ := 1) one_pos
  have hee : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have hdisc : ∀ z ∈ Ψ.source, ∃ u y : ℝ, |u| < ρ ∧ |u| < 1 ∧ |y| < 1 / 2 ∧ G (u, y) = z :=
    fun z hz => by
      obtain ⟨⟨u, y⟩, ⟨hu, hy⟩, h⟩ := hsub hz
      have hu' := abs_lt.2 hu
      exact ⟨u, y, hu'.trans_le (min_le_left _ _), hu'.trans_le (min_le_right _ _), abs_lt.2 hy, h⟩
  have hball : ∀ z ∈ Ψ.source, ‖Ψ z‖ < 1 := fun z hz =>
    mem_ball_zero_iff.1 (hΨ.target_eq ▸ Ψ.map_source hz)
  have haxes : ∀ z ∈ Ψ.source, (z ∈ A ↔ (Ψ z).im = 0) ∧ (z ∈ B ↔ (Ψ z).re = 0) := by
    intro z hz
    obtain ⟨u, y, hu, -, hy, rfl⟩ := hdisc z hz
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · obtain rfl : y = 0 := (hA _ hy.le).1 h
      exact (hax _ hz u hu).1 rfl
    · have h' := h₁ (Ψ (G (u, y))).re ((Complex.abs_re_le_norm _).trans_lt (hball _ hz))
      rw [show (((Ψ (G (u, y))).re : ℝ) : ℂ) = Ψ (G (u, y)) from Complex.ext rfl h.symm,
        Ψ.left_inv hz] at h'
      rw [h']
      exact (hA _ (by simp)).2 rfl
    · obtain rfl : y = lensHeight u := (hB _ hy.le).1 h
      refine (hax _ hz (e * u) ?_).2 ?_
      · rcases he with rfl | rfl <;> simpa using hu
      · simp only [q₂, ← mul_assoc, hee, one_mul]
    · have h' := h₂ (Ψ (G (u, y))).im ((Complex.abs_im_le_norm _).trans_lt (hball _ hz))
      rw [show (((Ψ (G (u, y))).im : ℝ) : ℂ) * Complex.I = Ψ (G (u, y)) from
        Complex.ext (by simp [h]) (by simp), Ψ.left_inv hz] at h'
      rw [h']
      exact (hB _ (abs_lensHeight_lt _).le).2 rfl
  refine ⟨Ψ, hΨ, haxes, fun j => ?_⟩
  -- on a half of the disc the height over the axis and the height over the graph keep their signs
  have hside : ∀ (k : ℝ → ℝ), Continuous k → ∀ C : Set ℂ, Convex ℝ C → C ⊆ ball 0 1 →
      (∀ z ∈ C, ∀ u y : ℝ, |y| < 1 / 2 → G (u, y) = Ψ.symm z → y ≠ k u) →
      ∀ z₀ ∈ C, ∀ u₀ y₀ : ℝ, |u₀| < 1 → |y₀| < 1 / 2 → G (u₀, y₀) = Ψ.symm z₀ →
      ∀ z ∈ C, ∀ u y : ℝ, |u| < 1 → |y| < 1 / 2 → G (u, y) = Ψ.symm z →
      0 < (y₀ - k u₀) * (y - k u) := by
    intro k hk C hC hCb hne z₀ hz₀ u₀ y₀ hu₀ hy₀ he₀ z hz u y hu hy hez
    set O : Set (ℝ × ℝ) := Ioo (-1) 1 ×ˢ Ioo (-(1 / 2)) (1 / 2)
    have hO : ∀ q ∈ O, |q.2| < 1 := fun q hq => (abs_lt.2 hq.2).trans (by norm_num)
    have hinj : InjOn G O := hG.injOn hO fun a ha b hb => by
      rw [abs_lt]
      constructor <;> linarith [ha.1.1, ha.1.2, hb.1.1, hb.1.2, Real.two_le_pi]
    set Up : Set S := G '' (O ∩ {q | k q.1 < q.2})
    set Dn : Set S := G '' (O ∩ {q | q.2 < k q.1})
    have hUp : IsOpen Up := hG.isOpen_image ((isOpen_Ioo.prod isOpen_Ioo).inter
      (isOpen_lt (hk.comp continuous_fst) continuous_snd)) fun q hq => hO q hq.1
    have hDn : IsOpen Dn := hG.isOpen_image ((isOpen_Ioo.prod isOpen_Ioo).inter
      (isOpen_lt continuous_snd (hk.comp continuous_fst))) fun q hq => hO q hq.1
    have hpre : IsPreconnected (Ψ.symm '' C) := hC.isPreconnected.image _
      (Ψ.continuousOn_symm.mono (hΨ.target_eq ▸ hCb))
    have hcover : Ψ.symm '' C ⊆ Up ∪ Dn := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨a, b, -, ha, hb, hab⟩ := hdisc _ (Ψ.map_target (hΨ.target_eq ▸ hCb hw))
      rcases lt_or_gt_of_ne (hne w hw a b hb hab) with h | h
      · exact Or.inr ⟨(a, b), ⟨⟨abs_lt.1 ha, abs_lt.1 hb⟩, h⟩, hab⟩
      · exact Or.inl ⟨(a, b), ⟨⟨abs_lt.1 ha, abs_lt.1 hb⟩, h⟩, hab⟩
    have hdis : Disjoint Up Dn := by
      refine disjoint_left.2 ?_
      rintro _ ⟨a, ⟨haO, ha⟩, rfl⟩ ⟨b, ⟨hbO, hb⟩, hab⟩
      obtain rfl := hinj hbO haO hab
      exact lt_asymm (show k b.1 < b.2 from ha) hb
    have hmem : ∀ {a b : ℝ}, |a| < 1 → |b| < 1 / 2 → (a, b) ∈ O :=
      fun ha hb => ⟨abs_lt.1 ha, abs_lt.1 hb⟩
    -- a half turn through the values at one of the two points
    rcases lt_or_gt_of_ne (hne z₀ hz₀ u₀ y₀ hy₀ he₀) with h0 | h0
    · have hin := hpre.subset_left_of_subset_union hDn hUp hdis.symm (by rwa [union_comm])
        ⟨_, mem_image_of_mem _ hz₀, (u₀, y₀), ⟨hmem hu₀ hy₀, h0⟩, he₀⟩ (mem_image_of_mem _ hz)
      obtain ⟨q, ⟨hqO, hq⟩, hqe⟩ := hin
      obtain rfl := hinj hqO (hmem hu hy) (hqe.trans hez.symm)
      exact mul_pos_of_neg_of_neg (sub_neg.2 h0) (sub_neg.2 hq)
    · have hin := hpre.subset_left_of_subset_union hUp hDn hdis hcover
        ⟨_, mem_image_of_mem _ hz₀, (u₀, y₀), ⟨hmem hu₀ hy₀, h0⟩, he₀⟩ (mem_image_of_mem _ hz)
      obtain ⟨q, ⟨hqO, hq⟩, hqe⟩ := hin
      obtain rfl := hinj hqO (hmem hu hy) (hqe.trans hez.symm)
      exact mul_pos (sub_pos.2 h0) (sub_pos.2 hq)
  set z : ℂ := (1 + Complex.I) / 2 * Complex.I ^ j.val with hz
  obtain ⟨hzn, hzr, hzi⟩ := (mem_sector_iff j z).1 (CornerChart.middle_mem_sector j)
  set s₁ : ℝ := (-1) ^ ((j.val + 1) / 2)
  set s₂ : ℝ := (-1) ^ (j.val / 2)
  have hs : ∀ n : ℕ, ((-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1) := fun n => neg_one_pow_eq_or ℝ n
  have hs₁ : |s₁| = 1 := abs_neg_one_pow _
  have hs₂ : |s₂| = 1 := abs_neg_one_pow _
  obtain ⟨u, y, -, hu, hy, hzG⟩ := hdisc _ (Ψ.map_target
    (hΨ.target_eq ▸ mem_ball_zero_iff.2 hzn))
  refine ⟨u, y, hu, hy, hzG.symm, ?_, ?_⟩
  · have hx : |e * (r * (s₂ / 2))| < 1 := by
      rw [abs_mul, abs_mul, abs_div, hs₂, abs_of_pos hr, abs_two]
      have : |e| = 1 := by rcases he with rfl | rfl <;> simp
      rw [this]
      linarith
    have hC : ∀ c : ℂ, c ∈ ball (0 : ℂ) 1 ∩ {w : ℂ | 0 < s₂ * w.im} → c.im ≠ 0 := fun c hc h0 => by
      have := hc.2
      simp [h0] at this
    have key := hside (fun _ => 0) continuous_const (ball (0 : ℂ) 1 ∩ {w | 0 < s₂ * w.im})
      ((convex_ball 0 1).inter
        (convex_halfSpace_gt (s₂ • Complex.imCLM).toLinearMap.isLinear 0)) inter_subset_left
      (fun c hc a b hb hab h0 => hC c hc <| by
        have hcs := Ψ.map_target (hΨ.target_eq ▸ hc.1)
        have := (haxes _ hcs).1.1 (by rw [← hab]; exact (hA _ hb.le).2 h0)
        rwa [Ψ.right_inv (hΨ.target_eq ▸ hc.1)] at this)
      (((s₂ / 2 : ℝ) : ℂ) * Complex.I)
      ⟨by simp [hs₂]; norm_num,
        show 0 < s₂ * (((s₂ / 2 : ℝ) : ℂ) * Complex.I).im by
          rcases hs (j.val / 2) with h | h <;> (simp [s₂, h]; try norm_num)⟩
      (e * (r * (s₂ / 2))) (lensHeight (e * (r * (s₂ / 2)))) hx (abs_lensHeight_lt _)
      (by rw [h₂ _ (by rw [abs_div, hs₂]; norm_num)])
      z ⟨mem_ball_zero_iff.2 hzn, hzi⟩ u y hu hy hzG
    simp only [sub_zero] at key
    have hsin : 0 < e * s₂ * lensHeight (e * (r * (s₂ / 2))) := by
      have h0 : 0 < Real.sin (r / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
      have hes : e * s₂ = 1 ∨ e * s₂ = -1 := by
        rcases he with rfl | rfl <;> rcases hs (j.val / 2) with h | h <;> simp [s₂, h]
      rw [show e * (r * (s₂ / 2)) = e * s₂ * (r / 2) by ring, lensHeight]
      rcases hes with h | h <;> rw [h] <;> simp only [neg_mul, one_mul, Real.sin_neg] <;> linarith
    have hprod := mul_pos hsin key
    have he2 : s₂ * (e * y) * lensHeight (e * (r * (s₂ / 2))) ^ 2 =
        e * s₂ * lensHeight (e * (r * (s₂ / 2))) * (lensHeight (e * (r * (s₂ / 2))) * y) := by
      ring
    exact pos_of_mul_pos_left (he2 ▸ hprod) (sq_nonneg _)
  · have hx : |r * (s₁ / 2)| < 1 := by
      rw [abs_mul, abs_div, hs₁, abs_of_pos hr, abs_two]
      linarith
    have hC : ∀ c : ℂ, c ∈ ball (0 : ℂ) 1 ∩ {w : ℂ | 0 < s₁ * w.re} → c.re ≠ 0 := fun c hc h0 => by
      have := hc.2
      simp [h0] at this
    have key := hside lensHeight (Real.continuous_sin.div_const 4)
      (ball (0 : ℂ) 1 ∩ {w | 0 < s₁ * w.re})
      ((convex_ball 0 1).inter
        (convex_halfSpace_gt (s₁ • Complex.reCLM).toLinearMap.isLinear 0)) inter_subset_left
      (fun c hc a b hb hab h0 => hC c hc <| by
        have hcs := Ψ.map_target (hΨ.target_eq ▸ hc.1)
        have := (haxes _ hcs).2.1 (by rw [← hab]; exact (hB _ hb.le).2 h0)
        rwa [Ψ.right_inv (hΨ.target_eq ▸ hc.1)] at this)
      ((s₁ / 2 : ℝ) : ℂ)
      ⟨by simp [hs₁]; norm_num,
        show 0 < s₁ * (((s₁ / 2 : ℝ) : ℂ)).re by
          rcases hs ((j.val + 1) / 2) with h | h <;> (simp [s₁, h]; try norm_num)⟩
      (r * (s₁ / 2)) 0 hx (by norm_num)
      (by rw [h₁ _ (by rw [abs_div, hs₁]; norm_num)])
      z ⟨mem_ball_zero_iff.2 hzn, hzr⟩ u y hu hy hzG
    have hsin : 0 < s₁ * lensHeight (r * (s₁ / 2)) := by
      have h0 : 0 < Real.sin (r / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
      rw [show r * (s₁ / 2) = s₁ * (r / 2) by ring, lensHeight]
      rcases hs ((j.val + 1) / 2) with h | h <;> rw [show s₁ = _ from h] <;>
        simp only [neg_mul, one_mul, Real.sin_neg] <;> linarith
    have hprod := mul_pos hsin key
    have he2 : s₁ * (lensHeight u - y) * lensHeight (r * (s₁ / 2)) ^ 2 =
        s₁ * lensHeight (r * (s₁ / 2)) *
          ((0 - lensHeight (r * (s₁ / 2))) * (y - lensHeight u)) := by
      ring
    exact pos_of_mul_pos_left (he2 ▸ hprod) (sq_nonneg _)

/-- **The quarters at the corners** of a positively oriented band: two opposite ones are the two
lenses, the other two are joined to an edge of the band of half width off the two sets. -/
theorem exists_quarterChart (hpos : IsPositiveAt G 0) (s : Bool) :
    ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 (G (cornerAngle s, 0)) Ψ ∧
      (∀ z ∈ Ψ.source, (z ∈ A ↔ (Ψ z).im = 0) ∧ (z ∈ B ↔ (Ψ z).re = 0)) ∧
      ∀ j, (∀ t, lensQuarter s j = some t →
          quadrantPoint (CornerChart.onUniv Ψ) j ∈ bandLenses G t) ∧
        (lensQuarter s j = none → ∃ u e, |e| = 1 / 2 ∧
          G (u, e) ∈ connectedComponentIn (A ∪ B)ᶜ (quadrantPoint (CornerChart.onUniv Ψ) j)) := by
  set H := Isotopy.flipBand G
  have hflip : Isotopy.flipBand H = G := funext fun p => by
    show G (p.1 + π + π, - -p.2) = G p
    rw [neg_neg, add_assoc, ← two_mul, hG.periodic]
  have hHA : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → (H p ∈ A ↔ p.2 = 0) := fun p hp =>
    (hA (p.1 + π, -p.2) (by simpa using hp)).trans neg_eq_zero
  have hHB : ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → (H p ∈ B ↔ p.2 = lensHeight p.1) := fun p hp => by
    refine (hB (p.1 + π, -p.2) (by simpa using hp)).trans ?_
    rw [lensHeight_add_pi, neg_inj]
  cases s with
  | true =>
    obtain ⟨Ψ, hΨ, hax, hq⟩ := hG.exists_cornerChart hA hB (e := 1) (Or.inl rfl)
      (iff_of_true hpos rfl)
    refine ⟨Ψ, hΨ, hax, fun j => ?_⟩
    obtain ⟨u, y, hu, hy, hz, h1, h2⟩ := hq j
    have hu' : |u| < π := hu.trans (by linarith [Real.two_le_pi])
    rw [hz]
    obtain rfl | rfl | rfl | rfl := quarter_cases j <;>
      norm_num [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
        show (3 : ZMod 4).val = 3 from rfl] at h1 h2
    · exact ⟨fun t ht => by
        obtain rfl : true = t := Option.some.inj ht
        exact ⟨_, mem_lensModel_of_lt hu' h1 h2, rfl⟩, fun h => nomatch h⟩
    · exact ⟨fun t ht => (nomatch ht), fun _ => ⟨u, hG.exists_edge_mem_component hA hB hy
        (Or.inl ⟨by linarith, by linarith⟩)⟩⟩
    · exact ⟨fun t ht => by
        obtain rfl : false = t := Option.some.inj ht
        refine ⟨_, turn_mem_lensModel (y := y) hu' (by linarith) (by linarith), ?_⟩
        show G (u + π + π, - -y) = _
        rw [neg_neg, add_assoc, ← two_mul, hG.periodic], fun h => nomatch h⟩
    · exact ⟨fun t ht => (nomatch ht), fun _ => ⟨u, hG.exists_edge_mem_component hA hB hy
        (Or.inr ⟨by linarith, by linarith⟩)⟩⟩
  | false =>
    obtain ⟨Ψ, hΨ, hax, hq⟩ := hG.flipBand.exists_cornerChart hHA hHB (e := -1) (Or.inr rfl)
      (iff_of_false (fun h => hG.isPositive_flipBand.1 h hpos) (by norm_num))
    refine ⟨Ψ, ?_, hax, fun j => ?_⟩
    · simpa [H, Isotopy.flipBand, cornerAngle] using hΨ
    obtain ⟨u, y, hu, hy, hz, h1, h2⟩ := hq j
    have hu' : |u| < π := hu.trans (by linarith [Real.two_le_pi])
    have hedge : ((0 < y ∧ lensHeight u < y) ∨ (y < 0 ∧ y < lensHeight u)) → ∃ v e, |e| = 1 / 2 ∧
        G (v, e) ∈ connectedComponentIn (A ∪ B)ᶜ (H (u, y)) := fun h => by
      obtain ⟨e, he, hm⟩ := hG.flipBand.exists_edge_mem_component hHA hHB hy h
      exact ⟨u + π, -e, by rwa [abs_neg], hm⟩
    rw [hz]
    obtain rfl | rfl | rfl | rfl := quarter_cases j <;>
      norm_num [show (1 : ZMod 4).val = 1 from rfl, show (2 : ZMod 4).val = 2 from rfl,
        show (3 : ZMod 4).val = 3 from rfl] at h1 h2
    · exact ⟨fun t ht => (nomatch ht), fun _ => hedge (Or.inr ⟨by linarith, by linarith⟩)⟩
    · exact ⟨fun t ht => by
        obtain rfl : true = t := Option.some.inj ht
        show H (u, y) ∈ bandLens G
        rw [← hflip]
        refine ⟨_, turn_mem_lensModel (y := y) hu' (by linarith) (by linarith), ?_⟩
        show H (u + π + π, - -y) = _
        rw [neg_neg, add_assoc, ← two_mul]
        exact hG.flipBand.periodic u y, fun h => nomatch h⟩
    · exact ⟨fun t ht => (nomatch ht), fun _ => hedge (Or.inl ⟨by linarith, by linarith⟩)⟩
    · exact ⟨fun t ht => by
        obtain rfl : false = t := Option.some.inj ht
        exact ⟨_, mem_lensModel_of_lt hu' (by linarith) (by linarith), rfl⟩, fun h => nomatch h⟩

end IsBand

end FloerAnalysis.Isotopy
