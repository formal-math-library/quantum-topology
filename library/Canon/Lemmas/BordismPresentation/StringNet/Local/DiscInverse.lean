/-
The inverse of an embedded disc is piecewise linear, and paths in a disc are straight near a time.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Local.DiscOpen
import Canon.Lemmas.BordismPresentation.StringNet.Local.Selection

/-!
# Paths read in a disc

On the image of the open square the inverse of an embedded disc is, in positive charts, a
selection among affine maps of positive determinant.  So a piecewise-linear path read in the disc
is straight for a short time to the right and to the left of each of its times there.

## Main results

* `BordismPresentation.StringNets.isSignedAffineSelectionAt_invFunOn`: the inverse disc.
* `BordismPresentation.StringNets.exists_straight_of_selection`: one-sided straightness.
* `BordismPresentation.StringNets.exists_straight_path`: paths read in a disc.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology Function
open BordismPresentation.StringNet
open scoped Manifold

universe s

/-- A selection among finitely many affine maps on an interval is, near an end of the interval,
one affine map. -/
theorem exists_straight_of_selection {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℝ → W} {t d : ℝ} (hg : ContinuousOn g (uIcc t (t + d)))
    (hs : PL.IsAffineSelectionAt (Subtype.val : uIcc t (t + d) → ℝ) (fun x => g x)
      ⟨t, left_mem_uIcc⟩) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ w : W, ∀ x ∈ Icc (0 : ℝ) ε, g (t + x * d) = g t + x • w := by
  obtain ⟨u, hu, A, hA⟩ := hs
  obtain ⟨v, hv, hvu⟩ := (mem_nhds_subtype _ _ _).1 hu
  have hI : ∀ x ∈ Icc (0 : ℝ) 1, t + x * d ∈ uIcc t (t + d) := fun x hx => by
    rw [← segment_eq_uIcc]
    exact ⟨1 - x, x, by linarith [hx.2], hx.1, by ring, by simp only [smul_eq_mul]; ring⟩
  have hc : ContinuousWithinAt (fun x => g (t + x * d)) (Icc (0 : ℝ) 1) 0 :=
    ContinuousWithinAt.comp (g := g) (f := fun x => t + x * d)
      (by simpa using hg t left_mem_uIcc) (by fun_prop) hI
  -- the maps without the value `g t` at `t` are not used near `t`
  have h1 : ∀ᶠ x in 𝓝[Icc (0 : ℝ) 1] 0, t + x * d ∈ v :=
    nhdsWithin_le_nhds ((continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0 t
      (by simp) hv)
  have h2 : ∀ᶠ x in 𝓝[Icc (0 : ℝ) 1] 0, ∀ a ∈ A, a t ≠ g t → g (t + x * d) ≠ a (t + x * d) := by
    rw [Finset.eventually_all]
    intro a _
    by_cases ha : a t = g t
    · exact Eventually.of_forall fun _ h => absurd ha h
    · have hcont : ContinuousWithinAt (fun x : ℝ => a (t + x * d)) (Icc (0 : ℝ) 1) 0 :=
        (a.continuous_of_finiteDimensional.comp (by fun_prop)).continuousWithinAt
      have hne : g (t + 0 * d) - a (t + 0 * d) ≠ 0 := by simpa [sub_ne_zero] using Ne.symm ha
      filter_upwards [(hc.sub hcont).eventually (isOpen_ne.mem_nhds hne)] with x hx _
      exact sub_ne_zero.1 hx
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and h2)
  obtain ⟨ε, hε, hεδ, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ ε ≤ 1 :=
    ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδ),
      (min_le_right _ _).trans_lt (half_lt_self hδ), min_le_left _ _⟩
  let q : ℝ → W := fun x => x⁻¹ • (g (t + x * d) - g t)
  have hq : ∀ x ∈ Ioc (0 : ℝ) ε, ∃ a ∈ A, q x = d • a.linear 1 := by
    intro x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans hε1⟩
    obtain ⟨hxv, hxne⟩ := hball ⟨by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx.1]
      exact hx.2.trans_lt hεδ, hxI⟩
    obtain ⟨a, ha, e⟩ := hA ⟨t + x * d, hI x hxI⟩ (hvu hxv)
    simp only at e
    have hat : a t = g t := by_contra fun h => hxne a ha h e
    refine ⟨a, ha, ?_⟩
    show x⁻¹ • (g (t + x * d) - g t) = _
    rw [e, ← hat, show t + x * d = x * d + t by ring, show a (x * d + t) = a.linear (x * d) + a t
      from a.map_vadd t (x * d), add_sub_cancel_right, show x * d = (x * d) • (1 : ℝ) by simp,
      map_smul, smul_smul, ← mul_assoc, inv_mul_cancel₀ hx.1.ne', one_mul]
  have hqc : ContinuousOn q (Ioc (0 : ℝ) ε) :=
    (continuousOn_inv₀.mono fun x hx => hx.1.ne').smul
      ((hg.comp (by fun_prop) fun x hx => hI x ⟨hx.1.le, hx.2.trans hε1⟩).sub continuousOn_const)
  obtain ⟨a, -, ea⟩ := hq ε ⟨hε, le_rfl⟩
  refine ⟨ε, ⟨hε, hε1⟩, d • a.linear 1, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  have hfin : (q '' Ioc 0 ε).Finite :=
    (A.finite_toSet.image fun a : ℝ →ᵃ[ℝ] W => d • a.linear 1).subset fun _ ⟨y, hy, e⟩ => by
      obtain ⟨b, hb, h⟩ := hq y hy
      exact ⟨b, hb, h.symm.trans e⟩
  have := hfin.countable.isTotallyDisconnected _ Subset.rfl (isPreconnected_Ioc.image q hqc)
    (mem_image_of_mem q (show x ∈ Ioc 0 ε from ⟨hx0, hx.2⟩)) (mem_image_of_mem q ⟨hε, le_rfl⟩)
  rw [ea] at this
  rw [← this]
  show _ = g t + x • x⁻¹ • _
  rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul, add_sub_cancel]

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {h : ℂ → S}

/-- An embedded disc is inverted on the square. -/
theorem invFunOn_disc_eq (hd : IsEmbeddedDisc σ U h) {z : ℂ} (hz : z ∈ unitSquare) :
    invFunOn h unitSquare (h z) = z :=
  hd.injOn (invFunOn_mem ⟨z, hz, rfl⟩) hz (invFunOn_eq ⟨z, hz, rfl⟩)

/-- The inverse of a disc is continuous on the image of the open square. -/
theorem continuousOn_invFunOn_disc (hd : IsEmbeddedDisc σ U h) :
    ContinuousOn (invFunOn h unitSquare) (h '' openUnitSquare) := by
  rintro _ ⟨z, hz, rfl⟩
  refine ContinuousAt.continuousWithinAt fun V hV => ?_
  rw [invFunOn_disc_eq hd (openUnitSquare_subset hz)] at hV
  obtain ⟨W, hWV, hWo, hzW⟩ := mem_nhds_iff.1 hV
  refine mem_map.2 (mem_of_superset ((isOpen_image_disc hd (hWo.inter isOpen_openUnitSquare)
    inter_subset_right).mem_nhds (mem_image_of_mem h ⟨hzW, hz⟩)) ?_)
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_preimage, invFunOn_disc_eq hd (openUnitSquare_subset hw.2)]
  exact hWV hw.1

/-- **The inverse of a disc is piecewise linear and positive**, read in a positive chart. -/
theorem isSignedAffineSelectionAt_invFunOn (hd : IsEmbeddedDisc σ U h) {m : ℂ}
    (hm : m ∈ openUnitSquare) {e : OpenPartialHomeomorph S ℂ} (he : e ∈ σ.charts)
    (hme : h m ∈ e.source) :
    PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) (invFunOn h unitSquare ∘ e.symm) (e (h m)) := by
  classical
  obtain ⟨u, hu, A, hdet, hA⟩ := hd.positive m hm e he hme
  obtain ⟨W, hWu, hWo, hmW⟩ := mem_nhds_iff.1 hu
  have hIm := isOpen_image_disc hd (hWo.inter isOpen_openUnitSquare) inter_subset_right
  choose! b hb using fun a (ha : a ∈ A) =>
    exists_affine_inverse (a := a) (by simpa using hdet a ha)
  refine ⟨e.target ∩ e.symm ⁻¹' (h '' (W ∩ openUnitSquare)), ?_, A.image b, ?_, ?_⟩
  · exact (e.symm.isOpen_inter_preimage hIm).mem_nhds ⟨e.map_source hme, by
      rw [mem_preimage, e.left_inv hme]; exact mem_image_of_mem h ⟨hmW, hm⟩⟩
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    simpa using (hb a ha).2
  · rintro y ⟨hy, z, hz, e0⟩
    obtain ⟨a, ha, e1⟩ := hA z (hWu hz.1)
    refine ⟨b a, Finset.mem_image_of_mem b ha, ?_⟩
    show invFunOn h unitSquare (e.symm y) = b a y
    rw [← e0, invFunOn_disc_eq hd (openUnitSquare_subset hz.2)]
    have e2 : y = a z := by
      rw [← e.right_inv hy, ← e0]
      exact e1
    rw [e2, (hb a ha).1]

/-- **A path read in a disc is straight for a short time on either side.** -/
theorem exists_straight_path (hd : IsEmbeddedDisc σ U h) {γ : ℝ → S} (hγ : IsPLPath γ) {t d : ℝ}
    (hsub : uIcc t (t + d) ⊆ Icc 0 1) {m : ℂ} (hm : m ∈ openUnitSquare)
    (htm : γ t = h m) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ w : ℂ, ∀ x ∈ Icc (0 : ℝ) ε,
      m + x • w ∈ openUnitSquare ∧ γ (t + x * d) = h (m + x • w) := by
  obtain ⟨e, he, hte⟩ := σ.exists_chart (γ t)
  have hγc : ContinuousOn γ (Icc (0 : ℝ) 1) := continuousOn_iff_continuous_domRestrict.2 hγ.1
  have hIm := isOpen_image_disc hd isOpen_openUnitSquare Subset.rfl
  -- a shorter interval on which the path stays in the chart and in the disc
  have hev : ∀ᶠ x in 𝓝[Icc (0 : ℝ) 1] 0, γ (t + x * d) ∈ e.source ∩ h '' openUnitSquare := by
    have hc : ContinuousWithinAt (fun x => γ (t + x * d)) (Icc (0 : ℝ) 1) 0 := by
      refine ContinuousWithinAt.comp (g := γ) (f := fun x => t + x * d)
        (hγc _ (hsub (by simp))) (by fun_prop) fun x hx => hsub ?_
      rw [← segment_eq_uIcc]
      exact ⟨1 - x, x, by linarith [hx.2], hx.1, by ring, by simp only [smul_eq_mul]; ring⟩
    exact hc.eventually ((e.open_source.inter hIm).mem_nhds
      (by simpa [htm] using ⟨htm ▸ hte, mem_image_of_mem h hm⟩))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  obtain ⟨r, hr, hrδ, hr1⟩ : ∃ r : ℝ, 0 < r ∧ r < δ ∧ r ≤ 1 :=
    ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδ),
      (min_le_right _ _).trans_lt (half_lt_self hδ), min_le_left _ _⟩
  have hI : ∀ y ∈ uIcc t (t + r * d), y ∈ Icc (0 : ℝ) 1 ∧ γ y ∈ e.source ∩ h '' openUnitSquare := by
    intro y hy
    rw [← segment_eq_uIcc] at hy
    obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hy
    have hx : q * r ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by nlinarith⟩
    have e' : p • t + q • (t + r * d) = t + q * r * d := by
      simp only [smul_eq_mul]; linear_combination t * hpq
    rw [e']
    refine ⟨hsub ?_, hball ⟨?_, hx⟩⟩
    · rw [← segment_eq_uIcc]
      exact ⟨1 - q * r, q * r, by linarith [hx.2], hx.1, by ring, by simp only [smul_eq_mul]; ring⟩
    · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx.1]
      nlinarith
  let g : ℝ → ℂ := fun y => invFunOn h unitSquare (γ y)
  have hgc : ContinuousOn g (uIcc t (t + r * d)) :=
    (continuousOn_invFunOn_disc hd).comp (hγc.mono fun y hy => (hI y hy).1) fun y hy =>
      (hI y hy).2.2
  have hsel : PL.IsAffineSelectionAt (Subtype.val : uIcc t (t + r * d) → ℝ) (fun y => g y)
      ⟨t, left_mem_uIcc⟩ := by
    have hP := hγ.2 e (σ.subset_maximalAtlas he) ⟨t, (hI t left_mem_uIcc).1⟩
      (by simpa [Set.domRestrict] using hte)
    obtain ⟨uP, huP, AP, hAP⟩ := hP
    obtain ⟨uI, huI, AI, -, hAI⟩ := isSignedAffineSelectionAt_invFunOn hd hm he (htm ▸ hte)
    classical
    let incl : uIcc t (t + r * d) → Icc (0 : ℝ) 1 := fun y => ⟨y.1, (hI y.1 y.2).1⟩
    have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
    have hec : ContinuousAt (fun y : uIcc t (t + r * d) => e (γ y.1)) ⟨t, left_mem_uIcc⟩ :=
      ((e.continuousOn.comp (hγc.mono fun y hy => (hI y hy).1) fun y hy =>
        (hI y hy).2.1).comp_continuous continuous_subtype_val fun y => y.2).continuousAt
    refine ⟨incl ⁻¹' uP ∩ (fun y : uIcc t (t + r * d) => e (γ y.1)) ⁻¹' uI,
      inter_mem (hincl.continuousAt huP) (hec (show uI ∈ 𝓝 (e (γ t)) by rw [htm]; exact huI)),
      Finset.image₂ (fun c p => c.comp p) AI AP, fun y hy => ?_⟩
    obtain ⟨p, hp, e1⟩ := hAP (incl y) hy.1
    obtain ⟨c, hc, e2⟩ := hAI (e (γ y.1)) hy.2
    refine ⟨c.comp p, Finset.mem_image₂_of_mem hc hp, ?_⟩
    simp only [Function.comp_apply, id, e.left_inv (hI y.1 y.2).2.1] at e2
    show invFunOn h unitSquare (γ y.1) = _
    rw [e2, AffineMap.comp_apply]
    exact congrArg c e1
  obtain ⟨ε, ⟨hε, hε1⟩, w, hw⟩ := exists_straight_of_selection hgc hsel
  refine ⟨ε * r, ⟨mul_pos hε hr, mul_le_one₀ hε1 hr.le hr1⟩, r⁻¹ • w, fun x hx => ?_⟩
  have hxr : x / r ∈ Icc (0 : ℝ) ε := ⟨div_nonneg hx.1 hr.le, (div_le_iff₀ hr).2 hx.2⟩
  have e3 := hw (x / r) hxr
  have hy : t + x / r * (r * d) = t + x * d := by field_simp
  rw [hy] at e3
  obtain ⟨z, hz, hzy⟩ := (hI (t + x * d) (by
    rw [← segment_eq_uIcc, ← hy]
    exact ⟨1 - x / r, x / r, by linarith [hxr.2], hxr.1, by ring,
      by simp only [smul_eq_mul]; ring⟩)).2.2
  have e4 : m + x • r⁻¹ • w = z := by
    simp only [g] at e3
    rw [← hzy, invFunOn_disc_eq hd (openUnitSquare_subset hz), htm,
      invFunOn_disc_eq hd (openUnitSquare_subset hm), div_eq_mul_inv, mul_smul] at e3
    exact e3.symm
  rw [e4]
  exact ⟨hz, hzy.symm⟩

end BordismPresentation.StringNets
