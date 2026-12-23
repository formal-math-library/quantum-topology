/-
A piece cut along a disc into two planar pieces is planar.
-/
import Canon.Bridge.Proofs.KneserMilnor.DiscGlue
import Canon.Bridge.Proofs.KneserMilnor.SphereCollar
import Canon.Bridge.Proofs.KneserMilnor.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutGlue
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.HandleWall
import Canon.Other.Proofs.Lemmas.Topology.Shrinking
import Mathlib.Geometry.Manifold.Metrizable

/-!
# A piece cut along a disc into two planar pieces

In the chart of a cut the two new caps are pushed onto the disc by homeomorphisms supported in
the chart.  The two pieces then meet in the disc, their spheres make up with the old sphere's
collar the boundary of the piece that was cut, and so that piece is planar.

* `KneserMilnor.capHeight`, `KneserMilnor.openSlab`, `KneserMilnor.flipChart`.
* `KneserMilnor.isPlanar_piece_of_handleCut`.
-/

open Set Metric Filter Topology Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 : Set E3 := sphere 0 1

/-- The height of the new cap over the plane: that of the handle on the disc, falling to zero
outside it. -/
def capHeight (τ : ℝ) (w : ℂ) : ℝ :=
  if ‖w‖ ≤ 1 then handleHeight τ w else τ * max 0 (1 - (‖w‖ - 1) / τ)

/-- The inside of a slab. -/
def openSlab (σ : ℝ) : Set (ℂ × ℝ) :=
  ball 0 (1 + σ) ×ˢ Ioo (-σ) σ

theorem openSlab_subset (σ : ℝ) : openSlab σ ⊆ slab σ :=
  prod_mono ball_subset_closedBall Ioo_subset_Icc_self

theorem isOpen_openSlab (σ : ℝ) : IsOpen (openSlab σ) :=
  isOpen_ball.prod isOpen_Ioo

theorem slab_subset_openSlab {τ σ : ℝ} (hσ : τ < σ) : slab τ ⊆ openSlab σ :=
  prod_mono (closedBall_subset_ball (add_lt_add_of_le_of_lt (by norm_num) hσ))
      (Icc_subset_Ioo (neg_lt_neg hσ) hσ)

theorem capHeight_of_le {τ : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1) : capHeight τ w = handleHeight τ w :=
  if_pos hw

theorem handleHeight_of_norm_eq_one {τ : ℝ} {w : ℂ} (hw : ‖w‖ = 1) : handleHeight τ w = τ := by
  simp [handleHeight, hw, glueInv]

theorem capHeight_mem {τ : ℝ} (hτ : 0 < τ) (w : ℂ) : capHeight τ w ∈ Icc 0 τ := by
  unfold capHeight
  split_ifs with h
  · exact Ioc_subset_Icc_self (handleHeight_mem hτ h)
  · refine ⟨mul_nonneg hτ.le (le_max_left _ _), mul_le_of_le_one_right hτ.le (max_le zero_le_one ?_)⟩
    rw [sub_le_self_iff]
    exact div_nonneg ((sub_pos.2 (not_le.1 h)).le) hτ.le

theorem continuous_capHeight {τ : ℝ} : Continuous (capHeight τ) := by
  refine continuous_if_le continuous_norm continuous_const ?_ (Continuous.continuousOn (by fun_prop))
    fun w hw ↦ ?_
  · exact continuousOn_handleHeight.mono fun w hw ↦ mem_closedBall_zero_iff.2 hw
  · simp [handleHeight_of_norm_eq_one hw, hw]

/-- Over the plane the cap is carried onto the disc by a homeomorphism moving only points inside
a slab. -/
theorem exists_pushDown {τ σ : ℝ} (hτ : 0 < τ) (hσ : τ < σ) :
    ∃ G : ℂ × ℝ ≃ₜ ℂ × ℝ, (∀ p ∉ openSlab σ, G p = p) ∧ ∀ p,
      (G p).1 = p.1 ∧ (capHeight τ p.1 ≤ (G p).2 ↔ 0 ≤ p.2) ∧
        ((G p).2 = capHeight τ p.1 ↔ p.2 = 0) := by
  have hσ0 : 0 < σ := hτ.trans hσ
  let m : ℝ → ℝ := fun u ↦ max 0 (1 - |u| / σ)
  let g : ℂ → ℝ → ℝ := fun w u ↦ u + capHeight τ w * m u
  have hm : ∀ u v, |m u - m v| ≤ |u - v| / σ := fun u v ↦ by
    have h1 := abs_max_sub_max_le_abs (1 - |u| / σ) (1 - |v| / σ) 0
    rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ), sub_sub_sub_cancel_left, ← sub_div, abs_div,
      abs_of_pos hσ0, abs_sub_comm (|v|)] at h1
    exact h1.trans ((div_le_div_iff_of_pos_right hσ0).2 (abs_abs_sub_abs_le_abs_sub u v))
  have hmono : ∀ w, StrictMono (g w) := fun w u v huv ↦ by
    obtain ⟨h0, h1⟩ := capHeight_mem hτ w
    have h2 : capHeight τ w * (m u - m v) ≤ τ * ((v - u) / σ) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_of_nonneg h0]
      refine mul_le_mul h1 ((hm u v).trans_eq ?_) (abs_nonneg _) hτ.le
      rw [abs_of_nonpos (sub_nonpos.2 huv.le), neg_sub]
    have h3 : τ * ((v - u) / σ) < v - u := by
      rw [mul_div_assoc', div_lt_iff₀ hσ0]
      nlinarith
    show u + capHeight τ w * m u < v + capHeight τ w * m v
    nlinarith
  have hfix : ∀ p : ℂ × ℝ, p ∉ openSlab σ → g p.1 p.2 = p.2 := fun p hp ↦ by
    by_cases h : σ ≤ |p.2|
    · have : m p.2 = 0 := max_eq_left (by rw [sub_nonpos, one_le_div hσ0]; exact h)
      simp [g, this]
    · have hw : 1 + σ ≤ ‖p.1‖ := not_lt.1 fun hlt ↦
        hp ⟨mem_ball_zero_iff.2 hlt, abs_lt.1 (not_le.1 h)⟩
      have hη : capHeight τ p.1 = 0 := by
        rw [capHeight, if_neg (((lt_add_of_pos_right _ (hτ.trans_le hσ.le)).trans_le hw).not_ge),
            mul_eq_zero]
        refine Or.inr (max_eq_left ?_)
        rw [sub_nonpos, one_le_div hτ]
        exact hσ.le.trans (le_sub_iff_add_le'.2 hw)
      simp [g, hη]
  let G : ℂ × ℝ → ℂ × ℝ := fun p ↦ (p.1, g p.1 p.2)
  have hGc : Continuous G := continuous_fst.prodMk (continuous_snd.add
    ((continuous_capHeight.comp continuous_fst).mul
      (continuous_const.max (continuous_const.sub (continuous_snd.abs.div_const σ)))))
  have hGb : Function.Bijective G := by
    refine ⟨fun p q h ↦ ?_, fun p ↦ ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [← h1] at h2
      exact Prod.ext h1 ((hmono _).injective h2)
    · obtain ⟨u, hu⟩ : p.2 ∈ range (g p.1) := by
        have hgc : Continuous (g p.1) := by fun_prop
        have hb : ∀ u, u ≤ g p.1 u ∧ g p.1 u ≤ u + τ := fun u ↦ by
          obtain ⟨h0, h1⟩ := capHeight_mem hτ p.1
          have hm1 : m u ≤ 1 := max_le zero_le_one (by
            rw [sub_le_self_iff]
            exact div_nonneg (abs_nonneg _) hσ0.le)
          have hm0 : 0 ≤ m u := le_max_left _ _
          constructor <;> simp only [g] <;> nlinarith
        obtain ⟨u, -, hu⟩ := intermediate_value_Icc (show p.2 - τ ≤ p.2 from sub_le_self _ hτ.le)
            hgc.continuousOn
          ⟨by linarith [(hb (p.2 - τ)).2], (hb p.2).1⟩
        exact ⟨u, hu⟩
      exact ⟨(p.1, u), Prod.ext rfl hu⟩
  let E := Equiv.ofBijective G hGb
  refine ⟨E.toHomeomorphOfContinuousOpen hGc fun V hV ↦
      Canon.isOpen_image_of_continuousOn_injOn hV hGc.continuousOn hGb.1.injOn,
    fun p hp ↦ Prod.ext rfl (hfix p hp), fun p ↦ ⟨rfl, ?_, ?_⟩⟩
  · show capHeight τ p.1 ≤ g p.1 p.2 ↔ 0 ≤ p.2
    rw [show capHeight τ p.1 = g p.1 0 by simp [g, m], (hmono _).le_iff_le]
  · show g p.1 p.2 = capHeight τ p.1 ↔ p.2 = 0
    rw [show capHeight τ p.1 = g p.1 0 by simp [g, m], (hmono _).injective.eq_iff]

/-- Over the unit disc the model vanishes at the height of the handle and on the wall above it. -/
theorem handleModel_eq_zero_iff {τ : ℝ} (hτ : 0 < τ) {p : ℂ × ℝ} (hp : ‖p.1‖ ≤ 1) :
    handleModel τ p = 0 ↔
      |p.2| = handleHeight τ p.1 ∨ ‖p.1‖ = 1 ∧ handleHeight τ p.1 ≤ |p.2| := by
  set u := (1 - ‖p.1‖ ^ 2) / (2 * Real.exp 1) with hu_def
  have hu : u ∈ Icc 0 (2 * Real.exp 1)⁻¹ := handleHeight_arg_mem hp
  obtain ⟨hG0, hG1⟩ := glueInv_mem hu
  have he : (0 : ℝ) < 2 * Real.exp 1 := by positivity
  set x := 1 - (p.2 / τ) ^ 2 with hx_def
  have hmodel : handleModel τ p = 2 * Real.exp 1 * (u - expNegInvGlue x) := by
    rw [hu_def, mul_sub, mul_div_cancel₀ _ he.ne', handleModel]
  have hat : expNegInvGlue (glueInv u) = u := by
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]
      simp [glueInv, expNegInvGlue]
    · have h1 : Real.log u < 0 := Real.log_neg h (hu.2.trans_lt (inv_lt_one_of_one_lt₀ (by
        nlinarith [Real.add_one_le_exp 1])))
      rw [expNegInvGlue, if_neg (not_le.2 (show 0 < glueInv u from inv_pos.2 (by linarith))),
        glueInv, inv_inv, neg_neg, Real.exp_log h]
  have hheight : handleHeight τ p.1 ^ 2 = τ ^ 2 * (1 - glueInv u) := by
    rw [handleHeight, mul_pow, Real.sq_sqrt (by linarith)]
  have hxh : glueInv u = x ↔ |p.2| = handleHeight τ p.1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (handleHeight_mem hτ hp).1.le, sq_abs, hheight, hx_def, div_pow]
    constructor <;> intro h
    · rw [h]
      field_simp
      exact eq_sub_iff_add_eq.2 (add_sub_cancel _ _)
    · rw [h]
      field_simp
      ring
  constructor
  · intro h0
    have hxu : expNegInvGlue x = u := by
      rw [hmodel, mul_eq_zero, sub_eq_zero] at h0
      exact (h0.resolve_left he.ne').symm
    have hle : x ≤ glueInv u := (expNegInvGlue_le_iff hu x).1 hxu.le
    rcases hu.1.eq_or_lt with h | h
    · refine Or.inr ⟨?_, (handleModel_nonneg_iff hτ hp).1 h0.ge⟩
      have h1 : 1 - ‖p.1‖ ^ 2 = 0 := by
        rw [hu_def, eq_comm, div_eq_zero_iff] at h
        exact h.resolve_right he.ne'
      nlinarith [norm_nonneg p.1]
    · refine Or.inl (hxh.1 (le_antisymm (not_lt.1 fun hlt ↦ ?_) hle))
      have hx0 : 0 < x := not_le.1 fun hx ↦ by
        rw [expNegInvGlue.zero_of_nonpos hx] at hxu
        exact h.not_ge hxu.ge
      have h2 : expNegInvGlue x < expNegInvGlue (glueInv u) := by
        rw [expNegInvGlue, if_neg (not_le.2 hx0), expNegInvGlue, if_neg (not_le.2 (hx0.trans hlt))]
        exact Real.exp_lt_exp.2 (neg_lt_neg (inv_strictAnti₀ hx0 hlt))
      exact h2.not_ge (hat.trans_le hxu.ge)
  · rintro (h | ⟨h1, h2⟩)
    · rw [hmodel, ← hxh.2 h, hat, sub_self, mul_zero]
    · refine le_antisymm ((handleModel_le τ p).trans_eq (by rw [h1]; ring)) ?_
      exact (handleModel_nonneg_iff hτ hp).2 h2

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}

/-- A chart read upside down. -/
def flipChart (e : OpenPartialHomeomorph (ℂ × ℝ) N) : OpenPartialHomeomorph (ℂ × ℝ) N :=
  ((Homeomorph.refl ℂ).prodCongr (Homeomorph.neg ℝ)).toOpenPartialHomeomorph.trans e

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem flipChart_apply (p : ℂ × ℝ) : flipChart e p = e (p.1, -p.2) := rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem mem_flipChart_source {p : ℂ × ℝ} : p ∈ (flipChart e).source ↔ (p.1, -p.2) ∈ e.source := by
  simp [flipChart, Prod.map]

theorem neg_mem_slab {σ : ℝ} {p : ℂ × ℝ} : (p.1, -p.2) ∈ slab σ ↔ p ∈ slab σ := by
  simp only [slab, mem_prod, mem_Icc]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
theorem flipChart_image {σ : ℝ} {s : Set (ℂ × ℝ)} (hs : s = slab σ ∨ s = openSlab σ) :
    flipChart e '' s = e '' s := by
  have hsymm : ∀ p ∈ s, (p.1, -p.2) ∈ s := fun p hp ↦ by
    rcases hs with rfl | rfl
    · exact neg_mem_slab.2 hp
    · exact ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  refine Subset.antisymm ?_ fun x ⟨p, hp, hx⟩ ↦ ⟨(p.1, -p.2), hsymm p hp, by simp [flipChart_apply, hx]⟩
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨_, hsymm p hp, rfl⟩

/-- A meridian chart read upside down is one. -/
theorem isMeridianChart_flipChart (he : IsMeridianChart h e) :
    IsMeridianChart h (flipChart e) where
  contMDiffOn := by
    refine he.contMDiffOn.comp (g := fun p => e p) ?_ fun p hp ↦ mem_flipChart_source.1 hp
    exact ((contDiff_fst.prodMk contDiff_snd.neg).contMDiff).contMDiffOn
  contMDiffOn_symm := by
    have h1 : ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ fun p : ℂ × ℝ ↦ (p.1, -p.2) :=
      (contDiff_fst.prodMk contDiff_snd.neg).contMDiff
    exact h1.comp_contMDiffOn (he.contMDiffOn_symm.mono fun x hx ↦ hx.1)
  disc_subset := fun p hp ↦ mem_flipChart_source.2
    (he.disc_subset ⟨hp.1, by simp [show p.2 = 0 from hp.2]⟩)
  pos_iff p hp := he.pos_iff (p.1, -p.2) (mem_flipChart_source.1 hp)
  eq_zero_iff p hp := he.eq_zero_iff (p.1, -p.2) (mem_flipChart_source.1 hp)

/-- A cut read in the chart upside down. -/
theorem isHandleCut_flipChart (hc : IsHandleCut h e τ h₁) : IsHandleCut h (flipChart e) τ h₁ where
  pos := hc.pos
  slab_subset p hp := mem_flipChart_source.2 (hc.slab_subset (neg_mem_slab.2 hp))
  contMDiff := hc.contMDiff
  regular := hc.regular
  pos_iff_chart p hp := by
    rw [flipChart_apply, hc.pos_iff_chart _ (mem_flipChart_source.1 hp)]
    simp [handleModel, neg_div]
  eq_zero_iff_chart p hp := by
    rw [flipChart_apply, hc.eq_zero_iff_chart _ (mem_flipChart_source.1 hp)]
    simp [handleModel, neg_div]
  pos_iff x hx := hc.pos_iff x fun h' ↦ hx (by rw [flipChart_image (Or.inl rfl)]; exact h')
  eq_zero_iff x hx := hc.eq_zero_iff x fun h' ↦ hx (by rw [flipChart_image (Or.inl rfl)]; exact h')

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A chart containing a slab contains a larger one. -/
theorem exists_larger_slab {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}
    (hsub₀ : slab τ ⊆ e.source) (hτ : 0 < τ) : ∃ σ, τ < σ ∧ slab σ ⊆ e.source := by
  obtain ⟨δ, hδ, hsub⟩ :=
    (isCompact_slab τ).exists_cthickening_subset_open e.open_source hsub₀
  refine ⟨τ + δ, lt_add_of_pos_right τ hδ, fun p ⟨hw, ht⟩ ↦ hsub ?_⟩
  rw [mem_closedBall_zero_iff] at hw
  have hpos : 0 < 1 + τ := add_pos zero_lt_one hτ
  let k : ℝ := (1 + τ) / max (1 + τ) ‖p.1‖
  have hk : k ≤ 1 := (div_le_one (lt_max_of_lt_left hpos)).2 (le_max_left _ _)
  have hk0 : 0 ≤ k := div_nonneg hpos.le (le_max_of_le_left hpos.le)
  have hkm : k * max (1 + τ) ‖p.1‖ = 1 + τ := div_mul_cancel₀ _ (lt_max_of_lt_left hpos).ne'
  refine mem_cthickening_of_dist_le p (k • p.1, max (-τ) (min τ p.2)) δ _
    ⟨mem_closedBall_zero_iff.2 ?_, le_max_left _ _, max_le (neg_le_self hτ.le) (min_le_left _ _)⟩ ?_
  · rw [norm_smul, Real.norm_of_nonneg hk0]
    nlinarith [le_max_right (1 + τ) ‖p.1‖]
  · rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq]
    refine max_le ?_ (abs_le.2 ?_)
    · rw [show p.1 - k • p.1 = (1 - k) • p.1 by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 hk)]
      rcases le_total ‖p.1‖ (1 + τ) with h' | h'
      · rw [max_eq_left h'] at hkm
        have hk1 : k = 1 := mul_right_cancel₀ hpos.ne' (hkm.trans (one_mul _).symm)
        rw [hk1, sub_self, zero_mul]
        exact hδ.le
      · rw [max_eq_right h'] at hkm
        nlinarith
    · obtain ⟨h1, h2⟩ := ht
      rcases le_total p.2 τ with h' | h' <;> rcases le_total (-τ) p.2 with h'' | h'' <;>
        simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h', h'',
          show -τ ≤ τ from neg_le_self hτ.le] <;>
        constructor <;> linarith

/-- Off the slab the two functions have the same sides. -/
theorem nonneg_iff_of_notMem (hc : IsHandleCut h e τ h₁) {x : N} (hx : x ∉ e '' slab τ) :
    0 ≤ h₁ x ↔ 0 ≤ h x := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hc.pos_iff x hx, eq_comm, hc.eq_zero_iff x hx, eq_comm]

/-- Over a cut the side in the chart is the two columns above and below the handle. -/
theorem nonneg_cut_iff (hc : IsHandleCut h e τ h₁) {q : ℂ × ℝ} (hq : q ∈ e.source) :
    0 ≤ h₁ (e q) ↔ ‖q.1‖ ≤ 1 ∧ handleHeight τ q.1 ≤ |q.2| := by
  have h1 : 0 ≤ h₁ (e q) ↔ 0 ≤ handleModel τ q := by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hc.pos_iff_chart q hq, eq_comm,
      hc.eq_zero_iff_chart q hq, eq_comm]
  rw [h1]
  by_cases hw : ‖q.1‖ ≤ 1
  · simp [hw, handleModel_nonneg_iff hc.pos hw]
  · simp only [hw, false_and, iff_false, not_le]
    exact (handleModel_le τ q).trans_lt (by nlinarith [not_le.1 hw])

/-- The upper column lies in the piece at the top of the slab. -/
theorem mem_piece_of_handleHeight_le (hc : IsHandleCut h e τ h₁) {σ : ℝ} (hσ : τ < σ)
    (hsrc : slab σ ⊆ e.source) {q : ℂ × ℝ} (hq : q ∈ slab σ) (hw : ‖q.1‖ ≤ 1)
    (hle : handleHeight τ q.1 ≤ q.2) : e q ∈ piece h₁ (e (0, τ)) := by
  have hτ := hc.pos
  let f : ℂ × ℝ → ℂ × ℝ := fun z ↦
    (z.1, handleHeight τ z.1 + z.2 * (σ - handleHeight τ z.1))
  have hf : ∀ z ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1,
      f z ∈ slab σ ∧ handleHeight τ (f z).1 ≤ |(f z).2| := fun z hz ↦ by
    obtain ⟨h0, h1⟩ := handleHeight_mem hτ (mem_closedBall_zero_iff.1 hz.1)
    have h2 : 0 ≤ z.2 * (σ - handleHeight τ z.1) := mul_nonneg hz.2.1 (by linarith)
    have h3 : z.2 * (σ - handleHeight τ z.1) ≤ σ - handleHeight τ z.1 :=
      mul_le_of_le_one_left (by linarith) hz.2.2
    exact ⟨⟨closedBall_subset_closedBall (by linarith) hz.1, by simp only [f]; linarith,
      by simp only [f]; linarith⟩, le_trans (by simp only [f]; linarith) (le_abs_self _)⟩
  have hfc : ContinuousOn f (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    have hη : ContinuousOn (fun z : ℂ × ℝ ↦ handleHeight τ z.1) (closedBall 0 1 ×ˢ Icc 0 1) :=
      continuousOn_handleHeight.comp continuousOn_fst fun z hz ↦ hz.1
    exact continuousOn_fst.prodMk (hη.add (continuousOn_snd.mul (continuousOn_const.sub hη)))
  have hmem : ∀ z ∈ slab σ, ‖z.1‖ ≤ 1 → handleHeight τ z.1 ≤ z.2 →
      e z ∈ e '' (f '' (closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1)) := fun z hz hzw hzle ↦ by
    obtain ⟨h0, h1⟩ := handleHeight_mem hτ hzw
    have h2 : 0 < σ - handleHeight τ z.1 := by linarith
    exact mem_image_of_mem e ⟨(z.1, (z.2 - handleHeight τ z.1) / (σ - handleHeight τ z.1)),
      ⟨mem_closedBall_zero_iff.2 hzw, div_nonneg (by linarith) h2.le,
        (div_le_one h2).2 (by linarith [hz.2.2])⟩,
      Prod.ext rfl (by simp only [f]; rw [div_mul_cancel₀ _ h2.ne', add_sub_cancel])⟩
  refine ((((convex_closedBall (0 : ℂ) 1).isPreconnected.prod isPreconnected_Icc).image f
    hfc).image e (e.continuousOn.mono ?_)).subset_connectedComponentIn
      (hmem (0, τ) ⟨mem_closedBall_zero_iff.2 (by simp; linarith), by linarith, hσ.le⟩ (by simp)
        (handleHeight_mem hτ (by simp)).2) ?_ (hmem q hq hw hle)
  · rintro _ ⟨z, hz, rfl⟩
    exact hsrc (hf z hz).1
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact (nonneg_cut_iff hc (hsrc (hf z hz).1)).2 ⟨mem_closedBall_zero_iff.1 hz.1, (hf z hz).2⟩

/-- The lower column lies in the piece at the bottom of the slab. -/
theorem mem_piece_of_handleHeight_le_neg (hc : IsHandleCut h e τ h₁) {σ : ℝ} (hσ : τ < σ)
    (hsrc : slab σ ⊆ e.source) {q : ℂ × ℝ} (hq : q ∈ slab σ) (hw : ‖q.1‖ ≤ 1)
    (hle : handleHeight τ q.1 ≤ -q.2) : e q ∈ piece h₁ (e (0, -τ)) := by
  have := mem_piece_of_handleHeight_le (isHandleCut_flipChart hc) hσ
    (fun p hp ↦ mem_flipChart_source.2 (hsrc (neg_mem_slab.2 hp))) (q := (q.1, -q.2))
    (neg_mem_slab.2 hq) hw hle
  simpa [flipChart_apply] using this

/-- The piece at the upper cap, pushed onto the disc. -/
theorem exists_pushed_piece [T2Space N] [IsManifold (𝓡 3) ∞ N] (hh₁ : IsSphereSystem h₁)
    (hc : IsHandleCut h e τ h₁) {σ : ℝ} (hσ : τ < σ) (hsrc : slab σ ⊆ e.source)
    (hne : piece h₁ (e (0, τ)) ≠ piece h₁ (e (0, -τ))) (hp : IsPlanar (piece h₁ (e (0, τ)))) :
    ∃ (A : Set N) (cA : S2 × Ioo (-1 : ℝ) 1 → N), IsClosed A ∧ IsPlanar A ∧
      IsOpenEmbedding cA ∧ middle cA ⊆ A ∧ IsPreconnected (A \ middle cA) ∧
      (∀ p ∈ slab σ, (e p ∈ A ↔ ‖p.1‖ ≤ 1 ∧ 0 ≤ p.2) ∧
        (e p ∈ middle cA ↔ ‖p.1‖ ≤ 1 ∧ 0 ≤ p.2 ∧ (p.2 = 0 ∨ ‖p.1‖ = 1))) ∧
      ∀ x ∉ e '' openSlab σ, (x ∈ A ↔ x ∈ piece h₁ (e (0, τ))) ∧
        (x ∈ middle cA ↔
          x ∈ connectedComponentIn {y | h₁ y = 0} (e (0, handleHeight τ 0))) := by
  have hτ := hc.pos
  have hσ0 : 0 < σ := hτ.trans hσ
  set P := piece h₁ (e (0, τ))
  set q₀ : ℂ × ℝ := (0, handleHeight τ 0)
  set S := connectedComponentIn {y | h₁ y = 0} (e q₀)
  have hmem : ∀ (w : ℂ) (t : ℝ), ‖w‖ ≤ 1 → |t| ≤ σ → (w, t) ∈ slab σ := fun w t hw ht ↦
    ⟨mem_closedBall_zero_iff.2 (hw.trans (by linarith)), abs_le.1 ht⟩
  have hzero : ∀ q ∈ slab σ, h₁ (e q) = 0 ↔ handleModel τ q = 0 := fun q hq ↦
    hc.eq_zero_iff_chart q (hsrc hq)
  have hnn : ∀ q ∈ slab σ, 0 ≤ h₁ (e q) ↔ ‖q.1‖ ≤ 1 ∧ handleHeight τ q.1 ≤ |q.2| := fun q hq ↦
    nonneg_cut_iff hc (hsrc hq)
  have hP : ∀ q ∈ slab σ, e q ∈ P ↔ ‖q.1‖ ≤ 1 ∧ handleHeight τ q.1 ≤ q.2 := fun q hq ↦ by
    refine ⟨fun hqP ↦ ?_, fun ⟨hw, hle⟩ ↦ mem_piece_of_handleHeight_le hc hσ hsrc hq hw hle⟩
    obtain ⟨hw, hle⟩ := (hnn q hq).1 (connectedComponentIn_subset {y | 0 ≤ h₁ y} _ hqP)
    refine ⟨hw, ?_⟩
    rcases le_abs.1 hle with h' | h'
    · exact h'
    · refine absurd ?_ hne
      have hlow : e q ∈ piece h₁ (e (0, -τ)) :=
        mem_piece_of_handleHeight_le_neg hc hσ hsrc hq hw h'
      exact (piece_eq_of_mem hqP).trans (piece_eq_of_mem hlow).symm
  have hq₀ : q₀ ∈ slab σ ∧ ‖q₀.1‖ ≤ 1 := by
    obtain ⟨h0, h1⟩ := handleHeight_mem hτ (w := 0) (by simp)
    exact ⟨hmem _ _ (by simp) (by rw [abs_of_pos h0]; linarith), by simp [q₀]⟩
  have hq₀0 : h₁ (e q₀) = 0 := by
    refine (hzero _ hq₀.1).2 ((handleModel_eq_zero_iff hτ hq₀.2).2 (Or.inl ?_))
    exact abs_of_pos (handleHeight_mem hτ hq₀.2).1
  have hSP : S ⊆ P := by
    have h1 : e q₀ ∈ P := (hP _ hq₀.1).2 ⟨hq₀.2, le_rfl⟩
    rw [show P = piece h₁ (e q₀) from piece_eq_of_mem h1]
    exact connectedComponentIn_mono _ fun y hy ↦ (show h₁ y = 0 from hy).ge
  have hS : ∀ q ∈ slab σ, e q ∈ S ↔ ‖q.1‖ ≤ 1 ∧ handleHeight τ q.1 ≤ q.2 ∧
      (q.2 = handleHeight τ q.1 ∨ ‖q.1‖ = 1) := fun q hq ↦ by
    constructor
    · intro hqS
      obtain ⟨hw, hle⟩ := (hP q hq).1 (hSP hqS)
      refine ⟨hw, hle, ?_⟩
      have h0 := (hzero q hq).1 (connectedComponentIn_subset {y | h₁ y = 0} _ hqS)
      have hpos : 0 ≤ q.2 := (handleHeight_mem hτ hw).1.le.trans hle
      rcases (handleModel_eq_zero_iff hτ hw).1 h0 with h' | h'
      · exact Or.inl (by rwa [abs_of_nonneg hpos] at h')
      · exact Or.inr h'.1
    · rintro ⟨hw, hle, hor⟩
      -- the cap with the wall above its rim
      let cap : Set (ℂ × ℝ) := (fun w : ℂ ↦ (w, handleHeight τ w)) '' closedBall 0 1 ∪
        sphere 0 1 ×ˢ Icc τ σ
      have hcap : ∀ z ∈ cap, z ∈ slab σ ∧ h₁ (e z) = 0 := by
        rintro z (⟨w, hw, rfl⟩ | ⟨hzw, hz⟩)
        · rw [mem_closedBall_zero_iff] at hw
          obtain ⟨h0, h1⟩ := handleHeight_mem hτ hw
          have hs := hmem w _ hw (show |handleHeight τ w| ≤ σ by rw [abs_of_pos h0]; linarith)
          exact ⟨hs, (hzero _ hs).2 ((handleModel_eq_zero_iff hτ hw).2 (Or.inl (abs_of_pos h0)))⟩
        · rw [mem_sphere_zero_iff_norm] at hzw
          have hs := hmem z.1 z.2 hzw.le (abs_le.2 ⟨by linarith [hz.1], hz.2⟩)
          refine ⟨hs, (hzero _ hs).2 ((handleModel_eq_zero_iff hτ hzw.le).2 (Or.inr ⟨hzw, ?_⟩))⟩
          rw [handleHeight_of_norm_eq_one hzw]
          exact hz.1.trans (le_abs_self _)
      have hcc : IsPreconnected cap := by
        refine IsPreconnected.union ((1 : ℂ), τ) ⟨1, by simp, ?_⟩ ⟨by simp, left_mem_Icc.2 hσ.le⟩
          ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _
            (continuousOn_id.prodMk continuousOn_handleHeight))
          ((isConnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ)
            zero_le_one).isPreconnected.prod isPreconnected_Icc)
        simp [handleHeight_of_norm_eq_one]
      have hqc : q ∈ cap := by
        rcases hor with h' | h'
        · exact Or.inl ⟨q.1, mem_closedBall_zero_iff.2 hw, Prod.ext rfl h'.symm⟩
        · refine Or.inr ⟨mem_sphere_zero_iff_norm.2 h', ?_, hq.2.2⟩
          rwa [handleHeight_of_norm_eq_one h'] at hle
      refine (hcc.image e (e.continuousOn.mono fun z hz ↦ hsrc (hcap z hz).1)
        ).subset_connectedComponentIn
          ⟨q₀, Or.inl ⟨0, by simp, rfl⟩, rfl⟩ ?_ (mem_image_of_mem e hqc)
      rintro _ ⟨z, hz, rfl⟩
      exact (hcap z hz).2
  -- the ambient push
  obtain ⟨G, hGfix, hG⟩ := exists_pushDown hτ hσ
  have hGslab : ∀ p, G p ∈ slab σ ↔ p ∈ slab σ := fun p ↦ by
    by_cases hp' : p ∈ openSlab σ
    · refine iff_of_true (by_contra fun hG' ↦ ?_) (openSlab_subset σ hp')
      have := G.injective (hGfix _ fun h' ↦ hG' (openSlab_subset σ h'))
      exact hG' (this.symm ▸ openSlab_subset σ hp')
    · rw [hGfix p hp']
  have hGsrc : ∀ p, p ∈ e.source ↔ G p ∈ e.source := fun p ↦ by
    by_cases hp' : p ∈ slab σ
    · exact iff_of_true (hsrc hp') (hsrc ((hGslab p).2 hp'))
    · rw [hGfix p fun h' ↦ hp' (openSlab_subset σ h')]
  let r : e.source ≃ₜ e.source := G.subtype hGsrc
  have hj : IsOpenEmbedding (e.source.domRestrict e) := e.isOpenEmbedding_restrict
  obtain ⟨Ψ, hΨ, hΨfix⟩ := Canon.exists_homeomorph_extend hj r
    (K := Subtype.val ⁻¹' slab σ)
    (Subtype.isCompact_iff.2 (by
      rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 hsrc]
      exact isCompact_slab σ))
    fun p hp' ↦ Subtype.ext (hGfix _ fun h' ↦ hp' (openSlab_subset σ h'))
  have hΨe : ∀ p ∈ slab σ, Ψ (e p) = e (G p) := fun p hp' ↦ hΨ ⟨p, hsrc hp'⟩
  have hΨx : ∀ x ∉ e '' openSlab σ, Ψ x = x := fun x hx ↦ by
    by_cases hx' : x ∈ e '' slab σ
    · obtain ⟨p, hp', rfl⟩ := hx'
      rw [hΨe p hp', hGfix p fun h' ↦ hx (mem_image_of_mem e h')]
    · refine hΨfix x ?_
      rintro ⟨p, hp', rfl⟩
      exact hx' (mem_image_of_mem e hp')
  obtain ⟨c₁, hc₁, hmid, hs⟩ := hh₁.exists_collar hq₀0
  have hmem₁ : e q₀ ∈ middle c₁ := hmid.symm.subset (mem_connectedComponentIn hq₀0)
  obtain ⟨v₀, hv₀⟩ := hmem₁
  have hv₀' : c₁ (v₀, ⟨0, by simp⟩) ∈ P := hSP (hmid.subset ⟨v₀, rfl⟩)
  have hmA : middle (Ψ.symm ∘ c₁) = Ψ ⁻¹' S := by
    rw [show S = middle c₁ from hmid.symm]
    ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨v, (Ψ.apply_symm_apply _).symm⟩
    · rintro ⟨v, hv⟩
      exact ⟨v, by simp [show c₁ (v, ⟨0, by simp⟩) = Ψ x from hv]⟩
  refine ⟨Ψ ⁻¹' P, Ψ.symm ∘ c₁,
    (isClosed_piece hh₁.contMDiff.continuous _).preimage Ψ.continuous,
    hp.preimage Ψ, Ψ.symm.isOpenEmbedding.comp hc₁, hmA.trans_subset (preimage_mono hSP), ?_,
    fun p hp' ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hmA, ← preimage_sdiff, show S = middle c₁ from hmid.symm, ← Ψ.image_symm]
    exact (isPreconnected_piece_diff hc₁ (fun v s ↦ (hs v s).1) hv₀').image _
      Ψ.symm.continuous.continuousOn
  · obtain ⟨h1, h2, h3⟩ := hG p
    rw [hmA, mem_preimage, mem_preimage, hΨe p hp', hP _ ((hGslab p).2 hp'),
      hS _ ((hGslab p).2 hp'), h1]
    refine ⟨and_congr_right fun hw ↦ ?_, and_congr_right fun hw ↦ ?_⟩
    · rw [← capHeight_of_le hw, h2]
    · rw [← capHeight_of_le hw, h2, h3]
  · rw [hmA, mem_preimage, mem_preimage, hΨx x hx]
    exact ⟨Iff.rfl, Iff.rfl⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- A sphere with the inside of a disc in it taken out is connected. -/
theorem isPreconnected_middle_diff {c' : S2 × Ioo (-1 : ℝ) 1 → N} (hc' : IsOpenEmbedding c')
    {δ : ℂ → N} (hδc : ContinuousOn δ (closedBall 0 1)) (hδi : InjOn δ (closedBall 0 1))
    (hδc' : MapsTo δ (closedBall 0 1) (middle c')) :
    IsPreconnected (middle c' \ δ '' ball 0 1) := by
  have : Nonempty (S2 × Ioo (-1 : ℝ) 1) :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, ⟨0, by simp⟩)⟩
  let e' := hc'.toOpenPartialHomeomorph c'
  let d : ℂ → S2 := fun w ↦ (e'.symm (δ w)).1
  have hd1 : ∀ w ∈ closedBall (0 : ℂ) 1, c' (d w, ⟨0, by simp⟩) = δ w := fun w hw ↦ by
    obtain ⟨v, hv⟩ := hδc' hw
    have : e'.symm (δ w) = (v, ⟨0, by simp⟩) := by
      rw [← hv]
      exact hc'.toOpenPartialHomeomorph_left_inv
    simp only [d, this]
    exact hv
  have hd : Canon.IsDiscMap d := by
    refine ⟨continuous_fst.comp_continuousOn (e'.continuousOn_symm.comp hδc fun w hw ↦ ?_),
      fun w hw v hv h' ↦ hδi hw hv ?_⟩
    · obtain ⟨v, hv⟩ := hδc' hw
      simp only [e', IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨_, hv⟩
    · rw [← hd1 w hw, ← hd1 v hv, h']
  obtain ⟨G, hG, hrim, hball⟩ := hd.exists_compl
  have himg : middle c' \ δ '' ball 0 1 =
      (fun v ↦ c' (v, ⟨0, by simp⟩)) '' (G '' closedBall 0 1) := by
    rw [← ball_union_sphere, image_union, hball, hrim]
    ext x
    constructor
    · rintro ⟨⟨v, rfl⟩, hx⟩
      refine ⟨v, ?_, rfl⟩
      by_cases hv : v ∈ d '' closedBall 0 1
      · obtain ⟨w, hw, rfl⟩ := hv
        rw [mem_closedBall_zero_iff] at hw
        refine Or.inr ⟨w, mem_sphere_zero_iff_norm.2 (le_antisymm hw (not_lt.1 fun hlt ↦ hx ?_)), rfl⟩
        exact ⟨w, mem_ball_zero_iff.2 hlt, (hd1 w (mem_closedBall_zero_iff.2 hw)).symm⟩
      · exact Or.inl hv
    · rintro ⟨v, hv, rfl⟩
      refine ⟨mem_range_self v, fun ⟨w, hw, hwv⟩ ↦ ?_⟩
      rw [← hd1 w (ball_subset_closedBall hw)] at hwv
      have hvw : d w = v := congrArg Prod.fst (hc'.injective hwv)
      rcases hv with hv | ⟨u, hu, huv⟩
      · exact hv ⟨w, ball_subset_closedBall hw, hvw⟩
      · have := hd.injOn (ball_subset_closedBall hw) (sphere_subset_closedBall hu)
          (hvw.trans huv.symm)
        rw [this, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hu] at hw
        exact lt_irrefl _ hw
  rw [himg]
  exact hG.isPreconnected_image.image _
    (hc'.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn

/-- A piece cut along a disc into two planar pieces is planar. -/
theorem isPlanar_piece_of_handleCut [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N]
    (hh : IsSphereSystem h) (hh₁ : IsSphereSystem h₁) (he : IsMeridianChart h e)
    (hc : IsHandleCut h e τ h₁) (hne : piece h₁ (e (0, τ)) ≠ piece h₁ (e (0, -τ)))
    (hp : IsPlanar (piece h₁ (e (0, τ)))) (hm : IsPlanar (piece h₁ (e (0, -τ)))) :
    IsPlanar (piece h (e (0, 0))) := by
  have : TopologicalSpace.MetrizableSpace N := Manifold.metrizableSpace (𝓡 3) N
  have hτ := hc.pos
  obtain ⟨σ, hσ, hsrc⟩ := exists_larger_slab hc.slab_subset hτ
  have hσ0 : 0 < σ := hτ.trans hσ
  have hmeet : ∀ y ∈ piece h₁ (e (0, τ)), y ∉ piece h₁ (e (0, -τ)) := fun y h1 h2 ↦
    hne ((piece_eq_of_mem h1).trans (piece_eq_of_mem h2).symm)
  obtain ⟨A, cA, hA, hAp, hcA, hmA, hAc, hAin, hAout⟩ := exists_pushed_piece hh₁ hc hσ hsrc hne hp
  obtain ⟨B, cB, hB, hBp, hcB, hmB, hBc, hBin, hBout⟩ := exists_pushed_piece (e := flipChart e)
    hh₁ (isHandleCut_flipChart hc) hσ
    (fun p hp' ↦ mem_flipChart_source.2 (hsrc (neg_mem_slab.2 hp')))
    (by simpa [flipChart_apply] using hne.symm) (by simpa [flipChart_apply] using hm)
  simp only [flipChart_apply, flipChart_image (Or.inr rfl)] at hBout
  have hBin' : ∀ p ∈ slab σ, (e p ∈ B ↔ ‖p.1‖ ≤ 1 ∧ p.2 ≤ 0) ∧
      (e p ∈ middle cB ↔ ‖p.1‖ ≤ 1 ∧ p.2 ≤ 0 ∧ (p.2 = 0 ∨ ‖p.1‖ = 1)) := fun p hp' ↦ by
    have := hBin (p.1, -p.2) (neg_mem_slab.2 hp')
    simpa [flipChart_apply] using this
  -- the two sets fill the side near their common disc
  have hAB0 : ∀ x ∈ A ∪ B, 0 ≤ h x := by
    intro x hx
    by_cases hx' : x ∈ e '' openSlab σ
    · obtain ⟨p, hp', rfl⟩ := hx'
      have hps := openSlab_subset σ hp'
      refine (he.nonneg_iff (hsrc hps)).2 ?_
      exact hx.elim (fun h' ↦ ((hAin p hps).1.1 h').1) fun h' ↦ ((hBin' p hps).1.1 h').1
    · refine hc.nonneg_of_nonneg he ?_
      exact hx.elim (fun h' ↦ connectedComponentIn_subset {y | 0 ≤ h₁ y} _ ((hAout x hx').1.1 h'))
        fun h' ↦ connectedComponentIn_subset {y | 0 ≤ h₁ y} _ ((hBout x hx').1.1 h')
  have hboxo : IsOpen (e '' openSlab σ) :=
    e.isOpen_image_of_subset_source (isOpen_openSlab σ) ((openSlab_subset σ).trans hsrc)
  have hslabc : IsClosed (e '' slab τ) :=
    ((isCompact_slab τ).image_of_continuousOn (e.continuousOn.mono hc.slab_subset)).isClosed
  have hboxτ : e '' slab τ ⊆ e '' openSlab σ := image_mono (slab_subset_openSlab hσ)
  have hfill : ∀ x ∈ A ∪ B, ∀ᶠ y in 𝓝 x, 0 ≤ h y → y ∈ A ∪ B := by
    intro x hx
    have hin : ∀ y ∈ e '' openSlab σ, 0 ≤ h y → y ∈ A ∪ B := by
      rintro _ ⟨p, hp', rfl⟩ h0
      have hps := openSlab_subset σ hp'
      have hw := (he.nonneg_iff (hsrc hps)).1 h0
      rcases le_total 0 p.2 with ht | ht
      · exact Or.inl ((hAin p hps).1.2 ⟨hw, ht⟩)
      · exact Or.inr ((hBin' p hps).1.2 ⟨hw, ht⟩)
    by_cases hx' : x ∈ e '' openSlab σ
    · filter_upwards [hboxo.mem_nhds hx'] with y hy using hin y hy
    have hxτ : x ∉ e '' slab τ := fun h' ↦ hx' (hboxτ h')
    rcases hx with hx | hx
    · filter_upwards [hslabc.isOpen_compl.mem_nhds hxτ,
        hh₁.eventually_mem_piece ((hAout x hx').1.1 hx)] with y hy hy₁ h0
      by_cases hy' : y ∈ e '' openSlab σ
      · exact hin y hy' h0
      · exact Or.inl ((hAout y hy').1.2 (hy₁ ((nonneg_iff_of_notMem hc hy).2 h0)))
    · filter_upwards [hslabc.isOpen_compl.mem_nhds hxτ,
        hh₁.eventually_mem_piece ((hBout x hx').1.1 hx)] with y hy hy₁ h0
      by_cases hy' : y ∈ e '' openSlab σ
      · exact hin y hy' h0
      · exact Or.inr ((hBout y hy').1.2 (hy₁ ((nonneg_iff_of_notMem hc hy).2 h0)))
  have hclopen : ∀ T : Set N, IsPreconnected T → T ⊆ {y | 0 ≤ h y} → (T ∩ (A ∪ B)).Nonempty →
      T ⊆ A ∪ B := by
    intro T hT hT0 ⟨z, hzT, hz⟩
    obtain ⟨O, hO, hsub, hOAB⟩ : ∃ O, IsOpen O ∧ A ∪ B ⊆ O ∧ ∀ y ∈ O, 0 ≤ h y → y ∈ A ∪ B :=
      ⟨interior {y | 0 ≤ h y → y ∈ A ∪ B}, isOpen_interior,
        fun x hx ↦ mem_interior_iff_mem_nhds.2 (hfill x hx),
        fun y hy ↦ (interior_subset hy : y ∈ {y | 0 ≤ h y → y ∈ A ∪ B})⟩
    intro y hy
    by_contra hyn
    obtain ⟨x, hxT, hxO, hxn⟩ := hT O (A ∪ B)ᶜ hO (hA.union hB).isOpen_compl
      (fun x hx ↦ (em (x ∈ A ∪ B)).imp (fun h' ↦ hsub h') id) ⟨z, hzT, hsub hz⟩ ⟨y, hy, hyn⟩
    exact hxn (hOAB x hxO (hT0 hxT))
  have h00 : ((0 : ℂ), (0 : ℝ)) ∈ slab σ := ⟨by simp; linarith, by simp [hσ0.le]⟩
  have h00A : e (0, 0) ∈ A ∪ B := Or.inl ((hAin _ h00).1.2 ⟨by simp, le_rfl⟩)
  refine IsPlanar.mono ?_ (hclopen _ isPreconnected_connectedComponentIn
    (connectedComponentIn_subset _ _) ⟨e (0, 0),
      mem_connectedComponentIn (show 0 ≤ h (e (0, 0)) from hAB0 _ h00A), h00A⟩)
  -- the disc and what is left of the two spheres
  let δ : ℂ → N := fun w ↦ e (w, 0)
  have hdisc : ∀ w ∈ closedBall (0 : ℂ) 1, ((w, (0 : ℝ)) : ℂ × ℝ) ∈ slab σ := fun w hw ↦
    ⟨closedBall_subset_closedBall (by linarith) hw, by simp [hσ0.le]⟩
  have hδc : ContinuousOn δ (closedBall 0 1) :=
    e.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun w hw ↦ hsrc (hdisc w hw)
  have hδi : InjOn δ (closedBall 0 1) := fun w hw v hv h' ↦
    congrArg Prod.fst (e.injOn (hsrc (hdisc w hw)) (hsrc (hdisc v hv)) h')
  have hδA : MapsTo δ (closedBall 0 1) (middle cA) := fun w hw ↦
    (hAin _ (hdisc w hw)).2.2 ⟨mem_closedBall_zero_iff.1 hw, le_rfl, Or.inl rfl⟩
  have hδB : MapsTo δ (closedBall 0 1) (middle cB) := fun w hw ↦
    (hBin' _ (hdisc w hw)).2.2 ⟨mem_closedBall_zero_iff.1 hw, le_rfl, Or.inl rfl⟩
  have hABd : A ∩ B ⊆ δ '' closedBall 0 1 := fun x ⟨hxA, hxB⟩ ↦ by
    by_cases hx' : x ∈ e '' openSlab σ
    · obtain ⟨⟨w, t⟩, hp', rfl⟩ := hx'
      obtain ⟨hw, ht⟩ := (hAin _ (openSlab_subset σ hp')).1.1 hxA
      obtain ⟨-, ht'⟩ := (hBin' _ (openSlab_subset σ hp')).1.1 hxB
      obtain rfl : t = 0 := le_antisymm ht' ht
      exact ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩
    · exact absurd ((hBout x hx').1.1 hxB) (hmeet x ((hAout x hx').1.1 hxA))
  set Z := (middle cA ∪ middle cB) \ δ '' ball 0 1 with hZ
  have hZ0 : Z = (middle cA ∪ middle cB) ∩ {y | h y = 0} := by
    ext x
    refine ⟨fun ⟨hx, hxd⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hx0⟩ ↦ ⟨hx, ?_⟩⟩
    · by_cases hx' : x ∈ e '' openSlab σ
      · obtain ⟨⟨w, t⟩, hp', rfl⟩ := hx'
        have hps := openSlab_subset σ hp'
        obtain ⟨hw, hor⟩ : ‖w‖ ≤ 1 ∧ (t = 0 ∨ ‖w‖ = 1) := hx.elim
          (fun h' ↦ ⟨((hAin _ hps).2.1 h').1, ((hAin _ hps).2.1 h').2.2⟩)
          fun h' ↦ ⟨((hBin' _ hps).2.1 h').1, ((hBin' _ hps).2.1 h').2.2⟩
        refine (he.eq_zero_iff _ (hsrc hps)).2 (hor.elim (fun ht ↦ ?_) id)
        subst ht
        exact le_antisymm hw (not_lt.1 fun hlt ↦ hxd ⟨w, mem_ball_zero_iff.2 hlt, rfl⟩)
      · refine (hc.eq_zero_iff x fun h' ↦ hx' (hboxτ h')).1 ?_
        exact hx.elim (fun h' ↦ connectedComponentIn_subset {y | h₁ y = 0} _ ((hAout x hx').2.1 h'))
          fun h' ↦ connectedComponentIn_subset {y | h₁ y = 0} _ ((hBout x hx').2.1 h')
    · rintro ⟨w, hw, rfl⟩
      have hps := hdisc w (ball_subset_closedBall hw)
      exact (mem_ball_zero_iff.1 hw).ne ((he.eq_zero_iff _ (hsrc hps)).1 hx0)
  have h10 : h (δ 1) = 0 := (he.eq_zero_iff _ (hsrc (hdisc 1 (by simp)))).2 (by simp)
  obtain ⟨c, hcc, hmid, hsgn⟩ := hh.exists_collar h10
  have hZc : IsClosed Z := by
    rw [hZ0]
    exact (((isCompact_middle hcA.continuous).isClosed).union
      (isCompact_middle hcB.continuous).isClosed).inter
        (isClosed_eq hh.contMDiff.continuous continuous_const)
  have hZpre : IsPreconnected Z := by
    rw [hZ, union_sdiff_distrib]
    have h1 : δ 1 ∉ δ '' ball 0 1 := fun ⟨w, hw, hw1⟩ ↦ by
      rw [hδi (ball_subset_closedBall hw) (by simp) hw1] at hw
      simp at hw
    exact (isPreconnected_middle_diff hcA hδc hδi hδA).union (δ 1) ⟨hδA (by simp), h1⟩ ⟨hδB (by simp), h1⟩
      (isPreconnected_middle_diff hcB hδc hδi hδB)
  have hZnear : ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, h y = 0 → y ∈ Z := by
    intro x hx
    rw [hZ0] at hx ⊢
    have hin : ∀ y ∈ e '' openSlab σ, h y = 0 → y ∈ middle cA ∪ middle cB := by
      rintro _ ⟨p, hp', rfl⟩ h0
      have hps := openSlab_subset σ hp'
      have hw := (he.eq_zero_iff _ (hsrc hps)).1 h0
      rcases le_total 0 p.2 with ht | ht
      · exact Or.inl ((hAin p hps).2.2 ⟨hw.le, ht, Or.inr hw⟩)
      · exact Or.inr ((hBin' p hps).2.2 ⟨hw.le, ht, Or.inr hw⟩)
    by_cases hx' : x ∈ e '' openSlab σ
    · filter_upwards [hboxo.mem_nhds hx'] with y hy h0 using ⟨hin y hy h0, h0⟩
    have hxτ : x ∉ e '' slab τ := fun h' ↦ hx' (hboxτ h')
    rcases hx.1 with hxA | hxB
    · have hxS := (hAout x hx').2.1 hxA
      have hnear := hh₁.eventually_mem_zeros (connectedComponentIn_subset {y | h₁ y = 0} _ hxS)
      rw [← connectedComponentIn_eq hxS] at hnear
      filter_upwards [hslabc.isOpen_compl.mem_nhds hxτ, hnear] with y hy hy₁ h0
      refine ⟨?_, h0⟩
      by_cases hy' : y ∈ e '' openSlab σ
      · exact hin y hy' h0
      · exact Or.inl ((hAout y hy').2.2 (hy₁ ((hc.eq_zero_iff y hy).2 h0)))
    · have hxS := (hBout x hx').2.1 hxB
      have hnear := hh₁.eventually_mem_zeros (connectedComponentIn_subset {y | h₁ y = 0} _ hxS)
      rw [← connectedComponentIn_eq hxS] at hnear
      filter_upwards [hslabc.isOpen_compl.mem_nhds hxτ, hnear] with y hy hy₁ h0
      refine ⟨?_, h0⟩
      by_cases hy' : y ∈ e '' openSlab σ
      · exact hin y hy' h0
      · exact Or.inr ((hBout y hy').2.2 (hy₁ ((hc.eq_zero_iff y hy).2 h0)))
  have h1Z : δ 1 ∈ Z := hZ0.symm.subset ⟨Or.inl (hδA (by simp)), h10⟩
  have hmidZ : middle c = Z := by
    refine hmid.trans (Subset.antisymm (fun y hy ↦ by_contra fun hyn ↦ ?_)
      (hZpre.subset_connectedComponentIn h1Z fun x hx ↦ (hZ0.subset hx).2))
    obtain ⟨x, hxT, hxO, hxn⟩ := isPreconnected_connectedComponentIn
      (interior {z | h z = 0 → z ∈ Z}) Zᶜ isOpen_interior hZc.isOpen_compl
      (fun x _ ↦ (em (x ∈ Z)).imp (fun h' ↦ mem_interior_iff_mem_nhds.2 (hZnear x h')) id)
      ⟨δ 1, mem_connectedComponentIn h10, mem_interior_iff_mem_nhds.2 (hZnear _ h1Z)⟩
      ⟨y, hy, hyn⟩
    exact hxn ((interior_subset hxO : x ∈ {z | h z = 0 → z ∈ Z})
      (connectedComponentIn_subset {z | h z = 0} _ hxT))
  obtain ⟨v₁, hv₁⟩ := hmidZ.symm.subset h1Z
  have hcylτ : ball (0 : ℂ) 1 ×ˢ Ioo (-τ) τ ⊆ slab σ := fun p hp' ↦
    ⟨mem_closedBall_zero_iff.2
        (le_add_of_le_of_nonneg (mem_ball_zero_iff.1 hp'.1).le (hτ.le.trans hσ.le)),
      by constructor <;> linarith [hp'.2.1, hp'.2.2]⟩
  refine isPlanar_union_of_disc hcA hcB hcc hA hB hAp hBp hmA hmB hAc hBc hδc hδi hABd hδA hδB
    hmidZ (fun v s hs ↦ ?_) (fun v s hs hx ↦ ?_)
    (O := e '' (ball 0 1 ×ˢ Ioo (-τ) τ)) ?_ ?_ ?_
  · refine hclopen _ (isPreconnected_image_collar hcc.continuous (ordConnected_Iic (a := (0 : ℝ))))
      ?_ ⟨c (v₁, ⟨0, by simp⟩), ⟨(v₁, ⟨0, by simp⟩), ⟨mem_univ _, show (0 : ℝ) ≤ 0 from le_rfl⟩,
        rfl⟩, ?_⟩
      ⟨(v, s), ⟨mem_univ _, hs⟩, rfl⟩
    · rintro _ ⟨⟨w, r⟩, ⟨-, hr⟩, rfl⟩
      exact (hsgn w r).1.2 hr
    · rw [show c (v₁, ⟨0, by simp⟩) = δ 1 from hv₁]
      exact Or.inl (hmA (hδA (by simp)))
  · exact hs.not_ge ((hsgn v s).1.1 (hAB0 _ hx))
  · exact e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_Ioo) (hcylτ.trans hsrc)
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨(w, 0), ⟨hw, by simp [hτ]⟩, rfl⟩
  · rintro _ ⟨p, hp', rfl⟩
    have hw := (mem_ball_zero_iff.1 hp'.1).le
    rcases le_total 0 p.2 with ht | ht
    · exact Or.inl ((hAin p (hcylτ hp')).1.2 ⟨hw, ht⟩)
    · exact Or.inr ((hBin' p (hcylτ hp')).1.2 ⟨hw, ht⟩)

end KneserMilnor

end
