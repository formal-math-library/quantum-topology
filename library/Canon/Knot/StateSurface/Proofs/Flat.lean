/-
All-A state surfaces are flat away from their links.
-/
import Canon.Knot.StateSurface
import Canon.Knot.StateSurface.Proofs.Model.Boxes
import Canon.Lemmas.SkeinStructure.Sector.HalfPlaneJoin
import Canon.Lemmas.SkeinStructure.StateSurface.UpperRegion

/-!
# State surfaces are flat away from the link

An all-`A` state surface is compact and is a flat surface at each of its points off the link.
Inside a disc this is the given open embedding of the disc. Inside a band the band is a
coordinate plane of a chart over its box. At a point of a seam, where a band leaves a disc, disc
and band are two half planes with a common edge, which are joined to a plane.

## Main results

* `SkeinStructure.StateSurface.isCompact_allAStateSurface`.
* `SkeinStructure.StateSurface.exists_flatChart_allAStateSurface`: the charts.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Diagram Diagram.PlaneDiagram

namespace SkeinStructure.StateSurface

variable {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ → ℝ}

/-- The height of a lifted point. -/
theorem planeLift_height (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : lift q z 2 = z := by
  simp [lift]

/-- A point is the lift of its projection at its height. -/
theorem planeLift_vertProj_self (p : EuclideanSpace ℝ (Fin 3)) : lift (vertProj p) (p 2) = p := by
  ext k
  fin_cases k <;> simp [lift, vertProj]

/-- Inside the square the chart of a box is a local homeomorphism. -/
theorem exists_boxChart (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ square)
    (hdet : ∀ p ∈ square, 0 < planeDet (fderiv ℝ φ p (1, 0)) (fderiv ℝ φ p (0, 1))) :
    ∃ B : OpenPartialHomeomorph (ℝ × ℝ) (EuclideanSpace ℝ (Fin 2)),
      B.source = Ioo (-1) 1 ×ˢ Ioo (-1) 1 ∧ ⇑B = φ := by
  have hsub : Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ square :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict ((hinj.mono hsub).toPartialEquiv φ _)
    hφ.continuous.continuousOn ?_ (isOpen_Ioo.prod isOpen_Ioo), rfl, rfl⟩
  intro U hU
  show IsOpen ((fun p => φ (Subtype.val p)) '' U)
  rw [← image_image]
  exact isOpen_image_box hφ (fun p hp => (hdet p hp).ne') (Subtype.coe_image_subset _ U)
    ((isOpen_Ioo.prod isOpen_Ioo).isOpenMap_subtype_val U hU)

/-- A band meets a vertical line over an inner point of its box only at the points with the same
coordinates. -/
theorem eq_of_mem_band (hinj : InjOn φ square) {q : ℝ × ℝ} (hq : q ∈ square) {z : ℝ}
    (h : lift (φ q) z ∈ band φ a b) :
    ∃ u ∈ Icc (0 : ℝ) 1, q.1 - q.2 ∈ Icc (-1 : ℝ) 1 ∧
      q = ((1 - u) * (q.1 - q.2), -(u * (q.1 - q.2))) ∧
      z = (1 - u) * a (q.1 - q.2) + u * b (-(q.1 - q.2)) := by
  obtain ⟨s, hs, u, hu, he⟩ := h
  have he' := congrArg vertProj he
  rw [vertProj_lift, vertProj_lift] at he'
  have hq' := hinj hq (model_mem_square hs hu) he'
  have hs' : q.1 - q.2 = s := by rw [hq']; ring
  rw [hs']
  exact ⟨u, hu, hs, hq', by simpa [planeLift_height] using congrArg (fun p => p 2) he⟩

/-- A band is flat at the points off its two arcs and off the two corner segments. -/
theorem exists_band_chart (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ square)
    (hdet : ∀ p ∈ square, 0 < planeDet (fderiv ℝ φ p (1, 0)) (fderiv ℝ φ p (0, 1)))
    (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ s ∈ Ioo (-1 : ℝ) 1, 0 < a s ∧ b s < 0)
    {s u : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ),
      lift (φ ((1 - u) * s, -(u * s))) ((1 - u) * a s + u * b (-s)) ∈ e.source ∧
      ∀ p ∈ e.source, p ∈ band φ a b ↔ (e p).2 = 0 := by
  obtain ⟨B, hBs, hBf⟩ := exists_boxChart hφ hinj hdet
  have hpos : ∀ t ∈ Ioo (-1 : ℝ) 1, 0 < a t - b (-t) := fun t ht => by
    linarith [(hab t ht).1, (hab (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2]
  -- the coordinates `s`, `u` and the offset along the diagonal
  let su : EuclideanSpace ℝ (Fin 3) → ℝ := fun p =>
    (B.symm (vertProj p)).1 - (B.symm (vertProj p)).2
  let uu : EuclideanSpace ℝ (Fin 3) → ℝ := fun p =>
    (a (su p) - p 2) / (a (su p) - b (-(su p)))
  let tt : EuclideanSpace ℝ (Fin 3) → ℝ := fun p =>
    ((B.symm (vertProj p)).1 + (B.symm (vertProj p)).2 - (1 - 2 * uu p) * su p) / 2
  let q : ℂ × ℝ → ℝ × ℝ := fun w => ((1 - w.1.im) * w.1.re + w.2, -(w.1.im * w.1.re) + w.2)
  let T : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | vertProj p ∈ B.target ∧ su p ∈ Ioo (-1 : ℝ) 1 ∧ uu p ∈ Ioo (0 : ℝ) 1}
  let U : Set (ℂ × ℝ) :=
    {w | q w ∈ B.source ∧ w.1.re ∈ Ioo (-1 : ℝ) 1 ∧ w.1.im ∈ Ioo (0 : ℝ) 1}
  let inv : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun w =>
    lift (φ (q w)) ((1 - w.1.im) * a w.1.re + w.1.im * b (-w.1.re))
  have hq : ∀ w, (q w).1 - (q w).2 = w.1.re := fun w => by simp only [q]; ring
  have hinvsu : ∀ w ∈ U, su (inv w) = w.1.re ∧ uu (inv w) = w.1.im ∧ tt (inv w) = w.2 := by
    intro w hw
    have hB : B.symm (vertProj (inv w)) = q w := by
      rw [vertProj_lift, ← hBf, B.left_inv hw.1]
    have h1 : su (inv w) = w.1.re := by simp only [su, hB, hq]
    have h2 : uu (inv w) = w.1.im := by
      simp only [uu, h1, inv, planeLift_height]
      rw [div_eq_iff (hpos _ hw.2.1).ne']
      ring
    refine ⟨h1, h2, ?_⟩
    simp only [tt, hB, h1, h2, q]
    ring
  have hmapU : ∀ w ∈ U, inv w ∈ T := fun w hw => by
    refine ⟨by rw [vertProj_lift, ← hBf]; exact B.map_source hw.1, ?_, ?_⟩
    · rw [(hinvsu w hw).1]; exact hw.2.1
    · rw [(hinvsu w hw).2.1]; exact hw.2.2
  have hqf : ∀ p, q ((⟨su p, uu p⟩ : ℂ), tt p) = B.symm (vertProj p) := fun p => by
    ext <;> simp [q, su, tt] <;> ring
  have hTinv : ∀ p ∈ T, inv ((⟨su p, uu p⟩ : ℂ), tt p) = p := fun p hp => by
    simp only [inv, hqf, ← hBf, B.right_inv hp.1]
    refine Eq.trans ?_ (planeLift_vertProj_self p)
    congr 1
    simp only [uu]
    field_simp [(hpos _ hp.2.1).ne']
    ring
  have hcB : ContinuousOn (fun p => B.symm (vertProj p)) (vertProj ⁻¹' B.target) :=
    B.continuousOn_symm.comp continuous_vertProj.continuousOn fun _ h => h
  have hcsu : ContinuousOn su (vertProj ⁻¹' B.target) := hcB.fst.sub hcB.snd
  have hopen₁ : IsOpen (vertProj ⁻¹' B.target ∩ su ⁻¹' Ioo (-1 : ℝ) 1) :=
    hcsu.isOpen_inter_preimage (B.open_target.preimage continuous_vertProj) isOpen_Ioo
  have hcuu : ContinuousOn uu (vertProj ⁻¹' B.target ∩ su ⁻¹' Ioo (-1 : ℝ) 1) := by
    have h := hcsu.mono (inter_subset_left (t := su ⁻¹' Ioo (-1 : ℝ) 1))
    exact ((ha.comp_continuousOn h).sub (by fun_prop)).div
      ((ha.comp_continuousOn h).sub (hb.comp_continuousOn h.neg)) fun p hp => (hpos _ hp.2).ne'
  have hopenT : IsOpen T := by
    have := hcuu.isOpen_inter_preimage hopen₁ (isOpen_Ioo (a := (0 : ℝ)) (b := 1))
    convert this using 1
    ext p
    simp [T, and_assoc]
  have hqc : Continuous q := by fun_prop
  refine ⟨{
    toFun := fun p => ((⟨su p, uu p⟩ : ℂ), tt p)
    invFun := inv
    source := T
    target := U
    map_source' := fun p hp => ⟨by rw [hqf]; exact B.map_target hp.1, hp.2.1, hp.2.2⟩
    map_target' := hmapU
    left_inv' := hTinv
    right_inv' := fun w hw => by
      obtain ⟨h1, h2, h3⟩ := hinvsu w hw
      simp only [h1, h2, h3]
    open_source := hopenT
    open_target := ((B.open_source.preimage hqc).inter
      ((isOpen_Ioo.preimage (Complex.continuous_re.comp continuous_fst)).inter
        (isOpen_Ioo.preimage (Complex.continuous_im.comp continuous_fst))))
    continuousOn_toFun := by
      have hTsub : T ⊆ vertProj ⁻¹' B.target ∩ su ⁻¹' Ioo (-1 : ℝ) 1 := fun p hp => ⟨hp.1, hp.2.1⟩
      have h1 := hcsu.mono (hTsub.trans inter_subset_left)
      have h2 := hcuu.mono hTsub
      have h3 := hcB.mono (hTsub.trans inter_subset_left)
      refine ContinuousOn.prodMk ?_ (by fun_prop)
      exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (h1.prodMk h2)
    continuousOn_invFun := by
      exact (liftHomeo.continuous.comp ((hφ.continuous.comp hqc).prodMk
        (by fun_prop : Continuous fun w : ℂ × ℝ =>
          (1 - w.1.im) * a w.1.re + w.1.im * b (-w.1.re)))).continuousOn }, ?_, ?_⟩
  · have hw : ((⟨s, u⟩ : ℂ), (0 : ℝ)) ∈ U := by
      refine ⟨?_, hs, hu⟩
      rw [hBs]
      simp only [q, add_zero, mem_prod, mem_Ioo]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hs.1, hs.2, hu.1, hu.2]
    simpa [inv, q] using hmapU _ hw
  · intro p hp
    change p ∈ band φ a b ↔ tt p = 0
    obtain ⟨hpB, hps, hpu⟩ := hp
    have hsq : B.symm (vertProj p) ∈ square :=
      prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hBs ▸ B.map_target hpB)
    have hp' : lift (φ (B.symm (vertProj p))) (p 2) = p := by
      rw [← hBf, B.right_inv hpB, planeLift_vertProj_self]
    constructor
    · intro hband
      obtain ⟨u', -, -, hq', hz⟩ := eq_of_mem_band hinj hsq (hp'.symm ▸ hband)
      have hu' : uu p = u' := by
        simp only [uu]
        rw [div_eq_iff (hpos _ hps).ne', hz]
        simp only [su]
        ring
      simp only [tt, hu', su]
      rw [hq']
      ring
    · intro ht
      refine ⟨su p, Ioo_subset_Icc_self hps, uu p, Ioo_subset_Icc_self hpu, ?_⟩
      have := hTinv p ⟨hpB, hps, hpu⟩
      simp only [inv, ht, q, add_zero] at this
      exact this.symm

/-- Near a point of an open corner segment a band is a half plane whose edge is the segment. -/
theorem exists_band_halfPlane (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ square)
    (hdet : ∀ p ∈ square, 0 < planeDet (fderiv ℝ φ p (1, 0)) (fderiv ℝ φ p (0, 1)))
    (ha : Continuous a) (hb : Continuous b) {σ u : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (haσ : a σ = 0) (hbσ : b (-σ) = 0) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ Ψ : OpenPartialHomeomorph (ℂ × ℝ) (EuclideanSpace ℝ (Fin 3)),
      (0 : ℂ × ℝ) ∈ Ψ.source ∧
      (∀ y : ℝ, ((0 : ℂ), y) ∈ Ψ.source →
        Ψ (0, y) = lift (φ ((1 - (u + y)) * σ, -((u + y) * σ))) 0) ∧
      ∀ w ∈ Ψ.source, Ψ w ∈ band φ a b ↔ w.1.im = 0 ∧ 0 ≤ w.1.re := by
  obtain ⟨B, hBs, hBf⟩ := exists_boxChart hφ hinj hdet
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨δ, hδ, hδu⟩ : ∃ δ > 0, δ ≤ u ∧ δ ≤ 1 - u :=
    ⟨min u (1 - u), lt_min hu.1 (by linarith [hu.2]), min_le_left _ _, min_le_right _ _⟩
  let cl : ℝ → ℝ := fun t => max (-1) (min 1 t)
  let hh : ℝ → ℝ → ℝ := fun t v => (1 - v) * a (cl t) + v * b (-cl t)
  let q : ℂ × ℝ → ℝ × ℝ := fun w =>
    ((1 - (u + w.2)) * (σ * (1 - w.1.re)), -((u + w.2) * (σ * (1 - w.1.re))))
  let tf : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun w =>
    lift (φ (q w)) (hh (σ * (1 - w.1.re)) (u + w.2) + w.1.im)
  let su : EuclideanSpace ℝ (Fin 3) → ℝ := fun p =>
    (B.symm (vertProj p)).1 - (B.symm (vertProj p)).2
  let uu : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => -(B.symm (vertProj p)).2 / su p
  let S : Set (ℂ × ℝ) := {w | q w ∈ B.source ∧ w.1.re < 1 ∧ |w.2| < δ}
  let T : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | vertProj p ∈ B.target ∧ 0 < σ * su p ∧ |uu p - u| < δ}
  let inv : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ := fun p =>
    ((⟨1 - σ * su p, p 2 - hh (su p) (uu p)⟩ : ℂ), uu p - u)
  have hne : ∀ {p}, 0 < σ * su p → su p ≠ 0 := fun {p} h h0 => by simp [h0] at h
  have hB : ∀ w ∈ S, B.symm (vertProj (tf w)) = q w := fun w hw => by
    rw [vertProj_lift, ← hBf, B.left_inv hw.1]
  have hsu : ∀ w ∈ S, su (tf w) = σ * (1 - w.1.re) := fun w hw => by
    simp only [su, hB w hw, q]; ring
  have huu : ∀ w ∈ S, uu (tf w) = u + w.2 := fun w hw => by
    simp only [uu, hsu w hw, hB w hw, q]
    rw [neg_neg, mul_div_cancel_right₀]
    rcases hσ with rfl | rfl <;> intro h <;> linarith [hw.2.1]
  have hqf : ∀ p, 0 < σ * su p → q (inv p) = B.symm (vertProj p) := fun p hp => by
    have h1 : σ * (1 - (1 - σ * su p)) = su p := by linear_combination (su p) * hσσ
    simp only [q, inv, h1, add_sub_cancel]
    ext <;> simp [uu, div_mul_cancel₀ _ (hne hp), sub_mul, su]
  have hcB : ContinuousOn (fun p => B.symm (vertProj p)) (vertProj ⁻¹' B.target) :=
    B.continuousOn_symm.comp continuous_vertProj.continuousOn fun _ h => h
  have hcsu : ContinuousOn su (vertProj ⁻¹' B.target) := hcB.fst.sub hcB.snd
  have hopen₁ : IsOpen (vertProj ⁻¹' B.target ∩ (fun p => σ * su p) ⁻¹' Ioi 0) :=
    (continuousOn_const.mul hcsu).isOpen_inter_preimage
      (B.open_target.preimage continuous_vertProj) isOpen_Ioi
  have hcuu : ContinuousOn uu (vertProj ⁻¹' B.target ∩ (fun p => σ * su p) ⁻¹' Ioi 0) :=
    (hcB.snd.neg.mono inter_subset_left).div (hcsu.mono inter_subset_left) fun p hp => hne hp.2
  have hopenT : IsOpen T := by
    have := ((hcuu.sub (continuousOn_const (c := u))).abs).isOpen_inter_preimage hopen₁
      (isOpen_Iio (a := δ))
    convert this using 1
    ext p
    simp [T, and_assoc]
  have hqc : Continuous q := by fun_prop
  refine ⟨{
    toFun := tf
    invFun := inv
    source := S
    target := T
    map_source' := fun w hw => by
      refine ⟨by rw [vertProj_lift, ← hBf]; exact B.map_source hw.1, ?_, ?_⟩
      · rw [hsu w hw, ← mul_assoc, hσσ, one_mul]; linarith [hw.2.1]
      · rw [huu w hw, add_sub_cancel_left]; exact hw.2.2
    map_target' := fun p hp => by
      refine ⟨by rw [hqf p hp.2.1]; exact B.map_target hp.1, ?_, hp.2.2⟩
      simp only [inv]
      linarith [hp.2.1]
    left_inv' := fun w hw => by
      simp only [inv, hsu w hw, huu w hw, add_sub_cancel_left, tf, planeLift_height]
      refine Prod.ext (Complex.ext ?_ rfl) rfl
      simp only [← mul_assoc, hσσ]
      ring
    right_inv' := fun p hp => by
      simp only [tf, hqf p hp.2.1, ← hBf, B.right_inv hp.1]
      refine Eq.trans ?_ (planeLift_vertProj_self p)
      congr 1
      have h1 : σ * (1 - (1 - σ * su p)) = su p := by linear_combination (su p) * hσσ
      simp only [inv, h1, add_sub_cancel]
    open_source := by
      exact (B.open_source.preimage hqc).inter
        ((isOpen_Iio.preimage (Complex.continuous_re.comp continuous_fst)).inter
          (isOpen_Iio.preimage (continuous_abs.comp continuous_snd)))
    open_target := hopenT
    continuousOn_toFun := (liftHomeo.continuous.comp ((hφ.continuous.comp hqc).prodMk
      (by fun_prop : Continuous fun w : ℂ × ℝ =>
        hh (σ * (1 - w.1.re)) (u + w.2) + w.1.im))).continuousOn
    continuousOn_invFun := by
      have hsub : T ⊆ vertProj ⁻¹' B.target ∩ (fun p => σ * su p) ⁻¹' Ioi 0 := fun p hp =>
        ⟨hp.1, hp.2.1⟩
      have h1 := hcsu.mono (hsub.trans inter_subset_left)
      have h2 := hcuu.mono hsub
      have h3 : Continuous fun z : ℝ × ℝ => hh z.1 z.2 := by fun_prop
      refine ContinuousOn.prodMk ?_ (h2.sub continuousOn_const)
      exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        ((continuousOn_const.sub (continuousOn_const.mul h1)).prodMk
          ((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2).continuousOn.sub
            (h3.comp_continuousOn (h1.prodMk h2)))) }, ?_, ?_, ?_⟩
  · refine ⟨?_, by simp, by simpa using hδ⟩
    rw [hBs]
    simp only [q, Prod.fst_zero, Prod.snd_zero, Complex.zero_re, add_zero, sub_zero, mul_one,
      mem_prod, mem_Ioo]
    rcases hσ with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hu.1, hu.2]
  · intro y _
    change tf (0, y) = _
    have hcl : cl σ = σ := by rcases hσ with rfl | rfl <;> norm_num [cl]
    simp [tf, q, hh, hcl, haσ, hbσ]
  · intro w hw
    change tf w ∈ band φ a b ↔ _
    have hv : u + w.2 ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [(abs_lt.1 hw.2.2).1, (abs_lt.1 hw.2.2).2]
    constructor
    · intro h
      obtain ⟨u', -, hs', hq', hz⟩ :=
        eq_of_mem_band hinj (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hBs ▸ hw.1)) h
      have hd : (q w).1 - (q w).2 = σ * (1 - w.1.re) := by simp only [q]; ring
      rw [hd] at hs' hq' hz
      have hne' : σ * (1 - w.1.re) ≠ 0 := by
        rcases hσ with rfl | rfl <;> intro h <;> linarith [hw.2.1]
      obtain rfl : u' = u + w.2 := by
        have := congrArg Prod.snd hq'
        simp only [q, neg_inj] at this
        exact (mul_right_cancel₀ hne' this).symm
      have hcl : cl (σ * (1 - w.1.re)) = σ * (1 - w.1.re) := by
        simp only [cl, min_eq_right hs'.2, max_eq_right hs'.1]
      refine ⟨?_, ?_⟩
      · simp only [hh, hcl] at hz
        linarith
      · rcases hσ with rfl | rfl <;> linarith [hs'.1, hs'.2]
    · rintro ⟨him, hre⟩
      have hs : σ * (1 - w.1.re) ∈ Icc (-1 : ℝ) 1 := by
        rcases hσ with rfl | rfl <;> constructor <;> linarith [hw.2.1]
      refine ⟨_, hs, _, hv, ?_⟩
      simp only [tf, hh, cl, min_eq_right hs.2, max_eq_right hs.1, him, add_zero, q]

/-- Near a boundary point a tame disc is a half plane whose edge is a given arc of its rim. -/
theorem exists_disc_halfPlane {Δ : Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 3)}
    {e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3)} (he : Topology.IsOpenEmbedding e)
    (heΔ : ∀ z : Metric.closedBall (0 : ℂ) 1, e ((z : ℂ), 0) = Δ z)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : Continuous γ) {δ : ℝ} (hδ : 0 < δ)
    (hmem : ∀ y, |y| < δ → γ y ∈ Δ '' {z | ‖(z : ℂ)‖ = 1})
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : ContinuousOn g W) (hγW : ∀ y, |y| < δ → γ y ∈ W ∧ g (γ y) = y)
    (hWrim : ∀ p ∈ W, p ∈ Δ '' {z | ‖(z : ℂ)‖ = 1} → γ (g p) = p) :
    ∃ Φ : OpenPartialHomeomorph (ℂ × ℝ) (EuclideanSpace ℝ (Fin 3)),
      (0 : ℂ × ℝ) ∈ Φ.source ∧ (∀ y : ℝ, ((0 : ℂ), y) ∈ Φ.source → Φ (0, y) = γ y) ∧
      (∀ w ∈ Φ.source, Φ w ∈ range Δ ↔ w.1.im = 0 ∧ 0 ≤ w.1.re) ∧
      ∀ w ∈ Φ.source, 0 < w.1.re → Φ w ∉ Δ '' {z | ‖(z : ℂ)‖ = 1} := by
  let E := he.toOpenPartialHomeomorph
  have hEf : ∀ w, E w = e w := fun w => rfl
  have hEl : ∀ w, E.symm (e w) = w := fun w => E.left_inv (mem_univ w)
  have hEt : E.target = range e := image_univ
  let c : ℝ → ℂ := fun y => (E.symm (γ y)).1
  have hc : ∀ y, |y| < δ → e (c y, 0) = γ y ∧ ‖c y‖ = 1 := fun y hy => by
    obtain ⟨z, hz, hzy⟩ := hmem y hy
    simp only [c, ← hzy, ← heΔ, hEl]
    exact ⟨trivial, hz⟩
  let n : EuclideanSpace ℝ (Fin 3) → ℂ := fun p => (E.symm p).1 / (‖(E.symm p).1‖ : ℂ)
  let S : Set (ℂ × ℝ) := {w | w.1.re < 1 ∧ |w.2| < δ}
  let T : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | p ∈ range e ∧ (E.symm p).1 ≠ 0 ∧ e (n p, 0) ∈ W ∧ |g (e (n p, 0))| < δ}
  let tf : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun w => e (((1 - w.1.re : ℝ) : ℂ) * c w.2, w.1.im)
  let inv : EuclideanSpace ℝ (Fin 3) → ℂ × ℝ := fun p =>
    ((⟨1 - ‖(E.symm p).1‖, (E.symm p).2⟩ : ℂ), g (e (n p, 0)))
  have hnorm : ∀ w ∈ S, ‖((1 - w.1.re : ℝ) : ℂ) * c w.2‖ = 1 - w.1.re := fun w hw => by
    rw [norm_mul, (hc _ hw.2).2, Complex.norm_real, mul_one,
      Real.norm_of_nonneg (by linarith [hw.1])]
  have hn : ∀ w ∈ S, n (tf w) = c w.2 := fun w hw => by
    have h0 : ((1 - w.1.re : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (by linarith [hw.1])
    simp only [n, tf, hEl, hnorm w hw]
    rw [mul_div_cancel_left₀ _ h0]
  have hsymm : ContinuousOn E.symm (range e) := hEt ▸ E.continuousOn_symm
  have hopen₁ : IsOpen (range e ∩ (fun p => (E.symm p).1) ⁻¹' {0}ᶜ) :=
    hsymm.fst.isOpen_inter_preimage he.isOpen_range isOpen_compl_singleton
  have hnc : ContinuousOn (fun p => e (n p, 0))
      (range e ∩ (fun p => (E.symm p).1) ⁻¹' {0}ᶜ) := by
    refine he.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ continuousOn_const)
    have h := hsymm.fst.mono (inter_subset_left (t := (fun p => (E.symm p).1) ⁻¹' {0}ᶜ))
    exact h.div (Complex.continuous_ofReal.comp_continuousOn h.norm)
      fun p hp => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hp.2)
  have hopen₂ : IsOpen (range e ∩ (fun p => (E.symm p).1) ⁻¹' {0}ᶜ ∩
      (fun p => e (n p, 0)) ⁻¹' W) := hnc.isOpen_inter_preimage hopen₁ hW
  have hgn : ContinuousOn (fun p => g (e (n p, 0))) (range e ∩
      (fun p => (E.symm p).1) ⁻¹' {0}ᶜ ∩ (fun p => e (n p, 0)) ⁻¹' W) :=
    hg.comp (hnc.mono inter_subset_left) fun p hp => hp.2
  have hopenT : IsOpen T := by
    have := hgn.abs.isOpen_inter_preimage hopen₂ (isOpen_Iio (a := δ))
    convert this using 1
    ext p
    simp only [T, mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff, mem_Iio,
      mem_ofPred_eq, and_assoc, ne_eq]
  have hrim : ∀ p ∈ T, e (n p, 0) ∈ Δ '' {z | ‖(z : ℂ)‖ = 1} := fun p hp => by
    have h1 : ‖n p‖ = 1 := by simp [n, hp.2.1]
    exact ⟨⟨n p, by simp [h1]⟩, h1, (heΔ _).symm⟩
  refine ⟨{
    toFun := tf
    invFun := inv
    source := S
    target := T
    map_source' := fun w hw => by
      refine ⟨mem_range_self _, ?_, ?_, ?_⟩
      · simp only [tf, hEl]
        refine norm_ne_zero_iff.1 ?_
        rw [hnorm w hw]
        linarith [hw.1]
      · rw [hn w hw, (hc _ hw.2).1]; exact (hγW _ hw.2).1
      · rw [hn w hw, (hc _ hw.2).1, (hγW _ hw.2).2]; exact hw.2
    map_target' := fun p hp => by
      refine ⟨?_, hp.2.2.2⟩
      simp only [inv]
      linarith [norm_pos_iff.2 hp.2.1]
    left_inv' := fun w hw => by
      simp only [inv, hn w hw, (hc _ hw.2).1, (hγW _ hw.2).2]
      simp only [tf, hEl, hnorm w hw]
      exact Prod.ext (Complex.ext (by simp) rfl) rfl
    right_inv' := fun p hp => by
      have h : c (g (e (n p, 0))) = n p := by
        simp only [c, hWrim _ hp.2.2.1 (hrim p hp), hEl]
      obtain ⟨⟨z, t⟩, rfl⟩ := hp.1
      simp only [tf, inv, h]
      congr 1
      simp only [n, hEl, sub_sub_cancel]
      exact Prod.ext (mul_div_cancel₀ _ (by simpa [hEl] using hp.2.1)) rfl
    open_source := (isOpen_Iio.preimage (Complex.continuous_re.comp continuous_fst)).inter
      (isOpen_Iio.preimage (continuous_abs.comp continuous_snd))
    open_target := hopenT
    continuousOn_toFun := by
      have h1 : ContinuousOn c {y | |y| < δ} :=
        (hsymm.comp hγ.continuousOn fun y hy =>
          ⟨_, (hc y hy).1⟩).fst
      have h2 : ContinuousOn (fun w : ℂ × ℝ => c w.2) S :=
        h1.comp continuousOn_snd fun w hw => hw.2
      exact he.continuous.comp_continuousOn
        ((((by fun_prop : Continuous fun w : ℂ × ℝ => ((1 - w.1.re : ℝ) : ℂ)).continuousOn).mul
          h2).prodMk (Complex.continuous_im.comp continuous_fst).continuousOn)
    continuousOn_invFun := by
      have hsub : T ⊆ range e ∩ (fun p => (E.symm p).1) ⁻¹' {0}ᶜ ∩
          (fun p => e (n p, 0)) ⁻¹' W := fun p hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2.1⟩
      have h1 := hsymm.mono (hsub.trans (inter_subset_left.trans inter_subset_left))
      exact (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        ((continuousOn_const.sub h1.fst.norm).prodMk h1.snd)).prodMk (hgn.mono hsub) },
    ⟨by simp, by simpa using hδ⟩, ?_, ?_, ?_⟩
  · intro y hy
    have hy' : |y| < δ := hy.2
    simpa [tf] using (hc y hy').1
  · intro w hw
    change tf w ∈ range Δ ↔ _
    constructor
    · rintro ⟨z, hz⟩
      rw [← heΔ] at hz
      obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ he.injective hz
      refine ⟨h2.symm, ?_⟩
      have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
      rw [h1, hnorm w hw] at hz1
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨⟨((1 - w.1.re : ℝ) : ℂ) * c w.2, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, hnorm w hw]; linarith
      · rw [← heΔ]; simp [tf, h1]
  · intro w hw hre
    rintro ⟨z, hz, hzw⟩
    rw [← heΔ] at hzw
    have h1 : (z : ℂ) = _ := (Prod.mk.injEq .. ▸ he.injective hzw).1
    have : ‖(z : ℂ)‖ = 1 - w.1.re := by rw [h1]; exact hnorm w hw
    linarith [show ‖(z : ℂ)‖ = 1 from hz]

variable {n : ℕ} {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- An all-`A` state surface is compact. -/
theorem isCompact_allAStateSurface (h : D.IsAllAStateSurface L F) : IsCompact F := by
  obtain ⟨-, φ, a, b, hbox, -, -, m, Δ, hemb, -, -, -, -, -, rfl⟩ := h
  exact (isCompact_iUnion fun j => isCompact_range (hemb j).continuous).union
    (isCompact_iUnion fun x => isCompact_stateBand (hbox x).2.1.continuous (hbox x).2.2.2.2.1
      (hbox x).2.2.2.2.2.1)

/-- Two half planes with a common edge and no other common points form a plane. -/
theorem exists_flatChart_of_halfPlanes
    {Φ Ψ : OpenPartialHomeomorph (ℂ × ℝ) (EuclideanSpace ℝ (Fin 3))}
    (hΦ : (0 : ℂ × ℝ) ∈ Φ.source) (hΨ : (0 : ℂ × ℝ) ∈ Ψ.source) (h0 : Φ 0 = Ψ 0)
    (haxis : ∀ y : ℝ, ((0 : ℂ), y) ∈ Φ.source → ((0 : ℂ), y) ∈ Ψ.source → Φ (0, y) = Ψ (0, y))
    {P Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : ∀ w ∈ Φ.source, Φ w ∈ P ↔ w.1.im = 0 ∧ 0 ≤ w.1.re)
    (hQ : ∀ w ∈ Ψ.source, Ψ w ∈ Q ↔ w.1.im = 0 ∧ 0 ≤ w.1.re)
    (hPQ : ∀ w ∈ Φ.source, 0 < w.1.re → Φ w ∈ P → Φ w ∉ Q) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ),
      Φ 0 ∈ e.source ∧ ∀ p ∈ e.source, p ∈ P ∪ Q ↔ (e p).2 = 0 := by
  have hc : Continuous fun y : ℝ => ((0 : ℂ), y) := by fun_prop
  let S₀ : Set ℝ := (fun y => ((0 : ℂ), y)) ⁻¹' Ψ.source
  -- the transition, on the part of its domain whose axis is fixed
  let O : Set (ℂ × ℝ) := {w | w.2 ∈ S₀}
  let G₀ := (Φ.trans Ψ.symm).restr (O)
  have hO : IsOpen O := (Ψ.open_source.preimage hc).preimage continuous_snd
  have hGs : G₀.source = (Φ.trans Ψ.symm).source ∩ O := by
    rw [OpenPartialHomeomorph.restr_source, hO.interior_eq]
  have hG0 : (0 : ℂ × ℝ) ∈ G₀.source := by
    rw [hGs]
    refine ⟨⟨hΦ, ?_⟩, hΨ⟩
    show Φ 0 ∈ Ψ.target
    rw [h0]
    exact Ψ.map_source hΨ
  have hGfix : ∀ y : ℝ, ((0 : ℂ), y) ∈ G₀.source → G₀ (0, y) = (0, y) := fun y hy => by
    rw [hGs] at hy
    show Ψ.symm (Φ (0, y)) = _
    rw [haxis y hy.1.1 hy.2, Ψ.left_inv hy.2]
  have hd : ∀ᶠ p in 𝓝 (0 : ℂ × ℝ),
      p.1.im = 0 → 0 < p.1.re → ¬((G₀ p).1.im = 0 ∧ 0 ≤ (G₀ p).1.re) := by
    filter_upwards [G₀.open_source.mem_nhds hG0] with p hp him hre hH
    rw [hGs] at hp
    refine hPQ p hp.1.1 hre ((hP p hp.1.1).2 ⟨him, hre.le⟩) ?_
    have h := (hQ (Ψ.symm (Φ p)) (Ψ.map_target hp.1.2)).2 hH
    have e : Ψ (Ψ.symm (Φ p)) = Φ p := Ψ.right_inv hp.1.2
    rwa [e] at h
  obtain ⟨d, hd0, Om, hOs, hOt, hax, hoff⟩ := exists_halfPlaneJoin G₀ hG0 hGfix hd
  have hsub : Om.target ⊆ Φ.source := fun w hw => by
    have := hOt hw
    rw [hGs] at this
    exact this.1.1
  have hsrc : (Om.trans Φ).source = Om.source := inter_eq_left.2 fun w hw =>
    hsub (Om.map_source hw)
  let σh : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun w => ((⟨w.1.re, w.2⟩ : ℂ), w.1.im)
      invFun := fun w => ((⟨w.1.re, w.2⟩ : ℂ), w.1.im)
      left_inv := fun w => rfl
      right_inv := fun w => rfl
      continuous_toFun := (Complex.equivRealProdCLM.symm.continuous.comp
        ((Complex.continuous_re.comp continuous_fst).prodMk continuous_snd)).prodMk
        (Complex.continuous_im.comp continuous_fst)
      continuous_invFun := (Complex.equivRealProdCLM.symm.continuous.comp
        ((Complex.continuous_re.comp continuous_fst).prodMk continuous_snd)).prodMk
        (Complex.continuous_im.comp continuous_fst) }
  refine ⟨(Om.trans Φ).symm.transHomeomorph σh, ?_, fun p hp => ?_⟩
  · have h1 : (0 : ℂ × ℝ) ∈ (Om.trans Φ).source := by rw [hsrc, hOs]; simpa using hd0
    have h2 : Om 0 = 0 := by
      have := (hax 0 0 le_rfl hd0 (by simpa using hd0)).1
      simpa [Prod.mk_zero_zero] using this
    simpa [h2] using (Om.trans Φ).map_source h1
  · change p ∈ (Om.trans Φ).target at hp
    show p ∈ P ∪ Q ↔ ((Om.trans Φ).symm p).1.im = 0
    set w := (Om.trans Φ).symm p with hw'
    have hw : w ∈ Om.source := hsrc ▸ (Om.trans Φ).map_target hp
    have hp' : Φ (Om w) = p := (Om.trans Φ).right_inv hp
    have hG := hOt (Om.map_source hw)
    rw [hGs] at hG
    have hq : p ∈ Q ↔ ((G₀ (Om w)).1.im = 0 ∧ 0 ≤ (G₀ (Om w)).1.re) := by
      have h := hQ (Ψ.symm (Φ (Om w))) (Ψ.map_target hG.1.2)
      have e : Ψ (Ψ.symm (Φ (Om w))) = p := (Ψ.right_inv hG.1.2).trans hp'
      rw [e] at h
      exact h
    rw [mem_union, hq, ← hp', hP _ hG.1.1]
    rw [hOs] at hw
    constructor
    · intro h
      by_contra him
      exact h.elim (hoff w hw.1 hw.2 him).1 (hoff w hw.1 hw.2 him).2
    · intro him
      have hre : w.1 = ((w.1.re : ℝ) : ℂ) := Complex.ext rfl (by simp [him])
      have hn : |w.1.re| < d := lt_of_le_of_lt (Complex.abs_re_le_norm _) hw.1
      rcases le_total 0 w.1.re with h | h
      · refine Or.inl ?_
        rw [show w = ((w.1.re : ℂ), w.2) from Prod.ext hre rfl,
          (hax _ _ h (abs_lt.1 hn).2 hw.2).1]
        simp [h]
      · refine Or.inr ?_
        have := (hax (-w.1.re) w.2 (by linarith) (by linarith [(abs_lt.1 hn).1]) hw.2).2
        rw [Complex.ofReal_neg, neg_neg, ← Complex.ofReal_neg] at this
        rw [show w = ((w.1.re : ℂ), w.2) from Prod.ext hre rfl, this]
        simp [h]

/-- **A state surface is flat away from its link.** -/
theorem exists_flatChart_allAStateSurface (h : D.IsAllAStateSurface L F)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ F) (hxL : x ∉ L.carrier) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (ℂ × ℝ),
      x ∈ e.source ∧ ∀ q ∈ e.source, q ∈ F ↔ (e q).2 = 0 := by
  classical
  obtain ⟨hproj, φ, a, b, hbox, hdisj, hflat, m, Δ, hemb, hthick, hΔ, hpl, hrim, hband, rfl⟩ := h
  have : Finite D.crossings := (finite_crossings D).to_subtype
  have hcb : ∀ k, IsClosed (band (φ k) (a k) (b k)) := fun k =>
    (isCompact_stateBand (hbox k).2.1.continuous (hbox k).2.2.2.2.1
      (hbox k).2.2.2.2.2.1).isClosed
  have hcd : ∀ j, IsClosed (range (Δ j)) := fun j =>
    (isCompact_range (hemb j).continuous).isClosed
  have hover : ∀ {k p}, p ∈ band (φ k) (a k) (b k) → vertProj p ∈ φ k '' square :=
    fun {k p} ⟨s, hs, u, hu, hp⟩ =>
      ⟨_, model_mem_square hs hu, by rw [hp, vertProj_lift]⟩
  have hbox_ne : ∀ {i k p}, p ∈ φ i '' square → p ∈ φ k '' square → i = k :=
    fun {i k p} hi hk => by
      by_contra hne
      exact disjoint_left.1 (hdisj hne) hi hk
  -- the ends of the segments of a band are on the link
  have harc : ∀ k, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ u : ℝ, u = 0 ∨ u = 1 →
      lift (φ k ((1 - u) * s, -(u * s))) ((1 - u) * a k s + u * b k (-s)) ∈ L.carrier := by
    intro k s hs u hu
    suffices h : _ ∈ L.carrier ∩ vertProj ⁻¹' (φ k '' square) from h.1
    rw [(hbox k).2.2.2.2.2.2.2.2.2.2.2]
    rcases hu with rfl | rfl
    · exact Or.inl ⟨s, hs, by simp⟩
    · exact Or.inr ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp⟩
  have hend : ∀ k, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → a k σ = 0 ∧ b k (-σ) = 0 := fun k σ hσ => by
    obtain ⟨-, -, -, -, -, -, ha₁, ha₂, hb₁, hb₂, -, -⟩ := hbox k
    rcases hσ with rfl | rfl <;> norm_num [ha₁, ha₂, hb₁, hb₂]
  -- the rims of the discs away from the link
  have hrim' : ∀ {j p}, p ∈ Δ j '' {z | ‖(z : ℂ)‖ = 1} → p ∉ L.carrier →
      ∃ k, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ u ∈ Ioo (0 : ℝ) 1,
        p = lift (φ k ((1 - u) * σ, -(u * σ))) 0 := by
    intro j p hp hpL
    obtain ⟨q, hq, hqp⟩ := hrim.le (mem_iUnion.2 ⟨j, hp⟩)
    subst hqp
    rcases hq with ⟨hq, hout⟩ | hq
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      refine absurd ?_ hpL
      have hLm : L i t ∈ L.carrier := mem_iUnion.2 ⟨i, mem_range_self t⟩
      have h0 := hflat _ hLm fun k hk => hout (mem_iUnion.2 ⟨k, (hproj.1 i t).symm ▸ hk⟩)
      show lift (D i t) 0 ∈ L.carrier
      rw [hproj.1 i t, ← h0, planeLift_vertProj_self]
      exact hLm
    · obtain ⟨k, _, ⟨σ, u, hσ, hu, rfl⟩, rfl⟩ := mem_iUnion.1 hq
      have hz : (1 - u) * a k σ + u * b k (-σ) = 0 := by simp [hend k σ hσ]
      have hσI : σ ∈ Icc (-1 : ℝ) 1 := by rcases hσ with rfl | rfl <;> norm_num
      refine ⟨k, σ, hσ, u, ⟨hu.1.lt_of_ne fun h => hpL ?_, hu.2.lt_of_ne fun h => hpL ?_⟩, rfl⟩
      · have := harc k σ hσI u (Or.inl h.symm); rwa [hz] at this
      · have := harc k σ hσI u (Or.inr h); rwa [hz] at this
  have hcorner : ∀ k, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ v ∈ Icc (0 : ℝ) 1,
      lift (φ k ((1 - v) * σ, -(v * σ))) 0 ∈ ⋃ j, Δ j '' {z | ‖(z : ℂ)‖ = 1} := by
    intro k σ hσ v hv
    rw [hrim]
    refine ⟨φ k ((1 - v) * σ, -(v * σ)), Or.inr (mem_iUnion.2 ⟨k, ?_⟩), rfl⟩
    exact mem_image_of_mem (φ k) ⟨σ, v, hσ, hv, rfl⟩
  by_cases hxd : ∃ j, x ∈ range (Δ j)
  · obtain ⟨j, z, rfl⟩ := hxd
    rcases (hpl j z).1.lt_or_eq with hneg | hzero
    · -- inside a disc
      obtain ⟨e, he, heΔ⟩ := hthick j
      let K := (⋃ i, ⋃ _ : i ≠ j, range (Δ i)) ∪ ⋃ k, band (φ k) (a k) (b k)
      have hK : IsClosed K := (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite
        fun _ => hcd i).union (isClosed_iUnion_of_finite hcb)
      have hxK : Δ j z ∉ K := by
        rintro (h | h)
        · simp only [mem_iUnion] at h
          obtain ⟨i, hi, hz'⟩ := h
          exact disjoint_left.1 (hΔ hi) hz' (mem_range_self z)
        · obtain ⟨k, hk⟩ := mem_iUnion.1 h
          obtain ⟨q, -, hq⟩ := hband j k ⟨mem_range_self z, hk⟩
          rw [← hq, planeLift_height] at hneg
          exact lt_irrefl _ hneg
      let N := e '' (Metric.ball (0 : ℂ) 1 ×ˢ univ) ∩ Kᶜ
      have hN : IsOpen N :=
        (he.isOpenMap _ (Metric.isOpen_ball.prod isOpen_univ)).inter hK.isOpen_compl
      refine ⟨he.toOpenPartialHomeomorph.symm.restrOpen N hN, ⟨?_, ?_, hxK⟩, ?_⟩
      · show Δ j z ∈ e '' univ
        exact ⟨((z : ℂ), 0), mem_univ _, heΔ z⟩
      · refine ⟨((z : ℂ), 0), ⟨mem_ball_zero_iff.2 ?_, mem_univ _⟩, heΔ z⟩
        exact (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h => hneg.ne ((hpl j z).2.2 h)
      · rintro q ⟨-, ⟨⟨w, t⟩, ⟨hw, -⟩, rfl⟩, hqK⟩
        show e (w, t) ∈ _ ↔ (he.toOpenPartialHomeomorph.symm (e (w, t))).2 = 0
        rw [show he.toOpenPartialHomeomorph.symm (e (w, t)) = (w, t) from
          he.toOpenPartialHomeomorph.left_inv (mem_univ _)]
        constructor
        · rintro (h | h)
          · obtain ⟨i, z', hz'⟩ := mem_iUnion.1 h
            by_cases hi : i = j
            · subst hi
              rw [← heΔ] at hz'
              exact (congrArg Prod.snd (he.injective hz')).symm
            · exact (hqK (Or.inl (mem_iUnion₂.2 ⟨i, hi, z', hz'⟩))).elim
          · exact absurd (Or.inr h) hqK
        · rintro (rfl : t = 0)
          exact Or.inl (mem_iUnion.2 ⟨j, ⟨w, mem_closedBall_zero_iff.2
            (mem_ball_zero_iff.1 hw).le⟩, (heΔ _).symm⟩)
    · -- on a seam
      obtain ⟨k, σ, hσ, u, hu, hxeq⟩ := hrim' ⟨z, (hpl j z).2.1 hzero, rfl⟩ hxL
      obtain ⟨e, he, heΔ⟩ := hthick j
      obtain ⟨B, hBs, hBf⟩ := exists_boxChart (hbox k).2.1 (hbox k).2.2.1 (hbox k).2.2.2.1
      obtain ⟨hφ₀, hφ, hinj, hdet, ha, hb, -⟩ := hbox k
      let K := (⋃ i, ⋃ _ : i ≠ j, range (Δ i)) ∪ ⋃ i, ⋃ _ : i ≠ k, band (φ i) (a i) (b i)
      have hK : IsClosed K := (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite
        fun _ => hcd i).union (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite
          fun _ => hcb i)
      have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hσI : σ ∈ Icc (-1 : ℝ) 1 := by rcases hσ with rfl | rfl <;> norm_num
      let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun y =>
        lift (φ k ((1 - (u + y)) * σ, -((u + y) * σ))) 0
      have hγ : Continuous γ := liftHomeo.continuous.comp ((hφ.continuous.comp
        (by fun_prop : Continuous fun y : ℝ => ((1 - (u + y)) * σ, -((u + y) * σ)))).prodMk
          (continuous_const (y := (0 : ℝ))))
      have hγ0 : γ 0 = Δ j z := by simp [γ, hxeq]
      let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun p => -σ * (B.symm (vertProj p)).2 - u
      let W : Set (EuclideanSpace ℝ (Fin 3)) := Kᶜ ∩ (vertProj ⁻¹' B.target ∩
        (fun p => σ * ((B.symm (vertProj p)).1 - (B.symm (vertProj p)).2)) ⁻¹' Ioi 0)
      have hcB : ContinuousOn (fun p => B.symm (vertProj p)) (vertProj ⁻¹' B.target) :=
        B.continuousOn_symm.comp continuous_vertProj.continuousOn fun _ h => h
      have hW : IsOpen W := hK.isOpen_compl.inter
        ((continuousOn_const.mul (hcB.fst.sub hcB.snd)).isOpen_inter_preimage
          (B.open_target.preimage continuous_vertProj) isOpen_Ioi)
      have hg : ContinuousOn g W :=
        ((continuousOn_const.mul hcB.snd).sub continuousOn_const).mono fun p hp => hp.2.1
      have hsrc : ∀ v ∈ Ioo (0 : ℝ) 1, ((1 - v) * σ, -(v * σ)) ∈ B.source := fun v hv => by
        rw [hBs]
        rcases hσ with rfl | rfl <;>
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hv.1, hv.2]
      have hBγ : ∀ v ∈ Ioo (0 : ℝ) 1,
          vertProj (lift (φ k ((1 - v) * σ, -(v * σ))) 0) ∈ B.target ∧
          B.symm (vertProj (lift (φ k ((1 - v) * σ, -(v * σ))) 0)) =
            ((1 - v) * σ, -(v * σ)) := fun v hv => by
        rw [vertProj_lift, ← hBf]
        exact ⟨B.map_source (hsrc v hv), B.left_inv (hsrc v hv)⟩
      have hx0 : Δ j z ∈ W := by
        refine ⟨?_, ?_, ?_⟩
        · rintro (h | h)
          · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h
            exact disjoint_left.1 (hΔ hi) h (mem_range_self z)
          · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h
            refine hi (hbox_ne (hover h) ?_)
            rw [hxeq, vertProj_lift]
            exact mem_image_of_mem _ (model_mem_square hσI ⟨hu.1.le, hu.2.le⟩)
        · rw [hxeq]
          exact (hBγ u hu).1
        · show 0 < σ * _
          rw [hxeq, (hBγ u hu).2]
          linarith [show σ * ((1 - u) * σ - -(u * σ)) = 1 by linear_combination hσσ]
      obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ y, |y| < δ → γ y ∈ W ∧ u + y ∈ Ioo (0 : ℝ) 1 := by
        have hmem : γ ⁻¹' W ∩ (fun y => u + y) ⁻¹' Ioo (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
          ((hW.preimage hγ).inter (isOpen_Ioo.preimage (continuous_const_add u))).mem_nhds
            ⟨by rw [mem_preimage, hγ0]; exact hx0, by simpa using hu⟩
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hmem
        exact ⟨δ, hδ, fun y hy => hsub (by simpa using hy)⟩
      have hmem : ∀ y, |y| < δ → γ y ∈ Δ j '' {z | ‖(z : ℂ)‖ = 1} := fun y hy => by
        obtain ⟨hyW, hv⟩ := hball y hy
        obtain ⟨i, z', hz', hz''⟩ := mem_iUnion.1 (hcorner k σ hσ _ ⟨hv.1.le, hv.2.le⟩)
        by_cases hi : i = j
        · subst hi
          exact ⟨z', hz', hz''⟩
        · exact (hyW.1 (Or.inl (mem_iUnion₂.2 ⟨i, hi, z', hz''⟩))).elim
      have hγW : ∀ y, |y| < δ → γ y ∈ W ∧ g (γ y) = y := fun y hy => by
        obtain ⟨hyW, hv⟩ := hball y hy
        refine ⟨hyW, ?_⟩
        simp only [g, γ, (hBγ _ hv).2]
        linear_combination (u + y) * hσσ
      have hWrim : ∀ p ∈ W, p ∈ Δ j '' {z | ‖(z : ℂ)‖ = 1} → γ (g p) = p := by
        intro p hp hpr
        obtain ⟨-, hpB, hps⟩ := hp
        have hsq : B.symm (vertProj p) ∈ square :=
          prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self (hBs ▸ B.map_target hpB)
        have hpk : vertProj p ∈ φ k '' square := ⟨_, hsq, by rw [← hBf, B.right_inv hpB]⟩
        obtain ⟨q, hq, hqp⟩ := hrim.le (mem_iUnion.2 ⟨j, hpr⟩)
        subst hqp
        simp only [mem_preimage, vertProj_lift] at hpk hpB hsq
        rcases hq with ⟨-, hout⟩ | hq
        · exact absurd (mem_iUnion.2 ⟨k, hpk⟩) hout
        · obtain ⟨i, _, ⟨σ', u', hσ', hu', rfl⟩, rfl⟩ := mem_iUnion.1 hq
          have hσ'I : σ' ∈ Icc (-1 : ℝ) 1 := by rcases hσ' with rfl | rfl <;> norm_num
          obtain rfl : i = k :=
            hbox_ne (mem_image_of_mem _ (model_mem_square hσ'I hu')) hpk
          have hq' : B.symm (vertProj (lift (φ i ((1 - u') * σ', -(u' * σ'))) 0)) =
              ((1 - u') * σ', -(u' * σ')) := by
            rw [vertProj_lift]
            exact hinj hsq (model_mem_square hσ'I hu')
              (by simp only [← hBf] at hpB ⊢; exact B.right_inv hpB)
          have hσeq : σ' = σ := by
            simp only [mem_preimage, mem_Ioi, hq'] at hps
            rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> first | rfl | linarith
          subst hσeq
          have hgp : u + g (lift (φ i ((1 - u') * σ', -(u' * σ'))) 0) = u' := by
            simp only [g, hq']
            linear_combination u' * hσσ
          simp only [γ, hgp]
      obtain ⟨Φ, hΦ0, hΦax, hΦP, hΦrim⟩ :=
        exists_disc_halfPlane he heΔ hγ hδ hmem hW hg hγW hWrim
      obtain ⟨Ψ, hΨ0, hΨax, hΨQ⟩ :=
        exists_band_halfPlane hφ hinj hdet ha hb hσ (hend k σ hσ).1 (hend k σ hσ).2 hu
      have hPQ : ∀ w ∈ Φ.source, 0 < w.1.re → Φ w ∈ range (Δ j) →
          Φ w ∉ band (φ k) (a k) (b k) := fun w hw hre hin hin' => by
        obtain ⟨z', hz'⟩ := hin
        obtain ⟨q, -, hq⟩ := hband j k ⟨⟨z', hz'⟩, hin'⟩
        refine hΦrim w hw hre ⟨z', (hpl j z').2.1 ?_, hz'⟩
        rw [hz', ← hq, planeLift_height]
      have h00 : Φ 0 = Δ j z := (hΦax 0 hΦ0).trans hγ0
      obtain ⟨c, hcx, hc⟩ := exists_flatChart_of_halfPlanes hΦ0 hΨ0
        ((hΦax 0 hΦ0).trans (hΨax 0 hΨ0).symm)
        (fun y hy hy' => (hΦax y hy).trans (hΨax y hy').symm) hΦP hΨQ hPQ
      refine ⟨c.restrOpen Kᶜ hK.isOpen_compl, ⟨h00 ▸ hcx, hx0.1⟩, fun q hq => ?_⟩
      refine Iff.trans ?_ (hc q hq.1)
      constructor
      · rintro (h | h)
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h
          by_cases hij : i = j
          · exact Or.inl (hij ▸ hi)
          · exact absurd (Or.inl (mem_iUnion₂.2 ⟨i, hij, hi⟩)) hq.2
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h
          by_cases hik : i = k
          · exact Or.inr (hik ▸ hi)
          · exact absurd (Or.inr (mem_iUnion₂.2 ⟨i, hik, hi⟩)) hq.2
      · rintro (h | h)
        · exact Or.inl (mem_iUnion.2 ⟨j, h⟩)
        · exact Or.inr (mem_iUnion.2 ⟨k, h⟩)
  · -- inside a band
    obtain ⟨k, hk⟩ : ∃ k, x ∈ band (φ k) (a k) (b k) := by
      rcases hx with h | h
      · exact absurd (mem_iUnion.1 h) hxd
      · exact mem_iUnion.1 h
    have hkq := hover hk
    obtain ⟨s, hs, u, hu, rfl⟩ := hk
    obtain ⟨hφ₀, hφ, hinj, hdet, ha, hb, -, -, -, -, hab, -⟩ := hbox k
    have hu' : u ∈ Ioo (0 : ℝ) 1 :=
      ⟨hu.1.lt_of_ne fun h => hxL (harc k s hs u (Or.inl h.symm)),
        hu.2.lt_of_ne fun h => hxL (harc k s hs u (Or.inr h))⟩
    have hs' : s ∈ Ioo (-1 : ℝ) 1 := by
      by_contra hcon
      have hσ : s = 1 ∨ s = -1 := by
        rcases not_and_or.1 hcon with h | h
        · exact Or.inr (le_antisymm (not_lt.1 h) hs.1)
        · exact Or.inl (le_antisymm hs.2 (not_lt.1 h))
      obtain ⟨j, z, -, hz⟩ := mem_iUnion.1 (hcorner k s hσ u hu)
      refine hxd ⟨j, z, ?_⟩
      simpa [hend k s hσ] using hz
    obtain ⟨c, hcx, hc⟩ := exists_band_chart hφ hinj hdet ha hb hab hs' hu'
    let K := (⋃ i, range (Δ i)) ∪ ⋃ i, ⋃ _ : i ≠ k, band (φ i) (a i) (b i)
    have hK : IsClosed K := (isClosed_iUnion_of_finite hcd).union
      (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => hcb i)
    refine ⟨c.restrOpen Kᶜ hK.isOpen_compl, ⟨hcx, ?_⟩, fun q hq => ?_⟩
    · rintro (h | h)
      · exact hxd (mem_iUnion.1 h)
      · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 h
        exact hi (hbox_ne (hover h) hkq)
    · refine Iff.trans ?_ (hc q hq.1)
      constructor
      · rintro (h | h)
        · exact absurd (Or.inl h) hq.2
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h
          by_cases hik : i = k
          · exact hik ▸ hi
          · exact absurd (Or.inr (mem_iUnion₂.2 ⟨i, hik, hi⟩)) hq.2
      · exact fun h => Or.inr (mem_iUnion.2 ⟨k, h⟩)

end SkeinStructure.StateSurface
