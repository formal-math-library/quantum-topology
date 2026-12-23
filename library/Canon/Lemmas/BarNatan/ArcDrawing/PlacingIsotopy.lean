/-
Isotopic surfaces in the holes of a picture give isotopic surfaces.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Placing
import Canon.Lemmas.BarNatan.EmbeddedLocal.InsideChange
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineWindow
import Canon.Lemmas.Manifold.MovingHypersurface

/-!
# Isotopies in the holes of a picture

An isotopy of the solid cylinder may move the points of the side wall vertically.  So it does not
continue by the identity when the cylinder is placed into a hole of a picture.  But the moving
surface continues, by vertical half planes at rest, and a moving surface is carried by a family of
diffeomorphisms with compact support.

## Main results

* `RefinedNotions.exists_isSupportedFamily_of_boundaryIsotopic`: the family.
* `RefinedNotions.ArcPicture.boundaryIsotopic_surface_of_boundaryIsotopic`: isotopic surfaces in the
  holes give isotopic surfaces.
-/

open Set Metric Filter Topology Manifold BarNatan BarNatan.EmbeddedCob3 CylinderCobordism Underlying
  FurtherNotions.AnnularCobordism RefinedNotions.EmbeddedLocal
open scoped ContDiff

noncomputable section

namespace RefinedNotions

/-- If a function vanishes on a vertical segment through a point, its vertical derivative there is
zero. -/
theorem fderiv_vertical_eq_zero {g : ℂ × ℝ → ℝ} {q : ℂ × ℝ} (hg : DifferentiableAt ℝ g q)
    (h : ∀ᶠ t in 𝓝 q.2, g (q.1, t) = 0) : fderiv ℝ g q (0, 1) = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (q.1, t)) ((0, 1) : ℂ × ℝ) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  exact (hg.hasFDerivAt.comp_hasDerivAt q.2 h1).unique
    ((hasDerivAt_const q.2 (0 : ℝ)).congr_of_eventuallyEq h)

/-- A diffeomorphism of the cylinder that keeps its boundary takes a surface to one which stays
regular when it is continued beyond the side wall. -/
theorem exists_fderiv_ne_zero {B S S' : Set ℂ} {C : Set (ℂ × ℝ)} (hC : IsCobordism B S' S C)
    {H G : ℂ × ℝ → ℂ × ℝ} {ε : ℝ} (hε : 0 < ε) (hH : ContDiffOn ℝ ∞ H solidCylinder)
    (hG : ContDiffOn ℝ ∞ G solidCylinder) (hHm : MapsTo H solidCylinder solidCylinder)
    (hHG : ∀ p ∈ solidCylinder, G (H p) = p ∧ H (G p) = p ∧
      (‖p.1‖ = 1 → (H p).1 = p.1 ∧ (G p).1 = p.1) ∧ (p.2 < ε ∨ 1 - ε < p.2 → H p = p))
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) (hτ' : ∀ t, 0 < deriv τ t) (hτI : ∀ t, τ t ∈ Ioo (0 : ℝ) 1)
    {x : ℂ × ℝ} {U : Set (ℂ × ℝ)} {g : ℂ × ℝ → ℝ} (hU : IsOpen U) (hg : ContDiff ℝ ∞ g)
    (hx : H (shrink x.1, τ x.2) ∈ C ∩ U)
    (hgU : ∃ v, IsTangentToCylinder (H (shrink x.1, τ x.2)) v ∧
      fderiv ℝ g (H (shrink x.1, τ x.2)) v ≠ 0)
    (hCU : C ∩ U = {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0}) :
    ∃ u, fderiv ℝ (fun x : ℂ × ℝ => g (H (shrink x.1, τ x.2))) x u ≠ 0 := by
  set D : ℂ × ℝ → ℂ × ℝ := fun x => (shrink x.1, τ x.2) with hD
  have hDs : ContDiff ℝ ∞ D := (contDiff_shrink.comp contDiff_fst).prodMk (hτ.comp contDiff_snd)
  have hDm : ∀ x, D x ∈ solidCylinder := fun x =>
    ⟨mem_closedBall_zero_iff.2 (norm_shrink_le _), (hτI _).1.le, (hτI _).2.le⟩
  have hF : ContDiff ℝ ∞ (H ∘ D) := hH.comp_contDiff hDs hDm
  have hfd : DifferentiableAt ℝ (H ∘ D) x := hF.differentiable (by simp) x
  have hgd : DifferentiableAt ℝ g (H (D x)) := hg.differentiable (by simp) _
  have hq := hHm (hDm x)
  have hp := hHG _ (hDm x)
  have hcomp : ∀ u, fderiv ℝ (fun x => g (H (D x))) x u =
      fderiv ℝ g (H (D x)) (fderiv ℝ (H ∘ D) x u) := fun u => by
    have := (hgd.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
    exact DFunLike.congr_fun this u
  have hDd : ∀ u, fderiv ℝ D x u = (fderiv ℝ shrink x.1 u.1, deriv τ x.2 * u.2) := fun u => by
    have h1 : HasFDerivAt D _ x := (((contDiff_shrink.differentiable (by simp)
      x.1).hasFDerivAt.comp x hasFDerivAt_fst).prodMk ((hτ.differentiable (by simp)
        x.2).hasDerivAt.comp_hasFDerivAt x hasFDerivAt_snd))
    rw [h1.fderiv]
    simp
  -- the level of the image is inside the unit interval
  have hq2 : (H (D x)).2 ∈ Ioo (0 : ℝ) 1 := by
    have key : (H (D x)).2 < ε ∨ 1 - ε < (H (D x)).2 → H (D x) = D x := fun h => by
      have h1 := (hHG _ hq).2.2.2 h
      have h2 := (hHG _ hq).1
      rw [h1, hp.1] at h2
      exact h2.symm
    refine ⟨hq.2.1.lt_of_ne fun h => ?_, hq.2.2.lt_of_ne fun h => ?_⟩
    · rw [key (Or.inl (h ▸ hε))] at h
      exact (hτI x.2).1.ne h
    · rw [key (Or.inr (by linarith))] at h
      exact (hτI x.2).2.ne h
  obtain ⟨v, hv, hv0⟩ := hgU
  rcases (norm_shrink_le x.1).lt_or_eq with hn | hn
  · -- inside the cylinder
    have hpi : solidCylinder ∈ 𝓝 (D x) := prod_mem_nhds (closedBall_mem_nhds_of_mem
      (mem_ball_zero_iff.2 hn)) (Icc_mem_nhds (hτI x.2).1 (hτI x.2).2)
    have hqi : solidCylinder ∈ 𝓝 (H (D x)) := by
      refine prod_mem_nhds (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2
        ((mem_closedBall_zero_iff.1 hq.1).lt_of_ne fun h => ?_))) (Icc_mem_nhds hq2.1 hq2.2)
      have h1 := ((hHG _ hq).2.2.1 h).2
      rw [hp.1] at h1
      rw [← h1] at h
      exact hn.ne h
    have hHd : DifferentiableAt ℝ H (D x) := (hH.contDiffAt hpi).differentiableAt (by simp)
    have hGd : DifferentiableAt ℝ G (H (D x)) := (hG.contDiffAt hqi).differentiableAt (by simp)
    have hinv : fderiv ℝ H (D x) (fderiv ℝ G (H (D x)) v) = v := by
      have h1 : HasFDerivAt H (fderiv ℝ H (D x)) (G (H (D x))) := by
        rw [hp.1]
        exact hHd.hasFDerivAt
      have h2 := h1.comp (H (D x)) hGd.hasFDerivAt
      have h3 : HasFDerivAt (H ∘ G) (ContinuousLinearMap.id ℝ (ℂ × ℝ)) (H (D x)) := by
        refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
        filter_upwards [hqi] with y hy using (hHG y hy).2.1
      exact DFunLike.congr_fun (h2.unique h3) v
    set w := fderiv ℝ G (H (D x)) v with hw
    obtain ⟨u₁, hu₁⟩ := exists_fderiv_shrink_eq (z := x.1) (v := w.1) fun h => absurd h hn.ne
    refine ⟨(u₁, w.2 / deriv τ x.2), ?_⟩
    have h1 := (hHd.hasFDerivAt.comp x (hDs.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [hcomp, h1, ContinuousLinearMap.comp_apply, hDd, hu₁, mul_div_cancel₀ _ (hτ' x.2).ne',
      Prod.mk.eta, hinv]
    exact hv0
  · -- on the side wall
    have hb := (hp.2.2.1 hn).1
    have hvert : fderiv ℝ g (H (D x)) (0, 1) = 0 := by
      refine fderiv_vertical_eq_zero hgd ?_
      have hb' : ‖(H (D x)).1‖ = 1 := by rw [hb]; exact hn
      have hcont : ContinuousAt (fun t : ℝ => ((H (D x)).1, t)) (H (D x)).2 := by fun_prop
      filter_upwards [Icc_mem_nhds hq2.1 hq2.2, hcont.preimage_mem_nhds (hU.mem_nhds hx.2)]
        with t ht htU
      have h1 := ((hC.2.2.2.2.2.2.2 (H (D x)).1 (H (D x)).2 hb').1 hx.1).1
      exact (hCU.subset ⟨(hC.2.2.2.2.2.2.2 _ t hb').2 ⟨h1, ht⟩, htU⟩).2.2
    refine ⟨(Complex.I * x.1, 0), ?_⟩
    have hdir : (fderiv ℝ (H ∘ D) x (Complex.I * x.1, 0)).1 = Complex.I * shrink x.1 := by
      have hc : HasDerivAt (fun s : ℝ => (Complex.exp (s * Complex.I) * x.1, x.2))
          (Complex.I * x.1, 0) 0 := by
        have h := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
          Complex.I).cexp).mul_const x.1
        exact HasDerivAt.prodMk (by simpa using h) (hasDerivAt_const _ _)
      have h1 : HasFDerivAt (H ∘ D) (fderiv ℝ (H ∘ D) x)
          (Complex.exp ((0 : ℝ) * Complex.I) * x.1, x.2) := by
        simpa using hfd.hasFDerivAt
      have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := _)).comp_hasDerivAt (0 : ℝ)
        (h1.comp_hasDerivAt (0 : ℝ) hc)
      have h3 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * shrink x.1)
          (Complex.I * shrink x.1) 0 := by
        have h := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
          Complex.I).cexp).mul_const (shrink x.1)
        simpa using h
      refine h2.unique (h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
      have hs : ‖Complex.exp (s * Complex.I) * x.1‖ = ‖x.1‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hsh : shrink (Complex.exp (s * Complex.I) * x.1) =
          Complex.exp (s * Complex.I) * shrink x.1 := by
        simp only [shrink, shrinkFactor, radialStep, hs, Complex.real_smul]
        ring
      have h4 := ((hHG _ (hDm (Complex.exp (s * Complex.I) * x.1, x.2))).2.2.1 (by
        simp only [hD, hsh, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hn])).1
      exact h4.trans hsh
    set b := shrink x.1 with hbdef
    rw [hcomp, ← Prod.mk.eta (p := fderiv ℝ (H ∘ D) x (Complex.I * x.1, 0)), hdir]
    have hsplit : ∀ (a : ℂ) (r : ℝ), fderiv ℝ g (H (D x)) (a, r) = fderiv ℝ g (H (D x)) (a, 0) :=
      fun a r => by
        have : ((a, r) : ℂ × ℝ) = (a, 0) + r • (0, 1) := by simp
        rw [this, map_add, map_smul, hvert, smul_zero, add_zero]
    rw [hsplit]
    intro h
    refine hv0 ?_
    have hb1 : b.re ^ 2 + b.im ^ 2 = 1 := by
      rw [← sq_norm_eq, hn, one_pow]
    have ht : b.re * v.1.re + b.im * v.1.im = 0 := by
      have := hv.1 (by rw [hb]; exact hn)
      rwa [hb] at this
    have hv1 : v.1 = (b.re * v.1.im - b.im * v.1.re) • (Complex.I * b) := by
      apply Complex.ext
      · simp
        linear_combination (-v.1.re) * hb1 + b.re * ht
      · simp
        linear_combination (-v.1.im) * hb1 + b.im * ht
    rw [← Prod.mk.eta (p := v), hsplit, hv1]
    have : (((b.re * v.1.im - b.im * v.1.re) • (Complex.I * b), (0 : ℝ)) : ℂ × ℝ) =
        (b.re * v.1.im - b.im * v.1.re) • (Complex.I * b, (0 : ℝ)) := by simp
    rw [this, map_smul, h, smul_zero]

/-- **A moving surface continued beyond the side wall** is carried by a family of
diffeomorphisms. -/
theorem exists_isSupportedFamily_of_boundaryIsotopic {B S S' : Set ℂ} {C C' : Set (ℂ × ℝ)}
    (hC : C ⊆ solidCylinder) (hv : IsVertical C) (hC' : IsCobordism B S' S C')
    (hv' : IsVertical C') (h : BoundaryIsotopic C C') :
    ∃ Θ, IsSupportedFamily (ball (0 : ℂ) 3 ×ˢ Ioo (0 : ℝ) 1) Θ ∧ ∀ q : ℂ × ℝ, q.2 ∈ Icc (0 : ℝ) 1 →
      ((shrink q.1, q.2) ∈ C ↔ (shrink (Θ 1 q).1, (Θ 1 q).2) ∈ C') := by
  obtain ⟨H, ε₀, hε₀, hH, hG, h0, h1⟩ := h
  obtain ⟨ε₁, hε₁, hv⟩ := hv
  obtain ⟨ε₂, hε₂, hv'⟩ := hv'
  obtain ⟨ε, hε, hε0, hε1, hε2, hε4⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ ∧ ε ≤ 1 / 4 :=
    ⟨min (min ε₀ ε₁) (min ε₂ (1 / 4)), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  -- the vertical line is pushed into the unit interval
  obtain ⟨τ, hτ, hτ', hτI, hτid⟩ := exists_increasing_embedding (1 / 2)
    (r := 1 / 2 - ε / 2) (R := 1 / 2) (by linarith) (by linarith)
  have hmono : StrictMono τ := strictMono_of_deriv_pos hτ'
  have hτI' : ∀ t, τ t ∈ Ioo (0 : ℝ) 1 := fun t => by
    have := hτI t
    norm_num at this
    exact this
  have hτid' : ∀ t ∈ Icc (ε / 2) (1 - ε / 2), τ t = t := fun t ht =>
    hτid t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hlow : ∀ t, t < ε / 2 → τ t < ε := fun t ht => by
    have h1 := hmono ht
    rw [hτid' _ ⟨le_rfl, by linarith⟩] at h1
    linarith
  have hup : ∀ t, 1 - ε / 2 < t → 1 - ε < τ t := fun t ht => by
    have h1 := hmono ht
    rw [hτid' _ ⟨by linarith, le_rfl⟩] at h1
    linarith
  -- the time runs backwards from the isotopy to the identity
  have hσI : ∀ s : ℝ, Real.smoothTransition (1 - s) ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set Φ : ℝ × ℂ × ℝ → ℂ × ℝ := fun y =>
    H (Real.smoothTransition (1 - y.1)) (shrink y.2.1, τ y.2.2) with hΦ
  have hDm : ∀ x : ℂ × ℝ, (shrink x.1, τ x.2) ∈ solidCylinder := fun x =>
    ⟨mem_closedBall_zero_iff.2 (norm_shrink_le _), (hτI' _).1.le, (hτI' _).2.le⟩
  have hΦs : ContDiff ℝ ∞ Φ := by
    refine hH.comp_contDiff (f := fun y : ℝ × ℂ × ℝ =>
      (Real.smoothTransition (1 - y.1), shrink y.2.1, τ y.2.2)) ?_ fun y => ⟨hσI y.1, hDm y.2⟩
    exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_fst)).prodMk
      ((contDiff_shrink.comp contDiff_snd.fst).prodMk (hτ.comp contDiff_snd.snd))
  have hΦm : ∀ y, Φ y ∈ solidCylinder := fun y => by
    obtain ⟨G, -, hHm, -⟩ := hG _ (hσI y.1)
    exact hHm (hDm y.2)
  have hcl : IsClosed (Φ ⁻¹' C') := hC'.2.2.1.isClosed.preimage hΦs.continuous
  have hC'w := hC'.2.2.2.2.2.2.2
  -- the two ends of the motion
  have hend0 : ∀ x : ℂ × ℝ, (0, x) ∈ Φ ⁻¹' C' ↔ (shrink x.1, τ x.2) ∈ C := fun x => by
    obtain ⟨G, -, -, -, hG1⟩ := hG 1 (right_mem_Icc.2 zero_le_one)
    have e : Φ (0, x) = H 1 (shrink x.1, τ x.2) := by
      rw [hΦ]
      simp [Real.smoothTransition.one]
    rw [mem_preimage, e, ← h1]
    refine ⟨fun h => ?_, mem_image_of_mem _⟩
    obtain ⟨y, hy, hyx⟩ := h
    have h2 := (hG1 _ (hC hy)).1
    rw [hyx, (hG1 _ (hDm x)).1] at h2
    rwa [h2]
  have hend1 : ∀ x : ℂ × ℝ, (1, x) ∈ Φ ⁻¹' C' ↔ (shrink x.1, τ x.2) ∈ C' := fun x => by
    have e : Φ (1, x) = (shrink x.1, τ x.2) := by
      rw [hΦ]
      simp only [sub_self, Real.smoothTransition.zero]
      exact h0 _ (hDm x)
    rw [mem_preimage, e]
  -- the moving surface is regular
  have hreg : ∀ y ∈ Φ ⁻¹' C', ∃ (U : Set (ℝ × ℂ × ℝ)) (f : ℝ × ℂ × ℝ → ℝ), IsOpen U ∧ y ∈ U ∧
      ContDiffOn ℝ ∞ f U ∧ (∀ x ∈ U, x ∈ Φ ⁻¹' C' ↔ f x = 0) ∧ ∃ u, fderiv ℝ f y (0, u) ≠ 0 := by
    intro y hy
    obtain ⟨U, g, hU, hyU, hg, hgv, hCU⟩ := hC'.2.2.2.2.1 (Φ y) hy
    obtain ⟨G, hGs, hHm, -, hHG⟩ := hG _ (hσI y.1)
    have hHs : ContDiffOn ℝ ∞ (H (Real.smoothTransition (1 - y.1))) solidCylinder :=
      hH.comp (f := fun p : ℂ × ℝ => (Real.smoothTransition (1 - y.1), p))
        (contDiff_const.prodMk contDiff_id).contDiffOn fun p hp => ⟨hσI y.1, hp⟩
    obtain ⟨u, hu⟩ := exists_fderiv_ne_zero hC' hε₀ hHs hGs hHm hHG hτ hτ' hτI' (x := y.2) hU hg
      ⟨hy, hyU⟩ (hgv _ hyU) hCU
    refine ⟨Φ ⁻¹' U, g ∘ Φ, hU.preimage hΦs.continuous, hyU, (hg.comp hΦs).contDiffOn,
      fun x hx => ?_, u, ?_⟩
    · have h := Set.ext_iff.1 hCU (Φ x)
      exact ⟨fun h' => (h.1 ⟨h', hx⟩).2.2, fun h' => (h.2 ⟨hx, hΦm x, h'⟩).1⟩
    · have h2 := (((hg.comp hΦs).differentiable (by simp) y).hasFDerivAt.comp y.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) y.1 y.2)).fderiv
      exact fun h3 => hu ((DFunLike.congr_fun h2 u).trans h3)
  -- the surface is at rest near the boundary
  have hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ × ℝ, (t, x) ∈ Φ ⁻¹' C' →
      x ∈ closedBall (0 : ℂ) 2 ×ˢ Icc (ε / 2) (1 - ε / 2) ∨ ∀ s, (s, x) ∈ Φ ⁻¹' C' := by
    intro t ht x hx
    by_cases hx' : x ∈ closedBall (0 : ℂ) 2 ×ˢ Icc (ε / 2) (1 - ε / 2)
    · exact Or.inl hx'
    right
    intro s
    obtain ⟨G, -, hHm, -, hHG⟩ := hG _ (hσI t)
    obtain ⟨G', -, hHm', -, hHG'⟩ := hG _ (hσI s)
    by_cases hx1 : x.1 ∈ closedBall (0 : ℂ) 2
    · have hx2 : τ x.2 < ε₀ ∨ 1 - ε₀ < τ x.2 := by
        have h2 : x.2 ∉ Icc (ε / 2) (1 - ε / 2) := fun h => hx' ⟨hx1, h⟩
        rw [mem_Icc, not_and_or, not_le, not_le] at h2
        exact h2.imp (fun h => by linarith [hlow _ h]) fun h => by linarith [hup _ h]
      have e1 := (hHG _ (hDm x)).2.2.2 hx2
      have e2 := (hHG' _ (hDm x)).2.2.2 hx2
      exact mem_of_eq_of_mem (s := C') (e2.trans e1.symm) hx
    · have hn : ‖shrink x.1‖ = 1 := by
        rw [mem_closedBall_zero_iff, not_le] at hx1
        rw [norm_shrink, radialStep_of_ge hx1.le]
        ring
      have e1 := ((hHG _ (hDm x)).2.2.1 hn).1
      have e2 := ((hHG' _ (hDm x)).2.2.1 hn).1
      have h2 := (hC'w _ _ (by rw [e1]; exact hn)).1 (show (_, _) ∈ C' from hx)
      exact (hC'w _ _ (by rw [e2]; exact hn)).2 ⟨by rw [e2, ← e1]; exact h2.1, (hHm' (hDm x)).2⟩
  obtain ⟨Θ, hΘ, hΘC⟩ := exists_isSupportedFamily_of_track hcl hreg
    (O := ball (0 : ℂ) 3 ×ˢ Ioo (0 : ℝ) 1) (isOpen_ball.prod isOpen_Ioo)
    ((isCompact_closedBall 0 2).prod isCompact_Icc)
    (prod_mono (closedBall_subset_ball (by norm_num : (2 : ℝ) < 3)) fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩) hrest
  -- the level may be straightened
  have hflat : ∀ (z : ℂ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      (((z, τ t) ∈ C ↔ (z, t) ∈ C) ∧ ((z, τ t) ∈ C' ↔ (z, t) ∈ C')) := fun z t ht => by
    rcases lt_or_ge t (ε / 2) with h2 | h2
    · have h3 := hlow t h2
      exact ⟨((hv z _).1 (hτI' t).1.le (by linarith)).trans
          ((hv z t).1 ht.1 (by linarith)).symm,
        ((hv' z _).1 (hτI' t).1.le (by linarith)).trans ((hv' z t).1 ht.1 (by linarith)).symm⟩
    rcases lt_or_ge (1 - ε / 2) t with h2' | h2'
    · have h3 := hup t h2'
      exact ⟨((hv z _).2 (by linarith) (hτI' t).2.le).trans
          ((hv z t).2 (by linarith) ht.2).symm,
        ((hv' z _).2 (by linarith) (hτI' t).2.le).trans
          ((hv' z t).2 (by linarith) ht.2).symm⟩
    · rw [hτid' t ⟨h2, h2'⟩]
      exact ⟨Iff.rfl, Iff.rfl⟩
  refine ⟨Θ, hΘ, fun q hq => ?_⟩
  have hq' : (Θ 1 q).2 ∈ Icc (0 : ℝ) 1 := by
    by_cases h : q ∈ ball (0 : ℂ) 3 ×ˢ Ioo (0 : ℝ) 1
    · exact Ioo_subset_Icc_self (hΘ.mapsTo 1 h).2
    · rwa [hΘ.eq_of_notMem 1 h]
  rw [← (hflat _ _ hq).1, ← (hflat _ _ hq').2, ← hend0 q, ← hend1, hΘC]

namespace ArcPicture

variable {d : ℕ} {ks : Fin d → ℕ} {k : ℕ} {p : Fin k → ℂ} (P : ArcPicture ks p)

/-- The space with the coordinate about a hole. -/
theorem isWindow_hole (i : Fin d) : IsWindow univ fun q : ℂ × ℝ => (P.hole i q.1, q.2) :=
  IsWindow.comp_of_inverse (e := id)
    ⟨contDiff_id, Function.injective_id, fun q => by rw [fderiv_id]; exact Function.bijective_id,
      subset_univ _⟩
    (((P.contDiff_hole i).comp contDiff_fst).prodMk contDiff_snd)
    (((P.contDiff_coord i).comp contDiff_fst).prodMk contDiff_snd) (fun q => by simp)
    fun q => by simp

variable {S S' : Fin d → Set ℂ} {C C' : Fin d → Set (ℂ × ℝ)}

/-- **An isotopy of the surface in one hole** is an isotopy inside the cylinder. -/
theorem isotopicIn_surface
    (hC : ∀ i, IsCobordism (range (markedPoint (ks i))) (S' i) (S i) (C i))
    (hC' : ∀ i, IsCobordism (range (markedPoint (ks i))) (S' i) (S i) (C' i)) {i : Fin d}
    (hv : IsVertical (C i)) (hv' : IsVertical (C' i)) (h : BoundaryIsotopic (C i) (C' i))
    (hj : ∀ j ≠ i, C j = C' j) :
    IsotopicIn (interior solidCylinder) (P.surface C) (P.surface C') := by
  obtain ⟨Θ, hΘ, hΘC⟩ :=
    exists_isSupportedFamily_of_boundaryIsotopic (hC i).2.2.2.1 hv (hC' i) hv' h
  have hw := P.isWindow_hole i
  obtain ⟨R, hR, hRe⟩ := hΘ.exists_conj (isOpen_ball.prod isOpen_Ioo) hw.contDiff.contDiffOn
    hw.injective.injOn fun x _ => hw.bijective_fderiv x
  have hsub := fun i => (hC i).2.2.2.1
  have hsub' := fun i => (hC' i).2.2.2.1
  refine ⟨R, hR.mono ?_, fun q => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    rw [ComparisonTheorems.WehrliEmbedded.interior_solidCylinder]
    exact ⟨mem_ball_zero_iff.2 (P.norm_hole_lt_one i (mem_ball_zero_iff.1 hq.1).le), hq.2⟩
  have key : ∀ x : ℂ × ℝ, ‖x.1‖ ≤ 3 → ‖(Θ 1 x).1‖ ≤ 3 → x.2 ∈ Icc (0 : ℝ) 1 →
      ((P.hole i (Θ 1 x).1, (Θ 1 x).2) ∈ P.surface C' ↔ (P.hole i x.1, x.2) ∈ P.surface C) :=
    fun x hx hx' ht => by
      rw [P.hole_mem_surface_iff hsub' (fun i => (hC' i).2.2.2.2.2.2.2) i hx',
        P.hole_mem_surface_iff hsub (fun i => (hC i).2.2.2.2.2.2.2) i hx]
      exact (hΘC x ht).symm
  by_cases hq : q ∈ (fun q : ℂ × ℝ => (P.hole i q.1, q.2)) '' (ball (0 : ℂ) 3 ×ˢ Ioo (0 : ℝ) 1)
  · obtain ⟨x, hx, rfl⟩ := hq
    rw [hRe 1 x hx]
    exact key x (mem_ball_zero_iff.1 hx.1).le (mem_ball_zero_iff.1 (hΘ.mapsTo 1 hx).1).le
      (Ioo_subset_Icc_self hx.2)
  rw [hR.eq_of_notMem 1 hq]
  by_cases ht : q.2 ∈ Icc (0 : ℝ) 1
  · rcases le_or_gt ‖P.coord i q.1‖ 3 with h3 | h3
    · have hx : (P.coord i q.1, q.2) ∉ ball (0 : ℂ) 3 ×ˢ Ioo (0 : ℝ) 1 := fun h =>
        hq ⟨_, h, by simp⟩
      have h1 := key (P.coord i q.1, q.2) h3 (by rwa [hΘ.eq_of_notMem 1 hx]) ht
      rwa [hΘ.eq_of_notMem 1 hx, hole_coord] at h1
    · have h1 : ∀ {C D : Fin d → Set (ℂ × ℝ)}, (∀ j ≠ i, C j = D j) → q ∈ P.surface C →
          q ∈ P.surface D := fun {C D} h h' => by
        rcases h' with h' | h'
        · exact Or.inl h'
        · obtain ⟨j, x, hx, rfl⟩ := mem_iUnion.1 h'
          refine Or.inr (mem_iUnion.2 ⟨j, x, ?_, rfl⟩)
          rwa [← h j]
          rintro rfl
          have h2 : ‖x.1‖ ≤ 2 := mem_closedBall_zero_iff.1 hx.1.1
          have h3' : 3 < ‖P.coord j (P.hole j x.1)‖ := h3
          rw [coord_hole] at h3'
          linarith
      exact ⟨h1 fun j hji => (hj j hji).symm, h1 hj⟩
  · exact iff_of_false (fun h => ht (P.surface_subset hsub' h).2)
      fun h => ht (P.surface_subset hsub h).2

/-- **Isotopic surfaces in the holes** of a picture give isotopic surfaces. -/
theorem boundaryIsotopic_surface_of_boundaryIsotopic
    (hC : ∀ i, IsCobordism (range (markedPoint (ks i))) (S' i) (S i) (C i))
    (hC' : ∀ i, IsCobordism (range (markedPoint (ks i))) (S' i) (S i) (C' i))
    (hv : ∀ i, IsVertical (C i)) (hv' : ∀ i, IsVertical (C' i))
    (h : ∀ i, BoundaryIsotopic (C i) (C' i)) :
    BoundaryIsotopic (P.surface C) (P.surface C') := by
  refine IsotopicIn.boundaryIsotopic ?_
  have key : ∀ s : Finset (Fin d), IsotopicIn (interior solidCylinder) (P.surface C)
      (P.surface fun i => if i ∈ s then C' i else C i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using IsotopicIn.refl _ _
    | insert a s ha ih =>
      refine ih.trans (P.isotopicIn_surface (S := S) (S' := S') (i := a) (fun i => ?_)
        (fun i => ?_) ?_ ?_ ?_ fun j hja => ?_)
      · split_ifs
        exacts [hC' i, hC i]
      · split_ifs
        exacts [hC' i, hC i]
      · simpa [ha] using hv a
      · simpa using hv' a
      · simpa [ha] using h a
      · simp [hja]
  simpa using key Finset.univ

end ArcPicture

end RefinedNotions
