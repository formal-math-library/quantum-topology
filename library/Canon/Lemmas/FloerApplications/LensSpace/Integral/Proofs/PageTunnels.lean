/-
Tunnels in a page from a system of strips straight in the tube of the binding.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.FloerApplications.LensSpace.Integral.PageTunnels
import Canon.Lemmas.Knot.TubeScale
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Tunnels from strips

Let the strips of a page be straight in the tube of a binding with one component.  Inside a thin
tube each strip is, off the tube, a closed interval times the transverse interval; reparametrised
by the real line in both directions and turned through less than a quarter turn to either side, it
is the chart of a tunnel for that tube.

## Main results

* `FarFloer.LensSpace.exists_isPageTunnels`: the tunnels of some thin tube.
-/

open Set Function Filter Topology Manifold3.TunnelFilling
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.LensSpace

/-- An increasing diffeomorphism of the line onto the open unit interval takes two given values
at `-1` and `1`. -/
theorem exists_stretch_line {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ StrictMono σ ∧ (∀ z, σ z ∈ Ioo (0 : ℝ) 1) ∧
      (∀ z, 0 < deriv σ z) ∧ σ (-1) = a ∧ σ 1 = b := by
  obtain ⟨x, rfl⟩ : a ∈ range Real.sigmoid := by
    rw [Real.range_sigmoid]; exact ⟨ha, hab.trans hb⟩
  obtain ⟨y, rfl⟩ : b ∈ range Real.sigmoid := by
    rw [Real.range_sigmoid]; exact ⟨ha.trans hab, hb⟩
  have hxy : x < y := Real.sigmoid_lt_iff.1 hab
  have hm : 0 < (y - x) / 2 := div_pos (sub_pos.2 hxy) zero_lt_two
  refine ⟨fun z => Real.sigmoid ((y - x) / 2 * z + (x + y) / 2),
    (contDiff_sigmoid.of_le le_top).comp (by fun_prop),
    Real.sigmoid_strictMono.comp ((strictMono_mul_left_of_pos hm).add_const _),
    fun z => ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, fun z => ?_, ?_, ?_⟩
  · have h := (Real.hasDerivAt_sigmoid ((y - x) / 2 * z + (x + y) / 2)).comp z
      (((hasDerivAt_id z).const_mul ((y - x) / 2)).add_const ((x + y) / 2))
    simp only [comp_def, id] at h
    rw [h.deriv]
    have := sub_pos.2 (Real.sigmoid_lt_one ((y - x) / 2 * z + (x + y) / 2))
    have := Real.sigmoid_pos ((y - x) / 2 * z + (x + y) / 2)
    positivity
  · show Real.sigmoid _ = _
    congr 1; ring
  · show Real.sigmoid _ = _
    congr 1; ring

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- A compact set off a link misses a thin tube about it. -/
theorem exists_radius_notMem {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) {S : Set M}
    (hS : IsCompact S) (hd : Disjoint S (⋃ i, range (L i))) :
    ∃ r : ℝ, 0 < r ∧ ∀ i (t : ℝ) (w : ℂ), ‖w‖ < r → T i (t, w) ∉ S := by
  have key : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (t : ℝ) (w : ℂ), ‖w‖ < r → T i (t, w) ∉ S := fun i => by
    have ho : IsOpen (T i ⁻¹' Sᶜ) := hS.isClosed.isOpen_compl.preimage (T.continuous i)
    obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)) (isCompact_singleton (x := (0 : ℂ))) ho
      fun p hp hm => disjoint_left.1 hd hm (mem_iUnion.2 ⟨i, p.1, by
        rw [← T.core i p.1]; exact congrArg (T i) (Prod.ext rfl hp.2.symm)⟩)
    obtain ⟨e, he, hev⟩ := Metric.isOpen_iff.1 hv 0 (hv0 rfl)
    filter_upwards [Ioo_mem_nhdsGT he] with r hr t w hw
    have hp : (2 * π) > 0 := by positivity
    have h := huv (mk_mem_prod (hu (Ico_subset_Icc_self (toIcoMod_mem_Ico' hp t)))
      (hev (mem_ball_zero_iff.2 (hw.trans hr.2))))
    rw [toIcoMod, zsmul_eq_mul, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg,
      mem_preimage, T.apply_add_int_mul] at h
    exact h
  obtain ⟨r, hr, hr0⟩ := ((eventually_all.2 key).and self_mem_nhdsWithin).exists
  exact ⟨r, hr0, fun i t w => hr i t w⟩

/-- The turns through less than a quarter turn are told apart by the angle. -/
theorem eq_of_exp_arctan_eq {a b : ℝ}
    (h : Circle.exp (Real.arctan a) = Circle.exp (Real.arctan b)) : a = b :=
  Real.arctan_injective <| Circle.exp_injOn_Icc (a := -(π / 2)) (b := π / 2)
    (by linarith [Real.pi_pos])
    ⟨(Real.neg_pi_div_two_lt_arctan a).le, (Real.arctan_lt_pi_div_two a).le⟩
    ⟨(Real.neg_pi_div_two_lt_arctan b).le, (Real.arctan_lt_pi_div_two b).le⟩ h

variable [IsManifold (𝓡 3) ∞ M] {K : Knot.Link (𝓡 3) M 1} {d : ℕ}

omit [T2Space M] in
/-- A strip of a page swept by the turn of the pages is a chart of space. -/
theorem isLocalDiffeomorph_pageTunnel {θ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => H p.1 p.2))
    (hsm : ∀ x ∉ ⋃ j, range (K j), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x)
    (hturn : HeegaardFloer.IsContactDiagram.IsPageTurn K θ fun t => (H t).toHomeomorph)
    {G : Fin d → ℝ × ℝ → M} (i : Fin d)
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (G i))
    (hGi : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (G i) p))
    (hpage : ∀ p, θ (G i p) = -1 ∧ G i p ∉ ⋃ j, range (K j)) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (pageTunnel (fun t => (H t).toHomeomorph) G i) := by
  obtain ⟨-, -, hfix, hang⟩ := hturn
  set Φ := pageTunnel (fun t => (H t).toHomeomorph) G i with hΦ
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : E3 => q k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hsmooth : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ :=
    hH.comp ((Real.contDiff_arctan.comp (hc 0)).contMDiff.prodMk
      (hG.comp ((hc 1).prodMk (hc 2)).contMDiff))
  intro q
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun _ => hsmooth _) ?_
  -- the angle along the chart
  have hoff : ∀ r, Φ r ∉ ⋃ j, range (K j) := fun r hm => (hpage (r 1, r 2)).2 <| by
    have e := hfix (Real.arctan (r 0)) _ hm
    rwa [(H (Real.arctan (r 0))).toHomeomorph.injective (show _ = Φ r from e)] at hm
  have hgeq : θ ∘ Φ = fun r : E3 => -(Circle.exp (Real.arctan (r 0)) : ℂ) := funext fun r => by
    show θ ((H _).toHomeomorph _) = _
    rw [hang _ _ (hpage _).2, (hpage _).1, mul_neg_one]
  have hgd : HasFDerivAt (fun r : E3 => -(Circle.exp (Real.arctan (r 0)) : ℂ))
      (-((ContinuousLinearMap.toSpanSingleton ℝ
        ((Circle.exp (Real.arctan (q 0)) : ℂ) * Complex.I)).comp
          ((1 / (1 + q 0 ^ 2) : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)))) q := by
    have h1 : HasFDerivAt (fun r : E3 => Real.arctan (r 0))
        ((1 / (1 + q 0 ^ 2) : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) q :=
      (Real.hasDerivAt_arctan (q 0)).comp_hasFDerivAt (f := fun r : E3 => r 0) q
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    have h2 : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ))
        ((Circle.exp (Real.arctan (q 0)) : ℂ) * Complex.I) (Real.arctan (q 0)) := by
      simpa [Circle.coe_exp] using
        ((Complex.ofRealCLM.hasDerivAt (x := Real.arctan (q 0))).mul_const Complex.I).cexp
    exact (h2.hasFDerivAt.comp q h1).neg
  set D : E3 →L[ℝ] E3 := mfderiv (𝓡 3) (𝓡 3) Φ q with hD
  suffices hinj : Injective D from
    ⟨hinj, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hinj⟩
  rw [injective_iff_map_eq_zero]
  intro w hw
  -- the first coordinate
  have hw0 : w 0 = 0 := by
    have h1 := mfderiv_comp q ((hsm _ (hoff q)).mdifferentiableAt (by simp))
      (hsmooth.mdifferentiableAt (x := q) (by simp))
    rw [hgeq, mfderiv_eq_fderiv, hgd.fderiv] at h1
    have h2 := congrArg (fun L => L w) h1
    have hne : (Circle.exp (Real.arctan (q 0)) : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Circle.coe_ne_zero _) Complex.I_ne_zero
    change -(((1 / (1 + q 0 ^ 2)) * w 0) • ((Circle.exp (Real.arctan (q 0)) : ℂ) * Complex.I)) =
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (Φ q) (D w) at h2
    rw [hw] at h2
    have h3 := neg_eq_zero.1 (h2.trans ((mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ (Φ q)).map_zero))
    exact (mul_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right hne)).resolve_left (by positivity)
  -- the other two coordinates
  set a := Real.arctan (q 0)
  let A : ℝ × ℝ →L[ℝ] E3 := LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 ![0, p.1, p.2]
      map_add' := fun p p' => by ext k; fin_cases k <;> simp
      map_smul' := fun c p => by ext k; fin_cases k <;> simp }
  let o : E3 := WithLp.toLp 2 ![q 0, 0, 0]
  have hA : A (w 1, w 2) = w := by ext k; fin_cases k <;> simp [A, hw0]
  have hAq : A (q 1, q 2) + o = q := by ext k; fin_cases k <;> simp [A, o]
  have hslice : Φ ∘ (fun p => A p + o) = H a ∘ G i := funext fun p => by
    simp [hΦ, pageTunnel, A, o, a]
  have hdA : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => A p + o) (q 1, q 2) A :=
    ((A.hasFDerivAt).add_const o).hasMFDerivAt
  have hdΦ : HasMFDerivAt (𝓡 3) (𝓡 3) Φ (A (q 1, q 2) + o) D := by
    rw [hAq]; exact (hsmooth.mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := (hdΦ.comp (q 1, q 2) hdA).mfderiv
  rw [hslice, mfderiv_comp _ ((H a).contMDiff.mdifferentiableAt (by simp))
    (hG.mdifferentiableAt (by simp))] at h1
  have h2 := congrArg (fun L => L (w 1, w 2)) h1
  change mfderiv (𝓡 3) (𝓡 3) (H a) (G i (q 1, q 2))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (G i) (q 1, q 2) (w 1, w 2)) = D (A (w 1, w 2)) at h2
  rw [hA, hw] at h2
  have h3 : ∀ v, mfderiv (𝓡 3) (𝓡 3) (H a) (G i (q 1, q 2)) v = 0 → v = 0 := fun v hv =>
    ((H a).isLocalDiffeomorph (G i (q 1, q 2))).mfderivToContinuousLinearEquiv
      (by simp) |>.injective (by rw [map_zero]; exact hv)
  have h4 := (injective_iff_map_eq_zero _).1 (hGi _) _ (h3 _ h2)
  ext k
  fin_cases k
  exacts [hw0, congrArg Prod.fst h4, congrArg Prod.snd h4]

/-- **Tunnels from strips.**  For a tube thin enough the strips of a page, reparametrised by the
line, sweep tunnels in the turn of the pages.  Their middle lines are the parts off that tube of
the middle lines of the strips, which are radial in the tube of twice the radius, and that tube
turns with the pages. -/
theorem exists_isPageTunnels [CompactSpace M] {θ : M → ℂ} {T : Knot.Tube K} {δ : ℝ}
    {F : Fin d → ℝ × ℝ → M}
    (hsm : ∀ x ∉ ⋃ j, range (K j), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ x ∧ ‖θ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ x ≠ 0)
    (hπ : ∀ j t (w : ℂ), w ≠ 0 → θ (T j (t, w)) = w / (‖w‖ : ℂ))
    (hF : FarFloer.Contact.IsStripSystem θ T δ F) :
    ∃ (c : ℝ) (hc : 0 < c) (H : ℝ → M ≃ₜ M) (G : Fin d → ℝ × ℝ → M),
      IsPageTunnels θ H (T.scale c hc.ne') G ∧
      (∀ (u t : ℝ) (w : ℂ), ‖w‖ ≤ 2 → H u (T.scale c hc.ne' 0 (t, w)) =
        T.scale c hc.ne' 0 (t, (Circle.exp u : ℂ) * w)) ∧
      (∀ i, (fun y => G i (0, y)) '' Icc (-1) 1 =
        (fun y => F i ((y + 1) / 2, 0)) '' Icc (-1) 1 \ (T.scale c hc.ne').openTube) ∧
      ∀ i t, ∀ s ∈ Icc (0 : ℝ) 2,
        T.scale c hc.ne' 0 (t, -(s : ℂ)) ∈ (fun y => F i ((y + 1) / 2, 0)) '' Icc (-1) 1 →
        ∀ s' ∈ Icc (0 : ℝ) 2,
          T.scale c hc.ne' 0 (t, -(s' : ℂ)) ∈ (fun y => F i ((y + 1) / 2, 0)) '' Icc (-1) 1 := by
  have hδ := hF.pos
  have hδ4 := hF.le_quarter
  have hmid : Icc δ (1 - δ) ×ˢ Icc (-1 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨⟨hδ.trans_le hp.1.1, hp.1.2.trans_lt (sub_lt_self _ hδ)⟩, hp.2⟩
  set S := ⋃ i, F i '' (Icc δ (1 - δ) ×ˢ Icc (-1 : ℝ) 1) with hS
  have hScpt : IsCompact S := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((hF.continuousOn i).mono (hmid.trans (prod_mono Ioo_subset_Icc_self Subset.rfl)))
  obtain ⟨r, hr, hrS⟩ := exists_radius_notMem T hScpt <| disjoint_left.2 fun x hx => by
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact (hF.mem_page i p (hmid hp)).2
  choose j₁ t₁ e₁ k₁ he₁ hk₁ hk₁' hend₁ using hF.exists_end_one
  choose j₀ t₀ e₀ k₀ he₀ hk₀ hk₀' hend₀ using hF.exists_end_zero
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), c < 1 / 2 ∧ c < r / 2 ∧
      ∀ i, c < k₀ i * δ / 2 ∧ c < k₁ i * δ / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num),
      Ioo_mem_nhdsGT (half_pos hr),
      eventually_all.2 fun i => Ioo_mem_nhdsGT (half_pos (mul_pos (hk₀ i) hδ)),
      eventually_all.2 fun i => Ioo_mem_nhdsGT (half_pos (mul_pos (hk₁ i) hδ))] with c h1 h3 h4 h5
    exact ⟨h1.2, h3.2, fun i => ⟨(h4 i).2, (h5 i).2⟩⟩
  obtain ⟨c, ⟨hc1, hcr, hck⟩, hc⟩ := (hsmall.and self_mem_nhdsWithin).exists
  replace hc : 0 < c := hc
  have ha : ∀ i, c / k₀ i < δ := fun i => (div_lt_iff₀ (hk₀ i)).2 (by linarith [(hck i).1])
  have hb : ∀ i, c / k₁ i < δ := fun i => (div_lt_iff₀ (hk₁ i)).2 (by linarith [(hck i).2])
  have hc₁ : ∀ i, 0 < c / k₁ i := fun i => div_pos hc (hk₁ i)
  choose σ hσd hσm hσI hσ' hσa hσb using fun i => exists_stretch_line (div_pos hc (hk₀ i))
    (show c / k₀ i < 1 - c / k₁ i by linarith [ha i, hb i]) (sub_lt_self _ (hc₁ i))
  -- the strips in the thin tube
  set T' := T.scale c hc.ne' with hT'
  -- the two tubes by the distance from the binding
  have hball : ∀ (j : Fin 1) (t : ℝ) (w : ℂ),
      (T j (t, w) ∈ T'.closedTube ↔ ‖w‖ ≤ c) ∧ (T j (t, w) ∈ T'.openTube ↔ ‖w‖ < c) := by
    intro j t w
    obtain rfl := Subsingleton.elim j 0
    have hw : T 0 (t, w) = T' 0 (t, (c : ℂ)⁻¹ * w) := by
      rw [hT', T.scale_apply, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hc.ne')]
    rw [hw, apply_mem_closedTube_iff, T'.apply_mem_openTube_iff, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc, inv_mul_lt_iff₀ hc,
      mul_one]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hkey : ∀ (A : Set M) (P : ℝ → Prop), (∀ j t w, T j (t, w) ∈ A ↔ P ‖w‖) →
      (∀ x ∈ A, ∃ j t w, x = T j (t, w) ∧ ‖w‖ < r) → ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ u ∈ Icc (-1 : ℝ) 1,
      (F i (s, u) ∈ A ↔ s ≤ δ ∧ P (k₀ i * s) ∨ 1 - δ ≤ s ∧ P (k₁ i * (1 - s))) := by
    intro A P hP hA i s hs u hu
    have h0 : s ≤ δ → (F i (s, u) ∈ A ↔ P (k₀ i * s)) := fun h => by
      rw [hend₀ i s ⟨hs.1, h⟩ u hu, hP, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (mul_nonneg (hk₀ i).le hs.1)]
    have h1 : 1 - δ ≤ s → (F i (s, u) ∈ A ↔ P (k₁ i * (1 - s))) := fun h => by
      rw [hend₁ i s ⟨h, hs.2⟩ u hu, hP, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_nonneg (mul_nonneg (hk₁ i).le (sub_nonneg.2 hs.2))]
    refine ⟨fun hm => ?_, fun h => h.elim (fun h => (h0 h.1).2 h.2) fun h => (h1 h.1).2 h.2⟩
    rcases le_or_gt s δ with h | h
    · exact Or.inl ⟨h, (h0 h).1 hm⟩
    rcases le_or_gt (1 - δ) s with h' | h'
    · exact Or.inr ⟨h', (h1 h').1 hm⟩
    obtain ⟨j, t, w, e, hw⟩ := hA _ hm
    exact absurd (e ▸ mem_iUnion.2 ⟨i, (s, u), ⟨⟨h.le, h'.le⟩, hu⟩, rfl⟩ : T j (t, w) ∈ S)
      (hrS j t w hw)
  have hsmallTube : ∀ x ∈ T'.closedTube, ∃ j t w, x = T j (t, w) ∧ ‖w‖ < r := fun x hx => by
    obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    rw [mem_closedBall_zero_iff] at hw
    refine ⟨j, t, (c : ℂ) * w, T.scale_apply c hc.ne' j t w, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    nlinarith
  have hmem : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (F i p ∈ T'.closedTube ↔ p.1 ≤ σ i (-1) ∨ σ i 1 ≤ p.1) := by
    rintro i ⟨s, u⟩ ⟨hs, hu⟩
    rw [hkey _ (· ≤ c) (fun j t w => (hball j t w).1) hsmallTube i s hs u hu, hσa, hσb,
      mul_comm (k₀ i), mul_comm (k₁ i), ← le_div_iff₀ (hk₀ i), ← le_div_iff₀ (hk₁ i), sub_le_comm]
    exact or_congr (and_iff_right_of_imp fun h => h.trans (ha i).le)
      (and_iff_right_of_imp fun h => h.trans (hb i).le) |>.trans
      (or_congr Iff.rfl sub_le_comm)
  have hopen : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      (F i (s, 0) ∈ T'.openTube ↔ s < σ i (-1) ∨ σ i 1 < s) := fun i s hs => by
    rw [hkey _ (· < c) (fun j t w => (hball j t w).2)
        (fun x hx => hsmallTube x (T'.closedTube_eq ▸ Or.inl hx)) i s hs 0 (by norm_num), hσa, hσb,
      mul_comm (k₀ i), mul_comm (k₁ i), ← lt_div_iff₀ (hk₀ i), ← lt_div_iff₀ (hk₁ i)]
    exact or_congr (and_iff_right_of_imp fun h => h.le.trans (ha i).le)
      ((and_iff_right_of_imp fun h => sub_le_comm.1 (h.le.trans (hb i).le)).trans sub_lt_comm)
  -- the reparametrised strips
  set G : Fin d → ℝ × ℝ → M := fun i p => F i (σ i p.2, Real.arctan p.1 / 2) with hG
  have hbox : ∀ (i : Fin d) (p : ℝ × ℝ),
      ((σ i p.2, Real.arctan p.1 / 2) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := fun i p =>
    ⟨hσI i _, by linarith [Real.neg_pi_div_two_lt_arctan p.1, Real.pi_lt_four],
      by linarith [Real.arctan_lt_pi_div_two p.1, Real.pi_lt_four]⟩
  have hbox' : ∀ (i : Fin d) (p : ℝ × ℝ),
      ((σ i p.2, Real.arctan p.1 / 2) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun i p =>
    ⟨Ioo_subset_Icc_self (hbox i p).1, Ioo_subset_Icc_self (hbox i p).2⟩
  have hGpage : ∀ i p, θ (G i p) = -1 ∧ G i p ∉ ⋃ j, range (K j) := fun i p =>
    hF.mem_page i _ ⟨(hbox i p).1, Ioo_subset_Icc_self (hbox i p).2⟩
  have hρ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ i p.2, Real.arctan p.1 / 2) := fun i =>
    ((hσd i).comp contDiff_snd).prodMk ((Real.contDiff_arctan.comp contDiff_fst).div_const _)
  have hFat : ∀ (i : Fin d) (p : ℝ × ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (F i) (σ i p.2, Real.arctan p.1 / 2) :=
    fun i p => (hF.contMDiffOn i).contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds (hbox i p))
  have hGs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (G i) := fun i p =>
    (hFat i p).comp p (hρ i).contMDiff.contMDiffAt
  have hGi : ∀ i p, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (G i) p) := fun i p => by
    have hd : HasFDerivAt (fun p : ℝ × ℝ => (σ i p.2, Real.arctan p.1 / 2))
        ((deriv (σ i) p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((1 / (1 + p.1 ^ 2) / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
      ((((hσd i).differentiable (by simp)) p.2).hasDerivAt.comp_hasFDerivAt p
        (hasFDerivAt_snd (𝕜 := ℝ))).prodMk
        (((Real.hasDerivAt_arctan p.1).div_const 2).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ)))
    rw [show G i = F i ∘ fun p : ℝ × ℝ => (σ i p.2, Real.arctan p.1 / 2) from rfl,
      ((hFat i p).mdifferentiableAt (by simp) |>.hasMFDerivAt.comp p hd.hasMFDerivAt).mfderiv]
    refine (hF.mfderiv_injective i _ (hbox i p)).comp fun v v' e => ?_
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    change deriv (σ i) p.2 * v.2 = deriv (σ i) p.2 * v'.2 at h1
    change 1 / (1 + p.1 ^ 2) / 2 * v.1 = 1 / (1 + p.1 ^ 2) / 2 * v'.1 at h2
    exact Prod.ext (mul_left_cancel₀ (by positivity) h2) (mul_left_cancel₀ (hσ' i p.2).ne' h1)
  obtain ⟨H, hH, hadd, hturn, htube⟩ := FarFloer.Contact.exists_pageTurn hsm hπ
  set H' : ℝ → M ≃ₜ M := fun t => (H t).toHomeomorph with hH'
  obtain ⟨hHc, hH0, hfix, hang⟩ := id hturn
  have hturn' : ∀ (u t : ℝ) (w : ℂ), ‖w‖ ≤ 2 →
      H' u (T' 0 (t, w)) = T' 0 (t, (Circle.exp u : ℂ) * w) := fun u t w hw => by
    rw [hT', T.scale_apply, T.scale_apply, mul_left_comm]
    refine htube 0 (t, (c : ℂ) * w) ?_ u
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
    nlinarith [norm_nonneg w]
  have hkeep : ∀ u x, x ∈ T'.closedTube → H' u x ∈ T'.closedTube := fun u x hx => by
    obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim j 0
    rw [mem_closedBall_zero_iff] at hw
    rw [hturn' u t w (hw.trans one_le_two), apply_mem_closedTube_iff, norm_mul, Circle.norm_coe,
      one_mul]
    exact hw
  refine ⟨c, hc, H', G, ⟨fun x hx => (hsm x hx).1.continuousAt.continuousWithinAt,
    fun x hx => (hsm x hx).2.1, fun t w hw => ?_, hturn, hadd,
    fun u t w hw => hturn' u t w (hw.trans one_le_two), hGpage, ?_, ?_, ?_⟩, hturn', fun i => ?_,
    fun i t s hs hm s' hs' => ?_⟩
  · rw [T.scale_apply, hπ 0 t _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') hw),
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.ofReal_mul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hc.ne')]
  · refine fun i => ⟨isLocalDiffeomorph_pageTunnel hH (fun x hx => (hsm x hx).1) hturn i (hGs i)
      (hGi i) (hGpage i), fun q q' e => ?_⟩
    have h1 := congrArg θ e
    simp only [pageTunnel] at e h1
    rw [hang _ _ (hGpage i _).2, hang _ _ (hGpage i _).2, (hGpage i _).1, (hGpage i _).1,
      mul_neg_one, mul_neg_one, neg_inj, Circle.coe_inj] at h1
    have h0 := eq_of_exp_arctan_eq h1
    rw [h0] at e
    have h2 := (hF.eq_of_apply_eq (hbox' i _) (hbox' i _) ((H' _).injective e)).2
    have h3 := congrArg Prod.fst h2
    have h4 := congrArg Prod.snd h2
    ext k
    fin_cases k
    exacts [h0, Real.arctan_injective (by simpa using h4), (hσm i).injective h3]
  · intro i i' hne
    refine disjoint_left.2 ?_
    rintro _ ⟨q, rfl⟩ ⟨q', e⟩
    simp only [pageTunnel] at e
    have h1 := congrArg θ e
    rw [hang _ _ (hGpage i _).2, hang _ _ (hGpage i' _).2, (hGpage i _).1, (hGpage i' _).1,
      mul_neg_one, mul_neg_one, neg_inj, Circle.coe_inj] at h1
    rw [eq_of_exp_arctan_eq h1] at e
    exact hne ((hF.eq_of_apply_eq (hbox' i' _) (hbox' i _) ((H' _).injective e)).1.symm)
  · intro i
    ext q
    have hback : ∀ u x, H' (-u) (H' u x) = x := fun u x => by
      show H (-u) (H u x) = x
      rw [← hadd, neg_add_cancel]; exact hH0 x
    show H' _ (G i (q 1, q 2)) ∈ T'.closedTube ↔ 1 ≤ |q 2|
    rw [show H' (Real.arctan (q 0)) (G i (q 1, q 2)) ∈ T'.closedTube ↔
        G i (q 1, q 2) ∈ T'.closedTube from
      ⟨fun h => hback _ (G i (q 1, q 2)) ▸ hkeep _ _ h, hkeep _ _⟩, hmem i _ (hbox' i _),
      (hσm i).le_iff_le, (hσm i).le_iff_le, le_abs']
  · -- the middle lines off the tube
    have h0 : ∀ y, G i (0, y) = F i (σ i y, 0) := fun y => by simp [hG]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [h0]
      refine ⟨⟨2 * σ i y - 1, ⟨by linarith [(hσI i y).1], by linarith [(hσI i y).2]⟩, ?_⟩, ?_⟩
      · show F i _ = _
        congr 2; ring
      · rw [hopen i _ (Ioo_subset_Icc_self (hσI i y))]
        rintro (h | h)
        · exact absurd ((hσm i).lt_iff_lt.1 h) (not_lt.2 hy.1)
        · exact absurd ((hσm i).lt_iff_lt.1 h) (not_lt.2 hy.2)
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      rw [hopen i _ ⟨div_nonneg (neg_le_iff_add_nonneg.1 hz.1) zero_le_two, by linarith [hz.2]⟩,
          not_or, not_lt, not_lt] at hx
      obtain ⟨y, hy, hyz⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        (hσd i).continuous.continuousOn hx
      exact ⟨y, hy, by simp only [h0, hyz]⟩
  · -- they are radial near the binding
    obtain ⟨z, hz, e⟩ := hm
    have hbd : ∀ x ∈ Icc (0 : ℝ) 2, c * x < r ∧ c * x < k₀ i * δ ∧ c * x < k₁ i * δ :=
        fun x hx => by
      have : c * x ≤ c * 2 := mul_le_mul_of_nonneg_left hx.2 hc.le
      exact ⟨by linarith, by linarith [(hck i).1], by linarith [(hck i).2]⟩
    have hsc : ∀ x : ℝ, T' 0 (t, -(x : ℂ)) = T 0 (t, ((-(c * x) : ℝ) : ℂ)) := fun x => by
      rw [hT', T.scale_apply]; push_cast; ring_nf
    rw [hsc] at e
    set x := (z + 1) / 2 with hx
    have hx01 : x ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (neg_le_iff_add_nonneg.1 hz.1) zero_le_two, by linarith [hz.2]⟩
    change F i (x, 0) = _ at e
    suffices h : ∃ y ∈ Icc (0 : ℝ) 1, F i (y, 0) = T 0 (t, ((-(c * s') : ℝ) : ℂ)) by
      obtain ⟨y, hy, hye⟩ := h
      refine ⟨2 * y - 1, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
      rw [hsc, ← hye]
      show F i _ = _
      congr 2; ring
    rcases le_or_gt x δ with h | h
    · rw [hend₀ i x ⟨hx01.1, h⟩ 0 (by norm_num), mul_zero, sub_zero] at e
      obtain ⟨hj, -, m, hm⟩ := T.injective e
      have hy : c * s' / k₀ i ≤ δ := (div_le_iff₀ (hk₀ i)).2 (by linarith [(hbd s' hs').2.1])
      have hy0 : 0 ≤ c * s' / k₀ i := div_nonneg (mul_nonneg hc.le hs'.1) (hk₀ i).le
      refine ⟨_, ⟨hy0, hy.trans (hδ4.trans (by norm_num))⟩, ?_⟩
      rw [hend₀ i _ ⟨hy0, hy⟩ 0 (by norm_num), mul_zero, sub_zero,
        mul_div_cancel₀ _ (hk₀ i).ne', T.apply_eq_iff]
      exact ⟨hj, rfl, m, hm⟩
    rcases le_or_gt (1 - δ) x with h' | h'
    · rw [hend₁ i x ⟨h', hx01.2⟩ 0 (by norm_num), mul_zero, add_zero] at e
      obtain ⟨hj, -, m, hm⟩ := T.injective e
      have hy : c * s' / k₁ i ≤ δ := (div_le_iff₀ (hk₁ i)).2 (by linarith [(hbd s' hs').2.2])
      have hy0 : 0 ≤ c * s' / k₁ i := div_nonneg (mul_nonneg hc.le hs'.1) (hk₁ i).le
      refine ⟨1 - c * s' / k₁ i,
          ⟨sub_nonneg.2 (hy.trans (hδ4.trans (by norm_num))), sub_le_self _ hy0⟩, ?_⟩
      rw [hend₁ i _ ⟨sub_le_sub (by norm_num) hy, sub_le_self _ hy0⟩ 0 (by norm_num), mul_zero,
          add_zero,
          sub_sub_cancel,
        mul_div_cancel₀ _ (hk₁ i).ne', T.apply_eq_iff]
      exact ⟨hj, rfl, m, hm⟩
    · have hS' : T 0 (t, ((-(c * s) : ℝ) : ℂ)) ∈ S :=
        mem_iUnion.2 ⟨i, (x, 0), ⟨⟨h.le, h'.le⟩, by norm_num⟩, e⟩
      refine absurd hS' (hrS 0 t _ ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hc.le hs.1)]
      exact (hbd s hs).1

end FarFloer.LensSpace

end
