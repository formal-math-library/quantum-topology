/-
Making two cobordisms equal near the boundary of the solid cylinder.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CollarShearStrip
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.WallVertical

/-!
# Making two cobordisms equal near the boundary

Let `C` and `C'` be cobordisms between the same two curves, both vertical near the two discs.  There
is a rotation of the circles about the axis, by smooth angles, that fixes every point of the boundary
and carries `C` to a cobordism which agrees with `C'` outside a compact subset of the inside of the
cylinder.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_chart_of_hasStrips`: a set that consists of strips near the
  side wall is a smooth surface there.
* `ComparisonTheorems.WehrliEmbedded.exists_rotate_collar`: the rotation.
-/

open Set Metric Filter Topology BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

/-- **Disjoint smooth strips near the side wall are a smooth surface**, transverse to the boundary
of the cylinder. -/
theorem exists_chart_of_hasStrips {B : Set ℂ} (hB : B.Finite) (hB1 : ∀ p ∈ B, ‖p‖ = 1) {δ : ℝ}
    (hδ : δ < 1) {F : ℂ → ℝ × ℝ → ℝ} (hF : ∀ p ∈ B, ContDiff ℝ ∞ (F p))
    (hd : ∀ p ∈ B, ∀ q ∈ B, ∀ r ∈ Icc (1 - δ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      p * Complex.exp (F p (r, t) * Complex.I) = q * Complex.exp (F q (r, t) * Complex.I) → p = q)
    {C : Set (ℂ × ℝ)} (hsub : C ⊆ solidCylinder) (hC : HasStrips B δ F C) {q₀ : ℂ × ℝ}
    (hq₀ : q₀ ∈ C) (h0 : 1 - δ < ‖q₀.1‖) :
    ∃ (U : Set (ℂ × ℝ)) (g : ℂ × ℝ → ℝ), IsOpen U ∧ q₀ ∈ U ∧ ContDiff ℝ ∞ g ∧
      (∀ q ∈ U, ∃ v, IsTangentToCylinder q v ∧ fderiv ℝ g q v ≠ 0) ∧
      C ∩ U = {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0} := by
  have hδ1 : 0 < 1 - δ := by linarith
  let S : ℂ → Set (ℂ × ℝ) := fun p =>
    {x | x.1 = ‖x.1‖ * (p * Complex.exp (F p (‖x.1‖, x.2) * Complex.I))}
  have hS : ∀ p ∈ B, IsClosed (S p) := fun p hp => by
    have := (hF p hp).continuous
    exact isClosed_eq continuous_fst (by fun_prop)
  have hmem : ∀ x ∈ solidCylinder, 1 - δ < ‖x.1‖ → (x ∈ C ↔ ∃ p ∈ B, x ∈ S p) := fun x hx h => by
    have h1 : ‖x.1‖ ∈ Icc (1 - δ) 1 := ⟨h.le, mem_closedBall_zero_iff.1 hx.1⟩
    have h2 : (‖x.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hδ1.trans h).ne'
    have h3 : (‖x.1‖ : ℂ) * (x.1 / ‖x.1‖) = x.1 := mul_div_cancel₀ _ h2
    have h4 := hC ‖x.1‖ h1 x.2 hx.2 (x.1 / ‖x.1‖) (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (hδ1.trans h).ne'])
    rw [h3] at h4
    refine h4.trans (exists_congr fun p => and_congr_right fun _ => ?_)
    rw [div_eq_iff h2, mul_comm]
    rfl
  have hq₀c := hsub hq₀
  obtain ⟨p, hp, hpS⟩ := (hmem q₀ hq₀c h0).1 hq₀
  obtain ⟨U, g, hU, hqU, hg, hv, hgU⟩ := exists_strip_chart (hB1 p hp) (hF p hp) (hδ1.trans h0) hpS
  have hcl : IsClosed (⋃ q ∈ B \ {p}, S q) :=
    hB.sdiff.isClosed_biUnion fun q hq => hS q hq.1
  refine ⟨U ∩ {x | 1 - δ < ‖x.1‖} ∩ (⋃ q ∈ B \ {p}, S q)ᶜ, g,
    (hU.inter (isOpen_lt continuous_const continuous_fst.norm)).inter hcl.isOpen_compl,
    ⟨⟨hqU, h0⟩, fun h => ?_⟩, hg, fun q hq => hv q hq.1.1, ?_⟩
  · simp only [mem_iUnion] at h
    obtain ⟨q, hq, h⟩ := h
    refine hq.2 (hd q hq.1 p hp ‖q₀.1‖ ⟨h0.le, mem_closedBall_zero_iff.1 hq₀c.1⟩ q₀.2 hq₀c.2 ?_)
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hδ1.trans h0).ne')
      ((Eq.symm h).trans hpS)
  · ext x
    constructor
    · rintro ⟨hxC, hxU⟩
      obtain ⟨q, hq, hqS⟩ := (hmem x (hsub hxC) hxU.1.2).1 hxC
      have hqp : q = p := by
        by_contra h
        exact hxU.2 (mem_biUnion (show q ∈ B \ {p} from ⟨hq, h⟩) hqS)
      exact ⟨hxU, hsub hxC, (hgU x hxU.1.1).2 (hqp ▸ hqS)⟩
    · rintro ⟨hxU, hxc, hx0⟩
      exact ⟨(hmem x hxc hxU.1.2).2 ⟨p, hp, (hgU x hxU.1.1).1 hx0⟩, hxU⟩

/-- **Making two cobordisms equal near the boundary.**  Let `C` and `C'` be cobordisms between the
same two curves, vertical near the two discs, and `D` a finite set of points off the side wall.
There is a rotation by slowly changing angles that fixes every point of the side wall, near the two
discs and in a smaller cylinder around `D`, and carries `C` to a cobordism which agrees with `C'`
outside a compact subset of the inside. -/
theorem exists_rotate_collar {B T₀ T₁ : Set ℂ} {C C' D : Set (ℂ × ℝ)} (hC : IsCobordism B T₀ T₁ C)
    (hv : IsVertical C) (hC' : IsCobordism B T₀ T₁ C') (hv' : IsVertical C') (hD : D.Finite)
    (hD' : ∀ q ∈ D, ‖q.1‖ < 1) :
    ∃ a : ℂ × ℝ → ℝ, ContDiff ℝ ∞ a ∧ IsSlow a ∧
      (∃ η > 0, ∀ q ∈ solidCylinder, ‖q.1‖ = 1 ∨ q.2 < η ∨ 1 - η < q.2 → a q = 0) ∧
      (∃ r, (∀ q ∈ D, ‖q.1‖ < r) ∧ ∀ q, ‖q.1‖ ≤ r → a q = 0) ∧
      IsCobordism B T₀ T₁ (rotate a '' C) ∧ IsVertical (rotate a '' C) ∧
      ∃ K : Set (ℂ × ℝ), IsCompact K ∧ K ⊆ interior solidCylinder ∧
        ∀ q ∉ K, (q ∈ rotate a '' C ↔ q ∈ C') := by
  obtain ⟨hT₀, hT₁, hCc, hsub, hneat, hC0, hC1, hCw⟩ := id hC
  obtain ⟨-, -, -, hsub', -, hC0', hC1', -⟩ := id hC'
  obtain ⟨hBf, -, -, -, hB⟩ := id hT₀
  have hBn : ∀ p ∈ B, ‖p‖ = 1 := fun p hp => mem_sphere_zero_iff_norm.1 (hB.symm.subset hp).2
  obtain ⟨ε₁, hε₁, hsec⟩ := exists_sector hBf hBn
  obtain ⟨ε₂, hε₂, hangle⟩ := exists_angle hBf hBn
  have hε := lt_min hε₁ (half_pos hε₂)
  obtain ⟨δ₁, f, hδ₁, hδ₁1, hf, hf1, hfb, ⟨η₁, hη₁, hfη⟩, hfC⟩ :=
    exists_wall_graphs_of_isVertical hC hv hε
  obtain ⟨δ₂, f', hδ₂, hδ₂1, hf', hf1', hfb', ⟨η₂, hη₂, hfη'⟩, hfC'⟩ :=
    exists_wall_graphs_of_isVertical hC' hv' hε
  obtain ⟨θ₁, hθ₁, hvC⟩ := id hv
  obtain ⟨θ₂, hθ₂, hvC'⟩ := id hv'
  -- the collar
  set δ₀ : ℝ := min δ₁ δ₂ with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hδ₁ hδ₂
  have hδ₀1 : δ₀ < 1 := (min_le_left _ _).trans_lt hδ₁1
  have small : ∀ {a : ℝ}, 0 < a → ∀ᶠ x in 𝓝[>] (0 : ℝ), x < a := fun ha =>
    nhdsWithin_le_nhds (Iio_mem_nhds ha)
  obtain ⟨δ, hδD, hδδ, hδ⟩ : ∃ δ : ℝ, (∀ q ∈ D, δ < 1 - ‖q.1‖) ∧ δ < δ₀ ∧ 0 < δ :=
    (((hD.eventually_all).2 fun q hq => small (sub_pos.2 (hD' q hq))).and
      ((small hδ₀0).and self_mem_nhdsWithin)).exists
  have hr₁ : ∀ {r : ℝ}, r ∈ Icc (1 - δ₀) 1 → r ∈ Icc (1 - δ₁) 1 := fun {r} hr =>
    ⟨by linarith [hr.1, min_le_left δ₁ δ₂], hr.2⟩
  have hr₂ : ∀ {r : ℝ}, r ∈ Icc (1 - δ₀) 1 → r ∈ Icc (1 - δ₂) 1 := fun {r} hr =>
    ⟨by linarith [hr.1, min_le_right δ₁ δ₂], hr.2⟩
  set η : ℝ := min (min η₁ η₂) (min (min θ₁ θ₂) 1) with hη
  have hη0 : 0 < η := lt_min (lt_min hη₁ hη₂) (lt_min (lt_min hθ₁ hθ₂) one_pos)
  have hηη₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hηη₂ : η ≤ η₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hηθ₁ : η ≤ θ₁ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηθ₂ : η ≤ θ₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- near the two discs the strips agree
  have hlev : ∀ p ∈ B, ∀ r ∈ Icc (1 - δ₀) 1, ∀ s ∈ Icc (0 : ℝ) 1, (∀ z, (z, s) ∈ C ↔ (z, s) ∈ C') →
      f p (r, s) = f' p (r, s) := fun p hp r hr s hs h => by
    have hn : ‖p * Complex.exp (f p (r, s) * Complex.I)‖ = 1 := by
      rw [norm_mul, hBn p hp, Complex.norm_exp_ofReal_mul_I, one_mul]
    obtain ⟨q, hq, e⟩ := (hfC' r (hr₂ hr) s hs _ hn).1 ((h _).1 ((hfC r (hr₁ hr) s hs _ hn).2
      ⟨p, hp, rfl⟩))
    obtain ⟨rfl, e'⟩ := hsec p hp q hq _ _ ((hfb p hp r (hr₁ hr) s hs).trans_le (min_le_left _ _))
      ((hfb' q hq r (hr₂ hr) s hs).trans_le (min_le_left _ _)) e
    exact e'
  have hff : ∀ p ∈ B, ∀ r ∈ Icc (1 - δ₀) 1, ∀ t ∈ Icc (0 : ℝ) 1, t < η ∨ 1 - η < t →
      f p (r, t) = f' p (r, t) := fun p hp r hr t ht h => by
    rcases h with h | h
    · rw [(hfη p hp r (hr₁ hr)).1 t ht.1 (by linarith),
        (hfη' p hp r (hr₂ hr)).1 t ht.1 (by linarith)]
      exact hlev p hp r hr 0 hI0 fun z => (hC0 z).trans (hC0' z).symm
    · rw [(hfη p hp r (hr₁ hr)).2 t (by linarith) ht.2,
        (hfη' p hp r (hr₂ hr)).2 t (by linarith) ht.2]
      exact hlev p hp r hr 1 hI1 fun z => (hC1 z).trans (hC1' z).symm
  -- the new strips
  let χ : ℝ → ℝ := fun r => Real.smoothTransition ((r - (1 - δ)) / (δ / 2))
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ0 : ∀ r, r ≤ 1 - δ → χ r = 0 := fun r hr =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hχ1 : ∀ r, 1 - δ / 2 ≤ r → χ r = 1 := fun r hr =>
    Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hδ)).2 (by linarith))
  let g : ℂ → ℝ × ℝ → ℝ := fun p x => χ x.1 * (f' p x - f p x)
  have hg : ∀ p ∈ B, ContDiff ℝ ∞ (g p) := fun p hp =>
    (hχ.comp contDiff_fst).mul ((hf' p hp).sub (hf p hp))
  have hg0 : ∀ p r t, r ≤ 1 - δ → g p (r, t) = 0 := fun p r t hr => by
    simp only [g, hχ0 r hr, zero_mul]
  let F : ℂ → ℝ × ℝ → ℝ := fun p x => f p x + g p x
  have hF : ∀ p ∈ B, ContDiff ℝ ∞ (F p) := fun p hp => (hf p hp).add (hg p hp)
  have hFb : ∀ p ∈ B, ∀ r ∈ Icc (1 - δ₀) 1, ∀ t ∈ Icc (0 : ℝ) 1, |F p (r, t)| < min ε₁ (ε₂ / 2) :=
    fun p hp r hr t ht => by
      have h1 : f p (r, t) + χ r * (f' p (r, t) - f p (r, t)) ∈
          Ioo (-min ε₁ (ε₂ / 2)) (min ε₁ (ε₂ / 2)) :=
        (convex_Ioo _ _).add_smul_sub_mem (abs_lt.1 (hfb p hp r (hr₁ hr) t ht))
          (abs_lt.1 (hfb' p hp r (hr₂ hr) t ht))
          ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      exact abs_lt.2 h1
  obtain ⟨a, ha, hslow, -, ha0, has⟩ := hangle δ₀ g hδ₀1 hg
    (fun p _ r t hr => hg0 p r t (by linarith)) fun p hp r hr t ht => by
      have h1 := (hFb p hp r hr t ht).trans_le (min_le_right _ _)
      have h2 := (hfb p hp r (hr₁ hr) t ht).trans_le (min_le_right _ _)
      have h3 : g p (r, t) = F p (r, t) - f p (r, t) := (add_sub_cancel_left _ _).symm
      rw [h3]
      exact (abs_sub _ _).trans (by linarith)
  let h : ℂ × ℝ → ℂ × ℝ := rotate a
  have hh : Continuous h := (contDiff_rotate ha).continuous
  have hhb : BijOn h solidCylinder solidCylinder := bijOn_rotate hslow
  have hhn : ∀ q, ‖(h q).1‖ = ‖q.1‖ ∧ (h q).2 = q.2 := fun q => ⟨norm_rotate a q, rfl⟩
  have hhs : ∀ p ∈ B, ∀ r ∈ Icc (1 - δ₀) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      h (r * (p * Complex.exp (f p (r, t) * Complex.I)), t) =
        (r * (p * Complex.exp (F p (r, t) * Complex.I)), t) := fun p hp r hr t ht => by
    refine Prod.ext ?_ rfl
    show (r : ℂ) * (p * Complex.exp (f p (r, t) * Complex.I)) * Complex.exp (a _ * Complex.I) = _
    have h1 := (hfb p hp r (hr₁ hr) t ht).trans_le (min_le_right _ _)
    rw [has p hp r hr t _ (by linarith), mul_assoc, mul_assoc, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add]
  have hFf' : ∀ p r t, 1 - δ / 2 ≤ r → F p (r, t) = f' p (r, t) := fun p r t hr => by
    simp only [F, g, hχ1 r hr, one_mul, add_sub_cancel]
  have hin : ∀ q : ℂ × ℝ, ‖q.1‖ ≤ 1 - δ → a q = 0 := fun q hq => ha0 q fun p _ => hg0 p _ _ hq
  have hfix : ∀ q ∈ solidCylinder, ‖q.1‖ = 1 ∨ q.2 < η ∨ 1 - η < q.2 → a q = 0 := by
    refine fun q hq hq' => ha0 q fun p hp => ?_
    rcases hq' with h1 | h1
    · simp only [g, h1, hf1 p hp _ hq.2, hf1' p hp _ hq.2, sub_self, mul_zero]
    · rcases le_total ‖q.1‖ (1 - δ) with h2 | h2
      · exact hg0 p _ _ h2
      · have h3 := hff p hp ‖q.1‖ ⟨by linarith, mem_closedBall_zero_iff.1 hq.1⟩ q.2 hq.2 h1
        simp only [g, h3, sub_self, mul_zero]
  have hmem : ∀ q : ℂ × ℝ, (∀ x ∈ C, ‖x.1‖ = ‖q.1‖ → x.2 = q.2 → h x = x) → h q = q →
      (q ∈ h '' C ↔ q ∈ C) := fun q hx hq => by
    constructor
    · rintro ⟨x, hxC, rfl⟩
      rwa [hx x hxC (hhn x).1.symm (hhn x).2.symm]
    · exact fun hqC => ⟨q, hqC, hq⟩
  have hmem_in : ∀ q : ℂ × ℝ, ‖q.1‖ ≤ 1 - δ → (q ∈ h '' C ↔ q ∈ C) := fun q hq =>
    hmem q (fun x _ hx _ => rotate_eq_self (hin x (hx.trans_le hq))) (rotate_eq_self (hin q hq))
  have hsub'' : h '' C ⊆ solidCylinder := (image_mono hsub).trans hhb.mapsTo.image_subset
  have hmem_ends : ∀ q : ℂ × ℝ, q.2 < η ∨ 1 - η < q.2 → (q ∈ h '' C ↔ q ∈ C) := fun q hq => by
    by_cases hqc : q ∈ solidCylinder
    · exact hmem q (fun x hx _ h2 => rotate_eq_self (hfix x (hsub hx) (Or.inr (h2 ▸ hq))))
        (rotate_eq_self (hfix q hqc (Or.inr hq)))
    · exact iff_of_false (fun h1 => hqc (hsub'' h1)) fun h1 => hqc (hsub h1)
  have hstrips : HasStrips B δ₀ F (h '' C) := fun r hr t ht w hw => by
    have hr0 : 0 < r := by linarith [hr.1]
    constructor
    · rintro ⟨x, hxC, hx⟩
      have h1 : ‖x.1‖ = r := by
        rw [← (hhn x).1, hx, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have h2 : x.2 = t := by rw [← (hhn x).2, hx]
      have h3 : (r : ℂ) * (x.1 / r) = x.1 :=
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr0.ne')
      obtain ⟨p, hp, h4⟩ := (hfC r (hr₁ hr) t ht (x.1 / r) (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, h1, div_self hr0.ne'])).1 (by
          rw [h3, ← h2]
          exact hxC)
      have h5 := hhs p hp r hr t ht
      rw [← h4, h3, ← h2, show (x.1, x.2) = x from rfl, hx, Prod.mk.injEq] at h5
      exact ⟨p, hp, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr0.ne') (h2 ▸ h5.1)⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, (hfC r (hr₁ hr) t ht _ ?_).2 ⟨p, hp, rfl⟩, hhs p hp r hr t ht⟩
      rw [norm_mul, hBn p hp, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hneat'' : IsNeatSurface (h '' C) := fun q hq => by
    rcases lt_or_ge ‖q.1‖ (1 - δ) with hq1 | hq1
    · obtain ⟨U, g, hU, hqU, hg, hgv, hgU⟩ := hneat q ((hmem_in q hq1.le).1 hq)
      refine ⟨U ∩ {x | ‖x.1‖ < 1 - δ}, g, hU.inter (isOpen_lt continuous_fst.norm continuous_const),
        ⟨hqU, hq1⟩, hg, fun x hx => hgv x hx.1, ?_⟩
      ext x
      have h1 := Set.ext_iff.1 hgU x
      constructor
      · rintro ⟨hxC, hxU⟩
        have h2 := h1.1 ⟨(hmem_in x (le_of_lt hxU.2)).1 hxC, hxU.1⟩
        exact ⟨hxU, h2.2⟩
      · rintro ⟨hxU, hx⟩
        exact ⟨(hmem_in x (le_of_lt hxU.2)).2 (h1.2 ⟨hxU.1, hx⟩).1, hxU⟩
    · exact exists_chart_of_hasStrips hBf hBn hδ₀1 hF (fun p hp p' hp' r hr t ht e =>
        (hsec p hp p' hp' _ _ ((hFb p hp r hr t ht).trans_le (min_le_left _ _))
          ((hFb p' hp' r hr t ht).trans_le (min_le_left _ _)) e).1) hsub'' hstrips hq (by linarith)
  refine ⟨a, ha, hslow, ⟨η, hη0, hfix⟩, ⟨1 - δ, fun q hq => by linarith [hδD q hq], hin⟩,
    ⟨hT₀, hT₁, hCc.image hh, hsub'', hneat'', fun z => ?_, fun z => ?_, fun z t hz => ?_⟩, ?_,
    closedBall 0 (1 - δ / 2) ×ˢ Icc (η / 2) (1 - η / 2),
    (isCompact_closedBall _ _).prod isCompact_Icc, ?_, fun q hq => ?_⟩
  · rw [hmem_ends _ (Or.inl hη0)]
    exact hC0 z
  · rw [hmem_ends _ (Or.inr (by show 1 - η < 1; linarith))]
    exact hC1 z
  · by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [hmem (z, t) (fun x hx h1 _ => rotate_eq_self (hfix x (hsub hx) (Or.inl (h1.trans hz))))
        (rotate_eq_self (hfix (z, t) ⟨mem_closedBall_zero_iff.2 hz.le, ht⟩ (Or.inl hz)))]
      exact hCw z t hz
    · exact iff_of_false (fun h1 => ht (hsub'' h1).2) fun h1 => ht h1.2
  · refine ⟨η, hη0, fun z t => ⟨fun h0 h1 => ?_, fun h0 h1 => ?_⟩⟩
    · rw [hmem_ends _ (Or.inl h1), hmem_ends _ (Or.inl hη0)]
      exact (hvC z t).1 h0 (h1.trans_le hηθ₁)
    · rw [hmem_ends _ (Or.inr h0), hmem_ends _ (Or.inr (by show 1 - η < 1; linarith))]
      exact (hvC z t).2 (by linarith) h1
  · rw [solidCylinder, interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
    refine prod_mono (closedBall_subset_ball (by linarith)) fun t ht => ⟨?_, ?_⟩
    · linarith [ht.1]
    · linarith [ht.2]
  · by_cases hqc : q ∈ solidCylinder
    · rcases lt_or_ge (1 - δ / 2) ‖q.1‖ with h1 | h1
      · -- near the wall
        have h2 : ‖q.1‖ ∈ Icc (1 - δ₀) 1 := ⟨by linarith, mem_closedBall_zero_iff.1 hqc.1⟩
        have h3 : (‖q.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith : 0 < ‖q.1‖).ne'
        have h4 : (‖q.1‖ : ℂ) * (q.1 / ‖q.1‖) = q.1 := mul_div_cancel₀ _ h3
        have h5 : ‖q.1 / (‖q.1‖ : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith : 0 < ‖q.1‖).ne']
        have h6 := hstrips _ h2 q.2 hqc.2 _ h5
        have h7 := hfC' _ (hr₂ h2) q.2 hqc.2 _ h5
        rw [h4] at h6 h7
        refine h6.trans (Iff.trans (exists_congr fun p => and_congr_right fun _ => ?_) h7.symm)
        rw [hFf' p _ _ h1.le]
      · -- near the two discs
        have h2 : q.2 < η / 2 ∨ 1 - η / 2 < q.2 := by
          by_contra h3
          rw [not_or, not_lt, not_lt] at h3
          exact hq ⟨mem_closedBall_zero_iff.2 h1, h3⟩
        rcases h2 with h2 | h2
        · rw [hmem_ends q (Or.inl (by linarith))]
          exact ((hvC q.1 q.2).1 hqc.2.1 (by linarith)).trans ((hC0 _).trans ((hC0' _).symm.trans
            ((hvC' q.1 q.2).1 hqc.2.1 (by linarith)).symm))
        · rw [hmem_ends q (Or.inr (by linarith))]
          exact ((hvC q.1 q.2).2 (by linarith) hqc.2.2).trans ((hC1 _).trans ((hC1' _).symm.trans
            ((hvC' q.1 q.2).2 (by linarith) hqc.2.2).symm))
    · exact iff_of_false (fun h1 => hqc (hsub'' h1)) fun h1 => hqc (hsub' h1)

end ComparisonTheorems.WehrliEmbedded
