/-
Charts of decorated spheres in which the equator is the real line preserve orientation.
-/
import Canon.Lemmas.ComplementaryLemmas.RTDefect.WallArc
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.IsoIsotopic
import Canon.Lemmas.Jordan.LineGerms
import Canon.Lemmas.FurtherNotions.RTDefect.SupportSegment
import Canon.Lemmas.Topology.OrientationPreserving
import Canon.Lemmas.Topology.PlanarLocalDegree

/-!
# The sign of a chart in which the equator is the real line

If the equator of a decorated sphere is the real line of a chart, in its direction, with the
triangles on the left above it, then the chart draws all triangles with their own orientations.

## Main results

* `Jordan.isOrientationPreservingAt_lineGerm`: germs that preserve the real line and its sides.
* `DefectTQFT.RTDefect.IsEquatorChart.hasChartSign`: the chart has the sign `1`.
-/

open Set Metric

namespace Jordan

/-- A germ that preserves the real line, in its direction, and carries one upper point near `0` to
an upper one preserves orientation. -/
theorem isOrientationPreservingAt_lineGerm {G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hG : ContinuousOn G (ball 0 ρ)) (hi : InjOn G (ball 0 ρ)) (h0 : G 0 = 0)
    (hline : ∀ z ∈ ball (0 : ℂ) ρ, (G z).im = 0 ↔ z.im = 0)
    (hup : ∃ z ∈ ball (0 : ℂ) ρ, 0 < z.im ∧ 0 < (G z).im)
    (hdir : ∀ x : ℝ, |x| < ρ → (0 < x → 0 < (G x).re) ∧ (x < 0 → (G x).re < 0)) :
    IsOrientationPreservingAt G 0 := by
  refine isOrientationPreservingAt_of_segment hρ hG fun t ht z hz h => ?_
  have hside := im_pos_of_lineGerm hG hi hline hup hz.1
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  simp only [h0, sub_zero, Complex.add_im, Complex.add_re, Complex.smul_im, Complex.smul_re,
    smul_eq_mul, Complex.zero_im, Complex.zero_re] at h1 h2
  have key {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (1 - t) * a + t * b ≠ 0 := by
    rcases ht.1.eq_or_lt with h | h
    · subst h
      simpa using ha.ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg ht' ha.le) (mul_pos h hb)).ne'
  rcases lt_trichotomy z.im 0 with h3 | h3 | h3
  · exact key (neg_pos.2 (hside.2 h3)) (neg_pos.2 h3) (by linarith)
  · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : ℂ) = z := ⟨z.re, Complex.ext rfl h3.symm⟩
    have h4 := hdir x (by simpa using hz.1)
    rw [Complex.ofReal_re] at h2
    rcases lt_trichotomy x 0 with h5 | h5 | h5
    · exact key (neg_pos.2 (h4.2 h5)) (neg_pos.2 h5) (by linarith)
    · exact hz.2 (by simp [h5])
    · exact key (h4.1 h5) h5 h2
  · exact key (hside.1 h3) h3 h1

end Jordan

open CategoryTheory FurtherTheory.RTDefect FurtherNotions.RTDefect
open DefectTQFT.StratifiedComplex ComplementaryLemmas.RTDefect
open scoped OnePoint Topology

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}

/-- A chart in which the equator is the real line, in its direction, draws the triangles at every
vertex counterclockwise. -/
theorem IsEquatorChart.localSign_starMap {h : IsEquator d left right back}
    {c : d.sphere.Space ≃ₜ OnePoint ℂ} (hc : IsEquatorChart h c)
    (hmono : ∀ u w x y (a b : ℂ), IsEquatorEdge left right d u w → d.sphere.support x.1 ⊆ {u, w} →
      d.sphere.support y.1 ⊆ {u, w} → x.1 w < y.1 w → c x = a → c y = b → a.re < b.re)
    (z : ℂ) {v : ℕ} (C : CyclicOrder (d.sphere.link v)) (hz : 0 < (c.symm z).1 v) :
    Complex.localSign (fun w : ℂ => starMap C (c.symm w)) z = 1 := by
  have hS := isDefectSphere_sphere h.toEquatorialSphere
  obtain ⟨ε, hε⟩ := exists_localSign_starMap hS c
  refine (hε z v C hz).trans ?_
  clear z hz C v
  -- the middle of an edge that is not at the right end
  set v := equatorAt left right d 1 with hv
  set w := equatorAt left right d 2 with hw
  have huw : IsEquatorEdge left right d v w := isEquatorEdge_iff_exists.2 ⟨1, rfl, rfl⟩
  have hf : {v, w} ∈ d.sphere.faces := h.pair_mem_faces huw
  have hne : v ≠ w := h.equatorAt_ne 1
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hs₀ := support_edgePoint hf hne hhalf
  have hr₀ := edgePoint_right (h := hf) hne (Ioo_subset_Icc_self hhalf)
  set x₀ := edgePoint hf (1 / 2)
  obtain ⟨C⟩ : Nonempty (CyclicOrder (d.sphere.link v)) :=
    nonempty_cyclicOrder hS (mem_vertices_of_mem hf (Finset.mem_insert_self v _))
  obtain ⟨i, hi⟩ : ∃ i, C.vertex i = w := by
    obtain ⟨i, -, h | h⟩ := (C.isSome_label {w}).1 (mem_faces.1
      (mem_faces_link.2 ⟨by simpa using hne, by simp, hf⟩))
    · exact ⟨i, (Finset.singleton_injective h).symm⟩
    · exact ⟨i, Finset.mem_singleton.1 (h ▸ by simp)⟩
  -- the middle is not at infinity
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, c x₀ = z₀ := by
    have hr : {right} ∈ d.sphere.faces := by
      obtain ⟨_, hr⟩ := h.2.1 right (by simp)
      exact mem_faces.2 (by simp [hr])
    obtain ⟨p, hp⟩ := exists_support_eq hr
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 fun e : c x₀ = ∞ => by
      obtain rfl := c.injective (e.trans (hc.2.1 p hp).symm)
      have := congrArg Finset.card (hs₀.symm.trans hp)
      rw [Finset.card_pair hne, Finset.card_singleton] at this
      omega
    exact ⟨z, hz.symm⟩
  set X : ℂ → d.sphere.Space := fun z => c.symm ((z₀ + z : ℂ) : OnePoint ℂ) with hX
  have hXc : Continuous X := c.symm.continuous.comp
    (OnePoint.continuous_coe.comp (continuous_const.add continuous_id))
  have hX0 : X 0 = x₀ := by
    simp only [hX, add_zero, ← hz₀, c.symm_apply_apply]
  have hcX (z : ℂ) : c (X z) = ((z₀ + z : ℂ) : OnePoint ℂ) := c.apply_symm_apply _
  have hroot : starRoot C i ≠ 0 := Complex.exp_ne_zero _
  have hstar {x : d.sphere.Space} (hx : d.sphere.support x.1 ⊆ {v, w}) :
      starMap C x = x.1 w * starRoot C i := by
    rw [← hi] at hx ⊢
    exact starMap_edge C hx
  let G : ℂ → ℂ := fun z => starMap C (X z) / starRoot C i - 1 / 2
  have hGc : Continuous G := (((continuous_starMap C).comp hXc).div_const _).sub continuous_const
  have hG0 : G 0 = 0 := by
    simp only [G, hX0, hstar hs₀.subset, hr₀]
    field_simp
    norm_num
  have hv₀ : 0 < x₀.1 v := (x₀.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support x₀ v).2 (by simp [hs₀]))
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ∀ z ∈ ball (0 : ℂ) ρ,
      0 < (X z).1 v ∧ 0 < (X z).1 w ∧ ‖G z‖ < 1 / 2 := by
    have h1 (u : ℕ) (hu : 0 < x₀.1 u) : ∀ᶠ z in 𝓝 (0 : ℂ), 0 < (X z).1 u :=
      (((continuous_apply u).comp (continuous_subtype_val.comp hXc)).tendsto' 0 (x₀.1 u)
        (by rw [Function.comp_apply, Function.comp_apply, hX0])).eventually (lt_mem_nhds hu)
    have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖G z‖ < 1 / 2 :=
      hGc.norm.continuousAt.eventually (gt_mem_nhds (by simp [hG0]))
    exact Metric.eventually_nhds_iff_ball.1 ((h1 v hv₀).and
      ((h1 w (by rw [hr₀]; norm_num)).and h2))
  have hreal {z : ℂ} {x : d.sphere.Space} (hx : c x = z) : z.im = 0 ↔
      ∃ u u', IsEquatorEdge left right d u u' ∧ d.sphere.support x.1 ⊆ {u, u'} := by
    have h1 := hc.1 x
    constructor
    · intro h0
      by_contra! hn
      obtain ⟨z', hz', h2⟩ := h1.2 hn
      exact h2 (OnePoint.coe_injective (hz'.symm.trans hx) ▸ h0)
    · rintro ⟨u, u', hu, hs⟩
      by_contra h0
      exact h1.1 ⟨z, hx, h0⟩ u u' hu hs
  have hz₀im : z₀.im = 0 := (hreal hz₀).2 ⟨v, w, huw, hs₀.subset⟩
  -- near the middle the real line is the edge
  have hedge {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ) :
      z.im = 0 ↔ d.sphere.support (X z).1 ⊆ {v, w} := by
    have h1 := hreal (hcX z)
    rw [Complex.add_im, hz₀im, zero_add] at h1
    refine h1.trans ⟨?_, fun hs => ⟨v, w, huw, hs⟩⟩
    rintro ⟨u, u', -, hs⟩
    have hsub : ({v, w} : Finset ℕ) ⊆ d.sphere.support (X z).1 :=
      Finset.insert_subset ((ne_zero_iff_mem_support _ _).1 (hball z hz).1.ne')
        (Finset.singleton_subset_iff.2 ((ne_zero_iff_mem_support _ _).1 (hball z hz).2.1.ne'))
    rwa [Finset.eq_of_subset_of_card_le (hsub.trans hs)
      (Finset.card_le_two.trans (Finset.card_pair hne).ge)]
  have hGw {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ) (him : z.im = 0) : G z = ((X z).1 w - 1 / 2 : ℝ) := by
    simp only [G, hstar ((hedge hz).1 him), mul_div_cancel_right₀ _ hroot]
    push_cast
    rfl
  have hinj : InjOn G (ball 0 ρ) := fun a ha b hb hab =>
    add_left_cancel (OnePoint.coe_injective (c.symm.injective (injOn_starMap C (hball a ha).1
      (hball b hb).1 ((div_left_inj' hroot).1 (sub_left_injective hab)))))
  have hGor : IsOrientationPreservingAt G 0 := by
    refine Jordan.isOrientationPreservingAt_lineGerm hρ hGc.continuousOn hinj hG0
      (fun z hz => ⟨fun h0 => (hedge hz).2 ?_, fun h0 => by rw [hGw hz h0, Complex.ofReal_im]⟩) ?_
      fun x hx => ?_
    · have h1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (hball z hz).2.2)
      have h2 : (G z).re + 1 / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have h3 := support_edgePoint hf hne h2
      have h4 : starMap C (X z) = starMap C (edgePoint hf ((G z).re + 1 / 2)) := by
        rw [hstar h3.subset, edgePoint_right (h := hf) hne (Ioo_subset_Icc_self h2)]
        have h5 : (((G z).re : ℝ) : ℂ) = G z := Complex.ext rfl h0.symm
        push_cast
        rw [h5]
        simp only [G]
        field_simp
        ring
      rw [injOn_starMap C (hball z hz).1 (((edgePoint hf _).2.1 v).lt_of_ne'
        ((ne_zero_iff_mem_support _ v).2 (h3.symm ▸ Finset.mem_insert_self v _))) h4, h3]
    · have htri := isTri_vertex C i
      rw [hi] at htri
      obtain ⟨y, hy⟩ := exists_support_eq htri.2.1
      obtain ⟨γ, hγ, hγ0, -, hγs⟩ := exists_segment_of_support_subset (z := x₀) (w := y)
        (by rw [hs₀, hy]; intro u; simp; tauto)
      have hU : ((↑) : ℂ → OnePoint ℂ) '' ball z₀ ρ ∈ 𝓝 (c (γ 0)) := by
        rw [hγ0, hz₀]
        exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).mem_nhds
          ⟨_, mem_ball_self hρ, rfl⟩
      obtain ⟨τ, ⟨z, hz, hz'⟩, hτ⟩ := ((Filter.Eventually.filter_mono nhdsWithin_le_nhds
        ((c.continuous.comp hγ).continuousAt.eventually hU)).and
          (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : unitInterval))).exists
      have h1 : X (z - z₀) = γ τ := by
        simp only [hX, add_sub_cancel, hz', Function.comp_apply, c.symm_apply_apply]
      have h2 := (hγs τ hτ).trans hy
      obtain ⟨z', h4, h5⟩ := hc.mem_halfPlane_of_isTri huw htri h2
      obtain rfl := OnePoint.coe_injective (hz'.trans h4)
      refine ⟨z - z₀, by simpa [dist_eq_norm] using hz, by simpa [hz₀im] using h5, ?_⟩
      rw [← hi] at h2
      obtain ⟨r, hr, t, ht, h6⟩ := starMap_triangle C h2
      have h7 : G (z - z₀) =
          r * Complex.exp (((t - i) * (2 * Real.pi / C.size) : ℝ) * Complex.I) - 1 / 2 := by
        simp only [G, h1, h6, starRoot]
        rw [mul_div_assoc, ← Complex.exp_sub]
        congr 3
        push_cast
        ring
      have h8 := angle_pos_lt C
      rw [h7, Complex.sub_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      have h9 : 0 < t - i := sub_pos.2 ht.1
      have h10 : t - i < 1 := by linarith [ht.2]
      have h11 := mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (mul_pos h9 h8.1)
        ((mul_lt_of_lt_one_left h8.1 h10).trans h8.2))
      simpa using h11
    · have hx' : (x : ℂ) ∈ ball (0 : ℂ) ρ := by simpa using hx
      have h1 := (hedge hx').1 (Complex.ofReal_im x)
      have h2 := hcX x
      have h3 : x ≠ 0 → (X x).1 w ≠ 1 / 2 := fun h0 h => h0 (by
        have h4 := hGw hx' (Complex.ofReal_im x)
        rw [h, sub_self, Complex.ofReal_zero, ← hG0] at h4
        exact_mod_cast hinj hx' (mem_ball_self hρ) h4)
      have h6 (h : (X x).1 w < 1 / 2) :=
        hmono v w (X x) x₀ _ _ huw h1 hs₀.subset (h.trans_eq hr₀.symm) h2 hz₀
      have h7 (h : 1 / 2 < (X x).1 w) :=
        hmono v w x₀ (X x) _ _ huw hs₀.subset h1 (hr₀.trans_lt h) hz₀ h2
      simp only [Complex.add_re, Complex.ofReal_re, add_lt_iff_neg_left, lt_add_iff_pos_right]
        at h6 h7
      rw [hGw hx' (Complex.ofReal_im x), Complex.ofReal_re]
      refine ⟨fun h0 => sub_pos.2 ?_, fun h0 => sub_neg.2 ?_⟩
      · exact (h3 h0.ne').lt_or_gt.resolve_left fun h => (h6 h).not_gt h0
      · exact (h3 h0.ne).lt_or_gt.resolve_right fun h => (h7 h).not_gt h0
  have hz₀v : 0 < (c.symm z₀).1 v := by rwa [← hz₀, c.symm_apply_apply]
  rw [← hε z₀ v C hz₀v, Complex.localSign, if_pos]
  have h1 : IsOrientationPreservingAt (fun z : ℂ => z + -z₀) z₀ :=
    isOrientationPreservingAt_add_right _ _
  have h2 : IsOrientationPreservingAt (fun u : ℂ => (u + 1 / 2) * starRoot C i) (G (z₀ + -z₀)) :=
    Complex.isOrientationPreservingAt_of_hasDerivAt (c := starRoot C i)
      ((((hasDerivAt_id _).add_const _).mul_const _).congr_deriv (one_mul _))
      hroot (.of_forall fun _ => by fun_prop)
  have h3 : IsOrientationPreservingAt G (z₀ + -z₀) := by rwa [add_neg_cancel]
  refine (IsOrientationPreservingAt.comp (g := fun z : ℂ => z + -z₀) (h2.comp h3) h1).congr
    (.of_forall fun z => ?_)
  simp only [Function.comp_apply, G, hX, sub_add_cancel, div_mul_cancel₀ _ hroot]
  congr 3
  ring

/-- Such a chart has the sign `1`. -/
theorem IsEquatorChart.hasChartSign {h : IsEquator d left right back}
    {c : d.sphere.Space ≃ₜ OnePoint ℂ} (hc : IsEquatorChart h c)
    (hmono : ∀ u w x y (a b : ℂ), IsEquatorEdge left right d u w → d.sphere.support x.1 ⊆ {u, w} →
      d.sphere.support y.1 ⊆ {u, w} → x.1 w < y.1 w → c x = a → c y = b → a.re < b.re) :
    HasChartSign (D := higherData P E) c 1 := fun {s} hs hsf {p} hps h₀ {Y} hY {z} hz hcz => by
  have hS := isDefectSphere_sphere h.toEquatorialSphere
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces hsf
  obtain ⟨C⟩ : Nonempty (CyclicOrder (d.sphere.link v)) :=
    nonempty_cyclicOrder hS (mem_vertices_of_mem hsf hv)
  have h₁ : 0 < (c.symm ((c (Y z)).elim 0 id : ℂ)).1 v := by
    have e : c.symm ((c (Y z)).elim 0 id : ℂ) = Y z :=
      (congrArg c.symm (coe_elim hcz)).trans (c.symm_apply_apply _)
    rw [e]
    exact ((Y z).2.1 v).lt_of_ne' ((ne_zero_iff_mem_support _ _).2
      (support_eq_of_pos hps h₀ hz (hY z hz) ▸ hv))
  have h := localSign_frame c C hs hsf hv hps h₀ hY hz hcz
  rwa [hc.localSign_starMap hmono _ C h₁] at h

end DefectTQFT.RTDefect

end
