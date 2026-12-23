import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.Graphs.MonogonDisc

/-!
# The disc cut off by an arc, with its corner free

A region with a single corner of a fat-vertex graph in the sphere is a disc whose open upper half
circle runs along the arc from that corner and whose open lower half circle along the open corner,
where no ray leaves.

## Main results

* `Canon.SpherePair.exists_cutOffDisc_free`
-/

noncomputable section

open Set Metric Function
open scoped Real ComplexConjugate

namespace Canon.SpherePair

open PropertyR (SphereGraph mirror mirror_mirror)

/-- A map of the closed disc onto itself which takes the open upper half circle onto a given open
arc of the circle, shorter than the circle. -/
private theorem exists_discMap {α β : ℝ} (h : α < β) (h' : β < α + 2 * π) :
    ∃ h : ℂ → ℂ, ContinuousOn h (closedBall 0 1) ∧ InjOn h (closedBall 0 1) ∧
      MapsTo h (closedBall 0 1) (closedBall 0 1) ∧ (∀ z, ‖z‖ < 1 → ‖h z‖ < 1) ∧
      (∀ z, ‖z‖ = 1 → ‖h z‖ = 1) ∧
      (∀ z, ‖z‖ = 1 → 0 < z.im → ∃ t ∈ Ioo α β, h z = Circle.exp t) ∧
      ∀ z, ‖z‖ = 1 → z.im ≤ 0 → ∀ t ∈ Ioo α β, h z ≠ Circle.exp t := by
  set w : ℝ := (β - α) / 2 with hw
  set μ : ℝ := (α + β) / 2 with hμ
  have hw0 : 0 < w := by linarith
  have hwπ : w < π := by linarith
  set θ : ℝ := π / 2 - w with hθ
  set s : ℝ := Real.tan (θ / 2) with hs
  have hcos : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsabs : |s| < 1 := by
    rw [abs_lt, hs, ← Real.tan_pi_div_four, ← Real.tan_neg]
    exact ⟨Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith),
      Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)⟩
  have hsin : 2 * s / (1 + s ^ 2) = Real.cos w := by
    have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    have h1 := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show Real.cos w = Real.sin θ by rw [hθ, Real.sin_pi_div_two_sub], h2, hs,
      Real.tan_eq_sin_div_cos, div_eq_iff (by positivity)]
    field_simp
    linear_combination (-Real.sin (θ / 2)) * h1
  have hs1 : 0 < 1 - s ^ 2 := by nlinarith [abs_lt.1 hsabs]
  set D : ℂ → ℂ := fun z => 1 - Complex.I * s * z with hD
  have hDne : ∀ z : ℂ, ‖z‖ ≤ 1 → D z ≠ 0 := fun z hz h => by
    have : ‖Complex.I * (s : ℂ) * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at this
    nlinarith [abs_nonneg s, mul_le_mul_of_nonneg_left hz (abs_nonneg s)]
  set φ : ℂ → ℂ := fun z => (z + Complex.I * s) / D z with hφ
  set e : ℂ := (Circle.exp μ : ℂ) * (-Complex.I) with he
  have hne : ‖e‖ = 1 := by simp [he]
  have hDsq : ∀ z : ℂ, Complex.normSq (D z) - Complex.normSq (z + Complex.I * s) =
      (1 - s ^ 2) * (1 - Complex.normSq z) := fun z => by
    simp [hD, Complex.normSq_apply]
    ring
  have hnorm : ∀ z : ℂ, ‖z‖ ≤ 1 → (‖φ z‖ ≤ 1 ∧ (‖z‖ < 1 → ‖φ z‖ < 1) ∧ (‖z‖ = 1 → ‖φ z‖ = 1)) := by
    intro z hz
    have hd : 0 < ‖D z‖ := norm_pos_iff.2 (hDne z hz)
    have key := hDsq z
    rw [← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm] at key
    simp only [hφ, norm_div]
    refine ⟨(div_le_one hd).2 ?_, fun hlt => (div_lt_one hd).2 ?_, fun heq => ?_⟩
    · nlinarith [norm_nonneg z, norm_nonneg (z + Complex.I * s),
        mul_nonneg hs1.le (show 0 ≤ 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z])]
    · nlinarith [norm_nonneg z, norm_nonneg (z + Complex.I * s),
        mul_pos hs1 (show 0 < 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z])]
    · rw [heq] at key
      rw [div_eq_one_iff_eq hd.ne']
      nlinarith [norm_nonneg (z + Complex.I * s)]
  have him : ∀ z : ℂ, ‖z‖ = 1 → (φ z).im - Real.cos w =
      z.im * (1 - s ^ 2) ^ 2 / ((1 + s ^ 2) * Complex.normSq (D z)) := fun z hz => by
    have hN : Complex.normSq (D z) ≠ 0 := fun h => hDne z hz.le (Complex.normSq_eq_zero.1 h)
    have hp : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have h1 : z.re * z.re + z.im * z.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    rw [← hsin, hφ, Complex.div_im]
    field_simp
    simp [hD, Complex.normSq_apply]
    linear_combination (s * (1 + s ^ 2) - 2 * s * s ^ 2) * h1
  -- the value of the map on the circle, by the angle from the middle of the arc
  have hval : ∀ z : ℂ, ‖z‖ = 1 → ∃ τ ∈ Ioc (-π) π, e * φ z = Circle.exp (μ + τ) ∧
      (φ z).im = Real.cos τ := fun z hz => by
    set u : ℂ := φ z * -Complex.I
    have hu : ‖u‖ = 1 := by simp [u, (hnorm z hz.le).2.2 hz]
    have hu' : u = Complex.exp (u.arg * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u, hu, Complex.ofReal_one, one_mul]
    refine ⟨u.arg, ⟨Complex.neg_pi_lt_arg u, Complex.arg_le_pi u⟩, ?_, ?_⟩
    · rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp u.arg, ← hu', he]
      ring
    · rw [← Complex.exp_ofReal_mul_I_re, ← hu']
      simp [u]
  refine ⟨fun z => e * φ z, ?_, fun a ha b hb hab => ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz hpos => ?_, fun z hz hneg t ht he' => ?_⟩
  · exact continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun z hz => hDne z (mem_closedBall_zero_iff.1 hz))
  · have hda := hDne a (mem_closedBall_zero_iff.1 ha)
    have hdb := hDne b (mem_closedBall_zero_iff.1 hb)
    have h := mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [hne]; exact one_ne_zero)) hab
    simp only [hφ, div_eq_div_iff hda hdb] at h
    have : (a - b) * ((1 - s ^ 2 : ℝ) : ℂ) = 0 := by
      simp only [hD] at h
      push_cast
      linear_combination h - (a - b) * (s : ℂ) ^ 2 * Complex.I_sq
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by exact_mod_cast hs1.ne'))
  · simp only [mem_closedBall_zero_iff, norm_mul, hne, one_mul]
    exact (hnorm z (mem_closedBall_zero_iff.1 hz)).1
  · simpa [hne] using (hnorm z hz.le).2.1 hz
  · simpa [hne] using (hnorm z hz.le).2.2 hz
  all_goals
    obtain ⟨τ, hτ, hexp, hre⟩ := hval z hz
    have him' := him z hz
    have hden : 0 < (1 + s ^ 2) * Complex.normSq (D z) :=
      mul_pos (by positivity) (Complex.normSq_pos.2 (hDne z hz.le))
    have habs : |τ| ∈ Icc 0 π := ⟨abs_nonneg τ, abs_le.2 ⟨hτ.1.le, hτ.2⟩⟩
  · have hlt : Real.cos w < Real.cos |τ| := by
      rw [Real.cos_abs, ← hre, ← sub_pos, him']
      exact div_pos (by positivity) hden
    have := abs_lt.1 ((Real.strictAntiOn_cos.lt_iff_gt ⟨hw0.le, hwπ.le⟩ habs).1 hlt)
    exact ⟨μ + τ, ⟨by linarith, by linarith⟩, hexp⟩
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Subtype.ext (hexp.symm.trans he'))
    have hτ' : Real.cos τ = Real.cos (t - μ) := by
      rw [show τ = t - μ + k * (2 * π) by linarith, Real.cos_add_int_mul_two_pi]
    have hlt : Real.cos w < Real.cos (t - μ) := by
      rw [← Real.cos_abs (t - μ)]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _, by rw [abs_le]; constructor <;> linarith [ht.1,
          ht.2]⟩
        ⟨hw0.le, hwπ.le⟩ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [← hτ', ← hre, ← sub_pos, him'] at hlt
    exact absurd ((div_pos_iff_of_pos_right hden).1 hlt)
      (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg _)))

variable {V D : Type*} (G : SphereGraph V D) [Finite V] [Finite D]

/-- A region with one corner of a drawing whose vertices are the meridian discs of radius one half
of a tube: a disc that meets these meridian discs exactly in its lower half circle, with the open
upper half circle on the arc from the corner and the open lower one in the open corner. -/
theorem exists_cutOffDisc_free {M : Type*} (hbase : Surjective G.base) {c : D}
    (huniq : ∀ e, G.sector e = G.sector c → e = c) {J : Sphere2 → M} (hJ : Injective J)
    {σ : Circle × ℂ → M} (centre : V → Circle) (side : V → Bool)
    (hcentre : ∀ x w, ‖w‖ ≤ 1 / 2 → σ (x, w) ∈ range J → ∃ v, centre v = x)
    (hchart : ∀ v, ∀ w ∈ ball (0 : ℂ) 2,
      J (G.chart v (mirror (side v) w)) = σ (centre v, w / 2)) :
    ∃ g : ℂ → Sphere2, ContinuousOn g (closedBall 0 1) ∧ InjOn g (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        J (g z) ∈ σ '' (univ ×ˢ closedBall 0 (1 / 2)) ↔ ‖z‖ = 1 ∧ z.im ≤ 0) ∧
      (∀ z, ‖z‖ = 1 → 0 < z.im → g z ∈ G.arc c '' Icc 0 1) ∧
      ∀ z, ‖z‖ = 1 → z.im < 0 → g z ∈ G.cornerPoint c '' Ioo 0 (G.gap c) := by
  have hstep : G.sideStep c = c := huniq _ (G.sector_sideStep c)
  obtain ⟨g, hgc, hgi, hball, hsphere, hang⟩ := G.exists_regionDisc (p := 1) (d := fun _ => c)
    hbase (fun a b _ => Subsingleton.elim a b) (fun _ _ => G.flip_ne c) (fun _ => hstep)
    fun e he => ⟨0, (huniq e he).symm⟩
  obtain ⟨α, β, hα, hβ, hI⟩ := hang 0
  have hrim : g '' sphere 0 1 = G.arc c '' Icc 0 1 ∪ G.corner c :=
    hsphere.trans (iUnion_const _)
  have hrot : G.rotation c = G.flip c := by
    conv_lhs => rw [← hstep, SphereGraph.sideStep_apply, G.rotation.apply_symm_apply]
  have hflip : G.arc (G.flip c) 0 = G.arc c 1 := by rw [G.arc_flip, sub_zero]
  have hgap := (G.gap_mem c).1
  -- the interval is shorter than the circle
  have hlen : max α β < min α β + 2 * π := by
    by_contra! hle
    obtain ⟨x, hx, hgx⟩ := hrim.symm.subset
      (Or.inr ⟨G.gap c / 2, ⟨by linarith, by linarith⟩, rfl⟩)
    obtain ⟨τ, rfl⟩ : ∃ τ, (Circle.exp τ : ℂ) = x :=
      (Circle.exp_surjective ⟨x, hx⟩).imp fun τ hτ => congrArg Subtype.val hτ
    obtain ⟨t, ht, he⟩ : ∃ t ∈ uIcc α β, Circle.exp t = Circle.exp τ :=
      ⟨_, Icc_subset_Icc_right hle (Ico_subset_Icc_self
        (toIcoMod_mem_Ico Real.two_pi_pos _ τ)), by
        rw [← self_sub_toIcoDiv_zsmul Real.two_pi_pos (min α β) τ, zsmul_eq_mul, Circle.exp_sub,
          Circle.exp_int_mul_two_pi, div_one]⟩
    exact G.cornerPoint_notMem_arc c c (hgx ▸ he ▸ hI t ht)
  have hαβ : min α β < max α β := min_lt_max.2 fun h => by
    subst h
    exact zero_ne_one (G.injOn_arc c (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
      (hα.symm.trans hβ))
  obtain ⟨h, hc, hi, hmaps, hlt, hcirc, hup, hlow⟩ := exists_discMap hαβ hlen
  set P : ℝ → Sphere2 := fun t => g (Circle.exp t : ℂ)
  have hsphereP : ∀ t : ℝ, (Circle.exp t : ℂ) ∈ closedBall (0 : ℂ) 1 := fun t => by simp
  set E : Set ℂ := (fun t : ℝ => (Circle.exp t : ℂ)) '' uIcc α β
  -- the interval runs through the whole arc
  have hcover : ∀ x ∈ closedBall (0 : ℂ) 1, g x ∈ G.arc c '' Icc 0 1 → x ∈ E := by
    rintro x hx ⟨u, hu, hug⟩
    have hJc : IsPreconnected (P '' uIcc α β) := isPreconnected_uIcc.image _
      (hgc.comp (by fun_prop) fun t _ => hsphereP t)
    have hcont : ∀ S ⊆ Icc (0 : ℝ) 1, IsCompact S → IsClosed (G.arc c '' S) := fun S hS hS' =>
      (hS'.image_of_continuousOn ((G.continuousOn_arc c).mono hS)).isClosed
    obtain ⟨y, ⟨t, ht, hty⟩, ⟨a, ha, hay⟩, ⟨b, hb, hby⟩⟩ := isPreconnected_closed_iff.1 hJc _ _
      (hcont _ (Icc_subset_Icc_right hu.2) isCompact_Icc)
      (hcont _ (Icc_subset_Icc_left hu.1) isCompact_Icc)
      (by
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨v, hv, hvP⟩ := hI t ht
        exact (le_total v u).imp (fun h => ⟨v, ⟨hv.1, h⟩, hvP⟩) fun h => ⟨v, ⟨h, hv.2⟩, hvP⟩)
      ⟨_, ⟨α, left_mem_uIcc, hα⟩, 0, ⟨le_rfl, hu.1⟩, rfl⟩
      ⟨_, ⟨β, right_mem_uIcc, hβ⟩, 1, ⟨hu.2, le_rfl⟩, rfl⟩
    obtain rfl := G.injOn_arc c (Icc_subset_Icc_right hu.2 ha) (Icc_subset_Icc_left hu.1 hb)
      (hay.trans hby.symm)
    obtain rfl : a = u := le_antisymm ha.2 hb.1
    exact ⟨t, ht, (hgi hx (hsphereP t) (hug.symm.trans (hay.trans hty.symm))).symm⟩
  have hend : ∀ z, ‖z‖ = 1 → z.im ≤ 0 → h z ∈ E →
      h z = Circle.exp α ∨ h z = Circle.exp β := by
    rintro z hz hzi ⟨t, ht, he⟩
    have hne := fun ht' => hlow z hz hzi t ht' he.symm
    rcases le_total α β with hle | hle <;> simp only [uIcc, hle, min_eq_left, max_eq_right,
      min_eq_right, max_eq_left, mem_Icc, mem_Ioo] at ht hne
    · rcases ht.1.eq_or_lt with h' | h'
      · exact Or.inl (by rw [← he, h'])
      · exact Or.inr (by rw [← he, le_antisymm ht.2 (not_lt.1 fun h'' => hne ⟨h', h''⟩)])
    · rcases ht.1.eq_or_lt with h' | h'
      · exact Or.inr (by rw [← he, h'])
      · exact Or.inl (by rw [← he, le_antisymm ht.2 (not_lt.1 fun h'' => hne ⟨h', h''⟩)])
  -- the ends of the half circles go to the ends of the interval
  have hγ : MapsTo (fun s : ℝ => h (Complex.exp (s * Complex.I))) (Icc 0 π) E := by
    have hEc : IsClosed E :=
      (isCompact_uIcc.image (continuous_subtype_val.comp Circle.exp.continuous)).isClosed
    have hmap : MapsTo (fun s : ℝ => h (Complex.exp (s * Complex.I))) (Ioo 0 π) E := fun s hs => by
      obtain ⟨t, ht, he⟩ := hup _ (Complex.norm_exp_ofReal_mul_I s) (by
        rw [Complex.exp_ofReal_mul_I_im]
        exact Real.sin_pos_of_mem_Ioo hs)
      exact ⟨t, Ioo_subset_Icc_self ht, he.symm⟩
    have := hmap.closure_of_continuousOn (by
      rw [closure_Ioo Real.pi_ne_zero.symm]
      exact hc.comp (by fun_prop) fun s _ =>
        mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le)
    rwa [closure_Ioo Real.pi_ne_zero.symm, hEc.closure_eq] at this
  have h1 := hend 1 (by simp) (by simp) (by
    simpa using hγ (left_mem_Icc.2 Real.pi_pos.le))
  have h2 := hend (-1) (by simp) (by simp) (by
    simpa [Complex.exp_pi_mul_I] using hγ (right_mem_Icc.2 Real.pi_pos.le))
  have hcorner : ∀ z, ‖z‖ = 1 → z.im < 0 → g (h z) ∈ G.cornerPoint c '' Ioo 0 (G.gap c) := by
    intro z hz hzi
    have hzb : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    have hnot : g (h z) ∉ G.arc c '' Icc 0 1 := fun hmem => by
      have h3 := hend z hz hzi.le (hcover _ (hmaps hzb) hmem)
      have e1 : z ≠ 1 := fun e => by simp [e] at hzi
      have e2 : z ≠ -1 := fun e => by simp [e] at hzi
      have h12 : h 1 ≠ h (-1) := fun e => by
        have := congrArg Complex.re (hi (by simp) (by simp) e)
        norm_num at this
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
        first
        | exact h12 (h1.trans h2.symm)
        | exact e1 (hi hzb (by simp) (h3.trans h1.symm))
        | exact e2 (hi hzb (by simp) (h3.trans h2.symm))
    rcases hrim.subset (mem_image_of_mem g (mem_sphere_zero_iff_norm.2 (hcirc z hz))) with hm | hm
    · exact absurd hm hnot
    obtain ⟨φ, hφ, hφe⟩ := hm
    refine ⟨φ, ⟨hφ.1.lt_of_ne fun h0 => hnot ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩,
      hφ.2.lt_of_ne fun hg => hnot ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩⟩, hφe⟩
    · rw [← G.cornerPoint_zero, h0]; exact hφe
    · rw [← hflip, ← hrot, ← G.cornerPoint_gap, ← hg]; exact hφe
  refine ⟨g ∘ h, hgc.comp hc hmaps, hgi.comp hi hmaps, fun z hz => ⟨?_, ?_⟩,
    fun z hz hpos => ?_, hcorner⟩
  · rintro ⟨⟨x, w⟩, ⟨-, hw⟩, he⟩
    rw [mem_closedBall_zero_iff] at hw
    obtain ⟨v, rfl⟩ := hcentre x w hw ⟨g (h z), he.symm⟩
    have hw2 : 2 * w ∈ ball (0 : ℂ) 2 := by simp; linarith
    have hgz : g (h z) = G.chart v (mirror (side v) (2 * w)) :=
      hJ (he.symm.trans (by rw [hchart v _ hw2, mul_div_cancel_left₀ w two_ne_zero]))
    have hcl : mirror (side v) (2 * w) ∈ closedBall (0 : ℂ) 1 := by simp; linarith
    have hz1 : ‖z‖ = 1 := (mem_closedBall_zero_iff.1 hz).lt_or_eq.resolve_left fun hl =>
      connectedComponentIn_subset _ _
        (hball.subset (mem_image_of_mem g (mem_ball_zero_iff.2 (hlt z hl))))
        (hgz ▸ Or.inl (mem_iUnion.2 ⟨v, _, hcl, rfl⟩))
    refine ⟨hz1, not_lt.1 fun hpos => ?_⟩
    obtain ⟨t, ht, hte⟩ := hup z hz1 hpos
    obtain ⟨u, hu, hug⟩ := hI t (Ioo_subset_Icc_self ht)
    rw [← hte, hgz] at hug
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · have he' : h z = Circle.exp α := hgi (hmaps hz) (hsphereP α)
        (by rw [hgz, ← hug, ← h0]; exact hα.symm)
      rcases h1 with e | e <;> rcases h2 with e' | e' <;>
        first
        | (have := hi hz (by simp) (he'.trans e.symm); simp [this] at hpos)
        | (have := hi hz (by simp) (he'.trans e'.symm); simp [this] at hpos)
        | (have := congrArg Complex.re (hi (by simp) (by simp) (e.trans e'.symm));
           norm_num at this)
    rcases eq_or_lt_of_le hu.2 with h3 | h3
    · have he' : h z = Circle.exp β := hgi (hmaps hz) (hsphereP β)
        (by rw [hgz, ← hug, h3]; exact hβ.symm)
      rcases h1 with e | e <;> rcases h2 with e' | e' <;>
        first
        | (have := hi hz (by simp) (he'.trans e.symm); simp [this] at hpos)
        | (have := hi hz (by simp) (he'.trans e'.symm); simp [this] at hpos)
        | (have := congrArg Complex.re (hi (by simp) (by simp) (e.trans e'.symm));
           norm_num at this)
    exact (G.eq_of_arc_mem ⟨h0, h3⟩).1 v ⟨_, hcl, hug.symm⟩
  · rintro ⟨hz1, hneg⟩
    have hdisc : g (h z) ∈ G.chart (G.base c) '' sphere 0 1 := by
      have hφ : ∀ φ, G.cornerPoint c φ ∈ G.chart (G.base c) '' sphere 0 1 := fun φ =>
        ⟨_, mem_sphere_zero_iff_norm.2 (G.norm_cornerPoint c φ), rfl⟩
      rcases hneg.eq_or_lt with h0 | h0
      · have hzpm : z = 1 ∨ z = -1 := by
          have hsq := Complex.normSq_eq_norm_sq z
          rw [hz1, Complex.normSq_apply, h0] at hsq
          rcases mul_self_eq_one_iff.1 (show z.re * z.re = 1 by linarith) with e | e
          · exact Or.inl (Complex.ext e h0)
          · exact Or.inr (Complex.ext (by simpa using e) (by simpa using h0))
        have hends : h z = Circle.exp α ∨ h z = Circle.exp β := by
          rcases hzpm with rfl | rfl
          exacts [h1, h2]
        rcases hends with e | e <;> rw [e]
        · rw [hα, ← G.cornerPoint_zero]; exact hφ 0
        · rw [hβ, ← hflip, ← hrot, ← G.cornerPoint_gap]; exact hφ _
      · obtain ⟨φ, -, hφe⟩ := hcorner z hz1 h0
        exact hφe ▸ hφ φ
    obtain ⟨u, hu, hgu⟩ := hdisc
    rw [mem_sphere_zero_iff_norm] at hu
    refine ⟨(centre (G.base c), mirror (side (G.base c)) u / 2), ⟨mem_univ _, ?_⟩, ?_⟩
    · simp [hu]
    · rw [← hchart _ _ (by simp [hu]), mirror_mirror, hgu, comp_apply]
  · obtain ⟨t, ht, he⟩ := hup z hz hpos
    obtain ⟨u, hu, hug⟩ := hI t (Ioo_subset_Icc_self ht)
    exact ⟨u, hu, hug.trans (congrArg g he.symm)⟩

end Canon.SpherePair

end
