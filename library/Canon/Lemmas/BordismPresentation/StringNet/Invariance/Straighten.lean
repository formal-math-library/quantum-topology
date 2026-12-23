import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Isotopy

/-!
# Turning the first stretch of a leg

Near a point of the sides of the square the distance to the sides is linear on each ray, so a
multiple of it in a fixed direction turns rays into rays.  In small steps this turns any inward
ray into any other by a linked move of a small box.

## Main results

* `BordismPresentation.StringNets.exists_linked_turn`: the turn of a ray.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Function
open _root_.BordismPresentation.StringNet
open scoped Manifold NNReal

universe w s v u

/-- The distance to the sides is at least the weighted mean on a segment of the square. -/
theorem combo_le_rimDist {x y : ℂ} (hx : x ∈ openUnitSquare) (hy : y ∈ openUnitSquare) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) * rimDist x + t * rimDist y ≤ rimDist ((1 - t) • x + t • y) := by
  obtain ⟨a1, a2, a3, a4⟩ := rimDist_le_of_pos hx
  obtain ⟨b1, b2, b3, b4⟩ := rimDist_le_of_pos hy
  have h0 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  refine le_max_of_le_right (le_min (le_min ?_ ?_) (le_min ?_ ?_)) <;>
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
    nlinarith [mul_le_mul_of_nonneg_left a1 h0, mul_le_mul_of_nonneg_left a2 h0,
      mul_le_mul_of_nonneg_left a3 h0, mul_le_mul_of_nonneg_left a4 h0,
      mul_le_mul_of_nonneg_left b1 ht.1, mul_le_mul_of_nonneg_left b2 ht.1,
      mul_le_mul_of_nonneg_left b3 ht.1, mul_le_mul_of_nonneg_left b4 ht.1]

/-- The distance to the sides is linear for a short time along a ray from a side into the
square. -/
theorem exists_rimDist_ray {w d : ℂ} (hw : w ∈ unitSquare) (hw' : w ∉ openUnitSquare) {δ : ℝ}
    (hδ : 0 < δ) (hd : ∀ s ∈ Ioc (0 : ℝ) δ, w + s • d ∈ openUnitSquare) :
    ∃ κ > (0 : ℝ), ∀ᶠ s : ℝ in 𝓝[>] 0, rimDist (w + s • d) = s * κ := by
  -- the smallest of two functions linear at the start is linear at the start
  have hmin : ∀ {p q : ℝ → ℝ}, (∃ a b : ℝ, 0 ≤ a ∧ ∀ᶠ s in 𝓝[>] 0, p s = a + s * b) →
      (∃ a b : ℝ, 0 ≤ a ∧ ∀ᶠ s in 𝓝[>] 0, q s = a + s * b) →
      ∃ a b : ℝ, 0 ≤ a ∧ ∀ᶠ s in 𝓝[>] 0, min (p s) (q s) = a + s * b := by
    rintro p q ⟨a, b, ha, hp⟩ ⟨a', b', ha', hq⟩
    rcases lt_trichotomy a a' with hlt | rfl | hgt
    · refine ⟨a, b, ha, ?_⟩
      filter_upwards [hp, hq,
          ((by fun_prop : Continuous fun s : ℝ => a' + s * b' - (a + s * b)).tendsto'
        0 _ rfl).mono_left nhdsWithin_le_nhds |>.eventually (eventually_gt_nhds
          (show (0 : ℝ) < a' + 0 * b' - (a + 0 * b) by linarith))] with s h1 h2 h3
      rw [h1, h2, min_eq_left (by linarith)]
    · refine ⟨a, min b b', ha, ?_⟩
      filter_upwards [hp, hq, self_mem_nhdsWithin] with s h1 h2 (hs : 0 < s)
      rw [h1, h2, min_add_add_left, mul_min_of_nonneg _ _ hs.le]
    · refine ⟨a', b', ha', ?_⟩
      filter_upwards [hp, hq,
          ((by fun_prop : Continuous fun s : ℝ => a + s * b - (a' + s * b')).tendsto'
        0 _ rfl).mono_left nhdsWithin_le_nhds |>.eventually (eventually_gt_nhds
          (show (0 : ℝ) < a + 0 * b - (a' + 0 * b') by linarith))] with s h1 h2 h3
      rw [h1, h2, min_eq_right (by linarith)]
  obtain ⟨⟨w1, w2⟩, w3, w4⟩ := hw
  obtain ⟨a, b, ha, hab⟩ := hmin (hmin ⟨w.re, d.re, w1, Eventually.of_forall fun s => rfl⟩
      ⟨1 - w.re, -d.re, by linarith, Eventually.of_forall fun s => rfl⟩)
    (hmin ⟨w.im, d.im, w3, Eventually.of_forall fun s => rfl⟩
      ⟨1 - w.im, -d.im, by linarith, Eventually.of_forall fun s => rfl⟩)
  have heq : ∀ᶠ s in 𝓝[>] (0 : ℝ), rimDist (w + s • d) = a + s * b := by
    filter_upwards [hab, Ioo_mem_nhdsGT hδ] with s hs hsI
    rw [← hs]
    have hpos := rimDist_pos_iff.2 (hd s (Ioo_subset_Ioc_self hsI))
    rw [rimDist] at hpos ⊢
    rw [max_eq_right (le_of_lt ((lt_max_iff.1 hpos).resolve_left (lt_irrefl _)))]
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      mul_neg]
    rw [sub_add_eq_sub_sub, sub_add_eq_sub_sub]
    rfl
  -- the function vanishes on the side
  have ha0 : a = 0 := by
    have h1 : Tendsto (fun s : ℝ => rimDist (w + s • d)) (𝓝[>] 0) (𝓝 0) :=
      ((isTameFun_rimDist.continuous.comp
          (by fun_prop : Continuous fun s : ℝ => w + s • d)).tendsto'
        0 0 (by simpa using rimDist_eq_zero_of_notMem hw')).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s : ℝ => rimDist (w + s • d)) (𝓝[>] 0) (𝓝 a) :=
      (((by fun_prop : Continuous fun s : ℝ => a + s * b).tendsto' 0 a (by simp)).mono_left
        nhdsWithin_le_nhds).congr' (heq.mono fun s hs => hs.symm)
    exact tendsto_nhds_unique h2 h1
  subst ha0
  refine ⟨b, ?_, by simpa using heq⟩
  obtain ⟨s, ⟨hs, hsI⟩⟩ := (heq.and (Ioo_mem_nhdsGT hδ)).exists
  have hpos := rimDist_pos_iff.2 (hd s (Ioo_subset_Ioc_self hsI))
  rw [hs, zero_add] at hpos
  exact pos_of_mul_pos_right hpos hsI.1.le

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  [T2Space S] {σ : SurfaceOrientation S} {M : Type w} {P : Set S} {h : ℂ → S}

/-- **An inward ray is turned into another by a linked move of a small box.** -/
theorem exists_linked_turn (hd : IsEmbeddedDisc σ univ h) (hP : P.Finite)
    {s : ColouredGraph C σ Pᶜ → M} (hinv : IsMoveInvariant σ P h s) (G : ColouredGraph C σ Pᶜ)
    {F₀ : ℂ ≃ₜ ℂ} (hF₀ : IsPlaneAut F₀) {w d e : ℂ} (hw : w ∈ unitSquare)
    (hw' : w ∉ openUnitSquare) {δ : ℝ} (hδ : 0 < δ)
    (hdin : ∀ s ∈ Ioc (0 : ℝ) δ, w + s • d ∈ openUnitSquare)
    (hein : ∀ s ∈ Ioc (0 : ℝ) δ, w + s • e ∈ openUnitSquare) {R : ℝ} (hR : 0 < R)
    (hvert : ∀ v, ∀ y ∈ unitSquare, discMap h F₀ (G.vertex v) = h y →
      R ≤ boxDist w y ∧ y ∉ punctures h P) :
    ∃ F : ℂ ≃ₜ ℂ, IsPlaneAut F ∧ Linked s h G F₀ (F₀.trans F) ∧
      (∀ x, R ≤ boxDist w x → F x = x) ∧ ∀ᶠ s : ℝ in 𝓝[>] 0, F (w + s • d) = w + s • e := by
  -- the rays between the two
  let dir : ℝ → ℂ := fun t => (1 - t) • d + t • e
  have hcomb : ∀ t s : ℝ, w + s • dir t = (1 - t) • (w + s • d) + t • (w + s • e) := fun t s => by
    simp only [dir]; module
  have hdir : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) δ, w + s • dir t ∈ openUnitSquare :=
    fun t ht s hs => by
      rw [hcomb]
      exact (interior_unitSquare ▸ isPiece_unitSquare.convex.interior) (hdin s hs) (hein s hs)
        (sub_nonneg.2 ht.2) ht.1 (by ring)
  obtain ⟨κd, hκd, hd'⟩ := exists_rimDist_ray hw hw' hδ hdin
  obtain ⟨κe, hκe, he'⟩ := exists_rimDist_ray hw hw' hδ hein
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (4 * ‖e - d‖ / min κd κe))
  have hN0 : (0 : ℝ) < N := one_pos.trans ((le_max_left _ _).trans_lt hN)
  -- the turns are reached one after another
  suffices h : ∀ k : ℕ, k ≤ N → ∃ F : ℂ ≃ₜ ℂ, IsPlaneAut F ∧ Linked s h G F₀ (F₀.trans F) ∧
      (∀ x, R ≤ boxDist w x → F x = x) ∧
      ∀ᶠ s : ℝ in 𝓝[>] 0, F (w + s • d) = w + s • dir (k / N) by
    obtain ⟨F, h1, h2, h3, h4⟩ := h N le_rfl
    refine ⟨F, h1, h2, h3, ?_⟩
    simpa [dir, div_self hN0.ne'] using h4
  intro k
  induction k with
  | zero =>
    exact fun _ => ⟨Homeomorph.refl ℂ, IsPlaneAut.refl, Linked.refl s h G F₀, fun x _ => rfl,
      Eventually.of_forall fun t => by simp [dir]⟩
  | succ k ih =>
    intro hk
    obtain ⟨F, hF, hl, hfix, hev⟩ := ih (Nat.le_of_succ_le hk)
    have ht : (k / N : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hN0).2 (by exact_mod_cast Nat.le_of_succ_le hk)⟩
    obtain ⟨κ, hκ, hκr⟩ := exists_rimDist_ray hw hw' hδ (hdir _ ht)
    have hκ0 : min κd κe ≤ κ := by
      obtain ⟨t, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := ((hd'.and he').and hκr).and (Ioo_mem_nhdsGT hδ) |>.exists
      have h5 := combo_le_rimDist (hdin t (Ioo_subset_Ioc_self h4))
        (hein t (Ioo_subset_Ioc_self h4)) ht
      rw [← hcomb, h1, h2, h3] at h5
      refine le_of_mul_le_mul_left (le_trans ?_ h5) h4.1
      have a1 := mul_le_mul_of_nonneg_left (min_le_left κd κe) h4.1.le
      have a2 := mul_le_mul_of_nonneg_left (min_le_right κd κe) h4.1.le
      nlinarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 ht.2),
          mul_le_mul_of_nonneg_left a2 ht.1]
    let v : ℂ := (1 / (N * κ) : ℝ) • (e - d)
    have hv : ‖v‖ ≤ 1 / 4 := by
      simp only [v, norm_smul, Real.norm_eq_abs,
          abs_of_pos (show 0 < 1 / ((N : ℝ) * κ) by positivity)]
      have h1 := ((le_max_right _ _).trans_lt hN).le
      rw [div_le_iff₀ (lt_min hκd hκe)] at h1
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hκ0 hN0.le]
    let T : ℂ → ℝ := fun x => max 0 (R / 4 + -(1 / 4) * boxDist w x)
    have hT : IsTameFun (1 / 4) T := (IsTameFun.const 0).max
      (((isTameFun_boxDist w).const_mul (c := -(1 / 4)) (by norm_num)).const_add _)
    have hT0 : ∀ x, R ≤ boxDist w x → T x = 0 := fun x hx => max_eq_left (by linarith)
    have hcoef : ∀ a : ℝ, |a| ≤ 1 / 4 → IsTameFun (1 / 4) fun x => clampTo (T x) (a * rimDist x) :=
      fun a ha => (isTameFun_rimDist.const_mul (by simpa using ha)).clamp hT
    have hzero : ∀ a x, x ∉ openUnitSquare → clampTo (T x) (a * rimDist x) = 0 := fun a x hx => by
      rw [rimDist_eq_zero_of_notMem hx, mul_zero]
      exact clampTo_of_abs_le (by simp [T])
    obtain ⟨D, hD, hDd, -⟩ := exists_isPlaneAut_disp
      (hcoef _ ((Complex.abs_re_le_norm v).trans hv))
          (hcoef _ ((Complex.abs_im_le_norm v).trans hv))
      (hzero _) (hzero _)
    refine ⟨F.trans D, hF.trans hD, ?_, fun x hx => ?_, ?_⟩
    · refine hl.trans hd hP (hF₀.trans hF) ?_
      refine linked_of_displacement hd hP hinv G (hF₀.trans hF) (hcoef _ ((Complex.abs_re_le_norm
        v).trans hv)) (hcoef _ ((Complex.abs_im_le_norm v).trans hv)) (hzero _) (hzero _)
        (fun i y hy hye p hp => ?_) hDd
      rw [discMap_trans hd hF₀] at hye
      by_cases hq : discMap h F₀ (G.vertex i) ∈ h '' unitSquare
      · obtain ⟨y₀, hy₀, hy₀e⟩ := hq
        obtain ⟨hfar, hnp⟩ := hvert i y₀ hy₀ hy₀e.symm
        rw [← hy₀e, discMap_apply hd _ hy₀, hfix _ hfar] at hye
        obtain rfl := hd.injOn hy₀ hy hye
        simp only [hT0 _ hfar, clampTo_zero_left, abs_zero, max_self]
        refine (boxDist_nonneg p y₀).lt_of_ne fun e0 => hnp ?_
        rwa [dist_le_zero.1 ((dist_le_two_mul_boxDist p y₀).trans (by linarith))]
      · rw [discMap_of_notMem hq] at hye
        exact absurd ⟨y, hy, hye.symm⟩ hq
    · rw [Homeomorph.trans_apply, hfix x hx, hDd]
      simp [disp, hT0 x hx, clampTo_zero_left]
    · have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t * κ ≤ T (w + t • dir (k / N)) := by
        have hc : Continuous fun t : ℝ => T (w + t • dir (k / N)) - t * κ :=
          (hT.continuous.comp (by fun_prop : Continuous fun t : ℝ => w + t • dir (k / N))).sub
            (by fun_prop)
        have hpos : (0 : ℝ) < T w := lt_max_of_lt_right (by simp [boxDist]; linarith)
        filter_upwards [((hc.tendsto' 0 (T w) (by simp)).mono_left nhdsWithin_le_nhds).eventually
          (eventually_gt_nhds hpos)] with t ht
        linarith
      filter_upwards [hev, hκr, hsmall, self_mem_nhdsWithin] with t h1 h2 h3 (h4 : 0 < t)
      rw [Homeomorph.trans_apply, h1, hDd]
      have hb : ∀ a : ℝ, |a| ≤ 1 / 4 → |a * (t * κ)| ≤ T (w + t • dir (k / N)) := fun a ha => by
        rw [abs_mul, abs_of_pos (by positivity : 0 < t * κ)]
        nlinarith [mul_le_mul_of_nonneg_right ha (by positivity : (0 : ℝ) ≤ t * κ)]
      simp only [disp, h2, clampTo_of_abs_le (hb _ ((Complex.abs_re_le_norm v).trans hv)),
        clampTo_of_abs_le (hb _ ((Complex.abs_im_le_norm v).trans hv))]
      apply Complex.ext <;>
        simp only [v, dir, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
          smul_eq_mul, Complex.sub_re, Complex.sub_im, Nat.cast_succ] <;>
        field_simp <;> ring

end BordismPresentation.StringNets
