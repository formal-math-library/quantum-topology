/-
The outer piece of a pretzel cover squeezed away from the cores of the solid tori.
-/
import Canon.Lemmas.Knot.PretzelCover.Space

/-!
# The squeezed outer piece

In the end of a gadget a leg covers a whole solid torus, the centre only what is outside its
core.  The squeeze moves the point of radius `r` in a disc to the radius `1 / √(1 + (1 - r)²)`,
between `1 / √2` and `1`, and fixes the points outside the discs; it is continuous and injective.

## Main definitions and results

* `CassonGordon.squeezeRadius`, `CassonGordon.squeeze`, `CassonGordon.squeezedOuter`.
* `CassonGordon.squeeze_disc`, `CassonGordon.squeeze_injOn`, `CassonGordon.continuousOn_squeeze`.
-/

open Set Function Topology Real Knot.PretzelCover

noncomputable section

namespace CassonGordon

/-- The radius after the squeeze. -/
def squeezeRadius (r : ℝ) : ℝ := 1 / √(1 + (1 - r) ^ 2)

theorem squeezeRadius_one : squeezeRadius 1 = 1 := by norm_num [squeezeRadius]

theorem squeezeRadius_pos (r : ℝ) : 0 < squeezeRadius r := by
  unfold squeezeRadius
  positivity

theorem squeezeRadius_le_one (r : ℝ) : squeezeRadius r ≤ 1 := by
  rw [squeezeRadius, div_le_one (by positivity)]
  exact one_le_sqrt.2 (by linarith [sq_nonneg (1 - r)])

theorem squeezeRadius_lt_one {r : ℝ} (hr : r < 1) : squeezeRadius r < 1 := by
  rw [squeezeRadius, div_lt_one (by positivity), lt_sqrt zero_le_one]
  nlinarith

theorem squeezeRadius_injOn : InjOn squeezeRadius (Iic 1) := fun r hr s hs h => by
  rw [mem_Iic] at hr hs
  simp only [squeezeRadius, one_div, inv_inj] at h
  rw [sqrt_inj (by positivity) (by positivity), add_right_inj,
    sq_eq_sq₀ (by linarith) (by linarith)] at h
  linarith

/-- The radius `|z₁| / √(1 + |z₁|²)` of a point of a leg is the squeeze of `1 - |z₁|⁻¹`. -/
theorem squeezeRadius_one_sub_inv {s : ℝ} (hs : 0 < s) :
    squeezeRadius (1 - s⁻¹) = s / √(1 + s ^ 2) := by
  rw [squeezeRadius, sub_sub_cancel,
    show (1 : ℝ) + s⁻¹ ^ 2 = (1 + s ^ 2) / s ^ 2 by field_simp; ring,
    sqrt_div (by positivity), sqrt_sq hs.le, one_div_div]

variable (σ : ℝ)

/-- The scaling of a disc coordinate. -/
def squeezeCoord (w : ℂ) : ℂ := (squeezeRadius ‖w‖ / ‖w‖ : ℝ) * w

theorem norm_squeezeCoord {w : ℂ} (hw : w ≠ 0) : ‖squeezeCoord w‖ = squeezeRadius ‖w‖ := by
  have h := norm_pos_iff.2 hw
  rw [squeezeCoord, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (squeezeRadius_pos _).le h.le), div_mul_cancel₀ _ h.ne']

open Classical in
/-- **The squeeze.** -/
def squeeze (q : ℂ × ℝ) : ℂ × ℝ :=
  if h : ∃ i, discRadius σ i q < 1 then disc σ h.choose (squeezeCoord (discCoord σ h.choose q))
  else q

variable {σ} (hσ : 0 < σ) (hσ1 : σ < 1)
include hσ hσ1

/-- **The squeeze in a disc.** -/
theorem squeeze_disc (i : Fin 3) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    squeeze σ (disc σ i w) = disc σ i (squeezeCoord w) := by
  have hn := discRadius_disc hσ hσ1 i hw
  have hs := disc_mem_sphereTwo hσ hσ1 i hw
  rcases hw.lt_or_eq with hlt | heq
  · have h : ∃ j, discRadius σ j (disc σ i w) < 1 := ⟨i, hn.trans_lt hlt⟩
    rw [squeeze, dif_pos h]
    have hj : h.choose = i := by
      by_contra hne
      exact h.choose_spec.ne
        (discRadius_eq_one_of_lt hσ hσ1 (Ne.symm hne) hs (hn.trans_lt hlt))
    rw [hj, discCoord_disc hσ hσ1 i hw]
  · have h : ¬ ∃ j, discRadius σ j (disc σ i w) < 1 := fun ⟨j, hj⟩ => by
      rcases eq_or_ne j i with rfl | hji
      · exact hj.ne (hn.trans heq)
      · have hm : ∀ t ∈ Icc (0 : ℝ) 1, ‖(t : ℂ) * w‖ ≤ 1 := fun t ht => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, heq, mul_one]
          exact ht.2
        have hd : Continuous fun t : Icc (0 : ℝ) 1 => discRadius σ j (disc σ i ((t : ℝ) * w)) :=
          (continuous_discRadius hσ hσ1 j).comp (f := fun t : Icc (0 : ℝ) 1 =>
            (⟨disc σ i ((t : ℝ) * w), disc_mem_sphereTwo hσ hσ1 i (hm t t.2)⟩ : sphereTwo)) (by
              refine Continuous.subtype_mk ?_ _
              unfold disc discLongitude
              fun_prop)
        have hev : ∀ᶠ t : Icc (0 : ℝ) 1 in 𝓝 ⟨1, right_mem_Icc.2 zero_le_one⟩,
            discRadius σ j (disc σ i ((t : ℝ) * w)) < 1 :=
          (hd.continuousAt.eventually_lt continuousAt_const (by simpa using hj))
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
        let t : ℝ := max 0 (1 - ε / 2)
        have ht : t ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (by linarith)⟩
        have ht1 : t < 1 := max_lt zero_lt_one (by linarith)
        have hlt := hball (y := ⟨t, ht⟩) (by
          show |t - 1| < ε
          rw [abs_sub_comm, abs_of_pos (by linarith)]
          linarith [le_max_right (0 : ℝ) (1 - ε / 2)])
        refine hlt.ne (discRadius_eq_one_of_lt hσ hσ1 hji.symm
          (disc_mem_sphereTwo hσ hσ1 i (hm t ht)) ?_)
        rw [discRadius_disc hσ hσ1 i (hm t ht), norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1, heq, mul_one]
        exact ht1
    rw [squeeze, dif_neg h, squeezeCoord, heq, squeezeRadius_one, div_one, Complex.ofReal_one,
      one_mul]

omit hσ hσ1 in
/-- The squeeze fixes the points outside the discs. -/
theorem squeeze_of_forall {q : ℂ × ℝ} (h : ∀ i, 1 ≤ discRadius σ i q) : squeeze σ q = q :=
  dif_neg fun ⟨i, hi⟩ => (not_lt.2 (h i)) hi

/-- The radius after the squeeze. -/
theorem discRadius_squeeze {q : ℂ × ℝ} (hq : q ∈ sphereTwo) (i : Fin 3)
    (h0 : discRadius σ i q ≠ 0) :
    discRadius σ i (squeeze σ q) = squeezeRadius (discRadius σ i q) := by
  rcases (discRadius_le_one σ i q).lt_or_eq with hlt | heq
  · have hn := norm_discCoord hσ hσ1 hq hlt
    have hw : discCoord σ i q ≠ 0 := norm_ne_zero_iff.1 (hn ▸ h0)
    rw [← disc_discCoord hσ hq (i := i), squeeze_disc hσ hσ1 i (hn.trans_le hlt.le),
      discRadius_disc hσ hσ1 i ((norm_squeezeCoord hw).trans_le (squeezeRadius_le_one _)),
      norm_squeezeCoord hw, discRadius_disc hσ hσ1 i (hn.trans_le hlt.le)]
  · rw [heq, squeezeRadius_one]
    by_cases h : ∀ j, 1 ≤ discRadius σ j q
    · rw [squeeze_of_forall h, heq]
    · simp only [not_forall, not_le] at h
      obtain ⟨j, hj⟩ := h
      have hji : j ≠ i := fun e => hj.ne (e ▸ heq)
      have hn := norm_discCoord hσ hσ1 hq hj
      rw [← disc_discCoord hσ hq (i := j), squeeze_disc hσ hσ1 j (hn.trans_le hj.le)]
      rcases eq_or_ne (discCoord σ j q) 0 with hw | hw
      · rw [hw, show squeezeCoord 0 = 0 from mul_zero _, ← hw, disc_discCoord hσ hq, heq]
      · refine discRadius_eq_one_of_lt hσ hσ1 hji (disc_mem_sphereTwo hσ hσ1 j
          ((norm_squeezeCoord hw).trans_le (squeezeRadius_le_one _))) ?_
        rw [discRadius_disc hσ hσ1 j ((norm_squeezeCoord hw).trans_le (squeezeRadius_le_one _)),
          norm_squeezeCoord hw]
        exact squeezeRadius_lt_one (hn.trans_lt hj)

/-- The squeezed point is on the sphere, off the centres. -/
theorem squeeze_mem {q : ℂ × ℝ} (hq : q ∈ sphereTwo) (h : ∀ i, discRadius σ i q ≠ 0) :
    squeeze σ q ∈ sphereTwo ∧ ∀ i, discRadius σ i (squeeze σ q) ≠ 0 := by
  refine ⟨?_, fun i => by
    rw [discRadius_squeeze hσ hσ1 hq i (h i)]; exact (squeezeRadius_pos _).ne'⟩
  by_cases h' : ∀ j, 1 ≤ discRadius σ j q
  · rwa [squeeze_of_forall h']
  · simp only [not_forall, not_le] at h'
    obtain ⟨j, hj⟩ := h'
    have hn := norm_discCoord hσ hσ1 hq hj
    rw [← disc_discCoord hσ hq (i := j), squeeze_disc hσ hσ1 j (hn.trans_le hj.le)]
    exact disc_mem_sphereTwo hσ hσ1 j
      ((norm_squeezeCoord (norm_ne_zero_iff.1 (hn ▸ h j))).trans_le (squeezeRadius_le_one _))

/-- The squeeze is injective off the centres. -/
theorem squeeze_injOn : InjOn (squeeze σ) {q | q ∈ sphereTwo ∧ ∀ i, discRadius σ i q ≠ 0} := by
  rintro q ⟨hq, h⟩ q' ⟨hq', h'⟩ e
  have hr : ∀ i, discRadius σ i q = discRadius σ i q' := fun i =>
    squeezeRadius_injOn (discRadius_le_one σ i q) (discRadius_le_one σ i q') (by
      rw [← discRadius_squeeze hσ hσ1 hq i (h i), e, discRadius_squeeze hσ hσ1 hq' i (h' i)])
  by_cases hout : ∀ j, 1 ≤ discRadius σ j q
  · rw [squeeze_of_forall hout, squeeze_of_forall fun j => hr j ▸ hout j] at e
    exact e
  · simp only [not_forall, not_le] at hout
    obtain ⟨j, hj⟩ := hout
    have hn := norm_discCoord hσ hσ1 hq hj
    have hn' := norm_discCoord hσ hσ1 hq' (hr j ▸ hj)
    have hw : discCoord σ j q ≠ 0 := norm_ne_zero_iff.1 (hn ▸ h j)
    have hw' : discCoord σ j q' ≠ 0 := norm_ne_zero_iff.1 (hn' ▸ h' j)
    rw [← disc_discCoord hσ hq (i := j), ← disc_discCoord hσ hq' (i := j)] at e ⊢
    rw [squeeze_disc hσ hσ1 j (hn.trans_le hj.le),
      squeeze_disc hσ hσ1 j (hn'.trans_le (hr j ▸ hj.le))] at e
    have e2 := disc_injective hσ hσ1 j ((norm_squeezeCoord hw).trans_le (squeezeRadius_le_one _))
      ((norm_squeezeCoord hw').trans_le (squeezeRadius_le_one _)) e
    rw [squeezeCoord, squeezeCoord, hn, hn', ← hr j] at e2
    have hc : ((squeezeRadius (discRadius σ j q) / discRadius σ j q : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (div_ne_zero (squeezeRadius_pos _).ne' (h j))
    rw [mul_left_cancel₀ hc e2]

/-- The squeeze is continuous off the centres. -/
theorem continuousOn_squeeze :
    ContinuousOn (squeeze σ) {q | q ∈ sphereTwo ∧ ∀ i, discRadius σ i q ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  set S := {q : ℂ × ℝ | q ∈ sphereTwo ∧ ∀ i, discRadius σ i q ≠ 0}
  let out : Set S := {x | ∀ i, 1 ≤ discRadius σ i (x : ℂ × ℝ)}
  let ins : Fin 3 → Set S := fun i => {x | (x : ℂ × ℝ) ∈ disc σ i '' Metric.closedBall 0 1}
  have hr : ∀ i, Continuous fun x : S => discRadius σ i (x : ℂ × ℝ) := fun i =>
    (continuous_discRadius hσ hσ1 i).comp
      (f := fun x : S => (⟨(x : ℂ × ℝ), x.2.1⟩ : sphereTwo)) (continuous_subtype_val.subtype_mk _)
  have hdisc : ∀ i, ContinuousOn (disc σ i) (Metric.closedBall 0 1) := fun i => by
    unfold disc discLongitude
    fun_prop
  have hclosed : ∀ i, IsClosed (ins i) := fun i =>
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hdisc i)).isClosed.preimage
      continuous_subtype_val
  have hcoord : ∀ i, ContinuousOn (fun x : S => discCoord σ i (x : ℂ × ℝ)) (ins i) := fun i => by
    intro x hx
    obtain ⟨w, hw, hwx⟩ := hx
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    have hne : (x : ℂ × ℝ).1 * (starRingEnd ℂ) (bandDirection i : ℂ) ∈ Complex.slitPlane := by
      rw [← hwx]
      have h' : (σ * w.im) ^ 2 < 1 :=
        (sq_lt_one_iff_abs_lt_one _).2 (abs_mul_im_lt_one hσ hσ1 hw)
      have hre : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans hw
      have harg : Complex.arg ((disc σ i w).1 * (starRingEnd ℂ) (bandDirection i : ℂ)) = w.re :=
        congrArg Complex.re (discCoord_disc hσ hσ1 i hw)
      refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero (fst_disc_ne_zero hσ hσ1 i hw)
        ((map_ne_zero (starRingEnd ℂ)).2 (Circle.coe_ne_zero _))⟩
      rw [harg]
      linarith [(abs_le.1 hre).2, pi_gt_three]
    have h1 : ContinuousAt
        (fun x : S => Complex.arg ((x : ℂ × ℝ).1 * (starRingEnd ℂ) (bandDirection i : ℂ))) x :=
      ContinuousAt.comp' (Complex.continuousAt_arg hne) (by fun_prop)
    have h2 : ContinuousAt (fun x : S => (x : ℂ × ℝ).2 / σ) x := by fun_prop
    exact (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      (h1.prodMk h2)).continuousWithinAt.congr (fun _ _ => Complex.ext rfl rfl)
        (Complex.ext rfl rfl)
  refine LocallyFinite.continuous (f := fun o : Option (Fin 3) => o.elim out ins)
    (locallyFinite_of_finite _) ?_ ?_ ?_
  · refine eq_univ_of_forall fun x => ?_
    by_cases h : ∀ i, 1 ≤ discRadius σ i (x : ℂ × ℝ)
    · exact mem_iUnion.2 ⟨none, h⟩
    · simp only [not_forall, not_le] at h
      obtain ⟨i, hi⟩ := h
      refine mem_iUnion.2 ⟨some i, discCoord σ i x, ?_, disc_discCoord hσ x.2.1⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_discCoord hσ hσ1 x.2.1 hi]
      exact hi.le
  · rintro (_ | i)
    · show IsClosed out
      simp only [out, Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (hr i)
    · exact hclosed i
  · rintro (_ | i)
    · exact continuous_subtype_val.continuousOn.congr fun x hx => squeeze_of_forall hx
    · have hpos : ∀ x ∈ ins i, discCoord σ i (x : ℂ × ℝ) ≠ 0 ∧
          ‖discCoord σ i (x : ℂ × ℝ)‖ ≤ 1 ∧
          squeeze σ (x : ℂ × ℝ) = disc σ i (squeezeCoord (discCoord σ i (x : ℂ × ℝ))) := by
        rintro x ⟨w, hw, hwx⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        rw [← hwx, discCoord_disc hσ hσ1 i hw]
        refine ⟨fun h0 => x.2.2 i ?_, hw, squeeze_disc hσ hσ1 i hw⟩
        rw [← hwx, discRadius_disc hσ hσ1 i hw, h0, norm_zero]
      have hn : ContinuousOn (fun x : S => ‖discCoord σ i (x : ℂ × ℝ)‖) (ins i) := (hcoord i).norm
      have hs : ContinuousOn (fun x : S => squeezeCoord (discCoord σ i (x : ℂ × ℝ))) (ins i) := by
        refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul (hcoord i)
        refine ContinuousOn.div ?_ hn fun x hx => norm_ne_zero_iff.2 (hpos x hx).1
        exact (continuous_const.div (by fun_prop) fun r => by positivity :
          Continuous squeezeRadius).comp_continuousOn hn
      refine ((hdisc i).comp hs fun x hx => ?_).congr fun x hx => (hpos x hx).2.2
      rw [Metric.mem_closedBall, dist_zero_right, norm_squeezeCoord (hpos x hx).1]
      exact squeezeRadius_le_one _

/-- The squeezed point of the outer piece over a point of the sphere off the centres and a point
of the circle. -/
def squeezedOuter (p : Fin 3 → ℤ) (q : ℂ × ℝ) (h : q ∈ sphereTwo ∧ ∀ i, discRadius σ i q ≠ 0)
    (u : Circle) : space σ p :=
  outerChart σ p ⟨(⟨squeeze σ q, (squeeze_mem hσ hσ1 h.1 h.2).1⟩, u),
    (squeeze_mem hσ hσ1 h.1 h.2).2⟩

/-- The squeezed outer piece is a faithful picture of the outer piece. -/
theorem squeezedOuter_inj {p : Fin 3 → ℤ} {q q' : ℂ × ℝ}
    {h : q ∈ sphereTwo ∧ ∀ i, discRadius σ i q ≠ 0}
    {h' : q' ∈ sphereTwo ∧ ∀ i, discRadius σ i q' ≠ 0} {u u' : Circle}
    (e : squeezedOuter hσ hσ1 p q h u = squeezedOuter hσ hσ1 p q' h' u') : q = q' ∧ u = u' := by
  have := congrArg Subtype.val ((isOpenEmbedding_outerChart hσ hσ1).injective e)
  obtain ⟨h1, h2⟩ := Prod.mk.inj this
  exact ⟨squeeze_injOn hσ hσ1 h h' (congrArg Subtype.val h1), h2⟩

/-- The squeezed outer piece depends continuously on its coordinates. -/
theorem continuous_squeezedOuter (p : Fin 3 → ℤ) {X : Type*} [TopologicalSpace X] {f : X → ℂ × ℝ}
    {g : X → Circle} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, f x ∈ sphereTwo ∧ ∀ i, discRadius σ i (f x) ≠ 0) :
    Continuous fun x => squeezedOuter hσ hσ1 p (f x) (h x) (g x) :=
  (isOpenEmbedding_outerChart hσ hσ1).continuous.comp
    ((((continuousOn_squeeze hσ hσ1).comp_continuous hf h).subtype_mk _).prodMk hg |>.subtype_mk _)

end CassonGordon

end
