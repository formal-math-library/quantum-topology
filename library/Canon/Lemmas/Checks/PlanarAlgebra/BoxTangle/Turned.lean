/-
The boxes of an upright drawing are turned.
-/
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Inner
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Pictures
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Pile
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Replace

/-!
# The boxes of an upright drawing are turned

The upright boxes of a drawing are made smaller and are turned until all their marked points are on
top. The strings at the lower edge of a box are led up on its right. This is the way in which a list
of slices is drawn in a picture.

## Main results

* `Checks.BoxTangle.IsUnwinding.exists_turn`: a box is turned inside a disc.
* `Checks.BoxTangle.IsUprightDrawing.eventually_isDrawing`: the drawing with turned boxes.
* `Checks.BoxTangle.exists_turned`: all boxes of a drawing are turned by a diffeomorphism.
-/

open Set Metric Filter Topology PlanarAlgebra FurtherNotions.PlanarIsotopy
open ShadedPlanar (Slice discs maxes)
open Checks.LabelledTangle (up upSlice)
open scoped ContDiff

noncomputable section

namespace Checks.BoxTangle

variable {ι : Type} {m : ι → ℕ} {v : ι → ℂ} {s t r : ℝ} {A B : Set ℝ} {x : List (Slice ι)}
  {S : Set ℂ}

/-! ### The turn of a box -/

/-- The cross is a cone. -/
theorem mul_mem_cross_iff {m : ℕ} {w : ℂ} {t : ℝ} (ht : 0 < t) : t * w ∈ cross m ↔ w ∈ cross m := by
  have h := add_mul_mem_spokes_iff (m := m) (q := centre m + w) ht
  rw [add_sub_cancel_left] at h
  exact or_congr (by simp [ht.ne']) h

/-- The cross has no horizontal ray. -/
theorem eq_zero_of_mem_cross {m : ℕ} {w : ℂ} (hw : w ∈ cross m) (h : w.im = 0) : w = 0 :=
  (mem_cross_iff.1 hw).resolve_right fun hw => hw.1 h

/-- The standard `m`-box lies in the disc of radius `(m + 2) / 2` about its centre. -/
theorem norm_sub_centre_le {m : ℕ} {z : ℂ} (hz : z ∈ standardBox m) :
    ‖z - centre m‖ ≤ ((m : ℝ) + 2) / 2 := by
  rw [← sub_add_cancel z (centre m), add_centre_mem_standardBox] at hz
  linarith [Complex.norm_le_abs_re_add_abs_im (z - centre m)]

/-- A box is made smaller and is then turned. Only points of the unit disc are moved. -/
theorem IsUnwinding.exists_turn {m : ℕ} {s ρ η c : ℝ} {J φ : ℂ ≃ₜ ℂ} {M : Set ℂ}
    (h : IsUnwinding m s J φ ρ M) (hJ : IsTurn m s J) (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : c * (m + 2) = 1) (hηc : η * (ρ * s) ≤ c) :
    ∃ θ : ℂ ≃ₜ ℂ, IsOrientedDiffeo θ ∧ (∀ u, 1 ≤ ‖u‖ → θ u = u) ∧
      (∀ z ∈ standardBox m, θ (c * (z - centre m)) = η * (ρ * J z)) ∧
      ∀ u, (∀ z ∈ interior (standardBox m), u ≠ c * (z - centre m)) →
        ((η⁻¹ : ℝ) * θ u ∈ M ↔ u ∈ cross m) := by
  have hρs : 0 < ρ * s := mul_pos h.pos hJ.pos
  have hc0 : 0 < c := (mul_pos hη hρs).trans_le hηc
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = η * (ρ * s) / c := ⟨_, rfl⟩
  have hκ0 : 0 < κ := hκ ▸ by positivity
  have hκ1 : κ ≤ 1 := hκ ▸ (div_le_one hc0).2 hηc
  -- the box is made smaller
  obtain ⟨q, hq⟩ : ∃ q : ℂ → ℝ,
      ∀ u, q u = κ + (1 - κ) * Real.smoothTransition ((4 * ‖u‖ ^ 2 - 1) / 3) := ⟨_, fun _ => rfl⟩
  have hκq : ∀ u, κ ≤ q u := fun u => by
    rw [hq]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 hκ1) (Real.smoothTransition.nonneg _))
  obtain ⟨G, hG, hGq⟩ := exists_isOrientedDiffeo_radial (q := q) (by
      rw [funext hq]
      exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).div_const 3))))
    (fun u => hκ0.trans_le (hκq u)) (fun z u v huv => by
      simp only [hq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      have h1 : (Real.exp u * ‖z‖) ^ 2 ≤ (Real.exp v * ‖z‖) ^ 2 := by gcongr
      have h2 := Real.smoothTransition.monotone
        (show (4 * (Real.exp u * ‖z‖) ^ 2 - 1) / 3 ≤ (4 * (Real.exp v * ‖z‖) ^ 2 - 1) / 3 by
          linarith)
      linarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hκ1)])
  -- it is turned
  obtain ⟨a, ha, haz⟩ : ∃ a : ℂ ≃ₜ ℂ, PlaneDiffeo.IsOrientedDiffeo a ∧ ∀ z, a z = η * z :=
    ⟨_, PlaneDiffeo.isOrientedDiffeo_affineHomeomorph 0 0 hη, fun z => by
      rw [PlaneDiffeo.affineHomeomorph_apply, sub_zero, zero_add, Complex.real_smul]⟩
  have has : ∀ z, a.symm z = (η⁻¹ : ℝ) * z := fun z => by
    rw [a.symm_apply_eq, haz, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hη.ne',
      Complex.ofReal_one, one_mul]
  refine ⟨G.trans (a.symm.trans (φ.trans a)), isOrientedDiffeo_iff.2
    ((isOrientedDiffeo_iff.1 hG).trans (ha.symm.trans ((isOrientedDiffeo_iff.1 h.diffeo).trans
    ha))), fun u hu => ?_, fun z hz => ?_, fun u hu => ?_⟩
  · change a (φ (a.symm (G u))) = u
    have h1 : q u = 1 := by
      rw [hq, Real.smoothTransition.one_of_one_le (by nlinarith)]
      ring
    rw [hGq, h1, Complex.ofReal_one, one_mul, h.eq_self, a.apply_symm_apply]
    rw [has, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hη.le)]
    exact one_le_mul_of_one_le_of_one_le ((one_le_inv₀ hη).2 hη1) hu
  · change a (φ (a.symm (G _))) = _
    have h1 : ‖(c * (z - centre m) : ℂ)‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      nlinarith [norm_sub_centre_le hz]
    have h2 : q (c * (z - centre m)) = κ := by
      rw [hq, Real.smoothTransition.zero_of_nonpos (by
        nlinarith [norm_nonneg (c * (z - centre m) : ℂ)]), mul_zero, add_zero]
    have h3 : a.symm (G (c * (z - centre m))) = ρ * s * (z - centre m) := by
      rw [a.symm_apply_eq, haz, hGq, h2, hκ, ← mul_assoc, ← Complex.ofReal_mul,
        div_mul_cancel₀ _ hc0.ne']
      push_cast
      ring
    rw [h3, h.inner z (mem_ball_zero_iff.1 (hJ.subset (mem_image_of_mem J hz))).le, haz]
  · change (η⁻¹ : ℝ) * a (φ (a.symm (G u))) ∈ M ↔ _
    have h1 : c / 2 ≤ ‖u‖ := by
      by_contra! h1
      have h2 : ‖((c⁻¹ : ℝ) * u : ℂ)‖ < 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hc0.le),
          inv_mul_lt_iff₀ hc0]
        linarith
      refine hu ((c⁻¹ : ℝ) * u + centre m) (add_centre_mem_interior.2
        ⟨(Complex.abs_re_le_norm _).trans_lt (h2.trans_le ?_),
          (Complex.abs_im_le_norm _).trans_lt h2⟩) ?_
      · have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      · rw [add_sub_cancel_right, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc0.ne',
          Complex.ofReal_one, one_mul]
    have h2 : ρ * s / 2 ≤ ‖a.symm (G u)‖ := by
      rw [has, hGq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 hη.le), Real.norm_of_nonneg (hκ0.le.trans (hκq u)),
        le_inv_mul_iff₀ hη]
      refine le_trans (le_of_eq ?_) (mul_le_mul (hκq u) h1 (by positivity) (hκ0.le.trans (hκq u)))
      rw [hκ]
      field_simp
    rw [← has, a.symm_apply_apply, ← h.mem_iff _ (by linarith), has,
      mul_mem_cross_iff (inv_pos.2 hη), hGq, mul_mem_cross_iff (hκ0.trans_le (hκq u))]

/-- The boxes of a drawing are made smaller and are turned, all at once. -/
theorem exists_turns [Finite ι] {l : ι → ℝ} (hl : ∀ i, 0 < l i)
    (hd : Pairwise fun i j =>
      Disjoint (closedBall (v i) (l i * (m i + 2))) (closedBall (v j) (l j * (m j + 2))))
    {s ρ : ℕ → ℝ} {J φ : ℕ → ℂ ≃ₜ ℂ} {M : ℕ → Set ℂ} (hJ : ∀ n, IsTurn n (s n) (J n))
    (hφ : ∀ n, IsUnwinding n (s n) (J n) (φ n) (ρ n) (M n)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ Θ : ℂ ≃ₜ ℂ, IsOrientedDiffeo Θ ∧
      (∀ z, (∀ i, z ∉ closedBall (v i) (l i * (m i + 2))) → Θ z = z) ∧
      (∀ i, ∀ z ∈ standardBox (m i),
        Θ (v i + l i * (z - centre (m i))) = v i + ε * (ρ (m i) * J (m i) z)) ∧
      ∀ i, ∀ w ∈ closedBall (v i) (l i * (m i + 2)), Θ w ∈ closedBall (v i) (l i * (m i + 2)) ∧
        ((∀ z ∈ interior (standardBox (m i)), w ≠ v i + l i * (z - centre (m i))) →
          ((ε⁻¹ : ℝ) * (Θ w - v i) ∈ M (m i) ↔ w - v i ∈ cross (m i))) := by
  obtain ⟨R, hR⟩ : ∃ R : ι → ℝ, ∀ i, l i * (m i + 2) = R i := ⟨_, fun _ => rfl⟩
  have hR0 : ∀ i, 0 < R i := fun i => by
    have := hl i
    rw [← hR]
    positivity
  simp only [hR] at hd ⊢
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ε ≤ R i ∧ ε * (ρ (m i) * s (m i)) ≤ l i :=
    eventually_all.2 fun i => by
      have h1 := mul_pos (hφ (m i)).pos (hJ (m i)).pos
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (hR0 i)),
        nhdsWithin_le_nhds (gt_mem_nhds (div_pos (hl i) h1))] with ε h2 h3
      exact ⟨h2.le, ((lt_div_iff₀ h1).1 h3).le⟩
  filter_upwards [hsmall, self_mem_nhdsWithin] with ε hε hε0
  have hε0 : 0 < ε := hε0
  have hθ := fun i => (hφ (m i)).exists_turn (hJ (m i)) (η := ε / R i) (c := l i / R i)
    (div_pos hε0 (hR0 i)) ((div_le_one (hR0 i)).2 (hε i).1)
    (by rw [div_mul_eq_mul_div, hR, div_self (hR0 i).ne'])
    (by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hε i).2 (hR0 i).le)
  choose θ hθo hθ1 hθb hθM using hθ
  have hψ : ∀ i, ∃ ψ : ℂ ≃ₜ ℂ, IsOrientedDiffeo ψ ∧ ∀ z, ψ z = v i + R i * z := fun i =>
    ⟨_, isOrientedDiffeo_iff.2 (PlaneDiffeo.isOrientedDiffeo_affineHomeomorph 0 (v i) (hR0 i)),
      fun z => by rw [PlaneDiffeo.affineHomeomorph_apply, sub_zero, Complex.real_smul]⟩
  choose ψ hψo hψ using hψ
  have hψb : ∀ i z, ψ i z ∈ closedBall (v i) (R i) ↔ ‖z‖ ≤ 1 := fun i z => by
    rw [hψ, add_mul_mem_closedBall_iff (hR0 i), mul_le_iff_le_one_right (hR0 i)]
  have hball : ∀ i, ψ i '' closedBall 0 1 = closedBall (v i) (R i) := fun i => by
    ext w
    obtain ⟨z, rfl⟩ := (ψ i).surjective w
    rw [(ψ i).injective.mem_set_image, hψb, mem_closedBall_zero_iff]
  obtain ⟨Θ, hΘ, hΘψ, hΘ1⟩ := exists_inCharts hψo (r := 1) (by simpa only [hball] using hd)
    hθo fun i z hz => hθ1 i z hz.le
  simp only [hball] at hΘ1
  have hlR : ∀ i z, v i + l i * z = ψ i ((l i / R i : ℝ) * z) := fun i z => by
    rw [hψ, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ (hR0 i).ne']
  refine ⟨Θ, hΘ, hΘ1, fun i z hz => ?_, fun i w hw => ?_⟩
  · rw [hlR, hΘψ, hθb i z hz, hψ, ← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ _ (hR0 i).ne']
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hl i).le (hR0 i).le),
      div_mul_eq_mul_div, div_le_one (hR0 i), ← hR]
    have : (0 : ℝ) ≤ m i := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by linarith [norm_sub_centre_le hz]) (hl i).le
  · obtain ⟨u, rfl⟩ := (ψ i).surjective w
    rw [hψb] at hw
    rw [hΘψ i u hw, hψb]
    refine ⟨?_, fun h => ?_⟩
    · by_contra! h
      exact absurd hw (not_le.2 ((θ i).injective (hθ1 i _ h.le) ▸ h))
    · rw [hψ, hψ, add_sub_cancel_left, add_sub_cancel_left, mul_mem_cross_iff (hR0 i), ← mul_assoc,
        ← Complex.ofReal_mul, ← hθM i u fun z hz h' => h z hz (by rw [hlR, h']), inv_div,
        inv_mul_eq_div]

/-! ### Upright drawings -/

/-- An event of an upright drawing is isolated among the points of its height. -/
theorem IsUprightEvent.isolated {g : Slice ι} {z : ℂ} (h : IsUprightEvent m v S g z) :
    ∀ᶠ a in 𝓝 z.re, (⟨a, z.im⟩ : ℂ) ∈ S → a = z.re := by
  obtain ⟨hz, -, h⟩ := h
  cases g with
  | min p => exact IsMinAt.isolated h hz
  | max p => exact IsMaxAt.isolated h hz
  | disc p i =>
    have hc : Tendsto (fun a : ℝ => (⟨a, z.im⟩ : ℂ)) (𝓝 z.re) (𝓝 z) :=
      (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_id.prodMk continuous_const)).tendsto' _ _ rfl
    filter_upwards [hc.eventually h.2] with a ha haS
    exact congrArg Complex.re (sub_eq_zero.1 (eq_zero_of_mem_cross (ha.1 haS) (sub_self _)))

namespace IsUprightDrawing

/-- An upright drawing has finitely many points at every height. -/
theorem finite_level (h : IsUprightDrawing m v s t r A x B S) (y : ℝ) :
    {a : ℝ | (⟨a, y⟩ : ℂ) ∈ S}.Finite := by
  obtain ⟨e, -, he, hreg⟩ := h.events
  refine finite_level_of_isolated h.isClosed h.abs_re_lt (fun z hz => ?_) y
  rcases hreg z hz with hze | hzr
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hze
    exact (he.get (he.length_eq ▸ hk) hk).isolated
  · exact hzr.isolated hz

/-- The events of an upright drawing, among them those of the boxes. -/
theorem exists_events (h : IsUprightDrawing m v s t r A x B S) (hx : ∀ i, i ∈ discs x) :
    ∃ e : List ℂ, e.Pairwise (fun a b => b.im < a.im) ∧
      List.Forall₂ (fun g z => IsUprightEvent m v S g z ∧ z ∈ e ∧ ∀ i, v i = z → i ∈ g.name?) x e ∧
      (∀ z ∈ S, z ∈ e ∨ IsRegularAt S z) ∧ ∀ i, v i ∈ e := by
  obtain ⟨e, h1, h2, h3⟩ := h.events
  have hi : ∀ i, ∃ (k : ℕ) (hk : k < x.length) (hk' : k < e.length),
      i ∈ (x.get ⟨k, hk⟩).name? ∧ v i = e.get ⟨k, hk'⟩ := fun i => by
    obtain ⟨g, hg, hgi⟩ := List.mem_filterMap.1 (hx i)
    obtain ⟨⟨k, hk⟩, rfl⟩ := List.mem_iff_get.1 hg
    have h4 := h2.get hk (h2.length_eq ▸ hk)
    refine ⟨k, hk, h2.length_eq ▸ hk, hgi, ?_⟩
    generalize x.get ⟨k, hk⟩ = g at hgi h4
    cases g with
    | min p => cases hgi
    | max p => cases hgi
    | disc p j =>
      cases hgi
      exact h4.2.2.1
  refine ⟨e, h1, List.forall₂_iff_get.2 ⟨h2.length_eq, fun k hk hk' => ⟨h2.get hk hk',
    List.get_mem _ _, fun i hik => ?_⟩⟩, h3, fun i => ?_⟩
  · obtain ⟨l, hl, hl', h4, h5⟩ := hi i
    have : k = l := by
      rw [h5] at hik
      rcases lt_trichotomy k l with h6 | h6 | h6
      · exact absurd (congrArg Complex.im hik) (List.pairwise_iff_get.1 h1 ⟨k, hk'⟩ ⟨l, hl'⟩ h6).ne
      · exact h6
      · exact absurd (congrArg Complex.im hik) (List.pairwise_iff_get.1 h1 ⟨l, hl'⟩ ⟨k, hk'⟩ h6).ne'
    subst this
    exact h4
  · obtain ⟨l, hl, hl', h4, h5⟩ := hi i
    exact h5 ▸ List.get_mem _ _

/-- Near a box the number of points on the left of the disc about the box does not change. -/
theorem eventually_leftCount (h : IsUprightDrawing m v s t r A x B S) {i : ι} {R : ℝ} (hR : 0 < R)
    (hmem : ∀ z ∈ closedBall (v i) R, z ∈ S ↔ z - v i ∈ cross (m i))
    (hreg : ∀ z ∈ S, z.im = (v i).im → z ≠ v i → IsRegularAt S z) :
    ∀ᶠ p in 𝓝 (v i), leftCount (S \ ball (v i) R) p = leftCount S (v i) := by
  have hrow : ∀ z ∈ S, z.im = (v i).im → z ∈ closedBall (v i) R → z = v i := fun z hz hzi hzR =>
    sub_eq_zero.1 (eq_zero_of_mem_cross ((hmem z hzR).1 hz) (sub_eq_zero.2 hzi))
  have key := eventually_leftCount_of_regular (h.isClosed.sdiff (isOpen_ball (x := v i) (ε := R)))
    (fun z hz => h.abs_re_lt z hz.1) ((h.finite_level (v i).im).subset fun a ha => ha.1)
    (fun a ha => by
      have h1 : (⟨a, (v i).im⟩ : ℂ) ∉ closedBall (v i) R := fun h1 => by
        rw [row, mem_ofPred_eq, hrow _ ha.1 rfl h1] at ha
        exact ha.2 (mem_ball_self hR)
      refine (hreg _ ha.1 rfl fun h2 => h1 (h2 ▸ mem_closedBall_self hR.le)).congr ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h1] with w hw
      exact and_iff_left fun h2 => hw (ball_subset_closedBall h2)) (v i).re
  have ht : Tendsto (fun p : ℂ => (p.re, p.im)) (𝓝 (v i)) (𝓝 (v i).re ×ˢ 𝓝 (v i).im) :=
    (Complex.continuous_re.tendsto _).prodMk (Complex.continuous_im.tendsto _)
  filter_upwards [ht.eventually key, ball_mem_nhds (v i) hR] with p hp hpR
  refine (hp (iff_of_false (fun h => h.2 hpR) fun h => h.2 (mem_ball_self hR))).trans ?_
  unfold leftCount
  congr 1
  ext w
  refine ⟨fun hw => ⟨hw.1.1, hw.2⟩, fun hw => ⟨⟨hw.1, fun h1 => ?_⟩, hw.2⟩⟩
  exact hw.2.2.ne (congrArg Complex.re (hrow w hw.1 hw.2.1 (ball_subset_closedBall h1)))

/-- The events of an upright drawing stay away from each other's heights, and close to a box the
number of points on the left of the disc about the box does not change. -/
theorem eventually_separated [Finite ι] (h : IsUprightDrawing m v s t r A x B S) {e : List ℂ}
    (he : e.Pairwise fun a b => b.im < a.im) (hreg : ∀ z ∈ S, z ∈ e ∨ IsRegularAt S z)
    (hve : ∀ i, v i ∈ e) {R : ι → ℝ} (hR : ∀ i, 0 < R i)
    (hmem : ∀ i, ∀ z ∈ closedBall (v i) (R i), z ∈ S ↔ z - v i ∈ cross (m i)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (∀ a ∈ e, ∀ b ∈ e, a ≠ b → 3 * ε ≤ |a.im - b.im|) ∧
      ∀ i, ∀ p ∈ ball (v i) ε, leftCount (S \ ball (v i) (R i)) p = leftCount S (v i) := by
  have him : ∀ a ∈ e, ∀ b ∈ e, a.im = b.im → a = b := fun a ha b hb hab => by
    have : Std.Symm fun a b : ℂ => a.im ≠ b.im := ⟨fun _ _ h => h.symm⟩
    by_contra h1
    exact (he.imp fun h => h.ne').forall ha hb h1 hab
  refine ((eventually_all_finite e.finite_toSet).2 fun a ha =>
    (eventually_all_finite e.finite_toSet).2 fun b hb => ?_).and (eventually_all.2 fun i => ?_)
  · by_cases hab : a = b
    · exact .of_forall fun ε h => absurd hab h
    · have h1 : 0 < |a.im - b.im| := abs_pos.2 (sub_ne_zero.2 fun h => hab (him a ha b hb h))
      filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (div_pos h1 three_pos))] with ε hε _
      exact ((lt_div_iff₀' three_pos).1 hε).le
  · obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff_ball.1 (h.eventually_leftCount (hR i) (hmem i)
      fun z hz hzi hne => (hreg z hz).resolve_left fun h1 => hne (him z h1 _ (hve i) hzi))
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hδ)] with ε hε p hp
    exact h1 p (ball_subset_ball (le_of_lt hε) hp)

end IsUprightDrawing

/-- The events of a list of slices that is read upwards are put together from those of the single
slices. -/
theorem exists_events_up {X : ι → ShadedPlanar.Colour} {ε : ℝ} {N : ℂ → Set ℂ} {e : List ℂ}
    (he : e.Pairwise fun a b => b.im + ε ≤ a.im)
    (h : List.Forall₂ (fun g z => ∃ E : List ℂ, E.Pairwise (fun a b => a.im < b.im) ∧
      List.Forall₂ (IsEvent X v S) (upSlice X g) E ∧
      (∀ w ∈ E, z.im ≤ w.im ∧ w.im < z.im + ε) ∧ ∀ w ∈ N z, w ∈ E) x e) :
    ∃ E : List ℂ, E.Pairwise (fun a b => a.im < b.im) ∧ List.Forall₂ (IsEvent X v S) (up X x) E ∧
      (∀ w ∈ E, ∃ z ∈ e, w.im < z.im + ε) ∧ ∀ z ∈ e, ∀ w ∈ N z, w ∈ E := by
  induction h with
  | nil => exact ⟨[], .nil, .nil, by simp, by simp⟩
  | @cons g z x e hg h ih =>
    obtain ⟨E₁, h1, h2, h3, h4⟩ := hg
    obtain ⟨E₂, h5, h6, h7, h8⟩ := ih he.of_cons
    refine ⟨E₂ ++ E₁, List.pairwise_append.2 ⟨h5, h1, fun a ha b hb => ?_⟩, ?_, fun w hw => ?_,
      fun a ha w hw => List.mem_append.2 ?_⟩
    · obtain ⟨c, hc, hac⟩ := h7 a ha
      exact (hac.trans_le (List.rel_of_pairwise_cons he hc)).trans_le (h3 b hb).1
    · rw [up, List.reverse_cons, List.flatMap_append, List.flatMap_singleton]
      exact List.rel_append h6 h2
    · rcases List.mem_append.1 hw with hw | hw
      · obtain ⟨c, hc, hwc⟩ := h7 w hw
        exact ⟨c, List.mem_cons_of_mem _ hc, hwc⟩
      · exact ⟨z, List.mem_cons_self, (h3 w hw).2⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact .inr (h4 w hw)
      · exact .inl (h8 a ha w hw)

/-- **The boxes of an upright drawing are replaced by turned boxes.** The result is a drawing of the
slices in a picture. -/
theorem IsUprightDrawing.eventually_isDrawing [Finite ι] (h : IsUprightDrawing m v s t r A x B S)
    (hx : ∀ i, i ∈ discs x) {R : ι → ℝ} (hR : ∀ i, 0 < R i)
    (hmem : ∀ i, ∀ z ∈ closedBall (v i) (R i), z ∈ S ↔ z - v i ∈ cross (m i)) {s' t' : ℝ}
    (hs : s' ≤ s) (ht : t ≤ t')
    (hbox : ∀ i, ∀ z ∈ closedBall (v i) (R i), |z.re| < r ∧ s' < z.im ∧ z.im < t')
    {σ ρ : ℕ → ℝ} {J φ : ℕ → ℂ ≃ₜ ℂ} {M : ℕ → Set ℂ}
    (hM : ∀ n, IsUnwinding n (σ n) (J n) (φ n) (ρ n) (M n)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ S', IsReplaced v R ε (fun i => M (m i)) S S' →
      IsDrawing (fun i => (false, m i)) v s' t' r A (up (fun i => (false, m i)) x) B S' := by
  obtain ⟨e, he, hxe, hreg, hve⟩ := h.exists_events hx
  have hinj : v.Injective := fun i j hij => by
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem (hve i)
    have h1 := (hxe.get (hxe.length_eq ▸ hk) hk).2.2
    exact Option.mem_unique (h1 i hke.symm) (h1 j (hij ▸ hke.symm))
  filter_upwards [h.eventually_separated he hreg hve hR hmem] with ε ⟨hsep, hleft⟩ S' hS'
  have hε := hS'.pos
  have hball : ∀ i, ball (v i) ε ⊆ closedBall (v i) (R i) := fun i =>
    (ball_subset_ball (hS'.lt i).le).trans ball_subset_closedBall
  refine ⟨hS'.isClosed h.isClosed fun i => (hM _).isClosed, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, ?_⟩
  · by_cases h1 : ∃ i, z ∈ ball (v i) ε
    · obtain ⟨i, hi⟩ := h1
      exact (hbox i z (hball i hi)).1
    · exact h.abs_re_lt z ((hS'.outside z (not_exists.1 h1)).1 hz)
  · exact (hS'.outside z fun i hi => (hbox i z (hball i hi)).2.1.not_ge hz).trans
      (h.below z (hz.trans hs))
  · exact (hS'.outside z fun i hi => (hbox i z (hball i hi)).2.2.not_ge hz).trans
      (h.above z (ht.trans hz))
  -- the events without boxes do not change
  have hne : ∀ z ∈ e, (∀ i, v i ≠ z) → ∀ w : ℂ, |w.im - z.im| ≤ ε →
      ∀ i, w ∉ closedBall (v i) ε := by
    intro z hz hzv w hw i hi
    have h1 := (Complex.abs_im_le_norm (w - v i)).trans (mem_closedBall_iff_norm.1 hi)
    rw [Complex.sub_im] at h1
    rw [abs_sub_comm] at hw
    linarith [hsep z hz (v i) (hve i) (hzv i).symm, abs_sub_le z.im w.im (v i).im]
  obtain ⟨N, hN⟩ : ∃ N : ℂ → Set ℂ,
      ∀ z w, w ∈ N z ↔ w ∈ S' ∧ ¬IsRegularAt S' w ∧ w ∈ closedBall z ε :=
    ⟨fun z => {w | _}, fun _ _ => Iff.rfl⟩
  have hplain : ∀ g z, IsEvent (fun i => (false, m i)) v S g z → g.name? = none → z ∈ e →
      (∀ i, v i ≠ z) → ∃ E : List ℂ, E.Pairwise (fun a b => a.im < b.im) ∧
        List.Forall₂ (IsEvent (fun i => (false, m i)) v S') [g] E ∧
        (∀ w ∈ E, z.im ≤ w.im ∧ w.im < z.im + ε) ∧ ∀ w ∈ N z, w ∈ E := by
    intro g z hg hgn hz hzv
    have h1 : leftCount S' z = leftCount S z := by
      unfold leftCount
      congr 1
      ext w
      refine and_congr_left fun hw => hS'.outside w fun i hi => hne z hz hzv w ?_ i
        (ball_subset_closedBall hi)
      rw [hw.1, sub_self, abs_zero]
      exact hε.le
    refine ⟨[z], List.pairwise_singleton _ _, .cons (hg.congr (hS'.eventually_outside
      (hne z hz hzv z (by simpa using hε.le))) (by rw [h1, hg.2.1]; cases g <;> rfl)
      fun i hi => by rw [hgn] at hi) .nil, ?_, fun w hw => ?_⟩
    · intro w hw
      rw [List.mem_singleton.1 hw]
      exact ⟨le_rfl, lt_add_of_pos_right _ hε⟩
    · obtain ⟨hw, hwr, hwz⟩ := (hN z w).1 hw
      have h2 : |w.im - z.im| ≤ ε := by
        rw [← Complex.sub_im]
        exact (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 hwz)
      have h3 := hS'.eventually_outside (hne z hz hzv w h2)
      have h4 := (hreg w (h3.self_of_nhds.1 hw)).resolve_right fun h4 => hwr (h4.congr h3)
      by_contra h5
      linarith [hsep w h4 z hz fun h6 => h5 (List.mem_singleton.2 h6)]
  have hdisc : ∀ p i, leftCount S (v i) = p → ∃ E : List ℂ, E.Pairwise (fun a b => a.im < b.im) ∧
        List.Forall₂ (IsEvent (fun i => (false, m i)) v S') (.disc p i :: maxes (p + m i) (m i)) E ∧
        (∀ w ∈ E, (v i).im ≤ w.im ∧ w.im < (v i).im + ε) ∧ ∀ w ∈ N (v i), w ∈ E := by
    intro p i hp
    obtain ⟨f, hf1, hf2, hf3, hf4⟩ := (hM (m i)).events
    have him' : ∀ u : ℂ, (v i + ε * u).im = (v i).im + ε * u.im := fun u => by
      rw [Complex.add_im, Complex.im_ofReal_mul]
    have hlt : ∀ u : ℂ, ‖u‖ < 1 → ε * ‖u‖ < R i := fun u hu =>
      (mul_lt_of_lt_one_right hε hu).trans (hS'.lt i)
    have hrow : ∀ w ∈ M (m i), w.im = 0 → ¬w.re < 0 := fun w hw h0 =>
      ((hM (m i)).re_nonneg w hw h0).not_gt
    -- an event of the turned box
    have key : ∀ (u : ℂ) (g : Slice ι), ‖u‖ < 1 →
        IsEvent (fun i => (false, m i)) (fun _ => 0) (M (m i)) g u →
        (∀ w ∈ M (m i), w.im = u.im → w.re < u.re → ‖w‖ < 1) →
        {w ∈ M (m i) | w.im = u.im ∧ w.re < u.re}.Finite → (∀ j ∈ g.name?, j = i ∧ u = 0) →
        IsEvent (fun i => (false, m i)) v S' (g.setPos (p + g.pos)) (v i + ε * u) := by
      intro u g hu hg hw hfin hgi
      refine (hg.affine hε (v i)).congr (hS'.eventually_inside (hlt u hu)) ?_ fun j hj => ?_
      · rw [hS'.leftCount_eq (fun j hj => ?_) ((Complex.abs_im_le_norm u).trans_lt hu) hw hfin
          (h.finite_level _), hleft i _ ((add_mul_mem_ball_iff hε).2 hu), hp, hg.2.1]
        linarith [hsep _ (hve j) _ (hve i) (hinj.ne hj)]
      · rw [(hgi j hj).1]
        simp
    refine ⟨v i :: f.map fun u => v i + ε * u, ?_, .cons ?_ ?_, ?_, fun w hw => ?_⟩
    · refine List.pairwise_cons.2 ⟨fun b hb => ?_, List.pairwise_map.2 (hf1.imp fun hab => ?_)⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hb
        rw [him']
        exact lt_add_of_pos_right _ (mul_pos hε (hf3 u hu).1)
      · rw [him', him']
        gcongr
    · have h0 : {w ∈ M (m i) | w.im = (0 : ℂ).im ∧ w.re < (0 : ℂ).re} = ∅ :=
        eq_empty_of_forall_notMem fun w hw => hrow w hw.1 hw.2.1 hw.2.2
      have hρ := (hM (m i)).pos
      have h1 := key 0 (.disc 0 i) (by simp) ⟨((hM _).cone 0 (by simp [hρ.le])).2 (.inl rfl),
        by rw [leftCount, h0, ncard_empty]; rfl, rfl, by
          filter_upwards [closedBall_mem_nhds 0 (mul_pos two_pos hρ)] with w hw
          rw [sub_zero]
          exact (hM _).cone w (mem_closedBall_zero_iff.1 hw)⟩
        (fun w hw h0 hre => absurd hre (hrow w hw h0)) (h0 ▸ finite_empty)
        fun j hj => ⟨(Option.some.inj hj).symm, rfl⟩
      simpa [Slice.setPos, Slice.pos] using h1
    · refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 ?_)
      have hf5 := List.forall₂_map_left_iff.1 hf2
      refine List.forall₂_iff_get.2 ⟨hf5.length_eq, fun k hk hk' => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hf5.get hk hk'
      have h4 := List.mem_range.1 (List.mem_reverse.1 (List.get_mem _ ⟨k, hk⟩))
      have h5 := hf3 _ (List.get_mem f ⟨k, hk'⟩)
      generalize (List.range (m i)).reverse.get ⟨k, hk⟩ = l at *
      generalize f.get ⟨k, hk'⟩ = u at *
      have h6 := key u (.max (m i + l)) (h5.2 u h1 rfl) ⟨h1, h2, h3⟩
        (fun w hw hwi _ => h5.2 w hw hwi) (finite_of_ncard_ne_zero (by
          change leftCount (M (m i)) u ≠ 0
          rw [h2]
          change m i + l ≠ 0
          omega)) (by simp [Slice.name?])
      simpa [Slice.setPos, Slice.pos, add_assoc] using h6
    · intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ⟨le_rfl, lt_add_of_pos_right _ hε⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
        have h1 := (hf3 _ hu).2 _ (hf2.get (hf2.length_eq ▸ hk) hk).1 rfl
        rw [him', add_lt_add_iff_left]
        exact ⟨le_add_of_nonneg_right (mul_nonneg hε.le (hf3 _ hu).1.le),
          mul_lt_of_lt_one_right hε ((Complex.im_le_norm _).trans_lt h1)⟩
    · obtain ⟨hw, hwr, hwi⟩ := (hN _ w).1 hw
      obtain ⟨u, rfl⟩ := hS'.exists_eq i w
      have h1 := ((add_mul_mem_closedBall_iff hε).1 hwi).trans_lt (hS'.lt i)
      rcases hf4 u ((hS'.inside i u h1.le).1 hw) with rfl | huf | hur
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem huf)
      · exact absurd ((hur.affine hε (v i)).congr (hS'.eventually_inside h1)) hwr
  obtain ⟨E, hE1, hE2, -, hE3⟩ := exists_events_up (X := fun i => (false, m i)) (v := v) (S := S')
    (ε := ε) (N := N) (e := e) (x := x) (he.imp_of_mem fun {a b} ha hb hab => by
      have h1 := hsep a ha b hb fun h1 => hab.ne (congrArg Complex.im h1.symm)
      rw [abs_of_pos (sub_pos.2 hab)] at h1
      linarith) (hxe.imp fun g z ⟨hg, hz, hzv⟩ => by
      cases g with
      | min p => exact hplain _ z hg rfl hz fun i hi => by cases hzv i hi
      | max p => exact hplain _ z hg rfl hz fun i hi => by cases hzv i hi
      | disc p i =>
        obtain ⟨-, hp, rfl, -⟩ := hg
        exact hdisc p i hp)
  refine ⟨E, hE1, hE2, fun w hw => or_iff_not_imp_right.2 fun hwr => ?_⟩
  by_cases hb : ∃ i, w ∈ closedBall (v i) ε
  · obtain ⟨i, hi⟩ := hb
    exact hE3 (v i) (hve i) w ((hN _ _).2 ⟨hw, hwr, hi⟩)
  · have h1 := hS'.eventually_outside (not_exists.1 hb)
    exact hE3 w ((hreg w (h1.self_of_nhds.1 hw)).resolve_right fun h2 => hwr (h2.congr h1)) w
      ((hN _ _).2 ⟨hw, hwr, mem_closedBall_self hε.le⟩)

/-- **All boxes of an upright drawing are turned until their marked points are on top.** The result
is a drawing of the slices in a picture, in which the lower strings of every box are led up on its
right. -/
theorem exists_turned {k : ℕ} {l : ι → ℝ} (h : IsUprightBoxDrawing m k x v l S)
    (hx : ∀ i, i ∈ discs x) {s : ℕ → ℝ} {J : ℕ → ℂ ≃ₜ ℂ} (hJ : ∀ n, IsTurn n (s n) (J n))
    (hφ : ∀ n, ∃ φ ρ M, IsUnwinding n (s n) (J n) φ ρ M) :
    ∃ (ρ : ι → ℝ) (S' : Set ℂ) (Θ : ℂ ≃ₜ ℂ),
      IsBoxDrawing (fun i => (false, m i)) k (up (fun i => (false, m i)) x) v ρ S' ∧
      IsOrientedDiffeo Θ ∧ IsInside k Θ ∧
      (∀ i, ∀ z ∈ standardBox (m i), Θ (v i + l i * (z - centre (m i))) = v i + ρ i * J (m i) z) ∧
      ∀ w, (∀ i, ∀ z ∈ interior (standardBox (m i)), w ≠ v i + l i * (z - centre (m i))) →
        (w ∈ S ↔ Θ w ∈ S') := by
  have : Finite ι := .of_finite_univ ((discs x).finite_toSet.subset fun i _ => hx i)
  choose φ ρ M hφ using hφ
  obtain ⟨R, hR⟩ : ∃ R : ι → ℝ, ∀ i, l i * (m i + 2) = R i := ⟨_, fun _ => rfl⟩
  have hR0 : ∀ i, 0 < R i := fun i => by
    have := h.pos i
    rw [← hR]
    positivity
  have hsub := h.subset
  have hd := h.disjoint
  have hmem := h.mem_iff
  have hΘ := exists_turns h.pos hd hJ hφ
  simp only [hR] at hsub hd hmem hΘ
  obtain ⟨δ, hδ, hS⟩ := h.isDrawing
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((k : ℝ) + 1) / 2 := ⟨_, rfl⟩
  rw [← hc] at hS
  -- the discs lie between two heights
  obtain ⟨δ', hδ', hδδ', hbox⟩ : ∃ δ' ∈ Ioo (0 : ℝ) (1 / 2), δ' ≤ δ ∧
      ∀ i, ∀ z ∈ closedBall (v i) (R i), δ' < z.im ∧ z.im < 1 - δ' := by
    have h1 : ∀ i, ∀ a : ℝ, |a| ≤ R i → 0 < (v i).im + a ∧ (v i).im + a < 1 := fun i a ha => by
      have h2 := (mem_interior_standardBox.1 (hsub i (show v i + a * Complex.I ∈ _ by
        rwa [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real]))).2
      simpa using h2
    have h2 : ∀ᶠ δ' : ℝ in 𝓝[>] 0, ∀ i, δ' < (v i).im - R i ∧ δ' < 1 - ((v i).im + R i) :=
      eventually_all.2 fun i => nhdsWithin_le_nhds ((gt_mem_nhds (by
        linarith [(h1 i (-R i) (by rw [abs_neg, abs_of_pos (hR0 i)])).1])).and (gt_mem_nhds (by
        linarith [(h1 i (R i) (abs_of_pos (hR0 i)).le).2])))
    obtain ⟨δ', ⟨h3, h4⟩, h5 : 0 < δ'⟩ :=
      ((h2.and (nhdsWithin_le_nhds (gt_mem_nhds hδ.1))).and self_mem_nhdsWithin).exists
    refine ⟨δ', ⟨h5, lt_trans h4 hδ.2⟩, le_of_lt h4, fun i z hz => ?_⟩
    have h6 := abs_le.1 ((Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.1 hz))
    rw [Complex.sub_im] at h6
    constructor <;> linarith [(h3 i).1, (h3 i).2, h6.1, h6.2]
  have hmove : ∀ i, ∀ z : ℂ, z ∈ closedBall (v i - c) (R i) → z + c ∈ closedBall (v i) (R i) :=
    fun i z hz => by rwa [mem_closedBall_iff_norm, ← sub_sub_eq_add_sub, ← mem_closedBall_iff_norm]
  have hdraw := hS.eventually_isDrawing hx hR0 (fun i z hz => by
    rw [mem_image_sub_iff, hmem i _ (hmove i z hz), sub_sub_eq_add_sub]) hδδ' (t' := 1 - δ')
    (by linarith) (fun i z hz => by
      have h1 := hbox i _ (hmove i z hz)
      have h2 := (mem_interior_standardBox.1 (hsub i (hmove i z hz))).1
      rw [Complex.add_im, Complex.ofReal_im, add_zero] at h1
      rw [Complex.add_re, Complex.ofReal_re] at h2
      exact ⟨abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩, h1⟩) hφ
  have hεR : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ε < R i :=
    eventually_all.2 fun i => nhdsWithin_le_nhds (gt_mem_nhds (hR0 i))
  obtain ⟨ε, ⟨⟨hdraw, Θ, hΘ, hΘ1, hΘb, hΘM⟩, hεR⟩, hε : 0 < ε⟩ :=
    (((hdraw.and hΘ).and hεR).and self_mem_nhdsWithin).exists
  obtain ⟨S', hS'⟩ := exists_isReplaced (M := fun i => M (m i)) (S := S) hε hεR hd
    fun i u hu hu1 => by
      rw [hmem i _ ((add_mul_mem_closedBall_iff hε).2 hu), add_sub_cancel_left,
        mul_mem_cross_iff hε, (hφ _).outer u hu1]
  have hρ : ∀ i, 2 * (ε * ρ (m i)) ≤ R i := fun i => by nlinarith [hεR i, (hφ (m i)).lt]
  refine ⟨fun i => ε * ρ (m i), S', Θ, ⟨⟨δ', hδ', ?_⟩, fun i => mul_pos hε (hφ _).pos,
    fun i => (closedBall_subset_closedBall (hρ i)).trans (hsub i), fun i j hij => (hd hij).mono
    (closedBall_subset_closedBall (hρ i)) (closedBall_subset_closedBall (hρ j)), fun i z hz => ?_⟩,
    hΘ, ⟨⋃ i, closedBall (v i) (R i), iUnion_subset hsub, isCompact_iUnion fun i =>
    isCompact_closedBall _ _, fun z hz => hΘ1 z fun i hi => hz (mem_iUnion_of_mem i hi)⟩,
    fun i z hz => by rw [hΘb i z hz, Complex.ofReal_mul, mul_assoc], fun w hw => ?_⟩
  · rw [← hc]
    exact hdraw _ (hS'.image_sub c)
  · obtain ⟨u, rfl⟩ := hS'.exists_eq i z
    rw [add_mul_mem_closedBall_iff hε] at hz
    rw [hS'.inside i u (hz.trans (hρ i)), (hφ _).cone u (by nlinarith), add_sub_cancel_left,
      mul_mem_cone_iff hε]
  · by_cases hb : ∃ i, w ∈ closedBall (v i) (R i)
    · obtain ⟨i, hi⟩ := hb
      obtain ⟨h1, h2⟩ := hΘM i w hi
      obtain ⟨u, hu⟩ := hS'.exists_eq i (Θ w)
      rw [hu, add_mul_mem_closedBall_iff hε] at h1
      rw [hmem i w hi, ← h2 (hw i), hu, hS'.inside i u h1, add_sub_cancel_left,
        ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hε.ne', Complex.ofReal_one, one_mul]
    · rw [hΘ1 w (not_exists.1 hb)]
      exact (hS'.outside w fun i hi => hb ⟨i, ball_subset_closedBall
        (ball_subset_ball (hεR i).le hi)⟩).symm

end Checks.BoxTangle

end
