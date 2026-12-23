/-
Lemmas only: two tests of frames along the boundaries of the curves in the standard tube.
-/
import Canon.Lemmas.BareCurves.Tube.Braids
import Canon.Lemmas.BareCurves.TwoTests

/-!
# Two tests of frames along the boundaries of the curves in the standard tube

A curve that winds `k` times round the tube has a boundary that winds `k` times round each of the
two solid tori.  So two tests of frames differ along the boundary by the `k`-th power of a sign.

## Main results

* `Circle.integral_turn_eq`: the turns of a closed curve without zeros.
* `BareCurves.exists_sum_turn_eq`: the turns of the boundary in the two solid tori.
* `BareCurves.prod_eq_pow_of_area_eq`: two tests of frames along the boundary.
-/

open Manifold Set SkeinCount
open Homfly hiding thickening
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff Real

noncomputable section

/-- **The turns of a closed curve without zeros** are given by the degree of its direction. -/
theorem Circle.integral_turn_eq {f : C(Circle, ℂ)} (h0 : ∀ z, f z ≠ 0) {g : ℝ → ℂ}
    (hg : ContDiff ℝ 1 g) (h : ∀ t, f (Circle.exp (2 * π * t)) = g t) :
    ∫ t in (0 : ℝ)..1, (deriv g t / g t).im =
      2 * π * Circle.degree (Circle.unitDirection f h0) := by
  have hg0 (t) : g t ≠ 0 := h t ▸ h0 _
  have hc : Continuous fun t => deriv g t / g t :=
    (hg.continuous_deriv le_rfl).div hg.continuous hg0
  have hi (a b : ℝ) : IntervalIntegrable (fun t => deriv g t / g t) MeasureTheory.volume a b :=
    hc.intervalIntegrable a b
  have h1 := Circle.lift_add_two_pi (f := Circle.unitDirection f h0)
    (F := fun s => (Complex.log (g 0) + ∫ t in (0 : ℝ)..s / (2 * π), deriv g t / g t).im)
    (Complex.continuous_im.comp (continuous_const.add
      ((intervalIntegral.continuous_primitive hi 0).comp (continuous_id.div_const _))))
    (fun s => Circle.ext ?_) 0
  · simp only [zero_add, div_self Real.two_pi_pos.ne', zero_div, intervalIntegral.integral_same,
      add_zero, Complex.add_im] at h1
    have h2 := Complex.imCLM.intervalIntegral_comp_comm (hi 0 1)
    refine h2.trans ?_
    rw [Complex.imCLM_apply]
    linarith
  · have h2 := LogIntegral.exp_integral_mul (γ := g) (γ' := deriv g)
      (fun t => (hg.differentiable one_ne_zero t).hasDerivAt) (hg.continuous_deriv le_rfl) (a := 0)
      (b := s / (2 * π)) (q := 0) fun t _ => hg0 t
    simp only [sub_zero] at h2
    have h3 : f (Circle.exp s) = g (s / (2 * π)) := by
      rw [← h, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    rw [Circle.coe_exp, Circle.coe_unitDirection, h3, ← h2]
    nth_rw 2 3 [← Complex.exp_log (hg0 0)]
    rw [← Complex.exp_add, Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub, add_comm]
    congr 1
    apply Complex.ext <;> simp

namespace BareCurves

/-- Loops in one of the two solid tori are homotopic if they run round it equally often. -/
theorem homotopic_of_degree_eq {p q : C(Circle, thickening tubeRegion)} {r : ℝ} (hr : 0 ≤ r)
    (h : openRing r ⊆ tubeRegion) (hp : ∀ z, shadow (p z).1 ∈ openRing r)
    (hq : ∀ z, shadow (q z).1 ∈ openRing r) {f g : C(Circle, Circle)}
    (hf : ∀ z, shadow (p z).1 = ‖shadow (p z).1‖ * (f z : ℂ))
    (hg : ∀ z, shadow (q z).1 = ‖shadow (q z).1‖ * (g z : ℂ))
    (hfg : Circle.degree f = Circle.degree g) : p.Homotopic q := by
  obtain ⟨G⟩ := Circle.homotopic_of_degree_eq hfg
  have hs : Continuous shadow := (contDiff_shadow (n := 0)).continuous
  let ρ (x : unitInterval × Circle) : ℝ :=
    (1 - x.1) * ‖shadow (p x.2).1‖ + x.1 * ‖shadow (q x.2).1‖
  let H (x : unitInterval × Circle) : EuclideanSpace ℝ (Fin 3) :=
    !₂[ρ x * (G x : ℂ).re, ρ x * (G x : ℂ).im, (1 - x.1) * (p x.2).1 2 + x.1 * (q x.2).1 2]
  have hH (x) : shadow (H x) = ρ x * G x := by
    apply Complex.ext <;> simp [shadow, H]
  have hρ (x) : ρ x ∈ Ioo r (2 * r) := (convex_Ioo r (2 * r)) (hp x.2) (hq x.2)
    (sub_nonneg.2 x.1.2.2) x.1.2.1 (sub_add_cancel _ _)
  have hm (x) : H x ∈ thickening tubeRegion := by
    refine isOpen_tubeRegion.interior_eq.symm.subset (h ?_)
    rw [hH]
    change ‖_‖ ∈ Ioo r (2 * r)
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hr.trans (hρ x).1.le)]
    exact hρ x
  have hρc : Continuous ρ := by fun_prop
  have hc : Continuous H := by fun_prop
  have he {x : EuclideanSpace ℝ (Fin 3)} {ρ : ℝ} {z : ℂ} (hx : shadow x = ρ * z) :
      !₂[ρ * z.re, ρ * z.im, x 2] = x := by
    have h1 := congrArg Complex.re hx
    have h2 := congrArg Complex.im hx
    ext i
    fin_cases i
    · simpa [shadow] using h1.symm
    · simpa [shadow] using h2.symm
    · rfl
  refine ⟨⟨⟨fun x => ⟨H x, hm x⟩, hc.subtype_mk _⟩, fun z => Subtype.ext ?_,
    fun z => Subtype.ext ?_⟩⟩
  · refine Eq.trans ?_ (he (hf z))
    simp [H, ρ]
  · refine Eq.trans ?_ (he (hg z))
    simp [H, ρ]

/-- The boundary of a curve that winds `k` times round the tube winds `k` times round each of the
two solid tori. -/
theorem exists_sum_turn_eq {a a' : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube}
    (hσ : IsProductForm a a' σ) {u : BareMap (range tubeBrane)}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ u.toFun) {k : ℕ}
    (hk : area u σ = k * (2 * π * Real.log 2 * a)) {n : ℕ} {γ : Fin n → ℝ → u.carrier}
    (hγ : IsBoundaryLoops γ) {m : Fin n → ℝ → thickening tubeRegion}
    (hm : ∀ j t, tubeBrane (m j t) = u.toFun (γ j t)) :
    (∀ j, ContDiff ℝ ∞ fun t => shadow (m j t).1) ∧ ∃ J : Finset (Fin n),
      (∀ j t, shadow (m j t).1 ∈ openRing 1 ↔ j ∈ J) ∧
      (∀ j t, shadow (m j t).1 ∈ openRing (1 / 4) ↔ j ∉ J) ∧
      (∑ j ∈ J, ∫ t in (0 : ℝ)..1, (deriv (fun t => shadow (m j t).1) t / shadow (m j t).1).im =
        2 * π * k) ∧
      ∑ j ∈ Jᶜ, ∫ t in (0 : ℝ)..1, (deriv (fun t => shadow (m j t).1) t / shadow (m j t).1).im =
        2 * π * k := by
  have hz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ fun p => (u.toFun p).1 0 :=
    (contDiff_apply ℝ ℂ 0).contMDiff.comp (contMDiff_subtype_val.comp hu)
  have hs (j) : ContDiff ℝ ∞ fun t => (m j t).1 := contDiff_iff_contDiffAt.2 fun t => by
    have h1 : ContDiff ℝ ∞ fun t => (u.toFun (γ j t)).1 :=
      contMDiff_iff_contDiff.1 (contMDiff_subtype_val.comp (hu.comp (hγ.1 j).1))
    refine ((contDiffAt_tubeInverse ⟨_, hm j t⟩).comp t h1.contDiffAt).congr_of_eventuallyEq
      (.of_forall fun s => ?_)
    exact (tubeInverse_tubeBrane _).symm.trans (congrArg (fun z : tube => tubeInverse z) (hm j s))
  have hsh (j) : ContDiff ℝ ∞ fun t => shadow (m j t).1 := contDiff_shadow.comp (hs j)
  refine ⟨hsh, ?_⟩
  have hmd (j) : Differentiable ℝ fun t => shadow (m j t).1 := (hsh j).differentiable (by simp)
  have hzd (j) : Differentiable ℝ fun t => (tubeBrane (m j t)).1 0 := by
    simp only [hm]
    exact (contMDiff_iff_contDiff.1 (hz.comp (hγ.1 j).1)).differentiable (by simp)
  have hL' (j t) : shadow (m j t).1 ∈ openRing 1 ∪ openRing (1 / 4) := by
    rw [union_comm, ← tubeRegion_eq]
    exact interior_subset (m j t).2
  obtain ⟨J, hJ⟩ := exists_forall_mem_iff (isOpen_openRing 1) (isOpen_openRing (1 / 4))
    (disjoint_openRing (by norm_num)).symm (c := fun _ j t => (m j t).1)
    (fun j => (hs j).continuous.comp continuous_snd) fun _ _ => hL'
  replace hJ := hJ 0 (by simp)
  have hJ' (j t) : shadow (m j t).1 ∈ openRing (1 / 4) ↔ j ∉ J := by
    rw [← hJ j t]
    exact ⟨fun h => disjoint_left.1 (disjoint_openRing (by norm_num)) h, (hL' j t).resolve_left⟩
  let T (j : Fin n) (t : ℝ) : ℝ :=
    (deriv (fun t => (tubeBrane (m j t)).1 0) t / (tubeBrane (m j t)).1 0).im
  have ho (j) (hj : j ∈ J) := norm_eq_two_and_turn_eq (hmd j) (hzd j) fun t => (hJ j t).2 hj
  have hi (j) (hj : j ∈ Jᶜ) := norm_eq_one_and_turn_eq (hmd j) (hzd j) fun t =>
    (hJ' j t).2 (Finset.mem_compl.1 hj)
  have hsum : ∑ j, ∫ t in (0 : ℝ)..1, T j t = 0 := by
    simpa only [T, hm] using sum_turn_eq_zero hγ hz fun p => tube_apply_zero_ne_zero _
  have harea : a * ∑ j, ∫ t in (0 : ℝ)..1, Real.log ‖(tubeBrane (m j t)).1 0‖ * T j t =
      k * (2 * π * Real.log 2 * a) := by
    simpa only [T, hm] using (area_eq_sum hσ hu hγ).symm.trans hk
  rw [← Finset.sum_add_sum_compl J] at hsum harea
  have h5 (j) (hj : j ∈ J) : ∫ t in (0 : ℝ)..1, Real.log ‖(tubeBrane (m j t)).1 0‖ * T j t =
      Real.log 2 * ∫ t in (0 : ℝ)..1, T j t := by
    simp only [(ho j hj _).1, intervalIntegral.integral_const_mul]
  have h6 (j) (hj : j ∈ Jᶜ) :
      ∫ t in (0 : ℝ)..1, Real.log ‖(tubeBrane (m j t)).1 0‖ * T j t = 0 := by
    simp [(hi j hj _).1]
  rw [Finset.sum_congr rfl h5, Finset.sum_congr rfl h6, Finset.sum_const_zero, add_zero,
    ← Finset.mul_sum] at harea
  have h7 : ∑ j ∈ J, ∫ t in (0 : ℝ)..1, T j t = 2 * π * k := by
    refine mul_left_cancel₀ (mul_ne_zero hσ.1.ne' (Real.log_pos one_lt_two).ne') ?_
    rw [mul_assoc, harea]
    ring
  refine ⟨J, hJ, hJ', (Finset.sum_congr rfl fun j hj => by simp only [(ho j hj _).2, T]).trans h7,
    (Finset.sum_congr rfl fun j hj => (by
      simp only [(hi j hj _).2, intervalIntegral.integral_neg, T] :
        _ = -∫ t in (0 : ℝ)..1, T j t)).trans ?_⟩
  rw [Finset.sum_neg_distrib, ← h7, neg_eq_iff_add_eq_zero, add_comm]
  exact hsum

variable
  {closes₁ closes₂ : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}

/-- **Two tests of frames along the boundary** of a curve that winds `k` times round the tube. -/
theorem prod_eq_pow_of_area_eq (h₁ : IsSpinTest closes₁) (h₂ : IsSpinTest closes₂)
    {c : Fin 2 → C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion))}
    (hc : ∀ k z, ∃ r : ℝ, 0 < r ∧ (r < 3 / 4 ↔ k = 0) ∧
      shadow ((c k z).1.1 : EuclideanSpace ℝ (Fin 3)) = r * (z : ℂ)) {ε : ℤˣ}
    (hε : ε = 1 ↔ ((closes₁ (c 0) ↔ closes₂ (c 0)) ↔ (closes₁ (c 1) ↔ closes₂ (c 1))))
    {a a' : ℝ} {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube} (hσ : IsProductForm a a' σ)
    {u : BareMap (range tubeBrane)} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ u.toFun) {k : ℕ}
    (hk : area u σ = k * (2 * Real.pi * Real.log 2 * a)) {n : ℕ} {γ : Fin n → ℝ → u.carrier}
    (hγ : IsBoundaryLoops γ)
    {b : Fin n → C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion))}
    (hb : ∀ j t, tubeBrane (b j (Circle.exp (2 * Real.pi * t))).1.1 = u.toFun (γ j t))
    {δ : Fin n → ℤˣ} (hδ : ∀ j, δ j = 1 ↔ (closes₁ (b j) ↔ closes₂ (b j))) :
    ∏ j, δ j = ε ^ k := by
  classical
  obtain ⟨hsh, J, hJ, hJ', h1, h2⟩ := exists_sum_turn_eq hσ hu hk hγ hb
  have hs : Continuous shadow := (contDiff_shadow (n := 0)).continuous
  have hexp (z : Circle) : ∃ t : ℝ, Circle.exp (2 * π * t) = z := by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨s / (2 * π), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  let p (j : Fin n) : C(Circle, ℂ) :=
    ⟨fun z => shadow (OrientedFrameBundle.proj (b j z)).1, by fun_prop⟩
  have hp0 (j z) : p j z ≠ 0 := fun h => by
    have h3 : p j z ∈ tubeRegion := interior_subset (b j z).1.1.2
    norm_num [h, tubeRegion] at h3
  let w (j : Fin n) : ℤ := Circle.degree (Circle.unitDirection (p j) (hp0 j))
  have hw (j : Fin n) := Circle.integral_turn_eq (hp0 j) ((hsh j).of_le (by simp)) fun t => rfl
  have hsum {I : Finset (Fin n)} (h : ∑ j ∈ I, ∫ t in (0 : ℝ)..1,
      (deriv (fun t => shadow (b j (Circle.exp (2 * π * t))).1.1.1) t /
        shadow (b j (Circle.exp (2 * π * t))).1.1.1).im = 2 * π * k) : ∑ j ∈ I, w j = k := by
    rw [Finset.sum_congr rfl fun j _ => hw j, ← Finset.mul_sum] at h
    exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' h
  -- the signs of the two circles
  let e (i : Fin 2) : ℤˣ := if closes₁ (c i) ↔ closes₂ (c i) then 1 else -1
  have he : ε = e 1 * e 0 := by
    obtain h3 | h3 := Int.units_eq_one_or ε <;> simp only [h3, true_iff, e] at hε ⊢ <;>
      split_ifs at * <;> simp_all
  have key (i : Fin 2) {r : ℝ} (hr : 0 ≤ r) (h : openRing r ⊆ tubeRegion)
      (hi : ∀ z, shadow (c i z).1.1.1 ∈ openRing r) (j : Fin n)
      (hj : ∀ t, shadow (b j (Circle.exp (2 * π * t))).1.1.1 ∈ openRing r) : δ j = e i ^ w j := by
    have h3 := h₁.iff_iff_of_homotopic h₂ (c := b j)
      (c' := (c i).comp ⟨fun z => z ^ w j, continuous_zpow _⟩)
      (homotopic_of_degree_eq hr h (fun z => by
        obtain ⟨t, rfl⟩ := hexp z
        exact hj t) (fun z => hi _) (f := Circle.unitDirection (p j) (hp0 j))
        (g := ⟨fun z => z ^ w j, continuous_zpow _⟩)
        (fun z => (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2
          (norm_ne_zero_iff.2 (hp0 j z)))).symm)
        (fun z => ?_) (Circle.degree_zpow _).symm)
    · rw [h₁.comp_zpow_iff, h₂.comp_zpow_iff, ← hδ] at h3
      obtain hw | hw := Int.even_or_odd (w j)
      · rw [h3.2 (by simp [hw])]
        obtain he | he := Int.units_eq_one_or (e i) <;> simp [he, hw.neg_one_zpow]
      · rw [← Int.not_even_iff_odd] at hw
        simp only [hw, or_false] at h3
        by_cases he : closes₁ (c i) ↔ closes₂ (c i)
        · rw [h3.2 he, show e i = 1 from if_pos he, one_zpow]
        · rw [show e i = -1 from if_neg he, (Int.not_even_iff_odd.1 hw).neg_one_zpow]
          exact Int.units_ne_iff_eq_neg.1 fun h => he (h3.1 h)
    · obtain ⟨s, h0, -, hs⟩ := hc i (z ^ w j)
      change shadow (c i (z ^ w j)).1.1.1 =
        ‖shadow (c i (z ^ w j)).1.1.1‖ * ((z ^ w j : Circle) : ℂ)
      rw [hs, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
  have hc' (i z) : shadow (c i z).1.1.1 ∈ openRing (1 / 4) ∪ openRing 1 ∧
      (‖shadow (c i z).1.1.1‖ < 3 / 4 ↔ i = 0) := by
    obtain ⟨r, h0, hr, hs⟩ := hc i z
    refine ⟨tubeRegion_eq ▸ interior_subset (c i z).1.1.2, ?_⟩
    rwa [hs, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
  have h3 (j) (hj : j ∈ J) : δ j = e 1 ^ w j :=
    key 1 zero_le_one (tubeRegion_eq ▸ subset_union_right) (fun z => (hc' 1 z).1.resolve_left
      fun h => one_ne_zero ((hc' 1 z).2.1 (h.2.trans (by norm_num)))) j fun t => (hJ j t).2 hj
  have h4 (j) (hj : j ∈ Jᶜ) : δ j = e 0 ^ w j :=
    key 0 (by norm_num) (tubeRegion_eq ▸ subset_union_left) (fun z => (hc' 0 z).1.resolve_right
      fun h => (((hc' 0 z).2.2 rfl).trans (by norm_num)).not_gt h.1) j
        fun t => (hJ' j t).2 (Finset.mem_compl.1 hj)
  have h5 {I : Finset (Fin n)} (h : ∑ j ∈ I, w j = k) (x : ℤˣ) : ∏ j ∈ I, x ^ w j = x ^ k := by
    rw [← zpow_natCast, ← h]
    exact (map_prod (zpowersHom ℤˣ x) (fun j => Multiplicative.ofAdd (w j)) I).symm
  rw [← Finset.prod_mul_prod_compl J, Finset.prod_congr rfl h3, Finset.prod_congr rfl h4,
    h5 (hsum h1), h5 (hsum h2), he, mul_pow]

end BareCurves
