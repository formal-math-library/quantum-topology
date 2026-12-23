/-
Returning arcs behind the strings are isotopic to the standard ones.
-/
import Canon.Lemmas.Aarhus.Closure.Middle

/-!
# Returning arcs behind the strings

A returning arc may also run behind the box in the plane `x = p i`: down below the box, up at a
depth `y ≥ 1` and down again. With the offset of the standard arcs to the side it becomes a
curve that is embedded in the projection to the plane of the picture, so that its depth and
then its height can be moved to those of the standard arc.

* `Aarhus.Closure.IsBehind`: returning arcs behind the strings.
* `Aarhus.Closure.IsBehind.returnIsotopic`: they may be replaced by the standard ones.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

variable {n : ℕ}

/-- Returning arcs in the planes `x = p i` that turn below and above the box within the times at
which the standard arcs step aside, and are at a depth at least `1` beside the box. -/
structure IsBehind (p : Fin n → ℝ) (h δ : ℝ) (η : Fin n → ℝ → ℝ × ℝ × ℝ) : Prop where
  plane : ∀ i, ∀ t ∈ Ioo π (2 * π), (η i t).1 = p i
  first : ∀ i, ∀ t ∈ Ioc π (π + 2 * δ), deriv (height (η i)) t < 0
  second : ∀ i, ∀ t ∈ Icc (π + 3 * δ) (2 * π - 3 * δ), 0 < deriv (height (η i)) t
  third : ∀ i, ∀ t ∈ Ico (2 * π - 2 * δ) (2 * π), deriv (height (η i)) t < 0
  below : ∀ i, ∀ t ∈ Ioc π (π + 3 * δ), height (η i) t < 0
  above : ∀ i, ∀ t ∈ Ico (2 * π - 3 * δ) (2 * π), h < height (η i) t
  depth : ∀ i, ∀ t ∈ Ioo π (2 * π), height (η i) t ∈ Icc 0 h → 1 ≤ (η i t).2.1

variable {p : Fin n → ℝ} {h δ ε : ℝ} {γ η : Fin n → ℝ → ℝ × ℝ × ℝ}

/-- **Arcs behind the strings are standard.** Returning arcs behind the strings, equal to those of
a normal picture near their ends, may be replaced by the standard ones. -/
theorem IsBehind.returnIsotopic (hB : IsBehind p h δ η) (hN : IsNormal p h δ γ)
    (hδπ : 8 * δ ≤ π) (hε : 0 < ε) (hsep : ∀ i j, i ≠ j → 2 * ε < |p i - p j|)
    (hη : IsLinkCurves η) {σ : ℝ} (hσ : 0 < σ) (hσδ : σ ≤ δ / 4)
    (hnear : ∀ i, ∀ t ∈ Ioo π (π + σ) ∪ Ioo (2 * π - σ) (2 * π), η i t = γ i t) :
    ReturnIsotopic γ η (standardArc p h δ ε (fun _ => 1) (flatDepth δ)) := by
  have hh := hN.picture.height_pos
  have hδ := hN.delta_pos
  have hπ := Real.pi_pos
  set Z : Fin n → ℝ → ℝ := fun i => height (η i) with hZ
  have hZc : ∀ i, ContDiff ℝ ∞ (Z i) := fun i => contDiff_height (hη.contDiff i)
  have hYc : ∀ i, ContDiff ℝ ∞ fun t => (η i t).2.1 := fun i =>
    contDiff_fst.comp (contDiff_snd.comp (hη.contDiff i))
  have hmem : ∀ t ∈ Ioo π (π + σ) ∪ Ioo (2 * π - σ) (2 * π),
      t ∈ Ioo π (π + δ / 4) ∪ Ioo (2 * π - δ / 4) (2 * π) := fun t ht =>
    ht.imp (fun h' => ⟨h'.1, by linarith [h'.2]⟩) fun h' => ⟨by linarith [h'.1], h'.2⟩
  have hzero : ∀ t ∈ Ioo π (π + δ / 4) ∪ Ioo (2 * π - δ / 4) (2 * π),
      swing δ t = 0 ∧ bump δ t = 0 := fun t ht =>
    ⟨swing_eq_zero hδ (ht.imp (fun h' => by linarith [h'.2]) fun h' => by linarith [h'.1]),
      bump_eq_zero hδ (ht.imp (fun h' => h'.2.le) fun h' => h'.1.le)⟩
  have hrise : ∀ t ∈ Ioo π (π + δ / 4) ∪ Ioo (2 * π - δ / 4) (2 * π), ∀ i,
      γ i t = (p i, 0, rise h δ t) := fun t ht i => by
    rw [← standardArc_near hN hδπ (fun _ => (1 : ℝ)) (ε := ε) (Y := flatDepth δ) i ht
      (by simp [flatDepth, (hzero t ht).2]), standardArc]
    simp [flatDepth, (hzero t ht).1, (hzero t ht).2]
  have habs : ∀ a ∈ Icc (0 : ℝ) 1, ∀ t, |a * swing δ t| ≤ 1 := fun a ha t => by
    rw [abs_of_nonneg (mul_nonneg ha.1 (swing_mem δ t).1)]
    exact mul_le_one₀ ha.2 (swing_mem δ t).1 (swing_mem δ t).2
  -- aside
  set C₁ : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ :=
    fun a i t => (p i + a * swing δ t * ε, (η i t).2.1, Z i t) with hC₁
  have key₁ := returnIsotopic_of_family hN C₁
    (fun i => ((contDiff_const.add ((contDiff_fst.mul
      ((contDiff_swing δ).comp contDiff_snd)).mul contDiff_const)).prodMk
      (((hYc i).comp contDiff_snd).prodMk ((hZc i).comp contDiff_snd))).contDiffOn)
    hσ (fun a i t ht => ?_) (fun a _ i t ht hd => ?_) (fun a ha i j x hx t ht he => ?_)
    (fun a _ i t ht => ?_)
  rotate_left
  · simp only [hC₁, hZ, height, (hzero t (hmem t ht)).1, mul_zero, zero_mul, add_zero,
      hnear i t ht, hrise t (hmem t ht) i]
  · have hηd := (((hη.contDiff i).differentiable (by simp)) t).hasDerivAt
    have hD : HasDerivAt (C₁ a i)
        (a * deriv (swing δ) t * ε, (deriv (η i) t).2.1, (deriv (η i) t).2.2) t :=
      ((((((contDiff_swing δ).differentiable (by simp)) t).hasDerivAt.const_mul a).mul_const ε)
        |>.const_add (p i)).prodMk ((TangleB.hasDerivAt_coords hηd).2.1.prodMk
          (TangleB.hasDerivAt_coords hηd).2.2)
    rw [hD.deriv, Prod.ext_iff, Prod.ext_iff] at hd
    refine hη.deriv_ne i t (Prod.ext ?_ (Prod.ext hd.2.1 hd.2.2))
    have hev : (fun x => (η i x).1) =ᶠ[𝓝 t] fun _ => p i :=
      eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) (hB.plane i)
    exact (TangleB.hasDerivAt_coords hηd).1.deriv.symm.trans
      (hev.deriv_eq.trans (deriv_const t _))
  · simp only [hC₁, hZ, Prod.mk.injEq] at he
    obtain ⟨h1, h2, h3⟩ := he
    obtain rfl := eq_of_standard_fst (i := i) (j := j) hε hsep (habs a ha x) (habs a ha t) h1
    obtain ⟨-, k, hk⟩ := hη.injective i i x t
      (Prod.ext ((hB.plane i x hx).trans (hB.plane i t ht).symm) (Prod.ext h2 h3))
    refine ⟨rfl, ?_⟩
    have hk1 : (k : ℝ) * (2 * π) < 1 * (2 * π) := by linarith [hx.2, ht.1]
    have hk2 : (-1 : ℝ) * (2 * π) < k * (2 * π) := by linarith [hx.1, ht.2]
    have h4 : k < 1 := by exact_mod_cast lt_of_mul_lt_mul_right hk1 Real.two_pi_pos.le
    have h5 : -1 < k := by exact_mod_cast lt_of_mul_lt_mul_right hk2 Real.two_pi_pos.le
    obtain rfl : k = 0 := by omega
    simp only [Int.cast_zero, zero_mul] at hk
    linarith
  · by_cases hz : Z i t ∈ Icc 0 h
    · exact Or.inr (hB.depth i t ht hz)
    · exact Or.inl fun hcon => hz hcon.2
  -- the depth and then the height
  have hlo : ∀ i, StrictAntiOn (Z i) (Ioc π (π + 2 * δ)) := fun i =>
    (strictMonoOn_of_deriv ((hZc i).differentiable (by simp)) (convex_Ioc _ _)).2 (hB.first i)
  have hmid : ∀ i, StrictMonoOn (Z i) (Icc (π + 3 * δ) (2 * π - 3 * δ)) := fun i =>
    (strictMonoOn_of_deriv ((hZc i).differentiable (by simp)) (convex_Icc _ _)).1 (hB.second i)
  have hhi : ∀ i, StrictAntiOn (Z i) (Ico (2 * π - 2 * δ) (2 * π)) := fun i =>
    (strictMonoOn_of_deriv ((hZc i).differentiable (by simp)) (convex_Ico _ _)).2 (hB.third i)
  have hmiddle : ∀ i, ∀ t ∈ Ioo π (2 * π), Z i t ∈ Icc 0 h →
      t ∈ Icc (π + 3 * δ) (2 * π - 3 * δ) := fun i t ht hz =>
    ⟨not_lt.1 fun h' => (hB.below i t ⟨ht.1, h'.le⟩).not_ge hz.1,
      not_lt.1 fun h' => (hB.above i t ⟨h'.le, ht.2⟩).not_ge hz.2⟩
  set C₂ : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ := fun a i t =>
    (p i + 1 * swing δ t * ε, (1 - a) * (η i t).2.1 + a * flatDepth δ i t, Z i t) with hC₂
  have key₂ := returnIsotopic_of_family hN C₂
    (fun i => ((contDiff_const.add ((contDiff_const.mul
      ((contDiff_swing δ).comp contDiff_snd)).mul contDiff_const)).prodMk
      ((((contDiff_const.sub contDiff_fst).mul ((hYc i).comp contDiff_snd)).add
        (contDiff_fst.mul (contDiff_const.mul ((contDiff_bump δ).comp contDiff_snd)))).prodMk
          ((hZc i).comp contDiff_snd))).contDiffOn)
    hσ (fun a i t ht => ?_) (fun a _ i t ht hd => ?_) (fun a _ i j x hx t ht he => ?_)
    (fun a ha i t ht => ?_)
  rotate_left
  · simp only [hC₂, hZ, height, flatDepth, (hzero t (hmem t ht)).1, (hzero t (hmem t ht)).2,
      mul_zero, zero_mul, add_zero, hnear i t ht, hrise t (hmem t ht) i]
  · have hw := ((((contDiff_swing δ).differentiable (by simp)) t).hasDerivAt.const_mul
      (1 : ℝ)).mul_const ε |>.const_add (p i)
    have hy : DifferentiableAt ℝ
        (fun x => (1 - a) * (η i x).2.1 + a * flatDepth δ i x) t :=
      ((contDiff_const.mul (hYc i)).add (contDiff_const.mul
        (contDiff_const.mul (contDiff_bump δ)))).differentiable (by simp) t
    have hD : HasDerivAt (C₂ a i) _ t :=
      hw.prodMk (hy.hasDerivAt.prodMk (((hZc i).differentiable (by simp)) t).hasDerivAt)
    rw [hD.deriv, Prod.ext_iff, Prod.ext_iff] at hd
    exact (deriv_swing_or hδ hδπ (fun a' => (hB.first i t ⟨ht.1, a'⟩).ne)
      (fun a' => (hB.second i t a').ne') fun a' => (hB.third i t ⟨a', ht.2⟩).ne).elim
      (fun h' => h' (by simpa [hε.ne'] using hd.1)) fun h' => h' hd.2.2
  · simp only [hC₂, one_mul, Prod.mk.injEq] at he
    obtain ⟨h1, -, h3⟩ := he
    have hone := habs 1 ⟨zero_le_one, le_rfl⟩
    obtain rfl := eq_of_standard_fst (i := i) (j := j) hε hsep
      (by simpa using hone x) (by simpa using hone t) h1
    exact ⟨rfl, eq_of_swing_of_monotone hδ hδπ hh (hlo i) (hmid i) (hhi i) (hB.below i)
      (hB.above i) hx ht (mul_right_cancel₀ hε.ne' (add_left_cancel h1)) h3⟩
  · by_cases hz : Z i t ∈ Icc 0 h
    · refine Or.inr ?_
      obtain ⟨h1, h2⟩ := hmiddle i t ht hz
      show 1 ≤ (1 - a) * (η i t).2.1 + a * (2 * bump δ t)
      rw [bump_eq_one hδ (by linarith) (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left (hB.depth i t ht hz) (sub_nonneg.2 ha.2), ha.1]
    · exact Or.inl fun hcon => hz hcon.2
  set C₃ : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ := fun a i t =>
    (p i + 1 * swing δ t * ε, flatDepth δ i t, (1 - a) * Z i t + a * rise h δ t) with hC₃
  have key₃ := returnIsotopic_of_family hN C₃
    (fun i => ((contDiff_const.add ((contDiff_const.mul
      ((contDiff_swing δ).comp contDiff_snd)).mul contDiff_const)).prodMk
      ((contDiff_const.mul ((contDiff_bump δ).comp contDiff_snd)).prodMk
        (((contDiff_const.sub contDiff_fst).mul ((hZc i).comp contDiff_snd)).add
          (contDiff_fst.mul ((contDiff_rise h δ).comp contDiff_snd))))).contDiffOn)
    hσ (fun a i t ht => ?_) (fun a ha i t ht hd => ?_) (fun a ha i j x hx t ht he => ?_)
    (fun a ha i t ht => ?_)
  rotate_left
  · simp only [hC₃, hZ, height, flatDepth, (hzero t (hmem t ht)).1, (hzero t (hmem t ht)).2,
      mul_zero, zero_mul, add_zero, hnear i t ht, hrise t (hmem t ht) i]
    exact Prod.ext rfl (Prod.ext rfl (by ring))
  · have hw := ((((contDiff_swing δ).differentiable (by simp)) t).hasDerivAt.const_mul
      (1 : ℝ)).mul_const ε |>.const_add (p i)
    have hy : DifferentiableAt ℝ (flatDepth δ i) t :=
      (contDiff_const.mul (contDiff_bump δ)).differentiable (by simp) t
    have hz : HasDerivAt (fun x => (1 - a) * Z i x + a * rise h δ x)
        ((1 - a) * deriv (Z i) t + a * deriv (rise h δ) t) t :=
      ((((hZc i).differentiable (by simp)) t).hasDerivAt.const_mul _).add
        ((((contDiff_rise h δ).differentiable (by simp)) t).hasDerivAt.const_mul a)
    have hD : HasDerivAt (C₃ a i) _ t := hw.prodMk (hy.hasDerivAt.prodMk hz)
    rw [hD.deriv, Prod.ext_iff, Prod.ext_iff] at hd
    have hr := deriv_rise (t := t) hh hδ hδπ
    refine (deriv_swing_or (f := fun x => (1 - a) * Z i x + a * rise h δ x) hδ hδπ
      (fun a' => ?_) (fun a' => ?_) (fun a' => ?_)).elim
      (fun h' => h' (by simpa [hε.ne'] using hd.1)) fun h' => h' (hz.deriv.trans hd.2.2)
    all_goals rw [hz.deriv]
    · have h1 : deriv (Z i) t < 0 := hB.first i t ⟨ht.1, a'⟩
      exact ne_of_lt (convex_Iio (0 : ℝ) h1 (hr.1 a') (sub_nonneg.2 ha.2) ha.1
        (sub_add_cancel _ _))
    · have h1 : 0 < deriv (Z i) t := hB.second i t a'
      exact ne_of_gt (convex_Ioi (0 : ℝ) h1 (hr.2.1 a') (sub_nonneg.2 ha.2) ha.1
        (sub_add_cancel _ _))
    · have h1 : deriv (Z i) t < 0 := hB.third i t ⟨a', ht.2⟩
      exact ne_of_lt (convex_Iio (0 : ℝ) h1 (hr.2.2 a') (sub_nonneg.2 ha.2) ha.1
        (sub_add_cancel _ _))
  · simp only [hC₃, Prod.mk.injEq] at he
    obtain ⟨h1, -, h3⟩ := he
    obtain rfl := eq_of_standard_fst (i := i) (j := j) hε hsep
      (habs 1 ⟨zero_le_one, le_rfl⟩ x) (habs 1 ⟨zero_le_one, le_rfl⟩ t) h1
    have hf : Differentiable ℝ (fun x => (1 - a) * Z i x + a * rise h δ x) :=
      (((hZc i).differentiable (by simp)).const_mul _).add
        (((contDiff_rise h δ).differentiable (by simp)).const_mul _)
    have hfd : ∀ x, deriv (fun x => (1 - a) * Z i x + a * rise h δ x) x
        = (1 - a) * deriv (Z i) x + a * deriv (rise h δ) x := fun x =>
      (((((hZc i).differentiable (by simp)) x).hasDerivAt.const_mul _).add
        ((((contDiff_rise h δ).differentiable (by simp)) x).hasDerivAt.const_mul a)).deriv
    have hc : ∀ {u v : ℝ}, u < 0 → v < 0 → (1 - a) * u + a * v < 0 := fun hu hv =>
      convex_Iio (0 : ℝ) hu hv (sub_nonneg.2 ha.2) ha.1 (sub_add_cancel _ _)
    have hw : swing δ x = swing δ t := by
      simpa using mul_right_cancel₀ hε.ne' (add_left_cancel h1)
    refine ⟨rfl, eq_of_swing_of_monotone hδ hδπ hh
      ((strictMonoOn_of_deriv hf (convex_Ioc _ _)).2 fun y hy => ?_)
      ((strictMonoOn_of_deriv hf (convex_Icc _ _)).1 fun y hy => ?_)
      ((strictMonoOn_of_deriv hf (convex_Ico _ _)).2 fun y hy => ?_)
      (fun y hy => hc (hB.below i y hy) (rise_neg hh hδ hδπ hy))
      (fun y hy => convex_Ioi h (hB.above i y hy) (rise_gt hh hδ hδπ hy)
        (sub_nonneg.2 ha.2) ha.1 (sub_add_cancel _ _)) hx ht hw h3⟩
    · rw [hfd]; exact hc (hB.first i y hy) ((deriv_rise hh hδ hδπ).1 hy.2)
    · rw [hfd]
      exact convex_Ioi (0 : ℝ) (hB.second i y hy) ((deriv_rise hh hδ hδπ).2.1 hy)
        (sub_nonneg.2 ha.2) ha.1 (sub_add_cancel _ _)
    · rw [hfd]; exact hc (hB.third i y hy) ((deriv_rise hh hδ hδπ).2.2 hy.1)
  · by_cases hz : (1 - a) * Z i t + a * rise h δ t ∈ Icc 0 h
    · refine Or.inr ?_
      have h1 : π + 3 * δ ≤ t := not_lt.1 fun h' => (convex_Iio (0 : ℝ)
        (hB.below i t ⟨ht.1, h'.le⟩) (rise_neg hh hδ hδπ ⟨ht.1, h'.le⟩)
        (sub_nonneg.2 ha.2) ha.1 (sub_add_cancel _ _)).not_ge hz.1
      have h2 : t ≤ 2 * π - 3 * δ := not_lt.1 fun h' => (convex_Ioi h
        (hB.above i t ⟨h'.le, ht.2⟩) (rise_gt hh hδ hδπ ⟨h'.le, ht.2⟩)
        (sub_nonneg.2 ha.2) ha.1 (sub_add_cancel _ _)).not_ge hz.2
      show 1 ≤ 2 * bump δ t
      rw [bump_eq_one hδ (by linarith) (by linarith)]
      norm_num
    · exact Or.inl fun hcon => hz hcon.2
  -- together
  obtain ⟨η₀, η₁, hη₀, hη₁, hi⟩ := (key₁.trans key₂ fun i t _ => by
    simp [hC₁, hC₂]).trans key₃ fun i t _ => by simp [hC₂, hC₃]
  refine ⟨η₀, η₁, ⟨hη₀.1, fun i => ⟨(hη₀.2 i).1, ((hη₀.2 i).2).trans fun t ht => ?_⟩⟩,
    ⟨hη₁.1, fun i => ⟨(hη₁.2 i).1, ((hη₁.2 i).2).trans fun t _ => ?_⟩⟩, hi⟩
  · simp only [hC₁, zero_mul, add_zero]
    exact Prod.ext (hB.plane i t ht).symm rfl
  · simp [hC₃, standardArc, mul_comm]

end Aarhus.Closure

end
