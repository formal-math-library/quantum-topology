/-
Arcs that are never horizontal are graphs over the height.
-/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Arcs over the height

A smooth function on the line whose derivative is positive on the unit interval has there a smooth
inverse that is defined on the whole line.  So an arc in space whose velocity is never horizontal is
the graph of a smooth function of the height.

## Main statements

* `Checks.GeometricBraid.exists_contDiff_inverse`
* `Checks.GeometricBraid.exists_graph`
-/

open Set Filter intervalIntegral
open scoped ContDiff Manifold Topology

noncomputable section

namespace Checks.GeometricBraid

/-- A smooth function with positive derivative on the unit interval has there a smooth inverse that
is defined everywhere. -/
theorem exists_contDiff_inverse {z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z)
    (hz' : ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv z t) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ ∀ t ∈ Icc (0 : ℝ) 1, τ (z t) = t := by
  have hd : ContDiff ℝ ∞ (deriv z) := (contDiff_infty_iff_deriv.1 hz).2
  -- a lower bound for the derivative near the interval
  obtain ⟨m, hm0, hm1, hm⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, m < deriv z t := by
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
      hd.continuous.continuousOn
    refine ⟨min (deriv z t₀ / 2) 1, lt_min (half_pos (hz' t₀ ht₀)) one_pos, min_le_right _ _,
      fun t ht => (min_le_left _ _).trans_lt ?_⟩
    have h1 := hz' t₀ ht₀
    have h2 : deriv z t₀ ≤ deriv z t := hmin ht
    linarith
  -- a positive function that is the derivative on the interval and at least `m` everywhere
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) 𝓘(ℝ)
    (s := {t | deriv z t ≤ m}) (t := Icc (0 : ℝ) 1) (isClosed_le hd.continuous continuous_const)
    isClosed_Icc (Set.disjoint_left.2 fun t ht ht' => (hm t ht').not_ge ht)
  have hχc : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  let d : ℝ → ℝ := fun t => χ t * deriv z t + (1 - χ t)
  have hdc : ContDiff ℝ ∞ d := (hχc.mul hd).add (contDiff_const.sub hχc)
  have hdm : ∀ t, m ≤ d t := fun t => by
    rcases le_or_gt (deriv z t) m with h | h
    · have h0 : χ t = 0 := hχ0 h
      simpa [d, h0] using hm1
    · have h1 := hχ t
      show m ≤ χ t * deriv z t + (1 - χ t)
      nlinarith [h1.1, h1.2]
  have hdz : ∀ t ∈ Icc (0 : ℝ) 1, d t = deriv z t := fun t ht => by
    have h1 : χ t = 1 := hχ1 ht
    simp [d, h1]
  -- its primitive
  let ζ : ℝ → ℝ := fun t => z 0 + ∫ u in (0 : ℝ)..t, d u
  have hζ : ∀ t, HasDerivAt ζ (d t) t := fun t =>
    (hdc.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  have hζd : deriv ζ = d := funext fun t => (hζ t).deriv
  have hζc : ContDiff ℝ ∞ ζ :=
    contDiff_infty_iff_deriv.2 ⟨fun t => (hζ t).differentiableAt, hζd ▸ hdc⟩
  have hζz : ∀ t ∈ Icc (0 : ℝ) 1, ζ t = z t := fun t ht => by
    have h1 : ∫ u in (0 : ℝ)..t, d u = ∫ u in (0 : ℝ)..t, deriv z u :=
      integral_congr fun u hu => hdz u (by
        rw [uIcc_of_le ht.1] at hu
        exact ⟨hu.1, hu.2.trans ht.2⟩)
    have h2 : ∫ u in (0 : ℝ)..t, deriv z u = z t - z 0 :=
      integral_deriv_eq_sub (fun u _ => hz.differentiable (by simp) u)
        (hd.continuous.intervalIntegrable _ _)
    show z 0 + ∫ u in (0 : ℝ)..t, d u = z t
    rw [h1, h2, add_sub_cancel]
  have hmono : StrictMono ζ := strictMono_of_deriv_pos fun t => by
    rw [hζd]
    exact hm0.trans_le (hdm t)
  have hgrow : ∀ ⦃x y : ℝ⦄, x ≤ y → m * (y - x) ≤ ζ y - ζ x :=
    mul_sub_le_image_sub_of_le_deriv (hζc.differentiable (by simp)) fun t => by
      rw [hζd]
      exact hdm t
  have hsurj : Function.Surjective ζ := hζc.continuous.surjective
    (tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun t (ht : 0 ≤ t) => by
        have := hgrow ht
        show ζ 0 + m * t ≤ ζ t
        linarith) (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop hm0)))
    (tendsto_atBot_mono' _ ((eventually_le_atBot 0).mono fun t (ht : t ≤ 0) => by
        have := hgrow ht
        show ζ t ≤ ζ 0 + m * t
        linarith) (tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot hm0)))
  let e : ℝ ≃ₜ ℝ := (hmono.orderIsoOfSurjective ζ hsurj).toHomeomorph
  refine ⟨e.symm, e.contDiff_symm_deriv (f' := d) (fun t => (hm0.trans_le (hdm t)).ne') hζ hζc,
    fun t ht => ?_⟩
  rw [← hζz t ht]
  exact e.symm_apply_apply t

/-- A smooth function that is larger at `1` than at `0` and has no critical point in between is
increasing. -/
theorem deriv_pos_of_ne {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ t ∈ Icc (0 : ℝ) 1, deriv f t ≠ 0) (h01 : f 0 < f 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv f t := by
  intro t ht
  by_contra hneg
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope f one_pos hf.continuous.continuousOn
    (hf.differentiable (by simp)).differentiableOn
  have hc0 : 0 ≤ deriv f c := by
    rw [hcd]
    exact (div_pos (sub_pos.2 h01) (by norm_num)).le
  obtain ⟨u, hu, hu0⟩ := isPreconnected_Icc.intermediate_value ht (Ioo_subset_Icc_self hc)
    (contDiff_infty_iff_deriv.1 hf).2.continuous.continuousOn ⟨not_lt.1 hneg, hc0⟩
  exact hf' u hu hu0

/-- An arc that starts at the top, ends at the bottom and whose velocity is never horizontal is a
graph over the height. -/
theorem exists_graph_of_top {a : ℝ → ℝ × ℝ × ℝ} (ha : ContDiff ℝ ∞ a)
    (ha' : ∀ t ∈ Icc (0 : ℝ) 1, (deriv a t).2.2 ≠ 0) {p q : ℝ × ℝ} (h0 : a 0 = (p.1, p.2, 1))
    (h1 : a 1 = (q.1, q.2, 0)) : ∃ g : ℝ → ℝ × ℝ, ContDiff ℝ ∞ g ∧ g 0 = p ∧ g 1 = q ∧
      a '' Icc 0 1 = (fun s => ((g s).1, (g s).2, 1 - s)) '' Icc 0 1 := by
  let f : ℝ → ℝ := fun t => 1 - (a t).2.2
  have hf : ContDiff ℝ ∞ f := contDiff_const.sub (contDiff_snd.comp (contDiff_snd.comp ha))
  have hfd : ∀ t, deriv f t = -(deriv a t).2.2 := fun t => by
    have h : HasDerivAt (fun t => (a t).2.2) (deriv a t).2.2 t :=
      (ha.differentiable (by simp) t).hasDerivAt.snd.snd
    exact (h.const_sub 1).deriv
  have hf0 : f 0 = 0 := by simp [f, h0]
  have hf1 : f 1 = 1 := by simp [f, h1]
  have hpos := deriv_pos_of_ne hf (fun t ht => by
    rw [hfd]
    exact neg_ne_zero.2 (ha' t ht)) (by rw [hf0, hf1]; exact one_pos)
  obtain ⟨τ, hτ, hτf⟩ := exists_contDiff_inverse hf hpos
  have hmono : MonotoneOn f (Icc 0 1) := (strictMonoOn_of_deriv_pos (convex_Icc 0 1)
    hf.continuous.continuousOn fun t ht => hpos t (interior_subset ht)).monotoneOn
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hτ0 : τ 0 = 0 := by simpa only [hf0] using hτf 0 h01
  have hτ1 : τ 1 = 1 := by simpa only [hf1] using hτf 1 h11
  have hat : ∀ t ∈ Icc (0 : ℝ) 1, ((a (τ (f t))).1, (a (τ (f t))).2.1, 1 - f t) = a t :=
    fun t ht => by
      rw [hτf t ht]
      simp [f]
  refine ⟨fun s => ((a (τ s)).1, (a (τ s)).2.1), (contDiff_fst.comp (ha.comp hτ)).prodMk
    (contDiff_fst.comp (contDiff_snd.comp (ha.comp hτ))), by simp [hτ0, h0], by simp [hτ1, h1], ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨f t, ⟨hf0 ▸ hmono h01 ht ht.1, hf1 ▸ hmono ht h11 ht.2⟩, hat t ht⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := isPreconnected_Icc.intermediate_value h01 h11
      hf.continuous.continuousOn (by rw [hf0, hf1]; exact hs)
    exact ⟨t, ht, (hat t ht).symm⟩

/-- **An arc whose velocity is never horizontal is a graph over the height.** -/
theorem exists_graph {a : ℝ → ℝ × ℝ × ℝ} (ha : ContDiff ℝ ∞ a)
    (ha' : ∀ t ∈ Icc (0 : ℝ) 1, (deriv a t).2.2 ≠ 0) {p q : ℝ × ℝ}
    (hpq : ({a 0, a 1} : Set (ℝ × ℝ × ℝ)) = {(p.1, p.2, 1), (q.1, q.2, 0)}) :
    ∃ g : ℝ → ℝ × ℝ, ContDiff ℝ ∞ g ∧ g 0 = p ∧ g 1 = q ∧
      a '' Icc 0 1 = (fun s => ((g s).1, (g s).2, 1 - s)) '' Icc 0 1 := by
  rcases Set.pair_eq_pair_iff.1 hpq with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact exists_graph_of_top ha ha' h0 h1
  · have hrev : (fun t : ℝ => 1 - t) '' Icc 0 1 = Icc 0 1 := by simp
    have hd : ∀ t, deriv (fun t => a (1 - t)) t = -deriv a (1 - t) := fun t =>
      deriv_comp_const_sub a 1 t
    obtain ⟨g, hg, hg0, hg1, him⟩ := exists_graph_of_top (a := fun t => a (1 - t))
      (ha.comp (contDiff_const.sub contDiff_id)) (fun t ht => by
        rw [hd]
        exact neg_ne_zero.2 (ha' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩))
      (by simpa using h1) (by simpa using h0)
    exact ⟨g, hg, hg0, hg1, (congrArg (a '' ·) hrev.symm).trans ((image_image a _ _).trans him)⟩

end Checks.GeometricBraid
