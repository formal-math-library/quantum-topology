/-
Framed links that are close to each other, with their derivatives, are isotopic.
-/
import Canon.Lemmas.Analysis.PeriodicUniform
import Canon.Lemmas.Knot.Perturbation
import Canon.Lemmas.SkeinStructure.AnnulusBridge.CurveClass

/-!
# Stability of framed links

Framed closed curves that are close to disjoint embedded ones, with their derivatives, are disjoint
and embedded as well, and isotopic to them.

## Main results

* `BareCurves.exists_pos_curveClass_eq`: the links close to a link.
-/

open Function Homfly Set SkeinStructure.BandBridge Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A curve whose derivative is close to a vector has no double point. -/
private theorem eq_of_norm_deriv_sub_le {C : ℝ → R3} (hC : Differentiable ℝ C) {s t K : ℝ} {w : R3}
    (h : ∀ x ∈ uIcc s t, ‖deriv C x - w‖ ≤ K) (hK : K < ‖w‖) (e : C s = C t) : s = t := by
  by_contra hst
  have hd : ∀ x, HasDerivAt (fun x => C x - x • w) (deriv C x - w) x := fun x => by
    simpa using (hC x).hasDerivAt.fun_sub ((hasDerivAt_id' x).smul_const w)
  have h1 := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) h left_mem_uIcc right_mem_uIcc
  rw [e, sub_sub_sub_cancel_left, ← sub_smul, norm_smul, norm_sub_rev s t, mul_comm] at h1
  exact absurd (le_of_mul_le_mul_right h1 (norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hst)))) hK.not_ge

variable {F : Set ℂ} {n : ℕ} {c g : Fin n → ℝ → R3}

/-- Close points of disjoint embedded curves have close parameters. -/
private theorem exists_pos_dist_lt (h : IsCurvesIn F c g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ j j' t t', dist (c j t) (c j' t') < η → j = j' ∧ ∃ m : ℤ, |t - t' - m| < δ := by
  have key : ∀ j j', ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ t t', dist (c j t) (c j' t') < η →
      j = j' ∧ ∃ m : ℤ, |t - t' - m| < δ := fun j j' => by
    have hP : IsClosed {p : ℝ × ℝ | j = j' → ∀ m : ℤ, δ ≤ |p.1 - p.2 - m|} := by
      have e : {p : ℝ × ℝ | j = j' → ∀ m : ℤ, δ ≤ |p.1 - p.2 - m|} =
          ⋂ _ : j = j', ⋂ m : ℤ, {p : ℝ × ℝ | δ ≤ |p.1 - p.2 - m|} := by
        ext p
        simp
      rw [e]
      exact isClosed_iInter fun _ => isClosed_iInter fun m => isClosed_le continuous_const
        ((continuous_fst.sub continuous_snd).sub continuous_const).abs
    set S : Set (ℝ × ℝ) := (Icc 0 1 ×ˢ Icc 0 1) ∩ {p | j = j' → ∀ m : ℤ, δ ≤ |p.1 - p.2 - m|}
    have h1 : ContinuousOn (fun p : ℝ × ℝ => dist (c j p.1) (c j' p.2)) S :=
      (((h.1.contDiff j).continuous.comp continuous_fst).dist
        ((h.1.contDiff j').continuous.comp continuous_snd)).continuousOn
    have h2 : ∀ p ∈ S, 0 < dist (c j p.1) (c j' p.2) := fun p hp => by
      refine dist_pos.2 fun e => ?_
      obtain ⟨hj, m, hm⟩ := h.1.inj _ _ _ _ e
      have := hp.2 hj m
      rw [hm, sub_self, abs_zero] at this
      exact hδ.not_ge this
    obtain ⟨η, hη, hle⟩ :=
      ((isCompact_Icc.prod isCompact_Icc).inter_right hP).exists_forall_le' h1 h2
    filter_upwards [Ioo_mem_nhdsGT hη] with η' hη' t t' hlt
    have hfr : ∀ {f : ℝ → R3}, Periodic f 1 → ∀ t, f (Int.fract t) = f t := fun {f} hf t => by
      have := hf.int_mul ⌊t⌋ (Int.fract t)
      rw [mul_one, Int.fract_add_floor] at this
      exact this.symm
    have hmem : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have h3 : ¬ (j = j' → ∀ m : ℤ, δ ≤ |Int.fract t - Int.fract t' - m|) := fun h3 => by
      have := hle (Int.fract t, Int.fract t') ⟨⟨hmem t, hmem t'⟩, h3⟩
      simp only [hfr (h.1.periodic _)] at this
      exact (hlt.trans hη'.2).not_ge this
    push Not at h3
    obtain ⟨hj, m, hm⟩ := h3
    refine ⟨hj, m + ⌊t⌋ - ⌊t'⌋, ?_⟩
    rwa [show t - t' - ((m + ⌊t⌋ - ⌊t'⌋ : ℤ) : ℝ) = Int.fract t - Int.fract t' - m by
      push_cast
      linarith [Int.fract_add_floor t, Int.fract_add_floor t']]
  obtain ⟨η, h, hη⟩ := ((Filter.eventually_all.2 fun j => Filter.eventually_all.2 (key j)).and
    self_mem_nhdsWithin).exists
  exact ⟨η, hη, h⟩

/-- Values close to those of a framed curve over `F` are over `F` and independent. -/
private theorem exists_pos_mem_thickening (h : IsCurvesIn F c g) :
    ∃ ρ > 0, ∀ j t x y z, dist x (c j t) < ρ → dist y (deriv (c j) t) < ρ → dist z (g j t) < ρ →
      x ∈ thickening F ∧ LinearIndependent ℝ ![y, z] := by
  have hU : IsOpen {p : R3 × R3 × R3 | p.1 ∈ thickening F ∧ LinearIndependent ℝ ![p.2.1, p.2.2]} :=
    ((isOpen_thickening F).preimage continuous_fst).and
      ((isOpen_setOfPred_linearIndependent (𝕜 := ℝ) (E := R3) (ι := Fin 2)).preimage
        (f := fun p : R3 × R3 × R3 => ![p.2.1, p.2.2]) (by fun_prop))
  let P : Fin n → ℝ → R3 × R3 × R3 := fun j t => (c j t, deriv (c j) t, g j t)
  have hP : ∀ j, IsCompact (range (P j)) := fun j => by
    refine Periodic.compact_of_continuous (c := 1) (fun t => ?_) one_ne_zero
      ((h.1.contDiff j).continuous.prodMk (((h.1.contDiff j).continuous_deriv (by simp)).prodMk
        (h.1.contDiff_field j).continuous))
    simp only [P, h.1.periodic j t, h.1.periodic_field j t,
      Knot.Perturbation.periodic_deriv (h.1.periodic j) t]
  obtain ⟨ρ, hρ, hsub⟩ := (isCompact_iUnion hP).exists_thickening_subset_open hU
    (iUnion_subset fun j => range_subset_iff.2 fun t => ⟨h.2 j t, h.1.indep j t⟩)
  refine ⟨ρ, hρ, fun j t x y z hx hy hz => ?_⟩
  have h1 : dist (x, y, z) (P j t) < ρ := by
    rw [Prod.dist_eq, Prod.dist_eq]
    exact max_lt hx (max_lt hy hz)
  have h2 : (x, y, z) ∈ Metric.thickening ρ (⋃ j, range (P j)) :=
    Metric.mem_thickening_iff.2 ⟨_, mem_iUnion.2 ⟨j, mem_range_self t⟩, h1⟩
  exact hsub h2

/-- Framed closed curves close to a link, with their derivatives, are a link. -/
private theorem exists_pos_isCurvesIn (h : IsCurvesIn F c g) : ∃ η > 0, ∀ γ f : Fin n → ℝ → R3,
    (∀ j, ContDiff ℝ ∞ (γ j)) → (∀ j, ContDiff ℝ ∞ (f j)) → (∀ j, Periodic (γ j) 1) →
      (∀ j, Periodic (f j) 1) → (∀ j t, dist (γ j t) (c j t) < η ∧
        dist (deriv (γ j) t) (deriv (c j) t) < η ∧ dist (f j t) (g j t) < η) →
      IsCurvesIn F γ f := by
  obtain ⟨ρ, hρ, near⟩ := exists_pos_mem_thickening h
  have hcont : ∀ j, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s t, |s - t| < δ →
      ‖deriv (c j) s - deriv (c j) t‖ ≤ ρ / 2 := fun j => by
    obtain ⟨w, hw, hle⟩ := (Knot.Perturbation.periodic_deriv
      (h.1.periodic j)).exists_pos_forall_abs_sub_le_imp one_pos
        ((h.1.contDiff j).continuous_deriv (by simp)) (half_pos hρ)
    filter_upwards [Ioo_mem_nhdsGT hw] with δ hδ s t hst
    exact hle s t (hst.trans hδ.2).le
  obtain ⟨δ, cont, hδ⟩ := ((Filter.eventually_all.2 hcont).and self_mem_nhdsWithin).exists
  obtain ⟨η, hη, para⟩ := exists_pos_dist_lt h hδ
  have hspeed : ∀ j t, ρ ≤ ‖deriv (c j) t‖ := fun j t => by
    by_contra hlt
    rw [not_le] at hlt
    exact (near j t (c j t) 0 (g j t) (by rwa [dist_self]) (by rwa [dist_zero_left])
      (by rwa [dist_self])).2.ne_zero 0 rfl
  refine ⟨min (ρ / 4) (η / 2), by positivity, fun γ f hγ hf hγ1 hf1 hd => ?_⟩
  have h4 : min (ρ / 4) (η / 2) < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hn := fun j t => near j t _ _ _ ((hd j t).1.trans h4) ((hd j t).2.1.trans h4)
    ((hd j t).2.2.trans h4)
  refine ⟨⟨hγ, hf, hγ1, hf1, fun j j' t t' e => ?_, fun j t => (hn j t).2⟩, fun j t => (hn j t).1⟩
  have e0 : dist (c j t) (c j' t') < η := by
    have e1 := (hd j t).1.trans_le (min_le_right _ _)
    have e2 := (hd j' t').1.trans_le (min_le_right _ _)
    rw [dist_comm] at e1
    rw [← e] at e2
    linarith [dist_triangle (c j t) (γ j t) (c j' t')]
  obtain ⟨rfl, m, hm⟩ := para j j' t t' e0
  have e1 : γ j t = γ j (t' + m) := by rw [e, ← (hγ1 j).int_mul m t', mul_one]
  have e2 : t = t' + m := eq_of_norm_deriv_sub_le ((hγ j).differentiable (by simp))
    (w := deriv (c j) t) (K := ρ / 4 + ρ / 2) (fun x hx => by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (deriv (c j) x) _).trans (add_le_add ?_
        (cont j x t ((abs_sub_left_of_mem_uIcc hx).trans_lt (by rwa [abs_sub_comm, ← sub_sub]))))
      rw [← dist_eq_norm]
      exact (hd j x).2.1.le.trans (min_le_left _ _))
    (lt_of_lt_of_le (by linarith) (hspeed j t)) e1
  exact ⟨rfl, m, by rw [e2, add_sub_cancel_left]⟩

/-- The points between `x` and `y` are not farther from `x` than `y`. -/
private theorem dist_add_smul_le (x y : R3) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    dist (y + a • (x - y)) x ≤ dist y x := by
  rw [dist_eq_norm, dist_eq_norm, show y + a • (x - y) - x = (1 - a) • (y - x) by module, norm_smul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [ha.1, ha.2]

/-- **Stability of links**: framed closed curves close to a link, with their derivatives, are a link
that is isotopic to it. -/
theorem exists_pos_curveClass_eq (h : IsCurvesIn F c g) : ∃ η > 0, ∀ γ f : Fin n → ℝ → R3,
    (∀ j, ContDiff ℝ ∞ (γ j)) → (∀ j, ContDiff ℝ ∞ (f j)) → (∀ j, Periodic (γ j) 1) →
      (∀ j, Periodic (f j) 1) → (∀ j t, dist (γ j t) (c j t) < η ∧
        dist (deriv (γ j) t) (deriv (c j) t) < η ∧ dist (f j t) (g j t) < η) →
      ∃ h', curveClass F γ f h' = curveClass F c g h := by
  obtain ⟨η, hη, key⟩ := exists_pos_isCurvesIn h
  refine ⟨η, hη, fun γ f hγ hf hγ1 hf1 hd => ⟨key γ f hγ hf hγ1 hf1 hd, curveClass_eq_of_family _ _
    (fun u j t => γ j t + u • (c j t - γ j t)) (fun u j t => f j t + u • (g j t - f j t))
    (fun j => ((hγ j).comp contDiff_snd).add (contDiff_fst.smul
      (((h.1.contDiff j).comp contDiff_snd).sub ((hγ j).comp contDiff_snd))))
    (fun j => ((hf j).comp contDiff_snd).add (contDiff_fst.smul
      (((h.1.contDiff_field j).comp contDiff_snd).sub ((hf j).comp contDiff_snd))))
    (fun u hu => key _ _ (fun j => (hγ j).add (((h.1.contDiff j).sub (hγ j)).const_smul u))
      (fun j => (hf j).add (((h.1.contDiff_field j).sub (hf j)).const_smul u))
      (fun j t => by simp only [hγ1 j t, h.1.periodic j t])
      (fun j t => by simp only [hf1 j t, h.1.periodic_field j t])
      fun j t => ⟨(dist_add_smul_le _ _ hu).trans_lt (hd j t).1, ?_,
        (dist_add_smul_le _ _ hu).trans_lt (hd j t).2.2⟩) (by simp) (by simp) (by simp) (by simp)⟩⟩
  have e1 := ((hγ j).differentiable (by simp) t).hasDerivAt
  have e2 := ((h.1.contDiff j).differentiable (by simp) t).hasDerivAt
  rw [(e1.fun_add ((e2.fun_sub e1).fun_const_smul u)).deriv]
  exact (dist_add_smul_le _ _ hu).trans_lt (hd j t).2.1

end BareCurves
