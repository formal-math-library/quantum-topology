/-
Discs with constant boundary moved into a small box in the middle of the strip.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DiscHomotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SmoothHomotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SphereRatio.Zeros

/-!
# Discs with constant boundary

A Whitney disc that is constant on the boundary circle is deformed, through Whitney discs, to one
whose strip form is a smooth map of scaled coordinates, constant outside the unit square.

## Main results

* `FloerAnalysis.Orientation.exists_boxMap`: the deformed disc.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

/-- A point of the strip that goes near the centre of the disc lies in a small box about the
middle. -/
theorem exists_forall_scaled_lt :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ q ∈ HeegaardFloer.strip, ‖HeegaardFloer.stripPoint q‖ < δ →
      |(scaled q).1| < 1 / 2 ∧ |(scaled q).2| < 1 / 2 := by
  have hI : halfPlanePoint 0 = Complex.I := by simp [halfPlanePoint]
  have h0 : stripInv 0 = 1 / 2 := by
    rw [stripInv, hI, Complex.log_I]
    field_simp [Complex.I_ne_zero, Real.pi_ne_zero]
  have hc : ContinuousAt stripInv 0 :=
    (StripDisc.contDiffAt_stripInv (n := 0) (by simp [eq_comm])
      (by rw [hI]; simp [Complex.mem_slitPlane_iff])).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hc (1 / 32) (by norm_num)
  refine ⟨min δ (1 / 2), ⟨lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩,
    fun q hq hn => ?_⟩
  have hw : ((q.1 : ℂ) + q.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := by simpa using hq.1
  have hinv : stripInv (HeegaardFloer.stripPoint q) = q.1 + q.2 * Complex.I := by
    have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
    have him : ((Real.pi : ℂ) * Complex.I * (q.1 + q.2 * Complex.I)).im = Real.pi * q.1 := by simp
    rw [show HeegaardFloer.stripPoint q = stripMap (q.1 + q.2 * Complex.I) by
      simp only [HeegaardFloer.stripPoint, stripMap]; ring_nf, stripInv,
      halfPlanePoint_stripMap (exp_pi_I_mul_add_I_ne_zero hw.1 hw.2),
      Complex.log_exp (by rw [him]; nlinarith [Real.pi_pos, hq.1.1])
        (by rw [him]; nlinarith [Real.pi_pos, hq.1.2]), mul_div_cancel_left₀ _ hπ]
  have h := hball (x := HeegaardFloer.stripPoint q)
    (by rw [dist_zero_right]; exact hn.trans_le (min_le_left _ _))
  rw [hinv, h0, dist_eq_norm] at h
  have hre := (Complex.abs_re_le_norm _).trans_lt h
  have him := (Complex.abs_im_le_norm _).trans_lt h
  simp at hre him
  simp only [scaled, abs_mul, abs_of_pos (show (0 : ℝ) < 16 by norm_num)]
  norm_num at hre ⊢
  exact ⟨by linarith, by linarith⟩

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] {Tα Tβ : Set X} {x : X}

/-- **The boxed disc.**  A disc that is `x` on the circle is in the class of one whose strip form
is a smooth map of the scaled coordinates that is `x` outside the unit square. -/
theorem exists_boxMap {u : C(Metric.closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x x u)
    (hb : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z = x) :
    ∃ v : ℝ × ℝ → X, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v ∧
      (∀ p : ℝ × ℝ, 1 ≤ |p.1| ∨ 1 ≤ |p.2| → v p = x) ∧
      ∃ (u' : C(Metric.closedBall (0 : ℂ) 1, X)) (h : IsWhitneyDisk Tα Tβ x x u'),
        (Quot.mk _ ⟨u', h⟩ : WhitneyClass Tα Tβ x x) = Quot.mk _ ⟨u, hu⟩ ∧
          ∀ q ∈ HeegaardFloer.strip,
            v (scaled q) = diskExtension u' (HeegaardFloer.stripPoint q) := by
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hbox⟩ := exists_forall_scaled_lt
  have hT : x ∈ Tα ∩ Tβ := by
    rw [← hu.1 ⟨-Complex.I, by simp⟩ rfl]
    exact ⟨hu.2.2.1 _ (by simp) (by simp), hu.2.2.2 _ (by simp) (by simp)⟩
  -- squeezed into the small disc
  set radius : unitInterval → ℝ := fun τ => 1 - τ * (1 - δ)
  have hrad : ∀ τ, δ ≤ radius τ ∧ radius τ ≤ 1 := fun τ =>
    ⟨by nlinarith [τ.2.2, τ.2.1, hδ1], by nlinarith [τ.2.1, hδ1]⟩
  have hpos : ∀ (τ : unitInterval) (z : ℂ), 0 < max ‖z‖ (radius τ) := fun τ z =>
    lt_max_of_lt_right (hδ0.trans_le (hrad τ).1)
  have hGc : Continuous fun a : unitInterval × Metric.closedBall (0 : ℂ) 1 =>
      (max ‖(a.2 : ℂ)‖ (radius a.1))⁻¹ • (a.2 : ℂ) :=
    (Continuous.inv₀
      (f := fun a : unitInterval × Metric.closedBall (0 : ℂ) 1 => max ‖(a.2 : ℂ)‖ (radius a.1))
      (by fun_prop) fun a => (hpos a.1 a.2).ne').smul (by fun_prop)
  have hGm : ∀ a : unitInterval × Metric.closedBall (0 : ℂ) 1,
      (max ‖(a.2 : ℂ)‖ (radius a.1))⁻¹ • (a.2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := fun a => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hpos a.1 a.2).le,
      inv_mul_le_iff₀ (hpos a.1 a.2), mul_one]
    exact le_max_left _ _
  let G : C(unitInterval × Metric.closedBall (0 : ℂ) 1, X) :=
    ⟨fun a => u ⟨_, hGm a⟩, u.continuous.comp (hGc.subtype_mk hGm)⟩
  have hout : ∀ (τ : unitInterval) (z : Metric.closedBall (0 : ℂ) 1), radius τ ≤ ‖(z : ℂ)‖ →
      G (τ, z) = x := fun τ z hz => hb _ (by
    show ‖(max ‖(z : ℂ)‖ (radius τ))⁻¹ • (z : ℂ)‖ = 1
    rw [max_eq_left hz, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ ((hδ0.trans_le ((hrad τ).1.trans hz)).ne')])
  have hW : ∀ τ, IsWhitneyDisk Tα Tβ x x (G.curry τ) := by
    intro τ
    have h1 : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → G.curry τ z = x := fun z hz =>
      hout τ z ((hrad τ).2.trans hz.ge)
    exact ⟨fun z hz => h1 z (by simp [hz]), fun z hz => h1 z (by simp [hz]),
      fun z hz _ => (h1 z hz).symm ▸ hT.1, fun z hz _ => (h1 z hz).symm ▸ hT.2⟩
  have hclass : (Quot.mk _ ⟨G.curry 1, hW 1⟩ : WhitneyClass Tα Tβ x x) = Quot.mk _ ⟨u, hu⟩ := by
    have h0 : G.curry 0 = u := ContinuousMap.ext fun z => congrArg u (Subtype.ext (by
      show (max ‖(z : ℂ)‖ (radius 0))⁻¹ • (z : ℂ) = z
      rw [show radius 0 = 1 by simp [radius], max_eq_right (mem_closedBall_zero_iff.1 z.2),
        inv_one, one_smul]))
    refine (Quot.sound ?_).symm
    exact ⟨{ toFun := G, continuous_toFun := G.continuous
             map_zero_left := fun z => DFunLike.congr_fun h0 z
             map_one_left := fun _ => rfl
             prop' := hW }⟩
  -- read on the plane
  set u₁ := G.curry 1
  have hfar : ∀ q ∈ HeegaardFloer.strip,
      (1 / 2 ≤ |(scaled q).1| ∨ 1 / 2 ≤ |(scaled q).2|) → stripForm u₁ q = x := by
    intro q hq h
    have hn : δ ≤ ‖HeegaardFloer.stripPoint q‖ := le_of_not_gt fun hlt => by
      obtain ⟨h1, h2⟩ := hbox q hq hlt
      rcases h with h | h <;> linarith
    rw [stripForm_eq_diskExtension, diskExtension]
    split
    · exact hout 1 _ (by simpa [radius] using hn)
    · rename_i hz
      refine absurd ?_ hz
      rw [show HeegaardFloer.stripPoint q = stripMap (q.1 + q.2 * Complex.I) by
        simp only [HeegaardFloer.stripPoint, stripMap]; ring_nf]
      exact StripDisc.stripMap_mem_closedBall (by simpa using hq.1)
  set c : ℝ × ℝ → ℝ × ℝ := fun p =>
    (1 / 2 + (projIcc (-8 : ℝ) 8 (by norm_num) p.1 : ℝ) / 16, p.2 / 16)
  have hcs : ∀ p, c p ∈ HeegaardFloer.strip := fun p => by
    obtain ⟨h1, h2⟩ := (projIcc (-8 : ℝ) 8 (by norm_num) p.1).2
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;> simp only [c] <;> linarith
  have hcc : Continuous c :=
    (continuous_const.add ((continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_fst)).div_const _)).prodMk (continuous_snd.div_const _)
  have hv₀ : Continuous fun p => stripForm u₁ (c p) :=
    (StripDisc.continuousOn_stripForm u₁).comp_continuous hcc hcs
  have hv₀x : ∀ p : ℝ × ℝ, 1 / 2 ≤ |p.1| ∨ 1 / 2 ≤ |p.2| → stripForm u₁ (c p) = x := fun p hp =>
    hfar _ (hcs p) (hp.imp (fun h => by
      simp only [scaled, c, add_sub_cancel_left]
      rw [show (16 : ℝ) * ((projIcc (-8 : ℝ) 8 _ p.1 : ℝ) / 16) =
        projIcc (-8 : ℝ) 8 (by norm_num) p.1 by ring, coe_projIcc]
      rcases le_abs.1 h with h | h
      · exact le_abs.2 (Or.inl (le_max_of_le_right (le_min (by norm_num) h)))
      · exact le_abs.2 (Or.inr (le_neg.2 (max_le (by norm_num)
          ((min_le_right _ _).trans (by linarith))))))
      fun h => by simpa [scaled, c, mul_div_cancel₀] using h)
  -- smoothed
  set A : Set (ℝ × ℝ) := {p | 1 ≤ |p.1|} ∪ {p | 1 ≤ |p.2|}
  obtain ⟨H, hH, hH1⟩ := exists_smoothingHomotopy (V := Fin d → ℂ) (ι := Empty)
    (S := fun i => i.elim) (T := fun i => i.elim) (f := fun p => stripForm u₁ (c p))
    isClosed_univ (fun i => i.elim)
    ((isClosed_le continuous_const continuous_fst.abs).union
      (isClosed_le continuous_const continuous_snd.abs) : IsClosed A)
    (fun z => ⟨chartAt (Fin d → ℂ) z, IsManifold.chart_mem_maximalAtlas z, mem_chart_source _ z,
      fun i => i.elim⟩)
    hv₀.continuousOn (fun i => i.elim)
    (fun p hp => by
      have hO : {p : ℝ × ℝ | 1 / 2 < |p.1| ∨ 1 / 2 < |p.2|} ∈ 𝓝 p :=
        ((isOpen_lt continuous_const continuous_fst.abs).union
          (isOpen_lt continuous_const continuous_snd.abs)).mem_nhds
          (show 1 / 2 < |p.1| ∨ 1 / 2 < |p.2| from
            (show 1 ≤ |p.1| ∨ 1 ≤ |p.2| from hp.1).imp (lt_of_lt_of_le (by norm_num))
              (lt_of_lt_of_le (by norm_num)))
      rw [nhdsWithin_univ]
      filter_upwards [eventually_eventually_nhds.2 hO] with q hq
      exact (contMDiffWithinAt_const (c := x)).congr_of_eventuallyEq
        ((hq.mono fun q' h => hv₀x q' (h.imp le_of_lt le_of_lt)).filter_mono
          nhdsWithin_le_nhds) (hv₀x q (hq.self_of_nhds.imp le_of_lt le_of_lt)))
    (B := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (isCompact_Icc.prod isCompact_Icc) fun p _ => by
      by_cases h : 1 ≤ |p.1| ∨ 1 ≤ |p.2|
      · exact Or.inl h
      · push Not at h
        exact Or.inr ⟨abs_le.1 h.1.le, abs_le.1 h.2.le⟩
  have hfix : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℝ, 1 ≤ |p.1| ∨ 1 ≤ |p.2| → H σ p = x :=
    fun σ hσ p hp => (hH.fixed σ hσ ⟨hp, mem_univ _⟩).trans
      (hv₀x p (hp.imp (le_trans (by norm_num)) (le_trans (by norm_num))))
  have hedge : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ,
      H σ (scaled (1, t)) ∈ Tα ∧ H σ (scaled (0, t)) ∈ Tβ := fun σ hσ t => by
    rw [hfix σ hσ _ (Or.inl (by norm_num [scaled])), hfix σ hσ _ (Or.inl (by norm_num [scaled]))]
    exact hT
  have hscale : ∀ q ∈ HeegaardFloer.strip, H 0 (scaled q) = stripForm u₁ q := fun q hq => by
    rw [hH.zero (mem_univ _)]
    refine congrArg (stripForm u₁) (Prod.ext ?_ ?_)
    · show 1 / 2 + (projIcc (-8 : ℝ) 8 _ (16 * (q.1 - 1 / 2)) : ℝ) / 16 = q.1
      rw [projIcc_of_mem _ ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩]
      show 1 / 2 + 16 * (q.1 - 1 / 2) / 16 = q.1
      ring
    · show 16 * q.2 / 16 = q.2
      ring
  obtain ⟨u', h', hc, he⟩ := exists_disc_of_homotopy (H := fun σ q => H σ (scaled q))
    (hH.continuousOn.comp (f := fun a : ℝ × ℝ × ℝ => (a.1, scaled a.2))
      (continuous_fst.prodMk (contDiff_scaled.continuous.comp continuous_snd)).continuousOn
      fun a ha => ⟨ha.1, mem_univ _⟩) hedge
    (fun U hU => ⟨-1, fun σ hσ s _ t ht => by
      rw [hfix σ hσ _ (Or.inr (le_abs.2 (Or.inr (by simp only [scaled]; linarith))))]
      exact mem_of_mem_nhds hU⟩)
    (fun U hU => ⟨1, fun σ hσ s _ t ht => by
      rw [hfix σ hσ _ (Or.inr (le_abs.2 (Or.inl (by simp only [scaled]; linarith))))]
      exact mem_of_mem_nhds hU⟩)
    (hW 1) hscale (τ := 1) ⟨zero_le_one, le_rfl⟩
  exact ⟨H 1, contMDiffOn_univ.1 hH1, hfix 1 ⟨zero_le_one, le_rfl⟩, u', h', hc.trans hclass, he⟩

end FloerAnalysis.Orientation
