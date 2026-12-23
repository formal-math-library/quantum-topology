/-
Lemmas only: double points of closed curves in three-space disappear in families of curves.
-/
import Canon.Lemmas.BareCurves.LinkStability

/-!
# Curves near curves with double points

Framed closed curves with double points are the members with parameter zero of a family.  If at a
double point the two strands leave each other, whatever parameter of a cone one moves to, then for
all small parameters of this cone the curves are embedded, and they are isotopic if the cone is
convex.

## Main definition

* `BareCurves.IsLinkFamily`: families of framed closed curves.

## Main results

* `BareCurves.IsLinkFamily.eventually_isCurvesIn`: the curves are embedded.
* `BareCurves.IsLinkFamily.exists_curveClass_eq`: they are isotopic.
* `BareCurves.exists_curveClass_eq_of_sameSide`: so are the curves of two families that begin with
  the same curves, if they part the strands at the double points to the same side.

This file contains definitions for lemmas only.
-/

open Filter Function Homfly Set SkeinStructure.BandBridge Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A map with a derivative that has no zero on a closed cone has no zero on it near zero. -/
private theorem eventually_eq_zero {Q H : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] [NormedAddCommGroup H] [NormedSpace ℝ H] {g : Q → H} {A : Q →L[ℝ] H}
    {q : Q} (hg : HasFDerivAt g A q) (h0 : g q = 0) {K : Set Q} (hK : IsClosed K)
    (hK' : ∀ v ∈ K, ∀ a : ℝ, 0 ≤ a → a • v ∈ K) (hA : ∀ v ∈ K, A v = 0 → v = 0) :
    ∀ᶠ v in 𝓝 q, v - q ∈ K → g v = 0 → v = q := by
  have : ProperSpace Q := FiniteDimensional.proper ℝ Q
  obtain ⟨m, hm, hle⟩ := ((isCompact_sphere (0 : Q) 1).inter_right hK).exists_forall_le'
    (f := fun v => ‖A v‖) (a := 0) A.continuous.norm.continuousOn fun v hv =>
      norm_pos_iff.2 fun h => by
        have h1 : ‖v‖ = 1 := by simpa using hv.1
        rw [hA v hv.2 h, norm_zero] at h1
        exact zero_ne_one h1
  have hle' : ∀ v ∈ K, m * ‖v‖ ≤ ‖A v‖ := fun v hv => by
    rcases eq_or_ne v 0 with rfl | h
    · simp
    · have h1 := norm_pos_iff.2 h
      have h2 := hle (‖v‖⁻¹ • v) ⟨by simp [norm_smul, h1.ne'], hK' v hv _ (by positivity)⟩
      rw [map_smul, norm_smul, norm_inv, norm_norm, ← div_eq_inv_mul, le_div_iff₀ h1] at h2
      exact h2
  filter_upwards [hg.isLittleO.def (half_pos hm)] with v hv hvK h
  rw [h, h0, sub_self, zero_sub, norm_neg] at hv
  by_contra hvq
  have h1 := norm_pos_iff.2 (sub_ne_zero.2 hvq)
  nlinarith [hle' _ hvK]

/-- A family of immersed curves has no double point near a point of one of them. -/
private theorem eventually_eq {P H : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {g : P × ℝ → H} {A : P × ℝ →L[ℝ] H} {p : P} {t : ℝ}
    (hg : HasStrictFDerivAt g A (p, t)) (hA : A (0, 1) ≠ 0) :
    ∀ᶠ q : P × ℝ × ℝ in 𝓝 (p, t, t), g (q.1, q.2.1) = g (q.1, q.2.2) → q.2.1 = q.2.2 := by
  have h1 : Tendsto (fun q : P × ℝ × ℝ => ((q.1, q.2.1), q.1, q.2.2)) (𝓝 (p, t, t))
      (𝓝 ((p, t), p, t)) := Continuous.tendsto (by fun_prop) _
  filter_upwards [h1.eventually (hg.isLittleO.def (half_pos (norm_pos_iff.2 hA)))] with q hq h
  by_contra hne
  have h2 := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have e : (q.1, q.2.1) - (q.1, q.2.2) = (q.2.1 - q.2.2) • ((0, 1) : P × ℝ) := by
    simp
  rw [h, sub_self, zero_sub, norm_neg, e, map_smul, norm_smul, norm_smul] at hq
  have h3 : ‖((0, 1) : P × ℝ)‖ = 1 := by simp
  rw [h3, mul_one] at hq
  nlinarith [norm_pos_iff.2 hA]

variable {F : Set ℂ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}
  {G f : P → Fin n → ℝ → R3} {K : Set P}

/-- The framed closed curves `G p`, `f p`, for small parameters `p` in `K`, depend continuously on
`p`, and so do the velocities of the curves. -/
structure IsLinkFamily (K : Set P) (G f : P → Fin n → ℝ → R3) : Prop where
  contDiffAt : ∀ j t, ContDiffAt ℝ 1 (fun q : P × ℝ => G q.1 j q.2) (0, t)
  continuousAt : ∀ j t, ∀ᶠ q in 𝓝 ((0 : P), t), ContinuousAt (fun q : P × ℝ => f q.1 j q.2) q
  contDiff : ∀ᶠ p in 𝓝 0, p ∈ K → ∀ j, ContDiff ℝ ∞ (G p j) ∧ ContDiff ℝ ∞ (f p j)
  periodic : ∀ᶠ p in 𝓝 0, p ∈ K → ∀ j, Periodic (G p j) 1 ∧ Periodic (f p j) 1

/-- The velocities of the curves depend continuously on the parameter. -/
private theorem IsLinkFamily.eventually_continuousAt (h : IsLinkFamily K G f) (j : Fin n)
    (t : ℝ) : ∀ᶠ q in 𝓝 ((0 : P), t), ContDiffAt ℝ 1 (fun q : P × ℝ => G q.1 j q.2) q ∧
      deriv (G q.1 j) q.2 = fderiv ℝ (fun q : P × ℝ => G q.1 j q.2) q (0, 1) ∧
      ContinuousAt (fun q : P × ℝ => ![deriv (G q.1 j) q.2, f q.1 j q.2]) q := by
  have h1 := (h.contDiffAt j t).eventually (by simp)
  have hd : ∀ q, ContDiffAt ℝ 1 (fun q : P × ℝ => G q.1 j q.2) q →
      deriv (G q.1 j) q.2 = fderiv ℝ (fun q : P × ℝ => G q.1 j q.2) q (0, 1) := fun q hq => by
    have h2 : HasDerivAt (fun t => (q.1, t)) ((0 : P), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact ((hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt q.2 h2).deriv
  filter_upwards [h1.eventually_nhds, h.continuousAt j t] with q hq hf
  refine ⟨hq.self_of_nhds, hd q hq.self_of_nhds, continuousAt_pi.2 fun k => ?_⟩
  fin_cases k
  · exact ((hq.self_of_nhds.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).congr (hq.mono fun q' hq' => (hd q' hq').symm)
  · exact hf

/-- **Double points disappear.**  The curves `G 0 j` are immersed and framed by `f 0 j`.  At each of
their double points the derivatives of the two strands, in the directions of the cone `K` and along
the curves, are different.  Then for small parameters in `K` the curves are embedded. -/
theorem IsLinkFamily.eventually_isCurvesIn [FiniteDimensional ℝ P] (h : IsLinkFamily K G f)
    (hF : ∀ j t, G 0 j t ∈ thickening F)
    (hi : ∀ j t, LinearIndependent ℝ ![deriv (G 0 j) t, f 0 j t]) (hK : IsClosed K)
    (hK' : ∀ v ∈ K, ∀ a : ℝ, 0 ≤ a → a • v ∈ K)
    (hd : ∀ j j' t t', G 0 j t = G 0 j' t' → (j = j' ∧ ∃ m : ℤ, t - t' = m) ∨ ∀ v ∈ K, ∀ x x' : ℝ,
      fderiv ℝ (fun q : P × ℝ => G q.1 j q.2) (0, t) (v, x) =
        fderiv ℝ (fun q : P × ℝ => G q.1 j' q.2) (0, t') (v, x') → v = 0 ∧ x = 0 ∧ x' = 0) :
    ∀ᶠ p in 𝓝 0, p ∈ K → p ≠ 0 → IsCurvesIn F (G p) (f p) := by
  have hGd : ∀ j t, HasFDerivAt (fun q : P × ℝ => G q.1 j q.2)
      (fderiv ℝ (fun q : P × ℝ => G q.1 j q.2) (0, t)) (0, t) := fun j t =>
    ((h.contDiffAt j t).differentiableAt (by simp)).hasFDerivAt
  -- the curves are framed curves over `F`
  have h1 : ∀ᶠ p in 𝓝 0, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      G p j t ∈ thickening F ∧ LinearIndependent ℝ ![deriv (G p j) t, f p j t] :=
    eventually_all.2 fun j => isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      ((h.contDiffAt j t).continuousAt.eventually_mem ((isOpen_thickening F).mem_nhds (hF j t))).and
        ((h.eventually_continuousAt j t).self_of_nhds.2.2.tendsto.eventually (hi j t).eventually)
  -- the double points
  have h2 : ∀ᶠ p in 𝓝 0, ∀ j j', ∀ r ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, p ∈ K → p ≠ 0 →
      G p j r.1 = G p j' r.2 → j = j' ∧ ∃ m : ℤ, r.1 - r.2 = m := by
    refine eventually_all.2 fun j => eventually_all.2 fun j' =>
      (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun r _ => ?_
    obtain ⟨t, t'⟩ := r
    by_cases he : G 0 j t = G 0 j' t'
    · rcases hd j j' t t' he with ⟨rfl, m, hm⟩ | hv
      · have h3 := eventually_eq ((h.contDiffAt j t).hasStrictFDerivAt (by simp))
          (by rw [← (h.eventually_continuousAt j t).self_of_nhds.2.1]; exact (hi j t).ne_zero 0)
        have h4 : Tendsto (fun q : P × ℝ × ℝ => (q.1, q.2.1, q.2.2 + m)) (𝓝 (0, t, t'))
            (𝓝 (0, t, t)) := Continuous.tendsto' (by fun_prop) _ _ (by simp [← hm])
        filter_upwards [h4.eventually h3, (continuous_fst.tendsto _).eventually h.periodic]
          with q hq hq1 hqK _ h
        refine ⟨rfl, m, sub_eq_iff_eq_add'.2 (hq (h.trans ?_))⟩
        have := (hq1 hqK j).1.int_mul m q.2.2
        rw [mul_one] at this
        exact this.symm
      · let l₁ : P × ℝ × ℝ →L[ℝ] P × ℝ := (ContinuousLinearMap.fst ℝ P (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ P (ℝ × ℝ)))
        let l₂ : P × ℝ × ℝ →L[ℝ] P × ℝ := (ContinuousLinearMap.fst ℝ P (ℝ × ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ P (ℝ × ℝ)))
        have h3 := (HasFDerivAt.comp (0, t, t') (hGd j t) l₁.hasFDerivAt).sub
          (HasFDerivAt.comp (0, t, t') (hGd j' t') l₂.hasFDerivAt)
        filter_upwards [eventually_eq_zero h3 (sub_eq_zero.2 he) (K := Prod.fst ⁻¹' K)
          (hK.preimage continuous_fst) (fun v hvK a ha => hK' _ hvK a ha) fun v hvK h0 => by
            obtain ⟨h5, h6, h7⟩ := hv v.1 hvK v.2.1 v.2.2 (sub_eq_zero.1 h0)
            exact Prod.ext h5 (Prod.ext h6 h7)] with q hq hqK hq0 h
        exact absurd (congrArg Prod.fst (hq (by simpa using hqK) (sub_eq_zero.2 h))) hq0
    · have hc : ContinuousAt (fun q : P × ℝ × ℝ => (G q.1 j q.2.1, G q.1 j' q.2.2)) (0, t, t') :=
        (ContinuousAt.comp (f := fun q : P × ℝ × ℝ => (q.1, q.2.1)) (x := (0, t, t'))
          (h.contDiffAt j t).continuousAt (by fun_prop)).prodMk
          (ContinuousAt.comp (f := fun q : P × ℝ × ℝ => (q.1, q.2.2)) (x := (0, t, t'))
          (h.contDiffAt j' t').continuousAt (by fun_prop))
      filter_upwards [hc.eventually_mem
        (isClosed_diagonal.isOpen_compl.mem_nhds (x := (G 0 j t, G 0 j' t')) he)] with q hq _ _ h
      exact absurd h hq
  filter_upwards [h1, h2, h.contDiff, h.periodic] with p h1 h2 h3 h4 hp hp0
  have hfr : ∀ {g : ℝ → R3}, Periodic g 1 → ∀ t, g (Int.fract t) = g t := fun {g} hg t => by
    have := hg.int_mul ⌊t⌋ (Int.fract t)
    rw [mul_one, Int.fract_add_floor] at this
    exact this.symm
  have hmem : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  refine ⟨⟨fun j => (h3 hp j).1, fun j => (h3 hp j).2, fun j => (h4 hp j).1, fun j => (h4 hp j).2,
    fun j j' t t' h => ?_, fun j t => ?_⟩, fun j t => ?_⟩
  · obtain ⟨hj, m, hm⟩ := h2 j j' (Int.fract t, Int.fract t') ⟨hmem t, hmem t'⟩ hp hp0 (by
      rw [hfr (h4 hp j).1, hfr (h4 hp j').1, h])
    refine ⟨hj, m + ⌊t⌋ - ⌊t'⌋, ?_⟩
    have e1 := Int.fract_add_floor t
    have e2 := Int.fract_add_floor t'
    push_cast
    linarith
  · rw [← hfr (Knot.Perturbation.periodic_deriv (h4 hp j).1), ← hfr (h4 hp j).2]
    exact (h1 j _ (hmem t)).2
  · rw [← hfr (h4 hp j).1]
    exact (h1 j _ (hmem t)).1

/-- Curves with close parameters are isotopic. -/
private theorem IsLinkFamily.eventually_curveClass_eq (h : IsLinkFamily K G f) :
    ∀ᶠ p₀ in 𝓝 0, p₀ ∈ K → ∀ h₀ : IsCurvesIn F (G p₀) (f p₀), ∀ᶠ p in 𝓝 p₀, p ∈ K →
      ∃ h', curveClass F (G p) (f p) h' = curveClass F (G p₀) (f p₀) h₀ := by
  have h1 : ∀ᶠ p in 𝓝 0, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 (fun q : P × ℝ => G q.1 j q.2) (p, t) ∧
        ContinuousAt (fun q : P × ℝ => ![deriv (G q.1 j) q.2, f q.1 j q.2]) (p, t) :=
    eventually_all.2 fun j => isCompact_Icc.eventually_forall_of_forall_eventually fun t _ =>
      (h.eventually_continuousAt j t).mono fun q hq => ⟨hq.1, hq.2.2⟩
  filter_upwards [h1, h.contDiff.eventually_nhds, h.periodic.eventually_nhds]
    with p₀ h1 h2 h3 hp₀ h₀
  obtain ⟨η, hη, key⟩ := exists_pos_curveClass_eq h₀
  have h4 : ∀ᶠ p in 𝓝 p₀, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, dist (G p j t) (G p₀ j t) < η ∧
      dist (deriv (G p j) t) (deriv (G p₀ j) t) < η ∧ dist (f p j t) (f p₀ j t) < η := by
    refine eventually_all.2 fun j => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t ht => ?_
    have h5 : ∀ {g : P × ℝ → R3}, ContinuousAt g (p₀, t) →
        ∀ᶠ q in 𝓝 (p₀, t), dist (g q) (g (p₀, q.2)) < η := fun {g} hg => by
      have h6 : ContinuousAt (fun q : P × ℝ => g (p₀, q.2)) (p₀, t) :=
        ContinuousAt.comp (f := fun q : P × ℝ => (p₀, q.2)) hg (by fun_prop)
      exact (hg.dist h6).eventually_lt continuousAt_const (by simpa using hη)
    have h6 := continuousAt_pi.1 (h1 j t ht).2
    exact (h5 (h1 j t ht).1.continuousAt).and ((h5 (h6 0)).and (h5 (h6 1)))
  filter_upwards [h4, h2, h3] with p h4 h2' h3' hp
  have hfr : ∀ {g g' : ℝ → R3}, Periodic g 1 → Periodic g' 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, dist (g t) (g' t) < η) → ∀ t, dist (g t) (g' t) < η :=
    fun {g g'} hg hg' hd t => by
      have h5 := hg.int_mul ⌊t⌋ (Int.fract t)
      have h6 := hg'.int_mul ⌊t⌋ (Int.fract t)
      rw [mul_one, Int.fract_add_floor] at h5 h6
      rw [h5, h6]
      exact hd _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h30 := h3.self_of_nhds hp₀
  exact key _ _ (fun j => (h2' hp j).1) (fun j => (h2' hp j).2) (fun j => (h3' hp j).1)
    (fun j => (h3' hp j).2) fun j t => ⟨hfr (h3' hp j).1 (h30 j).1 (fun t ht => (h4 j t ht).1) t,
      hfr (Knot.Perturbation.periodic_deriv (h3' hp j).1)
        (Knot.Perturbation.periodic_deriv (h30 j).1) (fun t ht => (h4 j t ht).2.1) t,
      hfr (h3' hp j).2 (h30 j).2 (fun t ht => (h4 j t ht).2.2) t⟩

/-- If the cone is convex and contains no line, these curves are isotopic for all its small
parameters. -/
theorem IsLinkFamily.exists_curveClass_eq (h : IsLinkFamily K G f) (hK : Convex ℝ K)
    (hK0 : ∀ v ∈ K, -v ∈ K → v = 0) (hK' : ∀ v ∈ K, ∀ a : ℝ, 0 ≤ a → a • v ∈ K)
    (h' : ∀ᶠ p in 𝓝 0, p ∈ K → p ≠ 0 → IsCurvesIn F (G p) (f p)) :
    ∃ κ, ∀ᶠ p in 𝓝 0, p ∈ K → p ≠ 0 → ∃ h, curveClass F (G p) (f p) h = κ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (h'.and (h.eventually_curveClass_eq (F := F)))
  let s : Set P := {p | p ∈ Metric.ball 0 ε ∧ p ∈ K ∧ p ≠ 0}
  have hs : Convex ℝ s := fun x hx y hy a b ha hb hab =>
    ⟨convex_ball 0 ε hx.1 hy.1 ha hb hab, hK hx.2.1 hy.2.1 ha hb hab, fun h0 => by
      have h1 : a • x = 0 := hK0 _ (hK' x hx.2.1 a ha) (by
        rw [eq_neg_of_add_eq_zero_left h0, neg_neg]
        exact hK' y hy.2.1 b hb)
      have h2 : b • y = 0 := by rwa [h1, zero_add] at h0
      rcases smul_eq_zero.1 h1 with rfl | h1
      · rcases smul_eq_zero.1 h2 with rfl | h2
        · simp at hab
        · exact hy.2.2 h2
      · exact hx.2.2 h1⟩
  let C (p : P) : Set (Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅))) :=
    {κ | ∃ h, curveClass F (G p) (f p) h = κ}
  have hC : ∀ p ∈ s, ∀ q ∈ s, C p = C q := by
    let : TopologicalSpace (Set (Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)))) := ⊥
    have : DiscreteTopology (Set (Quot (FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅)))) := ⟨rfl⟩
    refine fun p hp q hq => hs.isPreconnected.constant (fun x hx => ?_) hp hq
    obtain ⟨h1, h2⟩ := hball x hx.1
    have h3 := h1 hx.2.1 hx.2.2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (h2 hx.2.1 h3), self_mem_nhdsWithin] with y hy hys
    obtain ⟨h4, h5⟩ := hy hys.2.1
    ext κ
    exact ⟨fun ⟨_, h⟩ => ⟨h4, h5.trans h⟩, fun ⟨_, h⟩ => ⟨h3, h5.symm.trans h⟩⟩
  by_cases hne : ∃ p₀, p₀ ∈ s
  · obtain ⟨p₀, hp₀⟩ := hne
    have h0 := (hball p₀ hp₀.1).1 hp₀.2.1 hp₀.2.2
    refine ⟨curveClass F (G p₀) (f p₀) h0, ?_⟩
    filter_upwards [Metric.ball_mem_nhds 0 hε] with p hp hpK hp0
    exact (hC p₀ hp₀ p ⟨hp, hpK, hp0⟩).subset ⟨h0, rfl⟩
  · refine ⟨curveClass (n := 0) F (fun i => i.elim0) (fun i => i.elim0) ⟨⟨fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩,
      fun i => i.elim0⟩, ?_⟩
    filter_upwards [Metric.ball_mem_nhds 0 hε] with p hp hpK hp0
    exact absurd ⟨p, hp, hpK, hp0⟩ hne

/-- The derivative of a family in the direction of the parameter and of the curves. -/
private theorem fderiv_family {G : ℝ → Fin n → ℝ → R3} {j : Fin n} {t : ℝ}
    (h : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => G q.1 j q.2) (0, t)) (v x : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => G q.1 j q.2) (0, t) (v, x) =
      v • deriv (fun r => G r j t) 0 + x • deriv (G 0 j) t := by
  have h1 := (h.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ => (r, t)) ((1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 t)
  have h3 : HasDerivAt (fun s : ℝ => ((0 : ℝ), s)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t 0).prodMk (hasDerivAt_id t)
  have e1 := (h1.comp_hasDerivAt 0 h2).deriv
  have e2 := (h1.comp_hasDerivAt t h3).deriv
  rw [show deriv (fun r => G r j t) 0 = _ from e1, show deriv (G 0 j) t = _ from e2, ← map_smul,
    ← map_smul, ← map_add]
  simp

/-- **Two families that begin with the same curves** with double points, and part the two strands at
each double point to the same side, give isotopic curves. -/
theorem exists_curveClass_eq_of_sameSide {G f G' f' : ℝ → Fin n → ℝ → R3}
    (h : IsLinkFamily (Ici 0) G f) (h' : IsLinkFamily (Ici 0) G' f') (hG : G' 0 = G 0)
    (hf : f' 0 = f 0) (hF : ∀ j t, G 0 j t ∈ thickening F)
    (hi : ∀ j t, LinearIndependent ℝ ![deriv (G 0 j) t, f 0 j t])
    (hd : ∀ j j' t t', G 0 j t = G 0 j' t' → (j = j' ∧ ∃ m : ℤ, t - t' = m) ∨
      LinearIndependent ℝ ![deriv (fun r => G r j t) 0 - deriv (fun r => G r j' t') 0,
        deriv (G 0 j) t, deriv (G 0 j') t'] ∧
      ∃ a > (0 : ℝ), ∃ b b' : ℝ, deriv (fun r => G' r j t) 0 - deriv (fun r => G' r j' t') 0 =
        a • (deriv (fun r => G r j t) 0 - deriv (fun r => G r j' t') 0) + b • deriv (G 0 j) t +
          b' • deriv (G 0 j') t') :
    ∃ κ, (∀ᶠ r in 𝓝[>] 0, ∃ h, curveClass F (G r) (f r) h = κ) ∧
      ∀ᶠ r in 𝓝[>] 0, ∃ h, curveClass F (G' r) (f' r) h = κ := by
  let K : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0
  let Γ (p : ℝ × ℝ) (j : Fin n) (t : ℝ) : R3 := G p.1 j t + (G' p.2 j t - G 0 j t)
  let φ (p : ℝ × ℝ) (j : Fin n) (t : ℝ) : R3 := f p.1 j t + (f' p.2 j t - f 0 j t)
  let l₁ : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
  let l₂ : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
  let l₀ : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ := (0 : (ℝ × ℝ) × ℝ →L[ℝ] ℝ).prod
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := self_mem_Ici
  have hΓ : IsLinkFamily K Γ φ := by
    refine ⟨fun j t => ?_, fun j t => ?_, ?_, ?_⟩
    · exact (ContDiffAt.comp ((0 : ℝ × ℝ), t) (h.contDiffAt j t) l₁.contDiff.contDiffAt).add
        ((ContDiffAt.comp ((0 : ℝ × ℝ), t) (h'.contDiffAt j t) l₂.contDiff.contDiffAt).sub
          (ContDiffAt.comp ((0 : ℝ × ℝ), t) (h.contDiffAt j t) l₀.contDiff.contDiffAt))
    · have h1 := fun l : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ => l.continuous.tendsto ((0 : ℝ × ℝ), t)
      filter_upwards [(h1 l₁).eventually (h.continuousAt j t), (h1 l₂).eventually
        (h'.continuousAt j t), (h1 l₀).eventually (h.continuousAt j t)] with q h2 h3 h4
      exact (ContinuousAt.comp (x := q) h2 l₁.continuous.continuousAt).add
        ((ContinuousAt.comp (x := q) h3 l₂.continuous.continuousAt).sub
          (ContinuousAt.comp (x := q) (f := l₀) (g := fun q : ℝ × ℝ => f q.1 j q.2) h4
            l₀.continuous.continuousAt))
    · filter_upwards [(continuous_fst.tendsto (0 : ℝ × ℝ)).eventually h.contDiff,
        (continuous_snd.tendsto (0 : ℝ × ℝ)).eventually h'.contDiff] with p h1 h2 hp j
      have h3 := h.contDiff.self_of_nhds h0 j
      exact ⟨(h1 hp.1 j).1.add ((h2 hp.2 j).1.sub h3.1), (h1 hp.1 j).2.add ((h2 hp.2 j).2.sub h3.2)⟩
    · filter_upwards [(continuous_fst.tendsto (0 : ℝ × ℝ)).eventually h.periodic,
        (continuous_snd.tendsto (0 : ℝ × ℝ)).eventually h'.periodic] with p h1 h2 hp j
      have h3 := h.periodic.self_of_nhds h0 j
      exact ⟨(h1 hp.1 j).1.add ((h2 hp.2 j).1.sub h3.1), (h1 hp.1 j).2.add ((h2 hp.2 j).2.sub h3.2)⟩
  have hΓ0 : Γ 0 = G 0 := by simp [Γ, hG]
  have hφ0 : φ 0 = f 0 := by simp [φ, hf]
  have hfd : ∀ j t (v : ℝ × ℝ) (x : ℝ),
      fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => Γ q.1 j q.2) (0, t) (v, x) =
        v.1 • deriv (fun r => G r j t) 0 + v.2 • deriv (fun r => G' r j t) 0 +
          x • deriv (G 0 j) t := by
    intro j t v x
    have h1 := ((h.contDiffAt j t).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((h'.contDiffAt j t).differentiableAt (by simp)).hasFDerivAt
    have h3 := (HasFDerivAt.comp ((0 : ℝ × ℝ), t) h1 l₁.hasFDerivAt).add
      ((HasFDerivAt.comp ((0 : ℝ × ℝ), t) h2 l₂.hasFDerivAt).sub
        (HasFDerivAt.comp ((0 : ℝ × ℝ), t) h1 l₀.hasFDerivAt))
    refine (DFunLike.congr_fun h3.fderiv (v, x)).trans ?_
    show fderiv ℝ (fun q : ℝ × ℝ => G q.1 j q.2) (0, t) (v.1, x) +
      (fderiv ℝ (fun q : ℝ × ℝ => G' q.1 j q.2) (0, t) (v.2, x) -
        fderiv ℝ (fun q : ℝ × ℝ => G q.1 j q.2) (0, t) (0, x)) = _
    rw [fderiv_family (h.contDiffAt j t), fderiv_family (h'.contDiffAt j t),
      fderiv_family (h.contDiffAt j t), hG]
    module
  have hK' : ∀ v ∈ K, ∀ a : ℝ, 0 ≤ a → a • v ∈ K := fun v hv a ha =>
    ⟨mul_nonneg ha hv.1, mul_nonneg ha hv.2⟩
  obtain ⟨κ, hκ⟩ := hΓ.exists_curveClass_eq ((convex_Ici 0).prod (convex_Ici 0))
    (fun v hv hv' => Prod.ext (le_antisymm (neg_nonneg.1 hv'.1) hv.1)
      (le_antisymm (neg_nonneg.1 hv'.2) hv.2)) hK'
    (hΓ.eventually_isCurvesIn (F := F) (by rwa [hΓ0]) (by rwa [hΓ0, hφ0]) (isClosed_Ici.prod
      isClosed_Ici) hK' fun j j' t t' he => by
        rw [hΓ0] at he
        refine (hd j j' t t' he).imp_right fun ⟨hli, a, ha, b, b', hab⟩ v hv x x' hx => ?_
        rw [hfd, hfd] at hx
        have h1 : (v.1 + v.2 * a) • (deriv (fun r => G r j t) 0 - deriv (fun r => G r j' t') 0) +
            (x + v.2 * b) • deriv (G 0 j) t + (v.2 * b' - x') • deriv (G 0 j') t' = 0 := by
          linear_combination (norm := module) hx - v.2 • hab
        have h2 := Fintype.linearIndependent_iff.1 hli
          ![v.1 + v.2 * a, x + v.2 * b, v.2 * b' - x'] (by simpa [Fin.sum_univ_three] using h1)
        have h3 : v.1 + v.2 * a = 0 := h2 0
        have h4 : x + v.2 * b = 0 := h2 1
        have h6 : v.2 * b' - x' = 0 := h2 2
        have hv1 : 0 ≤ v.1 := hv.1
        have hv2 : 0 ≤ v.2 := hv.2
        have h5 : v.2 = 0 := by nlinarith [mul_nonneg hv2 ha.le]
        rw [h5] at h3 h4 h6
        exact ⟨Prod.ext (by simpa using h3) h5, by simpa using h4, by simpa using h6⟩)
  have hl : ∀ l : ℝ → ℝ × ℝ, Continuous l → l 0 = 0 → (∀ r > 0, l r ∈ K ∧ l r ≠ 0) →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ h, curveClass F (Γ (l r)) (φ (l r)) h = κ := fun l hl hl0 hlK => by
    filter_upwards [((hl.tendsto' 0 0 hl0).mono_left nhdsWithin_le_nhds).eventually hκ,
      self_mem_nhdsWithin] with r hr hr0
    exact hr (hlK r hr0).1 (hlK r hr0).2
  have h1 : ∀ r, Γ (r, 0) = G r ∧ φ (r, 0) = f r := fun r => by simp [Γ, φ, hG, hf]
  have h2 : ∀ r, Γ (0, r) = G' r ∧ φ (0, r) = f' r := fun r => by simp [Γ, φ]
  refine ⟨κ,
    (hl (fun r => (r, 0)) (by fun_prop) rfl fun r hr => ⟨⟨hr.le, h0⟩, ?_⟩).mono fun r hr => ?_,
    (hl (fun r => (0, r)) (by fun_prop) rfl fun r hr => ⟨⟨h0, hr.le⟩, ?_⟩).mono fun r hr => ?_⟩
  · simpa using hr.ne'
  · rwa [(h1 r).1, (h1 r).2] at hr
  · simpa using hr.ne'
  · rwa [(h2 r).1, (h2 r).2] at hr

end BareCurves
