/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.TangleBoxDeformation
import Canon.Lemmas.Checks.TangleTilt

/-!
# Smooth families of tangles follow isotopies of the box

The isotopy extension theorem for tangles in a box: a smooth family of tangles with fixed end points
is carried along by an isotopy of the box that fixes its boundary.  Arcs may become tangent to the
faces of the box in the course of the time, and then no isotopy through diffeomorphisms would do.

At a time at which arcs are tangent to the faces, a smooth map of space lifts them off.  The lifted
family follows an isotopy through diffeomorphisms for a short time, and homeomorphisms of the box
that agree with the smooth map on the tangles carry this isotopy back to the given family.

## Main results

* `Checks.TangleBoxIsotopy.exists_isContinuousIsotopyRel_of_isSmoothFamily`
-/

open Set Filter Topology TangleB
open scoped ContDiff

namespace Checks.TangleBoxIsotopy

variable {a c : ℕ}

/-- **The displacement of a lifted family.**  Let a smooth map `Ψ` of space carry the tangle `F s₀`
of a smooth family with fixed end points to a tangle `S` whose arcs are not tangent to the faces.
Then the displacements of the curves `Ψ ∘ F s` from those of `S` extend to smooth fields on space
that vanish on the boundary of the box. -/
theorem exists_displacement {F : ℝ → TangleB a c} (hF : IsSmoothFamily F) (hE : HasFixedEnds F)
    (s₀ : ℝ) {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨ : ContDiff ℝ ∞ Ψ) {S : TangleB a c}
    (hSw : S.width = (F 0).width) (hSh : S.height = (F 0).height)
    (hSarc : ∀ i t, S.arc i t = Ψ ((F s₀).arc i t))
    (hScirc : ∀ j t, S.circle j t = Ψ ((F s₀).circle j t))
    (htr : ∀ i, (deriv (S.arc i) 0).2.2 ≠ 0 ∧ (deriv (S.arc i) 1).2.2 ≠ 0) :
    ∃ g : ℝ × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ, ContDiff ℝ ∞ g ∧ (∀ x, g (s₀, x) = 0) ∧
      (∀ s, ∀ x ∈ frontier (closedBox (F 0).width (F 0).height), g (s, x) = 0) ∧
      (∀ s x, ∀ t ∈ familyDomain (a := a) (c := c) x, g (s, Ψ (familyCurve F x s₀ t)) =
        Ψ (familyCurve F x s t) - Ψ (familyCurve F x s₀ t)) ∧
      ∃ R : ℝ, ∀ s x, R ≤ ‖x‖ → g (s, x) = 0 := by
  have hfix : ∀ s s' i, (F s).arc i 0 = (F s').arc i 0 ∧ (F s).arc i 1 = (F s').arc i 1 :=
    fun s s' i => ⟨hE.arc_zero s s' i, hE.arc_one s s' i⟩
  have hmem : ∀ p ∈ openBox S.width S.height,
      p ∉ frontier (closedBox (F 0).width (F 0).height) := fun p hp hfr => by
    rw [hSw, hSh, ← interior_closedBox] at hp
    exact hfr.2 hp
  refine IsotopyExtension.exists_displacement_field (closedBox (F 0).width (F 0).height)
    (familyDomain (a := a) (c := c)) (fun x s t => Ψ (familyCurve F x s t)) s₀ ?_ ?_ ?_ ?_
  · rintro (i | j)
    · exact hΨ.comp (hF.contDiff_arc i)
    · exact hΨ.comp (hF.contDiff_circle j)
  · refine isCompact_iUnion ?_
    rintro (i | j)
    · exact isCompact_Icc.image (hΨ.continuous.comp ((F s₀).arc_contDiff i).continuous)
    · have e : (fun t => Ψ (familyCurve F (Sum.inr j) s₀ t)) ''
          familyDomain (a := a) (c := c) (Sum.inr j) = range (S.circle j) := by
        rw [show S.circle j = fun t => Ψ ((F s₀).circle j t) from funext (hScirc j)]
        exact image_univ
      rw [e]
      exact (S.circle_periodic j).compact_of_continuous one_ne_zero
        (S.circle_contDiff j).continuous
  · rintro (i | j) t₁ ht₁ ε hε
    · obtain ⟨U, hU, hUarc, hUcirc⟩ := S.arc_separated i ht₁ hε
      rw [hSarc] at hU
      refine ⟨U, hU, ?_⟩
      rintro (i' | j') t' ht' hm
      · obtain ⟨rfl, hlt⟩ := hUarc i' t' ht' (by rw [hSarc]; exact hm)
        exact ⟨t', hlt, fun s => rfl⟩
      · exact absurd (by rw [hScirc]; exact hm) (hUcirc j' t')
    · obtain ⟨U, hU, hUarc, hUcirc⟩ := S.circle_separated j t₁ hε
      rw [hScirc] at hU
      refine ⟨U, hU, ?_⟩
      rintro (i' | j') t' ht' hm
      · exact absurd (by rw [hSarc]; exact hm) (hUarc i' t' ht')
      · obtain ⟨rfl, m, hlt⟩ := hUcirc j' t' (by rw [hScirc]; exact hm)
        refine ⟨t' - m, hlt, fun s => congrArg Ψ ?_⟩
        have := (F s).circle_add_int j' (t' - m) m
        rw [sub_add_cancel] at this
        exact this
  · have hd : ∀ i, (fun t => Ψ (familyCurve F (Sum.inl i) s₀ t)) = S.arc i := fun i =>
      funext fun t => (hSarc i t).symm
    have hdc : ∀ j, (fun t => Ψ (familyCurve F (Sum.inr j) s₀ t)) = S.circle j := fun j =>
      funext fun t => (hScirc j t).symm
    rintro (i | j) t₁ ht₁
    · rw [hd, show Ψ (familyCurve F (Sum.inl i) s₀ t₁) = S.arc i t₁ from (hSarc i t₁).symm]
      by_cases hint : t₁ ∈ Ioo (0 : ℝ) 1
      · exact Or.inl ⟨S.arc_deriv_ne_zero i t₁ ht₁, hmem _ (S.arc_mem_openBox i t₁ hint)⟩
      · have hend : t₁ = 0 ∨ t₁ = 1 := by
          by_contra hcon
          rw [not_or] at hcon
          exact hint ⟨lt_of_le_of_ne ht₁.1 (Ne.symm hcon.1), lt_of_le_of_ne ht₁.2 hcon.2⟩
        refine Or.inr ⟨heightCLM, ?_, ?_, fun s => ?_⟩
        · rcases hend with rfl | rfl
          · exact (htr i).1
          · exact (htr i).2
        · have hp : S.arc i t₁ ∈ endLines (F 0).width (F 0).height := by
            rw [← hSw, ← hSh]
            rcases hend with rfl | rfl
            · exact S.arc_zero_mem i
            · exact S.arc_one_mem i
          exact eventually_frontier_height_eq (F 0).height_pos hp
        · rw [hSarc]
          rcases hend with rfl | rfl
          · exact congrArg Ψ (hfix s s₀ i).1
          · exact congrArg Ψ (hfix s s₀ i).2
    · rw [hdc, show Ψ (familyCurve F (Sum.inr j) s₀ t₁) = S.circle j t₁ from (hScirc j t₁).symm]
      exact Or.inl ⟨S.circle_deriv_ne_zero j t₁, hmem _ (S.circle_mem_openBox j t₁)⟩

/-- An isotopy of the box that fixes its boundary follows the family `F` of tangles from the time
`s` to the time `s'`: at the time `u` it carries the curves of `F s` to those of `F (θ u)`, where
`θ` is a smooth function that leads from `s` to `s'`. -/
def IsFollowed (F : ℝ → TangleB a c) (s s' : ℝ) : Prop :=
  ∃ (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (θ : ℝ → ℝ),
    IsContinuousIsotopyRel (closedBox (F 0).width (F 0).height) H ∧ ContDiff ℝ ∞ θ ∧ θ 0 = s ∧
      θ 1 = s' ∧ ∀ x, ∀ t ∈ familyDomain (a := a) (c := c) x, ∀ u,
        H u (familyCurve F x s t) = familyCurve F x (θ u) t

/-- A smooth family of tangles with fixed end points follows an isotopy of the box for a short
time. -/
theorem exists_forall_isFollowed {F : ℝ → TangleB a c} (hF : IsSmoothFamily F)
    (hE : HasFixedEnds F) (s₀ : ℝ) : ∃ δ > 0, ∀ s', |s' - s₀| < δ → IsFollowed F s₀ s' := by
  have hτ : ∀ e : Fin a × Bool, (if e.2 then (1 : ℝ) else 0) = 0 ∨
      (if e.2 then (1 : ℝ) else 0) = 1 := by
    rintro ⟨i, b⟩
    cases b <;> simp
  have hτI : ∀ e : Fin a × Bool, (if e.2 then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
    rintro ⟨i, b⟩
    cases b <;> simp
  choose k C hk hC0 hkC hkne hkeq hk0 η hη hb using
    fun e : Fin a × Bool => exists_endLift hF hE s₀ e.1 (hτ e)
  have hw : ∀ s, (F s).width = (F 0).width := fun s => hF.width_eq s 0
  have hh : ∀ s, (F s).height = (F 0).height := fun s => hF.height_eq s 0
  -- the sum of the lifts at all ends, and its size
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ e, C e := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := hD ▸ Finset.sum_nonneg fun e _ => hC0 e
  obtain ⟨l, hl, hlD⟩ : ∃ l : ℝ, 0 < l ∧ l * D < 1 :=
    ⟨1 / (D + 1), by positivity, by rw [one_div, inv_mul_lt_iff₀ (by positivity)]; linarith⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ × ℝ × ℝ → ℝ, ∀ p, g p = l * ∑ e, k e p := ⟨_, fun _ => rfl⟩
  have hgs : ContDiff ℝ ∞ g := by
    rw [funext hg]
    exact contDiff_const.mul (ContDiff.sum fun e _ => hk e)
  have hgD : ∀ p q, |g p - g q| ≤ l * D * dist p q := fun p q => by
    rw [hg, hg, ← mul_sub, abs_mul, abs_of_pos hl, mul_assoc, ← Finset.sum_sub_distrib, hD,
      Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun e _ => hkC e p q)) hl.le
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ∀ p, Ψ p = (p.1, p.2.1, p.2.2 + g p) :=
    ⟨_, fun _ => rfl⟩
  have hΨs : ContDiff ℝ ∞ Ψ := by
    rw [funext hΨ]
    fun_prop
  -- homeomorphisms of the box that agree with `Ψ` on the tangles at nearby times
  have hhomeo : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → (∀ u e, |θ u - s₀| < η e) →
      ∃ B : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Continuous (fun q : ℝ × (ℝ × ℝ × ℝ) => B q.1 q.2) ∧
        (∀ u, IsHomeomorph (B u) ∧
          B u '' closedBox (F 0).width (F 0).height = closedBox (F 0).width (F 0).height ∧
          ∀ x ∈ frontier (closedBox (F 0).width (F 0).height), B u x = x) ∧
        (∀ u, ∀ x ∉ openBox (F 0).width (F 0).height, B u x = x) ∧
        ∀ u, ∀ p ∈ (F (θ u)).carrier, B u p = Ψ p := by
    intro θ hθ hθη
    choose b hbc hbC hb0 hbk using fun e => hb e θ hθ fun u => hθη u e
    simp only [hw, hh] at hb0
    have hoff : ∀ u, ∀ p ∉ openBox (F 0).width (F 0).height, l * ∑ e, b e u p = 0 := by
      intro u p hp
      rw [Finset.sum_eq_zero fun e _ => hb0 e u p hp, mul_zero]
    refine ⟨fun u p => (p.1, p.2.1, p.2.2 + l * ∑ e, b e u p), ?_, fun u => ?_, fun u p hp => ?_,
      fun u p hp => ?_⟩
    · have : Continuous fun q : ℝ × (ℝ × ℝ × ℝ) => ∑ e, b e q.1 q.2 :=
        continuous_finsetSum _ fun e _ => hbc e
      fun_prop
    · have hcu : ∀ e, Continuous (b e u) := fun e =>
        (hbc e).comp (continuous_const.prodMk continuous_id)
      have h1 := (isContinuousIsotopyRel_vertical (w := (F 0).width) (h := (F 0).height)
        (b := fun p => l * ∑ e, b e u p) (continuous_const.mul
          (continuous_finsetSum _ fun e _ => hcu e)) (hoff u) (mul_nonneg hl.le hD0) hlD
        (fun p z hz => ?_) Real.smoothTransition.continuous Real.smoothTransition.zero
        fun u => ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩).2.2 1
      · simpa only [Real.smoothTransition.one, one_mul] using h1
      · rw [← mul_sub, mul_assoc, ← Finset.sum_sub_distrib, hD, Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => hbC e u p z hz) hl.le
    · beta_reduce
      rw [hoff u p hp, add_zero]
    · beta_reduce
      rw [hΨ, hg, Finset.sum_congr rfl fun e _ => hbk e u p hp]
  -- the lifted tangle
  obtain ⟨S, hSw, hSh, hSarc, hScirc, htr⟩ : ∃ S : TangleB a c, S.width = (F 0).width ∧
      S.height = (F 0).height ∧ (∀ i t, S.arc i t = Ψ ((F s₀).arc i t)) ∧
      (∀ j t, S.circle j t = Ψ ((F s₀).circle j t)) ∧
      ∀ i, (deriv (S.arc i) 0).2.2 ≠ 0 ∧ (deriv (S.arc i) 1).2.2 ≠ 0 := by
    obtain ⟨B, -, hB, -, hBΨ⟩ := hhomeo (fun _ => s₀) contDiff_const fun u e => by
      rw [sub_self, abs_zero]
      exact hη e
    have hin : ∀ p ∈ (F s₀).carrier, p ∈ openBox (F s₀).width (F s₀).height →
        Ψ p ∈ openBox (F s₀).width (F s₀).height := by
      intro p hp hpo
      rw [hw, hh] at hpo ⊢
      rw [← hBΨ 0 p hp]
      exact mapsTo_openBox_of_injOn (hB 0).1.injective.injOn
        (fun x hx => (hB 0).2.1 ▸ mem_image_of_mem _ hx) (hB 0).2.2 hpo
    have hend : ∀ e : Fin a × Bool, (F s₀).arc e.1 (if e.2 then 1 else 0) ∈
        frontier (closedBox (F 0).width (F 0).height) := fun e => by
      have := endLines_subset_frontier (F s₀).height_pos ((F s₀).endPoint_mem_endLines e)
      rwa [hw, hh] at this
    have hg0 : ∀ e : Fin a × Bool, g ((F s₀).arc e.1 (if e.2 then 1 else 0)) = 0 := fun e => by
      have h1 := hBΨ 0 _ ((F s₀).arc_mem_carrier e.1 (hτI e))
      rw [(hB 0).2.2 _ (hend e), hΨ] at h1
      have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h1
      simpa using h2
    obtain ⟨S, hSw, hSh, hSarc, hScirc⟩ := exists_shear (F s₀) hgs (mul_nonneg hl.le hD0) hlD hgD
      (fun i t ht => by
        have := hin _ ((F s₀).arc_mem_carrier i ⟨ht.1.le, ht.2.le⟩) ((F s₀).arc_mem_openBox i t ht)
        rw [hΨ] at this
        exact this.2.2.2.2)
      (fun j t => by
        have := hin _ ((F s₀).circle_mem_carrier j t) ((F s₀).circle_mem_openBox j t)
        rw [hΨ] at this
        exact this.2.2.2.2)
      (fun i => hg0 (i, false)) (fun i => hg0 (i, true))
    refine ⟨S, hSw.trans (hw s₀), hSh.trans (hh s₀), fun i t => (hSarc i t).trans (hΨ _).symm,
      fun j t => (hScirc j t).trans (hΨ _).symm, ?_⟩
    have hvel : ∀ e : Fin a × Bool, (deriv (S.arc e.1) (if e.2 then 1 else 0)).2.2 ≠ 0 := by
      intro e
      have hdiff : ∀ e' t, DifferentiableAt ℝ (fun t => k e' ((F s₀).arc e.1 t)) t := fun e' t =>
        (((hk e').comp ((F s₀).arc_contDiff e.1)).differentiable (by simp)).differentiableAt
      have hd : HasDerivAt (fun t => g ((F s₀).arc e.1 t))
          (l * deriv (fun t => k e ((F s₀).arc e.1 t)) (if e.2 then 1 else 0))
          (if e.2 then 1 else 0) := by
        have h1 : HasDerivAt (fun t => ∑ e', k e' ((F s₀).arc e.1 t))
            (∑ e', deriv (fun t => k e' ((F s₀).arc e.1 t)) (if e.2 then 1 else 0))
            (if e.2 then 1 else 0) := HasDerivAt.fun_sum fun e' _ => (hdiff e' _).hasDerivAt
        rw [Finset.sum_eq_single e (fun e' _ he => ?_) fun h => absurd (Finset.mem_univ e) h] at h1
        · simp only [hg]
          exact h1.const_mul l
        · have h2 : k e' =ᶠ[𝓝 ((F s₀).arc e.1 (if e.2 then 1 else 0))] 0 := by
            refine hk0 e' _ ((F s₀).arc_mem_carrier _ (hτI e)) (fun h => ?_)
              fun h => he ((F s₀).endPoint_injective h.symm)
            rw [hw, hh, ← interior_closedBox] at h
            exact (hend e).2 h
          have h3 : (fun t => k e' ((F s₀).arc e.1 t)) =ᶠ[𝓝 (if e.2 then (1 : ℝ) else 0)]
              fun _ => 0 := ((F s₀).arc_contDiff e.1).continuous.continuousAt.eventually h2
          rw [h3.deriv_eq, deriv_const]
      have h1 : HasDerivAt (fun t => (S.arc e.1 t).2.2)
          (deriv (S.arc e.1) (if e.2 then 1 else 0)).2.2 (if e.2 then 1 else 0) :=
        (hasDerivAt_coords (((S.arc_contDiff e.1).differentiable
          (by simp)).differentiableAt.hasDerivAt)).2.2
      have h2 := (hasDerivAt_coords ((((F s₀).arc_contDiff e.1).differentiable
        (by simp)).differentiableAt.hasDerivAt (x := if e.2 then (1 : ℝ) else 0))).2.2.add hd
      simp only [hSarc] at h1
      rw [h1.unique h2]
      rcases eq_or_ne (deriv ((F s₀).arc e.1) (if e.2 then 1 else 0)).2.2 0 with h | h
      · rw [h, zero_add]
        exact mul_ne_zero hl.ne' (hkeq e h)
      · rw [hkne e h]
        simpa using h
    exact fun i => ⟨hvel (i, false), hvel (i, true)⟩
  -- the displacement of the lifted family
  obtain ⟨v, hv, hv0, hvfr, hvF, R, hR⟩ := exists_displacement hF hE s₀ hΨs hSw hSh hSarc hScirc htr
  obtain ⟨δ, hδ, hsmall⟩ :=
    IsotopyExtension.exists_forall_nnnorm_fderiv_le hv hv0 hR (η := 1 / 2) (by norm_num)
  obtain ⟨ε, hεη, hεδ, hε⟩ : ∃ ε : ℝ, (∀ e, ε < η e) ∧ ε < δ ∧ 0 < ε := by
    have h1 : ∀ e, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < η e := fun e =>
      Filter.mem_of_superset (Ioo_mem_nhdsGT (hη e)) fun _ h => h.2
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun _ h => h.2
    obtain ⟨ε, ⟨h3, h4⟩, h5⟩ :=
      (((eventually_all.2 h1).and h2).and eventually_mem_nhdsWithin).exists
    exact ⟨ε, h3, h4, h5⟩
  refine ⟨ε, hε, fun s' hs' => ?_⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ → ℝ, ∀ u, θ u = s₀ + Real.smoothTransition u * (s' - s₀) :=
    ⟨_, fun _ => rfl⟩
  have hθs : ContDiff ℝ ∞ θ := by
    rw [funext hθ]
    exact contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have hθ0 : θ 0 = s₀ := by rw [hθ, Real.smoothTransition.zero, zero_mul, add_zero]
  have hθ1 : θ 1 = s' := by rw [hθ, Real.smoothTransition.one]; ring
  have hθε : ∀ u, |θ u - s₀| < ε := fun u => by
    rw [hθ, add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one u)).trans_lt hs'
  obtain ⟨B, hBc, hB, hBoff, hBΨ⟩ := hhomeo θ hθs fun u e => (hθε u).trans (hεη e)
  obtain ⟨I, hI, hIB, hBI⟩ := exists_continuous_inverse hBc (fun u => (hB u).1.bijective)
    (K := closedBox (F 0).width (F 0).height)
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    fun u x hx => hBoff u x fun h => hx (openBox_subset_closedBox _ _ h)
  have hA := isContinuousIsotopyRel_of_isAmbientIsotopyRel
    (IsotopyExtension.isAmbientIsotopyRel_id_add (isClosed_closedBox (F 0).width (F 0).height) hv
      hθs (by rw [hθ0]; exact hv0) hvfr fun u x => hsmall (θ u) ((hθε u).trans hεδ) x)
  have hIfr : ∀ u, ∀ x ∈ frontier (closedBox (F 0).width (F 0).height), I u x = x := by
    intro u x hx
    conv_lhs => rw [← (hB u).2.2 x hx]
    exact hIB u x
  have hIbox : ∀ u, I u '' closedBox (F 0).width (F 0).height =
      closedBox (F 0).width (F 0).height := fun u => by
    conv_lhs => rw [← (hB u).2.1]
    rw [image_image, image_congr fun x _ => hIB u x, image_id']
  refine ⟨fun u x => I u (B 0 x + v (θ u, B 0 x)), θ, ⟨?_, fun x => ?_, fun u => ⟨?_, ?_,
    fun x hx => ?_⟩⟩, hθs, hθ0, hθ1, fun x t ht u => ?_⟩
  · have hB0 : Continuous (B 0) := hBc.comp (continuous_const.prodMk continuous_id)
    exact hI.comp (continuous_fst.prodMk (hA.1.comp
      (continuous_fst.prodMk (hB0.comp continuous_snd))))
  · beta_reduce
    rw [hθ0, hv0, add_zero, hIB]
  · have h1 : IsHomeomorph (I u) := Homeomorph.isHomeomorph
      ⟨⟨I u, B u, hBI u, hIB u⟩, hI.comp (continuous_const.prodMk continuous_id),
        hBc.comp (continuous_const.prodMk continuous_id)⟩
    exact h1.comp ((hA.2.2 u).1.comp (hB 0).1)
  · have := (hA.2.2 u).2.1
    beta_reduce at this ⊢
    rw [← image_image (I u) fun x => B 0 x + v (θ u, B 0 x),
      ← image_image (fun x => x + v (θ u, x)) (B 0), (hB 0).2.1, this, hIbox]
  · beta_reduce
    rw [(hB 0).2.2 x hx, hvfr _ x hx, add_zero, hIfr u x hx]
  · have hmem : ∀ s, familyCurve F x s t ∈ (F s).carrier := fun s => by
      rcases x with i | j
      · exact (F s).arc_mem_carrier i ht
      · exact (F s).circle_mem_carrier j t
    beta_reduce
    rw [hBΨ 0 _ (by rw [hθ0]; exact hmem s₀), hvF _ x t ht, add_sub_cancel, ← hBΨ u _ (hmem _), hIB]

/-- The isotopy can be run backwards. -/
theorem IsFollowed.symm {F : ℝ → TangleB a c} {s s' : ℝ} (h : IsFollowed F s s') :
    IsFollowed F s' s := by
  obtain ⟨H, θ, hH, hθ, h0, h1, hF⟩ := h
  obtain ⟨K, hK, hKH⟩ := hH.exists_reverse
  refine ⟨K, fun u => θ (1 - u), hK, hθ.comp (contDiff_const.sub contDiff_id), ?_, ?_,
    fun x t ht u => ?_⟩
  · beta_reduce
    rw [sub_zero, h1]
  · beta_reduce
    rw [sub_self, h0]
  · rw [← h1, ← hF x t ht, hKH, hF x t ht]

/-- Isotopies over two successive intervals of time can be joined. -/
theorem IsFollowed.trans {F : ℝ → TangleB a c} {s s' s'' : ℝ} (h : IsFollowed F s s')
    (h' : IsFollowed F s' s'') : IsFollowed F s s'' := by
  obtain ⟨H, θ, hH, hθ, h0, h1, hF⟩ := h
  obtain ⟨H', θ', hH', hθ', h0', h1', hF'⟩ := h'
  have hρ : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (2 * u) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hρ' : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (2 * u - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have e0 : Real.smoothTransition (2 * 0) = 0 := by rw [mul_zero, Real.smoothTransition.zero]
  have e0' : Real.smoothTransition (2 * 0 - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  refine ⟨fun u x => H' (Real.smoothTransition (2 * u - 1)) (H (Real.smoothTransition (2 * u)) x),
    fun u => θ (Real.smoothTransition (2 * u)) + (θ' (Real.smoothTransition (2 * u - 1)) - s'),
    hH.comp hH' hρ.continuous hρ'.continuous e0 e0',
    (hθ.comp hρ).add ((hθ'.comp hρ').sub contDiff_const), ?_, ?_, fun x t ht u => ?_⟩
  · beta_reduce
    rw [e0, e0', h0, h0', sub_self, add_zero]
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num), h1, h1']
    ring
  · beta_reduce
    rcases le_total u (1 / 2) with hu | hu
    · rw [Real.smoothTransition.zero_of_nonpos (x := 2 * u - 1) (by linarith), hH'.2.1, h0',
        sub_self, add_zero, hF x t ht]
    · rw [Real.smoothTransition.one_of_one_le (x := 2 * u) (by linarith), hF x t ht, h1,
        hF' x t ht, add_sub_cancel]

/-- **Isotopy extension for tangles by homeomorphisms.**  Every smooth family of tangles with fixed
end points follows an isotopy of the box that fixes its boundary, also when arcs become tangent to
the faces: homeomorphisms `H u` of space carry `F 0`, parameter by parameter, to the tangles
`F (θ u)`, where `θ` is a smooth function with `θ 0 = 0` and `θ 1 = 1`. -/
theorem exists_isContinuousIsotopyRel_of_isSmoothFamily {F : ℝ → TangleB a c}
    (hF : IsSmoothFamily F) (hE : HasFixedEnds F) :
    ∃ (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (θ : ℝ → ℝ),
      IsContinuousIsotopyRel (closedBox (F 0).width (F 0).height) H ∧ ContDiff ℝ ∞ θ ∧ θ 0 = 0 ∧
        θ 1 = 1 ∧ ∀ u, (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (F (θ u)).arc i t = H u ((F 0).arc i t)) ∧
          ∀ j t, (F (θ u)).circle j t = H u ((F 0).circle j t) := by
  choose δ hδ hloc using exists_forall_isFollowed hF hE
  have hopen : IsOpen {s | IsFollowed F 0 s} := Metric.isOpen_iff.2 fun s hs =>
    ⟨δ s, hδ s, fun s' hs' => hs.trans (hloc s s' (by simpa [Real.dist_eq] using hs'))⟩
  have hclosed : IsClosed {s | IsFollowed F 0 s} := by
    refine ⟨Metric.isOpen_iff.2 fun s hs => ⟨δ s, hδ s, fun s' hs' h => hs ?_⟩⟩
    exact IsFollowed.trans h (hloc s s' (by simpa [Real.dist_eq] using hs')).symm
  have h01 : (1 : ℝ) ∈ {s | IsFollowed F 0 s} := by
    rw [IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hloc 0 0 (by simpa using hδ 0)⟩]
    exact mem_univ 1
  obtain ⟨H, θ, hH, hθ, h0, h1, hFH⟩ := h01
  exact ⟨H, θ, hH, hθ, h0, h1, fun u => ⟨fun i t ht => (hFH (Sum.inl i) t ht u).symm,
    fun j t => (hFH (Sum.inr j) t (mem_univ t) u).symm⟩⟩

end Checks.TangleBoxIsotopy
