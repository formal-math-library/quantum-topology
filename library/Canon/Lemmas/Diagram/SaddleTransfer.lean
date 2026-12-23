/-
A code placed at a saddle of a plane diagram is placed on the diagram after the saddle as well.
-/
import Canon.Lemmas.Diagram.SaddleMarking
import Canon.Lemmas.Diagram.BranchMatch

/-!
# Two plane diagrams with the same branches off a disc

Let the plane diagrams `D` and `D'` have the same branches, with the same directions and the
same overcrossings, off an open round disc, and no crossings in the closed disc.  Then they have
the same crossings, a curve of `D` off the closed disc is a curve of `D'`, and a code placed on
`D` off the disc (`Diagram.PD.IsSaddleMarking`) is placed on `D'` off the disc, every dart at the
same point of the plane (`Diagram.PD.IsSaddleMarking.transfer`).
-/

open Metric Set

namespace Diagram

namespace PlaneDiagram

variable {k k' : ℕ} {D : PlaneDiagram k} {D' : PlaneDiagram k'}
  {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- A branch of `D` is a branch of `D'` at one parameter point of `D'` only. -/
theorem SameBranch.sameParam_right {i : Fin k} {s : ℝ} {j j' : Fin k'} {t t' : ℝ}
    (h : D.SameBranch D' i s j t) (h' : D.SameBranch D' i s j' t') : SameParam j j' t t' := by
  obtain ⟨h1, c, hc, h2⟩ := h
  obtain ⟨h1', c', hc', h2'⟩ := h'
  refine D'.sameParam_of_deriv_eq_smul (h1.trans h1'.symm) (c := c * c'⁻¹)
    (mul_pos hc (inv_pos.2 hc')) ?_
  rw [h2, h2', smul_smul, mul_assoc, inv_mul_cancel₀ hc'.ne', mul_one]

/-- A branch of `D'` is a branch of `D` at one parameter point of `D` only. -/
theorem SameBranch.sameParam_left {i i' : Fin k} {s s' : ℝ} {j : Fin k'} {t : ℝ}
    (h : D.SameBranch D' i s j t) (h' : D.SameBranch D' i' s' j t) : SameParam i i' s s' :=
  h.symm.sameParam_right h'.symm

/-- Common branches do not depend on the parameters chosen for the points of the circles. -/
theorem SameBranch.congr {i i' : Fin k} {s s' : ℝ} {j j' : Fin k'} {t t' : ℝ}
    (h : D.SameBranch D' i s j t) (hs : SameParam i i' s s') (ht : SameParam j j' t t') :
    D.SameBranch D' i' s' j' t' := by
  obtain ⟨h1, c, hc, h2⟩ := h
  refine ⟨?_, c, hc, ?_⟩
  · rw [← D'.apply_eq_of_sameParam ht, ← D.apply_eq_of_sameParam hs, h1]
  · rw [← D'.deriv_eq_of_sameParam ht, ← D.deriv_eq_of_sameParam hs, h2]

/-- If every branch of `D` off an open disc is a branch of `D'` and `D` has no crossing in the
closed disc, then the crossings of `D` are crossings of `D'`. -/
theorem crossings_subset_of_sameBranch (hD : ∀ z ∈ D.crossings, z ∉ closedBall x r)
    (h1 : ∀ i s, D i s ∉ ball x r → ∃ j t, D.SameBranch D' i s j t) :
    D.crossings ⊆ D'.crossings := by
  intro z hz
  have hzb : z ∉ ball x r := fun hb => hD z hz (ball_subset_closedBall hb)
  obtain ⟨i, i', s, s', hs, hs', hne⟩ := D.mem_crossings_iff.1 hz
  obtain ⟨j, t, hb⟩ := h1 i s (hs ▸ hzb)
  obtain ⟨j', t', hb'⟩ := h1 i' s' (hs' ▸ hzb)
  refine D'.mem_crossings_iff.2 ⟨j, j', t, t', hb.1.trans hs, hb'.1.trans hs', fun hp => hne ?_⟩
  exact hb.sameParam_left (hb'.congr (SameParam.refl i' s') hp.symm)

/-- Two plane diagrams with the same branches off an open disc and without crossings in the
closed disc have the same crossings. -/
theorem crossings_eq_of_sameBranch (hD : ∀ z ∈ D.crossings, z ∉ closedBall x r)
    (hD' : ∀ z ∈ D'.crossings, z ∉ closedBall x r)
    (h1 : ∀ i s, D i s ∉ ball x r → ∃ j t, D.SameBranch D' i s j t)
    (h2 : ∀ j t, D' j t ∉ ball x r → ∃ i s, D.SameBranch D' i s j t) :
    D'.crossings = D.crossings :=
  Subset.antisymm
    (crossings_subset_of_sameBranch hD' fun j t hjt =>
      let ⟨i, s, hb⟩ := h2 j t hjt
      ⟨i, s, hb.symm⟩)
    (crossings_subset_of_sameBranch hD h1)

/-- **A curve off the disc.**  Let every branch of `D` off the open disc be a branch of `D'`.
A curve of `D` that does not meet the closed disc is then a curve of `D'`: there is a curve `j`
of `D'` such that every branch of the curve `i` of `D` is a branch of the curve `j`, and every
branch of the curve `j` is a branch of the curve `i`. -/
theorem exists_forall_sameBranch (h1 : ∀ i s, D i s ∉ ball x r → ∃ j t, D.SameBranch D' i s j t)
    {i : Fin k} (hi : ∀ s, D i s ∉ closedBall x r) :
    ∃ j, (∀ s, ∃ t, D.SameBranch D' i s j t) ∧ ∀ t, ∃ s, D.SameBranch D' i s j t := by
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hall : ∀ s, ∃ j t, D.SameBranch D' i s j t := fun s =>
    h1 i s fun hb => hi s (ball_subset_closedBall hb)
  obtain ⟨j₀, t₀, h₀⟩ := hall 0
  obtain ⟨ψ, -, hψc, hψm, hψ⟩ := D.exists_strictMonoOn_sameBranch D' (u := 0)
    (δ := 2 * Real.pi) hπ.le (fun s _ => hall s) h₀
  rw [zero_add] at hψc hψm hψ
  -- every real number is a number of a given half-open interval of length `2π` up to the period
  have hred : ∀ a s : ℝ, ∃ s₀ ∈ Ico a (a + 2 * Real.pi), ∃ m : ℤ,
      s₀ - s = m * (2 * Real.pi) := by
    intro a s
    refine ⟨s - ⌊(s - a) / (2 * Real.pi)⌋ * (2 * Real.pi), ⟨?_, ?_⟩,
      -⌊(s - a) / (2 * Real.pi)⌋, by push_cast; ring⟩
    · have h3 := Int.floor_le ((s - a) / (2 * Real.pi))
      rw [le_div_iff₀ hπ] at h3
      linarith
    · have h3 := Int.lt_floor_add_one ((s - a) / (2 * Real.pi))
      rw [div_lt_iff₀ hπ] at h3
      linarith
  refine ⟨j₀, fun s => ?_, fun t => ?_⟩
  · obtain ⟨s₀, hs₀, m, hm⟩ := hred 0 s
    rw [zero_add] at hs₀
    exact ⟨ψ s₀, (hψ s₀ ⟨hs₀.1, hs₀.2.le⟩).congr ⟨rfl, m, hm⟩ (SameParam.refl _ _)⟩
  · -- the curve `j₀` of `D'` closes up after a positive number of turns of the curve `i`
    have hb0 := hψ 0 (left_mem_Icc.2 hπ.le)
    have hb1 := (hψ (2 * Real.pi) (right_mem_Icc.2 hπ.le)).congr (i' := i) (s' := 0)
      ⟨rfl, 1, by push_cast; ring⟩ (SameParam.refl _ _)
    obtain ⟨-, m, hm⟩ := hb1.sameParam_right hb0
    have hlt : ψ 0 < ψ (2 * Real.pi) :=
      hψm (left_mem_Icc.2 hπ.le) (right_mem_Icc.2 hπ.le) hπ
    have hm0 : (0 : ℤ) < m := by
      by_contra hcon
      have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hcon
      nlinarith
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show (1 : ℤ) ≤ m by omega)
    have hge : ψ 0 + 2 * Real.pi ≤ ψ (2 * Real.pi) := by nlinarith
    obtain ⟨t₁, ht₁, n, hn⟩ := hred (ψ 0) t
    obtain ⟨s, hs, hst⟩ := intermediate_value_Icc hπ.le hψc ⟨ht₁.1, ht₁.2.le.trans hge⟩
    have hb := hψ s hs
    rw [hst] at hb
    exact ⟨s, hb.congr (SameParam.refl _ _) ⟨rfl, n, hn⟩⟩

/-- **The curves off the disc and off the crossings.**  Two plane diagrams with the same
branches off an open disc and without crossings in the closed disc have the same curves that meet
neither the closed disc nor a crossing: these correspond bijectively, corresponding curves having
a common branch. -/
theorem exists_equiv_sameBranch (hD : ∀ z ∈ D.crossings, z ∉ closedBall x r)
    (hD' : ∀ z ∈ D'.crossings, z ∉ closedBall x r)
    (h1 : ∀ i s, D i s ∉ ball x r → ∃ j t, D.SameBranch D' i s j t)
    (h2 : ∀ j t, D' j t ∉ ball x r → ∃ i s, D.SameBranch D' i s j t) :
    ∃ β : {i : Fin k // (∀ t, D i t ∉ D.crossings) ∧ ∀ t, D i t ∉ closedBall x r} ≃
        {j : Fin k' // (∀ t, D' j t ∉ D'.crossings) ∧ ∀ t, D' j t ∉ closedBall x r},
      ∀ i, ∃ s t, D.SameBranch D' i.1 s (β i).1 t := by
  have hcr : D'.crossings = D.crossings := crossings_eq_of_sameBranch hD hD' h1 h2
  have h2' : ∀ j t, D' j t ∉ ball x r → ∃ i s, D'.SameBranch D j t i s := fun j t hjt =>
    let ⟨i, s, hb⟩ := h2 j t hjt
    ⟨i, s, hb.symm⟩
  -- the curve of `D'` with the branches of a curve of `D` off the disc and off the crossings
  have key : ∀ i : {i : Fin k // (∀ t, D i t ∉ D.crossings) ∧ ∀ t, D i t ∉ closedBall x r},
      ∃ j : {j : Fin k' // (∀ t, D' j t ∉ D'.crossings) ∧ ∀ t, D' j t ∉ closedBall x r},
        (∀ s, ∃ t, D.SameBranch D' i.1 s j.1 t) ∧ ∀ t, ∃ s, D.SameBranch D' i.1 s j.1 t := by
    rintro ⟨i, hi, hi'⟩
    obtain ⟨j, hj, hj'⟩ := exists_forall_sameBranch h1 hi'
    refine ⟨⟨j, fun t => ?_, fun t => ?_⟩, hj, hj'⟩
    · obtain ⟨s, hb⟩ := hj' t
      rw [hb.1, hcr]
      exact hi s
    · obtain ⟨s, hb⟩ := hj' t
      rw [hb.1]
      exact hi' s
  choose f hf hf' using key
  -- two curves of `D` with the branches of one curve of `D'` coincide
  have hinj : Function.Injective f := by
    intro i i' hii
    obtain ⟨t, hb⟩ := hf i 0
    obtain ⟨s', hb'⟩ := hf' i' t
    rw [← hii] at hb'
    exact Subtype.ext (hb.sameParam_left hb').1
  -- a curve of `D'` off the disc and off the crossings has the branches of a curve of `D`
  have hsurj : Function.Surjective f := by
    rintro ⟨j, hj, hj'⟩
    obtain ⟨i, -, hi'⟩ := exists_forall_sameBranch h2' hj'
    have hmem : (∀ s, D i s ∉ D.crossings) ∧ ∀ s, D i s ∉ closedBall x r := by
      refine ⟨fun s => ?_, fun s => ?_⟩
      · obtain ⟨t, hb⟩ := hi' s
        rw [hb.1, ← hcr]
        exact hj t
      · obtain ⟨t, hb⟩ := hi' s
        rw [hb.1]
        exact hj' t
    refine ⟨⟨i, hmem⟩, Subtype.ext ?_⟩
    obtain ⟨t, hb⟩ := hf ⟨i, hmem⟩ 0
    obtain ⟨t', hb'⟩ := hi' 0
    exact (hb.sameParam_right hb'.symm).1
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i => ⟨0, hf i 0⟩⟩

end PlaneDiagram

namespace PD

variable {k k' : ℕ} {D : PlaneDiagram k} {D' : PlaneDiagram k'}
  {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {Q : PD} {c : Q.Crossing} {out : Q.Dart → Bool}
  {comp : Q.Dart → Fin k} {par : Q.Dart → ℝ}

/-- **The code of a saddle is placed on both diagrams.**  Let the code `Q` be placed on the plane
diagram `D` off a disc.  Let `D'` be a plane diagram without crossings in the closed disc that
has, off the open disc, the same branches as `D`, with the same directions and the same
overcrossings.  Then `Q` is placed on `D'` off the disc, with the same directions, every dart at
the same point of the plane and on the same branch. -/
theorem IsSaddleMarking.transfer (h : Q.IsSaddleMarking c out D x r comp par)
    (hD' : ∀ z ∈ D'.crossings, z ∉ closedBall x r)
    (h1 : ∀ i s, D i s ∉ Metric.ball x r →
      ∃ j t, D.SameBranch D' i s j t ∧ (D'.IsOver j t ↔ D.IsOver i s))
    (h2 : ∀ j t, D' j t ∉ Metric.ball x r →
      ∃ i s, D.SameBranch D' i s j t ∧ (D'.IsOver j t ↔ D.IsOver i s)) :
    ∃ (comp' : Q.Dart → Fin k') (par' : Q.Dart → ℝ),
      Q.IsSaddleMarking c out D' x r comp' par' ∧
        ∀ d, D.SameBranch D' (comp d) (par d) (comp' d) (par' d) := by
  -- the branches of `D'` without the overcrossings
  have h1' : ∀ i s, D i s ∉ Metric.ball x r → ∃ j t, D.SameBranch D' i s j t := by
    intro i s hs
    obtain ⟨j, t, hb, -⟩ := h1 i s hs
    exact ⟨j, t, hb⟩
  have h2' : ∀ j t, D' j t ∉ Metric.ball x r → ∃ i s, D.SameBranch D' i s j t := by
    intro j t ht
    obtain ⟨i, s, hb, -⟩ := h2 j t ht
    exact ⟨i, s, hb⟩
  have hcr : D'.crossings = D.crossings :=
    PlaneDiagram.crossings_eq_of_sameBranch h.free hD' h1' h2'
  -- every dart is placed off the open disc
  have hopp2 : ∀ c' : Q.Crossing, ∀ j : ZMod 4, Q.opp (c', j) = (c', j + 2) := fun _ _ => rfl
  have hcross : ∀ c', c' ≠ c → ∀ j : ZMod 4,
      D (comp (c', j)) (par (c', j)) ∈ D.crossings := by
    intro c' hc' j
    have h0 : D (comp (c', 0)) (par (c', 0)) ∈ D.crossings := h.bij.mapsTo hc'
    have h01 := (h.point c' hc').1
    have ho0 := h.opp (c', 0) hc'
    have ho1 := h.opp (c', 1) hc'
    rw [hopp2] at ho0 ho1
    fin_cases j
    · exact h0
    · show D (comp (c', 1)) (par (c', 1)) ∈ D.crossings
      rw [← h01]
      exact h0
    · show D (comp (c', 0 + 2)) (par (c', 0 + 2)) ∈ D.crossings
      rw [ho0.1, ho0.2]
      exact h0
    · show D (comp (c', 1 + 2)) (par (c', 1 + 2)) ∈ D.crossings
      rw [ho1.1, ho1.2, ← h01]
      exact h0
  have hoff : ∀ d : Q.Dart, D (comp d) (par d) ∉ Metric.ball x r := by
    rintro ⟨c', j⟩
    by_cases hc' : c' = c
    · rw [hc']
      exact fun hmem => (Metric.mem_ball.1 hmem).ne (Metric.mem_sphere.1 (h.mem_sphere j))
    · exact fun hmem => h.free _ (hcross c' hc' j) (Metric.ball_subset_closedBall hmem)
  -- the places of the darts on `D'`
  choose J T hJT using h1
  have hcongr : ∀ i s i' s' (hs : D i s ∉ Metric.ball x r) (hs' : D i' s' ∉ Metric.ball x r),
      i = i' → s = s' → J i s hs = J i' s' hs' ∧ T i s hs = T i' s' hs' := by
    rintro i s _ _ hs hs' rfl rfl
    exact ⟨rfl, rfl⟩
  have hb : ∀ d, D.SameBranch D' (comp d) (par d) (J (comp d) (par d) (hoff d))
      (T (comp d) (par d) (hoff d)) := fun d => (hJT _ _ (hoff d)).1
  have hov : ∀ d, D'.IsOver (J (comp d) (par d) (hoff d)) (T (comp d) (par d) (hoff d)) ↔
      D.IsOver (comp d) (par d) := fun d => (hJT _ _ (hoff d)).2
  have hpt : ∀ d, D' (J (comp d) (par d) (hoff d)) (T (comp d) (par d) (hoff d)) =
      D (comp d) (par d) := fun d => (hb d).1
  refine ⟨fun d => J (comp d) (par d) (hoff d), fun d => T (comp d) (par d) (hoff d),
    ⟨h.out_edge, h.out_opp, h.out_saddle, ?_, ?_, ?_, ?_, ?_, hD', ?_, ?_, ?_, ?_⟩, hb⟩
  · -- opp
    intro d hd
    exact hcongr _ _ _ _ _ _ (h.opp d hd).1 (h.opp d hd).2
  · -- point
    intro c' hc'
    refine ⟨by rw [hpt, hpt]; exact (h.point c' hc').1, fun hsp => (h.point c' hc').2 ?_⟩
    exact ((hb (c', 0)).congr (SameParam.refl _ _) hsp).sameParam_left (hb (c', 1))
  · -- isOver
    intro c' hc'
    rw [h.isOver c' hc', hov]
  · -- hand
    intro c' hc'
    rw [h.hand c' hc']
    obtain ⟨a, ha, hda⟩ := (hb (c', 0)).2
    obtain ⟨b, hb', hdb⟩ := (hb (c', 1)).2
    rw [hda, hdb]
    have hdet : ∀ u v : EuclideanSpace ℝ (Fin 2),
        planeDet (a • u) (b • v) = a * b * planeDet u v := fun u v => by
      simp only [planeDet, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hdet, mul_pos_iff_of_pos_left (mul_pos ha hb')]
  · -- bij
    rw [hcr]
    exact h.bij.congr fun c' _ => (hpt (c', 0)).symm
  · -- mem_sphere
    intro j
    rw [hpt]
    exact h.mem_sphere j
  · -- inj
    have hfun : (fun j => D' (J (comp (c, j)) (par (c, j)) (hoff (c, j)))
        (T (comp (c, j)) (par (c, j)) (hoff (c, j)))) = fun j => D (comp (c, j)) (par (c, j)) :=
      funext fun j => hpt (c, j)
    rw [hfun]
    exact h.inj
  · -- run
    intro d hd
    obtain ⟨δ, hδ, hsp, hrun⟩ := h.run d hd
    have hend : D (comp d) (par d + δ) = D (comp (Q.edge d)) (par (Q.edge d)) :=
      (D.apply_eq_of_sameParam hsp).symm
    have harc : ∀ s ∈ Icc (par d) (par d + δ), ∃ j t, D.SameBranch D' (comp d) s j t := by
      intro s hs
      refine h1' _ _ ?_
      rcases hs.1.eq_or_lt with rfl | hlt
      · exact hoff d
      rcases hs.2.eq_or_lt with rfl | hlt'
      · rw [hend]
        exact hoff (Q.edge d)
      · have hθ := (hrun (s - par d) ⟨by linarith, by linarith⟩).1
        rw [add_sub_cancel] at hθ
        exact fun hmem => hθ (Metric.ball_subset_closedBall hmem)
    obtain ⟨ψ, hψ0, hψc, hψm, hψb⟩ :=
      PlaneDiagram.exists_strictMonoOn_sameBranch D D' hδ.le harc (hb d)
    have hu : par d ∈ Icc (par d) (par d + δ) := ⟨le_refl _, by linarith⟩
    have hv : par d + δ ∈ Icc (par d) (par d + δ) := ⟨by linarith, le_refl _⟩
    have hlt : ψ (par d) < ψ (par d + δ) := hψm hu hv (by linarith)
    refine ⟨ψ (par d + δ) - T (comp d) (par d) (hoff d), by rw [← hψ0]; linarith, ?_, ?_⟩
    · rw [add_sub_cancel]
      exact ((hb (Q.edge d)).congr hsp (SameParam.refl _ _)).sameParam_right (hψb _ hv)
    · intro θ' hθ'
      have hmem : T (comp d) (par d) (hoff d) + θ' ∈ Icc (ψ (par d)) (ψ (par d + δ)) := by
        rw [hψ0]
        exact ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩
      obtain ⟨s, hs, hψs⟩ := intermediate_value_Icc (by linarith) hψc hmem
      have hs1 : par d < s := by
        rcases hs.1.eq_or_lt with rfl | hlt1
        · rw [hψ0] at hψs
          linarith [hθ'.1]
        · exact hlt1
      have hs2 : s < par d + δ := by
        rcases hs.2.eq_or_lt with rfl | hlt2
        · linarith [hθ'.2]
        · exact hlt2
      have hθ := hrun (s - par d) ⟨by linarith, by linarith⟩
      rw [add_sub_cancel] at hθ
      rw [← hψs, (hψb s hs).1, hcr]
      exact hθ
  · -- loops
    obtain ⟨β, -⟩ := PlaneDiagram.exists_equiv_sameBranch h.free hD' h1' h2'
    rw [h.loops]
    exact Nat.card_congr β

end PD

end Diagram
