/-
The third move of a negative triangle.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.States
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.SmallDisc
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Bigon
import Canon.Lemmas.FloerLinks.MoveStep.MoveArcs

/-!
# The triangle over the middle crossing

While the standing graphs cross at the abscissas `0` and `± √3`, the moving graph is brought by a
bump from one side of the middle crossing to the other.  In a small round disc about it these are
the arcs of a third move with three positive crossings, the moving arc being the top or the bottom
one.

## Main results

* `FloerLinks.Sweep.IsBendFrame.exists_third`: **the arcs of the triangle.**
-/

noncomputable section

open Knot Set Metric
open Diagram (PlaneDiagram vertProj planeDet SameParam)
open Diagram.PlaneDiagram (OnArc onArc_of_mem inArc_of_mem)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

open MoveStep (OnArcs InArcs IsMoveArcs arcCrossings)

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

variable {n : ℕ}

/-- Three arcs in a disc, `T` above `M` above `B`, of which two meet once and positively, along
each in opposite orders before and after, are the arcs of a third move. -/
private theorem isMoveArcs_of_triple {P : Fin 2 → PlaneDiagram n}
    {Q : Fin 2 → Link (𝓡 3) Space n} (hP : ∀ e, (P e).IsProjectionOf (Q e)) {c : Plane} {r : ℝ}
    (hr : 0 < r) {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} (hlt : ∀ q, lo q < hi q)
    (hshort : ∀ q, hi q < lo q + 2 * Real.pi)
    (hdisj : ∀ q q' j u, OnArc (I q) (lo q) (hi q) j u → OnArc (I q') (lo q') (hi q') j u → q = q')
    (hclosed : ∀ e j u, P e j u ∈ closedBall c r ↔ OnArcs I lo hi j u)
    (hball : ∀ e j u, P e j u ∈ ball c r ↔ InArcs I lo hi j u)
    (hQ : ∀ j u, ¬ InArcs I lo hi j u → Q 0 j u = Q 1 j u)
    (hinj : ∀ e q, InjOn (fun u => P e (I q) u) (Icc (lo q) (hi q)))
    {T M B : Fin 3} (hne : T ≠ M ∧ T ≠ B ∧ M ≠ B) {X : Fin 2 → Fin 3 → ℝ × ℝ}
    (hmeet : ∀ e k, ∀ a ∈ Icc (lo (![T, T, M] k)) (hi (![T, T, M] k)),
      ∀ b ∈ Icc (lo (![M, B, B] k)) (hi (![M, B, B] k)),
        (P e (I (![T, T, M] k)) a = P e (I (![M, B, B] k)) b ↔ a = (X e k).1 ∧ b = (X e k).2) ∧
          Q e (I (![M, B, B] k)) b 2 < Q e (I (![T, T, M] k)) a 2)
    (hX : ∀ e k, (X e k).1 ∈ Ioo (lo (![T, T, M] k)) (hi (![T, T, M] k)) ∧
      (X e k).2 ∈ Icc (lo (![M, B, B] k)) (hi (![M, B, B] k)))
    (hsign : ∀ k, 0 < planeDet (deriv (P 0 (I (![T, T, M] k))) (X 0 k).1)
      (deriv (P 0 (I (![M, B, B] k))) (X 0 k).2))
    (hTop : (X 0 0).1 < (X 0 1).1 ∧ (X 1 1).1 < (X 1 0).1 ∨
      (X 0 1).1 < (X 0 0).1 ∧ (X 1 0).1 < (X 1 1).1)
    (hMiddle : (X 0 0).2 < (X 0 2).1 ∧ (X 1 2).1 < (X 1 0).2 ∨
      (X 0 2).1 < (X 0 0).2 ∧ (X 1 0).2 < (X 1 2).1)
    (hBottom : (X 0 1).2 < (X 0 2).2 ∧ (X 1 2).2 < (X 1 1).2 ∨
      (X 0 2).2 < (X 0 1).2 ∧ (X 1 1).2 < (X 1 2).2) :
    IsMoveArcs P c r I lo hi ∧
      ∀ z ∈ arcCrossings (P 0) I lo hi, z.1.1 ≠ B ∧ z.2.1 ≠ T := by
  have hsep : ∀ {q q'}, q ≠ q' → ∀ a ∈ Icc (lo q) (hi q), ∀ b ∈ Icc (lo q') (hi q'),
      ¬ SameParam (I q) (I q') a b := fun hqq a ha b hb ⟨e, k, hk⟩ =>
    hqq (hdisj _ _ _ _ (onArc_of_mem ha) ⟨e, -k, by convert hb using 1; push_cast; linarith⟩)
  have hpair : ∀ k, ![T, T, M] k ≠ ![M, B, B] k := fun k => by
    fin_cases k <;> simp [hne.1, hne.2.1, hne.2.2]
  have hcross : ∀ e, arcCrossings (P e) I lo hi =
      {((T, (X e 0).1), M, (X e 0).2), ((T, (X e 1).1), B, (X e 1).2),
        ((M, (X e 2).1), B, (X e 2).2)} := by
    intro e
    ext ⟨⟨q, a⟩, q', b⟩
    constructor
    · rintro ⟨ha, hb, he, hns, ho⟩
      have hqq : q ≠ q' := fun h => by
        subst h
        obtain rfl : a = b := hinj e q ha hb he
        exact hns ⟨rfl, 0, by simp⟩
      obtain ⟨k, hk⟩ := (by decide : ∀ T M B : Fin 3, T ≠ M ∧ T ≠ B ∧ M ≠ B → ∀ q q', q ≠ q' →
        ∃ k, q = ![T, T, M] k ∧ q' = ![M, B, B] k ∨ q' = ![T, T, M] k ∧ q = ![M, B, B] k)
          T M B hne q q' hqq
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := (hmeet e k a ha b hb).1.1 he
        fin_cases k <;> simp
      · exact absurd (((hP e).2 _ _ _ _ he hns).1 ho) (hmeet e k b hb a ha).2.not_gt
    · intro hm
      obtain ⟨k, hk⟩ : ∃ k, ((q, a), q', b) =
          ((![T, T, M] k, (X e k).1), ![M, B, B] k, (X e k).2) := by
        rcases hm with hm | hm | hm
        exacts [⟨0, hm⟩, ⟨1, hm⟩, ⟨2, hm⟩]
      simp only [Prod.mk.injEq] at hk
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hk
      have ha := Ioo_subset_Icc_self (hX e k).1
      obtain ⟨he, hlt⟩ := hmeet e k _ ha _ (hX e k).2
      have hns := hsep (hpair k) _ ha _ (hX e k).2
      exact ⟨ha, (hX e k).2, he.2 ⟨rfl, rfl⟩, hns, ((hP e).2 _ _ _ _ (he.2 ⟨rfl, rfl⟩) hns).2 hlt⟩
  have hcard : ∀ e, (arcCrossings (P e) I lo hi).ncard = 3 := fun e => by
    rw [hcross, ncard_eq_three]
    exact ⟨_, _, _, by simp [hne.2.2], by simp [hne.1], by simp [hne.1], rfl⟩
  have hagree : ∀ j u, ¬ InArcs I lo hi j u → ((P 1).IsOver j u ↔ (P 0).IsOver j u) :=
    fun j u hu => isOver_agree hP hball hQ hu
  refine ⟨⟨MoveStep.isArcPair_of_changed hr ⟨fun j u hu => ⟨by rw [(hP 1).1, (hP 0).1, hQ j u hu],
      hagree j u hu⟩, ⟨hclosed 0, hball 0⟩, ⟨hclosed 1, hball 1⟩⟩ hlt hshort hdisj fun e y hy => ?_,
    hagree, fun e => by rw [hcross]; simp,
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hcard 0, hcard 1⟩))),
    fun _ e y hy => ?_, fun h => absurd h (by norm_num),
    fun _ => ⟨T, M, B, fun e => X e 0, fun e => X e 1, fun e => X e 2, hne.1, hne.2.1, hne.2.2,
      hcross, ⟨hsign 0, hsign 1, hsign 2⟩, hTop, hMiddle, hBottom⟩⟩, fun z hz => ?_⟩
  · rw [hcross] at hy
    rcases hy with rfl | rfl | rfl
    exacts [(hball e _ _).2 ⟨T, inArc_of_mem (hX e 0).1⟩,
      (hball e _ _).2 ⟨T, inArc_of_mem (hX e 1).1⟩, (hball e _ _).2 ⟨M, inArc_of_mem (hX e 2).1⟩]
  · rw [hcross] at hy
    rcases hy with rfl | rfl | rfl
    exacts [hne.1, hne.2.1, hne.2.2]
  · rw [hcross] at hz
    rcases hz with rfl | rfl | rfl
    exacts [⟨hne.2.1, hne.1.symm⟩, ⟨hne.2.1, hne.2.1.symm⟩, ⟨hne.2.2, hne.2.1.symm⟩]

/-- The position at the time `t` of passing the middle crossing. -/
private abbrev middlePose (t : ℝ) : (Fin 5 → ℝ) × ℝ × ℝ := (![1, 0, 0, 0, 0], -5 / 2, t)

/-- The cubic difference. -/
private abbrev middleGap (d : ℝ → ℝ) : ℝ → ℝ := bentGap d (fun _ => 0) ![1, 0, 0, 0, 0]

/-- The standing graphs about the middle crossing. -/
private abbrev standGraph (β d : ℝ → ℝ) : Fin 3 → ℝ → ℝ :=
  ![fun x => β x + middleGap d x, β, β]

/-- The moving graph through the middle crossing. -/
private abbrev middleGraph (ψ₀ : ℝ → ℝ) (y : ℝ) : ℝ := 5 / 2 + saturate (-5 / 2) * ψ₀ y

/-- The bumps do not enter the cubic difference. -/
private theorem bentGap_middle (d φ : ℝ → ℝ) : bentGap d φ ![1, 0, 0, 0, 0] = middleGap d :=
  funext fun x => by simp [bentGap, rawGap, saturate]

/-- Near the middle the difference is the cubic, of slope `-3` there. -/
private theorem middleGap_facts (d : ℝ → ℝ) :
    (∀ x : ℝ, |x| ≤ 6 → middleGap d x = x ^ 3 - 3 * x) ∧ deriv (middleGap d) 0 = -3 := by
  have hg : ∀ i, |(![1, 0, 0, 0, 0] : Fin 5 → ℝ) i| ≤ 11 := fun i => by fin_cases i <;> simp
  have hraw : rawGap d (fun _ => 0) ![1, 0, 0, 0, 0] = foldCubic 0 := funext fun x => by
    simp [rawGap, foldCubic]
  refine ⟨fun x hx => ?_, ?_⟩
  · exact (bentGap_of_abs_le d _ hg hx).trans (by simp [hraw, foldCubic])
  · show deriv (bentGap d (fun _ => 0) ![1, 0, 0, 0, 0]) 0 = -3
    rw [deriv_bentGap_of_abs_lt d _ hg (by norm_num), hraw, (hasDerivAt_foldCubic 0 0).deriv]
    norm_num

/-- At the abscissa `0` the standing graphs have one value. -/
private theorem standGraph_zero (β d : ℝ → ℝ) (q : Fin 3) : standGraph β d q 0 = β 0 := by
  fin_cases q <;> simp [(middleGap_facts d).1 0 (by norm_num)]

variable {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} {pos : Fin 3 → ℝ → ℝ}
  {β d ψ₀ : ℝ → ℝ} {Y s : ℝ} {ctr : Plane} {R : ℝ} {T : Plane ≃L[ℝ] ℝ × ℝ} {o : Plane}
  {Q Q₀ : (Fin 5 → ℝ) × ℝ × ℝ → Link (𝓡 3) Space n} {φ φ₀ χ₀ : ℝ → ℝ}

/-- The shadow of a point from its coordinates. -/
private theorem vertProj_eq (T : Plane ≃L[ℝ] ℝ × ℝ) (o : Plane) (p : Space) :
    vertProj p = o + T.symm (crossCoord T o p) := by
  simp [crossCoord]

/-- The coordinates along the standing runs. -/
private theorem boxPoint_stand {χ : ℝ → ℝ}
    (hQ : IsBentFamily Q I lo hi pos ctr R T o β d ψ₀ φ χ s) (t : ℝ) {q : Fin 3} (hq : q ≠ 2)
    {θ : ℝ} (hθ : θ ∈ Icc (lo q) (hi q)) :
    crossCoord T o (Q (middlePose t) (I q) θ) = (pos q θ, standGraph β d q (pos q θ)) := by
  refine Prod.ext (hQ.abscissa _ q hq θ hθ) ?_
  obtain rfl | rfl := (by decide : ∀ q : Fin 3, q ≠ 2 → q = 0 ∨ q = 1) q hq
  · rw [hQ.box.upper _ θ hθ, hQ.abscissa _ 0 hq θ hθ]
    simp [bentGap_middle]
  · rw [hQ.box.lower _ θ hθ, hQ.abscissa _ 1 hq θ hθ]
    simp

/-- The coordinates along the moving run. -/
private theorem boxPoint_moving {χ : ℝ → ℝ}
    (hQ : IsBentFamily Q I lo hi pos ctr R T o β d ψ₀ φ χ s) (t : ℝ) {θ : ℝ}
    (hθ : θ ∈ Icc (lo 2) (hi 2)) :
    crossCoord T o (Q (middlePose t) (I 2) θ) =
      (middleGraph ψ₀ (pos 2 θ) + saturate t * χ (pos 2 θ), pos 2 θ) := by
  refine Prod.ext ?_ (hQ.ordinate _ θ hθ)
  rw [hQ.box.third _ θ hθ, hQ.ordinate _ θ hθ]
  rfl

namespace IsBendFrame

variable (h : IsBendFrame I lo hi pos β d ψ₀ Y s)

include h

/-- The standing graphs are in the band near the middle. -/
private theorem abs_standGraph_le (q : Fin 3) {x : ℝ} (hx : |x| ≤ 1) :
    |standGraph β d q x| ≤ Y := by
  obtain ⟨b₁, b₂⟩ := h.bound (fun _ => 0) (by simp) ![1, 0, 0, 0, 0] x
    ⟨by linarith [(abs_le.1 hx).1], by linarith [(abs_le.1 hx).2]⟩
  fin_cases q
  exacts [b₂, b₁, b₁]

/-- The moving graph passes the middle crossing throughout the band. -/
private theorem middleGraph_eq_zero {y : ℝ} (hy : |y| ≤ Y) : middleGraph ψ₀ y = 0 := by
  rw [middleGraph, saturate_of_abs_le (abs_le.2 ⟨by norm_num, by norm_num⟩), h.band_one y hy]
  norm_num

/-- The abscissae rise. -/
private theorem strictMonoOn_pos {q : Fin 3} (hq : q ≠ 2) :
    StrictMonoOn (pos q) (Icc (lo q) (hi q)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) (h.smooth_pos q).continuous.continuousOn
    fun θ hθ => h.rise q hq θ (interior_subset hθ)

/-- The ordinate falls, turned by the side. -/
private theorem strictAntiOn_pos : StrictAntiOn (fun θ => s * pos 2 θ) (Icc (lo 2) (hi 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    ((h.smooth_pos 2).continuous.const_mul s).continuousOn fun θ hθ => ?_
  rw [deriv_const_mul s ((h.smooth_pos 2).differentiable (by simp) θ)]
  exact h.fall θ (interior_subset hθ)

/-- A coordinate takes no value twice. -/
private theorem injOn_pos (q : Fin 3) : InjOn (pos q) (Icc (lo q) (hi q)) := by
  rcases eq_or_ne q 2 with rfl | hq
  exacts [fun x hx y hy e => h.strictAntiOn_pos.injOn hx hy (congrArg (s * ·) e),
    (h.strictMonoOn_pos hq).injOn]

/-- The abscissae take the values near the middle. -/
private theorem exists_pos_eq {q : Fin 3} (hq : q ≠ 2) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ θ ∈ Ioo (lo q) (hi q), pos q θ = x :=
  intermediate_value_Ioo (h.lt q).le (h.smooth_pos q).continuous.continuousOn
    ⟨by linarith [(h.cover q hq).1, (abs_le.1 hx).1],
      by linarith [(h.cover q hq).2, (abs_le.1 hx).2]⟩

/-- The ordinate takes the values of the band. -/
private theorem exists_pos_two_eq {y : ℝ} (hy : |y| ≤ Y) :
    ∃ θ ∈ Icc (lo 2) (hi 2), pos 2 θ = y := by
  obtain ⟨θ, hθ, e⟩ := intermediate_value_uIcc (h.smooth_pos 2).continuous.continuousOn
    (h.cover_band (abs_le.1 hy))
  exact ⟨θ, by rwa [uIcc_of_le (h.lt 2).le] at hθ, e⟩

end IsBendFrame

/-- A disc about the middle crossing with the three subruns over it, for the position `Q₀` at
rest, and the reach `η` within which the moving run stays in it. -/
private structure IsMiddleDisc (Q₀ : (Fin 5 → ℝ) × ℝ × ℝ → Link (𝓡 3) Space n)
    (I : Fin 3 → Fin n) (lo hi : Fin 3 → ℝ) (pos : Fin 3 → ℝ → ℝ) (ctr : Plane) (R : ℝ)
    (T : Plane ≃L[ℝ] ℝ × ℝ) (o : Plane) (β ψ₀ : ℝ → ℝ) (c : Plane) (r η : ℝ)
    (τ lo' hi' : Fin 3 → ℝ) : Prop where
  radius : 0 < r
  inner : closedBall c r ⊆ ball ctr R ∩ {z | |(T (z - o)).1| < 1}
  sub : ∀ q, lo q < lo' q ∧ hi' q < hi q
  middle : ∀ q, τ q ∈ Ioo (lo' q) (hi' q) ∧ (q ≠ 2 → pos q (τ q) = 0)
  window : ∀ q, ∀ θ ∈ Icc (lo q) (hi q),
    (dist (vertProj (Q₀ (middlePose 0) (I q) θ)) c ≤ r ↔ θ ∈ Icc (lo' q) (hi' q)) ∧
      (dist (vertProj (Q₀ (middlePose 0) (I q) θ)) c < r ↔ θ ∈ Ioo (lo' q) (hi' q))
  reach_pos : 0 < η
  reach : ∀ u y : ℝ, |u| ≤ η → |y - β 0| ≤ η → o + T.symm (middleGraph ψ₀ y + u, y) ∈ ball c r

/-- Such discs exist. -/
private theorem exists_isMiddleDisc (h : IsBendFrame I lo hi pos β d ψ₀ Y s)
    (h₀ : IsBentFamily Q₀ I lo hi pos ctr R T o β d ψ₀ φ₀ χ₀ s) :
    ∃ c r η τ lo' hi', IsMiddleDisc Q₀ I lo hi pos ctr R T o β ψ₀ c r η τ lo' hi' := by
  have hsat0 : saturate 0 = 0 := by simp [saturate]
  set c : Plane := o + T.symm (0, β 0) with hc
  have hzero : |(0 : ℝ)| ≤ 1 := by norm_num
  have hβY : |β 0| ≤ Y := standGraph_zero β d 1 ▸ h.abs_standGraph_le 1 hzero
  have hτex : ∀ q, ∃ θ ∈ Icc (lo q) (hi q),
      vertProj (Q₀ (middlePose 0) (I q) θ) = c ∧ (q ≠ 2 → pos q θ = 0) := fun q => by
    rcases eq_or_ne q 2 with rfl | hq
    · obtain ⟨θ, hθ, e⟩ := h.exists_pos_two_eq hβY
      refine ⟨θ, hθ, ?_, fun h2 => absurd rfl h2⟩
      rw [vertProj_eq T o, boxPoint_moving h₀ 0 hθ, e, h.middleGraph_eq_zero hβY, hsat0, zero_mul,
        add_zero]
    · obtain ⟨θ, hθ, e⟩ := h.exists_pos_eq hq hzero
      refine ⟨θ, Ioo_subset_Icc_self hθ, ?_, fun _ => e⟩
      rw [vertProj_eq T o, boxPoint_stand h₀ 0 hq (Ioo_subset_Icc_self hθ), e, standGraph_zero]
  choose τ hτ hτc hτ0 using hτex
  have hcR : c ∈ ball ctr R := by
    obtain ⟨θ, hθ, e⟩ := h.exists_pos_eq (q := 0) (by decide) hzero
    have e' : vertProj (Q₀ (middlePose 0) (I 0) θ) = c := by
      rw [vertProj_eq T o, boxPoint_stand h₀ 0 (by decide) (Ioo_subset_Icc_self hθ), e,
        standGraph_zero]
    exact e' ▸ mem_ball.2 ((h₀.box.open_iff _ _ _).2 ⟨0, inArc_of_mem hθ⟩)
  have hτin : ∀ q, τ q ∈ Ioo (lo q) (hi q) := fun q => by
    obtain ⟨q', hq'⟩ := (h₀.box.open_iff (middlePose 0) (I q) (τ q)).1 (by rw [hτc q]; exact hcR)
    obtain rfl : q' = q := h₀.box.disjoint _ _ _ _ hq'.onArc (onArc_of_mem (hτ q))
    refine ⟨(hτ q').1.lt_of_ne fun e => ?_, (hτ q').2.lt_of_ne fun e => ?_⟩
    · rw [← e] at hq'
      exact Diagram.PlaneDiagram.not_inArc_left (h₀.box.short q') hq'
    · rw [e] at hq'
      exact Diagram.PlaneDiagram.not_inArc_right (h₀.box.short q') hq'
  choose ρ hρ hρ' using fun q => exists_radius_subarc
    (γ := fun θ => vertProj (Q₀ (middlePose 0) (I q) θ))
    (Diagram.vertProjL.contDiff.comp ((Q₀ (middlePose 0)).contDiff (I q))) (hτin q)
    (by
      rw [Diagram.deriv_vertProj_comp (((Q₀ _).contDiff (I q)).differentiable (by simp) _)]
      exact h₀.box.velocity_ne_zero (hτ q))
    (fun x hx y hy e => h₀.box.injOn_box _ q hx hy (boxPoint_eq_iff.2 e))
  have hU : ball ctr R ∩ {z | |(T (z - o)).1| < 1} ∈ 𝓝 c := by
    refine Filter.inter_mem (isOpen_ball.mem_nhds hcR) ((isOpen_lt ?_ continuous_const).mem_nhds ?_)
    · exact (continuous_fst.comp (T.continuous.comp (continuous_id.sub continuous_const))).abs
    · simp [hc]
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  set r := min ε (min (ρ 0) (min (ρ 1) (ρ 2))) / 2
  have hm : 0 < min ε (min (ρ 0) (min (ρ 1) (ρ 2))) :=
    lt_min hε (lt_min (hρ 0) (lt_min (hρ 1) (hρ 2)))
  have hr : 0 < r := half_pos hm
  have hrρ : ∀ q, r < ρ q := fun q => (half_lt_self hm).trans_le <| (min_le_right _ _).trans <| by
    fin_cases q <;> simp
  choose lo' hi' hlo hlo' hhi hhi' hwin using fun q => hρ' q r ⟨hr, hrρ q⟩
  simp only [hτc] at hwin
  have hF : ContinuousAt (fun z : ℝ × ℝ => o + T.symm (middleGraph ψ₀ z.2 + z.1, z.2)) (0, β 0) :=
    (continuous_const.add (T.symm.continuous.comp (((continuous_const.add
      (continuous_const.mul (h.smooth_band.continuous.comp continuous_snd))).add
        continuous_fst).prodMk continuous_snd))).continuousAt
  obtain ⟨η, hη, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hF.preimage_mem_nhds (isOpen_ball.mem_nhds
      (show o + T.symm (middleGraph ψ₀ (β 0) + 0, β 0) ∈ ball c r by
        rw [h.middleGraph_eq_zero hβY, add_zero, hc]; exact mem_ball_self hr)))
  exact ⟨c, r, η, τ, lo', hi', hr, (closedBall_subset_closedBall
    ((half_le_self hm.le).trans (min_le_left _ _))).trans hεU, fun q => ⟨hlo q, hhi' q⟩,
    fun q => ⟨⟨hlo' q, hhi q⟩, hτ0 q⟩, hwin, hη,
    fun u y hu hy => @hsub (u, y) (by simp [Prod.dist_eq, Real.dist_eq, hu, hy])⟩

namespace IsMiddleDisc

variable {c : Plane} {r η δ : ℝ} {τ lo' hi' : Fin 3 → ℝ}
  (hD : IsMiddleDisc Q₀ I lo hi pos ctr R T o β ψ₀ c r η τ lo' hi')
  {χ : ContDiffBump (β 0)} (hχ : χ.rOut ≤ η)
  (h₀ : IsBentFamily Q₀ I lo hi pos ctr R T o β d ψ₀ φ₀ χ₀ s)
  (hQ : IsBentFamily Q I lo hi pos ctr R T o β d ψ₀ φ χ s) (hδη : δ ≤ η) (hδ1 : δ ≤ 1)

include hD hχ h₀ hQ hδη hδ1

/-- A point of a run that moves is in the open disc, so is the one at rest. -/
private theorem point_cases {t : ℝ} (ht : |t| ≤ δ) (q : Fin 3) {θ : ℝ}
    (hθ : θ ∈ Icc (lo q) (hi q)) :
    vertProj (Q (middlePose t) (I q) θ) = vertProj (Q₀ (middlePose 0) (I q) θ) ∨
      vertProj (Q (middlePose t) (I q) θ) ∈ ball c r ∧
        vertProj (Q₀ (middlePose 0) (I q) θ) ∈ ball c r := by
  rcases eq_or_ne q 2 with rfl | hq
  · have hsat0 : saturate 0 = 0 := by simp [saturate]
    rw [vertProj_eq T o, vertProj_eq T o, boxPoint_moving hQ t hθ, boxPoint_moving h₀ 0 hθ, hsat0,
      zero_mul, add_zero]
    by_cases hz : χ (pos 2 θ) = 0
    · exact Or.inl (by rw [hz, mul_zero, add_zero])
    have hy : |pos 2 θ - β 0| ≤ η := by
      rw [← Real.dist_eq]
      exact (le_of_lt (not_le.1 fun hle => hz (χ.zero_of_le_dist hle))).trans hχ
    refine Or.inr ⟨hD.reach _ _ ?_ hy,
      by simpa using hD.reach 0 _ (by simpa using hD.reach_pos.le) hy⟩
    rw [saturate_of_abs_le (by linarith), abs_mul, abs_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg t) χ.le_one).trans (ht.trans hδη)
  · exact Or.inl (by rw [vertProj_eq T o, vertProj_eq T o, boxPoint_stand hQ t hq hθ,
      boxPoint_stand h₀ 0 hq hθ])

/-- The subruns are what is over the disc. -/
private theorem window_moved {t : ℝ} (ht : |t| ≤ δ) (q : Fin 3) {θ : ℝ}
    (hθ : θ ∈ Icc (lo q) (hi q)) :
    (dist (vertProj (Q (middlePose t) (I q) θ)) c ≤ r ↔ θ ∈ Icc (lo' q) (hi' q)) ∧
      (dist (vertProj (Q (middlePose t) (I q) θ)) c < r ↔ θ ∈ Ioo (lo' q) (hi' q)) := by
  rcases hD.point_cases hχ h₀ hQ hδη hδ1 ht q hθ with e | ⟨hb, hb₀⟩
  · rw [e]
    exact hD.window q θ hθ
  · have hm := ((hD.window q θ hθ).2).1 (mem_ball.1 hb₀)
    exact ⟨iff_of_true (mem_ball.1 hb).le (Ioo_subset_Icc_self hm),
      iff_of_true (mem_ball.1 hb) hm⟩

/-- The disc meets the shadow in the subruns, with only their ends on the circle. -/
private theorem meets {t : ℝ} (ht : |t| ≤ δ) (j : Fin n) (u : ℝ) :
    (vertProj (Q (middlePose t) j u) ∈ closedBall c r ↔ OnArcs I lo' hi' j u) ∧
      (vertProj (Q (middlePose t) j u) ∈ ball c r ↔ InArcs I lo' hi' j u) := by
  rw [mem_closedBall, mem_ball]
  have hback : ∀ {q}, Icc (lo' q) (hi' q) ⊆ Icc (lo q) (hi q) := fun {q} =>
    Icc_subset_Icc (hD.sub q).1.le (hD.sub q).2.le
  have hin : dist (vertProj (Q (middlePose t) j u)) c ≤ r → InArcs I lo hi j u := fun hd =>
    (hQ.box.open_iff _ j u).1 (mem_ball.1 (hD.inner (mem_closedBall.2 hd)).1)
  refine ⟨⟨fun hd => ?_, ?_⟩, ⟨fun hd => ?_, ?_⟩⟩
  · obtain ⟨q, rfl, k, hk⟩ := hin hd
    exact ⟨q, rfl, k, (hD.window_moved hχ h₀ hQ hδη hδ1 ht q (Ioo_subset_Icc_self hk)).1.1
      (by rwa [((Q _).periodic _).int_mul k u])⟩
  · rintro ⟨q, rfl, k, hk⟩
    rw [← ((Q _).periodic _).int_mul k u]
    exact (hD.window_moved hχ h₀ hQ hδη hδ1 ht q (hback hk)).1.2 hk
  · obtain ⟨q, rfl, k, hk⟩ := hin hd.le
    exact ⟨q, rfl, k, (hD.window_moved hχ h₀ hQ hδη hδ1 ht q (Ioo_subset_Icc_self hk)).2.1
      (by rwa [((Q _).periodic _).int_mul k u])⟩
  · rintro ⟨q, rfl, k, hk⟩
    rw [← ((Q _).periodic _).int_mul k u]
    exact (hD.window_moved hχ h₀ hQ hδη hδ1 ht q (hback (Ioo_subset_Icc_self hk))).2.2 hk

/-- Outside the open disc nothing moves. -/
private theorem rest {t t' : ℝ} (ht : |t| ≤ δ) (ht' : |t'| ≤ δ) (l : Fin n) (θ : ℝ)
    (hout : vertProj (Q (middlePose t) l θ) ∉ ball c r) :
    Q (middlePose t) l θ = Q (middlePose t') l θ := by
  by_cases hin : InArcs I lo hi l θ
  · obtain ⟨q, rfl, k, hk⟩ := hin
    rw [← ((Q (middlePose t)).periodic (I q)).int_mul k θ] at hout ⊢
    rw [← ((Q (middlePose t')).periodic (I q)).int_mul k θ]
    have hm := Ioo_subset_Icc_self hk
    have e := (hD.point_cases hχ h₀ hQ hδη hδ1 ht q hm).resolve_right fun hb => hout hb.1
    rcases hD.point_cases hχ h₀ hQ hδη hδ1 ht' q hm with e' | hb
    · exact Diagram.eq_of_vertProj_eq_of_apply_two_eq (e.trans e'.symm) (hQ.level _ _ q _ hm)
    · exact absurd hb.2 (e ▸ hout)
  · exact (hQ.box.static_eq hin _ _).1

/-- In the disc the abscissae are below one. -/
private theorem abs_pos_lt {t : ℝ} (ht : |t| ≤ δ) {q : Fin 3} (hq : q ≠ 2) {x : ℝ}
    (hx : x ∈ Icc (lo' q) (hi' q)) : |pos q x| < 1 := by
  have h1 := (hD.inner ((hD.meets hχ h₀ hQ hδη hδ1 ht _ _).1.2 ⟨q, onArc_of_mem hx⟩)).2
  simpa [vertProj_eq T o,
    boxPoint_stand hQ t hq (Icc_subset_Icc (hD.sub q).1.le (hD.sub q).2.le hx)] using h1

variable (h : IsBendFrame I lo hi pos β d ψ₀ Y s)
  (hone : ∀ t, |t| ≤ δ → ∀ q, χ (standGraph β d q t) = 1)

include h

/-- The standing runs meet at the middle alone. -/
private theorem middle_iff {t : ℝ} (ht : |t| ≤ δ) {x y : ℝ} (hx : x ∈ Icc (lo' 0) (hi' 0))
    (hy : y ∈ Icc (lo' 1) (hi' 1)) :
    crossCoord T o (Q (middlePose t) (I 0) x) = crossCoord T o (Q (middlePose t) (I 1) y) ↔
      x = τ 0 ∧ y = τ 1 := by
  have hsub : ∀ q, Icc (lo' q) (hi' q) ⊆ Icc (lo q) (hi q) := fun q =>
    Icc_subset_Icc (hD.sub q).1.le (hD.sub q).2.le
  obtain ⟨hτ₀, hp₀⟩ := hD.middle 0
  obtain ⟨hτ₁, hp₁⟩ := hD.middle 1
  rw [boxPoint_stand hQ t (by decide) (hsub 0 hx), boxPoint_stand hQ t (by decide) (hsub 1 hy),
    Prod.mk.injEq]
  constructor
  · rintro ⟨e₁, e₂⟩
    have hx1 := abs_lt.1 (hD.abs_pos_lt hχ h₀ hQ hδη hδ1 ht (by decide) hx)
    have hG0 : middleGap d (pos 0 x) = 0 := by simpa [← e₁] using e₂
    rw [(middleGap_facts d).1 _ (abs_le.2 ⟨by linarith, by linarith⟩)] at hG0
    have hx0 : pos 0 x = 0 := (mul_eq_zero.1 (show pos 0 x * (pos 0 x ^ 2 - 3) = 0 by
      linear_combination hG0)).resolve_right fun h3 => by nlinarith
    exact ⟨h.injOn_pos 0 (hsub 0 hx) (hsub 0 (Ioo_subset_Icc_self hτ₀))
        (hx0.trans (hp₀ (by decide)).symm),
      h.injOn_pos 1 (hsub 1 hy) (hsub 1 (Ioo_subset_Icc_self hτ₁))
        ((e₁.symm.trans hx0).trans (hp₁ (by decide)).symm)⟩
  · rintro ⟨rfl, rfl⟩
    rw [hp₀ (by decide), hp₁ (by decide), standGraph_zero, standGraph_zero]
    exact ⟨rfl, rfl⟩

include hone

/-- The moving run meets each standing one once, at the abscissa of the time. -/
private theorem exists_crossing {t : ℝ} (ht : |t| ≤ δ) {q : Fin 3} (hq : q ≠ 2) :
    ∃ a b, a ∈ Ioo (lo' q) (hi' q) ∧ b ∈ Ioo (lo' 2) (hi' 2) ∧ pos q a = t ∧
      pos 2 b = standGraph β d q t ∧ ∀ x ∈ Icc (lo' q) (hi' q), ∀ y ∈ Icc (lo' 2) (hi' 2),
        (crossCoord T o (Q (middlePose t) (I q) x) = crossCoord T o (Q (middlePose t) (I 2) y) ↔
          x = a ∧ y = b) := by
  have ht1 : |t| ≤ 1 := ht.trans hδ1
  have hsub : ∀ q, Icc (lo' q) (hi' q) ⊆ Icc (lo q) (hi q) := fun q =>
    Icc_subset_Icc (hD.sub q).1.le (hD.sub q).2.le
  obtain ⟨a, ha, hpa⟩ := h.exists_pos_eq hq ht1
  obtain ⟨b, hb, hpb⟩ := h.exists_pos_two_eq (h.abs_standGraph_le q ht1)
  have hsat : saturate t = t := saturate_of_abs_le (by linarith)
  have hE := h.middleGraph_eq_zero (h.abs_standGraph_le q ht1)
  have hxa := boxPoint_stand hQ t hq (Ioo_subset_Icc_self ha)
  have hyb := boxPoint_moving hQ t hb
  rw [hpa] at hxa
  rw [hpb, hE, hone t ht q, hsat, zero_add, mul_one] at hyb
  have hp : o + T.symm (t, standGraph β d q t) ∈ ball c r := by
    have hnear : |standGraph β d q t - β 0| ≤ η := by
      rw [← Real.dist_eq]
      refine (le_of_lt (not_le.1 fun hle => ?_)).trans hχ
      exact one_ne_zero ((hone t ht q).symm.trans (χ.zero_of_le_dist hle))
    have := hD.reach t _ (ht.trans hδη) hnear
    rwa [hE, zero_add] at this
  refine ⟨a, b, (hD.window_moved hχ h₀ hQ hδη hδ1 ht q (Ioo_subset_Icc_self ha)).2.1
    (mem_ball.1 (by rw [vertProj_eq T o, hxa]; exact hp)),
    (hD.window_moved hχ h₀ hQ hδη hδ1 ht 2 hb).2.1
    (mem_ball.1 (by rw [vertProj_eq T o, hyb]; exact hp)), hpa, hpb, fun x hx y hy => ?_⟩
  rw [boxPoint_stand hQ t hq (hsub q hx), boxPoint_moving hQ t (hsub 2 hy), Prod.mk.injEq]
  constructor
  · rintro ⟨e₁, e₂⟩
    have hx1 := (hD.abs_pos_lt hχ h₀ hQ hδη hδ1 ht hq hx).le
    rw [← e₂, h.middleGraph_eq_zero (h.abs_standGraph_le q hx1), zero_add, hsat] at e₁
    have hxδ : |pos q x| ≤ δ := by
      rw [e₁, abs_mul, abs_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_right (abs_nonneg _) χ.le_one).trans ht
    rw [hone _ hxδ q, mul_one] at e₁
    exact ⟨h.injOn_pos q (hsub q hx) (Ioo_subset_Icc_self ha) (e₁.trans hpa.symm),
      h.injOn_pos 2 (hsub 2 hy) hb (by rw [← e₂, e₁, hpb])⟩
  · rintro ⟨rfl, rfl⟩
    rw [hpa, hpb, hE, hone t ht q, hsat, zero_add, mul_one]
    exact ⟨rfl, rfl⟩

omit hone hχ h₀ hδη hδ1 h in
/-- At the middle the upper run crosses the lower one positively. -/
private theorem middle_positive {t : ℝ} :
    0 < planeDet (vertProj (deriv (Q (middlePose t) (I 0)) (τ 0)))
      (vertProj (deriv (Q (middlePose t) (I 1)) (τ 1))) := by
  have hin : ∀ q, τ q ∈ Ioo (lo q) (hi q) := fun q =>
    ⟨(hD.sub q).1.trans (hD.middle q).1.1, (hD.middle q).1.2.trans (hD.sub q).2⟩
  have hI := fun q => Ioo_subset_Icc_self (hin q)
  refine (hQ.box.orient _ _).2 ?_
  rw [hQ.box.deriv_upper (hin 0), hQ.box.deriv_lower (hin 1),
    hQ.abscissa _ 0 (by decide) _ (hI 0), hQ.abscissa _ 1 (by decide) _ (hI 1),
    (hD.middle 0).2 (by decide), (hD.middle 1).2 (by decide)]
  have hG₀ : deriv (bentGap d φ (middlePose t).1) 0 = -3 := by
    rw [bentGap_middle, (middleGap_facts d).2]
  rw [hG₀]
  nlinarith [mul_pos (hQ.box.forward (middlePose t) 0 (by decide) _ (hI 0))
    (hQ.box.forward (middlePose t) 1 (by decide) _ (hI 1))]

omit hχ h₀ hδη in
/-- A standing run crosses the moving one positively, the one on top first. -/
private theorem crossing_positive {t : ℝ} (ht : |t| ≤ δ) {q : Fin 3} (hq : q ≠ 2) {a b : ℝ}
    (ha : a ∈ Ioo (lo' q) (hi' q)) (hb : b ∈ Ioo (lo' 2) (hi' 2))
    (hpb : pos 2 b = standGraph β d q t) :
    (s = 1 → 0 < planeDet (vertProj (deriv (Q (middlePose t) (I 2)) b))
      (vertProj (deriv (Q (middlePose t) (I q)) a))) ∧
    (s = -1 → 0 < planeDet (vertProj (deriv (Q (middlePose t) (I q)) a))
      (vertProj (deriv (Q (middlePose t) (I 2)) b))) := by
  have hb' : b ∈ Ioo (lo 2) (hi 2) := ⟨(hD.sub 2).1.trans hb.1, hb.2.trans (hD.sub 2).2⟩
  have ha' : a ∈ Icc (lo q) (hi q) :=
    ⟨((hD.sub q).1.trans ha.1).le, (ha.2.trans (hD.sub q).2).le⟩
  have hflat : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ z, f z ≤ 1) → f (pos 2 b) = 1 →
      HasDerivAt f 0 (pos 2 b) := fun {f} hf hle h1 => by
    have hmax : IsLocalMax f (pos 2 b) := .of_forall fun z => h1 ▸ hle z
    exact hmax.deriv_eq_zero ▸ (hf.differentiable (by simp) _).hasDerivAt
  have hψ := hflat h.smooth_band (fun z => (h.band_mem z).2)
    (h.band_one _ (hpb ▸ h.abs_standGraph_le q (ht.trans hδ1)))
  have hχ₁ := hflat χ.contDiff (fun z => χ.le_one) (hpb ▸ hone t ht q)
  have hE' : deriv (movingGraph ψ₀ χ (middlePose t).2) (pos 2 b) = 0 := by
    rw [show movingGraph ψ₀ χ (middlePose t).2 = fun y =>
      5 / 2 + saturate (-5 / 2) * ψ₀ y + saturate t * χ y from rfl]
    exact ((((hψ.const_mul (saturate (-5 / 2))).const_add (5 / 2)).add
      (hχ₁.const_mul (saturate t))).congr_deriv (by ring : _ = (0 : ℝ))).deriv
  have hup := hQ.box.deriv_third (v := middlePose t) hb'
  rw [hQ.ordinate _ b (Ioo_subset_Icc_self hb'), hE', zero_mul] at hup
  have hf := hQ.box.forward (middlePose t) q hq a ha'
  have hm := hQ.box.moving (middlePose t) b (Ioo_subset_Icc_self hb')
  refine ⟨fun hs => ?_, fun hs => ?_⟩ <;>
    · refine (hQ.box.orient _ _).2 ?_
      subst hs
      rw [hup]
      nlinarith

omit hone hχ h₀ hQ hδη hδ1 in
/-- The abscissae of the crossings of the moving run pass the middle. -/
private theorem stand_order {q : Fin 3} (hq : q ≠ 2) {t t' a a' : ℝ}
    (htt : t < 0 ∧ 0 < t' ∨ 0 < t ∧ t' < 0) (ha : a ∈ Ioo (lo' q) (hi' q))
    (ha' : a' ∈ Ioo (lo' q) (hi' q)) (hpa : pos q a = t) (hpa' : pos q a' = t') :
    a < τ q ∧ τ q < a' ∨ τ q < a ∧ a' < τ q := by
  have hm : ∀ x ∈ Ioo (lo' q) (hi' q), x ∈ Icc (lo q) (hi q) := fun x hx =>
    ⟨((hD.sub q).1.trans hx.1).le, (hx.2.trans (hD.sub q).2).le⟩
  have hmo := h.strictMonoOn_pos hq
  have hτ := hm _ (hD.middle q).1
  rw [← hmo.lt_iff_lt (hm a ha) hτ, ← hmo.lt_iff_lt hτ (hm a' ha'),
    ← hmo.lt_iff_lt hτ (hm a ha), ← hmo.lt_iff_lt (hm a' ha') hτ, hpa, hpa', (hD.middle q).2 hq]
  exact htt

omit hone hχ h₀ hQ hδη hδ1 in
/-- Along the moving run the two crossings change their order. -/
private theorem moving_order {t t' b₀ b₁ b₀' b₁' : ℝ}
    (htt : t < 0 ∧ 0 < t' ∨ 0 < t ∧ t' < 0) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (hb : b₀ ∈ Ioo (lo' 2) (hi' 2) ∧ b₁ ∈ Ioo (lo' 2) (hi' 2) ∧ b₀' ∈ Ioo (lo' 2) (hi' 2) ∧
      b₁' ∈ Ioo (lo' 2) (hi' 2))
    (hp : pos 2 b₀ = standGraph β d 0 t ∧ pos 2 b₁ = standGraph β d 1 t ∧
      pos 2 b₀' = standGraph β d 0 t' ∧ pos 2 b₁' = standGraph β d 1 t') :
    b₀ < b₁ ∧ b₁' < b₀' ∨ b₁ < b₀ ∧ b₀' < b₁' := by
  obtain ⟨hb₀, hb₁, hb₀', hb₁'⟩ := hb
  obtain ⟨p₀, p₁, p₀', p₁'⟩ := hp
  have hm : ∀ x ∈ Ioo (lo' 2) (hi' 2), x ∈ Icc (lo 2) (hi 2) := fun x hx =>
    ⟨((hD.sub 2).1.trans hx.1).le, (hx.2.trans (hD.sub 2).2).le⟩
  have ha := h.strictAntiOn_pos
  rw [← ha.lt_iff_gt (hm _ hb₁) (hm _ hb₀), ← ha.lt_iff_gt (hm _ hb₀') (hm _ hb₁'),
    ← ha.lt_iff_gt (hm _ hb₀) (hm _ hb₁), ← ha.lt_iff_gt (hm _ hb₁') (hm _ hb₀'), p₀, p₁, p₀', p₁']
  have hG : ∀ x : ℝ, |x| ≤ 1 → standGraph β d 0 x = standGraph β d 1 x + x * (x ^ 2 - 3) ∧
      x ^ 2 - 3 < 0 := fun x hx => by
    have hx' := abs_le.1 hx
    refine ⟨?_, by nlinarith⟩
    simp [(middleGap_facts d).1 x (abs_le.2 ⟨by linarith, by linarith⟩)]
    ring
  obtain ⟨e, nt⟩ := hG t ht
  obtain ⟨e', nt'⟩ := hG t' ht'
  rw [e, e']
  rcases htt with ⟨hn, hp⟩ | ⟨hp, hn⟩ <;> rcases h.side with rfl | rfl
  · exact Or.inl ⟨by nlinarith [mul_pos_of_neg_of_neg hn nt],
      by nlinarith [mul_neg_of_pos_of_neg hp nt']⟩
  · exact Or.inr ⟨by nlinarith [mul_pos_of_neg_of_neg hn nt],
      by nlinarith [mul_neg_of_pos_of_neg hp nt']⟩
  · exact Or.inr ⟨by nlinarith [mul_neg_of_pos_of_neg hp nt],
      by nlinarith [mul_pos_of_neg_of_neg hn nt']⟩
  · exact Or.inl ⟨by nlinarith [mul_neg_of_pos_of_neg hp nt],
      by nlinarith [mul_pos_of_neg_of_neg hn nt']⟩

/-- The subruns are the arcs of a third move between two times of different signs. -/
private theorem moveArcs {t₀ t₁ : ℝ} (a₀ : |t₀| ≤ δ) (a₁ : |t₁| ≤ δ)
    (htt : t₀ < 0 ∧ 0 < t₁ ∨ 0 < t₀ ∧ t₁ < 0) {P : Fin 2 → PlaneDiagram n}
    (hP₀ : (P 0).IsProjectionOf (Q (middlePose t₀)))
    (hP₁ : (P 1).IsProjectionOf (Q (middlePose t₁))) :
    IsMoveArcs P c r I lo' hi' ∧ ((∀ z ∈ arcCrossings (P 0) I lo' hi', z.1.1 ≠ 2) ∨
      ∀ z ∈ arcCrossings (P 0) I lo' hi', z.2.1 ≠ 2) := by
  set ts : Fin 2 → ℝ := ![t₀, t₁]
  have hts : ∀ e, |ts e| ≤ δ := Fin.forall_fin_two.2 ⟨a₀, a₁⟩
  have hP : ∀ e, (P e).IsProjectionOf (Q (middlePose (ts e))) :=
    Fin.forall_fin_two.2 ⟨hP₀, hP₁⟩
  have heq : ∀ e {j l u w}, P e j u = P e l w ↔ crossCoord T o (Q (middlePose (ts e)) j u) =
      crossCoord T o (Q (middlePose (ts e)) l w) := fun e {j l u w} => by
    rw [(hP e).1, (hP e).1, boxPoint_eq_iff]
  have hclosed : ∀ e j u, P e j u ∈ closedBall c r ↔ OnArcs I lo' hi' j u := fun e j u => by
    rw [(hP e).1]; exact (hD.meets hχ h₀ hQ hδη hδ1 (hts e) j u).1
  have hball : ∀ e j u, P e j u ∈ ball c r ↔ InArcs I lo' hi' j u := fun e j u => by
    rw [(hP e).1]; exact (hD.meets hχ h₀ hQ hδη hδ1 (hts e) j u).2
  have hsub : ∀ q, Icc (lo' q) (hi' q) ⊆ Icc (lo q) (hi q) := fun q =>
    Icc_subset_Icc (hD.sub q).1.le (hD.sub q).2.le
  have hinj : ∀ e q, InjOn (fun u => P e (I q) u) (Icc (lo' q) (hi' q)) := fun e q x hx y hy he =>
    hQ.box.injOn_box _ q (hsub q hx) (hsub q hy) ((heq e).1 he)
  have hdisj : ∀ q q' j u, OnArc (I q) (lo' q) (hi' q) j u →
      OnArc (I q') (lo' q') (hi' q') j u → q = q' := fun q q' j u ⟨e, k, hk⟩ ⟨e', k', hk'⟩ =>
    hQ.box.disjoint q q' j u ⟨e, k, hsub q hk⟩ ⟨e', k', hsub q' hk'⟩
  have hoff : ∀ j u, ¬ InArcs I lo' hi' j u →
      Q (middlePose (ts 0)) j u = Q (middlePose (ts 1)) j u := fun j u hu =>
    hD.rest hχ h₀ hQ hδη hδ1 (hts 0) (hts 1) j u fun hb =>
      hu ((hball 0 j u).1 (by rwa [(hP 0).1]))
  have hτ := fun q => (hD.middle q).1
  have hlt' : ∀ q, lo' q < hi' q := fun q => (hτ q).1.trans (hτ q).2
  have hshort : ∀ q, hi' q < lo' q + 2 * Real.pi := fun q => by
    linarith [(hD.sub q).1, (hD.sub q).2, h₀.box.short q]
  have hIcc : ∀ {q x}, x ∈ Ioo (lo' q) (hi' q) → x ∈ Icc (lo' q) (hi' q) := fun hx =>
    Ioo_subset_Icc_self hx
  have hd : ∀ p u, deriv (P 0 (I p)) u = vertProj (deriv (Q (middlePose t₀) (I p)) u) :=
    fun p u => by
      rw [funext (hP₀.1 (I p)),
        Diagram.deriv_vertProj_comp (((Q _).contDiff _).differentiable (by simp) u)]
  choose a0 b0 ha0 hb0 hpa0 hpb0 hiff0 using fun e =>
    hD.exists_crossing hχ h₀ hQ hδη hδ1 h hone (hts e) (q := 0) (by decide)
  choose a1 b1 ha1 hb1 hpa1 hpb1 hiff1 using fun e =>
    hD.exists_crossing hχ h₀ hQ hδη hδ1 h hone (hts e) (q := 1) (by decide)
  have hmid : ∀ e, ∀ x ∈ Icc (lo' 0) (hi' 0), ∀ y ∈ Icc (lo' 1) (hi' 1),
      P e (I 0) x = P e (I 1) y ↔ x = τ 0 ∧ y = τ 1 := fun e x hx y hy =>
    (heq e).trans (hD.middle_iff hχ h₀ hQ hδη hδ1 h (hts e) hx hy)
  have hp01 := hD.middle_positive hQ (t := t₀)
  have hp02 := hD.crossing_positive hQ hδ1 h hone a₀ (q := 0) (by decide) (ha0 0)
    (hb0 0) (hpb0 0)
  have hp12 := hD.crossing_positive hQ hδ1 h hone a₀ (q := 1) (by decide) (ha1 0)
    (hb1 0) (hpb1 0)
  have hordm := hD.moving_order h htt (a₀.trans hδ1) (a₁.trans hδ1)
    ⟨hb0 0, hb1 0, hb0 1, hb1 1⟩ ⟨hpb0 0, hpb1 0, hpb0 1, hpb1 1⟩
  have hord0 := hD.stand_order h (q := 0) (by decide) htt (ha0 0) (ha0 1)
    (hpa0 0) (hpa0 1)
  have hord1 := hD.stand_order h (q := 1) (by decide) htt (ha1 0) (ha1 1)
    (hpa1 0) (hpa1 1)
  have hlow : ∀ e, ∀ x ∈ Icc (lo' 0) (hi' 0), ∀ y ∈ Icc (lo' 1) (hi' 1),
      Q (middlePose (ts e)) (I 1) y 2 < Q (middlePose (ts e)) (I 0) x 2 := fun e x hx y hy =>
    hQ.box.height _ x (hsub 0 hx) y (hsub 1 hy)
  have hside : ∀ e q, q ≠ 2 → ∀ x ∈ Icc (lo' q) (hi' q), ∀ y ∈ Icc (lo' 2) (hi' 2),
      0 < s * (Q (middlePose (ts e)) (I 2) y 2 - Q (middlePose (ts e)) (I q) x 2) :=
    fun e q hq x hx y hy => hQ.box.height_moving _ q hq x (hsub q hx) y (hsub 2 hy)
  rcases h.side with rfl | rfl
  · obtain ⟨hmove, hz⟩ := isMoveArcs_of_triple hP hD.radius hlt' hshort hdisj hclosed hball hoff
      hinj (T := 2) (M := 0) (B := 1) ⟨by decide, by decide, by decide⟩
      (X := fun e => ![(b0 e, a0 e), (b1 e, a1 e), (τ 0, τ 1)])
      (fun e k => by
        fin_cases k <;> intro x hx y hy
        · exact ⟨((heq e).trans (eq_comm.trans (hiff0 e y hy x hx))).trans And.comm,
            by simpa using hside e 0 (by decide) y hy x hx⟩
        · exact ⟨((heq e).trans (eq_comm.trans (hiff1 e y hy x hx))).trans And.comm,
            by simpa using hside e 1 (by decide) y hy x hx⟩
        · exact ⟨hmid e x hx y hy, hlow e x hx y hy⟩)
      (fun e k => by
        fin_cases k
        exacts [⟨hb0 e, hIcc (ha0 e)⟩, ⟨hb1 e, hIcc (ha1 e)⟩, ⟨hτ 0, hIcc (hτ 1)⟩])
      (fun k => by
        fin_cases k <;> rw [hd, hd]
        exacts [hp02.1 rfl, hp12.1 rfl, hp01])
      hordm hord0 hord1
    exact ⟨hmove, Or.inr fun z hz' => (hz z hz').2⟩
  · obtain ⟨hmove, hz⟩ := isMoveArcs_of_triple hP hD.radius hlt' hshort hdisj hclosed hball hoff
      hinj (T := 0) (M := 1) (B := 2) ⟨by decide, by decide, by decide⟩
      (X := fun e => ![(τ 0, τ 1), (a0 e, b0 e), (a1 e, b1 e)])
      (fun e k => by
        fin_cases k <;> intro x hx y hy
        · exact ⟨hmid e x hx y hy, hlow e x hx y hy⟩
        · exact ⟨(heq e).trans (hiff0 e x hx y hy), by simpa using hside e 0 (by decide) x hx y hy⟩
        · exact ⟨(heq e).trans (hiff1 e x hx y hy), by simpa using hside e 1 (by decide) x hx y hy⟩)
      (fun e k => by
        fin_cases k
        exacts [⟨hτ 0, hIcc (hτ 1)⟩, ⟨ha0 e, hIcc (hb0 e)⟩, ⟨ha1 e, hIcc (hb1 e)⟩])
      (fun k => by
        fin_cases k <;> rw [hd, hd]
        exacts [hp01, hp02.2 rfl, hp12.2 rfl])
      hord0.symm hord1.symm hordm
    exact ⟨hmove, Or.inl fun z hz' => (hz z hz').1⟩

end IsMiddleDisc

namespace IsBendFrame

variable (h : IsBendFrame I lo hi pos β d ψ₀ Y s)
  (h₀ : IsBentFamily Q₀ I lo hi pos ctr R T o β d ψ₀ φ₀ χ₀ s)

include h h₀

/-- **The third move over the middle crossing**: for all small bumps and shifts the positions on
the two sides differ only in a small disc and there by a positive triangle, in which the moving
arc is the top or the bottom one. -/
theorem exists_third :
    ∃ η > 0, ∀ χ : ContDiffBump (β 0), χ.rOut ≤ η → ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      ∀ {φ : ℝ → ℝ} {Q : (Fin 5 → ℝ) × ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n},
      IsBentFamily Q I lo hi pos ctr R T o β d ψ₀ φ χ s →
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ closedBall c r ⊆ ball ctr R ∧
        (∀ z ∈ closedBall c r, |(T (z - o)).1| < 1) ∧
        ∀ t₀ t₁, (t₀ = δ ∧ t₁ = -δ) ∨ (t₀ = -δ ∧ t₁ = δ) →
          let v : ℝ → (Fin 5 → ℝ) × ℝ × ℝ := fun t => (![1, 0, 0, 0, 0], -5 / 2, t)
          (∀ t ∈ uIcc t₀ t₁, ∀ l θ, (vertProj (Q (v t) l θ) ∉ closedBall c r ∨
              vertProj (Q (v t₀) l θ) ∉ closedBall c r) → Q (v t) l θ = Q (v t₀) l θ) ∧
          ∀ P : Fin 2 → PlaneDiagram n, (P 0).IsProjectionOf (Q (v t₀)) →
            (P 1).IsProjectionOf (Q (v t₁)) →
            ∃ lo' hi', IsMoveArcs P c r I lo' hi' ∧
              (∀ q, q ≠ 2 → ∀ θ ∈ Icc (lo q) (hi q), pos q θ = 0 →
                θ ∈ Ioo (lo' q) (hi' q)) ∧
              ((∀ z ∈ arcCrossings (P 0) I lo' hi', z.1.1 ≠ 2) ∨
                ∀ z ∈ arcCrossings (P 0) I lo' hi', z.2.1 ≠ 2) := by
  obtain ⟨c, r, η, τ, lo', hi', hD⟩ := exists_isMiddleDisc h h₀
  refine ⟨η, hD.reach_pos, fun χ hχ => ?_⟩
  have hgc : ∀ q, Continuous (standGraph β d q) := fun q => by
    have hG : Continuous (middleGap d) := (h₀.box.smooth_gap (middlePose 0)).continuous.congr
      fun x => congrFun (bentGap_middle d φ₀) x
    fin_cases q
    exacts [h.smooth_base.continuous.add hG, h.smooth_base.continuous, h.smooth_base.continuous]
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.1
    (Filter.eventually_all.2 fun q : Fin 3 =>
      (((hgc q).sub (continuous_const (y := β 0))).abs.tendsto' 0 0
      (by show |standGraph β d q 0 - β 0| = 0
          rw [standGraph_zero, sub_self, abs_zero])).eventually_lt_const χ.rIn_pos)
  refine ⟨min η (min 1 ε), lt_min hD.reach_pos (lt_min one_pos hε), ?_⟩
  intro δ hδ φ Q hQ
  have hδη : δ ≤ η := hδ.2.le.trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := hδ.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hone : ∀ t, |t| ≤ δ → ∀ q, χ (standGraph β d q t) = 1 := fun t ht q =>
    χ.one_of_mem_closedBall (mem_closedBall.2 (by
      rw [Real.dist_eq]
      refine (hnear ?_ q).le
      rw [Real.dist_eq, sub_zero]
      exact ht.trans_lt (hδ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))))
  refine ⟨c, r, hD.radius, fun z hz => (hD.inner hz).1, fun z hz => (hD.inner hz).2,
    fun t₀ t₁ ht => ?_⟩
  obtain ⟨a₀, a₁, hts, htt⟩ : |t₀| ≤ δ ∧ |t₁| ≤ δ ∧ uIcc t₀ t₁ ⊆ Icc (-δ) δ ∧
      (t₀ < 0 ∧ 0 < t₁ ∨ 0 < t₀ ∧ t₁ < 0) := by
    have := hδ.1
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(abs_of_pos this).le, by rw [abs_neg, abs_of_pos this],
        by rw [uIcc_of_ge (by linarith)], Or.inr ⟨this, by linarith⟩⟩
    · exact ⟨by rw [abs_neg, abs_of_pos this], (abs_of_pos this).le,
        by rw [uIcc_of_le (by linarith)], Or.inl ⟨by linarith, this⟩⟩
  refine ⟨fun t ht l θ hout => ?_, fun P hP₀ hP₁ => ?_⟩
  · have htδ := abs_le.2 (hts ht)
    rcases hout with hout | hout
    exacts [hD.rest hχ h₀ hQ hδη hδ1 htδ a₀ l θ fun hb => hout (ball_subset_closedBall hb),
      (hD.rest hχ h₀ hQ hδη hδ1 a₀ htδ l θ fun hb => hout (ball_subset_closedBall hb)).symm]
  obtain ⟨hmove, hlast⟩ := hD.moveArcs hχ h₀ hQ hδη hδ1 h hone a₀ a₁ htt hP₀ hP₁
  exact ⟨lo', hi', hmove, fun q hq θ hθ he => h.injOn_pos q hθ
    (Icc_subset_Icc (hD.sub q).1.le (hD.sub q).2.le (Ioo_subset_Icc_self (hD.middle q).1))
      (he.trans ((hD.middle q).2 hq).symm) ▸ (hD.middle q).1, hlast⟩

end IsBendFrame

end FloerLinks.Sweep

end
