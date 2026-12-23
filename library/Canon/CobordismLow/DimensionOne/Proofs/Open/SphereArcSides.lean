import Canon.CobordismLow.DimensionOne.Proofs.Open.SphereArc

/-!
# The sides of the arc of a list

An arc of a list passes each centre at the crossings of that level only, in the direction of their
signs.  So at each value of its parameter it is on the same side of each centre over all boundary
points.

## Main results

* `CobordismLow.DimensionOne.SphereArc.same_side`: the sides do not depend on the boundary point.
-/

open CategoryTheory Simplicial Set Filter Topology Canon.Bordism
open scoped ContDiff

namespace CobordismLow.DimensionOne

variable {d : Index} {l : ℕ} {D D' : IntervalData (BoundaryPoints (l + 1)) (d.2.unop 0).len}
  {σw σs : (∂Δ[l + 1] : SSet.{0}) ⟶ openBord.obj d}
  {τ : (Δ[l + 1] : SSet.{0}) ⟶ nerve (Lists.Family d.1 (d.2.unop 0).len)} {N : ℕ} {β : Fin d.1}
  {c : List (Lists.Pt (d.2.unop 0).len)}

namespace SphereArc

variable (A : SphereArc D' σw σs τ N β c)

/-- The time of an arc changes by the time of its velocity. -/
theorem hasDerivAt_time (v : ℝ) (s : BoundaryPoints (l + 1)) :
    HasDerivAt (fun u ↦ (A.curve (u, s)).2 0) ((fibreDeriv A.curve (v, s) 1).2 0) v :=
  hasDerivAt_pi.1 ((A.smooth.hasFDerivAt (q := (v, s)) (mem_univ _)).hasDerivAt).snd 0

variable (H : IsSphereShrinking σw σs D D') (w : σs ≫ toListBord.app d = ∂Δ[l + 1].ι ≫ τ)
  (hc : c ∈ ((simplexFunctor τ).obj 0).lists β)

include H

/-- At a knot the time of an arc is the centre of the level of its crossing. -/
theorem time_knot (j : Fin c.length) (s : BoundaryPoints (l + 1)) :
    (A.curve ((j : ℝ) + 1, s)).2 0 = D'.centre c[j].1.1 s := by
  obtain ⟨f, t, rfl⟩ := exists_facePoint_eq s
  exact (congrArg (fun e ↦ e.2 0) (A.knot j f t)).trans (H.time_carriedPos f t _)

include w hc

/-- At a knot the time of an arc changes in the direction of the sign of its crossing. -/
theorem deriv_knot (j : Fin c.length) (s : BoundaryPoints (l + 1)) :
    (0 < (fibreDeriv A.curve ((j : ℝ) + 1, s) 1).2 0 ↔ c[j].1.2 = true) ∧
      (fibreDeriv A.curve ((j : ℝ) + 1, s) 1).2 0 ≠ 0 := by
  obtain ⟨f, t, rfl⟩ := exists_facePoint_eq s
  have hj : ((j : ℝ) + 1) ∈ Icc (0 : ℝ) (c.length + 1) := by
    have : ((j : ℕ) : ℝ) < c.length := Nat.cast_lt.2 j.2
    constructor <;> linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (j : ℕ))]
  have hp : IsCrossing (k := fun i ↦ (d.2.unop i).len) (sphereFace σs f).family
      (sphereFace σs f).str
      t (spherePt σs τ f t c[j]) :=
    isCrossing_spherePt w f t (Lists.Family.mem_points hc (List.getElem_mem j.2))
  have hs := hp.mem.1
  have hw := ((H.shrinking f).mem_total_iff.1 hs).1
  have hne := timeComp_ne_zero (sphereFace σs f).str ⟨_, hs⟩
    (surjectsOntoTimes_of_mem_crossings _ _ hp.mem)
  have hsign := hp.2
  set r := A.speed ((j : ℝ) + 1, facePoint f t) with hrdef
  have hr : 0 < r := A.speed_pos _
  have e : ((sphereFace σs f).str.vec ⟨_, hs⟩ 0).2 0 =
      r * (fibreDeriv A.curve ((j : ℝ) + 1, facePoint f t) 1).2 0 := by
    have hv := A.vec _ hj f t
    rw [A.knot j f t] at hv
    have h₂ := congrArg (fun z : Canon.Bordism.Ambient 1 ↦ z.2 0) hv
    refine Eq.trans ?_ h₂.symm
    refine Eq.trans ?_ (congrArg (fun z : Canon.Bordism.Ambient 1 ↦ z.2 0)
      (framingVec_of_mem (sphereFace σw f).str (p := (carriedPos σs τ f t c[j], t)) hw)).symm
    exact congrArg (fun z ↦ (z 0).2 0) ((H.shrinking f).vec_eq _ hw hs)
  have hmark : (spherePt σs τ f t c[j]).1.2 = c[j].1.2 :=
    congrArg Prod.snd (spherePt_mark f t c[j])
  refine ⟨?_, fun h0 ↦ hne (by rw [e, h0, mul_zero])⟩
  rw [← hmark, hsign]
  refine Iff.trans ?_ decide_eq_true_iff.symm
  exact (mul_pos_iff_of_pos_left hr).symm.trans (iff_of_eq (congrArg (0 < ·) e.symm))

/-- At a knot the times of an arc over two boundary points change in one direction. -/
theorem deriv_knot_mul_pos (j : Fin c.length) (s s₀ : BoundaryPoints (l + 1)) :
    0 < (fibreDeriv A.curve ((j : ℝ) + 1, s) 1).2 0 *
      (fibreDeriv A.curve ((j : ℝ) + 1, s₀) 1).2 0 := by
  obtain ⟨h₁, h₁'⟩ := A.deriv_knot H w hc j s
  obtain ⟨h₀, h₀'⟩ := A.deriv_knot H w hc j s₀
  rcases h₁'.lt_or_gt with h | h
  · exact mul_pos_of_neg_of_neg h (h₀'.lt_or_gt.resolve_right fun h' ↦
      h.not_gt (h₁.2 (h₀.1 h')))
  · exact mul_pos h (h₀.2 (h₁.1 h))

/-- An arc is on the same side of each centre over all boundary points, and passes it in one
direction. -/
theorem same_side {v : ℝ} (hv : v ∈ Icc (0 : ℝ) (c.length + 1))
    (s s₀ : BoundaryPoints (l + 1)) (j' : Fin ((d.2.unop 0).len + 1)) :
    ((A.curve (v, s)).2 0 < D'.centre j' s ↔ (A.curve (v, s₀)).2 0 < D'.centre j' s₀) ∧
      ((A.curve (v, s)).2 0 = D'.centre j' s ↔ (A.curve (v, s₀)).2 0 = D'.centre j' s₀) ∧
      ((A.curve (v, s)).2 0 = D'.centre j' s →
        0 < (fibreDeriv A.curve (v, s) 1).2 0 * (fibreDeriv A.curve (v, s₀) 1).2 0) := by
  have hlen : 0 < c.length := length_pos_of_mem_lists w hc
  set g : BoundaryPoints (l + 1) → Fin ((d.2.unop 0).len + 1) → ℝ → ℝ := fun s j' u ↦
    (A.curve (u, s)).2 0 - D'.centre j' s
  have hd : ∀ s j' u, HasDerivAt (g s j') ((fibreDeriv A.curve (u, s) 1).2 0) u := fun s j' u ↦
    (A.hasDerivAt_time u s).sub_const _
  have hg : ∀ s j', Continuous (g s j') := fun s j' ↦
    continuous_iff_continuousAt.2 fun u ↦ (hd s j' u).continuousAt
  have hknot : ∀ (j : Fin c.length) s, g s c[j].1.1 ((j : ℝ) + 1) = 0 := fun j s ↦
    sub_eq_zero.2 (A.time_knot H j s)
  have hzero : ∀ s j' u, u ∈ Icc (0 : ℝ) (c.length + 1) → g s j' u = 0 →
      ∃ j : Fin c.length, u = (j : ℝ) + 1 ∧ c[j].1.1 = j' := fun s j' u hu h ↦
    A.centre u hu s j' (sub_eq_zero.1 h)
  -- at the start the arc is outside all centres on one side
  have hstart : ∀ j', 0 < g s j' 0 * g s₀ j' 0 := by
    have h₁ : 0 < g s c[(⟨0, hlen⟩ : Fin c.length)].1.1 0 *
        g s₀ c[(⟨0, hlen⟩ : Fin c.length)].1.1 0 := by
      refine mul_pos_of_forall_ne_zero (hg s _) (hg s₀ _) (w :=
          ((⟨0, hlen⟩ : Fin c.length) : ℝ) + 1)
        (fun z hz hz1 ↦ ?_) (by simp) (hd s _ _) (hd s₀ _ _)
        (Or.inr ⟨hknot _ s, hknot _ s₀, A.deriv_knot_mul_pos H w hc _ s s₀⟩)
      simp only [Nat.cast_zero, zero_add] at hz hz1
      rw [uIcc_of_le zero_le_one] at hz
      have hzI : z ∈ Icc (0 : ℝ) (c.length + 1) :=
        ⟨hz.1, hz.2.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
      constructor <;> intro h <;> obtain ⟨j, rfl, -⟩ := hzero _ _ z hzI h <;>
        exact hz1 (le_antisymm hz.2 (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    intro j'
    have hside : ∀ s, (∀ j', g s j' 0 < 0) ∨ ∀ j', 0 < g s j' 0 := fun s ↦ by
      have hr := D'.radius_pos s
      rcases not_and_or.1 (A.start_notMem s) with h | h <;> rw [not_le] at h
      · exact Or.inl fun j' ↦ sub_neg.2 (by linarith [D'.monotone_centre s (Fin.zero_le j')])
      · exact Or.inr fun j' ↦ sub_pos.2 (by linarith [D'.monotone_centre s (Fin.le_last j')])
    rcases hside s with h | h <;> rcases hside s₀ with h' | h'
    · exact mul_pos_of_neg_of_neg (h j') (h' j')
    · exact absurd h₁ (mul_neg_of_neg_of_pos (h _) (h' _)).not_gt
    · exact absurd h₁ (mul_neg_of_pos_of_neg (h _) (h' _)).not_gt
    · exact mul_pos (h j') (h' j')
  by_cases hz : g s j' v = 0 ∨ g s₀ j' v = 0
  · obtain ⟨j, rfl, rfl⟩ : ∃ j : Fin c.length, v = (j : ℝ) + 1 ∧ c[j].1.1 = j' :=
      hz.elim (hzero s j' v hv) (hzero s₀ j' v hv)
    rw [A.time_knot H j s, A.time_knot H j s₀]
    exact ⟨iff_of_false (lt_irrefl _) (lt_irrefl _), iff_of_true rfl rfl,
      fun _ ↦ A.deriv_knot_mul_pos H w hc j s s₀⟩
  rw [not_or] at hz
  suffices h : 0 < g s j' v * g s₀ j' v by
    refine ⟨?_, iff_of_false (fun e ↦ hz.1 (sub_eq_zero.2 e)) fun e ↦ hz.2 (sub_eq_zero.2 e),
      fun e ↦ absurd (sub_eq_zero.2 e) hz.1⟩
    rw [← sub_neg, ← sub_neg (b := D'.centre j' s₀)]
    exact ⟨fun h' ↦ neg_of_mul_pos_right h h'.le, fun h' ↦ neg_of_mul_pos_left h h'.le⟩
  classical
  -- from the nearest zero below
  by_cases hS : ∃ j : Fin c.length, (j : ℝ) + 1 < v ∧ c[j].1.1 = j'
  · obtain ⟨j, hj, hmax⟩ := (Finset.univ.filter fun j : Fin c.length ↦
      (j : ℝ) + 1 < v ∧ c[j].1.1 = j').exists_max_image (fun j ↦ j)
        ⟨hS.choose, by simpa using hS.choose_spec⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmax
    obtain ⟨hjv, hjl⟩ := hj
    refine mul_pos_of_forall_ne_zero (hg s _) (hg s₀ _) (fun z hz' hzw ↦ ?_) hjv.ne' (hd s _ _)
      (hd s₀ _ _) (Or.inr ⟨hjl ▸ hknot j s, hjl ▸ hknot j s₀, A.deriv_knot_mul_pos H w hc j s s₀⟩)
    rw [uIcc_of_ge hjv.le] at hz'
    have hzI : z ∈ Icc (0 : ℝ) (c.length + 1) :=
      ⟨le_trans (by positivity) hz'.1, hz'.2.trans hv.2⟩
    have key : ∀ i : Fin c.length, z = (i : ℝ) + 1 → c[i].1.1 = j' → i = j ∨ z = v :=
      fun i hi hl ↦ by
        rcases hz'.2.lt_or_eq with hlt | heq
        · refine Or.inl (le_antisymm (hmax i ⟨hi ▸ hlt, hl⟩) (Fin.le_def.2 ?_))
          exact_mod_cast (show (j : ℝ) ≤ (i : ℝ) by linarith [hz'.1])
        · exact Or.inr heq
    constructor <;> intro h <;> obtain ⟨i, hi, hl⟩ := hzero _ _ z hzI h <;>
      rcases key i hi hl with rfl | rfl <;>
      first
        | exact hzw hi
        | exact hz.1 h
        | exact hz.2 h
  · rcases hv.1.lt_or_eq with hv0 | rfl
    · refine mul_pos_of_forall_ne_zero (hg s _) (hg s₀ _) (fun z hz' _ ↦ ?_) hv0.ne' (hd s _ _)
        (hd s₀ _ _) (Or.inl (hstart j'))
      rw [uIcc_of_ge hv0.le] at hz'
      rcases hz'.2.lt_or_eq with hlt | rfl
      · have hzI : z ∈ Icc (0 : ℝ) (c.length + 1) := ⟨hz'.1, hlt.le.trans hv.2⟩
        constructor <;> intro h <;> obtain ⟨i, hi, hl⟩ := hzero _ _ z hzI h <;>
          exact hS ⟨i, hi ▸ hlt, hl⟩
      · exact hz
    · exact hstart j'

end SphereArc

end CobordismLow.DimensionOne
