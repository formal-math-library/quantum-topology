/-
The grid of the parallels of a knot diagram.
-/
import Canon.Lemmas.Diagram.ParallelCrossing
import Canon.Lemmas.Diagram.ParallelSeparated
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Diagram.PlaneLift

/-!
# The grid of the parallels of a knot diagram

The parallels of the curve of a knot diagram at small levels form a grid at every double point
and do not meet elsewhere.

## Main results

* `Diagram.PlaneDiagram.exists_finite_isDoubleParam`: modulo the period, a knot diagram has
  finitely many pairs of parameters of double points.
* `Diagram.PlaneDiagram.exists_pos_isDoubleParam_separated`: the parameters of the double points
  of a knot diagram are uniformly separated.
* `Diagram.PlaneDiagram.exists_pos_height_window`: windows of one radius around the parameters of
  all double points in which a height function orders the two branches as at the double point.
* `Diagram.PlaneDiagram.exists_pos_crossing_window`: windows of any small radius around the
  parameters of all double points in which the parallels of the two branches form a grid.
* `Diagram.PlaneDiagram.exists_isParallelGrid`: a knot diagram with a continuous periodic height
  function that separates the two branches at every double point has a parallel grid.
-/

open scoped ContDiff

namespace Diagram

/-- Shifting the two parameters of a double point of a closed curve by multiples of the period
gives the two parameters of a double point. -/
theorem IsDoubleParam.sub_zsmul {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hper : Function.Periodic γ (2 * Real.pi)) {a b : ℝ} (h : IsDoubleParam γ a b) (m n : ℤ) :
    IsDoubleParam γ (a - m • (2 * Real.pi)) (b - n • (2 * Real.pi)) := by
  refine ⟨by rw [hper.sub_zsmul_eq, hper.sub_zsmul_eq]; exact h.1, ?_⟩
  rintro ⟨k, hk⟩
  refine h.2 ⟨k + m - n, ?_⟩
  simp only [zsmul_eq_mul] at hk
  push_cast
  linarith

/-- The tangent vectors of the parallels of a translate of the parameter are the tangent vectors
of the parallels at the translated parameters. -/
theorem deriv_parallel_comp_add_const (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (a s x : ℝ) :
    deriv (parallel (fun y => γ (a + y)) s) x = deriv (parallel γ s) (a + x) := by
  have h : parallel (fun y => γ (a + y)) s = fun x => parallel γ s (a + x) :=
    funext (parallel_comp_add_const γ a s)
  rw [h, deriv_comp_const_add]

/-- A continuous function that takes different values at two points orders the points near the
first and the points near the second as it orders the two points. -/
theorem exists_pos_forall_lt_iff_of_ne {z : ℝ → ℝ} (hz : Continuous z) {a b : ℝ}
    (h : z a ≠ z b) :
    ∃ δ > 0, ∀ t t', |t - a| < δ → |t' - b| < δ → (z t < z t' ↔ z a < z b) := by
  have hc : 0 < |z a - z b| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 h))
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuous_iff.1 hz a _ hc
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuous_iff.1 hz b _ hc
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t t' ht ht' => ?_⟩
  have e₁ := h₁ t (lt_of_lt_of_le ht (min_le_left _ _))
  have e₂ := h₂ t' (lt_of_lt_of_le ht' (min_le_right _ _))
  rw [Real.dist_eq, abs_lt] at e₁ e₂
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [abs_of_neg (sub_neg.2 hlt)] at e₁ e₂
    exact ⟨fun _ => hlt, fun _ => by linarith⟩
  · rw [abs_of_pos (sub_pos.2 hgt)] at e₁ e₂
    exact ⟨fun h' => by linarith, fun h' => by linarith⟩

namespace PlaneDiagram

/-- **Representatives of the double points.**  A knot diagram has a finite set of pairs of
parameters of double points, with first parameter in `[0, 2π)`, such that the two parameters of
every double point are obtained from a pair of the set by shifts by multiples of the period. -/
theorem exists_finite_isDoubleParam (D : PlaneDiagram 1) :
    ∃ S : Set (ℝ × ℝ), S.Finite ∧
      (∀ p ∈ S, p.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ IsDoubleParam (D 0) p.1 p.2) ∧
      ∀ a b, IsDoubleParam (D 0) a b →
        ∃ m n : ℤ, (a - m • (2 * Real.pi), b - n • (2 * Real.pi)) ∈ S := by
  have h := D.finite_crossingParams.preimage (f := fun s : ℝ => ((0 : Fin 1), s))
    (fun _ _ _ _ h => (Prod.mk.inj h).2)
  refine ⟨{p | p.1 ∈ Set.Ico 0 (2 * Real.pi) ∧ p.2 ∈ Set.Ico 0 (2 * Real.pi) ∧
    IsDoubleParam (D 0) p.1 p.2}, (h.prod h).subset ?_, fun p hp => ⟨hp.1, hp.2.2⟩,
    fun a b hab => ?_⟩
  · rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
    exact ⟨⟨ha, 0, b, (isDoubleParam_iff D a b).1 hab⟩,
      hb, 0, a, (isDoubleParam_iff D b a).1 hab.symm⟩
  · obtain ⟨m, hm⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos a 0).exists
    obtain ⟨n, hn⟩ := (existsUnique_sub_zsmul_mem_Ico Real.two_pi_pos b 0).exists
    rw [zero_add] at hm hn
    exact ⟨m, n, hm, hn, hab.sub_zsmul (D.periodic 0) m n⟩

/-- The parameters of the double points of a knot diagram are uniformly separated: two different
first parameters of double points are at least `3δ` apart, for some `δ > 0`. -/
theorem exists_pos_isDoubleParam_separated (D : PlaneDiagram 1) :
    ∃ δ > 0, ∀ a b a' b', IsDoubleParam (D 0) a b → IsDoubleParam (D 0) a' b' → a ≠ a' →
      3 * δ ≤ |a - a'| := by
  obtain ⟨S, hfin, hS, hred⟩ := D.exists_finite_isDoubleParam
  have := hfin.to_subtype
  have hlt : ∀ x : S × S, |x.1.1.1 - x.2.1.1| < 2 * Real.pi := fun x => by
    have h1 := (hS _ x.1.2).1
    have h2 := (hS _ x.2.2).1
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  obtain ⟨η, hη, hle⟩ := NormalBand.exists_pos_forall_le
    (fun x : S × S => min (if x.1.1.1 = x.2.1.1 then 1 else |x.1.1.1 - x.2.1.1|)
      (2 * Real.pi - |x.1.1.1 - x.2.1.1|)) (fun x => by
      refine lt_min ?_ (sub_pos.2 (hlt x))
      split_ifs with h
      · exact one_pos
      · exact abs_pos.2 (sub_ne_zero.2 h))
  refine ⟨η / 3, by positivity, fun a b a' b' hab hab' hne => ?_⟩
  obtain ⟨m, n, hm⟩ := hred a b hab
  obtain ⟨m', n', hm'⟩ := hred a' b' hab'
  obtain ⟨h1, h2⟩ := le_min_iff.1 (hle (⟨_, hm⟩, ⟨_, hm'⟩))
  simp only at h1 h2
  have e : a - a' = (a - m • (2 * Real.pi) - (a' - m' • (2 * Real.pi))) +
      ((m - m' : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [zsmul_eq_mul]
    push_cast
    ring
  rcases eq_or_ne (m - m') 0 with h0 | h0
  · rw [h0, Int.cast_zero, zero_mul, add_zero] at e
    have hne' : a - m • (2 * Real.pi) ≠ a' - m' • (2 * Real.pi) := fun h' =>
      hne (sub_eq_zero.1 (by rw [e, h', sub_self]))
    rw [if_neg hne'] at h1
    rw [e]
    linarith
  · have h3 : (1 : ℝ) ≤ |((m - m' : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h4 := abs_sub_abs_le_abs_sub (((m - m' : ℤ) : ℝ) * (2 * Real.pi))
      (-(a - m • (2 * Real.pi) - (a' - m' • (2 * Real.pi))))
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_of_pos Real.two_pi_pos, add_comm, ← e] at h4
    nlinarith [Real.two_pi_pos]

/-- A continuous height function of period `2π` which takes different values at the two
parameters of every double point of a knot diagram orders the two branches, in the windows of
some radius around the two parameters of any double point, as at the double point. -/
theorem exists_pos_height_window (D : PlaneDiagram 1) {z : ℝ → ℝ} (hz : Continuous z)
    (hzper : Function.Periodic z (2 * Real.pi))
    (hzne : ∀ a b, IsDoubleParam (D 0) a b → z a ≠ z b) :
    ∃ δ > 0, ∀ a b, IsDoubleParam (D 0) a b → ∀ t t', |t - a| < δ → |t' - b| < δ →
      (z t < z t' ↔ z a < z b) := by
  obtain ⟨S, hfin, hS, hred⟩ := D.exists_finite_isDoubleParam
  have := hfin.to_subtype
  choose f hf hf' using fun p : S =>
    exists_pos_forall_lt_iff_of_ne hz (hzne _ _ (hS _ p.2).2)
  obtain ⟨δ, hδ, hle⟩ := NormalBand.exists_pos_forall_le f hf
  refine ⟨δ, hδ, fun a b hab t t' ht ht' => ?_⟩
  obtain ⟨m, n, hm⟩ := hred a b hab
  have key := hf' ⟨_, hm⟩ (t - m • (2 * Real.pi)) (t' - n • (2 * Real.pi))
    (by rw [sub_sub_sub_cancel_right]; exact ht.trans_le (hle _))
    (by rw [sub_sub_sub_cancel_right]; exact ht'.trans_le (hle _))
  simpa only [hzper.sub_zsmul_eq] using key

/-- **The grid at the double points.**  For every small radius `δ` there is a bound `ε` such
that at every double point of a knot diagram, with parameters `a` and `b`, and for levels
`|s|, |s'| ≤ ε`: the parallel at the level `s` and the parallel at the level `s'` meet at exactly
one pair of parameters within `δ` of `a` and of `b`; the tangent vectors of the two parallels at
parameters of these windows form a pair of the sign of the double point; and on the parallel at
the level `s` the crossings near `a` with the parallels of the other branch come in the order of
their levels, reversed when the tangent vector at `b` points to the left of the one at `a`. -/
theorem exists_pos_crossing_window (D : PlaneDiagram 1) :
    ∃ δ₁ > 0, ∀ δ, 0 < δ → δ ≤ δ₁ → ∃ ε > 0, ∀ a b, IsDoubleParam (D 0) a b →
      ∀ s s', |s| ≤ ε → |s'| ≤ ε →
      (∃! q : ℝ × ℝ, |q.1 - a| < δ ∧ |q.2 - b| < δ ∧ parallel (D 0) s q.1 = parallel (D 0) s' q.2) ∧
      (∀ t t', |t - a| < δ → |t' - b| < δ →
        0 < planeDet (deriv (parallel (D 0) s) t) (deriv (parallel (D 0) s') t') *
          planeDet (deriv (D 0) a) (deriv (D 0) b)) ∧
      ∀ s₂ t₁ t₁' t₂ t₂', |s₂| ≤ ε → |t₁ - a| < δ → |t₁' - b| < δ → |t₂ - a| < δ → |t₂' - b| < δ →
        parallel (D 0) s t₁ = parallel (D 0) s' t₁' → parallel (D 0) s t₂ = parallel (D 0) s₂ t₂' →
        s' < s₂ → 0 < (t₁ - t₂) * planeDet (deriv (D 0) a) (deriv (D 0) b) := by
  obtain ⟨S, hfin, hS, hred⟩ := D.exists_finite_isDoubleParam
  have := hfin.to_subtype
  have hper := D.periodic 0
  have hu : ∀ a : ℝ, ContDiff ℝ ∞ fun y => D 0 (a + y) := fun a =>
    (D.contDiff 0).comp (contDiff_const.add contDiff_id)
  have hd0 : ∀ a : ℝ, deriv (fun y => D 0 (a + y)) 0 = deriv (D 0) a := fun a => by
    rw [deriv_comp_const_add, add_zero]
  -- the radius and the bound of the levels for the finitely many representatives
  choose f hf hf' using fun p : S =>
    exists_parallel_crossing (hu p.1.1) (hu p.1.2) (by simpa using (hS _ p.2).2.1) (by
      rw [hd0, hd0]
      exact D.planeDet_deriv_ne_zero (hS _ p.2).2.1 ((isDoubleParam_iff D _ _).1 (hS _ p.2).2).2)
  obtain ⟨δ₁, hδ₁, hle⟩ := NormalBand.exists_pos_forall_le f hf
  refine ⟨δ₁, hδ₁, fun δ hδ hδle => ?_⟩
  choose g hg hg' using fun p : S => hf' p δ hδ (hδle.trans (hle p))
  obtain ⟨ε, hε, hle'⟩ := NormalBand.exists_pos_forall_le g hg
  refine ⟨ε, hε, fun a b hab s s' hs hs' => ?_⟩
  -- a double point has the branches of its representative
  obtain ⟨m, n, hm⟩ := hred a b hab
  have e1 : (fun y => D 0 (a - m • (2 * Real.pi) + y)) = fun y => D 0 (a + y) := funext fun y => by
    rw [show a - m • (2 * Real.pi) + y = a + y - m • (2 * Real.pi) by ring, hper.sub_zsmul_eq]
  have e2 : (fun y => D 0 (b - n • (2 * Real.pi) + y)) = fun y => D 0 (b + y) := funext fun y => by
    rw [show b - n • (2 * Real.pi) + y = b + y - n • (2 * Real.pi) by ring, hper.sub_zsmul_eq]
  have key := hg' ⟨_, hm⟩ s s' (hs.trans (hle' _)) (hs'.trans (hle' _))
  simp only [e1, e2, hd0, deriv_parallel_comp_add_const, parallel_comp_add_const] at key
  obtain ⟨⟨q, ⟨hq1, hq2, hq3⟩, huniq⟩, hdet, hmono⟩ := key
  refine ⟨⟨(a + q.1, b + q.2), ⟨by simpa using hq1, by simpa using hq2, hq3⟩, ?_⟩,
    fun t t' ht ht' => ?_, fun s₂ t₁ t₁' t₂ t₂' hs₂ h1 h1' h2 h2' e e' hlt => ?_⟩
  · rintro ⟨r1, r2⟩ ⟨hr1, hr2, hr3⟩
    have h := huniq (r1 - a, r2 - b) ⟨hr1, hr2, by simpa using hr3⟩
    rw [← h]
    simp
  · simpa using hdet (t - a) (t' - b) ht ht'
  · have h := hmono s₂ (t₁ - a) (t₁' - b) (t₂ - a) (t₂' - b) (hs₂.trans (hle' _)) h1 h1' h2 h2'
      (by simpa using e) (by simpa using e') hlt
    rwa [sub_sub_sub_cancel_right] at h

/-- **The parallels of a knot diagram form a grid.**  Let `D` be a knot diagram and `z` a
continuous height function of period `2π` that takes different values at the two parameters of
every double point.  Then for some bound `ε` of the levels and some radius `δ` of the windows the
parallels of the curve of `D` form a parallel grid. -/
theorem exists_isParallelGrid (D : PlaneDiagram 1) {z : ℝ → ℝ} (hz : Continuous z)
    (hzper : Function.Periodic z (2 * Real.pi))
    (hzne : ∀ a b, IsDoubleParam (D 0) a b → z a ≠ z b) :
    ∃ ε δ, IsParallelGrid (D 0) z ε δ := by
  obtain ⟨δ₀, hδ₀, hsep⟩ := D.exists_pos_isDoubleParam_separated
  obtain ⟨δ₁, hδ₁, hheight⟩ := D.exists_pos_height_window hz hzper hzne
  obtain ⟨δ₂, hδ₂, hgrid⟩ := D.exists_pos_crossing_window
  have hδ : 0 < min δ₀ (min δ₁ δ₂) := lt_min hδ₀ (lt_min hδ₁ hδ₂)
  have hδle₁ : min δ₀ (min δ₁ δ₂) ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨ε₁, hε₁, hcross⟩ := hgrid _ hδ ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨ε₂, hε₂, himm⟩ :=
    exists_pos_deriv_parallel_ne_zero (D.contDiff 0) (D.periodic 0) (D.deriv_ne_zero 0)
  obtain ⟨ε₃, hε₃, hcomp⟩ :=
    exists_pos_parallel_separated (D.contDiff 0) (D.periodic 0) (D.deriv_ne_zero 0) hδ
  have hle₁ : min ε₁ (min ε₂ ε₃) ≤ ε₁ := min_le_left _ _
  have hle₂ : min ε₁ (min ε₂ ε₃) ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hle₃ : min ε₁ (min ε₂ ε₃) ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨min ε₁ (min ε₂ ε₃), min δ₀ (min δ₁ δ₂),
    { ε_pos := lt_min hε₁ (lt_min hε₂ hε₃)
      δ_pos := hδ
      separated := fun a b a' b' h h' hne =>
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans (hsep a b a' b' h h' hne)
      deriv_ne_zero := fun s t hs => himm s t (hs.trans hle₂)
      existsUnique := fun a b h s s' hs hs' =>
        (hcross a b h s s' (hs.trans hle₁) (hs'.trans hle₁)).1
      complete := fun s s' t t' hs hs' h => hcomp s s' t t' (hs.trans hle₃) (hs'.trans hle₃) h
      planeDet_pos := fun a b h s s' t t' hs hs' ht ht' =>
        (hcross a b h s s' (hs.trans hle₁) (hs'.trans hle₁)).2.1 t t' ht ht'
      monotone := fun a b h s s₁ s₂ t₁ t₁' t₂ t₂' hs hs₁ hs₂ h1 h1' h2 h2' e e' hlt =>
        (hcross a b h s s₁ (hs.trans hle₁) (hs₁.trans hle₁)).2.2 s₂ t₁ t₁' t₂ t₂'
          (hs₂.trans hle₁) h1 h1' h2 h2' e e' hlt
      height := fun a b h t t' ht ht' =>
        hheight a b h t t' (ht.trans_le hδle₁) (ht'.trans_le hδle₁) }⟩

end PlaneDiagram

end Diagram
