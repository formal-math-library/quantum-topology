/-
The bumped step at a positive double point of the rest.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Move
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Steps
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Third
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Triangle

/-!
# The step at a positive double point

Near a double point of the rest the swept arc makes a third move with the two standing strands.
The other marks and the tracked points are outside the disc of the move, and the marks at the
double point are named by its two parameters, so the step is carried.

## Main results

* `FloerLinks.Sweep.IsSweepRest.exists_bump_of_positive`: the bumped step at such a point.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter
open FloerLinks.SphereLoops
open Diagram (PlaneDiagram vertProj planeDet)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

open MoveStep (IsMoveArcs arcCrossings)

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}

namespace IsSweepRest

variable {L M : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ σ : ℝ}
  (h : IsSweepRest L M i a b ρ c θ₁ θ₂)

include h

/-- **The bumped step at a positive double point of the rest**: a third move carries the marks. -/
theorem exists_bump_of_positive (hN : 2 ≤ N) (hσ : σ = 1 ∨ σ = -1) {j l : Fin n} {θ η : ℝ}
    (hj : OffArc i a b j θ) (hl : OffArc i a b l η) (hp : planeProj (M j θ) = planeProj (M l η))
    (hlt : M l η 2 < M j θ 2)
    (hpos : 0 < planeDet (deriv (fun u => vertProj (M j u)) θ)
      (deriv (fun u => vertProj (M l u)) η))
    {α P : Type*} [Finite P] {A : α → Fin n × ℝ} {T : P → Fin n × ℝ}
    (hAT : IsRestPlaces M i a b A T) :
    HasBumpedStep N k M i ρ c σ (level M c σ j θ) (M j θ 0) A T := by
  classical
  have hne : M j θ ≠ M l η := fun e => hlt.ne' (congrArg (· 2) e)
  obtain ⟨P₀, hP₀⟩ := h.projection
  set p₀ := vertProj (M j θ) with hp₀
  have hdj : IsDouble M (M j θ) :=
    ⟨mem_iUnion.2 ⟨_, _, rfl⟩, _, mem_iUnion.2 ⟨l, η, rfl⟩, hne.symm, hp.symm⟩
  -- the other double points and the tracked points are away
  have hcross : ∀ o u, IsDouble M (M o u) → vertProj (M o u) ∈ P₀.crossings := by
    rintro o u ⟨-, y, hy, hy', ey⟩
    obtain ⟨o', u', rfl⟩ := mem_iUnion.1 hy
    refine ⟨o, o', u, u', hP₀.1 o u, (hP₀.1 o' u').trans (vertProj_eq_iff.2 ey), ?_⟩
    rintro ⟨rfl, m, hm⟩
    exact hy' (by rw [show u = u' + m * (2 * Real.pi) by linarith, (M.periodic o).int_mul m u'])
  have hT₀ : ∀ p, vertProj (M (T p).1 (T p).2) ≠ p₀ := fun p e => (hAT.2 p).2 <| by
    by_cases he : M (T p).1 (T p).2 = M j θ
    · exact he ▸ hdj
    · exact ⟨mem_iUnion.2 ⟨_, _, rfl⟩, _, mem_iUnion.2 ⟨j, θ, rfl⟩, Ne.symm he,
        (vertProj_eq_iff.1 e).symm⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (((P₀.finite_crossings.sdiff (t := {p₀})).union
      (finite_range fun p => vertProj (M (T p).1 (T p).2))).isClosed.isOpen_compl) p₀ (by
        rintro (⟨-, hne'⟩ | ⟨p, hp'⟩)
        exacts [hne' rfl, hT₀ p hp'])
  have h1 := h.abs_place_lt hj hl hp hlt
  obtain ⟨r, hr, hrε, β, hβ, hβ₀, harcs⟩ :=
    h.exists_triangle hσ hj hl hp hlt hpos (lt_min hε (sub_pos.2 h1))
  have hrε' : r < ε := hrε.trans_le (min_le_left _ _)
  have honly : ∀ o u, IsDouble M (M o u) → dist (vertProj (M o u)) p₀ ≤ r →
      M o u = M j θ ∨ M o u = M l η := fun o u hd hle => by
    have e : vertProj (M o u) = p₀ := by
      by_contra hne'
      exact hball (Metric.mem_ball.2 (hle.trans_lt hrε')) (.inl ⟨hcross o u hd, hne'⟩)
    exact eq_or_eq_of_double h.projection (mem_iUnion.2 ⟨j, θ, rfl⟩) (mem_iUnion.2 ⟨l, η, rfl⟩)
      (mem_iUnion.2 ⟨o, u, rfl⟩) hne hp (vertProj_eq_iff.1 e).symm
  -- the level is special at this place alone
  have hlev := h.abs_level_le hσ hj
  have hturn : ∀ φ, φ = θ₁ ∨ φ = θ₂ → M i φ 0 = level M c σ j θ →
      M j θ 0 = level M c σ j θ := by
    obtain ⟨hf₁, hf₂⟩ := h.turn_far
    intro φ hφ e
    have := abs_le.1 hlev
    rcases hφ with rfl | rfl <;> linarith
  have hspecial : ∀ o u, OffArc i a b o u →
      (deriv (level M c σ o) u = 0 ∨ IsDouble M (M o u)) → level M c σ o u = level M c σ j θ →
      M o u 0 = M j θ 0 := fun o u ho hs e =>
    congrArg Prod.fst (h.apart σ hσ o u j θ ho hj hs (.inr hdj) e)
  obtain ⟨δ, hδ, hreg⟩ := exists_regular_perturb h hσ hturn hspecial hβ hβ₀
  refine ⟨β, hβ, hβ₀, fun {Q} hQ hQeq => ?_⟩
  have hw : ContDiff ℝ ∞ fun u : ℝ => ((u, 0) : ℝ × ℝ) := by fun_prop
  set Q₁ : ℝ → Link (𝓡 3) Space n := fun u => Q (u, 0)
  have hQ₁ : Link.IsLinkFamily Q₁ := Link.IsLinkFamily.comp hQ hw
  have hQ₁eq : ∀ u o τ, Q₁ u o τ = sweptCurve M i ρ σ
      (fun z => sideLine c σ (level M c σ j θ) z + u * β z) o τ := fun u o τ => by
    simp only [Q₁, hQeq, add_zero]
  filter_upwards [harcs Q₁ hQ₁eq, Metric.ball_mem_nhds 0 hδ] with e he heδ he0
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at heδ
  have hproj : ∀ u, |u| ≤ |e| → u ≠ 0 → ∃ E : PlaneDiagram n, E.IsProjectionOf (Q₁ u) :=
    fun u hu hu0 => by
      have hreg' := hreg u 0 (hu.trans_lt heδ) (by simpa using hδ) (by simp) (by simp [hu0])
      exact h.exists_projection (hQeq (u, 0)) hreg'
  obtain ⟨D₀, hD₀⟩ := hproj (-e) (abs_neg e).le (neg_ne_zero.2 he0)
  obtain ⟨D₁, hD₁⟩ := hproj e le_rfl he0
  obtain ⟨⟨lo, hi, hθ, hη, hA, hside⟩, hdisc⟩ := he he0 ![D₀, D₁] hD₀ hD₁
  have habs : ∀ u ∈ uIcc (-e) e, |u| ≤ |e| := fun u hu => by
    rw [abs_le]
    rcases mem_uIcc.1 hu with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
      constructor <;> linarith [le_abs_self e, neg_abs_le e]
  have hoff : ∀ u {o τ}, OffArc i a b o τ → Q₁ u o τ = M o τ := fun u _ _ ho =>
    h.swept_off (hQ₁eq u) ho
  -- the marks at the double point are named by its two parameters
  let A' : α → Fin n × ℝ := fun x => if M (A x).1 (A x).2 = M j θ then (j, θ)
    else if M (A x).1 (A x).2 = M l η then (l, η) else A x
  have hA' : ∀ u x, Q₁ u (A x).1 (A x).2 = Q₁ u (A' x).1 (A' x).2 := fun u x => by
    simp only [A']
    split_ifs with e₁ e₂
    · rw [hoff u (hAT.1 x).1, hoff u hj, e₁]
    · rw [hoff u (hAT.1 x).1, hoff u hl, e₂]
    · rfl
  have hstep := isCarriedBetween_of_third (k := k) hQ₁ (x := -e) (y := e) (t₀ := 0) (P := ![D₀, D₁])
    (fun u hu hu0 => hproj u (habs u hu) hu0) hD₀ hD₁ hA
    (fun u hu o τ hor => hdisc u (habs u hu) o τ hor.symm)
    hN (θ := θ) (κ := η) hθ hη
    ((hD₀.1 j θ).trans (Eq.trans (by rw [hoff _ hj, hoff _ hl]; exact vertProj_eq_iff.2 hp)
      (hD₀.1 l η).symm))
    ⟨(hoff e hj).trans (hoff (-e) hj).symm, (hoff e hl).trans (hoff (-e) hl).symm⟩ hside
    (M := A') (τ := T) (fun x => ?_) (fun p => ?_)
  · exact fun _ _ _ _ _ _ ha hb =>
      ((hstep.congr (A := A) (A' := A) (fun x => hA' _ x) (fun x => hA' _ x) (fun _ => rfl)
        fun _ => rfl) ha hb).of_isIsotopic (isIsotopic_comp_alongTo hQ hw rfl rfl)
  · simp only [A']
    split_ifs with e₁ e₂
    · exact .inl rfl
    · exact .inr (.inl rfl)
    refine .inr (.inr fun hmem => ?_)
    rw [hoff _ (hAT.1 x).1, Metric.mem_closedBall] at hmem
    exact (honly _ _ (hAT.1 x).2 hmem).elim e₁ e₂
  · intro hmem
    rw [hoff _ (hAT.2 p).1, Metric.mem_closedBall] at hmem
    exact hball (Metric.mem_ball.2 (hmem.trans_lt hrε')) (.inr ⟨p, rfl⟩)

end IsSweepRest

end FloerLinks.Sweep

end
