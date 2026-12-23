/-
The bumped step at a negative double point of the rest.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.MarkReindex
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Move
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.Passing
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.SweptFrame
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Steps

/-!
# The step at a negative double point

About a negative double point of the rest the lifted positions are those of a bent family in which
nothing is bent, and in it the passing of the crossing is carried.  The marks at the double point
are read as one, the others and the tracked points are outside the disc of the family.

## Main results

* `FloerLinks.Sweep.IsSweepRest.exists_bump_of_negative`: the bumped step at such a point.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter
open FloerLinks.SphereLoops
open Diagram (PlaneDiagram vertProj planeDet)
open FloerLinks.MoveStep (InArcs)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}

/-- A carried piece of a family is carried under any names of its ends. -/
private theorem IsCarriedBetween.rename {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Q : V → Link (𝓡 3) Space n} {hQ : Link.IsLinkFamily Q} {x y : V} {α P : Type*}
    {A B : α → Fin n × ℝ} {C D : P → Fin n × ℝ} {L L' : Link (𝓡 3) Space n}
    (h : IsCarriedBetween N k (Link.Isotopy.alongTo hQ (rfl : Q x = Q x) (rfl : Q y = Q y))
      A B C D) (hx : Q x = L) (hy : Q y = L') :
    IsCarriedBetween N k (Link.Isotopy.alongTo hQ hx hy) A B C D := by
  subst hx hy
  exact h

/-- A mark may be read at any point of its shadow. -/
private theorem IsPlacedAt.congr_shadow {α P : Type*} {L : Link (𝓡 3) Space n}
    {a : SameLink.Drawing L} {m : α → Fin a.diagram.numCrossings} {π : P → a.diagram.Piece}
    {A B : α → Fin n × ℝ} {C : P → Fin n × ℝ} (h : IsPlacedAt a m π A C)
    (hAB : ∀ x, planeProj (L (A x).1 (A x).2) = planeProj (L (B x).1 (B x).2)) :
    IsPlacedAt a m π B C :=
  ⟨fun x q hq => (h.1 x q hq).trans (hAB x), h.2⟩

namespace IsSweepRest

variable {L M : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ σ : ℝ}
  (h : IsSweepRest L M i a b ρ c θ₁ θ₂)

include h

/-- About a crossing of the rest there are no other crossings and none of finitely many free
points. -/
private theorem exists_radius_alone {j : Fin n} {θ : ℝ} (hd : IsDouble M (M j θ)) {P : Type*}
    [Finite P] {T : P → Fin n × ℝ} (hT : ∀ p, ¬ IsDouble M (M (T p).1 (T p).2)) :
    ∃ ε > 0, (∀ o u, IsDouble M (M o u) →
        dist (vertProj (M o u)) (vertProj (M j θ)) < ε → vertProj (M o u) = vertProj (M j θ)) ∧
      ∀ p, ε ≤ dist (vertProj (M (T p).1 (T p).2)) (vertProj (M j θ)) := by
  obtain ⟨P₀, hP₀⟩ := h.projection
  have hfree : ∀ p, vertProj (M (T p).1 (T p).2) ≠ vertProj (M j θ) := fun p e => hT p <| by
    by_cases he : M (T p).1 (T p).2 = M j θ
    · exact he ▸ hd
    · exact ⟨mem_iUnion.2 ⟨_, _, rfl⟩, _, mem_iUnion.2 ⟨j, θ, rfl⟩, Ne.symm he,
        (vertProj_eq_iff.1 e).symm⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    ((P₀.finite_crossings.sdiff (t := {vertProj (M j θ)})).union
      (finite_range fun p => vertProj (M (T p).1 (T p).2))).isClosed.isOpen_compl _
    (show vertProj (M j θ) ∈ _ by
      rintro (⟨-, hne⟩ | ⟨p, hp⟩)
      exacts [hne rfl, hfree p hp])
  refine ⟨ε, hε, fun o u hdo hlt => by_contra fun hne => hball hlt (.inl ⟨?_, hne⟩),
    fun p => le_of_not_gt fun hlt => hball hlt (.inr ⟨p, rfl⟩)⟩
  obtain ⟨-, y, hy, hy', ey⟩ := hdo
  obtain ⟨o', u', rfl⟩ := mem_iUnion.1 hy
  refine ⟨o, o', u, u', hP₀.1 o u, (hP₀.1 o' u').trans (vertProj_eq_iff.2 ey), ?_⟩
  rintro ⟨rfl, m, hm⟩
  exact hy' (by rw [show u = u' + m * (2 * Real.pi) by linarith, (M.periodic o).int_mul m u'])

/-- **The bumped step at a negative double point of the rest.** -/
theorem exists_bump_of_negative (hN : 2 ≤ N) (hmaps : MovePlacement.HasMoveMaps N)
    (hσ : σ = 1 ∨ σ = -1) {α P : Type} [Finite P] {A : α → Fin n × ℝ} {T : P → Fin n × ℝ}
    (hAT : IsRestPlaces M i a b A T) {j l : Fin n} {θ η : ℝ} (hj : OffArc i a b j θ)
    (hl : OffArc i a b l η) (hp : planeProj (M j θ) = planeProj (M l η))
    (hlt : M l η 2 < M j θ 2)
    (hneg : planeDet (deriv (fun u => vertProj (M j u)) θ)
      (deriv (fun u => vertProj (M l u)) η) < 0)
    (hT : ∀ p, level M c σ (T p).1 (T p).2 ≠ level M c σ j θ) :
    HasBumpedStep N k M i ρ c σ (level M c σ j θ) (M j θ 0) A T := by
  classical
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [Diagram.deriv_vertProj_comp ((M.contDiff j).differentiable (by simp) θ),
    Diagram.deriv_vertProj_comp ((M.contDiff l).differentiable (by simp) η)] at hneg
  have hne : M j θ ≠ M l η := fun e => hlt.ne' (congrArg (· 2) e)
  have hdj : IsDouble M (M j θ) :=
    ⟨mem_iUnion.2 ⟨_, _, rfl⟩, _, mem_iUnion.2 ⟨l, η, rfl⟩, hne.symm, hp.symm⟩
  obtain ⟨ε, hε, honly, hTfar⟩ := h.exists_radius_alone hdj fun p => (hAT.2 p).2
  obtain ⟨lo, hi, pos, β, d, ψ₀, Y, R, T', o, β₀, -, hRε, hθ, -, hpos, -, hframe, hβ₀, hβ₀pos,
    hQex⟩ := h.exists_bendFrame hσ hj hl hp hlt hneg hε
  obtain ⟨Q₀, h₀, -⟩ := hQex 0 0 contDiff_const contDiff_const (by simp) (by simp) (by simp)
  obtain ⟨φ, χ, hφs, hχs, hφ, hχ, hχY, hpass⟩ := hframe.exists_passing (k := k) h₀ hN hmaps
  obtain ⟨Q, hB, hQ⟩ := hQex φ χ hφs hχs hφ hχ hχY
  -- the level is special at this place alone
  have hlev := abs_le.1 (h.abs_level_le hσ hj)
  have hturn : ∀ u, u = θ₁ ∨ u = θ₂ → M i u 0 = level M c σ j θ →
      M j θ 0 = level M c σ j θ := by
    obtain ⟨hf₁, hf₂⟩ := h.turn_far
    rintro u (rfl | rfl) e <;> linarith
  obtain ⟨δ, hδ, hreg⟩ := exists_regular_perturb h hσ hturn
    (fun o' u ho hs e => congrArg Prod.fst (h.apart σ hσ o' u j θ ho hj hs (.inr hdj) e))
    hβ₀ hβ₀pos
  -- the positions of the family in which nothing is bent
  set w : ℝ → (Fin 5 → ℝ) × ℝ × ℝ := fun u => (0, -σ * u, 0) with hw
  have hQw : ∀ u, |u| ≤ 2 → ∀ o' τ, Q (w u) o' τ = sweptCurve M i ρ σ
      (fun z => sideLine c σ (level M c σ j θ) z + u * β₀ z) o' τ := fun u hu => hQ u hu
  have hproj : ∀ u, |u| ≤ 2 → |u| < δ → u ≠ 0 →
      ∃ D : PlaneDiagram n, D.IsProjectionOf (Q (w u)) := fun u hu hu' h0 => by
    refine h.exists_projection (hQw u hu) ?_
    simpa using hreg u 0 hu' (by simpa using hδ) (by simp) (by simp [h0])
  have hoff : ∀ u, |u| ≤ 2 → ∀ {o' τ}, OffArc i a b o' τ → Q (w u) o' τ = M o' τ :=
    fun u hu _ _ ho => h.swept_off (hQw u hu) ho
  have h02 : |(0 : ℝ)| ≤ 2 := by norm_num
  have hnear : ∀ {o' τ}, OffArc i a b o' τ → InArcs ![j, l, i] lo hi o' τ →
      dist (vertProj (M o' τ)) (vertProj (M j θ)) < ε := fun {o' τ} ho hin => by
    have := (hB.box.open_iff (w 0) o' τ).2 hin
    rw [hoff 0 h02 ho] at this
    exact this.trans hRε
  have hTout : ∀ p, ¬ InArcs ![j, l, i] lo hi (T p).1 (T p).2 := fun p hin =>
    not_lt.2 (hTfar p) (hnear (hAT.2 p).1 hin)
  have hTfree : ∀ v p, ¬ IsDouble (Q v) (Q v (T p).1 (T p).2) := fun v p hd =>
    h.not_isDouble_swept (hQw 0 h02) (hAT.2 p).1 (hAT.2 p).2
      (fun e => hT p ((restGap_sideLine_eq_zero_iff h.pos.ne' hσ).1 (by simpa using e)))
      (hB.box.isDouble_static (hTout p) v (w 0) hd)
  -- the marks at the crossing read as one
  set S : α → Prop := fun x => vertProj (M (A x).1 (A x).2) = vertProj (M j θ)
  set A' : Option {x // ¬ S x} → Fin n × ℝ := fun y => y.elim (j, θ) fun x => A x
  set g : α → Option {x // ¬ S x} := fun x => if hx : S x then none else some ⟨x, hx⟩
  have hA' : ∀ y, OffArc i a b (A' y).1 (A' y).2 ∧ IsDouble M (M (A' y).1 (A' y).2) := by
    rintro (_ | x)
    exacts [⟨hj, hdj⟩, hAT.1 x]
  have hshadow : ∀ x, vertProj (M (A' (g x)).1 (A' (g x)).2) = vertProj (M (A x).1 (A x).2) :=
    fun x => by
      by_cases hx : S x
      · rw [show A' (g x) = (j, θ) by simp [A', g, hx]]
        exact hx.symm
      · rw [show A' (g x) = A x by simp [A', g, hx]]
  set u₁ := min (δ / 2) 1
  have hu₁ : 0 < u₁ := lt_min (half_pos hδ) one_pos
  have hu₁' : |u₁| ≤ 2 := by
    rw [abs_of_pos hu₁]
    exact (min_le_right _ _).trans one_le_two
  have hu₁δ : |u₁| < δ := by
    rw [abs_of_pos hu₁]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hcarried := fun {e e' : ℝ} => @hpass Q hB (w u₁) (hproj u₁ hu₁' hu₁δ hu₁.ne') _ _ _ A' T
    none (fun y hy => by
      obtain ⟨x, rfl⟩ := Option.ne_none_iff_exists'.1 hy
      refine ⟨fun hin => x.2 (honly _ _ (hA' (some x)).2 (hnear (hA' (some x)).1 hin)), ?_⟩
      exact h.isDouble_swept (hQw u₁ hu₁') (hA' (some x)).1 (hA' (some x)).2)
    rfl (Ioo_subset_Icc_self hθ) hpos (fun p => ⟨hTout p, hTfree _ p⟩) e e'
  refine ⟨β₀, hβ₀, hβ₀pos, fun {Q₂} hQ₂ hQ₂eq => ?_⟩
  filter_upwards [Metric.ball_mem_nhds 0 (lt_min hδ two_pos)] with e he he0
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff] at he
  have hend : ∀ u, |u| ≤ |e| → u ≠ 0 →
      (∀ y, IsDouble (Q (w u)) (Q (w u) (A' y).1 (A' y).2)) ∧
      ∃ (a' : SameLink.Drawing (Q (w u))) (m : Option {x // ¬ S x} → Fin a'.diagram.numCrossings)
        (π : P → a'.diagram.Piece), IsPlacedAt a' m π A' T := fun u hu hu0 => by
    have hu2 : |u| ≤ 2 := hu.trans he.2.le
    have hd : ∀ y, IsDouble (Q (w u)) (Q (w u) (A' y).1 (A' y).2) := fun y =>
      h.isDouble_swept (hQw u hu2) (hA' y).1 (hA' y).2
    exact ⟨hd, exists_drawing_isPlacedAt (hproj u hu2 (hu.trans_lt he.1) hu0) hd fun p =>
      hTfree _ p⟩
  have hσe : ∀ u : ℝ, u = e ∨ u = -e → |-σ * u| = |e| := by
    rintro u (rfl | rfl) <;> simp [abs_mul, hσ1]
  have hrange : -σ * -e ∈ Ico (-2 : ℝ) 0 ∧ -σ * e ∈ Ioc (0 : ℝ) 2 ∨
      -σ * -e ∈ Ioc (0 : ℝ) 2 ∧ -σ * e ∈ Ico (-2 : ℝ) 0 := by
    have h2 := abs_le.1 (he.2.le)
    rcases hσ with rfl | rfl <;> rcases lt_or_gt_of_ne he0 with h' | h'
    all_goals first
      | (left; constructor <;> constructor <;> linarith)
      | (right; constructor <;> constructor <;> linarith)
  have hstep : IsCarriedBetween N k (Link.Isotopy.alongTo hB.family
      (rfl : Q (w (-e)) = Q (w (-e))) (rfl : Q (w e) = Q (w e))) A A T T := by
    have hg := (hcarried hrange).reindex hN (hend (-e) (abs_neg e).le (neg_ne_zero.2 he0)).2
      (hend e le_rfl he0).2 g
    intro a' b' m m' π π' ha hb
    have hsh : ∀ u, |u| ≤ 2 → ∀ x, planeProj (Q (w u) (A x).1 (A x).2) =
        planeProj (Q (w u) (A' (g x)).1 (A' (g x)).2) := fun u hu x => by
      rw [hoff u hu (hAT.1 x).1, hoff u hu (hA' _).1]
      exact (vertProj_eq_iff.1 (hshadow x)).symm
    exact hg (ha.congr_shadow (hsh _ ((abs_neg e).trans_le he.2.le)))
      (hb.congr_shadow (hsh _ he.2.le))
  have hends : ∀ u, |u| ≤ |e| → Q (w u) = Q₂ (u, 0) := fun u hu => Link.ext fun o' τ => by
    rw [hQw u (hu.trans he.2.le), hQ₂eq]
    simp
  convert hstep.rename (hends (-e) (abs_neg e).le) (hends e le_rfl) using 1
  refine Link.Isotopy.eq_of_toFun_eq (funext fun t => ?_)
  rw [Link.Isotopy.alongTo_apply, Link.Isotopy.alongTo_apply]
  set p := Link.Isotopy.profile t
  have hp' : |-e + p * (e - -e)| ≤ |e| := by
    obtain ⟨hp0, hp1⟩ := Link.Isotopy.profile_mem_Icc t
    rw [show -e + p * (e - -e) = e * (2 * p - 1) by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg e) (abs_le.2 ⟨by linarith, by linarith⟩)
  convert (hends _ hp').symm using 2
  · simp
  · simp [hw]
    ring

end IsSweepRest

end FloerLinks.Sweep

end
