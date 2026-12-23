/-
Third moves whose disc can be cleared.
-/
import Canon.Lemmas.FloerLinks.MovieDictionary.CyclicThird.Proofs.TrackClosed

/-!
# Clearable third moves

The disc of a third move can be cleared if an isotopy at rest off a larger disc leads to a link with
at most one crossing and no loop there.  We collect what a property of cobordisms has to satisfy to
hold of the tracks of all isotopies when of third moves it is known only for such discs.

## Main definitions

* `KhRTwo.IsClearable`: the disc can be cleared.
* `KhRTwo.IsClearClosed`: the hypotheses on the property.

## Main results

* `KhRTwo.IsClearClosed.track_of_avoidsTriples`: the property holds of isotopies without triple
  points.
* `KhRTwo.IsClearClosed.track`: it holds of all isotopies if it does near positive triple points.
-/

noncomputable section

open scoped Manifold ContDiff
open Set
open Knot
open Diagram (PlaneDiagram IsTripleTime SameParam planeDet vertProj)
open FloerLinks.CyclicThird

namespace KhRTwo

variable {n : ℕ}

/-- The round disc of radius `r` about `c` can be cleared: an isotopy at rest off a round disc that
contains it leads to a link with at most one double point and no loop in a larger concentric
disc. -/
def IsClearable (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : Prop :=
  ∃ (M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (Ψ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (E : PlaneDiagram n) (b : EuclideanSpace ℝ (Fin 2)) (r₀ r₁ : ℝ),
    IsIsotopyPath L M Ψ ∧ IsRestingOff b r₀ Ψ ∧ E.IsProjectionOf M ∧
      Metric.closedBall c r ⊆ Metric.closedBall b r₀ ∧ r₀ < r₁ ∧
      (E.crossings ∩ Metric.closedBall b r₁).Subsingleton ∧
      ∀ i s t, s < t → (∀ u ∈ Icc s t, E i u ∈ Metric.closedBall b r₁) → E i s ≠ E i t

/-- The property is stable and holds of the tracks of first and second moves and of positive third
moves whose disc can be cleared. -/
structure IsClearClosed
    (Q : ∀ L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      LinkCobordism L₀ L₁ → Prop) : Prop extends IsTrackStable Q where
  /-- It holds of the tracks of first and second moves. -/
  small : ∀ {L₀ L₁ Φ} (h : IsIsotopyPath L₀ L₁ Φ) {D H : PlaneDiagram n} {c r},
    D.IsProjectionOf L₀ → H.IsProjectionOf L₁ → IsDiscFamily c r Φ D H → IsSmallMove D H c r →
    Q L₀ L₁ (LinkCobordism.track Φ h)
  /-- It holds of the tracks of positive third moves whose disc can be cleared. -/
  third : ∀ {L₀ L₁ Φ} (h : IsIsotopyPath L₀ L₁ Φ) {D H : PlaneDiagram n} {c r},
    D.IsProjectionOf L₀ → H.IsProjectionOf L₁ → IsDiscFamily c r Φ D H → IsPositiveSlide D H c r →
    IsClearable L₀ c r → Q L₀ L₁ (LinkCobordism.track Φ h)

/-- The signs of a triple point may be read off at one choice of the parameters. -/
theorem isPositiveAt_of_isPositiveSigns
    {G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {e : ℝ}
    {i j k : Fin n} {s t r : ℝ} (ht : IsTripleTime (fun u i τ => vertProj (G u i τ)) e i j k s t r)
    (h12 : G e j t 2 < G e i s 2) (h23 : G e k r 2 < G e j t 2)
    (hs : IsPositiveSigns
      (planeDet (deriv (fun τ => vertProj (G e i τ)) s) (deriv (fun τ => vertProj (G e j τ)) t))
      (planeDet (deriv (fun τ => vertProj (G e i τ)) s) (deriv (fun τ => vertProj (G e k τ)) r))
      (planeDet (deriv (fun τ => vertProj (G e j τ)) t) (deriv (fun τ => vertProj (G e k τ)) r)))
    (x : EuclideanSpace ℝ (Fin 2)) : IsPositiveAt G e x := by
  intro i' j' k' s' t' r' ht' _ h12' h23'
  have key : ∀ {l m : Fin n} {σ τ : ℝ}, SameParam l m σ τ → G e m τ = G e l σ ∧
      deriv (fun τ => vertProj (G e m τ)) τ = deriv (fun τ => vertProj (G e l τ)) σ := by
    rintro l _ σ τ ⟨rfl, z, hz⟩
    obtain rfl : σ = τ + z * (2 * Real.pi) := by linarith
    have hper : Function.Periodic (fun τ => vertProj (G e l τ)) (2 * Real.pi) := fun τ =>
      congrArg vertProj ((G e).periodic l τ)
    exact ⟨(((G e).periodic l).int_mul z τ).symm,
      ((Reidemeister.periodic_deriv hper).int_mul z τ).symm⟩
  have heq := ht.eq_of_triple i' j' k' s' t' r' ht'.eq₁₂ ht'.eq₂₃ ht'.not_sameParam₁₂
    ht'.not_sameParam₂₃ ht'.not_sameParam₁₃
  have hi := ht.sameParam_of_eq i' s' heq
  have hj := ht.sameParam_of_eq j' t' (ht'.eq₁₂.symm.trans heq)
  have hk := ht.sameParam_of_eq k' r' (ht'.eq₂₃.symm.trans (ht'.eq₁₂.symm.trans heq))
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;> rcases hk with hk | hk | hk <;>
    rw [(key hi).1, (key hj).1] at h12' <;> rw [(key hj).1, (key hk).1] at h23' <;>
    first
    | (rw [(key hi).2, (key hj).2, (key hk).2]; exact hs)
    | linarith

namespace IsClearClosed

variable {Q : ∀ L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
    LinkCobordism L₀ L₁ → Prop} (hQ : IsClearClosed Q)
  {G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L₀ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  (hΦ : IsIsotopyPath L₀ L₁ Φ) {D₀ D₁ : PlaneDiagram n}

include hQ

/-- The property holds near cusps and tangencies. -/
theorem holdsNear (hG : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) {e : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (he : Diagram.IsEventTimeAt (fun u i τ => vertProj (G u i τ)) e x)
    (hno : ∀ i j k s t r, ¬ IsTripleTime (fun u i τ => vertProj (G u i τ)) e i j k s t r) :
    HoldsNear Q G e := by
  obtain ⟨δ, hδ, hsplit⟩ := exists_track_event G hG he
    (fun i j k s t r ht => absurd ht (hno i j k s t r)) one_pos
  refine ⟨δ, hδ, fun s t h1 h2 h3 h4 hgen h => ?_⟩
  obtain ⟨M, Ψ₁, Ψ₂, hp₁, hp₂, D, H, r, hD, hH, hmove, hkind, hreg, hiso⟩ :=
    hsplit s t h1 h2 h3 h4 hgen h
  refine hQ.isotopic hiso (hQ.stack hH (hQ.small hp₁ hD hH hmove (hkind.resolve_right fun hc => ?_))
    (hQ.regular hp₂ fun w _ => hreg w))
  rcases he with ⟨i, t₀, hc', -⟩ | ⟨i, j, s₀, t₀, ht, -⟩ | ⟨i, j, k, s₀, t₀, r₀, ht, -⟩
  exacts [hc.1.1 i t₀ hc'.deriv_eq_zero,
    hc.1.2 i j s₀ t₀ ht.eq ht.not_sameParam ht.planeDet_eq_zero, hno _ _ _ _ _ _ ht]

/-- The property holds of the track of an immersed isotopy without triple points. -/
theorem track_of_avoidsTriples (hno : AvoidsTriples (fun _ _ _ => True) Φ)
    (h₀ : D₀.IsProjectionOf L₀) (h₁ : D₁.IsProjectionOf L₁) :
    Q L₀ L₁ (LinkCobordism.track Φ hΦ) :=
  hQ.toIsTrackStable.track_of_avoidsTriples (by simp)
    (fun _ hG _ _ he h => hQ.holdsNear hG he fun i j k s t r ht => by
      obtain ⟨i', j', k', s', t', r', ht', h12, h23, -⟩ := ht.exists_height_lt
      exact h i' j' k' s' t' r' ht' h12 h23 trivial) hΦ hno h₀ h₁

/-- The property holds of the track of every isotopy between links with diagrams if it does near
positive triple points. -/
theorem track
    (htriple : ∀ G : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 i p.2) → ∀ e i j k s t r,
      IsTripleTime (fun u i τ => vertProj (G u i τ)) e i j k s t r →
      G e j t 2 < G e i s 2 → G e k r 2 < G e j t 2 → IsPositiveSigns
        (planeDet (deriv (fun τ => vertProj (G e i τ)) s) (deriv (fun τ => vertProj (G e j τ)) t))
        (planeDet (deriv (fun τ => vertProj (G e i τ)) s) (deriv (fun τ => vertProj (G e k τ)) r))
        (planeDet (deriv (fun τ => vertProj (G e j τ)) t) (deriv (fun τ => vertProj (G e k τ)) r)) →
      HoldsNear Q G e)
    (h₀ : D₀.IsProjectionOf L₀) (h₁ : D₁.IsProjectionOf L₁) :
    Q L₀ L₁ (LinkCobordism.track Φ hΦ) :=
  hQ.toIsTrackStable.track (fun G hG e x he hpos => by
    rcases he with ⟨i, t₀, hc, hx⟩ | ⟨i, j, s₀, t₀, ht, hx⟩ | ⟨i, j, k, s₀, t₀, r₀, ht, rfl⟩
    · exact hQ.holdsNear hG (.inl ⟨i, t₀, hc, hx⟩) fun i j k s t r ht =>
        (hc.no_triple i j k s t r ht.eq₁₂ ht.eq₂₃).elim ht.not_sameParam₁₂ fun h =>
          h.elim ht.not_sameParam₂₃ ht.not_sameParam₁₃
    · exact hQ.holdsNear hG (.inr (.inl ⟨i, j, s₀, t₀, ht, hx⟩)) fun i j k s t r ht' =>
        (ht.no_triple i j k s t r ht'.eq₁₂ ht'.eq₂₃).elim ht'.not_sameParam₁₂ fun h =>
          h.elim ht'.not_sameParam₂₃ ht'.not_sameParam₁₃
    · obtain ⟨i', j', k', s', t', r', ht', h12, h23, hx⟩ := ht.exists_height_lt
      exact htriple G hG e i' j' k' s' t' r' ht' h12 h23 (hpos i' j' k' s' t' r' ht' hx h12 h23))
    hΦ h₀ h₁

end IsClearClosed

end KhRTwo

end
