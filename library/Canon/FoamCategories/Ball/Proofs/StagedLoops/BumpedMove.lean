/-
Bumped steps that are moves.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Bigon
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Move
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Steps

/-!
# Bumped steps that are moves

If the lifts of a bump differ in a disc as the sides of a move and rest outside it, the bumped
step carries the marks and the tracked points outside the disc.  At a critical point of a level
the move is a bigon in any small disc, and nothing marked or tracked lies there.

## Main results

* `FloerLinks.Sweep.IsSweepRest.hasBumpedStep_of_move`: moves give bumped steps.
* `FloerLinks.Sweep.IsSweepRest.exists_bump_of_crit`: the bumped step at a critical point.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter Metric
open FloerLinks.SphereLoops
open Diagram (PlaneDiagram vertProj)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

open MoveStep (OnArcs InArcs IsMoveArcs)

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ} {α P : Type*}

/-- The double points of a projection keep away from every other point of the plane. -/
theorem exists_radius_doubles {M : Link (𝓡 3) Space n}
    (hM : ∃ D : PlaneDiagram n, D.IsProjectionOf M) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ j θ, IsDouble M (M j θ) → vertProj (M j θ) ≠ p) :
    ∃ R > 0, ∀ j θ, IsDouble M (M j θ) → R < dist (vertProj (M j θ)) p := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ j, (fun θ => vertProj (M j θ)) ''
    (Icc 0 (2 * Real.pi) ∩ {θ | IsDouble M (M j θ)})
  have hS : IsClosed S := isClosed_iUnion_of_finite fun j =>
    ((isCompact_Icc.inter_right (IsSweepRest.isClosed_setOf_isDouble hM j)).image
      (Diagram.contDiff_vertProj.continuous.comp (M.contMDiff j).continuous)).isClosed
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hS.isOpen_compl p fun h => by
    obtain ⟨j, θ, ⟨-, hd⟩, e⟩ := mem_iUnion.1 h
    exact hp j θ hd e
  refine ⟨R / 2, half_pos hR, fun j θ hd => lt_of_lt_of_le (half_lt_self hR) <|
    not_lt.1 fun h => ?_⟩
  refine hball (mem_ball.2 h) (mem_iUnion.2 ⟨j, toIcoMod Real.two_pi_pos 0 θ,
    ⟨by simpa using Ico_subset_Icc_self (toIcoMod_mem_Ico Real.two_pi_pos 0 θ), ?_⟩, ?_⟩)
  all_goals rw [toIcoMod, zsmul_eq_mul]
  · show IsDouble M (M j _)
    rwa [(M.periodic j).sub_int_mul_eq]
  · show vertProj (M j _) = _
    rw [(M.periodic j).sub_int_mul_eq]

namespace IsSweepRest

variable {L M : Link (𝓡 3) Space n} {i : Fin n} {a b : ℝ} {ρ : ℝ → ℝ} {c θ₁ θ₂ σ t₀ z₀ : ℝ}
  (h : IsSweepRest L M i a b ρ c θ₁ θ₂)

include h

/-- **Moves give bumped steps.**  For every small lift the two lifts differ in the disc as the
sides of a move, every lift between rests outside it, and all that is marked or tracked is
outside. -/
theorem hasBumpedStep_of_move (hN : 2 ≤ N) (hmaps : MovePlacement.HasMoveMaps N)
    (hσ : σ = 1 ∨ σ = -1) (hturn : ∀ θ, θ = θ₁ ∨ θ = θ₂ → M i θ 0 = t₀ → z₀ = t₀)
    (hspecial : ∀ j θ, OffArc i a b j θ → (deriv (level M c σ j) θ = 0 ∨ IsDouble M (M j θ)) →
      level M c σ j θ = t₀ → M j θ 0 = z₀)
    {A : α → Fin n × ℝ} {T : P → Fin n × ℝ} (hAT : IsRestPlaces M i a b A T)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ₀ : 0 < β z₀) {p : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {na : ℕ} {I : Fin na → Fin n}
    (hA : ∀ x, r < dist (vertProj (M (A x).1 (A x).2)) p)
    (hT : ∀ x, r < dist (vertProj (M (T x).1 (T x).2)) p)
    (hmove : ∀ᶠ η in 𝓝 (0 : ℝ), η ≠ 0 → ∀ (K : Fin 2 → Link (𝓡 3) Space n)
      (D : Fin 2 → PlaneDiagram n), (∀ e j θ, K e j θ =
        sweptCurve M i ρ σ (fun z => sideLine c σ t₀ z + ![-η, η] e * β z) j θ) →
      (∀ e, (D e).IsProjectionOf (K e)) → ∃ lo hi, IsMoveArcs D p r I lo hi)
    (hrest : ∀ᶠ η in 𝓝 (0 : ℝ), η ≠ 0 → ∀ u, |u| ≤ |η| → ∀ j θ,
      (vertProj (sweptCurve M i ρ σ (fun z => sideLine c σ t₀ z + u * β z) j θ) ∉ closedBall p r ∨
        vertProj (sweptCurve M i ρ σ (fun z => sideLine c σ t₀ z + -η * β z) j θ) ∉
          closedBall p r) →
      sweptCurve M i ρ σ (fun z => sideLine c σ t₀ z + u * β z) j θ =
        sweptCurve M i ρ σ (fun z => sideLine c σ t₀ z + -η * β z) j θ) :
    HasBumpedStep N k M i ρ c σ t₀ z₀ A T := by
  obtain ⟨δ, hδ, hreg⟩ := exists_regular_perturb h hσ hturn hspecial hβ hβ₀
  refine ⟨β, hβ, hβ₀, fun {Q} hQ hQeq => ?_⟩
  filter_upwards [hmove, hrest,
    ((continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simpa using hδ))]
    with η hmove hrest hη hne
  let Q' : ℝ → Link (𝓡 3) Space n := fun u => Q (u, 0)
  have hQ' : Link.IsLinkFamily Q' :=
    Link.IsLinkFamily.comp hQ (contDiff_id.prodMk contDiff_const)
  have hQ'eq : ∀ u j θ, Q' u j θ =
      sweptCurve M i ρ σ (fun z => sideLine c σ t₀ z + u * β z) j θ := fun u j θ => by
    simpa using hQeq (u, 0) j θ
  have hproj : ∀ u, u ≠ 0 → |u| < δ → ∃ D : PlaneDiagram n, D.IsProjectionOf (Q' u) :=
    fun u hu0 hu => h.exists_projection (hQeq (u, 0))
      (hreg u 0 hu (by simpa using hδ) (by simp) (by simp [hu0]))
  obtain ⟨D₀, hD₀⟩ := hproj (-η) (neg_ne_zero.2 hne) (by rwa [abs_neg])
  obtain ⟨D₁, hD₁⟩ := hproj η hne hη
  obtain ⟨lo, hi, hArcs⟩ := hmove hne ![Q' (-η), Q' η] ![D₀, D₁]
    (Fin.forall_fin_two.2 ⟨fun j θ => by simpa using hQ'eq (-η) j θ,
      fun j θ => by simpa using hQ'eq η j θ⟩) (Fin.forall_fin_two.2 ⟨hD₀, hD₁⟩)
  have huIcc : ∀ u ∈ uIcc (-η) η, |u| ≤ |η| := fun u hu => by
    rcases le_total 0 η with h0 | h0
    · rw [uIcc_of_le (by linarith), mem_Icc] at hu
      rw [abs_of_nonneg h0]
      exact abs_le.2 hu
    · rw [uIcc_of_ge (by linarith), mem_Icc] at hu
      rw [abs_of_nonpos h0]
      exact abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hout : ∀ {j θ}, OffArc i a b j θ → r < dist (vertProj (M j θ)) p →
      vertProj (Q' (-η) j θ) ∉ closedBall p r := fun {j θ} hoff hd => by
    rw [show Q' (-η) j θ = M j θ from h.swept_off (hQeq (-η, 0)) hoff, mem_closedBall]
    exact not_le.2 hd
  have key := isCarriedBetween_of_move (k := k) hQ' (t₀ := 0) (P := ![D₀, D₁])
    (fun u hu hu0 => hproj u hu0 ((huIcc u hu).trans_lt hη)) hD₀ hD₁ hArcs
    (fun u hu j θ hor => by
      rw [hQ'eq, hQ'eq] at hor ⊢
      exact hrest hne u (huIcc u hu) j θ hor) hN hmaps (M := A) (τ := T)
    (fun x => hout (hAT.1 x).1 (hA x)) fun x => hout (hAT.2 x).1 (hT x)
  convert key using 1
  refine Link.Isotopy.eq_of_toFun_eq (funext fun t => ?_)
  simp [Q', Link.Isotopy.alongTo_apply]

/-- **The bumped step at a critical point of a level.** -/
theorem exists_bump_of_crit (hN : 2 ≤ N) (hmaps : MovePlacement.HasMoveMaps N)
    (hσ : σ = 1 ∨ σ = -1) [Finite P] {A : α → Fin n × ℝ} {T : P → Fin n × ℝ}
    (hAT : IsRestPlaces M i a b A T) {j : Fin n} {θ : ℝ} (hoff : OffArc i a b j θ)
    (hcrit : deriv (level M c σ j) θ = 0) (hl : level M c σ j θ = t₀)
    (hT : ∀ p, level M c σ (T p).1 (T p).2 ≠ t₀) :
    HasBumpedStep N k M i ρ c σ t₀ (M j θ 0) A T := by
  classical
  subst hl
  -- the point is no double point, so no mark and no tracked point is over it
  have hnd : ¬ IsDouble M (M j θ) := fun hd => (h.forward σ hσ j θ hoff hd).ne' hcrit
  have hp : ∀ j' θ', IsDouble M (M j' θ') → vertProj (M j' θ') ≠ vertProj (M j θ) := by
    intro j' θ' hd e
    by_cases he : M j' θ' = M j θ
    · exact hnd (he ▸ hd)
    · exact hnd ⟨mem_iUnion.2 ⟨j, θ, rfl⟩, _, mem_iUnion.2 ⟨j', θ', rfl⟩, he, vertProj_eq_iff.1 e⟩
  obtain ⟨R₁, hR₁, hfar⟩ := exists_radius_doubles h.projection hp
  have hTne : ∀ x, 0 < dist (vertProj (M (T x).1 (T x).2)) (vertProj (M j θ)) := fun x =>
    dist_pos.2 fun e => hT x <| by
      have e' := vertProj_eq_iff.1 e
      simp only [planeProj, Prod.mk.injEq] at e'
      rw [level, level, e'.1, e'.2]
  obtain ⟨R, hR, hbigon⟩ := h.exists_bigon hσ hoff hcrit
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 R ∧ r < R₁ ∧
      ∀ x, r < dist (vertProj (M (T x).1 (T x).2)) (vertProj (M j θ)) := by
    refine Filter.Eventually.and (Ioo_mem_nhdsGT hR)
      (Filter.Eventually.and ?_ (eventually_all.2 fun x => ?_))
    · exact nhdsWithin_le_nhds (eventually_lt_nhds hR₁)
    · exact nhdsWithin_le_nhds (eventually_lt_nhds (hTne x))
  obtain ⟨r, hrR, hr₁, hrT⟩ := hsmall.exists
  obtain ⟨β, δ, I, lo, hi, ⟨hβ, -, hβ₁, -⟩, hδ, hrest, hmove⟩ := hbigon r hrR
  have hz : ∀ θ', θ' = θ₁ ∨ θ' = θ₂ → M i θ' 0 ≠ level M c σ j θ := fun θ' hθ' e => by
    have := abs_le.1 (h.abs_level_le hσ hoff)
    obtain ⟨hf₁, hf₂⟩ := h.turn_far
    rcases hθ' with rfl | rfl <;> linarith [this.1, this.2]
  have hδ' : ∀ᶠ η in 𝓝 (0 : ℝ), |η| < δ :=
    (continuous_abs.tendsto (0 : ℝ)).eventually_lt_const (by simpa using hδ)
  refine h.hasBumpedStep_of_move hN hmaps hσ (fun θ' hθ' e => absurd e (hz θ' hθ'))
    (fun j' θ' hoff' hs' hl' => congrArg Prod.fst
      (h.apart σ hσ j' θ' j θ hoff' hoff hs' (.inl hcrit) hl'))
    hAT hβ (hβ₁ ▸ one_pos) (p := vertProj (M j θ)) (r := r) (I := I)
    (fun x => hr₁.trans (hfar _ _ (hAT.1 x).2)) hrT ?_ ?_
  · filter_upwards [hδ'] with η hη hne K D hK hD
    exact ⟨lo, hi, hmove η (abs_pos.2 hne) hη K D hK hD⟩
  · filter_upwards [hδ'] with η hη _ u hu k' θ' hor
    have hu' : |u| < δ := hu.trans_lt hη
    have hη' : |-η| < δ := by rwa [abs_neg]
    have hin : ¬ InArcs I lo hi k' θ' := fun hin => by
      have hon : OnArcs I lo hi k' θ' :=
        hin.imp fun q hq => ⟨hq.1, hq.2.imp fun _ hm => Ioo_subset_Icc_self hm⟩
      rcases hor with hor | hor
      · exact hor (mem_closedBall.2 ((hrest u hu' k' θ').1.2 hon))
      · exact hor (mem_closedBall.2 ((hrest (-η) hη' k' θ').1.2 hon))
    rw [(hrest u hu' k' θ').2 hin, (hrest (-η) hη' k' θ').2 hin]

end IsSweepRest

end FloerLinks.Sweep
