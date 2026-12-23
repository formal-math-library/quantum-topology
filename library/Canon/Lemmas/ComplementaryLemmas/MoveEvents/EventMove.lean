import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Lemmas.ComplementaryLemmas.MoveEvents.FrozenFamily
import Canon.Lemmas.Diagram.PlaneReidemeister
import Canon.Lemmas.FloerLinks.MoveStep.DrawnMove
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.Code
import Canon.Lemmas.Knot.Cobordism.StepTime
import Canon.Lemmas.Knot.Cobordism.Trace

/-!
# Reidemeister moves at the events of a family of links

A family of links whose projection has an event over one point makes a Reidemeister move there, once
what lies far from that point is kept at rest.

## Main results

* `ComplementaryLemmas.MoveEvents.exists_moveEvent_of_eventTime`: the move.
-/

noncomputable section

open Set Filter Metric FoamCat
open scoped Manifold ContDiff Topology

open Diagram (PlaneDiagram IsBumpAt IsEventTimeAt vertProj)
open FloerLinks FloerLinks.MoveStep
open Knot (Link LinkCobordism)

namespace ComplementaryLemmas.MoveEvents

variable {N n : ℕ}

/-- A diagram of segments drawn on a link has as many crossings as the projection. -/
theorem numCrossings_eq_crossingNumber {D : GlFoam.DrawnDiagram}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hd : Draws D L h)
    {P : PlaneDiagram n} (hP : P.IsProjectionOf L) : D.numCrossings = P.crossingNumber := by
  obtain ⟨Q, o, hQ⟩ := Diagram.PD.exists_presents P
  obtain ⟨σ, -⟩ := Supplements.DrawingCode.isCodedBy hd hP hQ
  obtain ⟨comp, par, hm⟩ := hQ
  rw [← hm.numCrossings_eq]
  simpa using (Fintype.card_congr σ).symm

/-- For small bumps `χ` at `x` and times `s < e < t` close to `e`, the diagrams of `F s` and of the
hybrid link, which is `F t` where `χ = 1` and `F s` where `χ = 0`, differ by a positive move on arcs
in a round disc about `x`, and `Q` holds of their numbers of crossings. -/
def HasHybridMoves (F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (e : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (Q : ℕ → ℕ → Prop) : Prop :=
  ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∀ χ, IsBumpAt χ x ρ → ∃ δ > 0, ∀ s t, e - δ < s → s < e →
    e < t → t < e + δ → ∀ (G : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (D H : PlaneDiagram n),
      (∀ l τ, G l τ = F (s + (t - s) * χ (vertProj (F e l τ))) l τ) → D.IsProjectionOf (F s) →
      H.IsProjectionOf G → (∀ l τ, vertProj (F e l τ) ∉ ball x ρ → (H.IsOver l τ ↔ D.IsOver l τ)) →
      ∃ (R : ℝ) (a : ℕ) (I : Fin a → Fin n) (lo hi : Fin a → ℝ), 2 * ρ ≤ R ∧
        IsMoveArcs ![D, H] x R I lo hi ∧ Q D.crossingNumber H.crossingNumber

/-- **Events are moves.**  If the hybrid links at an event of a smooth family of links differ from
the links before it by positive moves, then there is a Reidemeister move between drawn links whose
numbers of crossings are those of such a move. -/
theorem exists_moveEvent_of_eventTime (hmaps : MovePlacement.HasMoveMaps N)
    {F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hF : Link.IsLinkFamily F) {e : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (he : IsEventTimeAt (fun u i t => vertProj (F u i t)) e x)
    {Q : ℕ → ℕ → Prop} (hmove : HasHybridMoves F e x Q) :
    ∃ (X Y : DrawnLink) (E : LinkCobordism X.link Y.link),
      Q X.diagram.numCrossings Y.diagram.numCrossings ∧
        ∀ (k : Type) [CommRing k], ∃ f, IsMoveEvent N k X Y E f := by
  have hF' : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 l p.2 := fun l => by
    have := hF l
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at this
  obtain ⟨ρ₁, hρ₁, hfro⟩ := exists_frozenFamily hF he
  obtain ⟨ρ₂, hρ₂, hmove⟩ := hmove
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  set ρ := min ρ₁ ρ₂
  obtain ⟨χ, hχ⟩ := Diagram.exists_isBumpAt x hρ
  obtain ⟨δ₁, hδ₁, hfro⟩ := hfro ρ hρ (min_le_left _ _) χ hχ
  obtain ⟨δ₂, hδ₂, hmove⟩ := hmove ρ hρ (min_le_right _ _) χ hχ
  obtain ⟨δ₃, hδ₃, hgen⟩ := Metric.eventually_nhds_iff.1 <| eventually_nhdsWithin_iff.1 <|
    he.eventually_isGeneric (fun l => Diagram.contDiff_vertProj.comp (hF' l))
      fun u l t => congrArg vertProj ((F u).periodic l t)
  obtain ⟨δ, hδ, hd₁, hd₂, hd₃⟩ : ∃ δ > 0, δ < δ₁ ∧ δ < δ₂ ∧ δ < δ₃ := by
    obtain ⟨δ, hδ, h⟩ := exists_between (lt_min hδ₁ (lt_min hδ₂ hδ₃))
    exact ⟨δ, hδ, h.trans_le (min_le_left _ _), h.trans_le ((min_le_right _ _).trans
      (min_le_left _ _)), h.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hreg : ∀ u ∈ Icc (e - δ) (e + δ), u ≠ e → ∃ D : PlaneDiagram n, D.IsProjectionOf (F u) :=
    fun u hu hne => Diagram.exists_isProjectionOf_of_isGeneric (F u) <| hgen (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]) hne
  obtain ⟨K, hK, hval, hKreg, hover, hrest⟩ := hfro (e - δ) (e + δ) (by linarith)
    (by linarith) (by linarith) (by linarith) hreg
  obtain ⟨D, hD⟩ := hreg (e - δ) ⟨le_rfl, by linarith⟩ (by linarith)
  obtain ⟨H, hH, hover⟩ := hover D hD
  obtain ⟨R, a, I, lo, hi, hR, hA, hQ⟩ :=
    hmove (e - δ) (e + δ) (by linarith) (by linarith) (by linarith) (by linarith) (K (1, 0)) D H
      (fun l τ => by
        rw [hval 1 (right_mem_Icc.2 zero_le_one), Real.smoothTransition.zero, Diagram.freeze_zero]
        congr 2
        ring) hD hH hover
  have hP : ∀ q, (![D, H] q).IsProjectionOf (![F (e - δ), K (1, 0)] q) :=
    Fin.forall_fin_two.2 ⟨hD, hH⟩
  obtain ⟨E, E', U, ψ, ψ', hu, hap, hE, hE', hψ, hcov, -, f, hf⟩ :=
    exists_draws_move hmaps hP hA one_pos
  -- the moving link
  set β : ℝ → ℝ := Knot.smoothStep (1 / 3) (2 / 3)
  have hβI : ∀ w, β w ∈ Icc (0 : ℝ) 1 := fun w =>
    ⟨Knot.smoothStep_nonneg _ _ w, Knot.smoothStep_le_one _ _ w⟩
  have hβ0 : ∀ w ≤ 1 / 3, β w = 0 := fun w hw => Knot.smoothStep_of_le (by norm_num) hw
  have hβ1 : ∀ w, 2 / 3 ≤ w → β w = 1 := fun w hw => Knot.smoothStep_of_ge (by norm_num) hw
  set Φ : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := fun w => K (β w, 0) with hΦ
  have hΦs : ∀ l, ContDiff ℝ ∞ fun p : ℝ × ℝ => Φ p.1 l p.2 := fun l => by
    have := hK l
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at this
    exact this.comp (f := fun p : ℝ × ℝ => ((β p.1, (0 : ℝ)), p.2))
      ((((Knot.contDiff_smoothStep _ _).comp contDiff_fst).prodMk contDiff_const).prodMk
        contDiff_snd)
  have hΦ0 : Φ 0 = F (e - δ) := Link.ext fun l τ => by
    show K (β 0, 0) l τ = _
    rw [hβ0 0 (by norm_num), hval 0 (left_mem_Icc.2 zero_le_one)]
    simp [Diagram.freeze]
  have hΦ1 : Φ 1 = K (1, 0) := by simp only [hΦ, hβ1 1 (by norm_num)]
  obtain ⟨t₀, -, -, ht₀⟩ := Knot.exists_smoothStep_third_eq_iff (κ₀ := 1 / 2) (by norm_num)
    (by norm_num)
  replace hE : Draws E (Φ 0) ψ := hΦ0 ▸ hE
  replace hE' : Draws E' (Φ 1) ψ' := hΦ1 ▸ hE'
  refine ⟨⟨E, hu.1, hap.1, n, Φ 0, ψ, hE⟩, ⟨E', hu.2, hap.2, n, Φ 1, ψ', hE'⟩,
    LinkCobordism.ofFamily Φ hΦs (ε := 1 / 3) (by norm_num)
      (fun w hw => by simp only [hΦ, hβ0 w hw.le, hβ0 0 (by norm_num)])
      (fun w hw => by simp only [hΦ, hβ1 w (by linarith), hβ1 1 (by norm_num)]), ?_,
    fun k _ => ⟨_, U, f, Φ, t₀, hf, rfl, ⟨hΦs, fun _ _ _ => Iff.rfl⟩, hψ, fun w hw x' hx => ?_,
      fun w hw hne => hKreg _ (hβI w) (fun h => hne ((ht₀ w).1 ?_)) 0⟩⟩
  · show Q E.numCrossings E'.numCrossings
    rwa [numCrossings_eq_crossingNumber hE (hΦ0 ▸ hD),
      numCrossings_eq_crossingNumber hE' (hΦ1 ▸ hH)]
  · have hout : vertProj x' ∉ closedBall x R := fun h =>
      hx (hcov ((toPlane_mem_roundDisc (x := vertProj x') hA.pair.pos).1.2 h))
    have key := hrest R hR (β w) (hβI w)
    show x' ∈ (Φ w).carrier ↔ x' ∈ (Φ 0).carrier
    rw [hΦ0]
    simp only [Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨l, θ, rfl⟩
      exact ⟨l, θ, (key l θ (.inl hout)).symm⟩
    · rintro ⟨l, θ, rfl⟩
      exact ⟨l, θ, key l θ (.inr hout)⟩
  · have h2 : δ * (2 * β w) = δ * 1 := by linarith
    linarith [mul_left_cancel₀ hδ.ne' h2]

end ComplementaryLemmas.MoveEvents
