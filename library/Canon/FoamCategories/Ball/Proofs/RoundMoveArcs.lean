/-
The arcs of a round move over the discs about it.
-/
import Canon.FoamCategories.Ball.Proofs.EventValues
import Canon.Lemmas.FloerLinks.EventValues.Proofs.MoveArcs
import Canon.Lemmas.FoamCategories.Reidemeister.MovePieces

/-!
# The arcs of a round move

Over every disc between the two radii of a round move one of its two pictures is descending arcs,
unless the move is a third one whose arcs make a cyclic triangle before it.

## Main results

* `FloerLinks.EventValues.IsRoundMove.exists_arcs`.
-/

noncomputable section

open Set FoamCat
open scoped Manifold

namespace FloerLinks.EventValues

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {X Y : DrawnLink} {E : Knot.LinkCobordism X.link Y.link} {U : Set (ℝ × ℝ)}
  {F : GradedChainMap N X.diagram Y.diagram 0} {c : ℝ × ℝ} {r₀ r₁ r : ℝ}

/-- The segments of the second diagram that end outside the disc are those of the first. -/
theorem tail_eq_of_agreeOutside {D D' : GlFoam.DrawnDiagram} {m : ℕ} (h : AgreeOutside D D' U m)
    {e : Fin D'.numEdges} (he : D'.tail e ∉ U) :
    ∃ e', D.tail e' = D'.tail e ∧ D.tail e' ∉ U := by
  have hmem : (D'.tail e, D'.head e) ∈
      {x | ∃ e, ¬InDisc D' U e ∧ x = (D'.tail e, D'.head e)} := ⟨e, fun h => he h.1, rfl⟩
  rw [← h.2.2.2.2.2.2.2.1] at hmem
  obtain ⟨e', -, hx⟩ := hmem
  have ht : D'.tail e = D.tail e' := (Prod.ext_iff.1 hx).1
  exact ⟨e', ht.symm, ht ▸ he⟩

/-- **Over a disc between the radii of a round move one picture descends, or the first has a
cyclic triangle.** -/
theorem IsRoundMove.exists_arcs (hmove : IsRoundMove X Y E U F c r₀ r₁) (hr : r ∈ Ioo r₀ r₁) :
    (∃ l, Nonempty ((MovieUnique.placed X).link.DescendingArcs c r l)) ∨
      (∃ l, Nonempty ((MovieUnique.placed Y).link.DescendingArcs c r l)) ∨
      ∃ l, Nonempty ((MovieUnique.placed X).link.CyclicArcs c r l) := by
  obtain ⟨m, a, k, k', _, _, _, hag, hkind, hshape, hshape', -⟩ := hmove.isMap.exists_pieces
  obtain ⟨hU, -, hne, -, -, hfit, hfit', -, hout⟩ := id hag
  have hr0 : 0 < r := hmove.radius_nonneg.trans_lt hr.1
  have hbig : ∀ {x : ℝ × ℝ}, x ∈ Canon.roundDisc c r₀ → x ∈ Canon.roundDisc c r := fun hx =>
    le_trans hx (pow_le_pow_left₀ hmove.radius_nonneg hr.1.le 2)
  have hsmall : ∀ {x : ℝ × ℝ}, x ∈ Canon.roundDisc c r → x ∈ Canon.roundDisc c r₁ := fun hx =>
    le_trans hx (pow_le_pow_left₀ hr0.le hr.2.le 2)
  have hX := fun (hk : k = 0 ∨ a = 3 ∧ k = 3) =>
    exists_descendingArcs_or_cyclicArcs X.draws hU hne hfit hshape hk
      (MovieUnique.placed X).drawing.generic hr0 (fun x hx => hbig (hmove.subset hx))
      (fun i p hp hpU hin => hmove.crossing i p hp hpU (hsmall hin))
      (fun e he hin => hmove.vertex e he (hsmall hin)) (hmove.rims r hr).1
  by_cases hk : k = 0 ∨ a = 3 ∧ k = 3
  · exact (hX hk).imp_right .inr
  have hk' : k' = 0 := by
    rcases hkind with ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨h₁, h₂, -⟩
    exacts [h, absurd (.inl h) hk, h, absurd (.inl h) hk, absurd (.inr ⟨h₁, h₂⟩) hk]
  have hsame : ∀ {p : ℝ × ℝ}, p ∉ U → X.chart p = Y.chart p := fun hp =>
    hmove.chart_eq fun h => hp (interior_subset h)
  have himg : Y.chart '' U = X.chart '' U := by
    have hc : Y.chart '' Uᶜ = X.chart '' Uᶜ := image_congr fun z hz => (hsame hz).symm
    rwa [image_compl_eq Y.chart.bijective, image_compl_eq X.chart.bijective, compl_inj_iff] at hc
  have hcross : ∀ i p, Placement.IsCrossPoint Y.diagram i p → p ∉ U →
      Y.chart p ∉ Canon.roundDisc c r := by
    intro i p hp hpU
    have him : (i : ℕ) < m := by
      have := i.isLt
      have := hshape'.1
      omega
    have hi : (i : ℕ) < X.diagram.numCrossings := him.trans_le hfit.1
    obtain ⟨e₁, e₂, e₃, e₄⟩ := hout ⟨i, hi⟩ i rfl him
    rw [← hsame hpU]
    refine fun hin => hmove.crossing ⟨i, hi⟩ p ?_ hpU (hsmall hin)
    unfold Placement.IsCrossPoint at hp ⊢
    rwa [e₁, e₂, e₃, e₄]
  refine (exists_descendingArcs_or_cyclicArcs Y.draws hU hne hfit' hshape' (.inl hk')
    (MovieUnique.placed Y).drawing.generic hr0 (fun x hx => hbig (hmove.subset (himg ▸ hx)))
    hcross (fun e he => ?_) (hmove.rims r hr).2).elim (fun h => .inr (.inl h)) fun ⟨l, ⟨A⟩⟩ => ?_
  · obtain ⟨e', et, he'⟩ := tail_eq_of_agreeOutside hag he
    rw [← hsame he, ← et]
    exact fun hin => hmove.vertex e' he' (hsmall hin)
  · obtain ⟨⟨s, t⟩, ⟨hs, ht, est, hlt⟩, -⟩ := A.existsUnique_crossing 0
    obtain ⟨i, hip⟩ := Placement.exists_crossPoint_of_double Y.draws
      (mem_iUnion.2 ⟨_, _, rfl⟩) (mem_iUnion.2 ⟨_, _, rfl⟩)
      (fun e => hlt.ne (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e)) est
    have hpU : Y.chart.symm (planeProj (Y.link.toPeriodOne.curve (A.comp (A.side 0)) s)) ∈ U :=
      by_contra fun hout => hcross i _ hip hout (by
        rw [Y.chart.apply_symm_apply]
        exact A.isRimArcs.mem_disc _ s hs)
    have := le_of_crossPoint_mem hU hne hfit' hip hpU
    have := i.isLt
    have := hshape'.1
    omega

end FloerLinks.EventValues

end
