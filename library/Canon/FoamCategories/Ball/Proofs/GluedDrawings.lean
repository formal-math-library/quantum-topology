/-
Drawings of a link from an outer part of one diagram and an inner part of another.
-/
import Canon.FoamCategories.Ball.Proofs.TwinExtensions
import Canon.Lemmas.FloerLinks.Adapted.Proofs.DiscParts

/-!
# Glued drawings of a link

Segments along the part of a link outside a disc and segments along its part inside, of two
diagrams that fit the disc, the crossings of one side keeping their corners off the rim, make a
drawing that agrees with the first diagram outside and has the tangle of the second inside.  The
link may be empty, and then both parts are.

## Main results

* `FloerLinks.LocalMaps.exists_drawn_glued`: the drawing.
-/

noncomputable section

open Set GlFoam FoamCat
open FloerLinks.Adapted

namespace FloerLinks.LocalMaps

variable {o c : ℝ × ℝ} {ρ r : ℝ}

/-- In a fitting diagram all of whose segments are in the disc every crossing is numbered last. -/
theorem fitsDisc_eq_zero {D : DrawnDiagram} {m : ℕ} (hfit : FitsDisc D (FoamCat.roundDisc o ρ) m)
    (hall : ∀ e, InDisc D (FoamCat.roundDisc o ρ) e) : m = 0 :=
  Nat.eq_zero_of_not_pos fun hm => Nat.not_lt.2
    ((inDisc_over_iff (strictConvex_roundDisc o ρ) hfit ⟨0, hm.trans_le hfit.1⟩).1 (hall _)) hm

/-- **Glued drawings.**  The parts of two fitting diagrams that run along a link outside a disc
and in it make a drawing of the link. -/
theorem exists_drawn_glued {L : Canon.Link} (hL : L.IsGeneric) (hρ : 0 < ρ)
    (hcr : CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r) {D E : DrawnDiagram}
    {m k : ℕ} (hD : D.IsUncoloured) (hDA : CrossingsApart D)
    (hfit : FitsDisc D (FoamCat.roundDisc o ρ) m)
    (hE : CrossingsApart E) (hfitE : FitsDisc E (FoamCat.roundDisc o ρ) k)
    (hsep : (∀ x : Fin E.numCrossings, k ≤ (x : ℕ) →
      corners E x ⊆ interior (FoamCat.roundDisc o ρ)) ∨
      ∀ x : Fin D.numCrossings, (x : ℕ) < m → Disjoint (corners D x) (FoamCat.roundDisc o ρ))
    {H g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hH : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = H x)
    (hHU : H '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r)
    (hgU : g '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r)
    (heq : EqOn g H (frontier (FoamCat.roundDisc o ρ)))
    (hne : ∀ e, ¬InDisc D (FoamCat.roundDisc o ρ) e → Nonempty (Fin L.numComponents))
    (hneE : ∀ f, InDisc E (FoamCat.roundDisc o ρ) f → Nonempty (Fin L.numComponents))
    (hout : Nonempty (Fin L.numComponents) → ∃ co uo,
      RunsAlong D (fun e => ¬InDisc D (FoamCat.roundDisc o ρ) e)
        (Knot.Link.ofPeriodOne L (Equiv.refl _)) H (Canon.openRoundDisc c r)ᶜ co uo)
    (hinn : Nonempty (Fin L.numComponents) → ∃ ci ui,
      RunsAlong E (InDisc E (FoamCat.roundDisc o ρ))
        (Knot.Link.ofPeriodOne L (Equiv.refl _)) g (FoamCat.roundDisc c r) ci ui) :
    ∃ B : Drawn L, AgreeOutside D B.diagram (FoamCat.roundDisc o ρ) m ∧
      SameInside E B.diagram (FoamCat.roundDisc o ρ) k m ∧
      TouchesRimAtEnds B.diagram (FoamCat.roundDisc o ρ) ∧
      EqOn B.chart H (interior (FoamCat.roundDisc o ρ))ᶜ ∧
      EqOn B.chart g (FoamCat.roundDisc o ρ) ∧
      B.chart '' FoamCat.roundDisc o ρ = FoamCat.roundDisc c r := by
  have hsc : StrictConvex ℝ (FoamCat.roundDisc o ρ) := strictConvex_roundDisc o ρ
  have hint : (interior (FoamCat.roundDisc o ρ)).Nonempty :=
    ⟨o, lt_mem_interior (by simpa using pow_pos hρ 2)⟩
  obtain ⟨P, hP⟩ := Diagram.exists_isProjectionOf_of_isGeneric_toPeriodOne
    (L := Knot.Link.ofPeriodOne L (Equiv.refl _))
    (by rw [Knot.Link.toPeriodOne_ofPeriodOne]; exact hL)
  rcases isEmpty_or_nonempty (Fin L.numComponents) with hn | hn
  · -- the link is empty: so is the drawing
    obtain ⟨A⟩ := nonempty_drawn hL
    obtain ⟨-, hproj, comp, u, -⟩ := A.draws
    have : IsEmpty (Fin A.diagram.numEdges) := comp.isEmpty
    have : IsEmpty (Fin A.diagram.numCrossings) := A.diagram.overEdge.isEmpty
    have hall : ∀ e, InDisc D (FoamCat.roundDisc o ρ) e := fun e =>
      not_not.1 fun he => (hne e he).elim hn.elim
    obtain rfl := fitsDisc_eq_zero hfit hall
    have hnone : ∀ f, ¬InDisc E (FoamCat.roundDisc o ρ) f := fun f hf =>
      (hneE f hf).elim hn.elim
    have hk : k = E.numCrossings := hfitE.1.antisymm (not_lt.1 fun hlt =>
      hnone _ (hfitE.2.2.2 ⟨k, hlt⟩ le_rfl).1)
    obtain ⟨h, hiso, hhg, hhH, himg⟩ := exists_gluedChart (isCompact_roundDisc o ρ) hsc.convex
      hint hH heq (hgU.trans hHU.symm)
    refine ⟨⟨A.diagram, A.uncoloured, A.apart, h, hiso, hproj, comp, u, isEmptyElim, isEmptyElim,
      fun i => isEmptyElim i, isEmptyElim⟩, ⟨hsc, isCompact_roundDisc o ρ, hint, hD,
        A.uncoloured, hfit, ⟨Nat.zero_le _, isEmptyElim, isEmptyElim, isEmptyElim⟩, ?_,
        fun x x' _ h => absurd h (Nat.not_lt_zero _)⟩, ⟨?_, ?_, fun x x' => isEmptyElim x'⟩,
      fun e => isEmptyElim e, hhH, hhg, himg.trans hHU⟩
    · ext p
      exact ⟨fun ⟨e, he, _⟩ => absurd (hall e) he, fun ⟨e, _⟩ => isEmptyElim e⟩
    · ext p
      exact ⟨fun ⟨f, hf, _⟩ => absurd hf (hnone f), fun ⟨e, _⟩ => isEmptyElim e⟩
    · show E.numCrossings + 0 = A.diagram.numCrossings + k
      have h0 : A.diagram.numCrossings = 0 :=
        Nat.eq_zero_of_not_pos fun hpos => IsEmpty.false (⟨0, hpos⟩ : Fin A.diagram.numCrossings)
      rw [hk, h0, zero_add, add_zero]
  · obtain ⟨co, uo, hrun⟩ := hout hn
    obtain ⟨ci, ui, hrun'⟩ := hinn hn
    rw [← interior_roundDisc_eq hcr.radius_pos.ne'] at hrun
    let ι : Fin (E.numCrossings - k) → Fin E.numCrossings := fun j => ⟨k + j, by omega⟩
    obtain ⟨S, h, hdraw, hhH, hhg, himg⟩ := exists_glued (ι := ι) hρ hH hHU hgU heq hfit hfitE.2.1
      (fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
      (fun j => corners_subset_of_fits hfitE (Nat.le_add_right k j)) (fun x hx => by
        have hle : k ≤ (x : ℕ) := by
          rcases hx with h | h
          · exact (inDisc_over_iff hsc hfitE x).1 h
          · exact not_lt.1 fun hlt =>
              hull_inter_ne_empty hsc (.inr rfl) h (hfitE.2.2.1 x hlt)
        exact ⟨⟨x - k, by omega⟩, Fin.ext (show k + (x - k) = (x : ℕ) by omega)⟩)
      ⟨P, hP⟩ hcr hrun hrun'
    refine ⟨⟨S.glue, fun _ => rfl, S.crossingsApart hDA hE
      (hsep.imp_left fun h j => h (ι j) (Nat.le_add_right k j)), h, hdraw⟩,
      S.agreeOutside hD (isCompact_roundDisc o ρ) hint, ⟨?_, ?_, fun x x' hx hxx => ?_⟩,
      S.touchesRimAtEnds, hhH, hhg, himg⟩
    · ext p
      constructor
      · rintro ⟨f, hf, rfl⟩
        refine ⟨(edgeEquiv D E (FoamCat.roundDisc o ρ)).symm (.inr ⟨f, hf⟩), ?_, ?_⟩
        · rw [S.inDisc_glue_iff]
          exact ⟨⟨f, hf⟩, by simp⟩
        · simp [gluedTail, gluedHead]
      · rintro ⟨e, he, rfl⟩
        obtain ⟨f, hf⟩ := (S.inDisc_glue_iff e).1 he
        exact ⟨f.1, f.2, by
          show (gluedTail (edgeEquiv D E (FoamCat.roundDisc o ρ) e),
            gluedHead (edgeEquiv D E (FoamCat.roundDisc o ρ) e)) = _
          rw [hf]
          rfl⟩
    · show E.numCrossings + m = m + (E.numCrossings - k) + k
      have := hfitE.1
      omega
    · change (x : ℕ) + m = x' + k at hxx
      have hlt := x.2
      rw [show x' = finSumFinEquiv (.inr (⟨x - k, by omega⟩ : Fin (E.numCrossings - k))) from
        Fin.ext (by simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]; omega)]
      have hx' : ι ⟨x - k, by omega⟩ = x := Fin.ext (show k + (x - k) = (x : ℕ) by omega)
      simp only [Seam.over, Seam.under, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
        Sum.map_inr, gluedTail, gluedHead, Sum.elim_inr, hx', and_self]

end FloerLinks.LocalMaps

end
