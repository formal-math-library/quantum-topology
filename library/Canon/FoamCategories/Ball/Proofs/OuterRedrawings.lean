/-
Drawings redrawn outside a disc, with comparisons that tangle maps in the disc pass.
-/
import Canon.FoamCategories.Ball.Proofs.ApartHeld
import Canon.FoamCategories.Ball.Proofs.GluedDrawings
import Canon.FoamCategories.Ball.Proofs.RoundMovePairs

/-!
# Redrawing outside a disc

Let twins be redrawn outside their disc, the insides and the charts on them kept, and let a third
link agree with the first outside the disc and have a drawing that is like the first twin there.
Then this drawing too is redrawn outside, and the tangle maps in the disc from it to the twins pass
the comparisons behind them and its own in front.

## Main results

* `FloerLinks.LocalMaps.exists_passesDisc_redrawn`: **tangle maps pass redrawings outside.**
-/

noncomputable section

open CategoryTheory FoamCat Set Canon.LinkCobordism
open AffineMap (lineMap)
open FloerLinks.Adapted

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {N : ℕ} {L L' M : Canon.Link} {c o : ℝ × ℝ} {r ρ : ℝ} {m m₁ : ℕ}

/-- **Tangle maps pass redrawings outside**, in front by one comparison for both twins. -/
theorem exists_passesDisc_redrawn (hC : HasComparisons N) (hOP : HasOuterPassing N)
    (hL : L.IsGeneric) (hL' : L'.IsGeneric) (hM : M.IsGeneric)
    (hag : M.AgreesOn L (Canon.openRoundDisc c r)ᶜ)
    (hcr : CrossesRim (Knot.Link.ofPeriodOne L (Equiv.refl _)) c r)
    {A A₁ : Drawn L} {A' A₁' : Drawn L'} (htw : IsTwin c r A A' o ρ m)
    (htw₁ : IsTwin c r A₁ A₁' o ρ m₁)
    (hAA₁ : SameInside A.diagram A₁.diagram (Canon.roundDisc o ρ) m m₁)
    (hAA₁' : SameInside A'.diagram A₁'.diagram (Canon.roundDisc o ρ) m m₁)
    (hch : EqOn A.chart A₁.chart (Canon.roundDisc o ρ))
    (hch' : EqOn A'.chart A₁'.chart (Canon.roundDisc o ρ))
    {E : Drawn M} (hagE : AgreeOutside E.diagram A.diagram (Canon.roundDisc o ρ) m)
    (hplain : ∀ i : Fin E.diagram.numCrossings, m ≤ (i : ℕ) →
      FoamCat.corners E.diagram i ⊆ interior (Canon.roundDisc o ρ))
    (hdisc : E.chart '' Canon.roundDisc o ρ = Canon.roundDisc c r)
    (heq : EqOn E.chart A.chart (Canon.openRoundDisc o ρ)ᶜ) :
    ∃ (E₁ : GlFoam.DrawnDiagram) (ε : (⟨E.diagram⟩ : FoamKom N) ⟶ ⟨E₁⟩),
      SameInside E.diagram E₁ (Canon.roundDisc o ρ) m m₁ ∧
      AgreeOutside E₁ A₁.diagram (Canon.roundDisc o ρ) m₁ ∧
      TouchesRimAtEnds E₁ (Canon.roundDisc o ρ) ∧
      ∀ {α : A.kom N ⟶ A₁.kom N} {α' : A'.kom N ⟶ A₁'.kom N},
        IsComparison A A₁ α → IsComparison A' A₁' α' →
        PassesDisc N (Canon.roundDisc o ρ) m m₁ (A := A.diagram) (B := A₁.diagram) ε α ∧
        PassesDisc N (Canon.roundDisc o ρ) m m₁ (A := A'.diagram) (B := A₁'.diagram) ε α' := by
  have hρ := htw.radius_pos
  have hr := hcr.radius_pos.ne'
  have hint : interior (Canon.roundDisc o ρ) = Canon.openRoundDisc o ρ :=
    interior_roundDisc_eq hρ.ne'
  obtain ⟨-, -, -, -, -, hfit₁, -, -, -⟩ := id htw₁.agree
  obtain ⟨-, -, -, -, -, hfitE, -, -, -⟩ := id hagE
  have hcrM := crossesRim_of_agreesOn hag hcr
  obtain ⟨ci, ui, hinn⟩ := exists_runsAlong_inDisc E.draws hcrM hdisc hfitE.2.1
  obtain ⟨co, uo, hrun⟩ := exists_runsAlong_not_inDisc A₁.draws hcr htw₁.chart_disc
  rw [interior_roundDisc_eq hr] at hrun
  have hout : ∀ e, ¬InDisc A₁.diagram (Canon.roundDisc o ρ) e → ∀ v ∈ Icc (0 : ℝ) 1,
      A₁.chart (lineMap (A₁.diagram.tail e) (A₁.diagram.head e) v) ∉ Canon.openRoundDisc c r :=
    fun e he v hv => chart_notMem hr htw₁.chart_disc hfit₁ he hv
  obtain ⟨E₁, hagD, hsame, hrim₁, hchO, hchI, -⟩ := exists_drawn_glued hM hρ hcrM
    A₁.uncoloured A₁.apart hfit₁ E.apart hfitE (.inl hplain) A₁.draws.1 htw₁.chart_disc hdisc
    (fun z hz => (heq (by
      rw [mem_compl_iff, ← hint]
      exact hz.2)).trans (hch ((isCompact_roundDisc o ρ).isClosed.frontier_subset hz)))
    (fun e he => by
      have h0 := (hrun.1 e he).2.2 0 (left_mem_Icc.2 zero_le_one)
      obtain ⟨i, -⟩ := mem_iUnion.1 ((hag.mem_iff _ (by
        show planeProj (Knot.Link.ofPeriodOne L (Equiv.refl _) (co e) (uo e 0)) ∈ _
        rw [h0]
        exact hout e he 0 (left_mem_Icc.2 zero_le_one))).1 (mem_iUnion.2 ⟨_, _, rfl⟩))
      exact ⟨i⟩)
    (fun f _ => ⟨ci f⟩) (fun _ => hrun.exists_agreesOn hout hag.symm)
    fun _ => ⟨ci, ui, hinn⟩
  obtain ⟨ε, hε⟩ := hC.exists_comparison hM E E₁
  refine ⟨E₁.diagram, ε, hsame, hagD.symm, hrim₁, fun {α α'} hα hα' =>
    ⟨fun d f tf hf ht => ?_, fun d f tf hf ht => ?_⟩⟩
  · obtain ⟨f₁, hf₁⟩ := ht E₁.diagram A₁.diagram m₁ hagD.symm hsame hAA₁
    exact ⟨f₁, hf₁, hOP hM hL hagE hagD.symm hsame hAA₁ hchI.symm hch
      (by rw [hint]; exact heq) hchO ht hf hf₁ hε hα⟩
  · obtain ⟨f₁, hf₁⟩ := ht E₁.diagram A₁'.diagram m₁ (hagD.symm.trans htw₁.agree) hsame hAA₁'
    exact ⟨f₁, hf₁, hOP hM hL' (hagE.trans htw.agree) (hagD.symm.trans htw₁.agree) hsame hAA₁'
      hchI.symm hch' (by rw [hint]; exact heq.trans htw.eqOn)
      (fun z hz => (hchO hz).trans (htw₁.eqOn (by
        rw [← hint]
        exact hz))) ht hf hf₁ hε hα'⟩

end FloerLinks.LocalMaps

end
