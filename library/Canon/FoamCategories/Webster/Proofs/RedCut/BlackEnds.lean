/-
Black last strands of the cut algebra.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.HalfTwist
import Canon.FoamCategories.Webster.Proofs.RedCut.Restrict
import Canon.FoamCategories.Webster.Proofs.RedCut.Trace

/-!
# Black last strands have traces and induce the strips

Over black colours and finitely many red ones every black last strand has traces between the
corners of any order of red colours at both lengths, and modulo the cut the strips of the shorter
length induce those of the longer one from either side. So it is a black end of the half twist.

## Main statements

* `FloerLinks.Webster.RedCut.hasBlackEnds`: black ends.
-/

noncomputable section

universe u v

open Canon.KLR Canon.KLR.SizeAlgebra
open Canon.Stendhal (finP)
open scoped Classical

namespace FloerLinks.Webster.RedCut

variable {I : Type u} [Fintype I] {D : Canon.CartanDatum I} {k : Type v} [Field k]
  (P : Canon.KLRParameters D k) {L : ℕ} (lam : Fin L → I → ℕ)

/-- **Black last strands are black ends.** -/
theorem hasBlackEnds : HasBlackEnds (finP P lam) (redColours I L) := fun n σ τ hσ hred hp c hc => by
  obtain ⟨i, rfl⟩ : ∃ i, Sum.inl i = c := by
    rcases c with i | m
    · exact ⟨i, rfl⟩
    · exact absurd (Set.mem_range_self m) hc
  exact
    { trace_left := exists_isCornerTrace_of_nodup P hσ hred i
      trace_right := exists_isCornerTrace_of_nodup P (hp.nodup_iff.2 hσ)
        (fun a ha => hred a (hp.subset ha)) i
      pull_bijective := pullHom_cutAddLast_bijective hc hσ τ
      push_bijective := pushHom_cutAddLast_bijective hc σ (hp.nodup_iff.2 hσ) }

end FloerLinks.Webster.RedCut

end
