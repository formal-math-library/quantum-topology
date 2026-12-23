/-
A criterion for isotopies of framed tangles in high dimensions.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Gluing
import Canon.Lemmas.FieldTheoryResults.FramedCurves.CommonTarget
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Reframing

/-!
# Isotopic framed tangles

In a cube of dimension at least four, framed tangles are isotopic if their arcs join the same ends
and the bases have the same turnings along corresponding curves.

## Main results

* `FieldTheoryResults.FramedCurves.IsFramedSystem.isIsotopic`
-/

open Set Function
open FurtherTheorems FurtherTheorems.FramedCurves

noncomputable section

namespace FieldTheoryResults.FramedCurves.IsFramedSystem

variable {k : ℕ} {a b : List Bool} {α β : Type*} {e : α × Bool ≃ Fin a.length ⊕ Fin b.length}
  {A B : α ⊕ β → ℝ → EuclideanSpace ℝ (Fin (k + 2))}
  {V W : α ⊕ β → ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- **Isotopic framed tangles.**  Framed tangles with corresponding ends and the same turnings are
isotopic. -/
theorem isIsotopic [Finite α] [Finite β] (hk : 2 ≤ k) (hV : IsFramedSystem e A V)
    (hW : IsFramedSystem e B W) (hr : ∀ i, ∃ r, HasTurning (fun t => completion (V i t)) r ∧
      HasTurning (fun t => completion (W i t)) r) {M N : FramedCurves k a b}
    (hM : IsTracedBy M A V) (hN : IsTracedBy N B W) : M.IsIsotopic N := by
  obtain ⟨P, hP⟩ := hV.exists_hasEnds
  obtain ⟨Q, hQ⟩ := hW.exists_hasEnds
  obtain ⟨R, G, hG, hGp, hR, hs⟩ := exists_isSkew hk (A := fun m => bif m then B else A)
    (P := fun m => bif m then Q else P)
    (fun m i => by
      cases m
      exacts [(hV.motion.contDiff i).comp (contDiff_prodMk_right 0),
        (hW.motion.contDiff i).comp (contDiff_prodMk_right 0)])
    (fun m i => by
      cases m
      exacts [hV.motion.periodic i 0, hW.motion.periodic i 0])
    fun m => by
      cases m
      exacts [hP, hQ]
  obtain ⟨V', hV', hVr, hMV⟩ := hV.exists_of_isSkew hG hGp hR (hs false)
  obtain ⟨W', hW', hWr, hNW⟩ := hW.exists_of_isSkew hG hGp hR (hs true)
  obtain ⟨M', hM'⟩ := hV'.exists_isTracedBy
  obtain ⟨N', hN'⟩ := hW'.exists_isTracedBy
  refine (hMV hM hM').trans (.trans ?_ (hNW hN hN').symm)
  refine isIsotopic_of_hasTurning hk hV' hW' (fun i => ?_) hM' hN'
  obtain ⟨r, h1, h2⟩ := hr i
  exact ⟨r, hVr i r h1, hWr i r h2⟩

end FieldTheoryResults.FramedCurves.IsFramedSystem
