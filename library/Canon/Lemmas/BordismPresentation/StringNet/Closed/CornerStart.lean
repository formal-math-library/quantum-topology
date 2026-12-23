import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopFunction

/-!
# A small loop started at another of its points

A small loop round a puncture may start at any point of the rim of its disc: local functions do not
see where.

## Main results

* `BordismPresentation.StringNets.IsLocalIn.exists_shiftedLoop`: the graph with the shifted loop.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {k : Type w} [Field k] [Preadditive C] [Linear k C] {M : Type*} [AddCommGroup M] [Module k M]

/-- **A small loop may start at any point of its rim**: the rim of a disc round the puncture `p`,
started at the time `s`, can be added to the graph as a loop, and gives local functions the value
for the loops round `p`. -/
theorem IsLocalIn.exists_shiftedLoop {U Q : Set S} {f : ColouredGraph C σ U → M}
    (hf : IsLocalIn k Qᶜ f) (hC : IsUnitCentral C) (hU : IsOpen U) (hQ : Q.Finite)
    (hQU : Qᶜ ⊆ U) {p : S} (hp : p ∈ Q) (X : C) {G : ColouredGraph C σ U} {h : ℂ → S}
    (hh : IsPunctureDisc σ Q p G.toGraphData h) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    ∃ L : ColouredGraph C σ U, L.toGraphData =
        loopData G.toGraphData (shiftPath (h ∘ rim) s) X ∧ roundValue f Q p X G = f L := by
  have hfree := hh.isFreeLoop_rim
  obtain ⟨L, hL⟩ := exists_loopGraph hU G ((hfree.shift hs).mono hQU) X
  refine ⟨L, hL, ?_⟩
  rw [hf.roundValue_eq hC hU hQ hQU hp X hh, eq_loopValue f hL,
    hf.loopValue_shiftPath hC hU hQ.isClosed.isOpen_compl hQU G X hfree hs]

end BordismPresentation.StringNets
