/-
Graphs in space with the colours of their loops replaced.
-/
import Canon.Bridge.Proofs.SpinModular.Pair.Value

/-!
# New colours for the loops of a graph

The loops of a graph may take any colours.  An isotopy, or a map that carries one graph onto
another, does the same to the graphs with colours of the loops replaced alike.

## Main definitions

* `SkeinStructure.GraphBasis.setLoopColours`: the graph with new colours of its loops.

## Main results

* `SkeinStructure.GraphBasis.setLoopColours_withLoops`: loops added to a graph with new colours.
* `SkeinStructure.GraphBasis.exists_setLoopColours_isIsotopic`: isotopies follow new colours.
* `SkeinStructure.GraphBasis.exists_setLoopColours_isCarriedBy`: so do maps that carry graphs.
-/

noncomputable section

open CategoryTheory MonoidalCategory Canon Canon.RibbonValue Canon.Skein.RibbonLevel Set
open scoped Manifold ContDiff

namespace SkeinStructure.GraphBasis

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The graph with new colours of its loops. -/
def setLoopColours (G : ClosedGraph C) (a : Fin G.1.numLoops → C) : ClosedGraph C :=
  ⟨{ G.1 with loopColour := a }, G.2⟩

/-- The colours that a graph has change nothing. -/
theorem setLoopColours_self (G : ClosedGraph C) : setLoopColours G G.1.loopColour = G :=
  rfl

/-- New colours leave the points of a graph. -/
theorem image_setLoopColours (G : ClosedGraph C) (a : Fin G.1.numLoops → C) :
    (setLoopColours G a).1.image = G.1.image :=
  rfl

/-- Loops added to a graph with new colours are new colours of all loops. -/
theorem setLoopColours_withLoops (G : ClosedGraph C)
    (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (c c' : Fin L.numComponents → C)
    (a : Fin G.1.numLoops → C) (h : Disjoint L.image G.1.image) :
    setLoopColours (withLoops G L c h) (Fin.append c' a) =
      withLoops (setLoopColours G a) L c' h :=
  rfl

/-- Colours carried along a numbering of loops that keeps them. -/
theorem exists_setLoopColours_isIsotopic {T T' : ClosedGraph C} (h : T.IsIsotopic T') :
    ∃ e : Fin T.1.numLoops ≃ Fin T'.1.numLoops, (∀ i, T'.1.loopColour (e i) = T.1.loopColour i) ∧
      ∀ a : Fin T'.1.numLoops → C,
        (setLoopColours T (a ∘ e)).IsIsotopic (setLoopColours T' a) := by
  induction h with
  | rel T T' h =>
    obtain ⟨loop, edge, coupon, h₁, h₂, h₃, h₄, h₅, h₆, h₇, eL, eE, eC, k₁, k₂, k₃, k₄, k₅, k₆⟩ := h
    refine ⟨eL, k₁, fun a => .rel _ _ ⟨loop, edge, coupon, h₁, h₂, h₃, fun s => ?_, h₅, h₆, h₇,
      eL, eE, eC, fun _ => rfl, k₂, k₃, k₄, k₅, k₆⟩⟩
    obtain ⟨S, fL, fE, fC, l₁, l₂, l₃, l₄, l₅, l₆⟩ := h₄ s
    exact ⟨setLoopColours S (a ∘ eL ∘ fL.symm), fL, fE, fC,
      fun i => congrArg (a ∘ eL) (fL.symm_apply_apply i), l₂, l₃, l₄, l₅, l₆⟩
  | refl T => exact ⟨Equiv.refl _, fun _ => rfl, fun a => .refl _⟩
  | symm T T' _ ih =>
    obtain ⟨e, he, h⟩ := ih
    refine ⟨e.symm, fun i => by rw [← he, e.apply_symm_apply], fun a => ?_⟩
    have := Relation.EqvGen.symm _ _ (h (a ∘ e.symm))
    rwa [show (a ∘ e.symm) ∘ e = a from funext fun i => congrArg a (e.symm_apply_apply i)] at this
  | trans T T' T'' _ _ ih ih' =>
    obtain ⟨e, he, h⟩ := ih
    obtain ⟨e', he', h'⟩ := ih'
    exact ⟨e.trans e', fun i => (he' _).trans (he i), fun a => .trans _ _ _ (h (a ∘ e')) (h' a)⟩

open EmbeddedRibbonGraph (IsCarriedBy) in
/-- A map that carries a graph onto another carries it with new colours onto that with the same
new colours. -/
theorem exists_setLoopColours_isCarriedBy {T T' : ClosedGraph C}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (h : IsCarriedBy f T.1 T'.1) :
    ∃ e : Fin T.1.numLoops ≃ Fin T'.1.numLoops, (∀ i, T'.1.loopColour (e i) = T.1.loopColour i) ∧
      ∀ a : Fin T'.1.numLoops → C,
        IsCarriedBy f (setLoopColours T (a ∘ e)).1 (setLoopColours T' a).1 := by
  obtain ⟨eL, eE, eC, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  exact ⟨eL, h₁, fun a => ⟨eL, eE, eC, fun _ => rfl, h₂, h₃, h₄, h₅, h₆⟩⟩

end SkeinStructure.GraphBasis

end
