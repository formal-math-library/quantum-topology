/-
The generators of a torus diagram and those of its code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.CodeIdempotents
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Export.Loops

/-!
# Generators of a diagram and of its code

The generators of a diagram of the torus are those of each code: the sets of crossings that meet
every circle once and one of the loops.  The arc they occupy is the one under that loop.

## Main results

* `BorderedFloer.RigidPolygons.exists_generatorEquiv`: the bijection.
-/

open Set BorderedFloer.CodeGluing FloerTheory.BorderedUniqueness
open BorderedFloer.AnalyticDiagramTest (torusCircle)

namespace BorderedFloer.RigidPolygons

variable {H : AnalyticBorderedDiagram torusCircle} {m : ℕ}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ}
  {γ : Fin 2 → Circle → H.Surface} {p₀ : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up : Fin m → Fin (H.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {w : H.Surface}

/-- **The generators of a diagram of the torus are those of its code.** -/
theorem exists_generatorEquiv (hγ : IsLoopPair H γ)
    (h : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c w) :
    ∃ e : BorderedGenerators p₀ low up ≃ H.Generator, ∀ x, (e x).1 = pt '' x.1 ∧
      H.occupied (e x) = {if generatorIdem low x.1 = 0 then 0 else 1} := by
  obtain ⟨e, he, ho⟩ := FloerTheory.BorderedUniqueness.exists_generatorEquiv h
    (α := Equiv.refl _) (β := finCongr (add_comm _ _)) (π := Equiv.refl _) (fun _ => rfl)
    (fun _ => rfl) fun s => (hγ s).2.1
  refine ⟨e, fun x => ⟨he x, ?_⟩⟩
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied (e x))
  have h0 := ho x 0
  rw [hi, Finset.mem_singleton] at h0
  rw [hi, generatorIdem]
  have key : ∀ i : Fin 2, (0 = i → i = 0) ∧ (0 ≠ i → i = 1) := by decide
  by_cases hx : ∃ p ∈ x.1, low p = Sum.inr 0
  · rw [if_pos hx, if_pos rfl, (key i).1 (h0.2 hx)]
  · rw [if_neg hx, if_neg one_ne_zero, (key i).2 fun e => hx (h0.1 e)]

end BorderedFloer.RigidPolygons
