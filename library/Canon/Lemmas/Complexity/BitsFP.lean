import Canon.Lemmas.JonesCounting.WordFP

/-!
# Functional problems on words of bits, from the typed layer

A functional problem whose instances are written as words of bits and whose values are written
as words over Mathlib's machine alphabet lies in FP as soon as one function of the typed layer
`Complexity.PolyTime` sends the word of every instance to the word of its value. This is the
twin of `Complexity.inFP_of_polyTime_word` for an input alphabet of bits.

* `Complexity.inFP_of_polyTime_bits`: from the typed layer to one machine.
-/

namespace Complexity

open Computability

attribute [local instance] Complexity.instPCodeMachineLetter

/-- **From the typed layer to one machine, on words of bits.** Let the instances of a functional
problem `f` be written as words of bits and its values as words over the machine alphabet, by
injective codes `enc` and `out`. If a function `F` on words, computed in polynomial time in the
typed layer, sends the word of every instance to the word of its value, then `f` lies in FP. -/
theorem inFP_of_polyTime_bits {α β : Type} {enc : α → List Bool} {out : β → List Γ'}
    {f : α → β} (henc : Function.Injective enc) (hout : Function.Injective out)
    {F : List Bool → List Γ'} (hF : PolyTime F) (h : ∀ a, F (enc a) = out (f a)) :
    InFP enc out f := by
  obtain ⟨g, hg, hg'⟩ := hF
  have h₂ : PolyFun (List.filterMap fun x : Option Γ' => x) := polyFun_filterMap _
  obtain ⟨M, p, hM⟩ : PolyFunOn Set.univ fun u : List Bool =>
      (g (PCode.enc u)).filterMap fun x => x :=
    h₂.comp_polyFunOn (hg.comp (polyFun_enc_list_bool.polyFunOn _) fun u _ => ⟨u, rfl⟩)
  refine ⟨henc, hout, M, p, fun a => ?_⟩
  have ha : OutputsWithin M (enc a) ((g (PCode.enc (enc a))).filterMap fun x => x)
      (p.eval (enc a).length) := hM (enc a) trivial
  rwa [hg', filterMap_enc_list_machineLetter, h] at ha

end Complexity
