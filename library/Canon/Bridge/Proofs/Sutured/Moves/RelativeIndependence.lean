/-
Relative splitting sets exist and are unique up to moves with compact support.
-/
import Canon.Bridge.Proofs.Sutured.Moves.RelativeFamily
import Canon.Bridge.Proofs.Sutured.Moves.RelativeNoConnection
import Canon.Bridge.Proofs.Sutured.Moves.RelativeStability

/-!
# Relative splitting sets of one height and along a path

Two fields of one relative height are changed away from the zero sets of their cuts so that no
field of the segment between them has a connection into the low critical points; the segment then
moves one splitting set into the other with compact support. With the stability of splitting sets
this gives the same along a path of relative heights.

## Main results

* `Sutured.Moves.IsRelFunction.exists_isRelSplittingSet`: existence.
* `Sutured.Moves.IsRelFunction.isCompactlyMovable`: uniqueness up to moves.
* `Sutured.Moves.isCompactlyMovable_of_isRelSplittingSet_path`: along a path of heights.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

open Canon EndFlow

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {P : Type u} [TopologicalSpace P]
  [T2Space P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M}
  {v₀ : M → EuclideanSpace ℝ (Fin 3)} {g f : M → ℝ}

namespace IsRelFunction

/-- Every relative height has a splitting set. -/
theorem exists_isRelSplittingSet (hB : IsBoundaryPair ι v₀ g) (hf : IsRelFunction ι g f) :
    ∃ U, IsRelSplittingSet ι v₀ g f U := by
  obtain ⟨v, hv⟩ := hf.exists_isRelField hB
  obtain ⟨v', w', hv', -, -, -, hno⟩ := IsRelField.exists_segment_hasNoConnection hB hf hv hv
    (L := ∅) isClosed_empty fun _ _ => notMem_empty _
  have hno₀ := hno 0 (left_mem_Icc.2 zero_le_one)
  simp only [sub_zero, one_smul, zero_smul, add_zero] at hno₀
  obtain ⟨Θ, φ, hF⟩ := hv'.exists_isPairFlow hB
  exact hv'.exists_isRelSplittingSet hB hf hF (hno₀ φ hF.isFlowOf)

/-- Any two splitting sets of a relative height are moved into each other with compact support. -/
theorem isCompactlyMovable (hB : IsBoundaryPair ι v₀ g) (hf : IsRelFunction ι g f) {U V : Set P}
    (hU : IsRelSplittingSet ι v₀ g f U) (hV : IsRelSplittingSet ι v₀ g f V) :
    IsCompactlyMovable U V := by
  obtain ⟨v, h, hv, hs, hend, rfl⟩ := hU
  obtain ⟨w, h', hw, hs', hend', rfl⟩ := hV
  set L : Set P := {y | h y = 0} ∪ {y | h' y = 0}
  have hLc : IsClosed L := (isClosed_eq hs.cut.contMDiff.continuous continuous_const).union
    (isClosed_eq hs'.cut.contMDiff.continuous continuous_const)
  have hL : ∀ p, IsCriticalPoint (𝓡 3) (f ∘ ι) p → p ∉ L := by
    rintro p hp (h0 | h0)
    · exact hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero p hp) h0
    · exact hs'.cut.ne_zero_of_field_eq_zero (hs'.pseudoGradient.eq_zero p hp) h0
  obtain ⟨v', w', hv', hw', hvL, hwL, hno⟩ :=
    IsRelField.exists_segment_hasNoConnection hB hf hv hw hLc hL
  exact isCompactlyMovable_of_segment hB hf hv' hw' hno
    ⟨hv'.isPseudoGradient, ⟨hs.cut.contMDiff, fun x hx => by
      rw [hvL x (Or.inl hx)]; exact hs.cut.pos x hx⟩, hs.neg_iff⟩ hend
    ⟨hw'.isPseudoGradient, ⟨hs'.cut.contMDiff, fun x hx => by
      rw [hwL x (Or.inr hx)]; exact hs'.cut.pos x hx⟩, hs'.neg_iff⟩ hend'

end IsRelFunction

/-- Along a path of relative heights with one germ at the boundary the splitting sets are moved
into each other with compact support. -/
theorem isCompactlyMovable_of_isRelSplittingSet_path (hB : IsBoundaryPair ι v₀ g)
    {F : ℝ → M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2) {O : Set M}
    (hO : IsOpen O) (hbO : (𝓡∂ 3).boundary M ⊆ O) (hFO : ∀ t, EqOn (F t) g O) {s : Set ℝ}
    (hs : IsPreconnected s) (hm : ∀ t ∈ s, IsRelFunction ι g (F t)) {a b : ℝ} (ha : a ∈ s)
    (hb : b ∈ s) {U V : Set P} (hU : IsRelSplittingSet ι v₀ g (F a) U)
    (hV : IsRelSplittingSet ι v₀ g (F b) V) : IsCompactlyMovable U V := by
  refine hs.induction₂' (fun t t' => ∀ A B, IsRelSplittingSet ι v₀ g (F t) A →
    IsRelSplittingSet ι v₀ g (F t') B → IsCompactlyMovable A B) (fun t ht => ?_)
    (fun t t' t'' _ ht' _ h₁ h₂ A B hA hB' => ?_) ha hb U V hU hV
  · obtain ⟨W, hW⟩ := (hm t ht).exists_isRelSplittingSet hB
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (eventually_isRelSplittingSet hB hF hO hbO hFO (hm t ht) hW), self_mem_nhdsWithin]
      with t' hW' ht'
    exact ⟨fun A B hA hB' => ((hm t ht).isCompactlyMovable hB hA hW).trans
        ((hm t' ht').isCompactlyMovable hB (hW' (hm t' ht')) hB'),
      fun A B hA hB' => ((hm t' ht').isCompactlyMovable hB hA (hW' (hm t' ht'))).trans
        ((hm t ht).isCompactlyMovable hB hW hB')⟩
  · obtain ⟨W, hW⟩ := (hm t' ht').exists_isRelSplittingSet hB
    exact (h₁ A W hA hW).trans (h₂ W B hW hB')

end Sutured.Moves

end
