import Canon.CobordismSingularities.Proofs.Generic.Critical

/-!
# Critical values of spaces over the pieces of a generic move

Let the points of a space have times and features that are those of points of pieces moved by a
generic move.  When submersive points of pieces give submersive points of the space, the critical
values on lines have empty interior.

## Main results

* `CobordismSingularities.Generic.IsGenericMove.interior_critical_image`: the critical values.
-/

open Set

noncomputable section

namespace CobordismSingularities.Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {ι : Type}
  {c : ι → Piece E n} {f : E → Fin n → ℝ} {X : Type*} {time : X → Fin n → ℝ}

/-- **Critical values of a space over the pieces.** When every point of a space has the moved
times of a point of a piece, and is submersive from `i` on when this one is, the values of the
`i`-th time at the points of a line that are not submersive have empty interior. -/
theorem IsGenericMove.interior_critical_image (h : IsGenericMove c f)
    (surj : Fin n → X → Prop) {S : Set X} (i : Fin n) (y : Fin n → ℝ)
    (hlift : ∀ q ∈ S, ∃ a, ∃ v ∈ (c a).domain,
      (c a).moved f v = time q ∧ ((c a).SurjectsFrom f i v → surj i q)) :
    interior ((fun q => time q i) ''
      {q | q ∈ S ∧ (∀ j, i < j → time q j = y j) ∧ ¬ surj i q}) = ∅ := by
  refine subset_empty_iff.1 ((interior_mono ?_).trans (h.interior_critical i y).le)
  rintro _ ⟨q, ⟨hq, hline, hns⟩, rfl⟩
  obtain ⟨a, v, hv, ht, hs⟩ := hlift q hq
  exact ⟨a, v, hv, congrFun ht i, fun j hj => (congrFun ht j).trans (hline j hj),
    fun hsv => hns (hs hsv)⟩

end CobordismSingularities.Generic
