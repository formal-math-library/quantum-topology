/-
Moves on words of cups and caps are isotopies of the tangles that realize them.
-/
import Canon.Lemmas.AnnularIsotopy.Existence
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Exchange
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Realized
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.SameWord
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.Snake
import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.Isotopy

/-!
# Words that differ by moves have isotopic realizations

Two tangles that realize the same word are isotopic.  If two words differ by a zigzag or by an
exchange of heights, some realizations of them are isotopic, and hence all.
-/

open Set AnnularTL PlanarAlgebra PlanarAlgebraB IsotopyExtension

namespace ComparisonTheorems.AnnularIsotopy

variable {a b : ShadedObj}

/-- A tangle that is carried onto another one by an isotopy of the plane that preserves the annulus
and fixes its boundary is isotopic to it. -/
theorem isIsotopic_of_isAmbientIsotopyRel {T T' : GeometricTangle a b} {H : ℝ → ℂ → ℂ}
    (hH : IsAmbientIsotopyRel (annulus a.weight b.weight) H) (h : H 1 '' T.curve = T'.curve) :
    T.IsIsotopic T' := by
  obtain ⟨T'', h₁, H', hH', h₂⟩ := Examples.exists_isIsotopic_of_isAmbientIsotopyRel T hH
  exact ⟨H', hH', h₂.trans (h₁.trans h)⟩

/-- The word of a tangle contains the hole. -/
theorem exists_isRight_mem_word (w : AnnularTLTangle a b) : ∃ g ∈ w.word, g.2.isRight :=
  ⟨(w.left, Sum.inr ⟨a.weight, none⟩), List.mem_append_right _ List.mem_cons_self, rfl⟩

/-- A tangle is isotopic to each tangle that realizes a word which is read from its image under an
isotopy. -/
theorem isIsotopic_of_isPlotted {w : AnnularTLTangle a b} {T T' : GeometricTangle a b}
    (hT' : T'.Realizes w) {H : ℝ → ℂ → ℂ} (hH : IsAmbientIsotopyRel (annulus a.weight b.weight) H)
    {P : List ℂ} (h : IsPlotted a.weight b.weight (H 1 '' T.curve) P w.word) :
    T.IsIsotopic T' := by
  obtain ⟨T'', h₁, h₂⟩ := Examples.exists_isIsotopic_of_isAmbientIsotopyRel T hH
  obtain ⟨P', hP'⟩ := hT'.exists_isPlotted
  obtain ⟨H', hH', h₃⟩ := h.exists_isAmbientIsotopyRel hP' (exists_isRight_mem_word w)
  exact Examples.isIsotopic_trans h₂ (isIsotopic_of_isAmbientIsotopyRel hH' (h₁ ▸ h₃))

/-- Two tangles that realize the same word are isotopic. -/
theorem GeometricTangle.Realizes.isIsotopic {w : AnnularTLTangle a b} {T T' : GeometricTangle a b}
    (hT : T.Realizes w) (hT' : T'.Realizes w) : T.IsIsotopic T' := by
  obtain ⟨P, hP⟩ := hT.exists_isPlotted
  refine isIsotopic_of_isPlotted hT' (IsAmbientIsotopyRel.refl _) (P := P) ?_
  rwa [image_id']

/-- The slices of a word fit below each other. -/
theorem valid_word (w : AnnularTLTangle a b) :
    Valid (shade false w.left) b.weight w.word b.weight := by
  refine (w.above_valid.valid _).append ⟨⟨?_, shade_shade _ _⟩, ?_⟩
  · show w.left + a.weight ≤ w.left + a.weight + w.right
    omega
  · show Valid _ (w.left + a.weight + w.right - a.weight + a.weight) _ _
    rw [show w.left + a.weight + w.right - a.weight + a.weight = w.left + a.weight + w.right by
      omega]
    exact w.below_valid.valid _

/-- Words that differ by one move are realized by isotopic tangles. -/
theorem isIsotopic_of_isIsotopyMove {w w' : AnnularTLTangle a b} (h : w.IsIsotopyMove w')
    {T T' : GeometricTangle a b} (hT : T.Realizes w) (hT' : T'.Realizes w') : T.IsIsotopic T' := by
  obtain ⟨u, v, l, l', hw, hw', ⟨hl, rfl⟩ | hl | ⟨i, k, x, hx, -⟩⟩ := h
  · obtain ⟨P, hP⟩ := hT'.exists_isPlotted
    rw [hw', List.append_nil] at hP
    have hv := valid_word w
    rw [hw] at hv
    obtain ⟨c', hv, -⟩ := hv.of_append
    obtain ⟨c, hu, hlc⟩ := hv.of_append
    have hc : c' = c := by
      obtain ⟨i, rfl | rfl⟩ := hl <;>
        simp only [Valid, Slice.cap, Slice.cup, Slice.Fits, Slice.top, Slice.bot] at hlc <;> omega
    obtain ⟨H, hH, P', h⟩ := hP.exists_snake hu hl (hc ▸ hlc)
    exact Examples.isIsotopic_symm (isIsotopic_of_isPlotted hT hH (hw ▸ h))
  · obtain ⟨P, hP⟩ := hT.exists_isPlotted
    rw [hw] at hP
    obtain ⟨H, P', hH, h⟩ := hP.exists_of_exchange (hw ▸ valid_word w)
      (hw ▸ exists_isRight_mem_word w) hl
    exact isIsotopic_of_isPlotted hT' hH (hw' ▸ h)
  · obtain ⟨y, -⟩ := Option.isSome_iff_exists.1 hx
    exact y.elim

/-- Words that are connected by moves are realized by isotopic tangles. -/
theorem isIsotopic_of_isIsotopic {w w' : AnnularTLTangle a b} (h : w.IsIsotopic w')
    {T T' : GeometricTangle a b} (hT : T.Realizes w) (hT' : T'.Realizes w') : T.IsIsotopic T' := by
  induction h generalizing T T' with
  | rel _ _ h => exact isIsotopic_of_isIsotopyMove h hT hT'
  | refl _ => exact hT.isIsotopic hT'
  | symm _ _ _ ih => exact Examples.isIsotopic_symm (ih hT' hT)
  | trans _ w₂ _ _ _ ih ih' =>
    obtain ⟨T₂, hT₂⟩ := exists_realizes w₂
    exact Examples.isIsotopic_trans (ih hT hT₂) (ih' hT₂ hT')

end ComparisonTheorems.AnnularIsotopy
