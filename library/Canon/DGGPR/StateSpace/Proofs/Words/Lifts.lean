import Canon.DGGPR.StateSpace.Proofs.Words.Reading
import Canon.Lyubashenko.Proofs.Bichrome.ColourLifts

/-!
# Isotopies of words with coupons lift along maps of colours

A map of colours, with a map of coupons, carries words to words. When it carries a word to one that
is isotopic to another, then the other one lifts as well.

## Main results

* `DGGPR.exists_lift_of_equivalent`: **isotopies lift along maps of colours**.
-/

open Canon Canon.SlicedTangle

namespace DGGPR

universe u u' v v'

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'} {f : κ' → κ}
  {g : ∀ {s t : List (TangleEnd κ')}, Coupon' s t →
    Coupon (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id))}

theorem exists_of_mapColours_eq_cup {x : Slice κ' Coupon'} {l r : List (TangleEnd κ)}
    {a : TangleEnd κ} (h : x.mapColours f g = ⟨l, .cup a, r⟩) :
    ∃ l' a' r', x = ⟨l', .cup a', r'⟩ ∧ l'.map (Prod.map f _root_.id) = l ∧
      Prod.map f _root_.id a' = a ∧ r'.map (Prod.map f _root_.id) = r :=
  Slice.mapColours_eq_cup.1 h

theorem exists_of_mapColours_eq_cap {x : Slice κ' Coupon'} {l r : List (TangleEnd κ)}
    {a : TangleEnd κ} (h : x.mapColours f g = ⟨l, .cap a, r⟩) :
    ∃ l' a' r', x = ⟨l', .cap a', r'⟩ ∧ l'.map (Prod.map f _root_.id) = l ∧
      Prod.map f _root_.id a' = a ∧ r'.map (Prod.map f _root_.id) = r :=
  Slice.mapColours_eq_cap.1 h

/-- A lift of a word with strands on both sides is a lift of the word with strands on both
sides. -/
theorem exists_lift_of_whisker {w : List (Slice κ Coupon)} {s t : List (TangleEnd κ)}
    (hw : IsPath s w t) (l r : List (TangleEnd κ)) {v : List (Slice κ' Coupon')}
    {S T : List (TangleEnd κ')} (hv : IsPath S v T)
    (e : v.map (Slice.mapColours f g) = w.map (Slice.whisker · l r))
    {l₁ s₁ r₁ : List (TangleEnd κ')} (hS : S = l₁ ++ (s₁ ++ r₁))
    (hl : l₁.map (Prod.map f _root_.id) = l) (hs : s₁.map (Prod.map f _root_.id) = s)
    (hr : r₁.map (Prod.map f _root_.id) = r) :
    ∃ v' t₁, IsPath s₁ v' t₁ ∧ v'.map (Slice.mapColours f g) = w ∧
      v = v'.map (Slice.whisker · l₁ r₁) ∧ T = l₁ ++ (t₁ ++ r₁) := by
  subst hS hl hs hr
  obtain ⟨v', t₁, h, h', hv', hT⟩ := exists_eq_whisker_of_map_eq hv hw e
  exact ⟨v', t₁, hv', h, h', hT⟩

/-- **Isotopies lift along maps of colours.** -/
theorem exists_lift_of_equivalent {S T : List (TangleEnd κ)} {d d' : SlicedTangle κ Coupon S T}
    (h : d.Equivalent d') {S₁ T₁ : List (TangleEnd κ')} (hS : S₁.map (Prod.map f _root_.id) = S)
    {v : SlicedTangle κ' Coupon' S₁ T₁} (hv : v.slices.map (Slice.mapColours f g) = d.slices) :
    ∃ v' : SlicedTangle κ' Coupon' S₁ T₁, v'.slices.map (Slice.mapColours f g) = d'.slices ∧
      v.Equivalent v' := by
  subst hS
  obtain rfl := (v.isPath.mapColours f g).tgt_unique (hv ▸ d.isPath)
  obtain rfl : v.mapColours f g = d := SlicedTangle.ext hv
  obtain ⟨v', e, rfl⟩ := exists_equivalent_mapColours_eq h
  exact ⟨v', rfl, e⟩

end DGGPR
