import Canon.DGGPR.StateSpace.Proofs.Words.Lifts
import Canon.Lyubashenko.Proofs.Bichrome.CutColours

/-!
# Lifts of cut words

A closed word that is cut at one strand and opened at the minima of some pairs has only lifts of the
same form along a map of colours.

## Main results

* `DGGPR.exists_closeUp_of_map`: the lifts of a cut word.
-/

open Canon Canon.SlicedTangle Lyubashenko.Bichrome

namespace DGGPR

universe u u' v v'

variable {κ : Type u} {κ' : Type u'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v'} {f : κ' → κ}
  {g : ∀ {s t : List (TangleEnd κ')}, Coupon' s t →
    Coupon (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id))}

/-- The slices of a cut word that is closed up. -/
theorem slices_closeUp_pairCups {c : κ} {cs : List κ} {w : List (Slice κ Coupon)}
    (hw : IsPath (redPairs cs ++ [(c, true)]) w [(c, true)]) :
    (SlicedTangle.closeUp
        ⟨pairCups cs [(c, true)] ++ w, (isPath_pairCups _ _).append hw⟩).slices =
      ⟨[], .cup (c, true), []⟩ :: (pairCups cs [(c, true), (c, false)] ++
        (w.map (Slice.whisker · [] [(c, false)]) ++ [⟨[], .cap (c, true), []⟩])) := by
  simp [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator,
    map_whisker_pairCups, TangleEnd.flip]

theorem mem_of_mem_pairCups {S : List (TangleEnd κ)} : ∀ {cs : List κ} {y : Slice κ Coupon},
    y ∈ pairCups cs S → ∀ a ∈ y.tgt, a.1 ∈ cs ∨ a ∈ S
  | c :: cs, y, hy, a, ha => by
    rcases List.mem_append.1 hy with hy | hy
    · exact (mem_of_mem_pairCups hy a ha).imp_left (List.mem_cons_of_mem c)
    · obtain rfl := List.mem_singleton.1 hy
      have ha : a ∈ redPairs (c :: cs) ++ S := by
        simpa [Slice.tgt, Generator.tgt, redPairs, TangleEnd.flip] using ha
      exact (List.mem_append.1 ha).imp_left mem_of_mem_redPairs

/-- The colours of a cut word that is closed up. -/
theorem occurs_closeUp_pairCups {c : κ} {cs : List κ} {w : List (Slice κ Coupon)}
    (hw : IsPath (redPairs cs ++ [(c, true)]) w [(c, true)]) (x : κ) :
    Occurs x (SlicedTangle.closeUp
        ⟨pairCups cs [(c, true)] ++ w, (isPath_pairCups _ _).append hw⟩).slices ↔
      x = c ∨ x ∈ cs ∨ Occurs x w := by
  rw [slices_closeUp_pairCups hw]
  constructor
  · rintro ⟨y, hy, a, ha, rfl⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · simp only [Slice.tgt, Generator.tgt, TangleEnd.flip, List.nil_append, List.append_nil,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact .inl rfl
    rcases List.mem_append.1 hy with hy | hy
    · rcases mem_of_mem_pairCups hy a ha with h | h
      · exact .inr (.inl h)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> exact .inl rfl
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      simp only [Slice.tgt_whisker, List.nil_append, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact .inr (.inr ⟨z, hz, a, ha, rfl⟩)
      · exact .inl rfl
    · obtain rfl := List.mem_singleton.1 hy
      simp [Slice.tgt, Generator.tgt] at ha
  · rintro (rfl | h | ⟨y, hy, a, ha, rfl⟩)
    · exact ⟨_, List.mem_cons_self, (x, true), by simp [Slice.tgt, Generator.tgt], rfl⟩
    · obtain ⟨y, hy, e⟩ := exists_mem_pairCups (Coupon := Coupon) (S := [(c, true), (c, false)]) h
      exact ⟨y, List.mem_cons_of_mem _ (List.mem_append_left _ hy), e⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map_of_mem hy))), a, by rw [Slice.tgt_whisker]; simp [ha], rfl⟩

/-- The image of a cut word that is closed up. -/
theorem map_slices_closeUp_pairCups {c : κ'} {cs : List κ'} {v : List (Slice κ' Coupon')}
    (hv : IsPath (redPairs cs ++ [(c, true)]) v [(c, true)])
    (hw : IsPath (redPairs (cs.map f) ++ [(f c, true)]) (v.map (Slice.mapColours f g))
      [(f c, true)]) :
    (SlicedTangle.closeUp ⟨pairCups cs [(c, true)] ++ v,
        (isPath_pairCups _ _).append hv⟩).slices.map (Slice.mapColours f g) =
      (SlicedTangle.closeUp ⟨pairCups (cs.map f) [(f c, true)] ++ v.map (Slice.mapColours f g),
        (isPath_pairCups _ _).append hw⟩).slices := by
  rw [slices_closeUp_pairCups hv, slices_closeUp_pairCups hw]
  simp only [List.map_cons, List.map_append, map_pairCups, map_mapColours_whisker]
  simp [Slice.mapColours, Generator.mapColours]

/-- Minima of pairs are lifted as such. -/
theorem exists_pairCups_of_map {S : List (TangleEnd κ)} : ∀ {cs : List κ}
    {v : List (Slice κ' Coupon')} {S' T' : List (TangleEnd κ')}, IsPath S' v T' →
      v.map (Slice.mapColours f g) = pairCups cs S →
        ∃ cs', cs'.map f = cs ∧ v = pairCups cs' S' ∧ T' = redPairs cs' ++ S'
  | [], v, S', T', h, e => by
    obtain rfl := List.map_eq_nil_iff.1 e
    exact ⟨[], rfl, rfl, h.symm⟩
  | c :: cs, v, S', T', h, e => by
    rw [pairCups] at e
    obtain ⟨v, v', rfl, e₁, e₂⟩ := List.map_eq_append_iff.1 e
    obtain ⟨z, rfl, hz⟩ := List.map_eq_singleton_iff.1 e₂
    obtain ⟨l, ⟨c', o⟩, r, rfl, hl, hc, -⟩ := exists_of_mapColours_eq_cup hz
    obtain rfl := List.map_eq_nil_iff.1 hl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
    obtain ⟨M, h₁, h₂, h₃⟩ := isPath_append_iff.1 h
    obtain ⟨cs', rfl, rfl, rfl⟩ := exists_pairCups_of_map h₁ e₁
    obtain rfl : r = redPairs cs' ++ S' := by simpa [Slice.src, Generator.src] using h₂
    exact ⟨c' :: cs', rfl, rfl, by
      simpa [IsPath, Slice.tgt, Generator.tgt, redPairs, TangleEnd.flip] using h₃.symm⟩

/-- **The lifts of a cut word** are cut words. -/
theorem exists_closeUp_of_map {c : κ} {cs : List κ} {w : List (Slice κ Coupon)}
    (hw : IsPath (redPairs cs ++ [(c, true)]) w [(c, true)]) {v : SlicedTangle κ' Coupon' [] []}
    (hv : v.slices.map (Slice.mapColours f g) = (SlicedTangle.closeUp
      ⟨pairCups cs [(c, true)] ++ w, (isPath_pairCups _ _).append hw⟩).slices) :
    ∃ (c' : κ') (cs' : List κ') (w' : List (Slice κ' Coupon'))
      (hw' : IsPath (redPairs cs' ++ [(c', true)]) w' [(c', true)]),
      f c' = c ∧ cs'.map f = cs ∧ w'.map (Slice.mapColours f g) = w ∧ v = SlicedTangle.closeUp
        ⟨pairCups cs' [(c', true)] ++ w', (isPath_pairCups _ _).append hw'⟩ := by
  obtain ⟨v, h⟩ := v
  rw [slices_closeUp_pairCups hw] at hv
  obtain ⟨x, v₁, rfl, hx, hv₁⟩ := List.map_eq_cons_iff.1 hv
  obtain ⟨l, ⟨c', o⟩, r, rfl, hl, hc', hr⟩ := exists_of_mapColours_eq_cup hx
  obtain rfl := List.map_eq_nil_iff.1 hl
  obtain rfl := List.map_eq_nil_iff.1 hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc'
  obtain ⟨v₂, v₃, rfl, h₂, h₃⟩ := List.map_eq_append_iff.1 hv₁
  obtain ⟨v₃, v₄, rfl, h₅, h₄⟩ := List.map_eq_append_iff.1 h₃
  obtain ⟨z, rfl, hz⟩ := List.map_eq_singleton_iff.1 h₄
  obtain ⟨l, ⟨c₂, o⟩, r, rfl, hl, hc₂, hr⟩ := exists_of_mapColours_eq_cap hz
  obtain rfl := List.map_eq_nil_iff.1 hl
  obtain rfl := List.map_eq_nil_iff.1 hr
  obtain ⟨-, rfl⟩ := Prod.mk.inj hc₂
  obtain ⟨M, p₂, p₃⟩ := isPath_append_iff.1 h.2
  obtain ⟨N, p₃, p₄⟩ := isPath_append_iff.1 p₃
  obtain ⟨cs', rfl, rfl, rfl⟩ := exists_pairCups_of_map p₂ h₂
  obtain ⟨w', t, hw', rfl, rfl, rfl⟩ := exists_lift_of_whisker (f := f) (g := g) hw []
    [(f c', false)] p₃ h₅ (l₁ := []) (s₁ := redPairs cs' ++ [(c', true)]) (r₁ := [(c', false)])
    (by simp [Slice.tgt, Generator.tgt, TangleEnd.flip]) rfl (by simp [map_redPairs]) rfl
  obtain ⟨rfl, e⟩ : t = [(c₂, true)] ∧ c₂ = c' := by
    have e : [(c₂, true)] ++ [(c₂, false)] = t ++ [(c', false)] := by
      simpa [Slice.src, Generator.src, TangleEnd.flip] using p₄.1
    obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl
    exact ⟨e₁.symm, by simpa using e₂⟩
  subst e
  refine ⟨_, cs', w', hw', rfl, rfl, rfl, SlicedTangle.ext ?_⟩
  simp [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator,
    map_whisker_pairCups, TangleEnd.flip, Slice.tgt, Generator.tgt]

end DGGPR
