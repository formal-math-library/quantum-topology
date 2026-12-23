import Canon.Bridge.Proofs.Diagram.ClosureLinkPresentation

/-!
# Arcs of given colours at the bottom of a diagram

A minimum of a sliced diagram can be carried below all other events and turned in either direction.
So a diagram that puts in each of some colours is isotopic to one that starts with one arc of each
of these colours, in any order and with the directions of the arcs below a bottom tangle.

## Main results

* `Checks.BottomTangle.exists_lowered_arcs`
-/

open Canon Canon.SlicedTangle Canon.BottomTangleDiagram

namespace Checks.BottomTangle

universe u

variable {κ : Type u} {s t : List (TangleEnd κ)} {v : List (Slice κ (NoCoupon κ))}

/-- A minimum at the right of the line moves below a slice. -/
theorem wordIsotopic_cup_below (x : Slice κ (NoCoupon κ)) (a : TangleEnd κ) :
    WordIsotopic x.src (x.tgt ++ [a, a.flip]) [x, ⟨x.tgt, .cup a, []⟩]
      [⟨x.src, .cup a, []⟩, x.whisker [] [a, a.flip]] := by
  simpa [Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt] using
    wordIsotopic_slice_comm x (⟨[], .cup a, []⟩ : Slice κ (NoCoupon κ)) []

/-- A minimum is one at the right of the line, carried to its place. -/
theorem exists_wordIsotopic_cup (a : TangleEnd κ) (l r : List (TangleEnd κ)) :
    ∃ u : List (Slice κ (NoCoupon κ)), IsPath (l ++ r ++ [a, a.flip]) u (l ++ ([a, a.flip] ++ r)) ∧
      WordIsotopic (l ++ r) (l ++ ([a, a.flip] ++ r)) [⟨l, .cup a, r⟩]
        (⟨l ++ r, .cup a, []⟩ :: u) := by
  have hc : IsPath [] [(⟨[], .cup a, []⟩ : Slice κ (NoCoupon κ))] [a, a.flip] := ⟨rfl, rfl⟩
  have h := ((wordIsotopic_braidWord_natural_right true r hc).symm.whisker l []).cast
    (s' := l ++ r) (t' := l ++ ([a, a.flip] ++ r)) (by simp) (by simp)
  refine ⟨(braidWord true r [a, a.flip]).map (Slice.whisker · l []), ?_, ?_⟩
  · simpa using (isPath_braidWord true r [a, a.flip]).whisker l []
  · simpa [Slice.whisker] using h

/-- A minimum in either direction is one at the right of the line with its left end downwards,
followed by a word. -/
theorem exists_wordIsotopic_cup_down (a : TangleEnd κ) (l r : List (TangleEnd κ)) :
    ∃ u : List (Slice κ (NoCoupon κ)),
      IsPath (l ++ r ++ [(a.1, false), (a.1, true)]) u (l ++ ([a, a.flip] ++ r)) ∧
      WordIsotopic (l ++ r) (l ++ ([a, a.flip] ++ r)) [⟨l, .cup a, r⟩]
        (⟨l ++ r, .cup (a.1, false), []⟩ :: u) := by
  obtain ⟨k, b⟩ := a
  cases b
  · exact exists_wordIsotopic_cup (k, false) l r
  -- a zigzag above the minimum has a minimum in the other direction
  obtain ⟨u, hu, h⟩ := exists_wordIsotopic_cup (k, false) (l ++ [(k, true)]) ((k, false) :: r)
  have hx : IsPath (l ++ r) [(⟨l, .cup (k, true), r⟩ : Slice κ (NoCoupon κ))]
      (l ++ [(k, true)] ++ (k, false) :: r) :=
    ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt, TangleEnd.flip]⟩
  have hy : IsPath
      (l ++ [(k, true)] ++ ([(k, false), TangleEnd.flip (k, false)] ++ (k, false) :: r))
      [(⟨l ++ [(k, true)] ++ [(k, false)], .cap (TangleEnd.flip (k, false)), r⟩ :
        Slice κ (NoCoupon κ))] (l ++ [(k, true)] ++ (k, false) :: r) :=
    ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt]⟩
  have h₁ := (wordIsotopic_cup_cap_right (Coupon := NoCoupon κ) (k, false) (l ++ [(k, true)])
    r).symm.appendLeft hx
  have h₂ := (h.appendRight hy).appendLeft hx
  have h₃ := ((wordIsotopic_cup_below
    (⟨l, .cup (k, true), r⟩ : Slice κ (NoCoupon κ)) (k, false)).cast (s' := l ++ r)
    (t' := l ++ [(k, true)] ++ (k, false) :: r ++ [(k, false), (k, true)])
    (by simp [Slice.src, Generator.src])
    (by simp [Slice.tgt, Generator.tgt, TangleEnd.flip])).appendRight (hu.append hy)
  refine ⟨⟨l, .cup (k, true), r ++ [(k, false), (k, true)]⟩ :: (u ++
    [⟨l ++ [(k, true)] ++ [(k, false)], .cap (k, true), r⟩]), ?_, ?_⟩
  · refine ⟨by simp [Slice.src, Generator.src], ?_⟩
    simpa [Slice.tgt, Generator.tgt, TangleEnd.flip] using hu.append hy
  · simp only [List.append_nil, List.nil_append, List.cons_append, List.append_assoc, Slice.src,
      Slice.tgt, Generator.src, Generator.tgt, Slice.whisker, TangleEnd.flip, Bool.not_false,
      Bool.not_true] at h₁ h₂ h₃ ⊢
    exact h₁.trans (h₂.trans h₃)

/-- A colour that a word puts in is that of a minimum at the right of the line below it. The other
colours that the word puts in stay. -/
theorem exists_lowered {k : κ} : ∀ {v : List (Slice κ (NoCoupon κ))} {s t : List (TangleEnd κ)},
    IsPath s v t → (∀ a ∈ s, a.1 ≠ k) → (∃ x ∈ v, ∃ a ∈ x.tgt, a.1 = k) →
    ∃ v' : List (Slice κ (NoCoupon κ)), IsPath (s ++ [(k, false), (k, true)]) v' t ∧
      WordIsotopic s t v (⟨s, .cup (k, false), []⟩ :: v') ∧
      ∀ j, j ≠ k → (∀ a ∈ s, a.1 ≠ j) → (∃ x ∈ v, ∃ a ∈ x.tgt, a.1 = j) →
        ∃ x ∈ v', ∃ a ∈ x.tgt, a.1 = j
  | [], _, _, _, _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | x :: v, _, t, ⟨rfl, hv⟩, hs, hk => by
    have hx : IsPath x.src [x] x.tgt := ⟨rfl, rfl⟩
    by_cases hxk : ∀ a ∈ x.tgt, a.1 ≠ k
    · obtain ⟨v', hv', h, hj⟩ := exists_lowered hv hxk (by
        obtain ⟨y, hy, a, ha, h⟩ := hk
        rcases List.mem_cons.1 hy with rfl | hy
        exacts [absurd h (hxk a ha), ⟨y, hy, a, ha, h⟩])
      refine ⟨x.whisker [] [(k, false), (k, true)] :: v',
        ⟨by simp [Slice.src_whisker], by simpa [Slice.tgt_whisker] using hv'⟩, ?_, ?_⟩
      · exact (h.appendLeft hx).trans ((wordIsotopic_cup_below x (k, false)).appendRight hv')
      · intro j hjk hjs hjv
        by_cases hxj : ∃ a ∈ x.tgt, a.1 = j
        · obtain ⟨a, ha, h⟩ := hxj
          exact ⟨_, List.mem_cons_self, a, by simp [Slice.tgt_whisker, ha], h⟩
        · push Not at hxj
          obtain ⟨y, hy, a, ha, hya⟩ := hjv
          rcases List.mem_cons.1 hy with rfl | hy
          · exact absurd hya (hxj a ha)
          · obtain ⟨z, hz, hzj⟩ := hj j hjk hxj ⟨y, hy, a, ha, hya⟩
            exact ⟨z, List.mem_cons_of_mem _ hz, hzj⟩
    · push Not at hxk
      obtain ⟨b, hb, hbk⟩ := hxk
      obtain ⟨l, g, r⟩ := x
      cases g with
      | coupon box => exact nomatch box
      | crossing a c o =>
        refine absurd hbk (hs b ?_)
        simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt] at hb ⊢
        tauto
      | cap a =>
        refine absurd hbk (hs b ?_)
        simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt] at hb ⊢
        tauto
      | cup a =>
        have hends : ∀ e ∈ (⟨l, .cup a, r⟩ : Slice κ (NoCoupon κ)).tgt,
            e ∈ (⟨l, .cup a, r⟩ : Slice κ (NoCoupon κ)).src ∨ e.1 = a.1 := fun e he => by
          simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt] at he ⊢
          rcases he with he | rfl | rfl | he <;> simp [TangleEnd.flip, *]
        obtain rfl : a.1 = k := by
          rcases hends b hb with h | h
          exacts [absurd hbk (hs b h), h.symm.trans hbk]
        obtain ⟨u, hu, h⟩ := exists_wordIsotopic_cup_down a l r
        refine ⟨u ++ v, hu.append hv, h.appendRight hv, fun j hjk hjs hjv => ?_⟩
        obtain ⟨y, hy, e, he, hye⟩ := hjv
        rcases List.mem_cons.1 hy with rfl | hy
        · rcases hends e he with h | h
          exacts [absurd hye (hjs e h), absurd (hye.symm.trans h) hjk]
        · exact ⟨y, List.mem_append_right _ hy, e, he, hye⟩

/-- Colours that a word puts in are those of arcs side by side at the right of the line below it,
in any order. -/
theorem exists_lowered_arcs : ∀ {n : ℕ} {c : Fin n → κ}, Function.Injective c →
    ∀ {v : List (Slice κ (NoCoupon κ))} {s t : List (TangleEnd κ)}, IsPath s v t →
    (∀ i, ∀ a ∈ s, a.1 ≠ c i) → (∀ i, ∃ x ∈ v, ∃ a ∈ x.tgt, a.1 = c i) →
    ∃ v' : List (Slice κ (NoCoupon κ)), IsPath (s ++ pairEnds c) v' t ∧
      WordIsotopic s t v ((colouredArcs c 0).map (Slice.whisker · s []) ++ v')
  | 0, c, _, v, s, t, hv, _, _ =>
    ⟨v, by simpa [pairEnds] using hv, by simpa [colouredArcs] using WordIsotopic.refl hv⟩
  | n + 1, c, hc, v, s, t, hv, hs, hk => by
    obtain ⟨v₁, hv₁, h₁, hj⟩ := exists_lowered hv (hs 0) (hk 0)
    obtain ⟨v', hv', h'⟩ := exists_lowered_arcs (c := fun i => c i.succ)
      (fun i j h => Fin.succ_injective _ (hc h)) hv₁ (fun i a ha => by
        rcases List.mem_append.1 ha with ha | ha
        · exact hs i.succ a ha
        · have : a.1 = c 0 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl <;> rfl
          rw [this]
          exact hc.ne (Fin.succ_ne_zero i).symm)
      fun i => hj _ (hc.ne (Fin.succ_ne_zero i)) (hs i.succ) (hk i.succ)
    refine ⟨v', by simpa [pairEnds] using hv', h₁.trans ?_⟩
    have hcup : IsPath s [(⟨s, .cup (c 0, false), []⟩ : Slice κ (NoCoupon κ))]
        (s ++ [(c 0, false), (c 0, true)]) :=
      ⟨by simp [Slice.src, Generator.src], by simp [IsPath, Slice.tgt, Generator.tgt,
        TangleEnd.flip]⟩
    have h := h'.appendLeft hcup
    simpa [colouredArcs, colouredArc, Slice.whisker, Function.comp_def, Pi.zero_def] using h

end Checks.BottomTangle
