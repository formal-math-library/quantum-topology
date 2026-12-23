/-
Chains of moves on a few strands of a knot diagram.
-/
import Canon.JonesUnknot.Proofs.FewCrossings.PassMove.SweptStart

/-!
# Chains of moves on a few strands

The moves of Gauss diagrams only look at neighbouring visits. A chain of moves among the crossings
of a few pieces of strands can therefore be tested on the rows of visits of these pieces, whatever
the rest of the diagram is.

## Main results

* `RefinedNotions.PassMove.IsOfWord.isVirtuallyEquivalent_of_run`: a chain that passes the test can be
  made in every diagram that contains the rows.
-/

open Canon
open Equiv (swap)
open Function (Injective injective_id)

namespace RefinedNotions.PassMove

/-- One move of a chain: a third move, a second move or a first move. -/
inductive Move (κ : Type*)
  | slide (tm tb mb : κ)
  | cancel (i j : κ)
  | untwist (i : κ)

namespace Move

variable {κ : Type*}

/-- The crossings that a move takes away. -/
def dropped : Move κ → List κ
  | slide _ _ _ => []
  | cancel i j => [i, j]
  | untwist i => [i]

variable [DecidableEq κ]

/-- Whether the visit `v` is followed by `w` in one of the rows. -/
def follows (R : List (List (κ × Bool))) (v w : κ × Bool) : Bool :=
  R.any fun u => decide ([v, w] <:+: u)

/-- Whether the moves can be made one after the other, where `s` gives the signs of the crossings
and `R` the rows of visits. After a third move at most one of its crossings may stay until the
end. -/
def run (s : κ → Bool) : List (Move κ) → List (List (κ × Bool)) → Bool
  | [], _ => true
  | slide tm tb mb :: ms, R =>
    let oT := follows R (tm, true) (tb, true)
    let oM := follows R (tm, false) (mb, true)
    let oB := follows R (tb, false) (mb, false)
    tm != tb && tb != mb && tm != mb &&
      (oT || follows R (tb, true) (tm, true)) && (oM || follows R (mb, true) (tm, false)) &&
      (oB || follows R (mb, false) (tb, false)) &&
      ((oM == oB) == (s tm == s tb)) && ((oT == oM) == (s tb == s mb)) &&
      decide (tm ∈ ms.flatMap dropped ∨ tb ∈ ms.flatMap dropped) &&
      decide (tm ∈ ms.flatMap dropped ∨ mb ∈ ms.flatMap dropped) &&
      decide (tb ∈ ms.flatMap dropped ∨ mb ∈ ms.flatMap dropped) &&
      run s ms (R.map (List.map (PassMove.slide tm tb mb)))
  | cancel i j :: ms, R =>
    s i != s j && (follows R (i, true) (j, true) || follows R (j, true) (i, true)) &&
      (follows R (i, false) (j, false) || follows R (j, false) (i, false)) &&
      run s ms (R.map (List.filter fun v => v.1 ∉ [i, j]))
  | untwist i :: ms, R =>
    (follows R (i, true) (i, false) || follows R (i, false) (i, true)) &&
      run s ms (R.map (List.filter fun v => v.1 ∉ [i]))

end Move

variable {ι κ : Type*} [DecidableEq κ] {G H : GaussDiagram} {l : List (ι × Bool)} {s : ι → Bool}
  {e : Fin G.numArrows → ι} {e' : Fin H.numArrows → ι} {f : κ → ι} {R : List (List (κ × Bool))}

/-- Visits that follow one another in a row do so in the word. -/
theorem infix_of_follows (hR : ∀ u ∈ R, u.map (Prod.map f id) <:+: l) {v w : κ × Bool}
    (h : Move.follows R v w = true) : [Prod.map f id v, Prod.map f id w] <:+: l := by
  obtain ⟨u, hu, h⟩ := List.any_eq_true.1 h
  exact ((of_decide_eq_true h).map (Prod.map f id)).trans (hR u hu)

variable [DecidableEq ι]

/-- An exchange of neighbours of which at most one stays is not seen. -/
theorem filter_map_swap_of_or {α : Type*} [DecidableEq α] {l : List α} {a b : α} (hl : l.Nodup)
    {o : Bool} (h : (if o then [a, b] else [b, a]) <:+: l) {q : α → Bool}
    (hq : q a = false ∨ q b = false) : (l.map (swap a b)).filter q = l.filter q := by
  rcases hq with hq | hq
  · exact filter_map_swap hl h hq
  · rw [Equiv.swap_comm]
    exact filter_map_swap (o := !o) hl (by cases o <;> exact h) hq

/-- A third move is not seen when at most one of its crossings stays. -/
theorem filter_map_slide_of_or (hl : l.Nodup)
    {tm tb mb : ι} (h₁ : tm ≠ tb) (h₂ : tb ≠ mb) (h₃ : tm ≠ mb) {oT oM oB : Bool}
    (hT : (if oT then [(tm, true), (tb, true)] else [(tb, true), (tm, true)]) <:+: l)
    (hM : (if oM then [(tm, false), (mb, true)] else [(mb, true), (tm, false)]) <:+: l)
    (hB : (if oB then [(tb, false), (mb, false)] else [(mb, false), (tb, false)]) <:+: l)
    {p : ι → Bool} (k₁ : p tm = false ∨ p tb = false) (k₂ : p tm = false ∨ p mb = false)
    (k₃ : p tb = false ∨ p mb = false) :
    (l.map (slide tm tb mb)).filter (fun v => p v.1) = l.filter fun v => p v.1 := by
  have hl₁ := hl.map (swap (tb, false) (mb, false)).injective
  have hl₂ := hl₁.map (swap (tm, false) (mb, true)).injective
  have hM' := hM.map (swap (tb, false) (mb, false))
  have hT' := (hT.map (swap (tb, false) (mb, false))).map (swap (tm, false) (mb, true))
  rw [slide, Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, ← List.map_map, ← List.map_map,
    filter_map_swap_of_or (o := oT) hl₂ ?_ k₁, filter_map_swap_of_or (o := oM) hl₁ ?_ k₂,
    filter_map_swap_of_or (o := oB) hl hB k₃]
  · convert hM' using 1
    cases oM <;> simp [Equiv.swap_apply_def, h₁, h₃]
  · convert hT' using 1
    cases oT <;> simp [Equiv.swap_apply_def, h₂, h₃]

/-- A third move of named crossings is one of their names. -/
theorem slide_map (hf : Injective f) (tm tb mb : κ) (v : κ × Bool) :
    slide (f tm) (f tb) (f mb) (Prod.map f id v) = Prod.map f id (slide tm tb mb v) := by
  have hinj : Injective (Prod.map f (id : Bool → Bool)) := hf.prodMap injective_id
  show swap (f tm, true) (f tb, true) (swap (f tm, false) (f mb, true)
      (swap (f tb, false) (f mb, false) (Prod.map f id v))) =
    Prod.map f id (swap (tm, true) (tb, true) (swap (tm, false) (mb, true)
      (swap (tb, false) (mb, false) v)))
  rw [hinj.map_swap, hinj.map_swap, hinj.map_swap]
  rfl

/-- The diagram of a word without some crossings. -/
theorem IsOfWord.exists_filter (hG : IsOfWord G l s e) (p : ι → Bool) :
    ∃ (K : GaussDiagram) (e'' : _), IsOfWord K (l.filter fun v => p v.1) s e'' := by
  obtain ⟨K, e'', hK, -⟩ := exists_isOfWord (l := l.filter fun v => p v.1) (hG.nodup.filter _)
    (fun v hv => by
      obtain ⟨hv, hv'⟩ := List.mem_filter.1 hv
      exact List.mem_filter.2 ⟨(hG.mem_iff _).2 ((hG.mem_iff v).1 hv), hv'⟩) s
  exact ⟨K, e'', hK⟩

/-- The rows after some crossings are taken away. -/
theorem infix_filter (hf : Injective f) (hR : ∀ u ∈ R, u.map (Prod.map f id) <:+: l) (d : List κ) :
    ∀ u ∈ R.map (List.filter fun v => v.1 ∉ d),
      u.map (Prod.map f id) <:+: l.filter fun v => v.1 ∉ d.map f := by
  rintro _ hu'
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hu'
  convert (hR u hu).filter fun v => v.1 ∉ d.map f using 1
  rw [List.filter_map]
  congr 2
  funext v
  exact decide_eq_decide.2 (not_congr (List.mem_map_of_injective hf).symm)

/-- **A chain of moves on a few strands.** -/
theorem IsOfWord.isVirtuallyEquivalent_of_run (hf : Injective f) {ms : List (Move κ)}
    (hr : Move.run (s ∘ f) ms R = true) (hG : IsOfWord G l s e)
    (hR : ∀ u ∈ R, u.map (Prod.map f id) <:+: l)
    (hH : IsOfWord H (l.filter fun v => v.1 ∉ (ms.flatMap Move.dropped).map f) s e') :
    G.IsVirtuallyEquivalent H := by
  induction ms generalizing G l R with
  | nil =>
    refine .rel _ _ (.inl (hG.isIso (e' := e') ?_))
    simpa using hH
  | cons m ms ih =>
    have hcomp : ∀ d : List κ, (l.filter fun v => v.1 ∉ d.map f).filter
        (fun v => v.1 ∉ (ms.flatMap Move.dropped).map f) =
        l.filter fun v => v.1 ∉ (d ++ ms.flatMap Move.dropped).map f := fun d => by
      rw [List.filter_filter]
      congr 1
      funext v
      rw [← Bool.decide_and, decide_eq_decide, List.map_append, List.mem_append, not_or, and_comm]
    cases m with
    | slide tm tb mb =>
      simp only [Move.run, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq,
        Function.comp_apply] at hr
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, hT⟩, hM⟩, hB⟩, hs₁⟩, hs₂⟩, k₁⟩, k₂⟩, k₃⟩, hr⟩ := hr
      have key : ∀ {v w : κ × Bool}, (Move.follows R v w || Move.follows R w v) = true →
          (if Move.follows R v w then [Prod.map f id v, Prod.map f id w] else
            [Prod.map f id w, Prod.map f id v]) <:+: l := fun {v w} h => by
        cases hvw : Move.follows R v w
        · rw [hvw, Bool.false_or] at h
          exact infix_of_follows hR h
        · exact infix_of_follows hR hvw
      have hT' := key hT
      have hM' := key hM
      have hB' := key hB
      obtain ⟨K, e'', hK, hKw⟩ := hG.exists_isThirdMove (hf.ne h₁) (hf.ne h₂) (hf.ne h₃) hT' hM' hB'
        (by simpa using hs₁) (by simpa using hs₂)
      refine .trans _ K _ (.rel _ _ (.inr (.inr (.inr hK)))) (ih hr hKw ?_ ?_)
      · intro _ hu'
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hu'
        convert (hR u hu).map (slide (f tm) (f tb) (f mb)) using 1
        rw [List.map_map, List.map_map]
        exact List.map_congr_left fun v _ => (slide_map hf tm tb mb v).symm
      · have hd : ∀ {i j : κ}, i ∈ ms.flatMap Move.dropped ∨ j ∈ ms.flatMap Move.dropped →
            decide (f i ∉ (ms.flatMap Move.dropped).map f) = false ∨
              decide (f j ∉ (ms.flatMap Move.dropped).map f) = false := fun {i j} h =>
          h.imp (fun h => decide_eq_false (not_not.2 (List.mem_map_of_mem h))) fun h =>
            decide_eq_false (not_not.2 (List.mem_map_of_mem h))
        rw [filter_map_slide_of_or (p := fun i => i ∉ (ms.flatMap Move.dropped).map f) hG.nodup
          (hf.ne h₁) (hf.ne h₂) (hf.ne h₃) hT' hM' hB' (hd k₁) (hd k₂) (hd k₃)]
        exact hH
    | cancel i j =>
      simp only [Move.run, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
        Function.comp_apply] at hr
      obtain ⟨⟨⟨hs, hT⟩, hB⟩, hr⟩ := hr
      obtain ⟨K, e'', hK⟩ := hG.exists_filter fun k => k ∉ [i, j].map f
      refine .trans _ K _ (.rel _ _ (.inr (.inr (.inl (hG.isSecondMove (i := f i) (j := f j)
        (p := fun k => k ∉ [i, j].map f) hK ?_ hs ?_)))))
        (ih hr hK (infix_filter hf hR _) ?_)
      · simp [or_iff_not_imp_left]
      · rintro (_ | _)
        exacts [hB.imp (infix_of_follows hR) (infix_of_follows hR),
          hT.imp (infix_of_follows hR) (infix_of_follows hR)]
      · rw [hcomp]
        exact hH
    | untwist i =>
      simp only [Move.run, Bool.and_eq_true, Bool.or_eq_true] at hr
      obtain ⟨h, hr⟩ := hr
      obtain ⟨K, e'', hK⟩ := hG.exists_filter fun k => k ∉ [i].map f
      refine .trans _ K _ (.rel _ _ (.inr (.inl ?_))) (ih hr hK (infix_filter hf hR _) ?_)
      · rcases h with h | h
        · have := infix_of_follows hR h
          exact hG.isFirstMove (i := f i) (b := true) (p := fun k => k ∉ [i].map f) hK (by simp)
            (this.subset (by simp)) (formPerm_eq_of_infix hG.nodup this)
        · have := infix_of_follows hR h
          exact hG.isFirstMove (i := f i) (b := false) (p := fun k => k ∉ [i].map f) hK (by simp)
            (this.subset (by simp)) (formPerm_eq_of_infix hG.nodup this)
      · rw [hcomp]
        exact hH

end RefinedNotions.PassMove
