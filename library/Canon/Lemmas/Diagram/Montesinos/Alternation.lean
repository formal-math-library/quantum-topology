/-
When a reduced Montesinos diagram is alternating.
-/
import Canon.Diagram.Alternating
import Canon.Lemmas.Diagram.Montesinos.Closure

/-!
# Alternation of reduced Montesinos diagrams

The darts of a band drawing have a checkerboard: it changes along every arc, it is the passage
over or under at the crossings, reversed if all overcrossing strands have negative slope, and its
values at the four ends do not depend on the bands.  Hence an arc of a Montesinos drawing joins
an overpass to an underpass exactly if its two crossings belong to slopes of one sign, and the
drawing, being connected, is alternating exactly if all slopes have one sign.

## Main definitions

* `Diagram.Montesinos.HasPattern T e w`: the checkerboard with values `e` at the ends.

## Main results

* `FurtherTheory.IsReducedMontesinos.isAlternating_iff`
-/

namespace Diagram.Montesinos

open Sum (inl inr)

variable {T S : TangleB.PD 2 2}

/-- Whether the strand through the dart `i` is on top, that of the odd darts being so if `b`. -/
def overDart (b : Bool) (i : ZMod 4) : Bool :=
  decide (i = 1 ∨ i = 3) == b

/-- The darts have a function that changes along every arc, has the values `e` at the ends and
is, at each crossing `c`, being on top, reversed if `w c` is true. -/
def HasPattern (T : TangleB.PD 2 2) (e : Fin 2 ⊕ Fin 2 → Bool)
    (w : Fin T.numCrossings → Bool) : Prop :=
  ∃ F : T.Dart → Bool, (∀ x, F (T.edge x) = !F x) ∧
    (∀ c i, F (inl (c, i)) = (overDart (T.oddOver c) i ^^ w c)) ∧ ∀ z, F (inr z) = e z

/-- The values at the ends of every band drawing: true at NW and SE. -/
def checkEnds : Fin 2 ⊕ Fin 2 → Bool :=
  Sum.elim ![false, true] ![true, false]

/-- A function that changes along a pairing and differs at `a` and `b` changes along the pairing
with `a`, `b` cut out. -/
theorem not_apply_detach {α : Type*} [DecidableEq α] {e : α → α} {a b : α} {g : α → Bool}
    (hg : ∀ x, g (e x) = !g x) (hab : g a = !g b) (x : α) : g (detach e a b x) = !g x := by
  have hs : ∀ y, g (Equiv.swap a (e b) y) = g y := by
    intro y
    by_cases h₁ : y = a
    · rw [h₁, Equiv.swap_apply_left, hg, hab]
    by_cases h₂ : y = e b
    · rw [h₂, Equiv.swap_apply_right, hg, hab]
    rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  rw [detach, hs, hg, hs]

section AddCrossing

variable {κ : ZMod 4 → ZMod 4} {hκ : ∀ i, κ (κ i) = i} {hκ' : ∀ i, κ i ≠ i}
  {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4} {pos : Bool} {hP}

/-- A checkerboard extends over a new crossing. -/
theorem HasPattern.addCrossing {e : Fin 2 ⊕ Fin 2 → Bool} {v : Bool}
    (h : HasPattern T e fun _ => v) (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂)
    (hcov : ∀ i, i = i₁ ∨ i = i₂ ∨ i = κ i₁ ∨ i = κ i₂)
    (h₁ : (overDart pos (κ i₁) ^^ v) = e b₁) (h₂ : (overDart pos (κ i₂) ^^ v) = e b₂)
    (h₁' : e b₁ = !(overDart pos i₁ ^^ v)) (h₂' : e b₂ = !(overDart pos i₂ ^^ v)) :
    HasPattern (Diagram.addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) e fun _ => v := by
  obtain ⟨f, hf, hc, hz⟩ := h
  obtain ⟨K, hK, hKs, hKo, hK₁, hK₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge T.edge_edge T.edge_ne hκ hκ' hb hi hκi
  let A := Diagram.addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP
  let F : A.Dart → Bool := Sum.elim (fun d => overDart (A.oddOver d.1) d.2 ^^ v) e
  have hlast : ∀ i, F (inl (Fin.last _, i)) = (overDart pos i ^^ v) := fun i => by
    simp [F, A, Diagram.addCrossing]
  have hFK : ∀ x, F (K x) = f x := by
    rintro (⟨c, i⟩ | z)
    · refine (congrArg F (hKs c i)).trans (Eq.trans ?_ (hc c i).symm)
      simp [F, A, Diagram.addCrossing]
    · by_cases hz₁ : z = b₁
      · rw [hz₁]
        exact (congrArg F hK₁).trans ((hlast _).trans (h₁.trans (hz _).symm))
      by_cases hz₂ : z = b₂
      · rw [hz₂]
        exact (congrArg F hK₂).trans ((hlast _).trans (h₂.trans (hz _).symm))
      rw [hKo z hz₁ hz₂, hz]
      rfl
  refine ⟨F, fun x => ?_, fun c i => rfl, fun z => rfl⟩
  rcases addCrossing_cases hKs hKo hK₁ hK₂ hcov x with ⟨y, rfl⟩ | rfl | rfl | rfl | rfl
  · exact (congrArg F (hK y)).trans
      ((hFK _).trans ((hf y).trans (congrArg (!·) (hFK y).symm)))
  · exact (congrArg F hD₁).trans (h₁'.trans (congrArg (!·) (hlast i₁).symm))
  · exact (congrArg F hD₂).trans (h₂'.trans (congrArg (!·) (hlast i₂).symm))
  · refine (congrArg F ((congrArg A.edge hD₁.symm).trans (A.edge_edge _))).trans
      ((hlast i₁).trans ?_)
    exact (Bool.not_not _).symm.trans (congrArg (!·) h₁'.symm)
  · refine (congrArg F ((congrArg A.edge hD₂.symm).trans (A.edge_edge _))).trans
      ((hlast i₂).trans ?_)
    exact (Bool.not_not _).symm.trans (congrArg (!·) h₂'.symm)

end AddCrossing

/-- The crossingless tangle with horizontal arcs has the checkerboard. -/
theorem hasPattern_zeroTangle (w : Fin zeroTangle.numCrossings → Bool) :
    HasPattern zeroTangle checkEnds w := by
  refine ⟨Sum.elim (fun d => d.1.elim0) checkEnds, ?_, fun c => c.elim0, fun _ => rfl⟩
  rintro (⟨c, -⟩ | k | k)
  · exact c.elim0
  all_goals fin_cases k <;> rfl

/-- The crossingless tangle with vertical arcs has the checkerboard. -/
theorem hasPattern_inftyTangle (w : Fin inftyTangle.numCrossings → Bool) :
    HasPattern inftyTangle checkEnds w := by
  refine ⟨Sum.elim (fun d => d.1.elim0) checkEnds, ?_, fun c => c.elim0, fun _ => rfl⟩
  rintro (⟨c, -⟩ | k | k)
  · exact c.elim0
  all_goals fin_cases k <;> rfl

/-- The checkerboard extends over a twist of the sign `pos` on any of the four sides. -/
theorem HasPattern.twist {pos : Bool} (h : HasPattern T checkEnds fun _ => !pos) :
    HasPattern (hTwist pos T) checkEnds (fun _ => !pos) ∧
      HasPattern (leftTwist pos T) checkEnds (fun _ => !pos) ∧
      HasPattern (vTwist pos T) checkEnds (fun _ => !pos) ∧
      HasPattern (bottomTwist pos T) checkEnds (fun _ => !pos) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    refine h.addCrossing (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ <;>
    cases pos <;> decide

/-- **The checkerboard of a band drawing.** -/
theorem hasPattern_bandDrawing (pos : Bool) : ∀ (h : Bool) (l : List (ℕ × ℕ)),
    HasPattern (bandDrawing pos h l) checkEnds fun _ => !pos
  | true, [] => hasPattern_inftyTangle _
  | false, [] => hasPattern_zeroTangle _
  | true, _ :: l => band_induction (P := fun X => HasPattern X checkEnds fun _ => !pos)
      (fun _ hX => hX.twist.2.1) (fun _ hX => hX.twist.1) (.inl (hasPattern_bandDrawing pos false l))
  | false, _ :: l => band_induction (P := fun X => HasPattern X checkEnds fun _ => !pos)
      (fun _ hX => hX.twist.2.2.2) (fun _ hX => hX.twist.2.2.1)
      (.inl (hasPattern_bandDrawing pos true l))

/-- The checkerboards of two summands give one of the sum. -/
theorem HasPattern.tangleSum {w₁ : Fin S.numCrossings → Bool} {w₂ : Fin T.numCrossings → Bool}
    (hS : HasPattern S checkEnds w₁) (hT : HasPattern T checkEnds w₂) :
    HasPattern (Diagram.tangleSum S T) checkEnds (Fin.addCases w₁ w₂) := by
  obtain ⟨f₁, hf₁, hc₁, hz₁⟩ := hS
  obtain ⟨f₂, hf₂, hc₂, hz₂⟩ := hT
  let F : S.Dart ⊕ T.Dart → Bool := Sum.elim f₁ f₂
  have hF : ∀ y, F (Sum.map S.edge T.edge y) = !F y := by
    rintro (y | y)
    exacts [hf₁ y, hf₂ y]
  refine ⟨fun x => F (sumIncl S.numCrossings T.numCrossings x), fun x => ?_, fun c i => ?_, ?_⟩
  · show F _ = _
    rw [sumIncl_edge]
    refine not_apply_detach (fun y => not_apply_detach hF ?_ y) ?_ _
    · simp [F, hz₁, hz₂, checkEnds]
    · simp [F, hz₁, hz₂, checkEnds]
  · induction c using Fin.addCases with
    | left c => simp [F, sumIncl, oddOver_tangleSum_castAdd, hc₁]
    | right c => simp [F, sumIncl, oddOver_tangleSum_natAdd, hc₂]
  · rintro (k | k) <;> fin_cases k
    exacts [hz₁ endSW, hz₂ endSE, hz₁ endNW, hz₂ endNE]

/-- The bands of a slope that is not an integer hang together. -/
theorem isLinked_bandDrawing {q : ℚ} {l : List (ℕ × ℕ)} (h : IsConstantSignBands q l)
    (hq : q.den ≠ 1) (pos : Bool) : IsLinked (bandDrawing pos true l) := by
  obtain ⟨⟨i, j⟩, l', rfl, hl', ht, -, -⟩ := shape_of_isConstantSignBands h hq
  refine band_induction (P := IsLinked) (fun X hX => (hX.twist pos).2.1)
    (fun X hX => (hX.twist pos).1) (.inl ?_)
  cases pos
  exacts [(bandDrawing_neg_aux l' false hl' ht).1, (bandDrawing_pos_aux l' false hl' ht).1]

/-- The row of a Montesinos drawing has the checkerboard, reversed at the crossings of the
negative slopes. -/
theorem exists_pattern_row {r : List ℚ} {bs : List (List (ℕ × ℕ))}
    (hbs : List.Forall₂ IsConstantSignBands r bs) (hden : ∀ q ∈ r, q.den ≠ 1) :
    ∃ w, HasPattern ((List.zipWith (fun q l => bandDrawing (decide (0 < q)) true l) r bs).foldr
        Diagram.tangleSum zeroTangle) checkEnds w ∧
      (r ≠ [] → IsLinked ((List.zipWith (fun q l => bandDrawing (decide (0 < q)) true l) r
        bs).foldr Diagram.tangleSum zeroTangle)) ∧
      ∀ v : Bool, (∀ c, w c = v) ↔ ∀ q ∈ r, decide (0 < q) = !v := by
  induction hbs with
  | nil =>
    exact ⟨fun c => c.elim0, hasPattern_zeroTangle _, fun h => absurd rfl h,
      fun v => iff_of_true (fun c => c.elim0) (by simp)⟩
  | @cons q l r bs hq hrest ih =>
    obtain ⟨w, hw, hl, hv⟩ := ih fun q' hq' => hden q' (List.mem_cons_of_mem _ hq')
    have hX := isLinked_bandDrawing hq (hden q (List.mem_cons_self ..)) (decide (0 < q))
    simp only [List.zipWith_cons_cons, List.foldr_cons]
    refine ⟨_, (hasPattern_bandDrawing _ true l).tangleSum hw, fun _ => ?_, fun v => ?_⟩
    · by_cases hnil : r = []
      · subst hnil
        rw [List.zipWith_nil_left, List.foldr_nil, tangleSum_rightUnit]
        exact hX
      · exact hX.tangleSum (hl hnil)
    · obtain ⟨p, hp⟩ : ∃ p, (bandDrawing (decide (0 < q)) true l).edge (inr endNW) = inl p := by
        rcases h : (bandDrawing (decide (0 < q)) true l).edge (inr endNW) with p | p
        exacts [⟨p, rfl⟩, absurd h (hX.edge_ne_inr _ _)]
      rw [List.forall_mem_cons, ← hv v]
      refine ⟨fun h => ⟨?_, fun c => ?_⟩, fun h => Fin.addCases (fun c => ?_) fun c => ?_⟩
      · have := h (Fin.castAdd _ p.1)
        rw [Fin.addCases_left] at this
        rw [← this, Bool.not_not]
      · have := h (Fin.natAdd _ c)
        rwa [Fin.addCases_right] at this
      · rw [Fin.addCases_left, h.1, Bool.not_not]
      · rw [Fin.addCases_right, h.2]

/-- The numerator closure of a linked tangle with the checkerboard is alternating exactly if all
its crossings are reversed or none is. -/
theorem HasPattern.isAlternating_numerator {w : Fin T.numCrossings → Bool}
    (h : HasPattern T checkEnds w) (hT : IsLinked T) :
    (numerator T).IsAlternating ↔ ∃ v, ∀ c, w c = v := by
  obtain ⟨F, hF, hc, hz⟩ := h
  have hover : ∀ d : (numerator T).Dart, F (inl d) = ((numerator T).isOver d ^^ w d.1) :=
    fun ⟨c, i⟩ => (hc c i).trans <| congrArg (· ^^ w c)
      ((congrArg (decide (i = 1 ∨ i = 3) == ·) (oddOver_numerator T c)).symm.trans
        ((numerator T).isOver_eq c i).symm)
  have hedge : ∀ d, F (inl ((numerator T).edge d)) = !F (inl d) := fun d => by
    rw [inl_edge_numerator]
    refine not_apply_detach (fun y => not_apply_detach hF ?_ y) ?_ _ <;> simp [hz, checkEnds]
  have key : ∀ d, (numerator T).isOver ((numerator T).edge d) = !(numerator T).isOver d ↔
      w ((numerator T).edge d).1 = w d.1 := by
    intro d
    have := hedge d
    rw [hover, hover] at this
    revert this
    cases (numerator T).isOver ((numerator T).edge d) <;> cases (numerator T).isOver d <;>
      cases w ((numerator T).edge d).1 <;> cases w d.1 <;> decide
  refine (forall_congr' key).trans ⟨fun h => ?_, fun ⟨v, hv⟩ d => (hv _).trans (hv _).symm⟩
  obtain ⟨g', h₁, -, -, h₄⟩ := exists_extend_numerator T false (fun d => w d.1) h
  obtain ⟨p, hp⟩ : ∃ p, T.edge (inr endNW) = inl p := by
    rcases h : T.edge (inr endNW) with p | p
    exacts [⟨p, rfl⟩, absurd h (hT.edge_ne_inr _ _)]
  exact ⟨w p.1, fun c => (h₄ (c, 0)).symm.trans ((hT.eq_of_invariant g' h₁
    (fun c i => (h₄ (c, i)).trans (h₄ (c, 0)).symm) _ _).trans (h₄ (p.1, 0)))⟩

end Diagram.Montesinos

namespace FurtherTheory

open Diagram Diagram.Montesinos

/-- **A reduced Montesinos diagram is alternating exactly if all its slopes have one sign.** -/
theorem IsReducedMontesinos.isAlternating_iff {P : PD} {r : List ℚ}
    (h : IsReducedMontesinos P r) :
    P.IsAlternating ↔ (∀ q ∈ r, 0 < q) ∨ ∀ q ∈ r, q < 0 := by
  have hlen := h.three_le_length
  have hden := h.den_ne_one
  obtain ⟨bs, hbs, hiso⟩ := h.exists_drawing
  obtain ⟨e, rot, hvia⟩ := (PD.iso_iff _ _).1 hiso
  obtain ⟨w, hw, hl, hv⟩ := exists_pattern_row hbs hden
  have hne : r ≠ [] := fun h => by simp [h] at hlen
  have halt : P.IsAlternating ↔ (montesinosDrawing r bs).IsAlternating := by
    refine hvia.dartEquiv.surjective.forall.trans (forall_congr' fun d => ?_)
    rw [hvia.edge_dartEquiv, hvia.isOver_dartEquiv, hvia.isOver_dartEquiv]
  refine halt.trans ((hw.isAlternating_numerator (hl hne)).trans ?_)
  simp only [hv, Bool.exists_bool, Bool.not_false, Bool.not_true, decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt]
  refine or_congr Iff.rfl (forall₂_congr fun q hq => ⟨fun h => h.lt_of_ne ?_, le_of_lt⟩)
  rintro rfl
  exact hden 0 hq rfl

end FurtherTheory
