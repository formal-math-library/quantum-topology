/-
Braids of four strands on two minima as unoriented words.
-/
import Canon.Bridge.Proofs.Knot.BridgePlat.Moves
import Canon.Bridge.Proofs.Montesinos.WordLinks
import Canon.Lemmas.GroupTheory.PlatStabiliser

/-!
# Braids on two minima

A braid of four strands on two minima side by side is a tangle.  Equal braids give isotopic
tangles, and the braids that change no such tangle when put below form a subgroup; the turning of
either minimum and the slides of one minimum over the other put `σ₀`, `σ₂`, `σ₁σ₀σ₂σ₁` and
`σ₁σ₂σ₂σ₁` into it.

## Main definitions

* `Canon.UnorientedWord.platOf`: the word of a braid word on two minima.
* `Canon.UnorientedWord.platStabiliser`

## Main results

* `Canon.UnorientedWord.same_platOf`: equal braids give the same tangle.
* `Canon.UnorientedWord.mem_platStabiliser`
-/

namespace Canon.UnorientedWord

open SlicedTangle BraidGroup Generator

/-- Two minima side by side. -/
def sideCups : List UnorientedSlice := [⟨0, .cup, 0⟩, ⟨2, .cup, 0⟩]

/-- Two nested minima. -/
def nestedCups : List UnorientedSlice := [⟨0, .cup, 0⟩, ⟨1, .cup, 1⟩]

/-- The crossings of a braid word of four strands, the first letter on top. -/
def letters : BraidWord 4 → List UnorientedSlice
  | [] => []
  | l :: w => letters w ++ [⟨l.1, .crossing l.2, 2 - l.1⟩]

/-- A braid word of four strands on two minima side by side. -/
def platOf (w : BraidWord 4) : List UnorientedSlice := sideCups ++ letters w

@[simp]
theorem letters_append : ∀ v w : BraidWord 4, letters (v ++ w) = letters w ++ letters v
  | [], w => by simp [letters]
  | l :: v, w => by simp [letters, letters_append v w]

theorem isPath_letters : ∀ w : BraidWord 4, UnorientedSlicedTangle.IsPath 4 (letters w) 4
  | [] => rfl
  | (i, o) :: w => (isPath_letters w).append ⟨by
      show (i : ℕ) + (2 + (2 - i)) = 4
      omega, by
      show (i : ℕ) + (2 + (2 - i)) = 4
      omega⟩

theorem isPath_sideCups : UnorientedSlicedTangle.IsPath 0 sideCups 4 := ⟨rfl, rfl, rfl⟩

theorem isPath_nestedCups : UnorientedSlicedTangle.IsPath 0 nestedCups 4 := ⟨rfl, rfl, rfl⟩

theorem isPath_platOf (w : BraidWord 4) : UnorientedSlicedTangle.IsPath 0 (platOf w) 4 :=
  isPath_sideCups.append (isPath_letters w)

theorem forget_crossingAt {s : List (TangleEnd Unit)} (hs : s.length = 4) (i : Fin 3) (o : Bool) :
    forget (crossingAt s i o) = [⟨i, .crossing o, 2 - i⟩] := by
  match s, hs with
  | [a, b, c, d], _ => fin_cases i <;> rfl

theorem forget_braidSlices {s : List (TangleEnd Unit)} (hs : s.length = 4) :
    ∀ w : BraidWord 4, forget (braidSlices s w) = letters w
  | [] => rfl
  | (i, o) :: w => by
    simp only [braidSlices, forget, List.map_append, letters]
    rw [show List.map _ (braidSlices s w) = letters w from forget_braidSlices hs w]
    exact congrArg _ (forget_crossingAt (by simp [hs]) i o)

/-- A lift of one crossing is the crossing of the ends there. -/
theorem eq_crossingAt {s t : List (TangleEnd Unit)} {x : Slice Unit (NoCoupon Unit)} {i : Fin 3}
    {o : Bool} (hs : s.length = 4) (hx : forget [x] = [⟨i, .crossing o, 2 - i⟩])
    (hp : IsPath s [x] t) : [x] = crossingAt s i o ∧ t = swapAt s i := by
  obtain ⟨l, x, r⟩ := x
  obtain ⟨hsrc, rfl⟩ : Slice.src ⟨l, x, r⟩ = s ∧ Slice.tgt ⟨l, x, r⟩ = t := ⟨hp.1, hp.2⟩
  simp only [forget, List.map_cons, List.map_nil, List.cons.injEq, and_true,
    Slice.forgetDirections, UnorientedSlice.mk.injEq] at hx
  obtain ⟨hl, hg, hr⟩ := hx
  cases x with
  | coupon box => exact box.elim
  | cup a => simp [Generator.forgetDirections] at hg
  | cap a => simp [Generator.forgetDirections] at hg
  | crossing a b o' =>
    obtain rfl : o' = o := by simpa [Generator.forgetDirections] using hg
    match l, r, hsrc with
    | [], [c, d], h => obtain rfl : i = 0 := Fin.ext hl.symm; subst h; exact ⟨rfl, rfl⟩
    | [c], [d], h => obtain rfl : i = 1 := Fin.ext hl.symm; subst h; exact ⟨rfl, rfl⟩
    | [c, d], [], h => obtain rfl : i = 2 := Fin.ext hl.symm; subst h; exact ⟨rfl, rfl⟩
    | [], [], _ => simp at hl hr; omega
    | [], [_], _ => simp at hl hr; omega
    | [], _ :: _ :: _ :: _, _ => simp at hl hr; omega
    | [_], [], _ => simp at hl hr; omega
    | [_], _ :: _ :: _, _ => simp at hl hr; omega
    | [_, _], _ :: _, _ => simp at hl hr; omega
    | _ :: _ :: _ :: _, _, _ => simp at hl hr; omega

/-- The only lift of a braid word with given ends below. -/
theorem eq_braidSlices : ∀ {w : BraidWord 4} {v : Oriented} {s t : List (TangleEnd Unit)},
    s.length = 4 → forget v = letters w → IsPath s v t → v = braidSlices s w ∧ t = braidEnds s w
  | [], v, s, t, _, hv, hp => by
    obtain rfl : v = [] := by simpa [letters] using hv
    exact ⟨rfl, hp.symm⟩
  | (i, o) :: w, v, s, t, hs, hv, hp => by
    obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hv
    obtain ⟨x, rfl⟩ : ∃ x, v₂ = [x] := List.length_eq_one_iff.1 (by
      simpa using congrArg List.length h₂)
    obtain ⟨u, p₁, p₂⟩ := isPath_append_iff.1 hp
    obtain ⟨rfl, rfl⟩ := eq_braidSlices hs h₁ p₁
    obtain ⟨hx, rfl⟩ := eq_crossingAt (by simp [hs]) h₂ p₂
    exact ⟨congrArg _ hx, rfl⟩

/-- A lift of two minima. -/
theorem eq_platCups {h : Bool} {v : Oriented} {t : List (TangleEnd Unit)} (hp : IsPath [] v t)
    (hv : forget v = bif h then nestedCups else sideCups) :
    ∃ a b, v = platCups h a b ∧ t = platEnds h a b := by
  obtain ⟨x, y, rfl⟩ : ∃ x y, v = [x, y] := List.length_eq_two.1 (by
    have := congrArg List.length hv
    cases h <;> simpa [sideCups, nestedCups] using this)
  obtain ⟨hx, hy, rfl⟩ : x.src = [] ∧ y.src = x.tgt ∧ y.tgt = t := ⟨hp.1, hp.2.1, hp.2.2⟩
  obtain ⟨l, x, r⟩ := x
  obtain ⟨l', y, r'⟩ := y
  cases x with
  | coupon box => exact box.elim
  | crossing a b o => cases h <;> simp [sideCups, nestedCups, Slice.forgetDirections,
      Generator.forgetDirections] at hv
  | cap a => cases h <;> simp [sideCups, nestedCups, Slice.forgetDirections,
      Generator.forgetDirections] at hv
  | cup a =>
    simp only [Slice.src, Generator.src, List.nil_append, List.append_eq_nil_iff] at hx
    obtain ⟨rfl, rfl⟩ := hx
    cases y with
    | coupon box => exact box.elim
    | crossing b c o => cases h <;> simp [sideCups, nestedCups, Slice.forgetDirections,
        Generator.forgetDirections] at hv
    | cap b => cases h <;> simp [sideCups, nestedCups, Slice.forgetDirections,
        Generator.forgetDirections] at hv
    | cup b =>
      simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt, List.nil_append] at hy
      refine ⟨a, b, ?_⟩
      cases h
      · obtain ⟨hl, hr⟩ : l'.length = 2 ∧ r'.length = 0 := by
          simpa [sideCups, Slice.forgetDirections, Generator.forgetDirections] using hv
        obtain rfl := List.length_eq_zero_iff.1 hr
        obtain rfl : l' = [a, a.flip] := by simpa using hy
        exact ⟨rfl, rfl⟩
      · obtain ⟨hl, hr⟩ : l'.length = 1 ∧ r'.length = 1 := by
          simpa [nestedCups, Slice.forgetDirections, Generator.forgetDirections] using hv
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hl
        obtain ⟨d, rfl⟩ := List.length_eq_one_iff.1 hr
        obtain ⟨rfl, rfl⟩ : c = a ∧ d = a.flip := by simpa using hy
        exact ⟨rfl, rfl⟩

/-- Braids on minima that give plainly isotopic oriented tangles whatever the directions of the
minima give lifts of one another. -/
theorem lifts_of_forall {h h' : Bool} {v v' : BraidWord 4}
    (H : ∀ a b, ∃ a₁ b₁, braidEnds (platEnds h a b) v = braidEnds (platEnds h' a₁ b₁) v' ∧
      PlainIsotopic [] (braidEnds (platEnds h a b) v)
        (platCups h a b ++ braidSlices (platEnds h a b) v)
        (platCups h' a₁ b₁ ++ braidSlices (platEnds h' a₁ b₁) v')) :
    Lifts ((bif h then nestedCups else sideCups) ++ letters v)
      ((bif h' then nestedCups else sideCups) ++ letters v') := by
  intro u t hu hf
  obtain ⟨u₁, u₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hf
  obtain ⟨s, p₁, p₂⟩ := isPath_append_iff.1 hu
  obtain ⟨a, b, rfl, rfl⟩ := eq_platCups p₁ h₁
  obtain ⟨rfl, rfl⟩ := eq_braidSlices (length_platEnds h a b) h₂ p₂
  obtain ⟨a₁, b₁, -, hiso⟩ := H a b
  refine ⟨_, ?_, hiso⟩
  simp only [forget, List.map_append]
  rw [show List.map _ (braidSlices _ v') = letters v' from
    forget_braidSlices (length_platEnds h' a₁ b₁) v']
  cases h' <;> rfl

theorem same_of_lifts {A B : List UnorientedSlice} (hA : UnorientedSlicedTangle.IsPath 0 A 4)
    (hB : UnorientedSlicedTangle.IsPath 0 B 4) (h : Lifts A B) (h' : Lifts B A) : Same 4 A B :=
  Relation.EqvGen.rel _ _ ⟨hA, hB, Or.inl ⟨h, h'⟩⟩

/-- Equal braids give the same tangle on two minima. -/
theorem same_platOf {v w : BraidWord 4} (h : ofWord v = ofWord w) :
    Same 4 (platOf v) (platOf w) := by
  have key : ∀ {v w : BraidWord 4}, ofWord v = ofWord w → Lifts (platOf v) (platOf w) :=
    fun {v w} h => lifts_of_forall (h := false) (h' := false) fun a b =>
      ⟨a, b, braidEnds_congr (length_platEnds false a b) h,
        (PlainIsotopic.refl (isPath_platCups false a b)).append
          (wordIsotopic_braidSlices (Coupon := NoCoupon Unit) (length_platEnds false a b) h).plain⟩
  exact same_of_lifts (isPath_platOf v) (isPath_platOf w) (key h) (key h.symm)

/-- A minimum may be turned over: the crossing of its ends may be taken away. -/
theorem same_kink {i : Fin 3} (hi : i = 0 ∨ i = 2) : Same 4 (platOf [(i, true)]) (platOf []) := by
  refine same_of_lifts (isPath_platOf _) (isPath_platOf _) ?_ ?_ <;>
    rcases hi with rfl | rfl <;> refine lifts_of_forall (h := false) (h' := false) fun a b => ?_
  · exact platCups_kink false true a b
  · exact Canon.BridgePlat.platCups_kink_second true a b
  · obtain ⟨a₁, b₁, he, hiso⟩ := platCups_kink false true a.flip b
    obtain ⟨rfl, rfl⟩ : a₁ = a ∧ b₁ = b := by
      simp [kinkLetter, platEnds, braidEnds, swapAt] at he
      exact ⟨he.1.symm, he.2.2.1.symm⟩
    exact ⟨a₁.flip, b₁, he.symm, (hiso.cast rfl he).symm⟩
  · obtain ⟨a₁, b₁, he, hiso⟩ := Canon.BridgePlat.platCups_kink_second true a b.flip
    obtain ⟨rfl, rfl⟩ : a₁ = a ∧ b₁ = b := by
      simp [platEnds, braidEnds, swapAt] at he
      exact ⟨he.1.symm, he.2.2.1.symm⟩
    exact ⟨a₁, b₁.flip, he.symm, (hiso.cast rfl he).symm⟩

/-- A crossing beside the inner of two nested minima moves to the middle above minima side by
side, changing its type. -/
theorem same_swap {i : Fin 3} (hi : i = 0 ∨ i = 2) (o : Bool) :
    Same 4 (nestedCups ++ letters [(i, o)]) (platOf [(1, !o)]) := by
  refine same_of_lifts (isPath_nestedCups.append (isPath_letters _)) (isPath_platOf _) ?_ ?_ <;>
    rcases hi with rfl | rfl
  · exact lifts_of_forall (h := true) (h' := false) fun a b => ⟨b, a, platCups_swap o a b⟩
  · exact lifts_of_forall (h := true) (h' := false) fun a b =>
      ⟨a, b, Canon.BridgePlat.platCups_swap_right o a b⟩
  · exact lifts_of_forall (h := false) (h' := true) fun b a => ⟨a, b, (platCups_swap o a b).1.symm,
      ((platCups_swap o a b).2.cast rfl (platCups_swap o a b).1).symm⟩
  · exact lifts_of_forall (h := false) (h' := true) fun a b =>
      ⟨a, b, (Canon.BridgePlat.platCups_swap_right o a b).1.symm,
        ((Canon.BridgePlat.platCups_swap_right o a b).2.cast rfl
          (Canon.BridgePlat.platCups_swap_right o a b).1).symm⟩

/-- A strand of one minimum passes across the other minimum. -/
theorem same_slide (o : Bool) : Same 4 (platOf [(2, o), (1, o)]) nestedCups := by
  have key : ∀ y a : TangleEnd Unit,
      braidEnds (platEnds false y a) ([(2, o), (1, o)] : BraidWord 4) =
          braidEnds (platEnds true y a) ([] : BraidWord 4) ∧
        PlainIsotopic [] (braidEnds (platEnds false y a) ([(2, o), (1, o)] : BraidWord 4))
          (platCups false y a ++ braidSlices (platEnds false y a) ([(2, o), (1, o)] : BraidWord 4))
          (platCups true y a ++ braidSlices (platEnds true y a) ([] : BraidWord 4)) := by
    intro y a
    refine ⟨by simp [platEnds, braidEnds, swapAt], ?_⟩
    have py : IsPath (Coupon := NoCoupon Unit) [] [⟨[], cup y, []⟩] [y, y.flip] := by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    have h := (((WordIsotopic.of_move (s := [y.flip]) (t := [a, a.flip, y.flip])
      (Or.inl (Move.slideCup (Coupon := NoCoupon Unit) y.flip a o))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])).whisker [y]
        []).appendLeft py).plain
    simp [Slice.whisker] at h
    simpa [platEnds, platCups, braidEnds, braidSlices, swapAt, crossingAt, Slice.whisker] using h
  have e : nestedCups = nestedCups ++ letters [] := by simp [letters]
  rw [e]
  refine same_of_lifts (isPath_platOf _) (isPath_nestedCups.append (isPath_letters _)) ?_ ?_
  · exact lifts_of_forall (h := false) (h' := true) fun y a => ⟨y, a, key y a⟩
  · exact lifts_of_forall (h := true) (h' := false) fun y a =>
      ⟨y, a, (key y a).1.symm, ((key y a).2.cast rfl (key y a).1).symm⟩

/-- More crossings on top. -/
theorem Same.append_letters {A B : List UnorientedSlice} (h : Same 4 A B) (w : BraidWord 4) :
    Same 4 (A ++ letters w) (B ++ letters w) := by
  have := h.context (pre := []) (l := 0) (r := 0) rfl (isPath_letters w)
  simpa [UnorientedSlice.whisker] using this

theorem same_platOf_prefix {v v' : BraidWord 4} (h : Same 4 (platOf v) (platOf v'))
    (w : BraidWord 4) : Same 4 (platOf (w ++ v)) (platOf (w ++ v')) := by
  simpa [platOf, List.append_assoc] using h.append_letters w

/-- The braids that change no tangle when they are put on two minima below any braid. -/
def platStabiliser : Subgroup (BraidGroup 4) where
  carrier := {h | ∀ u v : BraidWord 4, ofWord u = ofWord v * h → Same 4 (platOf u) (platOf v)}
  one_mem' u v e := same_platOf (by simpa using e)
  mul_mem' {x y} hx hy u v e := by
    obtain ⟨w, hw⟩ := ofWord_surjective (ofWord v * x)
    exact (hy u w (by rw [e, hw, mul_assoc])).trans (hx w v hw)
  inv_mem' {x} hx u v e := (hx v u (by rw [e, inv_mul_cancel_right])).symm

/-- A word that changes nothing on two minima lies in the stabiliser. -/
theorem ofWord_mem_platStabiliser {h : BraidWord 4} (hh : Same 4 (platOf h) (platOf [])) :
    ofWord h ∈ platStabiliser := fun u v e => by
  have := same_platOf_prefix hh v
  rw [List.append_nil] at this
  exact (same_platOf (by rw [e, ofWord_append])).trans this

private theorem slides {i : Fin 3} (hi : i = 0 ∨ i = 2) :
    Same 4 (platOf [(1, true), (i, true), (2, true), (1, true)]) (platOf []) := by
  have h₁ := (same_slide true).append_letters [(1, true), (i, true)]
  have h₂ := ((same_swap hi true).append_letters [(1, true)])
  have h₃ : Same 4 (platOf [(1, true), (1, false)]) (platOf []) :=
    same_platOf (by simp [ofWord])
  simp [platOf, letters, List.append_assoc] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

/-- The kinks and the slides lie in the stabiliser. -/
theorem mem_platStabiliser :
    σ 0 ∈ platStabiliser ∧ σ 2 ∈ platStabiliser ∧ σ 1 * σ 0 * σ 2 * σ 1 ∈ platStabiliser ∧
      σ 1 * σ 2 * σ 2 * σ 1 ∈ platStabiliser := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [ofWord] using ofWord_mem_platStabiliser (same_kink (i := 0) (Or.inl rfl))
  · simpa [ofWord] using ofWord_mem_platStabiliser (same_kink (i := 2) (Or.inr rfl))
  · simpa [ofWord, mul_assoc] using ofWord_mem_platStabiliser (slides (i := 0) (Or.inl rfl))
  · simpa [ofWord, mul_assoc] using ofWord_mem_platStabiliser (slides (i := 2) (Or.inr rfl))

end Canon.UnorientedWord
