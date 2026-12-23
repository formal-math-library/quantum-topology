/-
The Jones polynomial of a knot from its signed Gauss word.
-/
import Canon.JonesUnknot.Proofs.FewCrossings.WordColouring
import Canon.Lemmas.LinkPoly.EndMatching

/-!
# The Jones polynomial of a signed Gauss word

The strand that enters the position `k` of a word has the end `2 k + 1` there, the strand that
leaves it the end `2 k + 2`; the arcs join the ends `j` and `j ± 1`, and the arc from the last
position to the first one is cut open.  At a crossing with the positions `k` and `l` one smoothing
follows the directions and the other one does not.  Which ends they join does not depend on the
upper strand; this enters the sum only through the sign of the crossing.

## Main results

* `RefinedNotions.JonesUnknot.jonesAt_eq_wordSum`: the Jones state sum of the diagram of a word.
-/

open scoped Manifold

namespace RefinedNotions.JonesUnknot

open VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord
open ConjectureProofs.JonesUnknot
open Diagram LinkPoly EndMatching

/-- The other end of the arc at an end: the arcs of a word, the last of them cut open. -/
def arcEnd (j : ℕ) : ℕ := if j % 2 = 0 then j + 1 else j - 1

/-- The arc at an end with an even number. -/
theorem arcEnd_two_mul (k : ℕ) : arcEnd (2 * k) = 2 * k + 1 := if_pos (Nat.mul_mod_right 2 k)

/-- The arc at an end with an odd number. -/
theorem arcEnd_two_mul_add_one (k : ℕ) : arcEnd (2 * k + 1) = 2 * k :=
  if_neg (by omega)

/-- The ends joined by the smoothing of a crossing that follows the directions. -/
def straight (k l : ℕ) : List (ℕ × ℕ) := [(2 * k + 1, 2 * l + 2), (2 * l + 1, 2 * k + 2)]

/-- The ends joined by the smoothing of a crossing that does not follow the directions. -/
def turned (k l : ℕ) : List (ℕ × ℕ) := [(2 * k + 1, 2 * l + 1), (2 * k + 2, 2 * l + 2)]

variable {R : Type*} [CommRing R]

/-- A crossing with the positions `k` and `l` in the Jones state sum. -/
def wordStep (x : Rˣ) (positive : Bool) (k l : ℕ) :
    (R × List (ℕ × ℕ)) × (R × List (ℕ × ℕ)) :=
  let y : Rˣ := if positive then x else x⁻¹
  ((-(y : R), straight k l), (-(y : R) ^ 2, turned k l))

variable {W : SignedWord}

/-- The number of an end of the diagram of a word. -/
def endNumber (W : SignedWord) : (Fin W.size × Fin 4) ⊕ Bool → ℕ
  | .inl d => 2 * W.position (slotVisit d) + if d = W.gauss.outEnd (slotVisit d) then 2 else 1
  | .inr b => if b then 4 * W.size + 1 else 0

/-- The number of an outgoing end. -/
theorem endNumber_outEnd (v : Fin W.size × Bool) :
    endNumber W (.inl (W.gauss.outEnd v)) = 2 * W.position v + 2 := by
  have hv : slotVisit (W.gauss.outEnd v) = v := by
    obtain ⟨a, b⟩ := v
    cases b <;> cases h : W.gauss.isPositive a <;>
      simp_all [slotVisit, Canon.GaussDiagram.outEnd]
  rw [endNumber, hv, if_pos rfl]

/-- The number of an incoming end. -/
theorem endNumber_inEnd (v : Fin W.size × Bool) :
    endNumber W (.inl (W.gauss.inEnd v)) = 2 * W.position v + 1 := by
  have hv : slotVisit (W.gauss.inEnd v) = v := by
    obtain ⟨a, b⟩ := v
    cases b <;> cases h : W.gauss.isPositive a <;>
      simp_all [slotVisit, Canon.GaussDiagram.inEnd]
  rw [endNumber, hv, if_neg (W.gauss.inEnd_ne_outEnd v v)]

/-- The ends at the crossings have the numbers between those of the two ends of the cut. -/
theorem endNumber_inl_mem (hv : W.Valid) (d : Fin W.size × Fin 4) :
    0 < endNumber W (.inl d) ∧ endNumber W (.inl d) < 4 * W.size + 1 := by
  rcases W.gauss.eq_inEnd_or_outEnd d with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · have := hv.position_lt v
    rw [endNumber_inEnd]
    omega
  · have := hv.position_lt v
    rw [endNumber_outEnd]
    omega

/-- Different ends have different numbers. -/
theorem endNumber_injective (hv : W.Valid) : Function.Injective (endNumber W) := by
  rintro (d | b) (d' | b') h
  · rcases W.gauss.eq_inEnd_or_outEnd d with ⟨v, rfl⟩ | ⟨v, rfl⟩ <;>
      rcases W.gauss.eq_inEnd_or_outEnd d' with ⟨v', rfl⟩ | ⟨v', rfl⟩ <;>
      simp only [endNumber_inEnd, endNumber_outEnd] at h <;>
      first
        | omega
        | rw [hv.position_injective (show W.position v = W.position v' by omega)]
  · have := endNumber_inl_mem hv d
    rw [h] at this
    cases b' <;> simp [endNumber] at this
  · have := endNumber_inl_mem hv d'
    rw [← h] at this
    cases b <;> simp [endNumber] at this
  · cases b <;> cases b' <;> simp_all [endNumber]

/-- The arcs in the numbers of their ends. -/
theorem arcEnd_endNumber (hv : W.Valid) {v₀ : Fin W.size × Bool} (h₀ : W.position v₀ = 0)
    (z : (Fin W.size × Fin 4) ⊕ Bool) :
    arcEnd (endNumber W z) = endNumber W (cut W.gauss.edgeFun (W.gauss.inEnd v₀) z) := by
  have hout : Function.Injective W.gauss.outEnd := fun v w h => by
    have := endNumber_outEnd v
    rw [h, endNumber_outEnd] at this
    exact hv.position_injective (by omega)
  have hin : Function.Injective W.gauss.inEnd := fun v w h => by
    have := endNumber_inEnd v
    rw [h, endNumber_inEnd] at this
    exact hv.position_injective (by omega)
  -- the position before a given one
  have hprev : ∀ v : Fin W.size × Bool, W.position v = 0 ∧ v = v₀ ∧
      W.position (W.gauss.next.symm v) + 1 = 2 * W.size ∨
        v ≠ v₀ ∧ W.position (W.gauss.next.symm v) + 1 = W.position v := fun v => by
    have hp := hv.position_next (W.gauss.next.symm v)
    have := hv.position_lt (W.gauss.next.symm v)
    rw [Equiv.apply_symm_apply] at hp
    rcases Nat.lt_or_ge (W.position (W.gauss.next.symm v) + 1) (2 * W.size) with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at hp
      exact .inr ⟨fun h => by rw [h, h₀] at hp; omega, hp.symm⟩
    · rw [show W.position (W.gauss.next.symm v) + 1 = 2 * W.size by omega, Nat.mod_self] at hp
      exact .inl ⟨hp, hv.position_injective (hp.trans h₀.symm), by omega⟩
  rcases z with d | b
  · rcases W.gauss.eq_inEnd_or_outEnd d with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [endNumber_inEnd]
      simp only [cut, W.gauss.edgeFun_inEnd, hin.eq_iff]
      rcases hprev v with ⟨h, rfl, -⟩ | ⟨h, h'⟩
      · rw [if_pos rfl, h]
        rfl
      · rw [if_neg h, if_neg (W.gauss.inEnd_ne_outEnd _ _), endNumber_outEnd, ← h',
          arcEnd_two_mul_add_one]
        rfl
    · rw [endNumber_outEnd, show 2 * W.position v + 2 = 2 * (W.position v + 1) by ring,
        arcEnd_two_mul]
      simp only [cut, W.gauss.edgeFun_inEnd, W.gauss.edgeFun_outEnd, hout.eq_iff]
      rw [if_neg fun h => W.gauss.inEnd_ne_outEnd _ _ h.symm]
      have := hprev (W.gauss.next v)
      rw [Equiv.symm_apply_apply] at this
      rcases this with ⟨-, h, h'⟩ | ⟨h, h'⟩
      · rw [if_pos (by rw [← h, Equiv.symm_apply_apply]), endNumber, if_pos rfl]
        omega
      · rw [if_neg (by rintro rfl; simp at h), endNumber_inEnd, ← h']
  · cases b
    · show _ = endNumber W (.inl (W.gauss.inEnd v₀))
      rw [endNumber_inEnd, h₀]
      rfl
    · show _ = endNumber W (.inl (W.gauss.edgeFun (W.gauss.inEnd v₀)))
      rw [W.gauss.edgeFun_inEnd, endNumber_outEnd, endNumber, if_pos rfl,
        show 4 * W.size = 2 * (2 * W.size) by ring, arcEnd_two_mul_add_one]
      rcases hprev v₀ with ⟨-, -, h⟩ | ⟨h, -⟩
      · omega
      · exact absurd rfl h

variable (hpl : W.diagram.IsPlanar)

/-- The code of the diagram of a planar word. -/
abbrev wordCode (hpl : W.diagram.IsPlanar) : PD :=
  PD.ofUnoriented W.diagram.toUnorientedDiagram hpl

/-- The slots that a smoothing of a crossing joins, `first` telling which visit is named first. -/
def slotPairs (positive b first : Bool) : List (ZMod 4 × ZMod 4) :=
  let i : Bool → ZMod 4 := fun v => if v then (if positive then 3 else 1) else 0
  let o : Bool → ZMod 4 := fun v => if v then (if positive then 1 else 3) else 2
  if positive = b then [(i first, i !first), (o first, o !first)]
  else [(i first, o !first), (i !first, o first)]

/-- The pairs of darts that the smoothings of the crossings join. -/
def wordPick (first : Fin W.size → Bool) (c : (wordCode hpl).Crossing) (b : Bool) :
    List ((wordCode hpl).Dart × (wordCode hpl).Dart) :=
  (slotPairs (W.gauss.isPositive c) b (first c)).map fun p => ((c, p.1), (c, p.2))

/-- These are the pairs of the smoothings. -/
theorem isPick_wordPick (first : Fin W.size → Bool) : IsPick (wordPick hpl first) := by
  refine ⟨fun c b p hp => ?_, fun c b => ?_⟩
  · have key : ∀ s b f : Bool, ∀ p ∈ slotPairs s b f,
        (if (decide (p.1 = 1 ∨ p.1 = 3) == true) = b then p.1 + 1 else p.1 - 1) = p.2 := by decide
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact (PD.smooth_apply _ _ _ _).trans (Prod.ext rfl (key _ _ _ q hq))
  · have key : ∀ s b f : Bool, (endsOf (slotPairs s b f)).Perm [0, 1, 2, 3] := by decide
    have := (key (W.gauss.isPositive c) b (first c)).map fun i => (c, i)
    simpa [endsOf, wordPick, List.flatMap_map, List.map_flatMap] using this

/-- **The Jones state sum of the diagram of a word.** -/
theorem jonesAt_eq_wordSum (hv : W.Valid) (hn : 0 < W.size) (x : Rˣ) (first : Fin W.size → Bool)
    {cs : List (Fin W.size)} (hcs : ∀ c, c ∈ cs) (hnd : cs.Nodup) :
    jonesAt x (wordCode hpl) (PD.ofLinkOrientation W.diagram hpl) =
      total (-(x : R) - ((x⁻¹ : Rˣ) : R)) arcEnd (cs.map fun c =>
        wordStep x (W.signs[c]) (W.position (c, first c)) (W.position (c, !first c))) := by
  obtain ⟨v₀, h₀⟩ := hv.exists_position_eq (k := 0) (by omega)
  have hloops : (wordCode hpl).loops = 0 := if_neg (by omega)
  refine (jonesAt_eq_total x (PD.ofLinkOrientation W.diagram hpl) hloops
    (isPick_wordPick hpl first) (W.gauss.inEnd v₀) hcs hnd).trans ?_
  refine (total_renamed (X := (wordCode hpl).Dart ⊕ Bool) (ν := endNumber W)
    (endNumber_injective hv) _ _ (N := arcEnd) fun z => arcEnd_endNumber hv h₀ z).symm.trans ?_
  refine (congrArg (total _ _) List.map_map).trans
    (total_swap _ _ _ _ (fun (c : Fin W.size) => ?_) _)
  have hi : ∀ v, endNumber W (.inl (c, if v then (if W.gauss.isPositive c then 3 else 1) else 0)) =
      2 * W.position (c, v) + 1 := fun v => endNumber_inEnd (c, v)
  have ho : ∀ v, endNumber W (.inl (c, if v then (if W.gauss.isPositive c then 1 else 3) else 2)) =
      2 * W.position (c, v) + 2 := fun v => endNumber_outEnd (c, v)
  have hpairs : ∀ b, (slotPairs (W.gauss.isPositive c) b (first c)).map
      (fun p => (endNumber W (.inl (c, p.1)), endNumber W (.inl (c, p.2)))) =
      if W.gauss.isPositive c = b then turned (W.position (c, first c)) (W.position (c, !first c))
      else straight (W.position (c, first c)) (W.position (c, !first c)) := fun b => by
    unfold slotPairs
    by_cases h : W.gauss.isPositive c = b
    · rw [if_pos h, if_pos h]
      exact congrArg₂ List.cons (Prod.ext (hi (first c)) (hi (!first c)))
        (congrArg₂ List.cons (Prod.ext (ho (first c)) (ho (!first c))) rfl)
    · rw [if_neg h, if_neg h]
      exact congrArg₂ List.cons (Prod.ext (hi (first c)) (ho (!first c)))
        (congrArg₂ List.cons (Prod.ext (hi (!first c)) (ho (first c))) rfl)
  have hs : decide ((wordCode hpl).sign (PD.ofLinkOrientation W.diagram hpl) c = 1) =
      W.gauss.isPositive c := by
    have h := PD.sign_ofLinkOrientation_eq_one_iff W.diagram hpl c
    cases hp : W.gauss.isPositive c
    · exact decide_eq_false fun h' => Bool.false_ne_true (hp.symm.trans (h.1 h'))
    · exact decide_eq_true (h.2 hp)
  have hstep : ∀ b, (jonesWeight x
      (decide ((wordCode hpl).sign (PD.ofLinkOrientation W.diagram hpl) c = 1)) b,
        renamed (endNumber W) ((wordPick hpl first c b).map fun p => (Sum.inl p.1, Sum.inl p.2))) =
      (jonesWeight x (W.gauss.isPositive c) b,
        if W.gauss.isPositive c = b then turned (W.position (c, first c)) (W.position (c, !first c))
        else straight (W.position (c, first c)) (W.position (c, !first c))) := fun b => by
    refine Prod.ext (congrArg (jonesWeight x · b) hs) ((Eq.trans ?_) (hpairs b))
    exact (congrArg (List.map _) List.map_map).trans List.map_map
  have hgoal := congrArg₂ Prod.mk (hstep false) (hstep true)
  have hpos : W.gauss.isPositive c = W.signs[c] := rfl
  rw [← hpos]
  cases h : W.gauss.isPositive c
  · refine .inr (hgoal.trans ?_)
    rw [h, if_pos rfl, if_neg Bool.false_ne_true]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl) <;>
      simp [jonesWeight, wordStep, pow_two, mul_assoc]
  · refine .inl (hgoal.trans ?_)
    rw [h, if_neg Bool.false_ne_true.symm, if_pos rfl]
    refine Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl) <;> simp [jonesWeight, wordStep, pow_two]

end RefinedNotions.JonesUnknot
