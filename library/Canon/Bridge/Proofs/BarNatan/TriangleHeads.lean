/-
The states of the summand and of the links of a third move, read in the hole.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleStates

/-!
# The summand and the links of a third move in the hole

The two configurations of a third move are read alike if in the second the renamed sets are
replaced by their complements.  Then the summand consists of the states that are not contracted in
the hole, and the two links join such a state, among the states that agree outside the hole, to
itself or its identified state and, opposite to the circle, to the state with the circle.

## Main definitions and results

* `Canon.LinkHomology.facing`: a set or its complement;
* `BarNatan.OrientedTangleDiagram.frame_states`, `frame_corners`: the states at the named corners;
* `BarNatan.OrientedPlanarArcCode.mem_summand_iff`: the summand;
* `BarNatan.OrientedPlanarArcCode.left_states`, `right_states`: the states that are linked.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Canon.LinkHomology

/-- A set, or its complement in the second configuration. -/
def facing {n : ℕ} (v : Bool) (S : Finset (Fin n)) : Finset (Fin n) := if v = true then Sᶜ else S

theorem mem_facing {n : ℕ} {v : Bool} {S : Finset (Fin n)} {z : Fin n} {p : Bool}
    (h : z ∈ S ↔ p = true) : z ∈ facing v S ↔ p = !v := by
  cases v
  · exact h
  · exact Finset.mem_compl.trans ((not_congr h).trans (by cases p <;> decide))

theorem mem_facing_congr {n : ℕ} {v : Bool} {S S' : Finset (Fin n)} {z : Fin n}
    (h : z ∈ S ↔ z ∈ S') : z ∈ facing v S ↔ z ∈ facing v S' := by
  cases v
  · exact h
  · exact Finset.mem_compl.trans ((not_congr h).trans Finset.mem_compl.symm)

theorem facing_facing {n : ℕ} (v : Bool) (S : Finset (Fin n)) : facing v (facing v S) = S := by
  cases v <;> simp [facing]

theorem facing_eq_iff {n : ℕ} {v : Bool} {S S' : Finset (Fin n)} :
    facing v S = S' ↔ S = facing v S' :=
  ⟨fun e => e ▸ (facing_facing v S).symm, fun e => e.symm ▸ facing_facing v S'⟩

/-- The smoothing at a corner of a set given facing the configuration. -/
theorem facing_value_iff :
    (∀ v x y : Bool, (x = true ↔ (if v then !y else y) = !v) ↔ x = y) ∧
      ∀ v y : Bool, y = !v ↔ (if v then !y else y) = true := by
  decide

end Canon.LinkHomology

namespace BarNatan.OrientedTangleDiagram

/-- The summand at the named corners, and the identified state. -/
theorem frame_states (o : Fin 3 → Bool) (hv : o 0 = o 1 ∨ o 1 = o 2) (s : Fin 3 → Bool) :
    (¬ IsContractedState o s ↔
      s (frameCorner o 2) = (!triangleCircle o (triangleApex o)) ∨
        (s (frameCorner o 0) = (!triangleCircle o (triangleApex o)) ∧
          s (frameCorner o 1) = triangleCircle o (triangleApex o))) ∧
      (¬ IsContractedState o s → s (frameCorner o 2) = triangleCircle o (triangleApex o) →
        s = triangleOpposite o) ∧
      (¬ IsContractedState o s →
        ∀ i, triangleIdent o s (frameCorner o (Equiv.swap 0 1 i)) =
          if s (frameCorner o 2) = triangleCircle o (triangleApex o) then
            ![triangleCircle o (triangleApex o), !triangleCircle o (triangleApex o),
              triangleCircle o (triangleApex o)] i
          else s (frameCorner o i)) := by
  revert o s
  decide +kernel

/-- The state with the circle and the one opposite to it at the named corners. -/
theorem frame_corners (o : Fin 3 → Bool) (hv : o 0 = o 1 ∨ o 1 = o 2) :
    (∀ i, triangleCircle o (frameCorner o i) =
        ![triangleCircle o (triangleApex o), !triangleCircle o (triangleApex o),
          triangleCircle o (triangleApex o)] i) ∧
      ∀ i, triangleOpposite o (frameCorner o i) =
        ![!triangleCircle o (triangleApex o), triangleCircle o (triangleApex o),
          triangleCircle o (triangleApex o)] i := by
  revert o
  decide +kernel

/-- States with the same smoothings at the named corners are equal. -/
theorem eq_of_frameCorner (o : Fin 3 → Bool) (hv : o 0 = o 1 ∨ o 1 = o 2) {s t : Fin 3 → Bool}
    (h : ∀ i, s (frameCorner o i) = t (frameCorner o i)) : s = t := by
  funext x
  simpa only [(place_facts o hv).2.1 x] using h (cornerPlace o x)

end BarNatan.OrientedTangleDiagram

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram
open OrientedTangleDiagram (triangle triangle' frameCorner frame_states frame_corners
  eq_of_frameCorner)
open Canon.LinkHomology (lastThreeCrossing facing mem_facing mem_facing_congr facing_eq_iff
  facing_value_iff)

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (triangle h a b c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle h a b c) T))) ≃
    D.SeamLoop (withActive (triangle h a b c) T))
  (hJ : D.IsRegionGluing (withActive (triangle h a b c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (triangle' h a b c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (triangle' h a b c) T))
  (hJ' : D.IsRegionGluing (withActive (triangle' h a b c) T) J')
  (σ : Equiv.Perm (Fin (firstRecord D T J ν hJ).linkCode.numCrossings))
  (h3 : 3 ≤ (firstRecord D T J ν hJ).linkCode.numCrossings)
  (hσ : ∀ i, σ ((frameTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)
  {v : Bool} (hv : triangleCircle (heightBits h) (triangleApex (heightBits h)) = v)
  (s : (firstRecord D T J ν hJ).State)

/-- The smoothings of a state in the hole. -/
abbrev headState₁ (s : (firstRecord D T J ν hJ).State) : Fin 3 → Bool :=
  pieceState (withActive (triangle h a b c) T) s 0

/-- The smoothings of a state of the second composite in the hole. -/
abbrev headState₂ (t : (secondRecord D T J' ν' hJ').State) : Fin 3 → Bool :=
  pieceState (withActive (triangle' h a b c) T) t 0

/-- The renamed set of a state, facing the configuration. -/
abbrev facedSet₁ (v : Bool) (s : (firstRecord D T J ν hJ).State) :
    Finset (Fin (firstRecord D T J ν hJ).linkCode.numCrossings) :=
  facing v (((firstRecord D T J ν hJ).stateSet s).image σ)

/-- The renamed set of a state of the second composite, facing the configuration. -/
abbrev facedSet₂ (v : Bool) (t : (secondRecord D T J' ν' hJ').State) :
    Finset (Fin (firstRecord D T J ν hJ).linkCode.numCrossings) :=
  facing v (((secondRecord D T J' ν' hJ').stateSet t).image
    (secondNumbering D T J ν hJ J' ν' hJ' σ h3))

include hσ in
theorem mem_facedSet₁ (v : Bool) (i : Fin 3) :
    lastThreeCrossing h3 i ∈ facedSet₁ D T J ν hJ σ v s ↔
      headState₁ D T J ν hJ s (frameCorner (heightBits h) i) = !v :=
  mem_facing (mem_image_numbering D T J ν hJ J' ν' hJ' σ h3 hσ s i)

include hσ hv in
/-- **The summand**: the states that are not contracted in the hole. -/
theorem mem_summand_iff :
    (lastThreeCrossing h3 2 ∈ facedSet₁ D T J ν hJ σ v s ∨
      (lastThreeCrossing h3 0 ∈ facedSet₁ D T J ν hJ σ v s ∧
        lastThreeCrossing h3 1 ∉ facedSet₁ D T J ν hJ σ v s)) ↔
      ¬ IsContractedState (heightBits h) (headState₁ D T J ν hJ s) := by
  simp only [mem_facedSet₁ D T J ν hJ J' ν' hJ' σ h3 hσ]
  rw [(frame_states _ (TriangleEntryValues.oddOver_cases h) _).1, hv, Bool.not_eq_not,
    Bool.eq_not]

include hσ in
/-- The faced set of a state of the first composite given at the corners. -/
theorem facedSet₁_eq_iff (u : (firstRecord D T J ν hJ).State)
    (S : Finset (Fin (firstRecord D T J ν hJ).linkCode.numCrossings))
    (hS : ∀ z, (∀ i, z ≠ lastThreeCrossing h3 i) → (z ∈ S ↔ z ∈ facedSet₁ D T J ν hJ σ v s))
    (f : Fin 3 → Bool) (hf : ∀ i, lastThreeCrossing h3 i ∈ S ↔ f i = !v) :
    facedSet₁ D T J ν hJ σ v u = S ↔
      D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u ∧
        ∀ i, headState₁ D T J ν hJ u (frameCorner (heightBits h) i) = f i := by
  rw [facedSet₁, facing_eq_iff, image_numbering_eq_iff D T J ν hJ J' ν' hJ' σ h3 hσ s u _
    fun z hz => (mem_facing_congr (hS z hz)).trans (by rw [Canon.LinkHomology.facing_facing])]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [mem_facing (v := v) (p := if v then !(f i) else f i) ((hf i).trans ?_)]
  · exact facing_value_iff.1 _ _ _
  · exact facing_value_iff.2 _ _

include hσ in
/-- The faced set of a state of the second composite given at the corners. -/
theorem facedSet₂_eq_iff (t : (secondRecord D T J' ν' hJ').State)
    (S : Finset (Fin (firstRecord D T J ν hJ).linkCode.numCrossings))
    (hS : ∀ z, (∀ i, z ≠ lastThreeCrossing h3 i) → (z ∈ S ↔ z ∈ facedSet₁ D T J ν hJ σ v s))
    (f : Fin 3 → Bool) (hf : ∀ i, lastThreeCrossing h3 i ∈ S ↔ f i = !v) :
    facedSet₂ D T J ν hJ J' ν' hJ' σ h3 v t = S ↔
      D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t ∧
        ∀ i, headState₂ D T J' ν' hJ' t (frameCorner (heightBits h) (Equiv.swap 0 1 i)) = f i := by
  rw [facedSet₂, facing_eq_iff, image_secondNumbering_eq_iff D T J ν hJ J' ν' hJ' σ h3 hσ s t _
    fun z hz => (mem_facing_congr (hS z hz)).trans (by rw [Canon.LinkHomology.facing_facing])]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [mem_facing (v := v) (p := if v then !(f i) else f i) ((hf i).trans ?_)]
  · exact facing_value_iff.1 _ _ _
  · exact facing_value_iff.2 _ _

/-- Off the corners a set is not changed by moving the first corner to the second. -/
theorem mem_insert_erase_lastThree {n : ℕ} (h3 : 3 ≤ n) (S : Finset (Fin n)) (z : Fin n) :
    ((∀ i, z ≠ lastThreeCrossing h3 i) →
      (z ∈ insert (lastThreeCrossing h3 1) (S.erase (lastThreeCrossing h3 0)) ↔ z ∈ S)) ∧
    ∀ i, lastThreeCrossing h3 i ∈ insert (lastThreeCrossing h3 1)
        (S.erase (lastThreeCrossing h3 0)) ↔
      i = 1 ∨ (i = 2 ∧ lastThreeCrossing h3 2 ∈ S) := by
  have hinj : Function.Injective (lastThreeCrossing h3) := (strictMono_lastThree h3).injective
  refine ⟨fun hz => by simp [hz 0, hz 1], fun i => ?_⟩
  fin_cases i <;> simp [hinj.eq_iff]

include hσ hv in
/-- **The states linked to a state of the summand in the first composite.** -/
theorem left_states (hs : ¬ IsContractedState (heightBits h) (headState₁ D T J ν hJ s))
    (u : (firstRecord D T J ν hJ).State) :
    (facedSet₁ D T J ν hJ σ v u = facedSet₁ D T J ν hJ σ v s ↔ u = s) ∧
      (lastThreeCrossing h3 2 ∉ facedSet₁ D T J ν hJ σ v s ∧
          facedSet₁ D T J ν hJ σ v u = insert (lastThreeCrossing h3 1)
            ((facedSet₁ D T J ν hJ σ v s).erase (lastThreeCrossing h3 0)) ↔
        D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u ∧
          headState₁ D T J ν hJ s = triangleOpposite (heightBits h) ∧
            headState₁ D T J ν hJ u = triangleCircle (heightBits h)) := by
  have hv₀ := TriangleEntryValues.oddOver_cases h
  refine ⟨⟨fun e => ?_, fun e => e ▸ rfl⟩, ?_⟩
  · have e' := (facedSet₁_eq_iff D T J ν hJ J' ν' hJ' σ h3 hσ s u _ (fun _ _ => Iff.rfl)
      (fun i => headState₁ D T J ν hJ s (frameCorner (heightBits h) i))
      (mem_facedSet₁ D T J ν hJ J' ν' hJ' σ h3 hσ s v)).1 e
    exact (D.eq_of_agreeOutside (L := triangle h a b c) T J ν hJ e'.1
      (eq_of_frameCorner _ hv₀ fun i => (e'.2 i).symm)).symm
  rw [mem_facedSet₁ D T J ν hJ J' ν' hJ' σ h3 hσ, Bool.not_eq_not]
  constructor
  · rintro ⟨h2, e⟩
    have e' := (facedSet₁_eq_iff D T J ν hJ J' ν' hJ' σ h3 hσ s u _
      (fun z hz => (mem_insert_erase_lastThree h3 _ z).1 hz) ![v, !v, v] ?_).1 e
    · refine ⟨e'.1, (frame_states _ hv₀ _).2.1 hs (h2.trans hv.symm),
        eq_of_frameCorner _ hv₀ fun i => (e'.2 i).trans ?_⟩
      rw [(frame_corners _ hv₀).1, hv]
    · intro i
      rw [(mem_insert_erase_lastThree h3 _ (lastThreeCrossing h3 i)).2,
        mem_facedSet₁ D T J ν hJ J' ν' hJ' σ h3 hσ, h2]
      fin_cases i <;> cases v <;> simp
  · rintro ⟨hout, ho, hu⟩
    have h2 : headState₁ D T J ν hJ s (frameCorner (heightBits h) 2) = v := by
      rw [ho, (frame_corners _ hv₀).2, hv]
      rfl
    refine ⟨h2, (facedSet₁_eq_iff D T J ν hJ J' ν' hJ' σ h3 hσ s u _
      (fun z hz => (mem_insert_erase_lastThree h3 _ z).1 hz) ![v, !v, v] ?_).2
        ⟨hout, fun i => by rw [hu, (frame_corners _ hv₀).1, hv]⟩⟩
    intro i
    rw [(mem_insert_erase_lastThree h3 _ (lastThreeCrossing h3 i)).2,
      mem_facedSet₁ D T J ν hJ J' ν' hJ' σ h3 hσ, h2]
    fin_cases i <;> cases v <;> simp

include hσ hv in
/-- **The states linked to a state of the summand in the second composite.** -/
theorem right_states (hs : ¬ IsContractedState (heightBits h) (headState₁ D T J ν hJ s))
    (t : (secondRecord D T J' ν' hJ').State) :
    (lastThreeCrossing h3 2 ∈ facedSet₁ D T J ν hJ σ v s →
      headState₁ D T J ν hJ s ≠ triangleOpposite (heightBits h) ∧
      (facedSet₂ D T J ν hJ J' ν' hJ' σ h3 v t = facedSet₁ D T J ν hJ σ v s ↔
        D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t ∧
          headState₂ D T J' ν' hJ' t = triangleIdent (heightBits h)
            (headState₁ D T J ν hJ s))) ∧
    (lastThreeCrossing h3 2 ∉ facedSet₁ D T J ν hJ σ v s →
      headState₁ D T J ν hJ s = triangleOpposite (heightBits h) ∧
      (facedSet₂ D T J ν hJ J' ν' hJ' σ h3 v t = insert (lastThreeCrossing h3 1)
          ((facedSet₁ D T J ν hJ σ v s).erase (lastThreeCrossing h3 0)) ↔
        D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t ∧
          headState₂ D T J' ν' hJ' t = triangleIdent (heightBits h)
            (headState₁ D T J ν hJ s)) ∧
      (facedSet₂ D T J ν hJ J' ν' hJ' σ h3 v t = facedSet₁ D T J ν hJ σ v s ↔
        D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t ∧
          headState₂ D T J' ν' hJ' t = triangleCircle (heightBits h))) := by
  have hv₀ := TriangleEntryValues.oddOver_cases h
  have hto : ∀ (f g : Fin 3 → Bool),
      (∀ i, f (frameCorner (heightBits h) (Equiv.swap 0 1 i)) =
        g (frameCorner (heightBits h) (Equiv.swap 0 1 i))) → f = g := fun f g e =>
    eq_of_frameCorner _ hv₀ fun i => by
      simpa only [Equiv.swap_apply_self] using e (Equiv.swap 0 1 i)
  have hsame := facedSet₂_eq_iff D T J ν hJ J' ν' hJ' σ h3 hσ s t _ (fun _ _ => Iff.rfl)
    (fun i => headState₁ D T J ν hJ s (frameCorner (heightBits h) i))
    (mem_facedSet₁ D T J ν hJ J' ν' hJ' σ h3 hσ s v)
  have hτ := (frame_states _ hv₀ _).2.2 hs
  rw [hv] at hτ
  constructor
  · intro h2
    rw [mem_facedSet₁ D T J ν hJ J' ν' hJ' σ h3 hσ] at h2
    have hne : ¬ headState₁ D T J ν hJ s (frameCorner (heightBits h) 2) = v := by
      rw [h2]; exact Bool.not_ne_self v
    refine ⟨fun e => hne ?_, hsame.trans (and_congr_right fun _ =>
      ⟨fun e => hto _ _ fun i => (e i).trans ?_, fun e i => ?_⟩)⟩
    · rw [e, (frame_corners _ hv₀).2, hv]
      rfl
    · rw [hτ, if_neg hne]
    · rw [e, hτ, if_neg hne]
  · intro h2
    rw [mem_facedSet₁ D T J ν hJ J' ν' hJ' σ h3 hσ, Bool.not_eq_not] at h2
    have ho := (frame_states _ hv₀ _).2.1 hs (h2.trans hv.symm)
    have hins := facedSet₂_eq_iff D T J ν hJ J' ν' hJ' σ h3 hσ (v := v) s t _
      (fun z hz => (mem_insert_erase_lastThree h3 _ z).1 hz) ![v, !v, v] ?_
    · refine ⟨ho, hins.trans (and_congr_right fun _ =>
          ⟨fun e => hto _ _ fun i => (e i).trans ?_, fun e i => ?_⟩),
        hsame.trans (and_congr_right fun _ =>
          ⟨fun e => hto _ _ fun i => (e i).trans ?_, fun e i => ?_⟩)⟩
      · rw [hτ, if_pos h2]
      · rw [e, hτ, if_pos h2]
      · rw [ho, (frame_corners _ hv₀).2, (frame_corners _ hv₀).1, hv]
        fin_cases i <;> rfl
      · rw [ho, e, (frame_corners _ hv₀).2, (frame_corners _ hv₀).1, hv]
        fin_cases i <;> rfl
    · intro i
      rw [(mem_insert_erase_lastThree h3 _ (lastThreeCrossing h3 i)).2,
        mem_facedSet₁ D T J ν hJ J' ν' hJ' σ h3 hσ, h2]
      fin_cases i <;> cases v <;> simp

end BarNatan.OrientedPlanarArcCode

end
