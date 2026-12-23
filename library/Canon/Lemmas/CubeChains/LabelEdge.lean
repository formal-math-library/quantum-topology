/-
Edges of a cube of resolutions on labellings of points: merges, splits and their fibres.
-/
import Canon.Lemmas.Khovanov.CubeCommutes

/-!
# The edge relation of a cube of resolutions on labellings of points

A vertex of a cube of resolutions is recorded by a map `f : X → A` from a set `X` of points of
the diagram to the circles of a smoothing.  An edge of the cube changes the smoothing at a
crossing whose two strands pass through the points `p` and `q`: it merges the circles through
`p` and `q` or cuts their common circle in two (`KhovanovB.CubeCommutes.MergeOrSplit`).

A labelling of the circles by `1` (`false`) and `x` (`true`) is recorded as a function on points
that is constant on circles (`CubeChains.Resp`).  This file defines the relation
`CubeChains.Edge` between labellings at the two ends of an edge that holds when the second
appears in the image of the first under the multiplication or comultiplication of
`ℤ[x]/(x²)`, and describes its fibres: an edge has at most two continuations of a labelling, and
two exactly when a circle labelled `1` is cut; dually for the labellings that continue to a given
one.
-/

namespace CubeChains

open KhovanovB.CubeCommutes

variable {X A B : Type*}

/-- A labelling of the points is constant on the circles of `f`. -/
def Resp (f : X → A) (L : X → Bool) : Prop :=
  ∀ u v, f u = f v → L u = L v

/-- The labelling `L'` of the circles of `g` appears in the image of the labelling `L` of the
circles of `f` under the edge map at a crossing with strands through `p` and `q`: the labels
away from the crossing agree; if the crossing cuts a circle labelled `x` both parts are labelled
`x`, and if it cuts a circle labelled `1` exactly one part is labelled `x`; if it merges two
circles they are not both labelled `x`, and the merged circle is labelled `x` exactly when one of
them is. -/
def Edge (f : X → A) (g : X → B) (p q : X) (L L' : X → Bool) : Prop :=
  Resp f L ∧ Resp g L' ∧ (∀ z, f z ≠ f p → f z ≠ f q → L' z = L z) ∧
    (f p = f q → (L p = true → L' p = true ∧ L' q = true) ∧ (L p = false → L' p ≠ L' q)) ∧
    (f p ≠ f q → ¬ (L p = true ∧ L q = true) ∧ L' p = (L p || L q))

variable {f : X → A} {g : X → B} {p q : X} {L L' L'' : X → Bool}

/-- The first labelling of an edge is constant on circles. -/
theorem Edge.resp_left (h : Edge f g p q L L') : Resp f L :=
  h.1

/-- The second labelling of an edge is constant on circles. -/
theorem Edge.resp_right (h : Edge f g p q L L') : Resp g L' :=
  h.2.1

/-- Along an edge the labels away from the crossing do not change. -/
theorem Edge.off (h : Edge f g p q L L') {z : X} (hp : f z ≠ f p) (hq : f z ≠ f q) :
    L' z = L z :=
  h.2.2.1 z hp hq

/-- Along a merge, every point of the two merged circles gets the label of the merged circle. -/
theorem Edge.merge_on (h : Edge f g p q L L') (R : Refines f g p q) {z : X}
    (hz : f z = f p ∨ f z = f q) : L' z = (L p || L q) := by
  rw [← (h.2.2.2.2 R.1).2]
  exact h.resp_right z p ((R.coarse_eq_iff z).2 hz)

/-- Along a split, a point of the cut circle lies on one of the two parts. -/
theorem Refines.fine_of_coarse {f : X → A} {g : X → B} {p q : X} (R : Refines g f p q) {z : X}
    (hz : f z = f p) : g z = g p ∨ g z = g q :=
  (R.coarse_eq_iff z).1 hz

/-- Labels only change from `1` to `x` along an edge. -/
theorem Edge.mono (h : Edge f g p q L L') (hms : MergeOrSplit f g p q) {u : X}
    (hu : L u = true) : L' u = true := by
  by_cases he : f p = f q
  · have R := hms.split he
    by_cases hz : f u = f p
    · have hLp : L p = true := by rw [← h.resp_left u p hz]; exact hu
      obtain ⟨h1, h2⟩ := (h.2.2.2.1 he).1 hLp
      rcases Refines.fine_of_coarse R hz with h3 | h3
      · rw [h.resp_right u p h3]; exact h1
      · rw [h.resp_right u q h3]; exact h2
    · rw [h.off hz (fun h' => hz (h'.trans he.symm))]; exact hu
  · have R := hms.merge he
    by_cases hz : f u = f p ∨ f u = f q
    · rw [h.merge_on R hz]
      rcases hz with hz | hz
      · rw [← h.resp_left u p hz, hu]; rfl
      · rw [← h.resp_left u q hz, hu, Bool.or_true]
    · rw [h.off (fun h' => hz (Or.inl h')) (fun h' => hz (Or.inr h'))]; exact hu

/-- Two labellings in the image of one labelling under an edge are equal, unless the edge cuts
a circle labelled `1`, in which case they differ exactly on that circle. -/
theorem Edge.fwd (h : Edge f g p q L L') (h' : Edge f g p q L L'') (hms : MergeOrSplit f g p q)
    (hne : L' ≠ L'') : f p = f q ∧ L p = false ∧ ∀ u, L' u ≠ L'' u ↔ f u = f p := by
  by_cases he : f p = f q
  · have R := hms.split he
    have hoff : ∀ u, f u ≠ f p → L' u = L'' u := fun u hu => by
      rw [h.off hu (fun h0 => hu (h0.trans he.symm)), h'.off hu (fun h0 => hu (h0.trans he.symm))]
    by_cases hLp : L p = true
    · exfalso
      apply hne
      funext u
      by_cases hu : f u = f p
      · obtain ⟨a1, a2⟩ := (h.2.2.2.1 he).1 hLp
        obtain ⟨b1, b2⟩ := (h'.2.2.2.1 he).1 hLp
        rcases Refines.fine_of_coarse R hu with h3 | h3
        · rw [h.resp_right u p h3, h'.resp_right u p h3, a1, b1]
        · rw [h.resp_right u q h3, h'.resp_right u q h3, a2, b2]
      · exact hoff u hu
    · have hLp' : L p = false := by simpa using hLp
      have a := (h.2.2.2.1 he).2 hLp'
      have b := (h'.2.2.2.1 he).2 hLp'
      have hpne : L' p ≠ L'' p := by
        intro hp
        apply hne
        funext u
        by_cases hu : f u = f p
        · have hq : L' q = L'' q := by
            revert a b hp
            cases L' p <;> cases L' q <;> cases L'' p <;> cases L'' q <;> simp
          rcases Refines.fine_of_coarse R hu with h3 | h3
          · rw [h.resp_right u p h3, h'.resp_right u p h3, hp]
          · rw [h.resp_right u q h3, h'.resp_right u q h3, hq]
        · exact hoff u hu
      have hqne : L' q ≠ L'' q := by
        revert a b hpne
        cases L' p <;> cases L' q <;> cases L'' p <;> cases L'' q <;> simp
      refine ⟨he, hLp', fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
      · by_contra hu'
        exact hu (hoff u hu')
      · rcases Refines.fine_of_coarse R hu with h3 | h3
        · rw [h.resp_right u p h3, h'.resp_right u p h3]; exact hpne
        · rw [h.resp_right u q h3, h'.resp_right u q h3]; exact hqne
  · exfalso
    have R := hms.merge he
    apply hne
    funext u
    by_cases hz : f u = f p ∨ f u = f q
    · rw [h.merge_on R hz, h'.merge_on R hz]
    · rw [h.off (fun h0 => hz (Or.inl h0)) (fun h0 => hz (Or.inr h0)),
        h'.off (fun h0 => hz (Or.inl h0)) (fun h0 => hz (Or.inr h0))]

/-- Two labellings with the same image under an edge are equal, unless the edge merges two
circles into a circle labelled `x`, in which case they differ exactly on these two circles. -/
theorem Edge.bwd (h : Edge f g p q L L'') (h' : Edge f g p q L' L'') (hms : MergeOrSplit f g p q)
    (hne : L ≠ L') :
    f p ≠ f q ∧ L'' p = true ∧ ∀ u, L u ≠ L' u ↔ (f u = f p ∨ f u = f q) := by
  by_cases he : f p = f q
  · exfalso
    have R := hms.split he
    have hp : L p = L' p := by
      have a := h.2.2.2.1 he
      have b := h'.2.2.2.1 he
      revert a b
      cases L p <;> cases L' p <;> cases L'' p <;> cases L'' q <;> simp
    apply hne
    funext u
    by_cases hu : f u = f p
    · rw [h.resp_left u p hu, h'.resp_left u p hu, hp]
    · rw [← h.off hu (fun h0 => hu (h0.trans he.symm)),
        ← h'.off hu (fun h0 => hu (h0.trans he.symm))]
  · have R := hms.merge he
    have a := h.2.2.2.2 he
    have b := h'.2.2.2.2 he
    have hoff : ∀ u, ¬ (f u = f p ∨ f u = f q) → L u = L' u := fun u hz => by
      rw [← h.off (fun h0 => hz (Or.inl h0)) (fun h0 => hz (Or.inr h0)),
        ← h'.off (fun h0 => hz (Or.inl h0)) (fun h0 => hz (Or.inr h0))]
    have hon : ∀ u, (f u = f p → L u = L p ∧ L' u = L' p) ∧
        (f u = f q → L u = L q ∧ L' u = L' q) := fun u =>
      ⟨fun hu => ⟨h.resp_left u p hu, h'.resp_left u p hu⟩,
        fun hu => ⟨h.resp_left u q hu, h'.resp_left u q hu⟩⟩
    have key : L'' p = true ∧ L p ≠ L' p ∧ L q ≠ L' q := by
      by_contra hcon
      apply hne
      funext u
      by_cases hz : f u = f p ∨ f u = f q
      · have hpq : L p = L' p ∧ L q = L' q := by
          revert a b hcon
          cases L p <;> cases L' p <;> cases L q <;> cases L' q <;> cases L'' p <;> simp
        rcases hz with hz | hz
        · rw [((hon u).1 hz).1, ((hon u).1 hz).2, hpq.1]
        · rw [((hon u).2 hz).1, ((hon u).2 hz).2, hpq.2]
      · exact hoff u hz
    refine ⟨he, key.1, fun u => ⟨fun hu => ?_, fun hu => ?_⟩⟩
    · by_contra hz
      exact hu (hoff u hz)
    · rcases hu with hu | hu
      · rw [((hon u).1 hu).1, ((hon u).1 hu).2]; exact key.2.1
      · rw [((hon u).2 hu).1, ((hon u).2 hu).2]; exact key.2.2

/-- The edge relation only depends on the two circles through the marked points before and
after the crossing is changed: the marked points may be replaced by two points on the same
circles. -/
theorem Edge.of_pair {p' q' : X} (h : Edge f g p q L L') (hms : MergeOrSplit f g p q)
    (hf : (f p' = f p ∧ f q' = f q) ∨ (f p' = f q ∧ f q' = f p))
    (hg : (g p' = g p ∧ g q' = g q) ∨ (g p' = g q ∧ g q' = g p)) : Edge f g p' q' L L' := by
  have hoff : ∀ z, f z ≠ f p' → f z ≠ f q' → L' z = L z := by
    intro z hp hq
    rcases hf with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact h.off (e1 ▸ hp) (e2 ▸ hq)
    · exact h.off (e2 ▸ hq) (e1 ▸ hp)
  refine ⟨h.1, h.2.1, hoff, fun he' => ?_, fun hne' => ?_⟩
  · -- the crossing cuts a circle
    have he : f p = f q := by
      rcases hf with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e1, ← e2]; exact he'
      · rw [← e1, ← e2]; exact he'.symm
    have hLp : L p' = L p := by
      rcases hf with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact h.resp_left p' p e1
      · exact h.resp_left p' p (e1.trans he.symm)
    have a := h.2.2.2.1 he
    rw [hLp]
    rcases hg with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [h.resp_right p' p e1, h.resp_right q' q e2]
      exact a
    · rw [h.resp_right p' q e1, h.resp_right q' p e2]
      exact ⟨fun hL => ⟨(a.1 hL).2, (a.1 hL).1⟩, fun hL => (a.2 hL).symm⟩
  · -- the crossing joins two circles
    have hne : f p ≠ f q := by
      rcases hf with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [← e1, ← e2]; exact hne'
      · rw [← e1, ← e2]; exact hne'.symm
    have R := hms.merge hne
    have a := h.2.2.2.2 hne
    have hL' : L' p' = L' p := by
      rcases hg with ⟨e1, -⟩ | ⟨e1, -⟩
      · exact h.resp_right p' p e1
      · exact h.resp_right p' p (e1.trans R.2.1.symm)
    rw [hL']
    rcases hf with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [h.resp_left p' p e1, h.resp_left q' q e2]
      exact a
    · rw [h.resp_left p' q e1, h.resp_left q' p e2, Bool.or_comm]
      exact ⟨fun hL => a.1 ⟨hL.2, hL.1⟩, a.2⟩

end CubeChains
