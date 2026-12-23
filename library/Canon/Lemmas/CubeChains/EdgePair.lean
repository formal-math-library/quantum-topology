/-
Edges of a cube of resolutions that create or absorb a circle: the labellings they pair.
-/
import Canon.Lemmas.CubeChains.LabelEdge

/-!
# Edges that pair labellings

An edge of a cube of resolutions that merges two circles is a bijection from the labellings in
which one of the two circles, say the one through the marked point `p`, carries the label `1`
(`false`) to all labellings of the merged state: the multiplication of `ℤ[x]/(x²)` by the unit.
Dually, an edge that cuts a circle in two is a bijection from all labellings to the labellings
of the cut state in which the part through `p` carries the label `x` (`true`): the coefficient of
`x` in the comultiplication.  These are the pairs of generators that are cancelled when a
Reidemeister move is shown to preserve Khovanov homology, and the Khovanov stable homotopy type.

The statements below give, for the edge relation `CubeChains.Edge` on labellings of points,
the partner of a labelling and its uniqueness, in both directions, for a merge and for a split,
and then the same for labellings of the circles themselves.

## Main results

* `CubeChains.Edge.existsUnique_of_merge`, `CubeChains.Edge.existsUnique_left_of_merge`: along a
  merge, the labellings with the label `1` at `p` correspond to all labellings.
* `CubeChains.Edge.existsUnique_left_of_split`, `CubeChains.Edge.existsUnique_of_split`: along a
  split, all labellings correspond to the labellings with the label `x` at `p`.
* `CubeChains.Edge.existsUnique_comp_of_merge`, `CubeChains.Edge.existsUnique_comp_left_of_merge`,
  `CubeChains.Edge.existsUnique_comp_left_of_split`, `CubeChains.Edge.existsUnique_comp_of_split`:
  the four statements for labellings of circles.
-/

namespace CubeChains

open KhovanovB.CubeCommutes

variable {X A B : Type*} {f : X → A} {g : X → B} {p q : X} {L L' : X → Bool}

section Merge

variable [DecidableEq A]

/-- Along an edge that merges the circles through `p` and `q`, a labelling with the label `1`
on the circle through `p` is sent to the labelling that gives the merged circle the label of
the circle through `q`. -/
theorem Edge.of_merge (R : Refines f g p q) (hL : Resp f L) (hp : L p = false) :
    Edge f g p q L fun z => if f z = f p then L q else L z := by
  have key : ∀ w, (f w = f p ∨ f w = f q) → (if f w = f p then L q else L w) = L q := by
    intro w hw
    by_cases h1 : f w = f p
    · rw [if_pos h1]
    · rw [if_neg h1]
      exact hL w q (hw.resolve_left h1)
  refine ⟨hL, ?_, ?_, fun he => absurd he R.1, fun _ => ⟨fun h => ?_, ?_⟩⟩
  · intro u v huv
    change (if f u = f p then L q else L u) = if f v = f p then L q else L v
    rcases (R.2.2 u v).1 huv with h | ⟨hu, hv⟩
    · rw [h, hL u v h]
    · rw [key u hu, key v hv]
  · intro z hzp _
    change (if f z = f p then L q else L z) = L z
    rw [if_neg hzp]
  · rw [hp] at h
    exact Bool.noConfusion h.1
  · change (if f p = f p then L q else L p) = (L p || L q)
    rw [if_pos rfl, hp, Bool.false_or]

omit [DecidableEq A] in
/-- **Merging a circle labelled `1`, forwards.**  Along an edge that merges the circles through
`p` and `q`, a labelling with the label `1` on the circle through `p` has exactly one image. -/
theorem Edge.existsUnique_of_merge (R : Refines f g p q) (hL : Resp f L) (hp : L p = false) :
    ∃! L', Edge f g p q L L' := by
  classical
  refine ⟨_, Edge.of_merge R hL hp, fun L'' h'' => ?_⟩
  by_contra hne
  exact R.1 (Edge.fwd h'' (Edge.of_merge R hL hp) (Or.inl R) hne).1

/-- Along an edge that merges the circles through `p` and `q`, a labelling of the merged state
is the image of the labelling that gives the circle through `p` the label `1` and the circle
through `q` the label of the merged circle. -/
theorem Edge.of_merge_left (R : Refines f g p q) (hL' : Resp g L') :
    Edge f g p q (fun z => if f z = f p then false else L' z) L' := by
  refine ⟨?_, hL', ?_, fun he => absurd he R.1, fun _ => ⟨fun h => ?_, ?_⟩⟩
  · intro u v huv
    change (if f u = f p then false else L' u) = if f v = f p then false else L' v
    rw [huv, hL' u v (R.of_fine_eq huv)]
  · intro z hzp _
    change L' z = if f z = f p then false else L' z
    rw [if_neg hzp]
  · have h1 : (if f p = f p then false else L' p) = true := h.1
    rw [if_pos rfl] at h1
    exact Bool.noConfusion h1
  · change L' p = ((if f p = f p then false else L' p) || if f q = f p then false else L' q)
    rw [if_pos rfl, if_neg (Ne.symm R.1), Bool.false_or]
    exact hL' p q R.2.1

omit [DecidableEq A] in
/-- **Merging a circle labelled `1`, backwards.**  Along an edge that merges the circles
through `p` and `q`, a labelling of the merged state is the image of exactly one labelling with
the label `1` on the circle through `p`. -/
theorem Edge.existsUnique_left_of_merge (R : Refines f g p q) (hL' : Resp g L') :
    ∃! L, L p = false ∧ Edge f g p q L L' := by
  classical
  refine ⟨_, ⟨if_pos rfl, Edge.of_merge_left R hL'⟩, fun L₂ h₂ => ?_⟩
  by_contra hne
  have key := ((Edge.bwd h₂.2 (Edge.of_merge_left R hL') (Or.inl R) hne).2.2 p).2 (Or.inl rfl)
  apply key
  show L₂ p = if f p = f p then false else L' p
  rw [h₂.1, if_pos rfl]

end Merge

section Split

/-- Along an edge that cuts the circle through `p` and `q`, a labelling of the cut state with
the label `x` on the part through `p` is the image of the labelling that gives the uncut circle
the label of the part through `q`. -/
theorem Edge.of_split_left [DecidableEq A] (R : Refines g f p q) (hL' : Resp g L')
    (hp : L' p = true) : Edge f g p q (fun z => if f z = f p then L' q else L' z) L' := by
  refine ⟨?_, hL', ?_, fun _ => ⟨fun h => ⟨hp, ?_⟩, fun h => ?_⟩, fun hne => absurd R.2.1 hne⟩
  · intro u v huv
    change (if f u = f p then L' q else L' u) = if f v = f p then L' q else L' v
    by_cases hu : f u = f p
    · rw [if_pos hu, if_pos (huv ▸ hu)]
    · rw [if_neg hu, if_neg (huv ▸ hu)]
      rcases (R.2.2 u v).1 huv with h | ⟨h, -⟩
      · exact hL' u v h
      · exact absurd ((R.coarse_eq_iff u).2 h) hu
  · intro z hzp _
    change L' z = if f z = f p then L' q else L' z
    rw [if_neg hzp]
  · have h1 : (if f p = f p then L' q else L' p) = true := h
    rwa [if_pos rfl] at h1
  · have h1 : (if f p = f p then L' q else L' p) = false := h
    rw [if_pos rfl] at h1
    rw [hp, h1]
    exact Bool.noConfusion

/-- **Splitting off a circle labelled `x`, backwards.**  Along an edge that cuts the circle
through `p` and `q`, a labelling of the cut state with the label `x` on the part through `p`
is the image of exactly one labelling. -/
theorem Edge.existsUnique_left_of_split (R : Refines g f p q) (hL' : Resp g L')
    (hp : L' p = true) : ∃! L, Edge f g p q L L' := by
  classical
  refine ⟨_, Edge.of_split_left R hL' hp, fun L₂ h₂ => ?_⟩
  by_contra hne
  exact (Edge.bwd h₂ (Edge.of_split_left R hL' hp) (Or.inr R) hne).1 R.2.1

/-- Along an edge that cuts the circle through `p` and `q`, a labelling is sent to the
labelling that gives the part through `p` the label `x` and the other part the label of the
uncut circle. -/
theorem Edge.of_split [DecidableEq B] (R : Refines g f p q) (hL : Resp f L) :
    Edge f g p q L fun z => if g z = g p then true else L z := by
  have hq : (if g q = g p then true else L q) = L p := by
    rw [if_neg (Ne.symm R.1)]
    exact hL q p R.2.1.symm
  refine ⟨hL, ?_, ?_, fun _ => ⟨fun h => ⟨if_pos rfl, ?_⟩, fun h => ?_⟩,
    fun hne => absurd R.2.1 hne⟩
  · intro u v huv
    change (if g u = g p then true else L u) = if g v = g p then true else L v
    rw [huv, hL u v (R.of_fine_eq huv)]
  · intro z hzp _
    change (if g z = g p then true else L z) = L z
    rw [if_neg fun h => hzp (R.of_fine_eq h)]
  · change (if g q = g p then true else L q) = true
    rw [hq, h]
  · change (if g p = g p then true else L p) ≠ if g q = g p then true else L q
    rw [if_pos rfl, hq, h]
    exact Bool.noConfusion

/-- **Splitting off a circle labelled `x`, forwards.**  Along an edge that cuts the circle
through `p` and `q`, a labelling has exactly one image with the label `x` on the part through
`p`. -/
theorem Edge.existsUnique_of_split (R : Refines g f p q) (hL : Resp f L) :
    ∃! L', L' p = true ∧ Edge f g p q L L' := by
  classical
  refine ⟨_, ⟨if_pos rfl, Edge.of_split R hL⟩, fun L₂ h₂ => ?_⟩
  by_contra hne
  have key := ((Edge.fwd h₂.2 (Edge.of_split R hL) (Or.inr R) hne).2.2 p).2 rfl
  apply key
  show L₂ p = if g p = g p then true else L p
  rw [h₂.1, if_pos rfl]

end Split

section Circles

open Function

/-- A labelling of the points that is constant on circles is a labelling of the circles. -/
theorem Resp.exists_comp_eq (hf : Surjective f) (hL : Resp f L) : ∃ l : A → Bool, l ∘ f = L :=
  ⟨fun a => L (surjInv hf a), funext fun x => hL _ _ (surjInv_eq hf (f x))⟩

/-- A labelling of the circles is a labelling of the points that is constant on circles. -/
theorem resp_comp (f : X → A) (l : A → Bool) : Resp f (l ∘ f) :=
  fun _ _ h => congrArg l h

/-- **Merging a circle labelled `1`, forwards, on circles.**  Along an edge that merges the
circles through `p` and `q`, a labelling of the circles with the label `1` on the circle through
`p` has exactly one image. -/
theorem Edge.existsUnique_comp_of_merge (hg : Surjective g)
    (R : Refines f g p q) (l : A → Bool) (hp : l (f p) = false) :
    ∃! l' : B → Bool, Edge f g p q (l ∘ f) (l' ∘ g) := by
  obtain ⟨L', hL', huniq⟩ := Edge.existsUnique_of_merge R (resp_comp f l) hp
  obtain ⟨l', rfl⟩ := Resp.exists_comp_eq hg hL'.resp_right
  exact ⟨l', hL', fun l'' h'' => hg.injective_comp_right (huniq _ h'')⟩

/-- **Merging a circle labelled `1`, backwards, on circles.**  Along an edge that merges the
circles through `p` and `q`, a labelling of the circles of the merged state is the image of
exactly one labelling with the label `1` on the circle through `p`. -/
theorem Edge.existsUnique_comp_left_of_merge (hf : Surjective f)
    (R : Refines f g p q) (l' : B → Bool) :
    ∃! l : A → Bool, l (f p) = false ∧ Edge f g p q (l ∘ f) (l' ∘ g) := by
  obtain ⟨L, hL, huniq⟩ := Edge.existsUnique_left_of_merge R (resp_comp g l')
  obtain ⟨l, rfl⟩ := Resp.exists_comp_eq hf hL.2.resp_left
  exact ⟨l, hL, fun l₂ h₂ => hf.injective_comp_right (huniq _ h₂)⟩

/-- **Splitting off a circle labelled `x`, backwards, on circles.**  Along an edge that cuts
the circle through `p` and `q`, a labelling of the circles of the cut state with the label `x`
on the part through `p` is the image of exactly one labelling. -/
theorem Edge.existsUnique_comp_left_of_split (hf : Surjective f)
    (R : Refines g f p q) (l' : B → Bool) (hp : l' (g p) = true) :
    ∃! l : A → Bool, Edge f g p q (l ∘ f) (l' ∘ g) := by
  obtain ⟨L, hL, huniq⟩ := Edge.existsUnique_left_of_split R (resp_comp g l') hp
  obtain ⟨l, rfl⟩ := Resp.exists_comp_eq hf hL.resp_left
  exact ⟨l, hL, fun l₂ h₂ => hf.injective_comp_right (huniq _ h₂)⟩

/-- **Splitting off a circle labelled `x`, forwards, on circles.**  Along an edge that cuts the
circle through `p` and `q`, a labelling of the circles has exactly one image with the label `x`
on the part through `p`. -/
theorem Edge.existsUnique_comp_of_split (hg : Surjective g)
    (R : Refines g f p q) (l : A → Bool) :
    ∃! l' : B → Bool, l' (g p) = true ∧ Edge f g p q (l ∘ f) (l' ∘ g) := by
  obtain ⟨L', hL', huniq⟩ := Edge.existsUnique_of_split R (resp_comp f l)
  obtain ⟨l', rfl⟩ := Resp.exists_comp_eq hg hL'.2.resp_right
  exact ⟨l', hL', fun l'' h'' => hg.injective_comp_right (huniq _ h'')⟩

end Circles

end CubeChains
