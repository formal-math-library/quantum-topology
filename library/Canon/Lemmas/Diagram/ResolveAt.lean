import Canon.Lemmas.Diagram.CrossingChanges
import Canon.Lemmas.Diagram.ResolveCommute
import Canon.Lemmas.Diagram.PlanarResolve

/-!
# Smoothing and changing the crossing at a given place

The smoothing `Diagram.PD.resolve D c b` removes the crossing `c`, so the crossings of the result
are numbered anew and a second smoothing refers to a crossing of a different code.  To compute
with several smoothings of one code it is convenient to name a crossing by its place, a natural
number: `Diagram.PD.resolveAt D k b` smooths the crossing at the place `k`, and
`Diagram.PD.crossingChangeAt D k` changes it.  Equalities of codes can then be used for
rewriting.

## Main results

* `Diagram.PD.eq_of_isIsoVia_finCongr`: two codes that differ by the relabelling which keeps
  the places of the crossings and the labels of the darts are equal.
* `Diagram.PD.resolveAt_resolveAt`, `Diagram.PD.crossingChangeAt_resolveAt`: smoothings and
  changes at different places commute.
* `Diagram.PD.resolve_edge_unskip`, `Diagram.PD.resolve_isOver_unskip`: arcs and labels of a
  smoothed code at the crossing that comes from a given crossing.
* `Diagram.PD.ArcAt`, `Diagram.PD.OverAt`: an arc and a label of a code, the crossings being
  named by their places; `Diagram.PD.ArcAt.resolveAt`, `Diagram.PD.ArcAt.resolveAt_through`,
  `Diagram.PD.OverAt.resolveAt`: the arcs and labels of a smoothed code.
-/

namespace Diagram

namespace PD

/-- Two codes that differ by the relabelling which keeps the place of every crossing and the
labels of all darts are equal. -/
theorem eq_of_isIsoVia_finCongr {D D' : PD} (h : D.numCrossings = D'.numCrossings)
    (hiso : D.IsIsoVia D' (finCongr h) fun _ => 0) : D = D' := by
  obtain ⟨hl, he, ho⟩ := hiso
  refine ext' h (fun d => ?_) (fun d => ?_) hl
  · have h1 := he d.1 d.2
    rwa [add_zero, add_zero] at h1
  · have h1 := ho d.1 d.2
    rwa [add_zero] at h1

variable (D : PD)

/-- The code `D` with the crossing at the place `k` smoothed; the code itself if there is no
such crossing. -/
def resolveAt (k : ℕ) (b : Bool) : PD :=
  if h : k < D.numCrossings then D.resolve ⟨k, h⟩ b else D

/-- The code `D` with the crossing at the place `k` changed; the code itself if there is no such
crossing. -/
def crossingChangeAt (k : ℕ) : PD :=
  if h : k < D.numCrossings then D.crossingChange ⟨k, h⟩ else D

variable {D}

/-- The smoothing at the place of a crossing is the smoothing of that crossing. -/
theorem resolveAt_of_lt {k : ℕ} (h : k < D.numCrossings) (b : Bool) :
    D.resolveAt k b = D.resolve ⟨k, h⟩ b :=
  dif_pos h

/-- The change at the place of a crossing is the change of that crossing. -/
theorem crossingChangeAt_of_lt {k : ℕ} (h : k < D.numCrossings) :
    D.crossingChangeAt k = D.crossingChange ⟨k, h⟩ :=
  dif_pos h

variable (D)

/-- Smoothing at the place of the crossing `c` smooths `c`. -/
theorem resolveAt_val (c : D.Crossing) (b : Bool) : D.resolveAt c.val b = D.resolve c b :=
  dif_pos c.isLt

/-- Changing at the place of the crossing `c` changes `c`. -/
theorem crossingChangeAt_val (c : D.Crossing) : D.crossingChangeAt c.val = D.crossingChange c :=
  dif_pos c.isLt

variable {D}

/-- Smoothing at the place of a crossing leaves one crossing less. -/
theorem numCrossings_resolveAt {k : ℕ} (h : k < D.numCrossings) (b : Bool) :
    (D.resolveAt k b).numCrossings = D.numCrossings - 1 := by
  rw [resolveAt_of_lt h]
  rfl

/-- Smoothing a crossing of a planar code gives a planar code. -/
theorem IsPlanar.resolveAt (hD : D.IsPlanar) (k : ℕ) (b : Bool) : (D.resolveAt k b).IsPlanar := by
  unfold PD.resolveAt
  split_ifs
  · exact hD.resolve _ b
  · exact hD

/-- Changing a crossing of a planar code gives a planar code. -/
theorem IsPlanar.crossingChangeAt (hD : D.IsPlanar) (k : ℕ) :
    (D.crossingChangeAt k).IsPlanar := by
  unfold PD.crossingChangeAt
  split_ifs
  · exact (D.crossingChange_isPlanar_iff _).2 hD
  · exact hD

/-- **Smoothings at different places commute.** Smoothing the crossing at the place `k'` and
then the crossing at a smaller place `k` gives the same code as smoothing the crossing at the
place `k` and then the crossing at the place `k' - 1`, which comes from the crossing at `k'`. -/
theorem resolveAt_resolveAt {k k' : ℕ} (h : k < k') (hk' : k' < D.numCrossings) (b b' : Bool) :
    (D.resolveAt k' b').resolveAt k b = (D.resolveAt k b).resolveAt (k' - 1) b' := by
  have hk : k < D.numCrossings := h.trans hk'
  have hne : (⟨k', hk'⟩ : D.Crossing) ≠ ⟨k, hk⟩ := fun e => absurd (congrArg Fin.val e) (by
    simp only
    omega)
  have h1 : k < (D.resolve ⟨k', hk'⟩ b').numCrossings := by
    change k < D.numCrossings - 1
    omega
  have h2 : k' - 1 < (D.resolve ⟨k, hk⟩ b).numCrossings := by
    change k' - 1 < D.numCrossings - 1
    omega
  have e1 : (⟨k, h1⟩ : (D.resolve ⟨k', hk'⟩ b').Crossing) = unskip ⟨k', hk'⟩ ⟨k, hk⟩ hne.symm :=
    Fin.ext (by rw [unskip_val, if_pos h])
  have e2 : (⟨k' - 1, h2⟩ : (D.resolve ⟨k, hk⟩ b).Crossing) = unskip ⟨k, hk⟩ ⟨k', hk'⟩ hne :=
    Fin.ext (by rw [unskip_val, if_neg (by simp only; omega)])
  rw [resolveAt_of_lt hk', resolveAt_of_lt hk, resolveAt_of_lt h1, resolveAt_of_lt h2, e1, e2]
  exact D.resolve_resolve_comm hne b' b

/-- **A change and a smoothing at different places commute.** -/
theorem crossingChangeAt_resolveAt {k k' : ℕ} (h : k < k') (hk' : k' < D.numCrossings)
    (b : Bool) :
    (D.resolveAt k' b).crossingChangeAt k = (D.crossingChangeAt k).resolveAt k' b := by
  have hk : k < D.numCrossings := h.trans hk'
  have hne : (⟨k, hk⟩ : D.Crossing) ≠ ⟨k', hk'⟩ := fun e => absurd (congrArg Fin.val e) (by
    simp only
    omega)
  have h1 : k < (D.resolve ⟨k', hk'⟩ b).numCrossings := by
    change k < D.numCrossings - 1
    omega
  have e1 : (⟨k, h1⟩ : (D.resolve ⟨k', hk'⟩ b).Crossing) = unskip ⟨k', hk'⟩ ⟨k, hk⟩ hne :=
    Fin.ext (by rw [unskip_val, if_pos h])
  have h2 : k' < (D.crossingChange ⟨k, hk⟩).numCrossings := hk'
  rw [resolveAt_of_lt hk', crossingChangeAt_of_lt hk, crossingChangeAt_of_lt h1,
    resolveAt_of_lt h2, e1]
  exact (D.resolve_crossingChange_of_ne hne b).symm

/-- An arc of a smoothed code, read at the crossings that come from two crossings of the code. -/
theorem resolve_edge_unskip {c c₁ c₂ : D.Crossing} (b : Bool) (h1 : c₁ ≠ c) (h2 : c₂ ≠ c)
    {k k' : ZMod 4} (h : D.resolveEdge c b (c₁, k) = (c₂, k')) :
    (D.resolve c b).edge (unskip c c₁ h1, k) = (unskip c c₂ h2, k') := by
  apply D.resolveDart_injective c b
  rw [D.resolveDart_edge c b]
  change D.resolveEdge c b (skip c (unskip c c₁ h1), k) = (skip c (unskip c c₂ h2), k')
  rw [skip_unskip, skip_unskip]
  exact h

/-- The labels of a smoothed code at the crossing that comes from a crossing of the code. -/
theorem resolve_isOver_unskip {c c₁ : D.Crossing} (b : Bool) (h1 : c₁ ≠ c) (k : ZMod 4) :
    (D.resolve c b).isOver (unskip c c₁ h1, k) = D.isOver (c₁, k) := by
  change D.isOver (skip c (unskip c c₁ h1), k) = _
  rw [skip_unskip]

/-! ### Arcs and labels by places -/

/-- The arc of `D` at the dart `t` of the crossing at the place `k` ends at the dart `t'` of the
crossing at the place `k'`. -/
def ArcAt (D : PD) (k : ℕ) (t : ZMod 4) (k' : ℕ) (t' : ZMod 4) : Prop :=
  ∃ (h : k < D.numCrossings) (h' : k' < D.numCrossings), D.edge (⟨k, h⟩, t) = (⟨k', h'⟩, t')

/-- The dart `t` of the crossing of `D` at the place `k` has the label `o`. -/
def OverAt (D : PD) (k : ℕ) (t : ZMod 4) (o : Bool) : Prop :=
  ∃ h : k < D.numCrossings, D.isOver (⟨k, h⟩, t) = o

/-- An arc can be read from either of its two ends. -/
theorem ArcAt.symm {k k' : ℕ} {t t' : ZMod 4} (h : D.ArcAt k t k' t') : D.ArcAt k' t' k t := by
  obtain ⟨hk, hk', h⟩ := h
  exact ⟨hk', hk, by rw [← h, D.edge_edge]⟩

/-- An arc of a code between crossings other than the one at the place `m` is an arc of the code
with that crossing smoothed; the crossings after the place `m` move one place down. -/
theorem ArcAt.resolveAt {k k' m l l' : ℕ} {t t' : ZMod 4} (h : D.ArcAt k t k' t') (b : Bool)
    (hl : k < m ∧ l = k ∨ m < k ∧ l + 1 = k) (hl' : k' < m ∧ l' = k' ∨ m < k' ∧ l' + 1 = k') :
    (D.resolveAt m b).ArcAt l t l' t' := by
  obtain ⟨hk, hk', h⟩ := h
  by_cases hm : m < D.numCrossings
  · have h1 : (⟨k, hk⟩ : D.Crossing) ≠ ⟨m, hm⟩ := fun e => absurd (congrArg Fin.val e) (by
      simp only
      omega)
    have h2 : (⟨k', hk'⟩ : D.Crossing) ≠ ⟨m, hm⟩ := fun e => absurd (congrArg Fin.val e) (by
      simp only
      omega)
    have key := resolve_edge_unskip (c := ⟨m, hm⟩) b h1 h2
      ((D.resolveEdge_of_ne ⟨m, hm⟩ b (⟨k, hk⟩, t) h1 (by rw [h]; exact h2)).trans h)
    have e1 : (unskip ⟨m, hm⟩ ⟨k, hk⟩ h1).val = l := by
      rw [unskip_val]
      simp only
      split_ifs <;> omega
    have e2 : (unskip ⟨m, hm⟩ ⟨k', hk'⟩ h2).val = l' := by
      rw [unskip_val]
      simp only
      split_ifs <;> omega
    rw [resolveAt_of_lt hm]
    refine ⟨e1 ▸ (unskip ⟨m, hm⟩ ⟨k, hk⟩ h1).isLt, e2 ▸ (unskip ⟨m, hm⟩ ⟨k', hk'⟩ h2).isLt, ?_⟩
    have e1' : (⟨l, e1 ▸ (unskip ⟨m, hm⟩ ⟨k, hk⟩ h1).isLt⟩ : (D.resolve ⟨m, hm⟩ b).Crossing) =
        unskip ⟨m, hm⟩ ⟨k, hk⟩ h1 := Fin.ext e1.symm
    have e2' : (⟨l', e2 ▸ (unskip ⟨m, hm⟩ ⟨k', hk'⟩ h2).isLt⟩ : (D.resolve ⟨m, hm⟩ b).Crossing) =
        unskip ⟨m, hm⟩ ⟨k', hk'⟩ h2 := Fin.ext e2.symm
    rw [e1', e2']
    exact key
  · have e : D.resolveAt m b = D := dif_neg hm
    rw [e]
    obtain rfl : l = k := by omega
    obtain rfl : l' = k' := by omega
    exact ⟨hk, hk', h⟩

/-- The labels of the darts of a code with a crossing smoothed are those of the code; the
crossings after the place `m` of the smoothed crossing move one place down. -/
theorem OverAt.resolveAt {k m l : ℕ} {t : ZMod 4} {o : Bool} (h : D.OverAt k t o) (b : Bool)
    (hl : k < m ∧ l = k ∨ m < k ∧ l + 1 = k) : (D.resolveAt m b).OverAt l t o := by
  obtain ⟨hk, h⟩ := h
  by_cases hm : m < D.numCrossings
  · have h1 : (⟨k, hk⟩ : D.Crossing) ≠ ⟨m, hm⟩ := fun e => absurd (congrArg Fin.val e) (by
      simp only
      omega)
    have e1 : (unskip ⟨m, hm⟩ ⟨k, hk⟩ h1).val = l := by
      rw [unskip_val]
      simp only
      split_ifs <;> omega
    have e1' : (⟨l, e1 ▸ (unskip ⟨m, hm⟩ ⟨k, hk⟩ h1).isLt⟩ : (D.resolve ⟨m, hm⟩ b).Crossing) =
        unskip ⟨m, hm⟩ ⟨k, hk⟩ h1 := Fin.ext e1.symm
    rw [resolveAt_of_lt hm]
    refine ⟨e1 ▸ (unskip ⟨m, hm⟩ ⟨k, hk⟩ h1).isLt, ?_⟩
    rw [e1', resolve_isOver_unskip]
    exact h
  · have e : D.resolveAt m b = D := dif_neg hm
    rw [e]
    obtain rfl : l = k := by omega
    exact ⟨hk, h⟩

/-- An arc of a code that ends at the crossing at the place `m` is continued, in the code with
that crossing smoothed, along the arc of the smoothing and the arc of the code that follows it,
when that arc leads away from the crossing. -/
theorem ArcAt.resolveAt_through {k k' m l l' : ℕ} {t t' s s' : ZMod 4} {o : Bool}
    (h : D.ArcAt k t m s) (ho : D.OverAt m s o) (b : Bool)
    (hs : (if o = b then s + 1 else s - 1) = s') (h' : D.ArcAt m s' k' t')
    (hl : k < m ∧ l = k ∨ m < k ∧ l + 1 = k) (hl' : k' < m ∧ l' = k' ∨ m < k' ∧ l' + 1 = k') :
    (D.resolveAt m b).ArcAt l t l' t' := by
  obtain ⟨hk, hm, h⟩ := h
  obtain ⟨_, ho⟩ := ho
  obtain ⟨_, hk', h'⟩ := h'
  have h1 : (⟨k, hk⟩ : D.Crossing) ≠ ⟨m, hm⟩ := fun e => absurd (congrArg Fin.val e) (by
    simp only
    omega)
  have h2 : (⟨k', hk'⟩ : D.Crossing) ≠ ⟨m, hm⟩ := fun e => absurd (congrArg Fin.val e) (by
    simp only
    omega)
  have hsm : D.smooth (fun _ => b) (⟨m, hm⟩, s) = (⟨m, hm⟩, s') := by
    unfold smooth
    rw [ho, ← hs]
    split_ifs <;> rfl
  have hE : D.resolveEdge ⟨m, hm⟩ b (⟨k, hk⟩, t) = (⟨k', hk'⟩, t') := by
    rw [D.resolveEdge_of_edge ⟨m, hm⟩ b (⟨k, hk⟩, t) h1 (by rw [h])
      (by rw [h, hsm, h']; exact h2), h, hsm, h']
  have key := resolve_edge_unskip (c := ⟨m, hm⟩) b h1 h2 hE
  have e1 : (unskip ⟨m, hm⟩ ⟨k, hk⟩ h1).val = l := by
    rw [unskip_val]
    simp only
    split_ifs <;> omega
  have e2 : (unskip ⟨m, hm⟩ ⟨k', hk'⟩ h2).val = l' := by
    rw [unskip_val]
    simp only
    split_ifs <;> omega
  rw [resolveAt_of_lt hm]
  refine ⟨e1 ▸ (unskip ⟨m, hm⟩ ⟨k, hk⟩ h1).isLt, e2 ▸ (unskip ⟨m, hm⟩ ⟨k', hk'⟩ h2).isLt, ?_⟩
  have e1' : (⟨l, e1 ▸ (unskip ⟨m, hm⟩ ⟨k, hk⟩ h1).isLt⟩ : (D.resolve ⟨m, hm⟩ b).Crossing) =
      unskip ⟨m, hm⟩ ⟨k, hk⟩ h1 := Fin.ext e1.symm
  have e2' : (⟨l', e2 ▸ (unskip ⟨m, hm⟩ ⟨k', hk'⟩ h2).isLt⟩ : (D.resolve ⟨m, hm⟩ b).Crossing) =
      unskip ⟨m, hm⟩ ⟨k', hk'⟩ h2 := Fin.ext e2.symm
  rw [e1', e2']
  exact key

end PD

end Diagram
