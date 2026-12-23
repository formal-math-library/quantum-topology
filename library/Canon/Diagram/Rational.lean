/-
The closures of a tangle diagram with four ends, and diagrams of 2-bridge links.
-/
import Canon.Diagram.RationalTangle
import Canon.Lemmas.Diagram.RationalTanglePlanar

/-!
# Closures of tangle diagrams and 2-bridge links

Joining the four ends of a plane tangle diagram `TangleB.PD 2 2` in two pairs of neighbours
gives a link diagram in the plane.  The two ways of doing so are the numerator and the
denominator closure; the denominator closure of the diagram of a rational tangle
(`Canon/Diagram/RationalTangle.lean`) is the diagram of a 2-bridge link.

## Main definitions

* `Diagram.numerator`, `Diagram.denominator`: the two closures of a plane tangle diagram with
  four ends.
* `Diagram.twoBridge`: the diagram of the 2-bridge link of a continued fraction.
-/

namespace Diagram

section Pull

variable {α β : Type*}

/-- The pairing of `β` induced by a pairing `σ` of `α` along a map `ι : β → α` with partial
inverse `ρ`: the partner of `b` is the point that `ι` sends to the partner of `ι b`. -/
def pull (σ : α → α) (ι : β → α) (ρ : α → Option β) (b : β) : β := (ρ (σ (ι b))).getD b

/-- The induced pairing sends `b` to `b'` when `σ` sends `ι b` to `ι b'`. -/
theorem pull_eq {σ : α → α} {ι : β → α} {ρ : α → Option β} (hρ : ∀ b, ρ (ι b) = some b)
    {b b' : β} (h : σ (ι b) = ι b') : pull σ ι ρ b = b' := by
  simp [pull, h, hρ]

/-- The pairing induced by an involution that preserves the range of `ι` is an involution. -/
theorem pull_pull {σ : α → α} {ι : β → α} {ρ : α → Option β} (h2 : ∀ x, σ (σ x) = x)
    (hρ : ∀ b, ρ (ι b) = some b) (hσ : ∀ b, ∃ b', σ (ι b) = ι b') (b : β) :
    pull σ ι ρ (pull σ ι ρ b) = b := by
  obtain ⟨b', hb'⟩ := hσ b
  rw [pull_eq hρ hb']
  apply pull_eq hρ
  rw [← hb', h2]

/-- The pairing induced by a map without fixed points that preserves the range of `ι` has no
fixed points. -/
theorem pull_ne {σ : α → α} {ι : β → α} {ρ : α → Option β} (h : ∀ x, σ x ≠ x)
    (hρ : ∀ b, ρ (ι b) = some b) (hσ : ∀ b, ∃ b', σ (ι b) = ι b') (b : β) :
    pull σ ι ρ b ≠ b := by
  obtain ⟨b', hb'⟩ := hσ b
  rw [pull_eq hρ hb']
  rintro rfl
  exact h _ hb'

end Pull

/-- Among four different ends of a tangle diagram with four ends every end occurs. -/
theorem end_mem_of_nodup : ∀ e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2, [e₁, e₁', e₂, e₂'].Nodup →
    ∀ c, c = e₁ ∨ c = e₁' ∨ c = e₂ ∨ c = e₂' := by decide

/-- After the ends `e₁`, `e₁'` and then the ends `e₂`, `e₂'` are cut out of the arcs of a tangle
diagram with four ends, the partner of a dart at a crossing is a dart at a crossing. -/
theorem exists_detach_detach_inl (T : TangleB.PD 2 2) {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2}
    (h : [e₁, e₁', e₂, e₂'].Nodup) (b : Fin T.numCrossings × ZMod 4) :
    ∃ b', detach (detach T.edge (Sum.inr e₁) (Sum.inr e₁')) (Sum.inr e₂) (Sum.inr e₂')
      (Sum.inl b) = Sum.inl b' := by
  rcases hb : detach (detach T.edge (Sum.inr e₁) (Sum.inr e₁')) (Sum.inr e₂) (Sum.inr e₂')
    (Sum.inl b) with d | c
  · exact ⟨d, rfl⟩
  · exfalso
    have hc := end_mem_of_nodup e₁ e₁' e₂ e₂' h c
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at h
    have := detach_detach_mem (x := Sum.inl b) T.edge_edge T.edge_ne
      (a := Sum.inr e₁) (b := Sum.inr e₁') (c := Sum.inr e₂) (d := Sum.inr e₂')
      (by simp [h]) (by simp [h]) (by simp [h]) (by simp [h]) (by simp [h]) (by simp [h])
      (by rw [hb]; simpa using hc)
    simp at this

/-- After the ends `e₁`, `e₁'` and then the ends `e₂`, `e₂'` are cut out of the arcs of a tangle
diagram with four ends, the partner of a dart at a crossing is its partner in the pairing induced
on the darts at the crossings. -/
theorem detach_detach_inl (T : TangleB.PD 2 2) {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2}
    (h : [e₁, e₁', e₂, e₂'].Nodup) (b : Fin T.numCrossings × ZMod 4) :
    detach (detach T.edge (Sum.inr e₁) (Sum.inr e₁')) (Sum.inr e₂) (Sum.inr e₂') (Sum.inl b) =
      Sum.inl (pull (detach (detach T.edge (Sum.inr e₁) (Sum.inr e₁')) (Sum.inr e₂) (Sum.inr e₂'))
        Sum.inl Sum.getLeft? b) := by
  obtain ⟨b', hb'⟩ := exists_detach_detach_inl T h b
  exact hb'.trans (congrArg Sum.inl
    (pull_eq (ι := Sum.inl) (ρ := Sum.getLeft?) (fun _ => rfl) hb').symm)

/-- The link diagram obtained from a plane tangle diagram with four ends by joining the end `e₁`
to the end `e₁'` and the end `e₂` to the end `e₂'` by two arcs without crossings, drawn outside
the strip.  For this the ends `e₁` and `e₁'` must be neighbours on the boundary of the strip, that
is, not opposite each other; then so are `e₂` and `e₂'`.  The crossings and their darts are those
of the tangle diagram.  A new component without crossings appears when `e₁` and `e₁'` are the two
ends of one arc of the tangle diagram, and when, after `e₁` and `e₁'` are joined, `e₂` and `e₂'`
are the two ends of one arc. -/
def closeUp (T : TangleB.PD 2 2) (e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2)
    (h : [e₁, e₁', e₂, e₂'].Nodup)
    (hadj : TangleB.PD.boundaryEquiv 2 2 e₁' ≠ TangleB.PD.boundaryEquiv 2 2 e₁ + 2) : PD where
  numCrossings := T.numCrossings
  edge := pull (detach (detach T.edge (Sum.inr e₁) (Sum.inr e₁')) (Sum.inr e₂) (Sum.inr e₂'))
    Sum.inl Sum.getLeft?
  edge_edge := pull_pull (detach_detach (detach_detach T.edge_edge _ _) _ _) (fun _ => rfl)
    (exists_detach_detach_inl T h)
  edge_ne := pull_ne (detach_ne (detach_ne T.edge_ne _ _) _ _) (fun _ => rfl)
    (exists_detach_detach_inl T h)
  isOver := PD.overOfOdd T.oddOver
  isOver_rot := PD.overOfOdd_rot T.oddOver
  loops := T.loops + (if T.edge (Sum.inr e₁) = Sum.inr e₁' then 1 else 0) +
    if detach T.edge (Sum.inr e₁) (Sum.inr e₁') (Sum.inr e₂) = Sum.inr e₂' then 1 else 0
  planar := ⟨⟨pull_pull (detach_detach (detach_detach T.edge_edge _ _) _ _) (fun _ => rfl)
    (exists_detach_detach_inl T h),
    faceCount_eq_of_closure T h hadj (detach_detach_inl T h) _⟩⟩

/-- The numerator closure of a plane tangle diagram with four ends: the link diagram obtained by
joining the top left end to the top right end, and the bottom left end to the bottom right end,
by two arcs without crossings.

See more: purcell-hyperbolic-knot-theory p.209
Convention: the closure is defined for every plane tangle diagram with four ends, rational or not; an arc of the tangle diagram whose two ends get joined becomes a component without crossings. -/
def numerator (T : TangleB.PD 2 2) : PD :=
  closeUp T endNW endNE endSW endSE (by decide) (by decide)

/-- The denominator closure of a plane tangle diagram with four ends: the link diagram obtained
by joining the top left end to the bottom left end, and the top right end to the bottom right
end, by two arcs without crossings.

See more: purcell-hyperbolic-knot-theory p.209
Convention: the closure is defined for every plane tangle diagram with four ends, rational or not; an arc of the tangle diagram whose two ends get joined becomes a component without crossings. -/
def denominator (T : TangleB.PD 2 2) : PD :=
  closeUp T endNW endSW endNE endSE (by decide) (by decide)

/-- The diagram `K[aₙ₋₁, …, a₁]` of a 2-bridge knot or link, given as the list
`[aₙ₋₁, …, a₁]`: the denominator closure of the rational tangle `T(0, aₙ₋₁, …, a₁)`.  The band of
the first entry `aₙ₋₁` is vertical.

See more: purcell-hyperbolic-knot-theory p.209
Convention: the entries may be any integers, zero included; the empty list gives the round circle. -/
def twoBridge (a : List ℤ) : PD := denominator (rationalTangle (0 :: a))

end Diagram
