/-
First properties of drawn links.
-/
import Canon.Bridge.Proofs.LevineZemke.CarriedDots

/-!
# Drawn links

First properties of the double points of a drawn link and of the slots of its code.

## Main results

* `KhRTwo.isDoublePoint_iff_strand`: the double points are the places of the strands.
* `KhRTwo.crossingPoint_injective`: crossings lie over different points.
* `KhRTwo.exists_outSlot`: a slot, or the other end of its edge, is one by which a strand leaves.
-/

noncomputable section

open Set

namespace KhRTwo

section Link

variable (L : Canon.Link) (i : Fin L.numComponents) (t : ℝ) (k : ℤ)

/-- Curves have period one. -/
theorem curve_add_int : L.curve i (t + k) = L.curve i t := by
  simpa using (L.periodic i).int_mul k t

/-- So have their projections. -/
theorem shadow_add_int : L.shadow i (t + k) = L.shadow i t :=
  congrArg (fun x : EuclideanSpace ℝ (Fin 3) => (x 0, x 1)) (curve_add_int L i t k)

/-- These are continuous. -/
theorem continuous_shadow : Continuous (L.shadow i) := by
  have := (L.smooth i).continuous
  unfold Canon.Link.shadow
  fun_prop

/-- Their velocities have period one. -/
theorem deriv_shadow_add_int : deriv (L.shadow i) (t + k) = deriv (L.shadow i) t := by
  rw [← deriv_comp_add_const]
  exact congrArg (deriv · t) (funext fun s => shadow_add_int L i s k)

variable {L i t}

/-- Double points are those over which another point of the link lies. -/
theorem isDoublePoint_iff_exists_ne : L.IsDoublePoint (i, t) ↔
    ∃ j s, L.shadow j s = L.shadow i t ∧ L.curve j s ≠ L.curve i t := by
  constructor
  · rintro ⟨q, -, hne, hq⟩
    exact ⟨q.1, q.2, hq, fun e => hne (L.eq_imp _ _ _ _ e)⟩
  · rintro ⟨j, s, h, hne⟩
    refine ⟨(j, Int.fract s), ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_, ?_⟩
    · rintro ⟨rfl, l, rfl⟩
      rw [curve_add_int, ← curve_add_int L j (Int.fract s) ⌊s⌋, Int.fract_add_floor] at hne
      exact hne rfl
    · rw [← h, ← shadow_add_int L j (Int.fract s) ⌊s⌋, Int.fract_add_floor]

/-- Double points have period one. -/
theorem isDoublePoint_add_int : L.IsDoublePoint (i, t + k) ↔ L.IsDoublePoint (i, t) := by
  simp only [isDoublePoint_iff_exists_ne, shadow_add_int, curve_add_int]

end Link

section Drawing

variable {D : Canon.LinkDiagram} {L : Canon.Link} (V : D.Drawing L)
  {x y : Fin D.numCrossings × Bool} {i : Fin L.numComponents} {t : ℝ}

/-- Both strands of a crossing lie over its point. -/
theorem shadow_strand (x : Fin D.numCrossings × Bool) :
    L.shadow (V.strand x).1 (V.strand x).2 = V.crossingPoint x.1 := by
  obtain ⟨c, _ | _⟩ := x
  exacts [(V.meets c).symm, rfl]

/-- **The double points are the places of the strands.** -/
theorem isDoublePoint_iff_strand :
    L.IsDoublePoint (i, t) ↔ ∃ x, Canon.SameParam (V.strand x) (i, t) := by
  constructor
  · intro h
    rw [← Int.fract_add_floor t, isDoublePoint_add_int] at h
    obtain ⟨x, hx⟩ := (V.mem_range _).2 ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, h⟩
    exact ⟨x, by rw [hx], ⌊t⌋, by rw [hx]; exact (Int.fract_add_floor t).symm⟩
  · rintro ⟨x, rfl, k, hk⟩
    rw [show t = (V.strand x).2 + k from hk, isDoublePoint_add_int]
    exact ((V.mem_range _).1 ⟨x, rfl⟩).2

variable {V}

/-- One place belongs to one strand. -/
theorem eq_of_sameParam (hx : Canon.SameParam (V.strand x) (i, t))
    (hy : Canon.SameParam (V.strand y) (i, t)) : x = y := by
  obtain ⟨hxi, k, hk⟩ := hx
  obtain ⟨hyi, l, hl⟩ := hy
  have hx := ((V.mem_range _).1 ⟨x, rfl⟩).1
  have hy := ((V.mem_range _).1 ⟨y, rfl⟩).1
  refine V.injective (Prod.ext (hxi.trans hyi.symm) ?_)
  rw [← Int.fract_eq_self.2 hx, ← Int.fract_eq_self.2 hy, ← Int.fract_add_intCast _ k,
    ← Int.fract_add_intCast (V.strand y).2 l]
  exact congrArg Int.fract (hk.symm.trans hl)

variable (V)

/-- A free circle has no double point. -/
theorem not_isDoublePoint_freeCircle (k : Fin D.numFreeCircles) (t : ℝ) :
    ¬L.IsDoublePoint ((V.freeCircle k).1, t) := fun h =>
  let ⟨x, hx⟩ := (isDoublePoint_iff_strand V).1 h
  (V.freeCircle k).2 x hx.1

/-- Crossings lie over different points. -/
theorem crossingPoint_injective : Function.Injective V.crossingPoint := by
  intro c d h
  have hc := fun b => ((V.mem_range _).1 ⟨(c, b), rfl⟩).1
  have hd := ((V.mem_range _).1 ⟨(d, true), rfl⟩).1
  rcases V.generic.double _ _ _ (hc true) (hc false) hd (V.meets c) h with h | h | h
  · simpa using V.injective h
  · exact congrArg Prod.fst (V.injective h)
  · exact congrArg Prod.fst (V.injective h)

/-- The end of a strand that leaves its crossing. -/
theorem slotEnd_outSlot (x : Fin D.numCrossings × Bool) :
    V.slotEnd x.1 (D.outSlot x.1 x.2) = (L.curve (V.strand x).1 (V.strand x).2, true) := by
  obtain ⟨c, _ | _⟩ := x <;> cases h : D.isPositive c <;>
    simp [Canon.LinkDiagram.Drawing.slotEnd, Canon.LinkDiagram.outSlot, Canon.LinkDiagram.isUpper,
      Canon.LinkDiagram.isOutgoing, h]

/-- The end of a strand that comes to its crossing. -/
theorem slotEnd_inSlot (x : Fin D.numCrossings × Bool) :
    V.slotEnd x.1 (D.inSlot x.1 x.2) = (L.curve (V.strand x).1 (V.strand x).2, false) := by
  obtain ⟨c, _ | _⟩ := x <;> cases h : D.isPositive c <;>
    simp [Canon.LinkDiagram.Drawing.slotEnd, Canon.LinkDiagram.inSlot, Canon.LinkDiagram.isUpper,
      Canon.LinkDiagram.isOutgoing, h]

variable (D)

/-- A slot, or the other end of its edge, is one by which a strand leaves its crossing. -/
theorem exists_outSlot (z : Fin D.numCrossings × Fin 4) :
    ∃ x : Fin D.numCrossings × Bool, z = (x.1, D.outSlot x.1 x.2) ∨
      D.edge z = (x.1, D.outSlot x.1 x.2) := by
  have key : ∀ z, D.isOutgoing z = true → ∃ b, z = (z.1, D.outSlot z.1 b) := by
    rintro ⟨c, s⟩ h
    cases hp : D.isPositive c <;> fin_cases s <;>
      simp_all [Canon.LinkDiagram.outSlot, Canon.LinkDiagram.isOutgoing]
  cases h : D.isOutgoing z
  · obtain ⟨b, hb⟩ := key (D.edge z) ((D.edge_outgoing z).trans (congrArg not h))
    exact ⟨(_, b), .inr hb⟩
  · obtain ⟨b, hb⟩ := key z h
    exact ⟨(_, b), .inl hb⟩

end Drawing

end KhRTwo

end
