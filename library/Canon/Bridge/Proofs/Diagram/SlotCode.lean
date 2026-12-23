import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Lemmas.Diagram.Component
import Canon.Other.Proofs.Lemmas.Knot.Erasure
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.ClassesSum

/-!
# Codes with the slots counted from a chosen dart

A code `Diagram.PD` becomes a code `Canon.UnorientedDiagram` once a dart is chosen at every
crossing to be the slot `0`.  `Diagram.PD.slotCode P ρ` is the code in which the slot `s` of a
crossing `c` is the dart `(c, ρ c + s)`; both `Diagram.PD.toUnoriented` and the codes under
`Diagram.PD.toLinkDiagram` are of this form.

## Main results

* `Diagram.PD.numComponents_slotCode`: the two counts of components agree.
* `Diagram.PD.isIso_slotCode`: every choice that puts the upper strand on the odd slots gives
  `P.toUnoriented` up to isomorphism.
* `Diagram.PD.Iso.isIso_toUnoriented`, `Diagram.PD.iso_of_isIso_toUnoriented`: relabellings
  correspond to isomorphisms.
-/

namespace Diagram

namespace PD

variable (P : PD)

/-- The slot `s` of a crossing `c` names its dart `(c, ρ c + s)`. -/
def slotAt (ρ : P.Crossing → ZMod 4) : Fin P.numCrossings × Fin 4 ≃ P.Dart where
  toFun x := (x.1, ρ x.1 + (ZMod.finEquiv 4) x.2)
  invFun d := (d.1, (ZMod.finEquiv 4).symm (d.2 - ρ d.1))
  left_inv x := by simp
  right_inv d := by simp

/-- A code, written with the slots counted from the dart `(c, ρ c)` at every crossing `c`. -/
abbrev slotCode (ρ : P.Crossing → ZMod 4) : Canon.UnorientedDiagram where
  numCrossings := P.numCrossings
  numFreeCircles := P.loops
  edge := (P.slotAt ρ).trans (P.edgePerm.trans (P.slotAt ρ).symm)
  edge_edge x := show (P.slotAt ρ).symm
      (P.edge (P.slotAt ρ ((P.slotAt ρ).symm (P.edge (P.slotAt ρ x))))) = x by
    rw [Equiv.apply_symm_apply, P.edge_edge, Equiv.symm_apply_apply]
  edge_ne x h := P.edge_ne (P.slotAt ρ x) ((P.slotAt ρ).symm_apply_eq.1 h)

/-- The code with the upper strands on the odd slots counts the slots from the turned darts. -/
theorem slotCode_slotShift : P.slotCode P.slotShift = P.toUnoriented := by
  have h : P.slotAt P.slotShift = P.slotMap := Equiv.ext fun x => Prod.ext rfl (add_comm _ _)
  simp only [slotCode, h]
  rfl

/-- The slots of a crossing are darts of that crossing. -/
@[simp] theorem slotAt_fst (ρ : P.Crossing → ZMod 4) (x : Fin P.numCrossings × Fin 4) :
    (P.slotAt ρ x).1 = x.1 := rfl

/-- The edges between the slots are the arcs between their darts. -/
theorem slotAt_edge (ρ : P.Crossing → ZMod 4) (x : Fin P.numCrossings × Fin 4) :
    P.slotAt ρ ((P.slotCode ρ).edge x) = P.edge (P.slotAt ρ x) :=
  (P.slotAt ρ).apply_symm_apply _

/-- Opposite slots are opposite darts. -/
theorem slotAt_opposite (ρ : P.Crossing → ZMod 4) (x : Fin P.numCrossings × Fin 4) :
    P.slotAt ρ ((P.slotCode ρ).opposite x) = P.opp (P.slotAt ρ x) := by
  refine Prod.ext rfl ?_
  have key : ∀ (s : Fin 4) (r : ZMod 4),
      r + (ZMod.finEquiv 4) (s + 2) = r + (ZMod.finEquiv 4) s + 2 := by decide
  exact key _ _

/-- A code with the slots renamed has the components of the code. -/
theorem numComponents_slotCode (ρ : P.Crossing → ZMod 4) :
    (P.slotCode ρ).numComponents = P.numComponentsB := by
  rw [Canon.UnorientedDiagram.numComponents_eq_card_quotient, ← P.card_component,
    ← Nat.card_eq_fintype_card]
  change _ + P.loops = Nat.card (Quotient P.componentSetoid ⊕ Fin P.loops)
  rw [Nat.card_sum, Nat.card_fin]
  congr 1
  refine Nat.card_congr (Quotient.congr (P.slotAt ρ) fun a b => ?_)
  refine (Canon.generatedSetoid_map_iff (P.slotAt ρ) (P.slotAt_edge ρ)
    (P.slotAt_opposite ρ)).symm.trans ?_
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact Setoid.eqvGen_le (r := fun x y => P.edge x = y ∨ P.opp x = y)
      (s := P.componentSetoid) (fun x y h => .rel _ _ (h.imp Eq.symm Eq.symm)) h
  · exact Setoid.eqvGen_le (r := fun x y => y = P.edge x ∨ y = P.opp x)
      (s := Canon.generatedSetoid P.edge P.opp) (fun x y h => .rel _ _ (h.imp Eq.symm Eq.symm)) h

/-- Counting from the dart `0` everywhere gives back a code read from an unoriented diagram. -/
theorem slotCode_zero_ofUnoriented (D : Canon.UnorientedDiagram) (h : D.IsPlanar) :
    (ofUnoriented D h).slotCode (fun _ => 0) = D := by
  have hm : ∀ x, (ofUnoriented D h).slotAt (fun _ => 0) x = x :=
    fun x => Prod.ext rfl (zero_add _)
  obtain ⟨n, l, edge, he, hne⟩ := D
  simp only [slotCode, ofUnoriented, Canon.UnorientedDiagram.mk.injEq, true_and, heq_eq_eq]
  refine Equiv.ext fun x => ?_
  exact (Equiv.symm_apply_eq _).2 ((congrArg edge (hm x)).trans (hm (edge x)).symm)

/-- Two choices that put the upper strand on the odd slots differ by half turns. -/
theorem sub_slotShift_even {ρ : P.Crossing → ZMod 4}
    (hρ : ∀ c, P.isOver (c, 1 + ρ c) = true) (c : P.Crossing) :
    ρ c - P.slotShift c = 0 ∨ ρ c - P.slotShift c = 2 := by
  have key : ∀ (b : Bool) (r : ZMod 4), (decide (1 + r = 1 ∨ 1 + r = 3) == b) = true →
      r - (if b then 0 else 1) = 0 ∨ r - (if b then 0 else 1) = 2 := by decide
  exact key (P.oddOver c) (ρ c) ((P.isOver_eq c _).symm.trans (hρ c))

/-- Every choice of the slots `0` that puts the upper strands on the odd slots gives the same
code up to isomorphism. -/
theorem isIso_slotCode {ρ : P.Crossing → ZMod 4} (hρ : ∀ c, P.isOver (c, 1 + ρ c) = true) :
    P.toUnoriented.IsIso (P.slotCode ρ) := by
  rw [← slotCode_slotShift]
  refine ⟨rfl, Equiv.refl _, fun c => decide (ρ c - P.slotShift c = 2), fun x => ?_⟩
  let φ : Fin P.numCrossings × Fin 4 → Fin P.numCrossings × Fin 4 :=
    fun x => (x.1, x.2 + if decide (ρ x.1 - P.slotShift x.1 = 2) then 2 else 0)
  have hφ : ∀ x, P.slotAt ρ (φ x) = P.slotAt P.slotShift x := by
    rintro ⟨c, s⟩
    have key : ∀ (r σ : ZMod 4) (s : Fin 4), r - σ = 0 ∨ r - σ = 2 →
        r + (ZMod.finEquiv 4) (s + if decide (r - σ = 2) then 2 else 0) =
          σ + (ZMod.finEquiv 4) s := by decide
    exact Prod.ext rfl (key _ _ s (P.sub_slotShift_even hρ c))
  apply (P.slotAt ρ).injective
  show P.slotAt ρ (φ ((P.slotCode P.slotShift).edge x)) = P.slotAt ρ ((P.slotCode ρ).edge (φ x))
  exact ((hφ _).trans (P.slotAt_edge P.slotShift x)).trans
    ((congrArg P.edge (hφ x)).symm.trans (P.slotAt_edge ρ _).symm)

variable {P} {Q : PD}

/-- A choice of slots pulled back along a relabelling puts the upper strands on the odd slots. -/
theorem isOver_slot_pullback {f : P.Crossing → Q.Crossing} {r : P.Crossing → ZMod 4}
    (ho : ∀ x i, Q.isOver (f x, i + r x) = P.isOver (x, i)) {ρ : Q.Crossing → ZMod 4}
    (hρ : ∀ c, Q.isOver (c, 1 + ρ c) = true) (x : P.Crossing) :
    P.isOver (x, 1 + (ρ (f x) - r x)) = true := by
  rw [← ho, add_assoc, sub_add_cancel]
  exact hρ (f x)

/-- The dart at the slot `1` of a code with the upper strands on the odd slots is over. -/
theorem isOver_one_add_slotShift (c : P.Crossing) : P.isOver (c, 1 + P.slotShift c) = true :=
  P.isOver_slotMap (c, (1 : ZMod 4))

/-- Relabelled codes give isomorphic codes with the upper strands on the odd slots. -/
theorem Iso.isIso_toUnoriented (h : P.Iso Q) : P.toUnoriented.IsIso Q.toUnoriented := by
  obtain ⟨hl, e, r, he, ho⟩ := h
  let ρ : P.Crossing → ZMod 4 := fun c => Q.slotShift (e c) - r c
  rw [← slotCode_slotShift Q]
  refine (P.isIso_slotCode (ρ := ρ) (isOver_slot_pullback ho isOver_one_add_slotShift)).trans
    ⟨hl, e, fun _ => false, fun x => ?_⟩
  have hm : ∀ x : Fin P.numCrossings × Fin 4, Q.slotAt Q.slotShift (Prod.map e id x) =
      (e (P.slotAt ρ x).1, (P.slotAt ρ x).2 + r (P.slotAt ρ x).1) :=
    fun x => Prod.ext rfl (by simp [slotAt, ρ]; ring)
  have hφ : ∀ x : Fin P.numCrossings × Fin 4,
      (e x.1, x.2 + if false = true then 2 else 0) = Prod.map e id x :=
    fun x => by simp [Prod.map]
  refine (hφ _).trans (((Q.slotAt Q.slotShift).injective ?_).trans
    (congrArg (Q.slotCode Q.slotShift).edge (hφ x)).symm)
  refine (hm _).trans (Eq.trans ?_ (Q.slotAt_edge _ _).symm)
  refine Eq.trans ?_ (congrArg Q.edge (hm x)).symm
  refine Eq.trans ?_ (he (P.slotAt ρ x).1 (P.slotAt ρ x).2).symm
  exact congrArg (fun d : P.Dart => (e d.1, d.2 + r d.1)) (P.slotAt_edge ρ x)

/-- Codes with isomorphic codes on the odd slots are relabellings of each other. -/
private theorem iso_of_isIso_toUnoriented (h : P.toUnoriented.IsIso Q.toUnoriented) : P.Iso Q := by
  obtain ⟨e, r, hv⟩ := (iso_iff _ _).1 (iso_ofUnoriented_toUnoriented P)
  obtain ⟨e₁, r₁, hv₁⟩ := (iso_iff _ _).1
    (h.iso_ofUnoriented P.isPlanar_toUnoriented Q.isPlanar_toUnoriented)
  obtain ⟨e₂, r₂, hv₂⟩ := (iso_iff _ _).1 (iso_ofUnoriented_toUnoriented Q)
  exact (iso_iff _ _).2 ⟨_, _, (hv.symm.trans hv₁).trans hv₂⟩

end PD

end Diagram
