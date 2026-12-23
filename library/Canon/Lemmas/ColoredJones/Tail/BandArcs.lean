/-
The arcs of an oriented code, two for each crossing.
-/
import Canon.Lemmas.ColoredJones.Tail.BandVertexSum
import Mathlib.Data.Fintype.BigOperators

/-!
# The arcs and the crossings

Each crossing has one leaving and one arriving arc on each of its two strands, and every arc
leaves and arrives exactly once.  Hence a sum over the states of the arcs of a product over the
crossings of factors in the two leaving, or the two arriving, arcs is the product of the sums.

## Main definitions

* `Diagram.PD.DiagramArc`: the arcs, sorted by their components.
* `Diagram.PD.outArc`, `Diagram.PD.inArc`: the arcs at a crossing.
-/

open Finset

namespace Diagram

namespace PD

variable (D : PD) (o : D.Orientation)

/-- The arcs of an oriented code, sorted by their components. -/
abbrev DiagramArc : Type :=
  Σ i, D.ComponentArc o i

/-- The arc that leaves a crossing on the strand with the given label. -/
abbrev outArc (c : D.Crossing) (b : Bool) : D.DiagramArc o :=
  ⟨D.componentOf (D.outDart o b c), ⟨D.outDart o b c, D.out_outDart o b c, rfl⟩⟩

/-- The arc that arrives at a crossing on the strand with the given label. -/
abbrev inArc (c : D.Crossing) (b : Bool) : D.DiagramArc o :=
  ⟨D.componentOf (D.outDart o b c), ⟨D.edge (D.opp (D.outDart o b c)),
    by rw [o.out_edge, o.out_opp, D.out_outDart]; rfl,
    by rw [componentOf_edge, componentOf_opp]⟩⟩

/-- An arc is determined by its dart. -/
theorem diagramArc_ext {a a' : D.DiagramArc o} (h : a.2.1 = a'.2.1) : a = a' := by
  obtain ⟨i, d, hd, hi⟩ := a
  obtain ⟨i', d', hd', hi'⟩ := a'
  dsimp only at h
  subst h
  obtain rfl : i = i' := hi.symm.trans hi'
  rfl

/-- A leaving dart is the leaving dart of its crossing and strand. -/
theorem eq_outDart {d : D.Dart} (hd : o.out d = true) : d = D.outDart o (D.isOver d) d.1 := by
  obtain ⟨c, i⟩ := d
  have h1 := D.outDart_fst o (D.isOver (c, i)) c
  have h2 := D.isOver_outDart o (D.isOver (c, i)) c
  have h3 := D.out_outDart o (D.isOver (c, i)) c
  obtain ⟨⟨c', i'⟩, hp⟩ : ∃ p, D.outDart o (D.isOver (c, i)) c = p := ⟨_, rfl⟩
  rw [hp] at h1 h2 h3 ⊢
  obtain rfl : c' = c := h1
  have key : ∀ b : Bool, ∀ i j : ZMod 4,
      (decide (i = 1 ∨ i = 3) == b) = (decide (j = 1 ∨ j = 3) == b) → i = j ∨ i = j + 2 := by decide
  rw [isOver_eq, isOver_eq] at h2
  rcases key _ _ _ h2.symm with h | h
  · rw [h]
  · exfalso
    have h4 := o.out_opp (c', i')
    rw [opp, ← h, h3, hd] at h4
    simp at h4

/-- Every arc leaves exactly one crossing on one strand. -/
theorem outArc_bijective : Function.Bijective fun p : D.Crossing × Bool => D.outArc o p.1 p.2 := by
  refine ⟨fun p q h => ?_, fun a => ?_⟩
  · have h' : D.outDart o p.2 p.1 = D.outDart o q.2 q.1 :=
      congrArg (fun a : D.DiagramArc o => a.2.1) h
    refine Prod.ext ?_ ?_
    · rw [← D.outDart_fst o p.2 p.1, h', D.outDart_fst]
    · rw [← D.isOver_outDart o p.2 p.1, h', D.isOver_outDart]
  · exact ⟨(a.2.1.1, D.isOver a.2.1), D.diagramArc_ext o (D.eq_outDart o a.2.2.1).symm⟩

/-- Every arc arrives at exactly one crossing on one strand. -/
theorem inArc_bijective : Function.Bijective fun p : D.Crossing × Bool => D.inArc o p.1 p.2 := by
  refine ⟨fun p q h => ?_, fun a => ?_⟩
  · have h' : D.edge (D.opp (D.outDart o p.2 p.1)) = D.edge (D.opp (D.outDart o q.2 q.1)) :=
      congrArg (fun a : D.DiagramArc o => a.2.1) h
    refine (D.outArc_bijective o).1 (D.diagramArc_ext o ?_)
    simpa [D.opp_opp] using congrArg D.opp (D.edgePerm.injective h')
  · obtain ⟨p, hp⟩ : ∃ p, p = D.opp (D.edge a.2.1) := ⟨_, rfl⟩
    have hout : o.out p = true := by rw [hp, o.out_opp, o.out_edge, a.2.2.1]; rfl
    refine ⟨(p.1, D.isOver p), D.diagramArc_ext o ?_⟩
    simp only [← D.eq_outDart o hout]
    rw [hp, D.opp_opp, D.edge_edge]

variable {D}

/-- A sum over the states of the arcs of a product over the crossings, when each arc belongs to
one crossing and label. -/
theorem sum_pi_prod_pairs {R : Type*} [CommRing R] {C E : Type*} [Fintype C] [Fintype E]
    [DecidableEq E] [DecidableEq C] {W : E → Type*} [∀ e, Fintype (W e)] (ψ : C → Bool → E)
    (hψ : Function.Bijective fun p : C × Bool => ψ p.1 p.2)
    (f : ∀ c, W (ψ c false) → W (ψ c true) → R) :
    ∑ t : ∀ e, W e, ∏ c, f c (t (ψ c false)) (t (ψ c true)) = ∏ c, ∑ x, ∑ y, f c x y := by
  let Ψ : C × Bool ≃ E := Equiv.ofBijective _ hψ
  let pairs : (∀ p : C × Bool, W (ψ p.1 p.2)) ≃ ∀ c, W (ψ c false) × W (ψ c true) :=
    { toFun := fun g c => (g (c, false), g (c, true))
      invFun := fun g p => match p with
        | (c, false) => (g c).1
        | (c, true) => (g c).2
      left_inv := fun g => funext fun p => by rcases p with ⟨c, _ | _⟩ <;> rfl
      right_inv := fun g => rfl }
  calc ∑ t : ∀ e, W e, ∏ c, f c (t (ψ c false)) (t (ψ c true))
      = ∑ g : ∀ c, W (ψ c false) × W (ψ c true), ∏ c, f c (g c).1 (g c).2 :=
        Fintype.sum_equiv ((Equiv.piCongrLeft W Ψ).symm.trans pairs) _ _ fun t => rfl
    _ = ∏ c, ∑ xy : W (ψ c false) × W (ψ c true), f c xy.1 xy.2 := by rw [Fintype.prod_sum]
    _ = ∏ c, ∑ x, ∑ y, f c x y := prod_congr rfl fun c _ => Fintype.sum_prod_type _

/-- A product over the arcs, sorted by the crossings. -/
theorem prod_arc_pairs {M : Type*} [CommMonoid M] {C E : Type*} [Fintype C] [Fintype E]
    (ψ : C → Bool → E) (hψ : Function.Bijective fun p : C × Bool => ψ p.1 p.2) (g : E → M) :
    ∏ e, g e = ∏ c, g (ψ c false) * g (ψ c true) := by
  rw [← hψ.prod_comp g, Fintype.prod_prod_type]
  simp [mul_comm]

end PD

end Diagram
