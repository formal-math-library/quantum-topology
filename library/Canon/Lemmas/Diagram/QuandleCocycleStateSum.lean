/-
The 2-cocycle state sum as an element of the group ring.
-/
import Canon.Lemmas.Diagram.QuandleCocycleSum
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Reidemeister.Assembly
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The 2-cocycle state sum in the group ring

Colourings with equally many terms of each weight give equal sums in the group ring, so the
numbers of `Canon.Lemmas.Diagram.QuandleCocycleSum` determine the state sum.  They are invariant
for every quandle, the empty one included; two diagrams of one link have the same numbers; and
changing the cocycle by a coboundary changes the weight of no colouring, as the factors at the
two ends of every edge cancel.

## Main results

* `Diagram.PD.cocycleCount_eq_of_equivalent`: invariance under sequences of oriented moves;
* `Diagram.PD.cocycleCount_eq_of_isDiagramOf`: two diagrams of one link;
* `Diagram.PD.prod_cocycleWeight_eq_of_cohomologous`: the coboundary cancels;
* `Diagram.PD.sum_colourings_eq_sum`: from the numbers to sums in the group ring.
-/

open Function Quandles Quandle
open scoped Manifold

namespace Diagram

namespace PD

variable {X : Type*} [Quandle X] {G : Type*} [CommGroup G] {φ φ' : X → X → G}

/-- Without an element of the quandle only the empty diagram has a colouring. -/
theorem cocycleCount_eq_zero_of_isEmpty [IsEmpty X] {D : PD} (o : D.Orientation)
    (h : D.numComponentsB ≠ 0) (g : G) : D.cocycleCount φ o g = 0 := by
  rw [cocycleCount]
  rcases Nat.eq_zero_or_pos D.numCrossings with h0 | hpos
  · have hl : D.loops ≠ 0 := fun hl => h ((numComponents_eq_zero_iff D).2 ⟨h0, hl⟩)
    rw [Nat.card_of_isEmpty (α := X), zero_pow hl, mul_zero]
  · have : IsEmpty (D.Dart → X) := ⟨fun θ => isEmptyElim (θ (⟨0, hpos⟩, 0))⟩
    rw [Nat.card_of_isEmpty, zero_mul]

/-- The empty diagram has one colouring, of weight one. -/
theorem cocycleCount_of_empty [DecidableEq G] {D : PD} (o : D.Orientation)
    (hc : D.numCrossings = 0) (hl : D.loops = 0) (g : G) :
    D.cocycleCount φ o g = if 1 = g then 1 else 0 := by
  have : IsEmpty D.Crossing := ⟨fun c => absurd c.2 (by omega)⟩
  rw [cocycleCount, hl, pow_zero, mul_one]
  split_ifs with hg
  · refine Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨⟨fun d => isEmptyElim d.1,
      fun d => isEmptyElim d.1, fun d => isEmptyElim d.1, ?_⟩⟩⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty, hg]
  · refine Nat.card_eq_zero.2 (Or.inl ⟨fun θ => hg ?_⟩)
    exact (Fintype.prod_empty _).symm.trans θ.2.2.2

/-- **Invariance.**  Oriented Reidemeister moves and relabellings keep the number of colourings
of each weight, for every quandle. -/
theorem cocycleCount_eq_of_equivalent (hd : ∀ x, φ x x = 1)
    (hc : ∀ x y z, φ x z * φ (z ◃ x) (z ◃ y) = φ x y * φ (y ◃ x) z)
    {S : Set (Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)} {E E' : Σ D : PD, D.Orientation}
    (h : OrientedReidemeisterEquivalent S E E') (g : G) :
    E.1.cocycleCount φ E.2 g = E'.1.cocycleCount φ E'.2 g := by
  classical
  rcases isEmpty_or_nonempty X with hX | hX
  swap
  · exact cocycleCount_eq_of_orientedReidemeisterEquivalent hd hc h g
  by_cases h0 : E.1.numComponentsB = 0
  · obtain ⟨a, b⟩ := (numComponents_eq_zero_iff _).1 h0
    obtain ⟨a', b'⟩ := (numComponents_eq_zero_iff _).1 (h.numComponents_eq ▸ h0)
    rw [cocycleCount_of_empty E.2 a b, cocycleCount_of_empty E'.2 a' b']
  · rw [cocycleCount_eq_zero_of_isEmpty E.2 h0,
      cocycleCount_eq_zero_of_isEmpty E'.2 (h.numComponents_eq ▸ h0)]

/-- Two diagrams of one link have the same number of colourings of each weight. -/
theorem cocycleCount_eq_of_isDiagramOf (hd : ∀ x, φ x x = 1)
    (hc : ∀ x y z, φ x z * φ (z ◃ x) (z ◃ y) = φ x y * φ (y ◃ x) z) {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {P P' : PD} {o : P.Orientation} {o' : P'.Orientation} (h : P.IsDiagramOf o L)
    (h' : P'.IsDiagramOf o' L) (g : G) :
    P.cocycleCount φ o g = P'.cocycleCount φ o' g :=
  cocycleCount_eq_of_equivalent (E := ⟨P, o⟩) (E' := ⟨P', o'⟩) hd hc
    (h.orientedReidemeisterEquivalent h') g

/-! ### Cohomologous cocycles -/

/-- The factor of a coboundary at a signed colour: the value at the colour for an end where the
strand leaves, its inverse for an end where it arrives. -/
private theorem weight_cohomologous {ψ : X → G}
    (h : ∀ x y, φ' x y = φ x y * ψ (y ◃ x) * (ψ x)⁻¹) (x w : Signed X) :
    Signed.weight φ' x w = Signed.weight φ x w *
      ((if x.positive then ψ x.colour else (ψ x.colour)⁻¹) *
        (if x.positive then (ψ (w ◃ x).colour)⁻¹ else ψ (w ◃ x).colour)) := by
  obtain ⟨x, bx⟩ := x
  obtain ⟨w, bw⟩ := w
  cases bx <;> cases bw <;>
    simp [Signed.weight, Shelf.act, h, Rack.act_invAct_eq, mul_comm, mul_left_comm, mul_assoc]

/-- **A coboundary cancels in the product of the weights of every colouring.** -/
theorem prod_cocycleWeight_eq_of_cohomologous {ψ : X → G}
    (h : ∀ x y, φ' x y = φ x y * ψ (y ◃ x) * (ψ x)⁻¹) (D : PD) (o : D.Orientation)
    (θ : D.Dart → X) (hθ : ∀ d, θ (D.edge d) = θ d)
    (hr : ∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ) d) :
    ∏ c, D.cocycleWeight φ' o θ c = ∏ c, D.cocycleWeight φ o θ c := by
  classical
  let p : D.Dart → G := fun d => if o.out d then ψ (θ d) else (ψ (θ d))⁻¹
  have hpair : ∀ d, p d * p (D.edge d) = 1 := fun d => by
    show (if o.out d then _ else _) * (if o.out (D.edge d) then _ else _) = _
    rw [o.out_edge, hθ]
    cases o.out d <;> simp
  have hall : ∏ d, p d = 1 :=
    Finset.prod_involution (fun d _ => D.edge d) (fun d _ => hpair d) (fun d _ _ => D.edge_ne d)
      (fun d _ => Finset.mem_univ _) (fun d _ => D.edge_edge d)
  have hone : ∀ c, D.cocycleWeight φ' o θ c = D.cocycleWeight φ o θ c * ∏ i, p (c, i) := by
    intro c
    obtain ⟨k, hk⟩ : ∃ k, D.isOver (c, k) = false := by
      cases hk : D.isOver (c, 0) with
      | false => exact ⟨0, hk⟩
      | true => exact ⟨0 + 1, by rw [D.isOver_rot, hk]; rfl⟩
    obtain ⟨e1, e2⟩ := (D.forall_quandleRule_iff _ _ hk).1 fun i => hr (c, i)
    rw [D.cocycleWeight_eq o θ c (fun i => hr _) k, D.cocycleWeight_eq o θ c (fun i => hr _) k,
      hk, Signed.crossingWeight, Signed.crossingWeight, if_neg (by decide), if_neg (by decide),
      weight_cohomologous h]
    congr 1
    have h13 : p (c, k + 1) * p (c, k + 3) = 1 := by
      have h1 := congrArg Signed.colour e1
      have h2 := congrArg Signed.positive e1
      change θ (c, k + 3) = θ (c, k + 1) at h1
      change o.out (c, k + 3) = !o.out (c, k + 1) at h2
      show (if o.out (c, k + 1) then _ else _) * (if o.out (c, k + 3) then _ else _) = _
      rw [h1, h2]
      cases o.out (c, k + 1) <;> simp
    have hu : (Finset.univ : Finset (ZMod 4)) = {k, k + 2, k + 1, k + 3} :=
      (by decide : ∀ k : ZMod 4, (Finset.univ : Finset (ZMod 4)) = {k, k + 2, k + 1, k + 3}) k
    obtain ⟨n1, n2, n3⟩ := (by decide : ∀ k : ZMod 4, k ∉ ({k + 2, k + 1, k + 3} : Finset (ZMod 4)) ∧
      k + 2 ∉ ({k + 1, k + 3} : Finset (ZMod 4)) ∧ k + 1 ∉ ({k + 3} : Finset (ZMod 4))) k
    rw [hu, Finset.prod_insert n1, Finset.prod_insert n2, Finset.prod_insert n3,
      Finset.prod_singleton, h13, mul_one]
    have h3 := congrArg Signed.colour e2
    have h4 := congrArg Signed.positive e2
    change θ (c, k + 2) = (D.signedColour o θ (c, k + 1) ◃ D.signedColour o θ (c, k)).colour at h3
    change o.out (c, k + 2) = !o.out (c, k) at h4
    show _ = (if o.out (c, k) then _ else _) * (if o.out (c, k + 2) then _ else _)
    rw [← h3, h4]
    show (if o.out (c, k) then _ else _) * (if o.out (c, k) then _ else _) = _
    cases o.out (c, k) <;> rfl
  rw [Finset.prod_congr rfl fun c _ => hone c, Finset.prod_mul_distrib,
    ← Fintype.prod_prod_type (f := p), hall, mul_one]

/-- Cohomologous cocycles give the same number of colourings of each weight. -/
theorem cocycleCount_eq_of_cohomologous {ψ : X → G}
    (h : ∀ x y, φ' x y = φ x y * ψ (y ◃ x) * (ψ x)⁻¹) (D : PD) (o : D.Orientation) (g : G) :
    D.cocycleCount φ o g = D.cocycleCount φ' o g := by
  rw [cocycleCount, cocycleCount]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun θ => and_congr_right fun hθ =>
    and_congr_right fun hr => ?_)
  rw [prod_cocycleWeight_eq_of_cohomologous h D o θ hθ hr]

/-! ### Sums in the group ring -/

/-- Two finite families with equally many members of each value have the same sum in the group
ring. -/
theorem sum_colourings_eq_sum {α β : Type*} [Fintype α] [Fintype β] (f : α → G) (f' : β → G)
    (h : ∀ g, Nat.card {a // f a = g} = Nat.card {b // f' b = g}) :
    ∑ a, MonoidAlgebra.of ℤ G (f a) = ∑ b, MonoidAlgebra.of ℤ G (f' b) := by
  classical
  let e : α ≃ β := Equiv.ofPreimageEquiv fun g => Classical.choice
    ((Finite.card_eq (α := {a // f a = g}) (β := {b // f' b = g})).1 (h g))
  refine Fintype.sum_equiv e _ _ fun a => ?_
  exact congrArg _ (Equiv.ofPreimageEquiv_map _ a).symm

/-- A finite family that covers the colourings of a diagram and of its loops has the numbers
`cocycleCount` as the numbers of its members of each value. -/
theorem card_colourings_eq_cocycleCount (D : PD) (o : D.Orientation) (g : G) :
    Nat.card {θ : {θ : D.Dart → X // (∀ d, θ (D.edge d) = θ d) ∧
        ∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ) d} × (Fin D.loops → X) //
      ∏ c, D.cocycleWeight φ o θ.1.1 c = g} = D.cocycleCount φ o g := by
  have hl : Nat.card (Fin D.loops → X) = Nat.card X ^ D.loops := by
    rw [Nat.card_fun, Nat.card_fin]
  rw [cocycleCount, ← hl, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun θ => (⟨θ.1.1.1, θ.1.1.2.1, θ.1.1.2.2, θ.2⟩, θ.1.2)
      invFun := fun θ => ⟨(⟨θ.1.1, θ.1.2.1, θ.1.2.2.1⟩, θ.2), θ.1.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end PD

end Diagram
