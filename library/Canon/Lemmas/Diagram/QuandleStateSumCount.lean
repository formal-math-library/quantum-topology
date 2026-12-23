/-
The quandle 2-cocycle state sum and the numbers of colourings of each weight.
-/
import Canon.Diagram.QuandleCocycle
import Canon.Lemmas.Diagram.QuandleCocycleStateSum

/-!
# The state sum as a count of colourings

A colouring of `Diagram.PD.QuandleColouring` is a colouring of the darts by signed elements in
the sense of `Canon.Lemmas.Diagram.QuandleCocycleSum` together with the colours of the components
without crossings, and the two weights of a crossing agree.  So the state sum is determined by
the numbers `Diagram.PD.cocycleCount`.

## Main results

* `Diagram.PD.quandleColouringEquiv`: the bijection of colourings.
* `Diagram.PD.quandleStateSum_eq_of_cocycleCount_eq`: equal numbers give equal state sums.
-/

open Quandles Quandle

namespace Diagram

namespace PD

variable {X : Type*} [Quandle X] {G : Type*} [CommGroup G] {D : PD} {o : D.Orientation}

private theorem rightUnderDart_spec (D : PD) (o : D.Orientation) (c : D.Crossing) :
    ∃ k : ZMod 4, D.rightUnderDart o c = (c, k) ∧ D.isOver (c, k) = false ∧
      o.out (c, k + 1) = true ∧ D.sign o c = if o.out (c, k) then -1 else 1 := by
  have h2 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h3 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  have ov := D.isOver_eq c
  cases hb : D.oddOver c <;> cases h0 : o.out (c, 0) <;> cases h1 : o.out (c, 1)
  · exact ⟨1, by simp [rightUnderDart, hb, h0], by simp [ov, hb],
      by simp [(by decide : (1 : ZMod 4) + 1 = 2), h2, h0], by simp [sign, hb, h0, h1]⟩
  · exact ⟨1, by simp [rightUnderDart, hb, h0], by simp [ov, hb],
      by simp [(by decide : (1 : ZMod 4) + 1 = 2), h2, h0], by simp [sign, hb, h0, h1]⟩
  · exact ⟨3, by simp [rightUnderDart, hb, h0], by simp [ov, hb],
      by simp [(by decide : (3 : ZMod 4) + 1 = 0), h0], by simp [sign, hb, h0, h1, h3]⟩
  · exact ⟨3, by simp [rightUnderDart, hb, h0], by simp [ov, hb],
      by simp [(by decide : (3 : ZMod 4) + 1 = 0), h0], by simp [sign, hb, h0, h1, h3]⟩
  · exact ⟨2, by simp [rightUnderDart, hb, h1],
      by simp [ov, hb, (by decide : ¬((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3))],
      by simp [(by decide : (2 : ZMod 4) + 1 = 3), h3, h1], by simp [sign, hb, h0, h1, h2]⟩
  · exact ⟨0, by simp [rightUnderDart, hb, h1],
      by simp [ov, hb, (by decide : ¬((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3))],
      by simp [h1], by simp [sign, hb, h0, h1]⟩
  · exact ⟨2, by simp [rightUnderDart, hb, h1],
      by simp [ov, hb, (by decide : ¬((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3))],
      by simp [(by decide : (2 : ZMod 4) + 1 = 3), h3, h1], by simp [sign, hb, h0, h1, h2]⟩
  · exact ⟨0, by simp [rightUnderDart, hb, h1],
      by simp [ov, hb, (by decide : ¬((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 3))],
      by simp [h1], by simp [sign, hb, h0, h1]⟩

private theorem quandleRule_of_colouring (C : D.QuandleColouring o X) (d : D.Dart) :
    D.QuandleRule Signed.flipSign (D.signedColour o C.dart) d := by
  obtain ⟨c, i⟩ := d
  obtain ⟨k, hr, hk, hout, -⟩ := rightUnderDart_spec D o c
  refine (D.forall_quandleRule_iff _ _ hk).2 ⟨?_, ?_⟩ i
  · have h := C.dart_opp (c, k + 1) (by rw [D.isOver_rot, hk]; rfl)
    change C.dart (c, k + 1 + 2) = _ at h
    rw [(dartLabel_add_add k).1] at h
    refine Signed.ext h ?_
    show o.out (c, k + 3) = !o.out (c, k + 1)
    rw [← (dartLabel_add_add k).1]
    exact o.out_opp (c, k + 1)
  · have h := C.dart_act c
    rw [hr] at h
    change C.dart (c, k + 2) = C.dart (c, k + 1) ◃ C.dart (c, k) at h
    refine Signed.ext ?_ (o.out_opp (c, k))
    show _ = if o.out (c, k + 1) then _ else _
    rw [hout]
    exact h

/-- A colouring is one of the darts by signed elements together with the colours of the
components without crossings. -/
noncomputable def quandleColouringEquiv (D : PD) (o : D.Orientation) :
    D.QuandleColouring o X ≃
      {θ : D.Dart → X // (∀ d, θ (D.edge d) = θ d) ∧
        ∀ d, D.QuandleRule Signed.flipSign (D.signedColour o θ) d} × (Fin D.loops → X) where
  toFun C := (⟨C.dart, C.dart_edge, quandleRule_of_colouring C⟩, C.loop)
  invFun θ :=
    { dart := θ.1.1
      loop := θ.2
      dart_edge := θ.1.2.1
      dart_opp := fun d hd => congrArg Signed.colour ((θ.1.2.2 d).1 hd)
      dart_act := fun c => by
        obtain ⟨k, hr, hk, hout, -⟩ := rightUnderDart_spec D o c
        have h := congrArg Signed.colour ((θ.1.2.2 (c, k)).2 hk)
        change θ.1.1 (D.opp (c, k)) = (if o.out (c, k + 1) then _ else _) at h
        rw [hr]
        rw [hout] at h
        exact h }
  left_inv _ := rfl
  right_inv _ := rfl

private theorem weight_eq_cocycleWeight (φ : X → X → G) (C : D.QuandleColouring o X)
    (c : D.Crossing) : C.weight φ c = D.cocycleWeight φ o C.dart c := by
  obtain ⟨k, hr, hk, hout, hs⟩ := rightUnderDart_spec D o c
  rw [D.cocycleWeight_eq o C.dart c (fun i => quandleRule_of_colouring C _) k,
    QuandleColouring.weight, hr, hs]
  show φ (C.dart (c, k)) (C.dart (c, k + 1)) ^ _ = _
  simp only [Signed.crossingWeight, hk, Bool.false_eq_true, if_false, Signed.weight, signedColour,
    hout]
  cases o.out (c, k) <;> simp

/-- The state sum is determined by the number of colourings of each weight. -/
theorem quandleStateSum_eq_of_cocycleCount_eq [Finite X] {φ φ' : X → X → G} {D' : PD}
    {o' : D'.Orientation} (h : ∀ g, D.cocycleCount φ o g = D'.cocycleCount φ' o' g) :
    D.quandleStateSum φ o = D'.quandleStateSum φ' o' := by
  have count : ∀ (E : PD) (p : E.Orientation) (ψ : X → X → G) (g : G),
      Nat.card {C : E.QuandleColouring p X // ∏ c, C.weight ψ c = g} = E.cocycleCount ψ p g :=
    fun E p ψ g => by
      rw [← card_colourings_eq_cocycleCount]
      exact Nat.card_congr ((quandleColouringEquiv E p).subtypeEquiv fun C => by
        rw [Finset.prod_congr rfl fun c _ => weight_eq_cocycleWeight ψ C c]; rfl)
  let := Fintype.ofFinite (D.QuandleColouring o X)
  let := Fintype.ofFinite (D'.QuandleColouring o' X)
  exact sum_colourings_eq_sum _ _ fun g => by rw [count, count, h]

end PD

end Diagram
