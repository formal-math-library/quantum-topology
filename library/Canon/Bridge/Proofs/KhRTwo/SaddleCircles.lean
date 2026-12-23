/-
The circles of the states of a planar code before and after a saddle.
-/
import Canon.Bridge.Proofs.KhRTwo.CubeEdges
import Canon.Bridge.Proofs.KhRTwo.States

/-!
# Circles of states along a saddle

A saddle of a planar code merges two circles of a state or splits one.  The slots of the code have
a colouring that changes along edges and with quarter turns and has one value at the two edges that
the band joins; edges and smoothings are then a pair of involutions of which one is paired anew.

## Main definitions

* `KhRTwo.beforeBand`, `KhRTwo.afterBand`: the points of the code and of the band.
* `KhRTwo.circleBefore`, `KhRTwo.circleAfter`: the circles through them.

## Main results

* `KhRTwo.exists_slotColour_eq`: the colouring.
* `KhRTwo.mergeOrSplit_band`: a saddle merges or splits.
-/

noncomputable section

open Canon Canon.LinkHomology Function Relation KhovanovB.CubeCommutes

namespace KhRTwo

/-- The slots of a planar code have a colouring that changes along edges and with quarter turns. -/
theorem exists_slotColour {K : UnorientedDiagram} (hK : K.IsPlanar) :
    ∃ χ : Fin K.numCrossings × Fin 4 → Bool,
      (∀ x, χ (K.edge x) = !χ x) ∧ ∀ x, χ (K.turn x) = !χ x := by
  obtain ⟨χ, h₁, h₂⟩ := (Diagram.PD.ofUnoriented K hK).isPlanar.exists_checkerboard
  exact ⟨χ, h₂, (Diagram.PD.ofUnoriented K hK).checkerboard_rot h₁ h₂⟩

variable {C : LinkDiagram} {x u : Fin C.numCrossings × Fin 4}

/-- There is one with the same value at two edges that a band can join. -/
theorem exists_slotColour_eq (hC : C.IsPlanar) (h : C.CanBand x u) :
    ∃ χ : Fin C.numCrossings × Fin 4 → Bool,
      (∀ x, χ (C.edge x) = !χ x) ∧ (∀ x, χ (C.turn x) = !χ x) ∧ χ x = χ u := by
  obtain ⟨χ, he, ht⟩ := exists_slotColour hC
  have hinj : Injective C.turn := fun a b h =>
    Prod.ext (Prod.ext_iff.1 h).1 (add_right_cancel (Prod.ext_iff.1 h).2)
  have key : ∀ {a b}, b ∈ closureUnder C.edge C.turn a ↔ _ :=
    mem_closureUnder_iff C.edge.injective hinj
  by_cases hu : u ∈ closureUnder C.edge C.turn x
  · -- the two edges are on one face
    have face : ∀ {a b}, b ∈ closureUnder (fun y => C.turn (C.edge y)) id a → χ a = χ b := by
      intro a b hb
      have hb' := (mem_closureUnder_iff (hinj.comp C.edge.injective) injective_id).1 hb
      clear hb
      induction hb' with
      | rel a b hab => rcases hab with rfl | rfl <;> simp [he, ht]
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    refine ⟨χ, he, ht, (h hu).elim face fun h => ?_⟩
    have := face h
    rwa [he, he, Bool.not_inj_iff] at this
  · by_cases hx : χ x = χ u
    · exact ⟨χ, he, ht, hx⟩
    -- the colours of one part of the code are changed
    refine ⟨fun a => if a ∈ closureUnder C.edge C.turn x then !χ a else χ a, fun a => ?_,
      fun a => ?_, ?_⟩
    · have : C.edge a ∈ closureUnder C.edge C.turn x ↔ a ∈ closureUnder C.edge C.turn x :=
        key.trans (Iff.trans ⟨fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ (.inl rfl))),
          fun h => .trans _ _ _ h (.rel _ _ (.inl rfl))⟩ key.symm)
      simp only [this, he]
      split_ifs <;> rfl
    · have : C.turn a ∈ closureUnder C.edge C.turn x ↔ a ∈ closureUnder C.edge C.turn x :=
        key.trans (Iff.trans ⟨fun h => .trans _ _ _ h (.symm _ _ (.rel _ _ (.inr rfl))),
          fun h => .trans _ _ _ h (.rel _ _ (.inr rfl))⟩ key.symm)
      simp only [this, ht]
      split_ifs <;> rfl
    · simp only [key.2 (.refl x), hu, if_true, if_false]
      exact (Bool.eq_not_of_ne (Ne.symm hx)).symm

/-- Circles when one free circle becomes a part of another circle and the others keep apart. -/
theorem refines_of_free {X S N N' : Type*} [DecidableEq N] {f : X → S ⊕ N} {g : X → S ⊕ N'}
    {p q : X} {k : N} (hq : f q = .inr k) (hp : f p ≠ .inr k) {ψ : {l // l ≠ k} → N'}
    (hψ : Injective ψ)
    (hg : ∀ z, g z = Sum.elim .inl (fun l => if h : l = k then g p else .inr (ψ ⟨l, h⟩)) (f z)) :
    Refines f g p q := by
  have at_k : ∀ {z}, f z = .inr k → g z = g p := fun {z} h => by
    rw [hg z, h, Sum.elim_inr, dif_pos rfl]
  have off : ∀ {z w}, f z ≠ .inr k → f w ≠ .inr k → (g z = g w ↔ f z = f w) := by
    intro z w hz hw
    refine ⟨fun h => ?_, fun h => by rw [hg z, h, ← hg]⟩
    rw [hg, hg w] at h
    generalize f z = a at hz h ⊢
    generalize f w = c at hw h ⊢
    rcases a with a | a <;> rcases c with c | c
    · exact congrArg Sum.inl (Sum.inl_injective h)
    · rw [Sum.elim_inr, dif_neg fun e => hw (congrArg _ e)] at h
      exact absurd h Sum.inl_ne_inr
    · rw [Sum.elim_inr, dif_neg fun e => hz (congrArg _ e)] at h
      exact absurd h Sum.inr_ne_inl
    · rw [Sum.elim_inr, Sum.elim_inr, dif_neg fun e => hz (congrArg _ e),
        dif_neg fun e => hw (congrArg _ e)] at h
      exact congrArg Sum.inr (congrArg Subtype.val (hψ (Sum.inr_injective h)))
  refine ⟨hq ▸ hp, (at_k hq).symm, fun z w => ?_⟩
  rw [hq]
  by_cases hz : f z = .inr k <;> by_cases hw : f w = .inr k
  · simp [at_k hz, at_k hw, hz, hw]
  · simp [at_k hz, off hp hw, hz, hw, Ne.symm hw, eq_comm]
  · simp [at_k hw, off hz hp, hz, hw]
  · rw [off hz hw]
    simp only [hz, hw, or_false]
    exact ⟨.inl, fun h => h.elim id fun h => h.1.trans h.2.symm⟩

open InvolutionPair in
/-- Two involutions, of which one is paired anew at two places of one colour. -/
theorem mergeOrSplit_of_repair {S A A' : Type*} [Finite S] [DecidableEq S] {e a : Equiv.Perm S}
    (he : ∀ z, e (e z) = z) (ha : ∀ z, a (a z) = z) {χ : S → Bool} (hχe : ∀ z, χ (e z) = !χ z)
    (hχa : ∀ z, χ (a z) = !χ z) {p q : S} (hpq : p ≠ q) (hχ : χ p = χ q) {f : S → A} {g : S → A'}
    (hf : ∀ z w, f z = f w ↔ CircleRel e a z w)
    (hg : ∀ z w, g z = g w ↔ CircleRel e (repair a p q) z w) : MergeOrSplit f g p q := by
  simp only [MergeOrSplit, Refines, ne_eq, hf, hg]
  exact (circleRel_merge_or_split he ha hχe hχa hpq hχ).imp id fun h => ⟨h.2.1, h.1, h.2.2⟩

/-- Circles with free circles beside them. -/
theorem refines_sumMap {S A A' N : Type*} {f : S → A} {g : S → A'} {p q : S}
    (h : Refines f g p q) :
    Refines (Sum.map f (id : N → N)) (Sum.map g (id : N → N)) (.inl p) (.inl q) := by
  refine ⟨fun h' => h.1 (Sum.inl_injective h'), congrArg Sum.inl h.2.1, ?_⟩
  rintro (z | k) (w | l) <;> simp [h.2.2]

variable (b : C.SaddleBand) (B : Finset (Fin C.numCrossings))

/-- Slots are on one circle of a state when they are on one circle of two involutions. -/
theorem circleThrough_eq_iff_circleRel {K : UnorientedDiagram} {B : Finset (Fin K.numCrossings)}
    {z w : Fin K.numCrossings × Fin 4} : K.circleThrough B z = K.circleThrough B w ↔
      InvolutionPair.CircleRel (smoothPartner_involutive B).toPerm K.edge z w := by
  rw [circleThrough_eq_iff, InvolutionPair.circleRel_iff_eqvGen
    (e := (smoothPartner_involutive B).toPerm) (smoothPartner_involutive B) K.edge_edge]
  refine Iff.of_eq (congrArg (EqvGen · z w) (funext fun a => funext fun b => propext ?_))
  exact or_comm.trans (or_congr eq_comm eq_comm)

/-- The points of the code and the ends of the band. -/
def beforeBand : MarkedPoint C.toUnorientedDiagram ⊕ Bool → MarkedPoint C.toUnorientedDiagram :=
  Sum.elim id fun i => bif i then b.ends.2 else b.ends.1

/-- The same points after the saddle, and the sides of the band. -/
def afterBand :
    MarkedPoint C.toUnorientedDiagram ⊕ Bool → MarkedPoint (C.saddle b).toUnorientedDiagram :=
  Sum.elim b.point fun i => bif i then b.newEnds.2 else b.newEnds.1

/-- The circle of a state before the saddle through a point or an end of the band. -/
def circleBefore (z : MarkedPoint C.toUnorientedDiagram ⊕ Bool) : C.Circle B :=
  markedCircle (beforeBand b z) B

/-- The circle of a state after the saddle through a point or a side of the band. -/
def circleAfter (z : MarkedPoint C.toUnorientedDiagram ⊕ Bool) : (C.saddle b).Circle B :=
  markedCircle (afterBand b z) B

/-- **A saddle of a planar code** merges two circles of a state or splits one. -/
theorem mergeOrSplit_band (hC : C.IsPlanar) :
    MergeOrSplit (circleBefore b B) (circleAfter b B) (.inr false) (.inr true) := by
  cases b with
  | betweenEdges x u hx hu ne hb =>
    obtain ⟨χ, he, ht, hχ⟩ := exists_slotColour_eq hC hb
    have hs : ∀ z, χ (C.smoothPartner B z) = !χ z := by
      rintro ⟨c, s⟩
      have h₀ := ht (c, 0)
      have h₁ := ht (c, 1)
      have h₂ := ht (c, 2)
      have h₃ := ht (c, 3)
      by_cases h : c ∈ B <;> simp only [UnorientedDiagram.smoothPartner, h, if_true, if_false] <;>
        fin_cases s <;> simp_all [UnorientedDiagram.turn]
    let b : C.SaddleBand := .betweenEdges x u hx hu ne hb
    let f z : {S // S ∈ Finset.univ.image (C.circleSlots B)} :=
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩
    let g z : {S // S ∈ Finset.univ.image ((C.saddle b).circleSlots B)} :=
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ z)⟩
    have key : MergeOrSplit f g x u := mergeOrSplit_of_repair (smoothPartner_involutive B)
      C.edge_edge hs he ne hχ (e := (smoothPartner_involutive B).toPerm)
      (fun _ _ => Sum.inl_injective.eq_iff.symm.trans
        (circleThrough_eq_iff_circleRel (K := C.toUnorientedDiagram)))
      fun _ _ => Sum.inl_injective.eq_iff.symm.trans
        (circleThrough_eq_iff_circleRel (K := (C.saddle b).toUnorientedDiagram))
    let π : MarkedPoint C.toUnorientedDiagram ⊕ Bool → MarkedPoint C.toUnorientedDiagram :=
      Sum.elim id fun i => bif i then .inl u else .inl x
    have hf : circleBefore b B = fun z => Sum.map f id (π z) :=
      funext (by rintro ((_ | _) | (_ | _)) <;> rfl)
    have hg : circleAfter b B = fun z => Sum.map g id (π z) :=
      funext (by rintro ((_ | _) | (_ | _)) <;> rfl)
    rw [hf, hg]
    exact MergeOrSplit.comp π (key.imp refines_sumMap refines_sumMap)
  | edgeCircle x i =>
    refine .inl (refines_of_free (k := i) rfl Sum.inl_ne_inr (skipEquiv i).injective ?_)
    rintro ((z | k) | (_ | _))
    · rfl
    · exact (apply_dite (markedCircle (D := (C.saddle (.edgeCircle x i)).toUnorientedDiagram) · B)
        _ _ _).trans rfl
    · rfl
    · exact Eq.symm (show dite (i = i) _ _ = _ from dif_pos rfl)
  | onEdge x =>
    refine .inr (refines_of_free (k := Fin.last _) (ψ := fun k => k.1.castPred k.2) rfl
      Sum.inl_ne_inr (fun k l h => Subtype.ext (Fin.castPred_inj.1 h)) ?_)
    rintro ((z | k) | (_ | _))
    · rfl
    · exact Eq.symm (show dite (k.castSucc = Fin.last _) _ _ = _ from dif_neg k.castSucc_ne_last)
    · rfl
    · exact Eq.symm (show dite (Fin.last _ = Fin.last _) _ _ = _ from dif_pos rfl)
  | betweenCircles i j ne =>
    refine .inl (refines_of_free (k := j) rfl (fun h => ne (Sum.inr_injective h))
      (skipEquiv j).injective ?_)
    rintro ((z | k) | (_ | _))
    · rfl
    · exact (apply_dite Sum.inr _ _ _).trans rfl
    · exact Eq.symm (show dite (i = j) _ _ = _ from dif_neg ne)
    · exact Eq.symm (show dite (j = j) _ _ = _ from dif_pos rfl)
  | onCircle i =>
    refine .inr (refines_of_free (k := Fin.last _) (ψ := fun k => k.1.castPred k.2) rfl
      (fun h => Fin.castSucc_ne_last i (Sum.inr_injective h))
      (fun k l h => Subtype.ext (Fin.castPred_inj.1 h)) ?_)
    rintro ((z | k) | (_ | _))
    · rfl
    · exact Eq.symm (show dite (k.castSucc = Fin.last _) _ _ = _ from dif_neg k.castSucc_ne_last)
    · exact Eq.symm (show dite (i.castSucc = Fin.last _) _ _ = _ from dif_neg i.castSucc_ne_last)
    · exact Eq.symm (show dite (Fin.last _ = Fin.last _) _ _ = _ from dif_pos rfl)

end KhRTwo

end
