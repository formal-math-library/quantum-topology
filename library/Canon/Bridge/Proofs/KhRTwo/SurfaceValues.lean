/-
Values of surfaces that join the circles of two states in pairs.
-/
import Canon.Bridge.Proofs.KhRTwo.States
import Canon.Knot.BallSurface.Proofs.Khovanov.ChainTransfer

/-!
# Values of surfaces between states

The entries of formal maps of elementary movies are surfaces between the circles of two states.
Where such a surface joins circles in pairs, its value on labels is `1` when joined circles have one
label and the other circles bound discs of the right labels, and otherwise `0`.

## Main results

* `KhRTwo.cobordismCoeff_spanned`: the value of a surface without handles.
* `KhRTwo.closedCircleOf_eq_iff`: the circles of a smoothing are those of the state.
* `KhRTwo.entryValue_pointSurface`: the value of a surface that joins circles in pairs.
-/

noncomputable section

open Function Relation
open Canon.LinkHomology
open Canon (LinkDiagram VirtualTangleDiagram UnorientedVirtualTangleDiagram)
open Canon.BarNatan (Cobordism Atom labelWeight cobordismCoeff)

namespace KhRTwo

section Surface

variable {S T : Canon.BarNatan.Smoothing 0} (L : S.Circle → T.Circle → Prop)
  (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel)

/-- The value of a surface without handles: every component has one weight. -/
theorem cobordismCoeff_spanned (h : Atom S T → ℕ) (h0 : ∀ a, h a = 0) :
    cobordismCoeff ℤ (Cobordism.spanned L h) x y =
      if ∀ a, ∑ b ∈ Cobordism.linkClass L a, labelWeight x y b = 1 then 1 else 0 := by
  have hv : ∀ K : Finset (Atom S T), Canon.BarNatan.componentValue ℤ (labelWeight x y)
      ⟨K, 2 - 2 * ((∑ a ∈ K, h a : ℕ) : ℤ) - K.card, 0⟩ =
        if ∑ b ∈ K, labelWeight x y b = 1 then 1 else 0 := fun K => by
    simp [Canon.BarNatan.componentValue, Canon.BarNatan.ComponentData.genus, h0]
  refine (congrArg Multiset.prod (Multiset.map_map _ _ _)).trans ((Finset.prod_congr rfl
    fun K _ => hv K).trans (Finset.prod_ite_zero.trans ?_))
  simp only [Finset.forall_mem_image, Finset.mem_univ, true_imp_iff, Finset.prod_const_one]

variable {L}

/-- In a surface that joins circles in pairs a component has one or two circles. -/
theorem mem_linkClass_iff (hL : Relator.BiUnique L) {u v : Atom S T} :
    v ∈ Cobordism.linkClass L u ↔ u = v ∨ (∃ a b, u = .inl a ∧ v = .inr (.inl b) ∧ L a b) ∨
      ∃ a b, v = .inl a ∧ u = .inr (.inl b) ∧ L a b := by
  simp only [Cobordism.linkClass, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => ?_, ?_⟩
  · induction h with
    | rel u v h => exact .inr (.inl h)
    | refl u => exact .inl rfl
    | symm u v _ h =>
      rcases h with rfl | h | h
      exacts [.inl rfl, .inr (.inr h), .inr (.inl h)]
    | trans u v w _ _ h h' =>
      rcases h with rfl | ⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩
      · exact h'
      · rcases h' with rfl | ⟨c, d, e, -⟩ | ⟨c, d, rfl, e, h'⟩
        · exact .inr (.inl ⟨a, b, rfl, rfl, h⟩)
        · cases e
        · cases e
          exact .inl (congrArg _ (hL.1 h h'))
      · rcases h' with rfl | ⟨c, d, e, rfl, h'⟩ | ⟨c, d, rfl, e, h'⟩
        · exact .inr (.inr ⟨a, b, rfl, rfl, h⟩)
        · cases e
          rw [hL.2 h h']
          exact .inl rfl
        · cases e
  · rintro (rfl | ⟨a, b, rfl, rfl, h⟩ | ⟨a, b, rfl, rfl, h⟩)
    exacts [.refl _, .rel _ _ ⟨a, b, rfl, rfl, h⟩, .symm _ _ (.rel _ _ ⟨a, b, rfl, rfl, h⟩)]

/-- Where the surface joins circles in pairs, joined circles have one label, the other circles at
the start are labelled `x` and those at the end `1`. -/
theorem sum_labelWeight_iff (hL : Relator.BiUnique L) :
    (∀ a, ∑ b ∈ Cobordism.linkClass L a, labelWeight x y b = 1) ↔
      (∀ a b, L a b → x a = y b) ∧ (∀ a, (∀ b, ¬L a b) → x a = .x) ∧
        ∀ b, (∀ a, ¬L a b) → y b = .one := by
  have hl : ∀ {a b}, L a b → Cobordism.linkClass L (.inl a) = {.inl a, .inr (.inl b)} :=
    fun {a b} h => Finset.ext fun v => by
      rw [mem_linkClass_iff hL, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨c, d, e, rfl, h'⟩ | ⟨c, d, rfl, e, h'⟩)
        · exact .inl rfl
        · cases e
          rw [hL.2 h h']
          exact .inr rfl
        · cases e
      · rintro (rfl | rfl)
        exacts [.inl rfl, .inr (.inl ⟨a, b, rfl, rfl, h⟩)]
  have hr : ∀ {a b}, L a b → Cobordism.linkClass L (.inr (.inl b)) = {.inl a, .inr (.inl b)} :=
    fun {a b} h => Finset.ext fun v => by
      rw [mem_linkClass_iff hL, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨c, d, e, rfl, h'⟩ | ⟨c, d, rfl, e, h'⟩)
        · exact .inr rfl
        · cases e
        · cases e
          rw [hL.1 h h']
          exact .inl rfl
      · rintro (rfl | rfl)
        exacts [.inr (.inr ⟨a, b, rfl, rfl, h⟩), .inl rfl]
  have hl' : ∀ {a}, (∀ b, ¬L a b) → Cobordism.linkClass L (.inl a) = {.inl a} :=
    fun {a} h => Finset.ext fun v => by
      rw [mem_linkClass_iff hL, Finset.mem_singleton]
      refine ⟨?_, fun e => .inl e.symm⟩
      rintro (rfl | ⟨c, d, e, rfl, h'⟩ | ⟨c, d, rfl, e, h'⟩)
      · rfl
      · cases e
        exact absurd h' (h d)
      · cases e
  have hr' : ∀ {b}, (∀ a, ¬L a b) → Cobordism.linkClass L (.inr (.inl b)) = {.inr (.inl b)} :=
    fun {b} h => Finset.ext fun v => by
      rw [mem_linkClass_iff hL, Finset.mem_singleton]
      refine ⟨?_, fun e => .inl e.symm⟩
      rintro (rfl | ⟨c, d, e, rfl, h'⟩ | ⟨c, d, rfl, e, h'⟩)
      · rfl
      · cases e
      · cases e
        exact absurd h' (h c)
  have hsum : ∀ a b, ∑ v ∈ ({.inl a, .inr (.inl b)} : Finset (Atom S T)), labelWeight x y v = 1 ↔
      x a = y b := fun a b => by
    rw [Finset.sum_pair (by simp)]
    cases hx : x a <;> cases hy : y b <;> simp [labelWeight, hx, hy]
  refine ⟨fun h => ⟨fun a b hab => ?_, fun a ha => ?_, fun b hb => ?_⟩, ?_⟩
  · have := h (.inl a)
    rwa [hl hab, hsum] at this
  · have := h (.inl a)
    rw [hl' ha, Finset.sum_singleton] at this
    simpa [labelWeight] using this
  · have := h (.inr (.inl b))
    rw [hr' hb, Finset.sum_singleton] at this
    simpa [labelWeight] using this
  · rintro ⟨h₁, h₂, h₃⟩ (a | b | i)
    · by_cases h : ∃ b, L a b
      · obtain ⟨b, h⟩ := h
        rw [hl h, hsum, h₁ a b h]
      · rw [hl' (not_exists.1 h), Finset.sum_singleton]
        simp [labelWeight, h₂ a (not_exists.1 h)]
    · by_cases h : ∃ a, L a b
      · obtain ⟨a, h⟩ := h
        rw [hr h, hsum, h₁ a b h]
      · rw [hr' (not_exists.1 h), Finset.sum_singleton]
        simp [labelWeight, h₃ b (not_exists.1 h)]
    · exact i.elim0

end Surface

section Code

variable {D D' : LinkDiagram} {hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar}
  {hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar} {B : Finset (Fin D.numCrossings)}
  {B' : Finset (Fin D'.numCrossings)}

/-- The circle of a state through a marked point. -/
theorem closedCircleEquiv_markedCircle (p : MarkedPoint D.toUnorientedDiagram) :
    UnorientedVirtualTangleDiagram.closedCircleEquiv hD B (markedCircle p B) =
      UnorientedVirtualTangleDiagram.closedCircleOf hD B p := by
  have hg : Involutive ((VirtualTangleDiagram.ofLinkDiagram D).smoothPartner B)
    | .inl u => congrArg Sum.inl (smoothPartner_involutive B u)
    | .inr _ => rfl
  have hmem : ∀ {a b}, b ∈ Canon.closureUnder (VirtualTangleDiagram.ofLinkDiagram D).edge
      ((VirtualTangleDiagram.ofLinkDiagram D).smoothPartner B) a ↔ _ :=
    mem_closureUnder_iff (Involutive.injective (VirtualTangleDiagram.ofLinkDiagram D).edge_edge)
      hg.injective
  have key : ∀ {u v}, EqvGen (fun a b => D.edge a = b ∨ D.smoothPartner B a = b) u v →
      UnorientedVirtualTangleDiagram.closedCircleOf hD B (.inl u) =
        UnorientedVirtualTangleDiagram.closedCircleOf hD B (.inl v) := by
    intro u v h
    induction h with
    | rel u v h =>
      have huv : EqvGen (fun a b => (VirtualTangleDiagram.ofLinkDiagram D).edge a = b ∨
          (VirtualTangleDiagram.ofLinkDiagram D).smoothPartner B a = b) (.inl u) (.inl v) :=
        .rel _ _ (h.imp (congrArg Sum.inl) (congrArg Sum.inl))
      exact congrArg Sum.inl (Subtype.ext (Finset.ext fun z => hmem.trans (Iff.trans
        ⟨.trans _ _ _ huv.symm, .trans _ _ _ huv⟩ hmem.symm)))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨q, hq, h⟩ : ∃ q, UnorientedVirtualTangleDiagram.closedCircleEquiv hD B
      (markedCircle p B) = UnorientedVirtualTangleDiagram.closedCircleOf hD B q ∧
        markedCircle q B = markedCircle p B :=
    ⟨_, rfl, surjInv_eq (markedCircle_surjective B) (markedCircle p B)⟩
  refine hq.trans ?_
  rcases p with u | k
  · rcases q with v | j
    exacts [key ((circleThrough_eq_iff B).1 h), absurd h Sum.inr_ne_inl]
  · rw [(markedCircle_eq_inr_iff B).1 h]

/-- Marked points lie on one circle of the smoothing when they do in the state. -/
theorem closedCircleOf_eq_iff {p q : MarkedPoint D.toUnorientedDiagram} :
    UnorientedVirtualTangleDiagram.closedCircleOf hD B p =
        UnorientedVirtualTangleDiagram.closedCircleOf hD B q ↔
      markedCircle p B = markedCircle q B := by
  rw [← closedCircleEquiv_markedCircle, ← closedCircleEquiv_markedCircle]
  exact (UnorientedVirtualTangleDiagram.closedCircleEquiv hD B).injective.eq_iff

/-- Labels of circles at marked points. -/
theorem codeLabels_closedCircleOf (x : D.Circle B → KhovanovLabel)
    (p : MarkedPoint D.toUnorientedDiagram) : codeLabels hD B x
      (UnorientedVirtualTangleDiagram.closedCircleOf hD B p) = x (markedCircle p B) := by
  rw [← closedCircleEquiv_markedCircle]
  exact congrArg x (Equiv.symm_apply_apply _ _)

/-- The value of no surface. -/
theorem entryValue_zero (x : D.Circle B → KhovanovLabel) (y : D'.Circle B' → KhovanovLabel) :
    entryValue (0 : StateHom ℤ hD hD' B B') x y = 0 := by
  show Canon.BarNatan.dottedHomMap ℤ _ _ (Canon.BarNatan.localToDotted _ _ 0) _ _ = 0
  simp

/-- The value of a multiple. -/
theorem entryValue_smul (c : ℤ) (e : StateHom ℤ hD hD' B B') (x : D.Circle B → KhovanovLabel)
    (y : D'.Circle B' → KhovanovLabel) : entryValue (c • e) x y = c * entryValue e x y := by
  show Canon.BarNatan.dottedHomMap ℤ _ _ (Canon.BarNatan.localToDotted _ _ (c • e.1)) _ _ = _
  rw [map_smul, map_smul]
  rfl

variable (R : MarkedPoint D.toUnorientedDiagram → MarkedPoint D'.toUnorientedDiagram → Prop)
  (x : D.Circle B → KhovanovLabel) (y : D'.Circle B' → KhovanovLabel)

/-- **The value of a surface that joins circles in pairs** is `1` on the labels that agree on joined
circles and are `x` and `1` on the other circles at the start and at the end, and otherwise `0`. -/
theorem entryValue_pointSurface {P : Prop} [Decidable P] (hR : ∀ {p q p' q'}, R p q → R p' q' →
    (markedCircle p B = markedCircle p' B ↔ markedCircle q B' = markedCircle q' B'))
    (hP : P ↔ (∀ p q, R p q → x (markedCircle p B) = y (markedCircle q B')) ∧
      (∀ a, (∀ p q, R p q → markedCircle p B ≠ a) → x a = .x) ∧
        ∀ b, (∀ p q, R p q → markedCircle q B' ≠ b) → y b = .one) :
    entryValue (pointSurface ℤ hD hD' B B' R) x y = if P then 1 else 0 := by
  classical
  let L : (UnorientedVirtualTangleDiagram.stateSmoothing hD B).Circle →
      (UnorientedVirtualTangleDiagram.stateSmoothing hD' B').Circle → Prop := fun C C' =>
    ∃ p q, R p q ∧ UnorientedVirtualTangleDiagram.closedCircleOf hD B p = C ∧
      UnorientedVirtualTangleDiagram.closedCircleOf hD' B' q = C'
  have hval : entryValue (pointSurface ℤ hD hD' B B' R) x y =
      cobordismCoeff ℤ (Cobordism.spanned L (Sum.elim (fun _ => 0) (Sum.elim (fun C' =>
        ((∅ : Finset (MarkedPoint D'.toUnorientedDiagram)).filter fun q =>
          UnorientedVirtualTangleDiagram.closedCircleOf hD' B' q = C').card) fun _ => 0)))
        (codeLabels hD B x) (codeLabels hD' B' y) := by
    show Finsupp.linearCombination ℤ (Canon.BarNatan.cobordismMap ℤ) (Finsupp.single _ 1) _ _ = _
    rw [Finsupp.linearCombination_single, one_smul]
    exact congrFun (Matrix.mulVec_single_one _ _) _
  have hL : Relator.BiUnique L := by
    constructor
    · rintro _ _ _ ⟨p, q, hpq, rfl, rfl⟩ ⟨p', q', hpq', rfl, h⟩
      exact closedCircleOf_eq_iff.2 ((hR hpq hpq').2 (closedCircleOf_eq_iff.1 h.symm))
    · rintro _ _ _ ⟨p, q, hpq, rfl, rfl⟩ ⟨p', q', hpq', h, rfl⟩
      exact closedCircleOf_eq_iff.2 ((hR hpq hpq').1 (closedCircleOf_eq_iff.1 h.symm))
  refine hval.trans ((cobordismCoeff_spanned _ _ _ _ ?_).trans (if_congr
    ((sum_labelWeight_iff _ _ hL).trans (Iff.trans ?_ hP.symm)) rfl rfl))
  · rintro (_ | _ | _) <;> rfl
  refine and_congr ⟨fun h p q hpq => ?_, ?_⟩ (and_congr ?_ ?_)
  · have := h _ _ ⟨p, q, hpq, rfl, rfl⟩
    rwa [codeLabels_closedCircleOf, codeLabels_closedCircleOf] at this
  · rintro h _ _ ⟨p, q, hpq, rfl, rfl⟩
    rw [codeLabels_closedCircleOf, codeLabels_closedCircleOf, h p q hpq]
  · refine ((UnorientedVirtualTangleDiagram.closedCircleEquiv hD B).forall_congr fun a => ?_).symm
    obtain ⟨p, rfl⟩ := markedCircle_surjective B a
    simp only [closedCircleEquiv_markedCircle, codeLabels_closedCircleOf]
    refine imp_congr_left ⟨fun h C ⟨p', q, hpq, h', _⟩ => h p' q hpq (closedCircleOf_eq_iff.1 h'),
      fun h p' q hpq h' => h _ ⟨p', q, hpq, closedCircleOf_eq_iff.2 h', rfl⟩⟩
  · refine ((UnorientedVirtualTangleDiagram.closedCircleEquiv hD' B').forall_congr fun a => ?_).symm
    obtain ⟨q, rfl⟩ := markedCircle_surjective B' a
    simp only [closedCircleEquiv_markedCircle, codeLabels_closedCircleOf]
    refine imp_congr_left ⟨fun h C ⟨p, q', hpq, _, h'⟩ => h p q' hpq (closedCircleOf_eq_iff.1 h'),
      fun h p q' hpq h' => h _ ⟨p, q', hpq, rfl, closedCircleOf_eq_iff.2 h'⟩⟩

end Code

end KhRTwo

end
