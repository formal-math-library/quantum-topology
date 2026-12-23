/-
Surfaces between states of codes under relabellings of the codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.Relabellings
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.MiddleRelabelling
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.PointTransfer
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Movie

/-!
# Surfaces between relabelled states

A relabelling of codes carries the smoothing of a state to that of its copy.  A surface with given
seams and joins, carried along relabellings, is the surface with the seams and joins carried
along, and composed with the cylinders of relabellings it is that surface too.

## Main definitions and results

* `Canon.ClarkMorrisonWalker.stateRelabelling`: the smoothings of a state and its copy;
* `Canon.ClarkMorrisonWalker.isHomeomorphic_relabel_stateSurface`;
* `Canon.ClarkMorrisonWalker.stateHom_dressed`: composites with relabellings at both ends.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open BarNatan CategoryTheory DisorientedSurface Function LinkHomology Relation Sum

variable {D D₁ : LinkDiagram} (M : D.Relabelling D₁) {B : Finset (Fin D.numCrossings)}
  {B₁ : Finset (Fin D₁.numCrossings)}

/-- The slots of a code as those of a relabelled one. -/
def slotEquiv : Fin D.numCrossings × Fin 4 ≃ Fin D₁.numCrossings × Fin 4 :=
  M.crossing.prodCongr (Equiv.refl _)

/-- The points of a code as those of a relabelled one. -/
def pointEquiv : MarkedPoint D.toUnorientedDiagram ≃ MarkedPoint D₁.toUnorientedDiagram :=
  (slotEquiv M).sumCongr M.circle

theorem pointEquiv_apply (p : MarkedPoint D.toUnorientedDiagram) :
    pointEquiv M p = M.point p := by
  rcases p with x | i <;> rfl

variable (hB : ∀ c, M.crossing c ∈ B₁ ↔ c ∈ B)
include hB

theorem isDisorientedAt_crossing (c : Fin D.numCrossings) :
    IsDisorientedAt D₁ B₁ (M.crossing c) ↔ IsDisorientedAt D B c := by
  simp only [IsDisorientedAt, M.isPositive_eq, hB]

/-- The marks of a state as those of its copy. -/
def copyMark : StateMark D B ≃ StateMark D₁ B₁ :=
  (M.crossing.subtypeEquiv fun c => (isDisorientedAt_crossing M hB c).symm).prodCongr
    (Equiv.refl _)

theorem markSlot_copyMark (m : StateMark D B) (b : Bool) :
    markSlot D₁ B₁ (copyMark M hB m) b = slotEquiv M (markSlot D B m b) := by
  refine Prod.ext rfl ?_
  show (if D₁.isPositive (M.crossing m.1.1) then _ else _) = _
  rw [M.isPositive_eq]
  rfl

theorem markStop_slotEquiv (x : Fin D.numCrossings × Fin 4) :
    markStop D₁ B₁ (slotEquiv M x) = slotEquiv M (markStop D B x) := by
  unfold markStop
  by_cases h : IsDisorientedAt D B x.1
  · rw [if_pos h, if_pos (show IsDisorientedAt D₁ B₁ (slotEquiv M x).1 from
      (isDisorientedAt_crossing M hB _).2 h)]
  · rw [if_neg h, if_neg (show ¬IsDisorientedAt D₁ B₁ (slotEquiv M x).1 from
      fun h' => h ((isDisorientedAt_crossing M hB _).1 h'))]
    obtain ⟨c, t⟩ := x
    simp only [UnorientedDiagram.smoothPartner]
    simp [slotEquiv, hB]

theorem eqvGen_strandStep_slotEquiv (x y : Fin D.numCrossings × Fin 4) :
    EqvGen (StrandStep D₁ B₁) (slotEquiv M x) (slotEquiv M y) ↔
      EqvGen (StrandStep D B) x y := by
  constructor
  · intro h
    suffices H : ∀ u v, EqvGen (StrandStep D₁ B₁) u v →
        EqvGen (StrandStep D B) ((slotEquiv M).symm u) ((slotEquiv M).symm v) by
      simpa only [Equiv.symm_apply_apply] using H _ _ h
    intro u v huv
    induction huv with
    | rel u v h =>
      obtain ⟨u, rfl⟩ := (slotEquiv M).surjective u
      refine .rel _ _ ?_
      rw [Equiv.symm_apply_apply]
      rcases h with h | h
      · exact .inl (((slotEquiv M).symm_apply_eq.2 ((h.symm.trans (M.edge_eq u).symm))).symm)
      · exact .inr (((slotEquiv M).symm_apply_eq.2 (h.symm.trans (markStop_slotEquiv M hB u))).symm)
    | refl u => exact .refl _
    | symm u v _ ih => exact .symm _ _ ih
    | trans u v w _ _ ih ih' => exact .trans _ _ _ ih ih'
  · intro h
    induction h with
    | rel u v h =>
      refine .rel _ _ ?_
      rcases h with rfl | rfl
      · exact .inl (M.edge_eq u).symm
      · exact .inr (markStop_slotEquiv M hB u)
    | refl u => exact .refl _
    | symm u v _ ih => exact .symm _ _ ih
    | trans u v w _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem mem_closureUnder_slotEquiv (x y : Fin D.numCrossings × Fin 4) :
    slotEquiv M y ∈ closureUnder D₁.edge (markStop D₁ B₁) (slotEquiv M x) ↔
      y ∈ closureUnder D.edge (markStop D B) x := by
  rw [Canon.mem_closureUnder_iff D₁.edge_injective markStop_involutive.injective,
    Canon.mem_closureUnder_iff D.edge_injective markStop_involutive.injective]
  exact eqvGen_strandStep_slotEquiv M hB x y

theorem closureUnder_slotEquiv (x : Fin D.numCrossings × Fin 4) :
    closureUnder D₁.edge (markStop D₁ B₁) (slotEquiv M x) =
      (slotEquiv M).finsetCongr (closureUnder D.edge (markStop D B) x) := by
  ext y
  obtain ⟨y, rfl⟩ := (slotEquiv M).surjective y
  rw [mem_closureUnder_slotEquiv M hB, Equiv.finsetCongr_apply, Finset.mem_map_equiv,
    Equiv.symm_apply_apply]

theorem mem_unmarkedCircles_iff (S : Finset (Fin D.numCrossings × Fin 4)) :
    S ∈ unmarkedCircles D B ↔ (slotEquiv M).finsetCongr S ∈ unmarkedCircles D₁ B₁ := by
  simp only [unmarkedCircles, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine and_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨slotEquiv M x, closureUnder_slotEquiv M hB x⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := (slotEquiv M).surjective x
    exact ⟨x, (slotEquiv M).finsetCongr.injective ((closureUnder_slotEquiv M hB x).symm.trans hx)⟩
  · intro h x hx
    obtain ⟨x, rfl⟩ := (slotEquiv M).surjective x
    rw [Equiv.finsetCongr_apply, Finset.mem_map_equiv, Equiv.symm_apply_apply] at hx
    exact fun hd => h x hx ((isDisorientedAt_crossing M hB _).1 hd)
  · intro h x hx hd
    exact h (slotEquiv M x) (by simpa [Equiv.finsetCongr_apply] using hx)
      ((isDisorientedAt_crossing M hB _).2 hd)

/-- **The smoothing of a state as that of its copy.** -/
def stateRelabelling :
    Relabelling (disorientedSmoothing D B) (disorientedSmoothing D₁ B₁) where
  circle := ((slotEquiv M).finsetCongr.subtypeEquiv (mem_unmarkedCircles_iff M hB)).sumCongr
    M.circle
  mark := copyMark M hB
  isSink_mark _ := rfl
  interval_mark x := by
    show stateInterval (copyMark M hB x.1, x.2) = Prod.map (copyMark M hB) id (stateInterval x)
    refine (existsUnique_stateInterval _).unique (stateInterval_spec _) ⟨?_, ?_⟩
    · rw [markSlot_copyMark]
      exact fun h => (stateInterval_spec x).1 ((slotEquiv M).injective
        ((markSlot_copyMark M hB _ _).symm.trans h))
    · rw [markSlot_copyMark]
      refine Eq.mp (congrArg (EqvGen _ _) (markSlot_copyMark M hB _ _).symm) ?_
      exact (eqvGen_strandStep_slotEquiv M hB _ _).2 (stateInterval_spec x).2

/-- A point lies on a cell when its copy lies on the copy. -/
theorem liesOn_stateRelabelling (p : MarkedPoint D.toUnorientedDiagram)
    (a : (disorientedSmoothing D B).Circle ⊕ StateMark D B × Bool) :
    LiesOn D₁ B₁ (pointEquiv M p)
        (Sum.map (stateRelabelling M hB).circle (Prod.map (stateRelabelling M hB).mark id) a) ↔
      LiesOn D B p a := by
  rcases a with (S | i) | ⟨m, b⟩
  · show (∃ x ∈ (slotEquiv M).finsetCongr S.1, pointEquiv M p = inl x) ↔ ∃ x ∈ S.1, p = inl x
    constructor
    · rintro ⟨x, hx, he⟩
      obtain ⟨x, rfl⟩ := (slotEquiv M).surjective x
      exact ⟨x, by simpa [Equiv.finsetCongr_apply] using hx,
        (pointEquiv M).injective he⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨slotEquiv M x, by simpa [Equiv.finsetCongr_apply] using hx, rfl⟩
  · exact ⟨fun h => (pointEquiv M).injective h, fun h => congrArg (pointEquiv M) h⟩
  · show (∃ y ∈ closureUnder _ _ (markSlot D₁ B₁ (copyMark M hB m) b), pointEquiv M p = inl y) ↔
      ∃ y ∈ closureUnder _ _ (markSlot D B m b), p = inl y
    rw [markSlot_copyMark]
    constructor
    · rintro ⟨y, hy, he⟩
      obtain ⟨y, rfl⟩ := (slotEquiv M).surjective y
      exact ⟨y, (mem_closureUnder_slotEquiv M hB _ _).1 hy, (pointEquiv M).injective he⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨slotEquiv M y, (mem_closureUnder_slotEquiv M hB _ _).2 hy, rfl⟩

omit hB

/-! ### Surfaces carried along -/

section transport

variable {E E₁ : LinkDiagram} {C : Finset (Fin E.numCrossings)} {C₁ : Finset (Fin E₁.numCrossings)}
  {α : Relabelling (disorientedSmoothing D B) (disorientedSmoothing D₁ B₁)}
  {β : Relabelling (disorientedSmoothing E C) (disorientedSmoothing E₁ C₁)}
  {φ : MarkedPoint D.toUnorientedDiagram ≃ MarkedPoint D₁.toUnorientedDiagram}
  {ψ : MarkedPoint E.toUnorientedDiagram ≃ MarkedPoint E₁.toUnorientedDiagram}
  {mate : StateMark D B ⊕ StateMark E C → StateMark D B ⊕ StateMark E C}
  {mate₁ : StateMark D₁ B₁ ⊕ StateMark E₁ C₁ → StateMark D₁ B₁ ⊕ StateMark E₁ C₁}
  {join : EndPoint D E → EndPoint D E → Prop} {join₁ : EndPoint D₁ E₁ → EndPoint D₁ E₁ → Prop}

/-- **A surface with given seams and joins, carried along**, has those seams and joins carried
along. -/
theorem isHomeomorphic_relabel_stateSurface
    (hα : ∀ p a, LiesOn D₁ B₁ (φ p) (Sum.map α.circle (Prod.map α.mark id) a) ↔ LiesOn D B p a)
    (hβ : ∀ p a, LiesOn E₁ C₁ (ψ p) (Sum.map β.circle (Prod.map β.mark id) a) ↔ LiesOn E C p a)
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing E C) mate)
    (h₁ : IsSeamPairing (S := disorientedSmoothing D₁ B₁) (T := disorientedSmoothing E₁ C₁) mate₁)
    (hm : ∀ m, mate₁ (Sum.map α.mark β.mark m) = Sum.map α.mark β.mark (mate m))
    (hj : ∀ p q, join₁ (Sum.map φ ψ p) (Sum.map φ ψ q) ↔ join p q) :
    ((stateSurface h join).relabel α β).IsHomeomorphic (stateSurface h₁ join₁) := by
  let e := α.mark.sumCongr β.mark
  have he : ∀ m, isEntry (disorientedSmoothing D₁ B₁) (disorientedSmoothing E₁ C₁) (e m) =
      isEntry (disorientedSmoothing D B) (disorientedSmoothing E C) m := by
    rintro (m | m)
    · exact α.isSink_mark m
    · exact congrArg (!·) (β.isSink_mark m)
  let z : PairingSeam (disorientedSmoothing D B) (disorientedSmoothing E C) ≃
      PairingSeam (disorientedSmoothing D₁ B₁) (disorientedSmoothing E₁ C₁) :=
    e.subtypeEquiv fun m => by rw [he]
  have hz : ∀ m, z (h.seamOf m) = h₁.seamOf (e m) := fun m => by
    refine ((h₁.seamOf_eq_iff _ _).2 ?_).symm
    rcases (h.seamOf_eq_iff m _).1 rfl with e' | e'
    · exact .inl (congrArg e e')
    · exact .inr ((congrArg e e').trans (hm _).symm)
  let A := α.circle.sumCongr (β.circle.sumCongr (z.prodCongr (Equiv.refl Bool)))
  let k := e.prodCongr (Equiv.refl Bool)
  have hside : ∀ x, A (sideAtom h.seamOf x) = sideAtom h₁.seamOf (k x) := fun x =>
    congrArg (fun w => inr (inr (w, x.2))) (hz x.1)
  have hint : ∀ x, boundaryInterval (disorientedSmoothing D₁ B₁) (disorientedSmoothing E₁ C₁)
      (k x) = k (boundaryInterval _ _ x) := by
    rintro ⟨m | m, b⟩
    · exact congrArg (fun x => (inl x.1, x.2)) (α.interval_mark (m, b))
    · exact congrArg (fun x => (inr x.1, x.2)) (β.interval_mark (m, b))
  have hstep : ∀ {u v}, EqvGen (IntervalStep h₁.seamOf) (A u) (A v) ↔
      EqvGen (IntervalStep h.seamOf) u v :=
    fun {u v} => eqvGen_intervalStep_iff A.injective hside hint
      fun y _ _ => ⟨k.symm y, k.apply_symm_apply y⟩
  -- the cells at the points
  let c := (α.circle.sumCongr (α.mark.prodCongr (Equiv.refl Bool))).sumCongr
    (β.circle.sumCongr (β.mark.prodCongr (Equiv.refl Bool)))
  have hc : ∀ p a, EndLiesOn (D := D₁) (D' := E₁) B₁ C₁ (Sum.map φ ψ p) (c a) ↔
      EndLiesOn (D := D) (D' := E) B C p a := by
    rintro (p | p) (a | a)
    exacts [hα p a, Iff.rfl, Iff.rfl, hβ p a]
  have hend : ∀ a, A (endAtom (D := D) (D' := E) B C h.seamOf a) =
      endAtom (D := D₁) (D' := E₁) B₁ C₁ h₁.seamOf (c a) := by
    rintro ((a | a) | (a | a))
    exacts [rfl, hside (inl a.1, a.2), rfl, hside (inr a.1, a.2)]
  let R := fun u v => IntervalStep h.seamOf u v ∨ ∃ p q a b, join p q ∧
    EndLiesOn (D := D) (D' := E) B C p a ∧ EndLiesOn (D := D) (D' := E) B C q b ∧
    endAtom (D := D) (D' := E) B C h.seamOf a = u ∧ endAtom (D := D) (D' := E) B C h.seamOf b = v
  let R₁ := fun u v => IntervalStep h₁.seamOf u v ∨ ∃ p q a b, join₁ p q ∧
    EndLiesOn (D := D₁) (D' := E₁) B₁ C₁ p a ∧ EndLiesOn (D := D₁) (D' := E₁) B₁ C₁ q b ∧
    endAtom (D := D₁) (D' := E₁) B₁ C₁ h₁.seamOf a = u ∧
    endAtom (D := D₁) (D' := E₁) B₁ C₁ h₁.seamOf b = v
  have hR : ∀ u v, R₁ (A u) (A v) ↔ R u v := by
    intro u v
    refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
    · rintro ⟨y, hy, hy'⟩
      obtain ⟨x, rfl⟩ := k.surjective y
      rw [← hside] at hy
      rw [hint, ← hside] at hy'
      exact ⟨x, A.injective hy, A.injective hy'⟩
    · rintro ⟨x, rfl, rfl⟩
      exact ⟨k x, (hside x).symm, by rw [hint, hside]⟩
    · rintro ⟨p, q, a, b, hpq, ha, hb, hu, hv⟩
      obtain ⟨p, rfl⟩ := (φ.sumCongr ψ).surjective p
      obtain ⟨q, rfl⟩ := (φ.sumCongr ψ).surjective q
      obtain ⟨a, rfl⟩ := c.surjective a
      obtain ⟨b, rfl⟩ := c.surjective b
      rw [← hend] at hu hv
      exact ⟨p, q, a, b, (hj p q).1 hpq, (hc p a).1 ha, (hc q b).1 hb, A.injective hu,
        A.injective hv⟩
    · rintro ⟨p, q, a, b, hpq, ha, hb, rfl, rfl⟩
      exact ⟨_, _, c a, c b, (hj p q).2 hpq, (hc p a).2 ha, (hc q b).2 hb, (hend a).symm,
        (hend b).symm⟩
  have hclass : ∀ {u v}, EqvGen R₁ (A u) (A v) ↔ EqvGen R u v := by
    intro u v
    constructor
    · intro huv
      suffices H : ∀ u v, EqvGen R₁ u v → EqvGen R (A.symm u) (A.symm v) by
        simpa only [Equiv.symm_apply_apply] using H _ _ huv
      intro u v huv
      induction huv with
      | rel u v huv =>
        exact .rel _ _ ((hR _ _).1 (by simpa only [Equiv.apply_symm_apply] using huv))
      | refl u => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
    · intro huv
      induction huv with
      | rel u v huv => exact .rel _ _ ((hR u v).2 huv)
      | refl u => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  let piece := linkPiece h.seamOf fun u v => ∃ p q a b, join p q ∧
    EndLiesOn (D := D) (D' := E) B C p a ∧ EndLiesOn (D := D) (D' := E) B C q b ∧
    endAtom (D := D) (D' := E) B C h.seamOf a = u ∧ endAtom (D := D) (D' := E) B C h.seamOf b = v
  let piece₁ := linkPiece h₁.seamOf fun u v => ∃ p q a b, join₁ p q ∧
    EndLiesOn (D := D₁) (D' := E₁) B₁ C₁ p a ∧ EndLiesOn (D := D₁) (D' := E₁) B₁ C₁ q b ∧
    endAtom (D := D₁) (D' := E₁) B₁ C₁ h₁.seamOf a = u ∧
    endAtom (D := D₁) (D' := E₁) B₁ C₁ h₁.seamOf b = v
  have hpiece : ∀ u, piece₁ (A u) = (piece u).image A := fun u => by
    ext v
    obtain ⟨v, rfl⟩ := A.surjective v
    refine Finset.mem_filter.trans ((and_iff_right (Finset.mem_univ _)).trans
      (hclass.trans ?_))
    refine Iff.trans ?_ A.injective.mem_finset_image.symm
    exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).symm
  have hcurve : ∀ u, boundaryCurve h₁.seamOf (A u) = (boundaryCurve h.seamOf u).image A :=
    fun u => by
    ext v
    obtain ⟨v, rfl⟩ := A.surjective v
    refine Finset.mem_filter.trans ((and_iff_right (Finset.mem_univ _)).trans (hstep.trans ?_))
    refine Iff.trans ?_ A.injective.mem_finset_image.symm
    exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).symm
  refine ⟨z, ?_, ?_⟩
  · rintro (m | m)
    · exact (hz _).trans (congrArg (fun w => h₁.seamOf (inl w)) (α.mark.apply_symm_apply m))
    · exact (hz _).trans (congrArg (fun w => h₁.seamOf (inr w)) (β.mark.apply_symm_apply m))
  show ((((Finset.univ.image piece).val.map _).map _).map _) =
    (Finset.univ.image piece₁).val.map _
  have himg : Finset.univ.image piece₁ =
      (Finset.univ.image piece).image (Finset.image A) := by
    rw [Finset.image_image]
    ext Q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨u, hu⟩ => ⟨A.symm u, by rw [← hpiece, Equiv.apply_symm_apply, hu]⟩,
      fun ⟨u, hu⟩ => ⟨A u, (hpiece u).trans hu⟩⟩
  rw [himg, Finset.image_val_of_injOn (Finset.image_injective A.injective).injOn,
    Multiset.map_map, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun Q _ => ?_
  have hA : renameSeams z ∘ Sum.map α.circle (Sum.map β.circle id) = A := by
    funext u
    rcases u with u | u | ⟨u, b⟩ <;> rfl
  have hq : ∀ u, piece₁ (A u) = Q.image A ↔ piece u = Q := fun u => by
    rw [hpiece, (Finset.image_injective A.injective).eq_iff]
  have hbd : (Finset.univ.filter fun a => piece a = Q).image A =
      Finset.univ.filter fun a => piece₁ a = Q.image A := by
    ext u
    obtain ⟨u, rfl⟩ := A.surjective u
    rw [A.injective.mem_finset_image, Finset.mem_filter, Finset.mem_filter]
    exact and_congr (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) (hq u).symm
  simp only [Function.comp_apply, ComponentData.map_map]
  refine ComponentData.ext ?_ ?_ rfl
  · rw [ComponentData.map_boundary]
    refine (congrArg (fun f => Finset.image f _) hA).trans ?_
    exact hbd
  · rw [ComponentData.map_degree]
    dsimp only
    have hn : ((Finset.univ.filter fun a => piece₁ a = Q.image A).image
        (boundaryCurve h₁.seamOf)).card =
        ((Finset.univ.filter fun a => piece a = Q).image (boundaryCurve h.seamOf)).card := by
      rw [← hbd, Finset.image_image,
        show boundaryCurve h₁.seamOf ∘ A = Finset.image A ∘ boundaryCurve h.seamOf from
          funext hcurve, ← Finset.image_image,
        Finset.card_image_of_injective _ (Finset.image_injective A.injective)]
    have hs : (Finset.univ.filter fun x => piece (sideAtom h.seamOf x) = Q).card =
        (Finset.univ.filter fun x => piece₁ (sideAtom h₁.seamOf x) = Q.image A).card :=
      Finset.card_equiv k fun x => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hside, hq]
    simp only [piece, piece₁] at hn hs
    refine congrArg₂ (fun a b : ℕ => 4 * (2 - (a : ℤ)) - (b : ℤ)) ?_ hs
    convert hn.symm using 5

end transport

/-! ### Cylinders of relabellings -/

/-- The product on a state is the surface with vertical seams and each point joined to itself. -/
theorem isHomeomorphic_stateSurface_refl (D : LinkDiagram) (B : Finset (Fin D.numCrossings)) :
    (stateSurface (isSeamPairing_crossingMate (Equiv.refl _) B B) (samePoint D)).IsHomeomorphic
      (DisorientedSurface.refl (disorientedSmoothing D B)) := by
  have hs := (isCarried_self D).isPointSurface B B (isCarried_self D).samePoint_iff
  have hj : carriedStrands (E := MarkedPoint D.toUnorientedDiagram) Sum.inl
      (fun c => IsDisorientedAt D B c ∧ IsDisorientedAt D B ((Equiv.refl _) c)) =
      cutSetoid D (IsDisorientedAt D B) := by
    rw [carriedStrands_inl]
    exact congrArg _ (funext fun c => propext (and_self_iff))
  have hw : cylinderWeight (Equiv.refl _) some some B B = fun _ => 0 := by
    funext e
    rcases e with x | i <;> simp [cylinderWeight]
  refine hs.isHomeomorphic (isPointSurface_refl D B) hj hw (seamOf_iff_of_mate fun m => ?_)
  refine (mate_stateSurface _ _ m).trans ?_
  rcases m with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩
  · exact (crossingMate_inl_of_dis (σ := Equiv.refl _) hc hc t).trans
      (mate_refl (disorientedSmoothing D B) _).1.symm
  · exact (crossingMate_inr_of_dis (σ := Equiv.refl _) hc hc t).trans
      (mate_refl (disorientedSmoothing D B) _).2.symm

theorem crossingMate_copyMark (hB : ∀ c, M.crossing c ∈ B₁ ↔ c ∈ B)
    (m : StateMark D B ⊕ StateMark D B) :
    crossingMate M.crossing B B₁ (Sum.map id (copyMark M hB) m) =
      Sum.map id (copyMark M hB) (crossingMate (Equiv.refl _) B B m) := by
  rcases m with ⟨⟨c, hc⟩, t⟩ | ⟨⟨c, hc⟩, t⟩
  · refine Eq.trans ?_ (congrArg (Sum.map id (copyMark M hB))
      (crossingMate_inl_of_dis (σ := Equiv.refl _) hc hc t)).symm
    exact crossingMate_inl_of_dis hc ((isDisorientedAt_crossing M hB c).2 hc) t
  · refine Eq.trans ?_ (congrArg (Sum.map id (copyMark M hB))
      (crossingMate_inr_of_dis (σ := Equiv.refl _) hc hc t)).symm
    exact crossingMate_inr_of_dis ((isDisorientedAt_crossing M hB c).2 hc) hc t

/-- **The surface of a relabelling is its cylinder.** -/
theorem isHomeomorphic_stateSurface_relabel (hB : ∀ c, M.crossing c ∈ B₁ ↔ c ∈ B) :
    (stateSurface (isSeamPairing_crossingMate M.crossing B B₁) (alongMap M.point)).IsHomeomorphic
      ((DisorientedSurface.refl (disorientedSmoothing D B)).relabel (Relabelling.refl _)
        (stateRelabelling M hB)) := by
  refine (IsHomeomorphic.trans
    ((isHomeomorphic_stateSurface_refl D B).symm.relabel (Relabelling.refl _)
      (stateRelabelling M hB)) ?_).symm
  refine isHomeomorphic_relabel_stateSurface (φ := Equiv.refl _) (ψ := pointEquiv M)
    (fun p a => ?_) (liesOn_stateRelabelling M hB) _ _ (crossingMate_copyMark M hB) fun p q => ?_
  · rcases a with a | a <;> rfl
  · constructor
    · rintro ⟨x, hp, hq⟩
      obtain ⟨y, rfl⟩ : ∃ y, p = inl y := by
        rcases p with y | y
        exacts [⟨y, rfl⟩, absurd hp inr_ne_inl]
      obtain ⟨w, rfl⟩ : ∃ w, q = inr w := by
        rcases q with w | w
        exacts [absurd hq inl_ne_inr, ⟨w, rfl⟩]
      obtain rfl : y = x := inl_injective hp
      exact ⟨y, rfl, congrArg inr ((pointEquiv M).injective
        ((inr_injective hq).trans (pointEquiv_apply M y).symm))⟩
    · rintro ⟨x, rfl, rfl⟩
      exact ⟨x, rfl, congrArg inr (pointEquiv_apply M x)⟩

/-! ### Relabellings at both ends -/

variable {E E₁ : LinkDiagram} (N : E.Relabelling E₁) {C : Finset (Fin E.numCrossings)}
  {C₁ : Finset (Fin E₁.numCrossings)}

/-- **Relabellings at both ends of a surface.**  The composite is the surface with the seams and
the joins of the middle one, read at the outer codes. -/
theorem stateHom_dressed {R : Type} [CommRing R] {ω : Rˣ}
    (hB : ∀ c, M.crossing c ∈ B₁ ↔ c ∈ B) (hC : ∀ c, N.crossing c ∈ C₁ ↔ c ∈ C)
    {mate : StateMark D B ⊕ StateMark E₁ C₁ → StateMark D B ⊕ StateMark E₁ C₁}
    {mate' : StateMark D₁ B₁ ⊕ StateMark E C → StateMark D₁ B₁ ⊕ StateMark E C}
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing E₁ C₁) mate)
    (h' : IsSeamPairing (S := disorientedSmoothing D₁ B₁) (T := disorientedSmoothing E C) mate')
    {join : EndPoint D E₁ → EndPoint D E₁ → Prop} {join' : EndPoint D₁ E → EndPoint D₁ E → Prop}
    (hm : ∀ m, mate (Sum.map (copyMark M hB).symm (copyMark N hC) m) =
      Sum.map (copyMark M hB).symm (copyMark N hC) (mate' m))
    (hj : ∀ p q, join (Sum.map (pointEquiv M).symm (pointEquiv N) p)
      (Sum.map (pointEquiv M).symm (pointEquiv N) q) ↔ join' p q) :
    stateHom R ω (isSeamPairing_crossingMate M.crossing B B₁) (alongMap M.point) ≫
        stateHom R ω h' join' ≫
          stateHom R ω (isSeamPairing_crossingMate N.crossing C C₁) (alongMap N.point) =
      stateHom R ω h join := by
  set α := stateRelabelling M hB
  set β := stateRelabelling N hC
  set Y := stateSurface h' join'
  have hY : (Y.relabel α.symm β).IsHomeomorphic (stateSurface h join) := by
    refine isHomeomorphic_relabel_stateSurface (φ := (pointEquiv M).symm) (ψ := pointEquiv N)
      (fun p a => ?_) (liesOn_stateRelabelling N hC) h' h hm hj
    obtain ⟨p, rfl⟩ := (pointEquiv M).surjective p
    obtain ⟨a, rfl⟩ :=
      (α.circle.sumCongr (α.mark.prodCongr (Equiv.refl Bool))).surjective a
    rw [Equiv.symm_apply_apply]
    refine Iff.trans (Iff.of_eq (congrArg (LiesOn D B p) ?_))
      (liesOn_stateRelabelling M hB p a).symm
    rcases a with a | ⟨m, b⟩
    · exact congrArg inl (α.circle.symm_apply_apply a)
    · exact congrArg inr (Prod.ext (α.mark.symm_apply_apply m) rfl)
  -- the middle surface, relabelled below, absorbs the first cylinder
  let Y₀ := Y.relabel α.symm (Relabelling.refl _)
  have h₀ : (Y₀.relabel α (Relabelling.refl _)).IsHomeomorphic Y :=
    (isHomeomorphic_relabel_relabel _ _ _ _ _).trans (isHomeomorphic_relabel_of_eq _ _ _
      (fun c => α.circle.apply_symm_apply c) (fun m => α.mark.apply_symm_apply m)
      (fun _ => rfl) fun _ => rfl)
  have hlow : (((DisorientedSurface.refl (disorientedSmoothing D B)).relabel
      (Relabelling.refl _) α).stack Y).IsHomeomorphic Y₀ :=
    ((isHomeomorphic_refl _).stack h₀.symm).trans
      ((isHomeomorphic_relabel_stack_relabel _ _ _ _ _).trans
        (((isHomeomorphic_refl_stack Y₀).relabel _ _).trans
          (isHomeomorphic_relabel_of_eq _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
            fun _ => rfl)))
  have hall : (((stateSurface (isSeamPairing_crossingMate M.crossing B B₁)
      (alongMap M.point)).stack Y).stack (stateSurface (isSeamPairing_crossingMate N.crossing C C₁)
        (alongMap N.point))).IsHomeomorphic (stateSurface h join) :=
    ((((isHomeomorphic_stateSurface_relabel M hB).stack (isHomeomorphic_refl _)).trans hlow).stack
      (isHomeomorphic_stateSurface_relabel N hC)).trans
      ((isHomeomorphic_stack_relabel _ _ β).trans
        (((isHomeomorphic_stack_refl Y₀).relabel _ _).trans
          ((isHomeomorphic_relabel_relabel _ _ _ _ _).trans hY)))
  rw [← Category.assoc]
  refine Subtype.ext ?_
  show (DisorientedLocalCob.ofSurface _ ≫ DisorientedLocalCob.ofSurface _) ≫
      DisorientedLocalCob.ofSurface _ = DisorientedLocalCob.ofSurface _
  rw [DisorientedLocalCob.ofSurface_comp, DisorientedLocalCob.ofSurface_comp]
  unfold DisorientedLocalCob.ofSurface
  rw [DottedDisorientedCobordism.mk_eq_mk_iff.2 hall]

open MovieStep in
/-- **A dressed entry**: relabelling entries at both ends of a multiple of a surface give that
multiple of the surface read at the outer codes, times their signs. -/
theorem relabelEntry_comp_smul_comp {R : Type} [CommRing R] {ω : Rˣ}
    (hB : B₁ = B.image M.crossing) (hC : C₁ = C.image N.crossing) (k : R)
    {mate : StateMark D B ⊕ StateMark E₁ C₁ → StateMark D B ⊕ StateMark E₁ C₁}
    {mate' : StateMark D₁ B₁ ⊕ StateMark E C → StateMark D₁ B₁ ⊕ StateMark E C}
    (h : IsSeamPairing (S := disorientedSmoothing D B) (T := disorientedSmoothing E₁ C₁) mate)
    (h' : IsSeamPairing (S := disorientedSmoothing D₁ B₁) (T := disorientedSmoothing E C) mate')
    {join : EndPoint D E₁ → EndPoint D E₁ → Prop} {join' : EndPoint D₁ E → EndPoint D₁ E → Prop}
    (hm : ∀ m, mate (Sum.map (copyMark M (fun c => by simp [hB]) : StateMark D B ≃ _).symm
        (copyMark N (fun c => by simp [hC]) : StateMark E C ≃ StateMark E₁ C₁) m) =
      Sum.map (copyMark M (fun c => by simp [hB]) : StateMark D B ≃ _).symm
        (copyMark N (fun c => by simp [hC]) : StateMark E C ≃ StateMark E₁ C₁) (mate' m))
    (hj : ∀ p q, join (Sum.map (pointEquiv M).symm (pointEquiv N) p)
      (Sum.map (pointEquiv M).symm (pointEquiv N) q) ↔ join' p q) :
    disorientedRelabelEntry R ω M B B₁ ≫ (k • stateHom R ω h' join') ≫
        disorientedRelabelEntry R ω N C C₁ =
      ((relabelSign M.crossing B : R) * k * (relabelSign N.crossing C : R)) •
        stateHom R ω h join := by
  rw [disorientedRelabelEntry, if_pos hB, disorientedRelabelEntry, if_pos hC, Linear.smul_comp,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul,
    stateHom_dressed M N _ _ h h' hm hj, smul_smul, smul_smul, mul_assoc]

end Canon.ClarkMorrisonWalker
