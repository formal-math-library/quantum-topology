/-
Closed tangle diagrams up to isotopy are the oriented links.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.DiagramExists
import Canon.Lemmas.Links2.Proofs.SlicedTangle.Code
import Canon.Lemmas.Links2.Proofs.SlicedTangle.PlainIsotopy
import Canon.Lemmas.Links2.Proofs.SlicedTangle.TangleRelations
import Canon.Lemmas.Links3.Proofs.Tangle.KnotWords

/-!
# Closed tangle diagrams and oriented links

A tangle diagram without ends is a diagram of an oriented link in `ℝ³`, every such link has a
diagram of this form, and two diagrams are joined by the moves of isotopy exactly when their links
are isotopic.  The proof reads a diagram as a sliced word and uses the theorem of Reidemeister for
the codes of such words.

## Main results

* `CautisKamnitzer.TangleDiagram.exists_equiv_links`: the isotopy classes of diagrams without ends
  are the isotopy classes of oriented links.
-/

open Canon Canon.SlicedTangle Diagram Published2.Links.LayeredIsotopy Published2.Links.SlicedTangle
open scoped Manifold

namespace CautisKamnitzer

/-- Taking away a curl on the left of a strand follows from the other moves. -/
theorem generated_isotopyRelation_iff {s t : List Bool} {A A' : List TangleLayer} :
    Generated opposite PEmpty.elim PEmpty.elim IsotopyRelation s t A A' ↔
      Generated opposite PEmpty.elim PEmpty.elim (Loose opposite) s t A A' := by
  refine ⟨.of_forall fun M M' h => ?_, .mono fun M M' h => ?_⟩
  · obtain ⟨hM, s, t, h', h'', -⟩ := IsotopyRelation.generated h
    obtain h | ⟨⟨x, o, rfl | rfl⟩, rfl⟩ := h
    · exact ⟨hM, s, t, .of_move (.inl h) h' h''⟩
    · exact ⟨hM, s, t, .of_move (.inr ⟨x, o, rfl, rfl⟩) h' h''⟩
    · exact ⟨hM, [x], [x], generated_leftCurl Bool.not_not x o⟩
  · obtain h | ⟨x, o, rfl, rfl⟩ := h
    · exact .inl h
    · exact .inr ⟨⟨x, o, .inl rfl⟩, rfl⟩

/-- Neither kind of diagram has coupons. -/
def noCouponEquiv : (Σ s t, NoCoupon Unit s t) ≃ PEmpty.{1} :=
  ⟨fun p => p.2.2.elim, PEmpty.elim, fun p => p.2.2.elim, fun p => p.elim⟩

namespace TangleDiagram

/-- The closed sliced words are the tangle diagrams without ends. -/
def ofSlices : Canon.SlicedTangle Unit (NoCoupon Unit) [] [] ≃ TangleDiagram [] [] :=
  diagramEquiv (φ := Equiv.punitProd Bool) (e := noCouponEquiv)
    (τ := opposite) (d := PEmpty.elim) (c := PEmpty.elim) (fun _ => rfl)
    (fun p => p.2.2.elim) (fun p => p.2.2.elim) [] []

variable {m n : ℕ} {D D' : TangleDiagram [] []} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  (d d' : Canon.SlicedTangle Unit (NoCoupon Unit) [] [])

theorem isotopic_ofSlices_iff :
    (ofSlices d).Isotopic (ofSlices d') ↔ PlainIsotopic [] [] d.slices d'.slices := by
  rw [isotopic_iff_generated, generated_isotopyRelation_iff,
    plainIsotopic_iff (φ := Equiv.punitProd Bool) (τ := opposite) noCouponEquiv fun _ => rfl]
  exact ⟨fun h => ⟨h.1, h.2.1, (isIsotopic_iff _ _).2 h⟩, fun ⟨_, _, h⟩ => (isIsotopic_iff _ _).1 h⟩

theorem toSliced_ofSlices : (ofSlices d).toSliced = word d.slices := by
  refine congrArg List.reverse ((List.map_map ..).trans (List.map_congr_left fun x _ => ?_))
  obtain ⟨l, g, r⟩ := x
  have hg : elementaryPiece (pieceEquiv (Equiv.punitProd Bool) noCouponEquiv g) = piece g := by
    cases g with
    | coupon box => exact box.elim
    | _ => rfl
  simp only [Function.comp_apply, layerRow, layerEquiv, Equiv.coe_fn_mk, List.length_map, hg]
  rfl

theorem lineDirections_ofSlices : (ofSlices d).lineDirections = lines [] d.slices := by
  refine (List.reverse_cons ..).trans (congrArg (· ++ _) (congrArg List.reverse
    ((List.map_map ..).trans (List.map_congr_left fun x _ => ?_))))
  exact cod_layerEquiv (φ := Equiv.punitProd Bool) (e := noCouponEquiv) (fun _ => rfl)
    (fun p => p.2.2.elim) x

/-- The links of a diagram are those of the code of its slices. -/
theorem isDiagramOf_ofSlices_iff :
    (ofSlices d).IsDiagramOf L ↔ d.linkDiagram.Represents L.toPeriodOne := by
  obtain ⟨O, hO, hd⟩ := exists_isIso_toPD d
  rw [IsDiagramOf, toSliced_ofSlices, lineDirections_ofSlices]
  refine ⟨?_, fun h => ⟨O, fun c i => hO (c, i), PD.isDiagramOf_iff_represents.2 (h.of_isIso hd)⟩⟩
  rintro ⟨o, ho, P, ⟨comp, par, hm⟩, hP⟩
  have e : o.out = O.out := funext fun x => (ho x.1 x.2).trans (hO x).symm
  have h : (Sliced.toPD (word d.slices)).IsDiagramOf O L :=
    ⟨P, ⟨comp, par, by simpa only [PD.IsMarking, e] using hm⟩, hP⟩
  exact (PD.isDiagramOf_iff_represents.1 h).of_isIso hd.symm

/-- Two closed diagrams are isotopic exactly when their links are. -/
theorem IsDiagramOf.isotopic_iff (h : D.IsDiagramOf L) (h' : D'.IsDiagramOf L') :
    D.Isotopic D' ↔ L.toPeriodOne.IsIsotopic L'.toPeriodOne := by
  obtain ⟨d, rfl⟩ := ofSlices.surjective D
  obtain ⟨d', rfl⟩ := ofSlices.surjective D'
  rw [isDiagramOf_ofSlices_iff] at h h'
  obtain ⟨v, hv, i⟩ := d.exists_hasValue_linkDiagram
  obtain ⟨v', hv', i'⟩ := d'.exists_hasValue_linkDiagram
  rw [isotopic_ofSlices_iff]
  refine ⟨fun e => h.isIsotopic_of_plainIsotopic h' hv hv' (i.trans (e.trans i'.symm)), fun e => ?_⟩
  exact i.symm.trans ((LinkDiagram.HasValue.of_reidemeisterEquiv h.isPlanar h'.isPlanar
    (h.reidemeisterEquiv h' e) hv hv').trans i')

theorem IsDiagramOf.of_isIsotopic (h : D.IsDiagramOf L)
    (h' : L.toPeriodOne.IsIsotopic L'.toPeriodOne) : D.IsDiagramOf L' := by
  obtain ⟨d, rfl⟩ := ofSlices.surjective D
  rw [isDiagramOf_ofSlices_iff] at h ⊢
  exact h.of_isIsotopic h'

/-- **Closed diagrams up to isotopy are the oriented links**: the isotopy classes of tangle diagrams
without ends correspond to the isotopy classes of oriented links in `ℝ³`, the class of a diagram to
that of the links that it presents. -/
theorem exists_equiv_links :
    ∃ e : Quot (fun D D' : TangleDiagram [] [] => D.Isotopic D') ≃
        Σ n, Quot (fun L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n => L.Equivalent L'),
      ∀ D n L, e (Quot.mk _ D) = ⟨n, Quot.mk _ L⟩ ↔ D.IsDiagramOf L := by
  let A := Σ n, Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n
  let q : A → Σ n, Quot (fun L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n =>
    L.Equivalent L') := fun x => ⟨x.1, Quot.mk _ x.2⟩
  have hD : ∀ D : TangleDiagram [] [], ∃ x : A, D.IsDiagramOf x.2 := fun D => by
    obtain ⟨d, rfl⟩ := ofSlices.surjective D
    obtain ⟨L, hL⟩ := LinkDiagram.IsPlanar.exists_represents (isPlanar_linkDiagram d)
    refine ⟨⟨_, Knot.Link.ofPeriodOne L (Equiv.refl _)⟩, ?_⟩
    rwa [isDiagramOf_ofSlices_iff, Knot.Link.toPeriodOne_ofPeriodOne]
  have hq : ∀ x y : A, x.2.toPeriodOne.IsIsotopic y.2.toPeriodOne ↔ q x = q y := by
    rintro ⟨m, L⟩ ⟨n, L'⟩
    constructor
    · intro h
      obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨h.choose⟩
      exact congrArg (Sigma.mk m) (Quot.sound (Knot.Link.isIsotopic_toPeriodOne_iff_equivalent.1 h))
    · intro h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      exact Knot.Link.isIsotopic_toPeriodOne_iff_equivalent.2
        ((Equivalence.eqvGen_iff ⟨.refl, .symm, .trans⟩).1 (Quot.eqvGen_exact (eq_of_heq h)))
  choose f hf using hD
  have hfq : ∀ D (y : A), D.IsDiagramOf y.2 ↔ q (f D) = q y := fun D y =>
    ⟨fun h => (hq _ _).1 (((hf D).isotopic_iff h).1 (.refl _)),
      fun h => (hf D).of_isIsotopic ((hq _ _).2 h)⟩
  refine ⟨.ofBijective (Quot.lift (fun D => q (f D)) fun D D' h =>
    (hq _ _).1 (((hf D).isotopic_iff (hf D')).1 h)) ⟨?_, ?_⟩, fun D n L => (hfq D ⟨n, L⟩).symm⟩
  · rintro ⟨D⟩ ⟨D'⟩ h
    exact Quot.sound (((hf D).isotopic_iff (hf D')).2 ((hq _ _).2 h))
  · rintro ⟨n, ⟨L⟩⟩
    obtain ⟨D, hD⟩ := exists_isDiagramOf L
    exact ⟨Quot.mk _ D, (hfq D ⟨n, L⟩).1 hD⟩

end TangleDiagram

end CautisKamnitzer
