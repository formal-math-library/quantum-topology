/-
The strands of a diagram cut open around a tangle and put together again.
-/
import Canon.Bridge.Proofs.BarNatan.CompositeStrands
import Canon.Lemmas.BarNatan.SubtangleRecord

/-!
# Strands of a cut diagram

A place of the composite of a cut diagram with its pieces lies at a dart of the diagram.  Arcs of
the composite are arcs of the diagram and straight passages are straight passages, so the strands
of the composite through the crossings of some pieces are the chains of the diagram through these
crossings.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.curve_of_pair`, `mk_eq_of_placeRel`: arcs of a composite and its
  closed curves through the seams, as places.
* `BarNatan.OrientedTangleDiagram.Subtangle.liftDart`: the dart at a place.
* `BarNatan.OrientedTangleDiagram.Subtangle.placeRel_liftDart`, `placeRel_univ_of_eqvGen`: the
  comparison.
-/

noncomputable section

namespace BarNatan

open ArcDiagram

namespace OrientedPlanarArcCode

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

/-- The ends of an arc of a composite are on one curve of places. -/
theorem curve_of_pair {i j : Fin d} {c : Fin (T i).numCrossings} {e : Fin (T j).numCrossings}
    {p q : Fin 4}
    (h : (D.composite T J ν hJ).arcs.pair (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩) =
      Sum.inr ⟨finSigmaFinEquiv ⟨j, e⟩, q⟩) :
    (curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (T i).arcs)
      substSeam_involutive).r (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩ : Place T)
        (Sum.inr ⟨j, Sum.inr ⟨e, q⟩⟩) := by
  have hx : (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair
      (Sum.inr ⟨⟨i, c⟩, p⟩) = Sum.inr ⟨⟨j, e⟩, q⟩ := by
    rcases hy : (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair
        (Sum.inr ⟨⟨i, c⟩, p⟩) with r | ⟨⟨j', e'⟩, q'⟩
    · exact r.elim0
    have he := congrArg (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair
      (reindexEndSymm_reindexEnd (ks := fun _ : Σ i, Fin (T i).numCrossings => 4) (k := 0)
        finSigmaFinEquiv (Sum.inr ⟨⟨i, c⟩, p⟩))
    have hz : (D.composite T J ν hJ).arcs.pair (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩) =
        Sum.inr ⟨finSigmaFinEquiv ⟨j', e'⟩, q'⟩ :=
      congrArg (reindexEnd finSigmaFinEquiv) (he.trans hy)
    obtain ⟨h1, h2⟩ := Sigma.mk.inj (Sum.inr.inj (hz.symm.trans h))
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (finSigmaFinEquiv.injective h1)
    obtain rfl := eq_of_heq h3
    obtain rfl := eq_of_heq h2
    rfl
  have h2 := substIncl_subst_pair D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs)
    (Sum.inr ⟨⟨i, c⟩, p⟩)
  rw [hx] at h2
  refine (curveSetoid _ _).symm ?_
  erw [show (Sum.inr ⟨j, Sum.inr ⟨e, q⟩⟩ : Place T) = _ from h2]
  exact (curveSetoid _ _).trans (curveSetoid_iterate_throughStep (substArc_involutive _ _)
    substSeam_involutive _ _) (curveSetoid_arc (substArc_involutive _ _) substSeam_involutive _)

/-- A strand through the crossings does not leave a closed curve through the seams. -/
theorem mk_eq_of_placeRel {S : Finset (Fin d)} (γ : D.SeamLoop T) {u v : Place T}
    (h : D.PlaceRel T S u v) : (Quotient.mk _ u = γ.1 ↔ Quotient.mk _ v = γ.1) := by
  induction h with
  | rel a b h =>
    rcases h with rfl | rfl
    · rw [Quotient.sound (s := curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram
        fun i => (T i).arcs) substSeam_involutive)
        ((curveSetoid_iff_eqvGen _ _ a _).2 (.rel _ _ (.inl rfl)))]
    · rcases a with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩
      · exact q.elim0
      · rw [Quotient.sound (s := curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram
          fun i => (T i).arcs) substSeam_involutive)
          ((curveSetoid_iff_eqvGen _ _ (Sum.inl (Sum.inr ⟨i, p⟩) : Place T) _).2
            (.rel _ _ (.inr rfl)))]
        rfl
      · rw [Quotient.sound (s := curveSetoid (substArc_involutive D.toPlanarArcCode.toArcDiagram
          fun i => (T i).arcs) substSeam_involutive)
          ((curveSetoid_iff_eqvGen _ _ (Sum.inr ⟨i, Sum.inl p⟩ : Place T) _).2
            (.rel _ _ (.inr rfl)))]
        rfl
      · exact iff_of_false (fun e => γ.2 _ e rfl) fun e => γ.2 _ e rfl
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end OrientedPlanarArcCode

namespace OrientedTangleDiagram.Subtangle

open OrientedPlanarArcCode (Place)

variable {s₀ : List Bool} {U : OrientedTangleDiagram []} {L : OrientedTangleDiagram s₀}
  (S : Subtangle U L) (hL : IsCutShape L)

/-- The place in the diagram of a place of the composite. -/
def lift : Place S.fill → ArcEnd (Fin U.numCrossings) (fun _ => 4) 0
  | Sum.inl z => S.up hL z
  | Sum.inr ⟨i, Sum.inl q⟩ => S.up hL (Sum.inr ⟨i, q⟩)
  | Sum.inr ⟨i, Sum.inr y⟩ => S.place i y

/-- The dart of the diagram at a place of the composite. -/
def liftDart (u : Place S.fill) : U.toCode.1.Dart := dartOf (S.lift hL u)

theorem place_eq (i : Fin (S.restCount + 1)) (y : Σ _ : Fin (S.fill i).numCrossings, Fin 4) :
    S.place i y = Sum.inr ⟨S.crossingPlace i y.1, y.2 + S.turn i y.1⟩ := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    exact congrArg (fun a : Fin 4 => (Sum.inr ⟨(S.restCrossing j).1, a⟩ :
      ArcEnd (Fin U.numCrossings) (fun _ => 4) 0)) (add_zero (y.2 : Fin 4)).symm

theorem place_injective {i i' : Fin (S.restCount + 1)}
    {y : Σ _ : Fin (S.fill i).numCrossings, Fin 4}
    {y' : Σ _ : Fin (S.fill i').numCrossings, Fin 4} (h : S.place i y = S.place i' y') :
    (⟨i, y⟩ : Σ i, Σ _ : Fin (S.fill i).numCrossings, Fin 4) = ⟨i', y'⟩ := by
  obtain ⟨c, p⟩ := y
  obtain ⟨c', p'⟩ := y'
  rw [place_eq, place_eq] at h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj (Sum.inr.inj h)
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (S.sigmaCrossing.injective (a₁ := ⟨i, c⟩)
      (a₂ := ⟨i', c'⟩) h1)
  obtain rfl := eq_of_heq h3
  obtain rfl := add_right_cancel (eq_of_heq h2)
  rfl

/-- Every dart is at a place. -/
theorem exists_place_eq (d : U.toCode.1.Dart) :
    ∃ i y, S.liftDart hL (Sum.inr ⟨i, Sum.inr y⟩) = d := by
  obtain ⟨c, p⟩ := d
  obtain ⟨⟨i, e⟩, rfl⟩ := S.sigmaCrossing.surjective c
  refine ⟨i, ⟨e, (show Fin 4 from p) - S.turn i e⟩, ?_⟩
  show dartOf (S.place i _) = _
  rw [place_eq]
  exact Prod.ext rfl (sub_add_cancel (show Fin 4 from p) (S.turn i e))

theorem liftDart_pair_inl (i : Fin (S.restCount + 1)) (q : Fin (S.strings i).length) :
    S.liftDart hL (Sum.inr ⟨i, Sum.inr (S.fillEnd hL i q)⟩) =
      S.liftDart hL (Sum.inr ⟨i, Sum.inl q⟩) :=
  congrArg dartOf (S.place_fillEnd hL i q)

include hL in
theorem fillEnd_of_pair {i : Fin (S.restCount + 1)} {q : Fin (S.strings i).length}
    {y : Σ _ : Fin (S.fill i).numCrossings, Fin 4}
    (h : (S.fill i).arcs.pair (Sum.inr y) = Sum.inl q) : y = S.fillEnd hL i q := by
  have h' := congrArg (S.fill i).arcs.pair h
  rw [(S.fill i).arcs.pair_pair, S.pair_fillEnd hL] at h'
  exact Sum.inr_injective h'

theorem edge_dartOf (x : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0) :
    U.toCode.1.edge (dartOf x) = dartOf (U.arcs.pair x) :=
  congrArg dartOf (congrArg U.arcs.pair (inr_dartOf x))

/-- An arc of the composite stays at its dart or runs along its arc. -/
theorem liftDart_arc (u : Place S.fill) :
    S.liftDart hL (substArc (S.code hL).toPlanarArcCode.toArcDiagram
        (fun i => (S.fill i).arcs) u) = S.liftDart hL u ∨
      S.liftDart hL (substArc (S.code hL).toPlanarArcCode.toArcDiagram
        (fun i => (S.fill i).arcs) u) = U.toCode.1.edge (S.liftDart hL u) := by
  rcases u with z | ⟨i, q | y⟩
  · exact .inr ((congrArg dartOf (S.up_pair hL z)).trans (edge_dartOf _).symm)
  · refine .inl ?_
    show S.liftDart hL (Sum.inr ⟨i, (S.fill i).arcs.pair (Sum.inl q)⟩) = _
    rw [S.pair_fillEnd hL]
    exact S.liftDart_pair_inl hL i q
  · show S.liftDart hL (Sum.inr ⟨i, (S.fill i).arcs.pair (Sum.inr y)⟩) = _ ∨
      S.liftDart hL (Sum.inr ⟨i, (S.fill i).arcs.pair (Sum.inr y)⟩) = _
    rcases hy : (S.fill i).arcs.pair (Sum.inr y) with q | y'
    · left
      rw [S.fillEnd_of_pair hL hy]
      exact (S.liftDart_pair_inl hL i q).symm
    · exact .inr ((congrArg dartOf (S.pair_place hL i y y' hy)).symm.trans (edge_dartOf _).symm)

theorem liftDart_opp (i : Fin (S.restCount + 1)) (c : Fin (S.fill i).numCrossings) (p : Fin 4) :
    S.liftDart hL (Sum.inr ⟨i, Sum.inr ⟨c, p + 2⟩⟩) =
      U.toCode.1.opp (S.liftDart hL (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩)) := by
  show dartOf (S.place i ⟨c, p + 2⟩) = U.toCode.1.opp (dartOf (S.place i ⟨c, p⟩))
  rw [place_eq, place_eq]
  exact Prod.ext rfl (add_right_comm p 2 (S.turn i c))

/-- **Strands of the composite are chains of the diagram.** -/
theorem placeRel_liftDart {S' : Finset (Fin (S.restCount + 1))}
    {r : U.toCode.1.Dart → U.toCode.1.Dart → Prop} (hedge : ∀ d, r d (U.toCode.1.edge d))
    (hopp : ∀ i ∈ S', ∀ c p, r (S.liftDart hL (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩))
      (U.toCode.1.opp (S.liftDart hL (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩))))
    {u v : Place S.fill} (h : (S.code hL).PlaceRel S.fill S' u v) :
    Relation.EqvGen r (S.liftDart hL u) (S.liftDart hL v) := by
  induction h with
  | rel a b h =>
    rcases h with rfl | rfl
    · rcases S.liftDart_arc hL a with e | e <;> rw [e]
      exacts [.refl _, .rel _ _ (hedge _)]
    · rcases a with (q | ⟨i, p⟩) | ⟨i, (p | ⟨c, p⟩)⟩
      · exact Fin.elim0 q
      · exact .refl _
      · exact .refl _
      · show Relation.EqvGen r _ (S.liftDart hL (Sum.inr ⟨i, Sum.inr ⟨c,
          if i ∈ S' then (p : Fin 4) + 2 else p⟩⟩))
        by_cases hi : i ∈ S'
        · rw [if_pos hi, liftDart_opp]
          exact .rel _ _ (hopp i hi c p)
        · rw [if_neg hi]
          exact .refl _
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A place is on the strand of a crossing of a piece at the same dart. -/
theorem exists_placeRel_dartPlace (S' : Finset (Fin (S.restCount + 1))) (u : Place S.fill) :
    ∃ i y, (S.code hL).PlaceRel S.fill S' u (Sum.inr ⟨i, Sum.inr y⟩) ∧
      S.liftDart hL (Sum.inr ⟨i, Sum.inr y⟩) = S.liftDart hL u := by
  have hend : ∀ i q, (S.code hL).PlaceRel S.fill S' (Sum.inr ⟨i, Sum.inl q⟩)
      (Sum.inr ⟨i, Sum.inr (S.fillEnd hL i q)⟩) := fun i q =>
    .rel _ _ (.inl (congrArg (fun x => (Sum.inr ⟨i, x⟩ : Place S.fill))
      (S.pair_fillEnd hL i q).symm))
  rcases u with (q | ⟨i, q⟩) | ⟨i, q | y⟩
  · exact Fin.elim0 q
  · have h₀ : (S.code hL).PlaceRel S.fill S' (Sum.inl (Sum.inr ⟨i, q⟩))
        (Sum.inr ⟨i, Sum.inl q⟩) := .rel _ _ (.inr rfl)
    exact ⟨i, _, .trans _ _ _ h₀ (hend i q), S.liftDart_pair_inl hL i q⟩
  · exact ⟨i, _, hend i q, S.liftDart_pair_inl hL i q⟩
  · exact ⟨i, y, .refl _, rfl⟩

/-- **Chains of the diagram are strands of the composite through all crossings.** -/
theorem placeRel_univ_of_eqvGen {u v : Place S.fill}
    (h : Relation.EqvGen (fun a b => b = U.toCode.1.edge a ∨ b = U.toCode.1.opp a)
      (S.liftDart hL u) (S.liftDart hL v)) :
    (S.code hL).PlaceRel S.fill Finset.univ u v := by
  suffices key : ∀ a b : U.toCode.1.Dart,
      Relation.EqvGen (fun a b => b = U.toCode.1.edge a ∨ b = U.toCode.1.opp a) a b →
      ∀ i y i' y', S.liftDart hL (Sum.inr ⟨i, Sum.inr y⟩) = a →
        S.liftDart hL (Sum.inr ⟨i', Sum.inr y'⟩) = b →
        (S.code hL).PlaceRel S.fill Finset.univ (Sum.inr ⟨i, Sum.inr y⟩)
          (Sum.inr ⟨i', Sum.inr y'⟩) by
    obtain ⟨i, y, hu, eu⟩ := S.exists_placeRel_dartPlace hL Finset.univ u
    obtain ⟨i', y', hv, ev⟩ := S.exists_placeRel_dartPlace hL Finset.univ v
    exact .trans _ _ _ hu (.trans _ _ _ (key _ _ h i y i' y' eu ev) (.symm _ _ hv))
  have hinj : ∀ {i y i' y'}, S.liftDart hL (Sum.inr ⟨i, Sum.inr y⟩) =
      S.liftDart hL (Sum.inr ⟨i', Sum.inr y'⟩) →
      (Sum.inr ⟨i, Sum.inr y⟩ : Place S.fill) = Sum.inr ⟨i', Sum.inr y'⟩ := by
    intro i y i' y' e
    have h1 : S.place i y = S.place i' y' :=
      (inr_dartOf _).symm.trans ((congrArg (fun d : U.toCode.1.Dart =>
        (Sum.inr ⟨d.1, d.2⟩ : ArcEnd (Fin U.numCrossings) (fun _ => 4) 0)) e).trans
          (inr_dartOf _))
    exact congrArg (fun w : Σ i, Σ _ : Fin (S.fill i).numCrossings, Fin 4 =>
      (Sum.inr ⟨w.1, Sum.inr w.2⟩ : Place S.fill)) (S.place_injective h1)
  intro a b h
  induction h with
  | rel a b h =>
    rintro i ⟨c, p⟩ i' y' rfl hb
    rcases h with e | e
    · obtain ⟨i₂, y₂, h₂, e₂⟩ : ∃ i₂ y₂,
          (S.code hL).PlaceRel S.fill Finset.univ (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩)
            (Sum.inr ⟨i₂, Sum.inr y₂⟩) ∧
          S.liftDart hL (Sum.inr ⟨i₂, Sum.inr y₂⟩) =
            U.toCode.1.edge (S.liftDart hL (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩)) := by
        rcases hy : (S.fill i).arcs.pair (Sum.inr ⟨c, p⟩) with q | y
        · obtain ⟨i₂, y₂, h₂, e₂⟩ := S.exists_placeRel_dartPlace hL Finset.univ
            (Sum.inl ((S.arcs hL).pair (Sum.inr ⟨i, q⟩)))
          have ha : (S.code hL).PlaceRel S.fill Finset.univ (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩)
              (Sum.inr ⟨i, Sum.inl q⟩) :=
            .rel _ _ (.inl (congrArg (fun x => (Sum.inr ⟨i, x⟩ : Place S.fill)) hy.symm))
          have hs : (S.code hL).PlaceRel S.fill Finset.univ (Sum.inr ⟨i, Sum.inl q⟩)
              (Sum.inl (Sum.inr ⟨i, q⟩)) := .rel _ _ (.inr rfl)
          have harc : (S.code hL).PlaceRel S.fill Finset.univ (Sum.inl (Sum.inr ⟨i, q⟩))
              (Sum.inl ((S.arcs hL).pair (Sum.inr ⟨i, q⟩))) := .rel _ _ (.inl rfl)
          refine ⟨i₂, y₂, .trans _ _ _ ha (.trans _ _ _ hs (.trans _ _ _ harc h₂)),
            e₂.trans ?_⟩
          refine ((congrArg dartOf (S.up_pair hL _)).trans (edge_dartOf _).symm).trans
            (congrArg _ ?_)
          rw [S.fillEnd_of_pair hL hy]
          exact (S.liftDart_pair_inl hL i q).symm
        · refine ⟨i, y, .rel _ _ (.inl (congrArg (fun x => (Sum.inr ⟨i, x⟩ : Place S.fill))
            hy.symm)), ?_⟩
          show dartOf (S.place i y) = dartOf (U.arcs.pair (Sum.inr ⟨(dartOf (S.place i ⟨c, p⟩)).1,
            (dartOf (S.place i ⟨c, p⟩)).2⟩))
          rw [inr_dartOf, S.pair_place hL i _ _ hy]
      rw [← hinj (e₂.trans (e.symm.trans hb.symm))]
      exact h₂
    · have h₂ : S.liftDart hL (Sum.inr ⟨i, Sum.inr ⟨c, p + 2⟩⟩) =
          S.liftDart hL (Sum.inr ⟨i', Sum.inr y'⟩) :=
        (S.liftDart_opp hL i c p).trans (e.symm.trans hb.symm)
      rw [← hinj h₂]
      exact .rel _ _ (.inr (by simp [OrientedPlanarArcCode.passSeam]))
  | refl a =>
    rintro i y i' y' rfl hb
    rw [hinj hb.symm]
    exact .refl _
  | symm a b _ ih => exact fun i y i' y' ha hb => .symm _ _ (ih i' y' i y hb ha)
  | trans a b c _ _ ih ih' =>
    intro i y i' y' ha hc
    obtain ⟨j, z, hz⟩ := S.exists_place_eq hL b
    exact .trans _ _ _ (ih i y j z ha hz) (ih' j z i' y' hz hc)

/-- The directions at the marked points outside. -/
theorem isStart_up (z : S.CutEnd) :
    ArcDiagram.isStart S.strings [] z = U.start (S.up hL z) := by
  rcases z with q | ⟨i, p⟩
  · exact Fin.elim0 q
  cases i using Fin.cases with
  | zero =>
    show (!s₀.get p) = U.start (S.dart (endDart hL p))
    rw [S.start_eq, ← pair_inl hL p, L.start_pair]
    exact congrArg (!·) (L.start_outer p).symm
  | succ j =>
    exact isStart_dartString_eq (s := ([] : List Bool))
      (fun (_ : Fin 1) p => U.start (Sum.inr ⟨(S.restCrossing j).1, p⟩))
      (Sum.inr ⟨0, p⟩)

end OrientedTangleDiagram.Subtangle

end BarNatan

end
