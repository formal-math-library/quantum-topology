/-
The closed curves of a smoothing of a composite tangle diagram are, one to one, the closed
curves of the smoothing composed from the smoothings of its pieces.
-/
import Canon.Lemmas.BarNatan.WireActEntry
import Canon.Lemmas.BarNatan.PlanarAssoc
import Canon.Lemmas.BarNatan.PlanarUnit
import Canon.Lemmas.BarNatan.WireAct

/-!
# The curves of a composite diagram

A tangle diagram without ends is composed by an arc diagram `D` from tangle diagrams `P i`
placed into its holes.  A smoothing of the composite diagram and the smoothing that `D` composes
from the smoothings of the pieces have the same closed curves, and the relation
`BarNatan.ArcDiagram.SameCurve` matches them one to one: both kinds of closed curves are curves
among all the marked points of `D`, of the pieces and of their smoothed crossings, and two of
them are matched exactly when they are the same curve there.

## Main results

* `BarNatan.ArcDiagram.flatLoopClass_inr_eq_nestLoopClass_inl_iff`,
  `BarNatan.ArcDiagram.flatLoopClass_inl_eq_nestLoopClass_inr_iff`,
  `BarNatan.ArcDiagram.flatLoopClass_inl_eq_nestLoopClass_inl_iff`,
  `BarNatan.ArcDiagram.flatLoopClass_inr_ne_nestLoopClass_inr`: when a closed curve of the
  substituted picture and a closed curve of the nested picture are the same curve, in terms of
  common marked points.
* `BarNatan.ArcDiagram.actSubstLoop`: the closed curves through crossings of the composite
  diagram, the crossings being numbered by pairs.
* `BarNatan.ArcDiagram.sameCurve_inl_inr_inr_iff`,
  `BarNatan.ArcDiagram.sameCurve_inr_inr_inner_iff`,
  `BarNatan.ArcDiagram.sameCurve_inr_inr_inr_inr_iff`: the clauses of `SameCurve` about closed
  curves say that the two curves are the same curve among all marked points.
* `BarNatan.ArcDiagram.existsUnique_sameCurve`: `SameCurve` is a one-to-one matching.
-/

namespace BarNatan

namespace ArcDiagram

section Points

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- A closed curve made of arcs of a diagram and of the diagrams placed into its holes passes
through a marked point of the diagram. -/
theorem exists_mk_inl_eq_of_substLoop (D : ArcDiagram ι ks k)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (γ : SubstLoop D E) :
    ∃ x : ArcEnd ι ks k, Quotient.mk _ (Sum.inl x) = γ.1 := by
  obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
  rcases z with x | ⟨i, p | y⟩
  · exact ⟨x, hz⟩
  · exact ⟨Sum.inr ⟨i, p⟩, (Quotient.sound (curveSetoid_apply_b (substArc_involutive D E)
      substSeam_involutive (Sum.inr ⟨i, Sum.inl p⟩))).symm.trans hz⟩
  · exact absurd rfl (γ.2 _ hz)

omit [Fintype ι] [DecidableEq ι] in
/-- A closed curve made of arcs of a diagram and of the smoothings placed into its holes passes
through a marked point of a hole. -/
theorem exists_mk_inl_inr_eq_of_substLoop (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i))
    (γ : D.SubstLoop fun i => (O i).toArcDiagram) :
    ∃ (i : ι) (p : Fin (ks i)), Quotient.mk _ (Sum.inl (Sum.inr ⟨i, p⟩)) = γ.1 := by
  obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
  rcases z with (q | ⟨i, p⟩) | ⟨i, p | y⟩
  · exact absurd rfl (γ.2 _ hz)
  · exact ⟨i, p, hz⟩
  · exact ⟨i, p, (Quotient.sound (curveSetoid_apply_b
      (substArc_involutive D fun i => (O i).toArcDiagram) substSeam_involutive
      (Sum.inr ⟨i, Sum.inl p⟩))).symm.trans hz⟩
  · exact y.1.elim0

variable (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
  (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2))

/-- A marked point lies on the curve, among all marked points, of a closed curve made of arcs
of `D` and of the `E i` exactly when it lies on that closed curve. -/
theorem mk_inl_eq_flatLoopClass_inr_iff (z : SubstEnd ι ks k κ ls) (γ : SubstLoop D E) :
    Quotient.mk (nestCurve D E O) (Sum.inl z) = flatLoopClass D E O (Sum.inr γ) ↔
      Quotient.mk _ z = γ.1 := by
  rw [mk_eq_flatLoopClass_iff, ← substEndOf_eq_inr_iff]
  change Sum.map _ _ (substEndOf D E z) = Sum.inr γ ↔ _
  rcases substEndOf D E z with x | γ'
  · exact ⟨fun h => absurd h Sum.inl_ne_inr, fun h => absurd h Sum.inl_ne_inr⟩
  · exact ⟨fun h => congrArg Sum.inr (Sum.inr_injective h),
      fun h => congrArg Sum.inr (Sum.inr_injective h)⟩

/-- A marked point of the substituted diagram lies on the curve, among all marked points, of a
closed curve of the smoothing obtained from the substituted diagram exactly when it lies on
that closed curve. -/
theorem mk_substIncl_eq_flatLoopClass_inl_iff (x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k)
    (γ : (D.subst E).SubstLoop fun x => (O x).toArcDiagram) :
    Quotient.mk (nestCurve D E O) (Sum.inl (substIncl x)) = flatLoopClass D E O (Sum.inl γ) ↔
      Quotient.mk _ (Sum.inl x) = γ.1 := by
  rw [mk_eq_flatLoopClass_iff, flatClass_inl_substIncl]
  exact ⟨fun h => Sum.inl_injective h, fun h => congrArg Sum.inl h⟩

variable (hE : ∀ i P q, ((E i).smoothing P).pair q = (E i).smoothingPair P q)

omit [DecidableEq ι] in
include hE in
/-- A marked point of `D` lies on the curve, among all marked points, of a closed curve of the
nested smoothing exactly when it lies on that closed curve. -/
theorem mk_inl_inl_eq_nestLoopClass_inl_iff (x : ArcEnd ι ks k)
    (δ : D.SubstLoop fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram) :
    Quotient.mk (nestCurve D E O) (Sum.inl (Sum.inl x)) = nestLoopClass D E O (Sum.inl δ) ↔
      Quotient.mk _ (Sum.inl x) = δ.1 := by
  rw [mk_eq_nestLoopClass_iff D E O hE]
  exact ⟨fun h => Sum.inl_injective h, fun h => congrArg Sum.inl h⟩

omit [DecidableEq ι] in
include hE in
/-- A marked point of the diagram placed into the hole `i` lies on the curve, among all marked
points, of a closed curve of the smoothing placed into that hole exactly when it lies on that
closed curve. -/
theorem mk_inl_inr_eq_nestLoopClass_inr_iff (i : ι) (y : ArcEnd (κ i) (ls i) (ks i))
    (δ : (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram) :
    Quotient.mk (nestCurve D E O) (Sum.inl (Sum.inr ⟨i, y⟩)) =
        nestLoopClass D E O (Sum.inr ⟨i, δ⟩) ↔
      Quotient.mk _ (Sum.inl y) = δ.1 := by
  rw [mk_eq_nestLoopClass_iff D E O hE, ← (E i).smoothingEndOf_eq_inr_iff fun j => O ⟨i, j⟩]
  change Sum.map _ _ ((E i).smoothingEndOf (fun j => O ⟨i, j⟩) (Sum.inl y)) =
    (Sum.inr ⟨i, δ⟩ : _ ⊕ Σ i, (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram) ↔ _
  rcases (E i).smoothingEndOf (fun j => O ⟨i, j⟩) (Sum.inl y) with q | δ'
  · exact ⟨fun h => absurd h Sum.inl_ne_inr, fun h => absurd h Sum.inl_ne_inr⟩
  · constructor
    · intro h
      exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2)
    · intro h
      rw [Sum.inr_injective h]
      rfl

include hE in
/-- A closed curve made of arcs of `D` and of the `E i` and a closed curve of the nested
smoothing lie on one curve exactly when they pass through a common marked point of `D`. -/
theorem flatLoopClass_inr_eq_nestLoopClass_inl_iff (γ : SubstLoop D E)
    (δ : D.SubstLoop fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram) :
    flatLoopClass D E O (Sum.inr γ) = nestLoopClass D E O (Sum.inl δ) ↔
      ∃ x : ArcEnd ι ks k, Quotient.mk _ (Sum.inl x) = γ.1 ∧ Quotient.mk _ (Sum.inl x) = δ.1 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_mk_inl_eq_of_substLoop D E γ
    have h1 := (mk_inl_eq_flatLoopClass_inr_iff D E O (Sum.inl x) γ).2 hx
    rw [h] at h1
    exact ⟨x, hx, (mk_inl_inl_eq_nestLoopClass_inl_iff D E O hE x δ).1 h1⟩
  · rintro ⟨x, h1, h2⟩
    exact ((mk_inl_eq_flatLoopClass_inr_iff D E O (Sum.inl x) γ).2 h1).symm.trans
      ((mk_inl_inl_eq_nestLoopClass_inl_iff D E O hE x δ).2 h2)

include hE in
/-- A closed curve made of arcs of `D` and of the `E i` is no closed curve of a smoothing
placed into a hole of `D`. -/
theorem flatLoopClass_inr_ne_nestLoopClass_inr (γ : SubstLoop D E) (i : ι)
    (δ : (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram) :
    flatLoopClass D E O (Sum.inr γ) ≠ nestLoopClass D E O (Sum.inr ⟨i, δ⟩) := by
  intro h
  obtain ⟨x, hx⟩ := exists_mk_inl_eq_of_substLoop D E γ
  have h1 := (mk_inl_eq_flatLoopClass_inr_iff D E O (Sum.inl x) γ).2 hx
  rw [h] at h1
  exact absurd ((mk_eq_nestLoopClass_iff D E O hE _ _).1 h1) Sum.inl_ne_inr

include hE in
/-- A closed curve of the smoothing obtained from the substituted diagram and a closed curve of
the smoothing placed into the hole `i` of `D` lie on one curve exactly when they pass through a
common marked point of a hole of `E i`. -/
theorem flatLoopClass_inl_eq_nestLoopClass_inr_iff
    (γ : (D.subst E).SubstLoop fun x => (O x).toArcDiagram) (i : ι)
    (δ : (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram) :
    flatLoopClass D E O (Sum.inl γ) = nestLoopClass D E O (Sum.inr ⟨i, δ⟩) ↔
      ∃ (c : κ i) (p : Fin (ls i c)), Quotient.mk _ (Sum.inl (Sum.inr ⟨⟨i, c⟩, p⟩)) = γ.1 ∧
        Quotient.mk _ (Sum.inl (Sum.inr ⟨c, p⟩)) = δ.1 := by
  constructor
  · intro h
    obtain ⟨c, p, hcp⟩ := exists_mk_inl_inr_eq_of_substLoop (E i) (fun j => O ⟨i, j⟩) δ
    have h1 := (mk_inl_inr_eq_nestLoopClass_inr_iff D E O hE i (Sum.inr ⟨c, p⟩) δ).2 hcp
    rw [← h] at h1
    exact ⟨c, p, (mk_substIncl_eq_flatLoopClass_inl_iff D E O (Sum.inr ⟨⟨i, c⟩, p⟩) γ).1 h1, hcp⟩
  · rintro ⟨c, p, h1, h2⟩
    exact ((mk_substIncl_eq_flatLoopClass_inl_iff D E O (Sum.inr ⟨⟨i, c⟩, p⟩) γ).2 h1).symm.trans
      ((mk_inl_inr_eq_nestLoopClass_inr_iff D E O hE i (Sum.inr ⟨c, p⟩) δ).2 h2)

include hE in
/-- A closed curve of the smoothing obtained from the substituted diagram and a closed curve of
the nested smoothing lie on one curve exactly when an arc of the substituted diagram that
starts on the first curve passes through a marked point of `D` on the second curve. -/
theorem flatLoopClass_inl_eq_nestLoopClass_inl_iff
    (γ : (D.subst E).SubstLoop fun x => (O x).toArcDiagram)
    (δ : D.SubstLoop fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram) :
    flatLoopClass D E O (Sum.inl γ) = nestLoopClass D E O (Sum.inl δ) ↔
      ∃ (i : ι) (c : κ i) (p : Fin (ls i c)) (x : ArcEnd ι ks k),
        Quotient.mk _ (Sum.inl (Sum.inr ⟨⟨i, c⟩, p⟩)) = γ.1 ∧
          (curveSetoid (substArc_involutive D E) substSeam_involutive).r
            (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩) (Sum.inl x) ∧
          Quotient.mk _ (Sum.inl x) = δ.1 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_mk_inl_eq_of_substLoop D
      (fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram) δ
    have h1 := (mk_inl_inl_eq_nestLoopClass_inl_iff D E O hE x δ).2 hx
    rw [← h] at h1
    have h2 : Sum.map _ _ (substEndOf D E (Sum.inl x)) = Sum.inl γ.1 :=
      (mk_eq_flatLoopClass_iff D E O _ (Sum.inl γ)).1 h1
    rcases hs : substEndOf D E (Sum.inl x) with y | γ'
    · rw [hs] at h2
      have h3 := Sum.inl_injective h2
      have h4 := curveSetoid_of_substEndOf_eq_inl D E hs
      rcases y with q | ⟨⟨i, c⟩, p⟩
      · exact absurd rfl (γ.2 _ h3)
      · exact ⟨i, c, p, x, h3, (curveSetoid _ _).symm h4, hx⟩
    · rw [hs] at h2
      exact absurd h2 Sum.inr_ne_inl
  · rintro ⟨i, c, p, x, h1, h2, h3⟩
    have e1 := (mk_substIncl_eq_flatLoopClass_inl_iff D E O (Sum.inr ⟨⟨i, c⟩, p⟩) γ).2 h1
    have e2 := (mk_inl_inl_eq_nestLoopClass_inl_iff D E O hE x δ).2 h3
    have e3 : Quotient.mk (nestCurve D E O) (Sum.inl (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩)) =
        Quotient.mk (nestCurve D E O) (Sum.inl (Sum.inl x)) :=
      Quotient.sound (nestCurve_inl_of_curveSetoid D E O h2)
    exact e1.symm.trans (e3.trans e2)

end Points

section SameCurve

variable {d : ℕ} {ks : Fin d → ℕ} (D : ArcDiagram (Fin d) ks 0) {hD : D.IsDrawable}
  (P : ∀ i, TangleDiagram (ks i))
  (ν : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)) ≃ D.SubstLoop fun i => (P i).arcs)

section State

variable (s : (D.wireAct hD P).State)

/-- The smoothing of the crossing `x.2` of the piece `x.1` in the state `s` of the composite
diagram. -/
def pieceCrossing (x : Σ i, Fin (P i).numCrossings) : Smoothing 4 :=
  crossingSmoothing ((P x.1).oddOver x.2) (s (finSigmaFinEquiv x))

/-- The marked points of the composite diagram and of its smoothed crossings, as marked points
of the substituted arc diagram and of the smoothed crossings of the pieces. -/
def actSubstEnd : SubstEnd (Fin (D.wireAct hD P).numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0) ≃
    SubstEnd (Σ i, Fin (P i).numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0) :=
  reindexSubstEnd (ks := fun _ : Σ i, Fin (P i).numCrossings => 4) (k := 0) finSigmaFinEquiv

/-- The renumbering of the crossings carries the arcs of the composite diagram and of its
smoothed crossings to the arcs of the substituted arc diagram and of the smoothed crossings of
the pieces. -/
theorem actSubstEnd_substArc
    (z : SubstEnd (Fin (D.wireAct hD P).numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0)) :
    D.actSubstEnd P (substArc (D.wireAct hD P).arcs
        (fun c => (crossingSmoothing ((D.wireAct hD P).oddOver c) (s c)).toArcDiagram) z) =
      substArc (D.subst fun i => (P i).arcs) (fun x => (D.pieceCrossing P s x).toArcDiagram)
        (D.actSubstEnd P z) := by
  rcases z with x | ⟨j, y⟩
  · exact congrArg Sum.inl (reindexEndSymm_reindexEnd finSigmaFinEquiv _)
  · have h : D.pieceCrossing P s (finSigmaFinEquiv.symm j) =
        crossingSmoothing ((D.wireAct hD P).oddOver j) (s j) :=
      congrArg (fun c => crossingSmoothing ((D.wireAct hD P).oddOver j) (s c))
        (finSigmaFinEquiv.apply_symm_apply j)
    exact congrArg (fun O : Smoothing 4 => (Sum.inr ⟨finSigmaFinEquiv.symm j,
      O.toArcDiagram.pair y⟩ : SubstEnd (Σ i, Fin (P i).numCrossings) (fun _ => 4) 0
        (fun _ => Fin 0) (fun _ i => i.elim0))) h.symm

/-- The renumbering of the crossings commutes with the passage across the seam. -/
theorem actSubstEnd_substSeam
    (z : SubstEnd (Fin (D.wireAct hD P).numCrossings) (fun _ => 4) 0 (fun _ => Fin 0)
      (fun _ i => i.elim0)) :
    D.actSubstEnd P (substSeam z) = substSeam (D.actSubstEnd P z) :=
  reindexSubstEnd_substSeam (ks := fun _ : Σ i, Fin (P i).numCrossings => 4) (k := 0)
    finSigmaFinEquiv z

/-- The closed curves through crossings of a smoothing of the composite diagram, as closed
curves of the smoothing obtained from the substituted arc diagram and the smoothed crossings of
the pieces. -/
noncomputable def actSubstLoop :
    ((D.wireAct hD P).arcs.SubstLoop fun c =>
        (crossingSmoothing ((D.wireAct hD P).oddOver c) (s c)).toArcDiagram) ≃
      (D.subst fun i => (P i).arcs).SubstLoop fun x => (D.pieceCrossing P s x).toArcDiagram :=
  closedCurveEquiv _ _ _ _ (D.actSubstEnd P) (D.actSubstEnd_substArc P s)
    (D.actSubstEnd_substSeam P)

/-- A dart of a crossing of a piece lies on a closed curve of the substituted picture exactly
when, as a dart of the composite diagram, it lies on the corresponding closed curve. -/
theorem mk_dart_eq_actSubstLoop_iff (x : Σ i, Fin (P i).numCrossings) (p : Fin 4)
    (γ : (D.wireAct hD P).arcs.SubstLoop fun c =>
      (crossingSmoothing ((D.wireAct hD P).oddOver c) (s c)).toArcDiagram) :
    Quotient.mk _ (Sum.inl (Sum.inr ⟨x, p⟩)) = (D.actSubstLoop P s γ).1 ↔
      Quotient.mk _ (Sum.inl (Sum.inr ⟨finSigmaFinEquiv x, p⟩)) = γ.1 := by
  have h : D.actSubstEnd (hD := hD) P (Sum.inl (Sum.inr ⟨finSigmaFinEquiv x, p⟩)) =
      Sum.inl (Sum.inr ⟨x, p⟩) :=
    congrArg (fun y : Σ i, Fin (P i).numCrossings =>
      (Sum.inl (Sum.inr ⟨y, p⟩) : SubstEnd (Σ i, Fin (P i).numCrossings) (fun _ => 4) 0
        (fun _ => Fin 0) (fun _ i => i.elim0))) (finSigmaFinEquiv.symm_apply_apply x)
  rw [← h]
  exact mk_eq_closedCurveEquiv_iff _ _ _ _ (D.actSubstEnd P) (D.actSubstEnd_substArc P s)
    (D.actSubstEnd_substSeam P) _ γ

/-- A closed arc of the composite diagram and a composed closed curve are the same curve exactly
when the closed arc is numbered as a closed curve made of arcs of `D` and of the pieces that
lies on the curve, among all marked points, of the composed curve. -/
theorem sameCurve_inl_inr_inr_iff (n : Fin (D.wireAct hD P).arcs.loops)
    (δ : D.SubstLoop fun i => ((P i).smoothing (D.pieceState P s i)).toArcDiagram) :
    D.SameCurve P ν s (Sum.inl n) (Sum.inr (Sum.inr δ)) ↔
      ∃ q : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)),
        (n : ℕ) = D.loops + ∑ i, (P i).arcs.loops + q ∧
        flatLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s) (Sum.inr (ν q)) =
          nestLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s) (Sum.inl δ) := by
  have key := fun q => flatLoopClass_inr_eq_nestLoopClass_inl_iff D (fun i => (P i).arcs)
    (D.pieceCrossing P s) (fun i Q q => (P i).planar.smoothing_pair Q q) (ν q) δ
  constructor
  · rintro ⟨q, z, h1, h2, h3⟩
    exact ⟨q, h1, (key q).2 ⟨z, h2, h3⟩⟩
  · rintro ⟨q, h1, h2⟩
    obtain ⟨z, h3, h4⟩ := (key q).1 h2
    exact ⟨q, z, h1, h3, h4⟩

/-- A closed curve through crossings of the composite diagram and a closed curve of the
smoothing of the piece `i` are the same curve exactly when they lie on one curve among all
marked points. -/
theorem sameCurve_inr_inr_inner_iff
    (γ : (D.wireAct hD P).arcs.SubstLoop fun c =>
      (crossingSmoothing ((D.wireAct hD P).oddOver c) (s c)).toArcDiagram) (i : Fin d)
    (δ : (P i).arcs.SubstLoop fun c =>
      (crossingSmoothing ((P i).oddOver c) (D.pieceState P s i c)).toArcDiagram) :
    D.SameCurve P ν s (Sum.inr (Sum.inr γ)) (Sum.inr (Sum.inl ⟨i, Sum.inr (Sum.inr δ)⟩)) ↔
      flatLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s) (Sum.inl (D.actSubstLoop P s γ)) =
        nestLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s) (Sum.inr ⟨i, δ⟩) := by
  refine Iff.trans ?_ (flatLoopClass_inl_eq_nestLoopClass_inr_iff D (fun i => (P i).arcs)
    (D.pieceCrossing P s) (fun i Q q => (P i).planar.smoothing_pair Q q)
    (D.actSubstLoop P s γ) i δ).symm
  constructor
  · rintro ⟨c, p, h1, h2⟩
    exact ⟨c, p, (D.mk_dart_eq_actSubstLoop_iff P s ⟨i, c⟩ p γ).2 h1, h2⟩
  · rintro ⟨c, p, h1, h2⟩
    exact ⟨c, p, (D.mk_dart_eq_actSubstLoop_iff P s ⟨i, c⟩ p γ).1 h1, h2⟩

/-- A closed curve through crossings of the composite diagram and a composed closed curve are
the same curve exactly when they lie on one curve among all marked points. -/
theorem sameCurve_inr_inr_inr_inr_iff
    (γ : (D.wireAct hD P).arcs.SubstLoop fun c =>
      (crossingSmoothing ((D.wireAct hD P).oddOver c) (s c)).toArcDiagram)
    (δ : D.SubstLoop fun i => ((P i).smoothing (D.pieceState P s i)).toArcDiagram) :
    D.SameCurve P ν s (Sum.inr (Sum.inr γ)) (Sum.inr (Sum.inr δ)) ↔
      flatLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s) (Sum.inl (D.actSubstLoop P s γ)) =
        nestLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s) (Sum.inl δ) := by
  refine Iff.trans ?_ (flatLoopClass_inl_eq_nestLoopClass_inl_iff D (fun i => (P i).arcs)
    (D.pieceCrossing P s) (fun i Q q => (P i).planar.smoothing_pair Q q)
    (D.actSubstLoop P s γ) δ).symm
  constructor
  · rintro ⟨i, c, p, z, h1, h2, h3⟩
    exact ⟨i, c, p, z, (D.mk_dart_eq_actSubstLoop_iff P s ⟨i, c⟩ p γ).2 h1, h2, h3⟩
  · rintro ⟨i, c, p, z, h1, h2, h3⟩
    exact ⟨i, c, p, z, (D.mk_dart_eq_actSubstLoop_iff P s ⟨i, c⟩ p γ).1 h1, h2, h3⟩

end State

/-- `SameCurve` matches the closed curves of the smoothing of a composite diagram one to one
with the closed curves of the smoothing composed from the smoothings of the pieces: closed arcs
correspond by their numbers, and closed curves correspond when they are the same curve among
all marked points. -/
theorem existsUnique_sameCurve (s : (D.wireAct hD P).State) :
    (∀ l, ∃! l', D.SameCurve P ν s l l') ∧ ∀ l', ∃! l, D.SameCurve P ν s l l' := by
  have hE : ∀ i Q q, ((P i).arcs.smoothing Q).pair q = (P i).arcs.smoothingPair Q q :=
    fun i Q q => (P i).planar.smoothing_pair Q q
  have hΦ := flatLoopClass_curveLoopEquiv D (fun i => (P i).arcs) (D.pieceCrossing P s) hE
  have hfi := flatLoopClass_injective D (fun i => (P i).arcs) (D.pieceCrossing P s)
  have hni := nestLoopClass_injective D (fun i => (P i).arcs) (D.pieceCrossing P s) hE
  have hne := flatLoopClass_inr_ne_nestLoopClass_inr D (fun i => (P i).arcs)
    (D.pieceCrossing P s) hE
  have hsymm : ∀ c, flatLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s) c =
      nestLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s)
        ((curveLoopEquiv D (fun i => (P i).arcs) (D.pieceCrossing P s) hE).symm c) := by
    intro c
    rw [← hΦ, Equiv.apply_symm_apply]
  constructor
  · rintro (n | u | γ)
    · by_cases h1 : (n : ℕ) < D.loops
      · refine ⟨Sum.inl ⟨n, h1⟩, rfl, ?_⟩
        rintro (l0 | ⟨i, m | u | δ⟩ | δ) h
        · exact congrArg Sum.inl (Fin.ext (h : (n : ℕ) = l0).symm)
        · have h' : (n : ℕ) =
              D.loops + (finSigmaFinEquiv (⟨i, m⟩ : Σ i, Fin (P i).arcs.loops) : ℕ) := h
          omega
        · exact u.2.elim0
        · exact h.elim
        · obtain ⟨q, z, h2, -⟩ := h
          omega
      · by_cases h2 : (n : ℕ) < D.loops + ∑ i, (P i).arcs.loops
        · obtain ⟨⟨i0, m0⟩, hx⟩ : ∃ x : Σ i, Fin (P i).arcs.loops,
              (n : ℕ) = D.loops + (finSigmaFinEquiv x : ℕ) := by
            refine ⟨finSigmaFinEquiv.symm ⟨n - D.loops, by omega⟩, ?_⟩
            rw [Equiv.apply_symm_apply]
            show (n : ℕ) = D.loops + (n - D.loops)
            omega
          refine ⟨Sum.inr (Sum.inl ⟨i0, Sum.inl m0⟩), hx, ?_⟩
          rintro (l0 | ⟨i, m | u | δ⟩ | δ) h
          · have h' : (n : ℕ) = l0 := h
            have := l0.isLt
            omega
          · have h' : (n : ℕ) =
                D.loops + (finSigmaFinEquiv (⟨i, m⟩ : Σ i, Fin (P i).arcs.loops) : ℕ) := h
            have h3 : (⟨i, m⟩ : Σ i, Fin (P i).arcs.loops) = ⟨i0, m0⟩ :=
              finSigmaFinEquiv.injective (Fin.ext (by omega))
            cases h3
            rfl
          · exact u.2.elim0
          · exact h.elim
          · obtain ⟨q, z, h3, -⟩ := h
            omega
        · have h3 : (n : ℕ) < D.loops + ∑ i, (P i).arcs.loops +
              Fintype.card (D.SubstLoop fun i => (P i).arcs) := n.isLt
          obtain ⟨q, hq⟩ : ∃ q : Fin (Fintype.card (D.SubstLoop fun i => (P i).arcs)),
              (n : ℕ) = D.loops + ∑ i, (P i).arcs.loops + q :=
            ⟨⟨n - D.loops - ∑ i, (P i).arcs.loops, by omega⟩, by
              show (n : ℕ) = _ + _ + (n - D.loops - ∑ i, (P i).arcs.loops)
              omega⟩
          have h4 := hsymm (Sum.inr (ν q))
          rcases hc : (curveLoopEquiv D (fun i => (P i).arcs) (D.pieceCrossing P s) hE).symm
            (Sum.inr (ν q)) with δ | ⟨i, δ⟩
          · rw [hc] at h4
            refine ⟨Sum.inr (Sum.inr δ),
              (D.sameCurve_inl_inr_inr_iff P ν s n δ).2 ⟨q, hq, h4⟩, ?_⟩
            rintro (l0 | ⟨i, m | u | δ'⟩ | δ') h
            · have h' : (n : ℕ) = l0 := h
              have := l0.isLt
              omega
            · have h' : (n : ℕ) =
                  D.loops + (finSigmaFinEquiv (⟨i, m⟩ : Σ i, Fin (P i).arcs.loops) : ℕ) := h
              have := (finSigmaFinEquiv (⟨i, m⟩ : Σ i, Fin (P i).arcs.loops)).isLt
              omega
            · exact u.2.elim0
            · exact h.elim
            · obtain ⟨q', h5, h6⟩ := (D.sameCurve_inl_inr_inr_iff P ν s n δ').1 h
              obtain rfl : q' = q := Fin.ext (by omega)
              exact congrArg (fun x => Sum.inr (Sum.inr x))
                (Sum.inl_injective (hni (h6.symm.trans h4)))
          · rw [hc] at h4
            exact absurd h4 (hne (ν q) i δ)
    · exact u.2.elim0
    · have h4 := hsymm (Sum.inl (D.actSubstLoop P s γ))
      rcases hc : (curveLoopEquiv D (fun i => (P i).arcs) (D.pieceCrossing P s) hE).symm
        (Sum.inl (D.actSubstLoop P s γ)) with δ | ⟨i, δ⟩
      · rw [hc] at h4
        refine ⟨Sum.inr (Sum.inr δ), (D.sameCurve_inr_inr_inr_inr_iff P ν s γ δ).2 h4, ?_⟩
        rintro (l0 | ⟨i, m | u | δ'⟩ | δ') h
        · exact h.elim
        · exact h.elim
        · exact u.2.elim0
        · have h5 := (D.sameCurve_inr_inr_inner_iff P ν s γ i δ').1 h
          exact absurd (hni (h5.symm.trans h4)) Sum.inr_ne_inl
        · have h5 := (D.sameCurve_inr_inr_inr_inr_iff P ν s γ δ').1 h
          exact congrArg (fun x => Sum.inr (Sum.inr x))
            (Sum.inl_injective (hni (h5.symm.trans h4)))
      · rw [hc] at h4
        refine ⟨Sum.inr (Sum.inl ⟨i, Sum.inr (Sum.inr δ)⟩),
          (D.sameCurve_inr_inr_inner_iff P ν s γ i δ).2 h4, ?_⟩
        rintro (l0 | ⟨i', m | u | δ'⟩ | δ') h
        · exact h.elim
        · exact h.elim
        · exact u.2.elim0
        · have h5 := (D.sameCurve_inr_inr_inner_iff P ν s γ i' δ').1 h
          have h6 := Sum.inr_injective (hni (h5.symm.trans h4))
          cases h6
          rfl
        · have h5 := (D.sameCurve_inr_inr_inr_inr_iff P ν s γ δ').1 h
          exact absurd (hni (h5.symm.trans h4)) Sum.inl_ne_inr
  · rintro (l0 | ⟨i, m | u | δ⟩ | δ)
    · have hl : (l0 : ℕ) < D.loops + ∑ i, (P i).arcs.loops +
          Fintype.card (D.SubstLoop fun i => (P i).arcs) := by
        have := l0.isLt
        omega
      refine ⟨Sum.inl ⟨l0, hl⟩, rfl, ?_⟩
      rintro (n | u | γ) h
      · exact congrArg Sum.inl (Fin.ext (h : (n : ℕ) = l0))
      · exact u.2.elim0
      · exact h.elim
    · have hm : D.loops + (finSigmaFinEquiv (⟨i, m⟩ : Σ i, Fin (P i).arcs.loops) : ℕ) <
          D.loops + ∑ i, (P i).arcs.loops +
            Fintype.card (D.SubstLoop fun i => (P i).arcs) := by
        have := (finSigmaFinEquiv (⟨i, m⟩ : Σ i, Fin (P i).arcs.loops)).isLt
        omega
      refine ⟨Sum.inl ⟨_, hm⟩, rfl, ?_⟩
      rintro (n | u | γ) h
      · exact congrArg Sum.inl (Fin.ext (h : (n : ℕ) = _))
      · exact u.2.elim0
      · exact h.elim
    · exact u.2.elim0
    · have h4 := hΦ (Sum.inr ⟨i, δ⟩)
      rcases hc : curveLoopEquiv D (fun i => (P i).arcs) (D.pieceCrossing P s) hE
        (Sum.inr ⟨i, δ⟩) with γ₀ | γ'
      · rw [hc] at h4
        have h4' : flatLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s)
            (Sum.inl (D.actSubstLoop P s ((D.actSubstLoop P s).symm γ₀))) =
            nestLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s) (Sum.inr ⟨i, δ⟩) := by
          rw [Equiv.apply_symm_apply]
          exact h4
        refine ⟨Sum.inr (Sum.inr ((D.actSubstLoop P s).symm γ₀)),
          (D.sameCurve_inr_inr_inner_iff P ν s _ i δ).2 h4', ?_⟩
        rintro (n | u | γ) h
        · exact h.elim
        · exact u.2.elim0
        · have h5 := (D.sameCurve_inr_inr_inner_iff P ν s γ i δ).1 h
          have h6 : D.actSubstLoop P s γ = γ₀ := Sum.inl_injective (hfi (h5.trans h4.symm))
          rw [← h6, Equiv.symm_apply_apply]
      · rw [hc] at h4
        exact absurd h4 (hne γ' i δ)
    · have h4 := hΦ (Sum.inl δ)
      rcases hc : curveLoopEquiv D (fun i => (P i).arcs) (D.pieceCrossing P s) hE
        (Sum.inl δ) with γ₀ | γ'
      · rw [hc] at h4
        have h4' : flatLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s)
            (Sum.inl (D.actSubstLoop P s ((D.actSubstLoop P s).symm γ₀))) =
            nestLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s) (Sum.inl δ) := by
          rw [Equiv.apply_symm_apply]
          exact h4
        refine ⟨Sum.inr (Sum.inr ((D.actSubstLoop P s).symm γ₀)),
          (D.sameCurve_inr_inr_inr_inr_iff P ν s _ δ).2 h4', ?_⟩
        rintro (n | u | γ) h
        · obtain ⟨q, -, h6⟩ := (D.sameCurve_inl_inr_inr_iff P ν s n δ).1 h
          exact absurd (hfi (h6.trans h4.symm)) Sum.inr_ne_inl
        · exact u.2.elim0
        · have h5 := (D.sameCurve_inr_inr_inr_inr_iff P ν s γ δ).1 h
          have h6 : D.actSubstLoop P s γ = γ₀ := Sum.inl_injective (hfi (h5.trans h4.symm))
          rw [← h6, Equiv.symm_apply_apply]
      · rw [hc] at h4
        have h4' : flatLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s)
            (Sum.inr (ν (ν.symm γ'))) =
            nestLoopClass D (fun i => (P i).arcs) (D.pieceCrossing P s) (Sum.inl δ) := by
          rw [Equiv.apply_symm_apply]
          exact h4
        have hq : D.loops + ∑ i, (P i).arcs.loops + (ν.symm γ' : ℕ) <
            D.loops + ∑ i, (P i).arcs.loops +
              Fintype.card (D.SubstLoop fun i => (P i).arcs) := by
          have := (ν.symm γ').isLt
          omega
        refine ⟨Sum.inl ⟨_, hq⟩,
          (D.sameCurve_inl_inr_inr_iff P ν s _ δ).2 ⟨ν.symm γ', rfl, h4'⟩, ?_⟩
        rintro (n | u | γ) h
        · obtain ⟨q', h5, h6⟩ := (D.sameCurve_inl_inr_inr_iff P ν s n δ).1 h
          have h7 : ν q' = γ' := Sum.inr_injective (hfi (h6.trans h4.symm))
          have h8 : q' = ν.symm γ' := by rw [← h7, Equiv.symm_apply_apply]
          exact congrArg Sum.inl (Fin.ext (by rw [h5, h8]))
        · exact u.2.elim0
        · have h5 := (D.sameCurve_inr_inr_inr_inr_iff P ν s γ δ).1 h
          exact absurd (hfi (h5.trans h4.symm)) Sum.inl_ne_inr

end SameCurve

end ArcDiagram

end BarNatan
