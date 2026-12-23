/-
Tests for the third Reidemeister move at a triangle.
-/
import Canon.Diagram.TriangleMove
import Canon.Diagram.Reidemeister.Sanity
import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Lemmas.Diagram.Raw.Relabel
import Canon.Lemmas.LinkPoly.BracketTriangle

namespace Diagram

namespace PD

namespace TriangleMove

open Example Reidemeister

variable {D D' : PD} {x y z : D.Dart} {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
  {Ψ Ψ' : D.Dart → D'.Dart}

/-! ### The move and the relabelled flip of a triangle -/

/-- The move at a triangle, in terms of the diagram with the triangle flipped: the corners lie at
three crossings, the three sides are arcs, the strands lie in three layers, the new diagram is
the flipped one relabelled by `e` and `r`, and `Ψ` is the exchange of passages followed by the
relabelling of the darts. -/
theorem isOmega3At_iff_isIsoVia :
    D.IsOmega3At D' x y z e r Ψ ↔
      (x.1 ≠ y.1 ∧ y.1 ≠ z.1 ∧ x.1 ≠ z.1) ∧
        (D.edge (D.rot x) = y ∧ D.edge (D.rot y) = z ∧ D.edge (D.rot z) = x) ∧
        ¬ (D.isOver x = D.isOver y ∧ D.isOver y = D.isOver z) ∧
        ∃ h : (D.flipTriangle x y z).IsIsoVia D' e r,
          Ψ = fun u => h.dartEquiv (D.trianglePerm x y z u) := by
  constructor
  · rintro ⟨hxy, hyz, hxz, h1, h2, h3, hl, hover, hΨ, hedge, hloops⟩
    refine ⟨⟨hxy, hyz, hxz⟩, ⟨h1, h2, h3⟩, hl, ⟨hloops.symm, ?_, fun c i => hover (c, i)⟩,
      funext hΨ⟩
    intro c i
    have h := hedge ((D.trianglePerm x y z).symm (c, i))
    rw [hΨ, hΨ, Equiv.apply_symm_apply] at h
    rw [flipTriangle_edge hxy hyz hxz h1 h2 h3]
    exact h
  · rintro ⟨⟨hxy, hyz, hxz⟩, ⟨h1, h2, h3⟩, hl, hv, rfl⟩
    refine ⟨hxy, hyz, hxz, h1, h2, h3, hl, fun u => hv.2.2 u.1 u.2, fun _ => rfl, ?_, hv.1.symm⟩
    intro u
    have h := hv.edge_dartEquiv (D.trianglePerm x y z u)
    have h' : (D.flipTriangle x y z).edge (D.trianglePerm x y z u) =
        D.trianglePerm x y z (D.edge u) := by
      rw [flipTriangle_edge hxy hyz hxz h1 h2 h3, Equiv.symm_apply_apply]
    rw [h'] at h
    exact h

/-- A move at a triangle is a flip of a triangle in the sense of the third move. -/
theorem flipsTriangle_of_isOmega3At (h : D.IsOmega3At D' x y z e r Ψ) : FlipsTriangle D D' := by
  obtain ⟨⟨hxy, hyz, hxz⟩, ⟨h1, h2, h3⟩, hl, hv, -⟩ := isOmega3At_iff_isIsoVia.1 h
  exact flipsTriangle_iff.2 ⟨x, y, z, hxy, hyz, hxz, h1, h2, h3, hl, (iso_iff _ _).2 ⟨e, r, hv⟩⟩

/-- Forgetting the data of the move gives back the flip of a triangle: the diagram `D'` is `D`
with a strand moved across a triangle exactly when the move is performed at some triangle, with
some naming of the crossings and darts. -/
theorem flipsTriangle_iff_exists_isOmega3At :
    FlipsTriangle D D' ↔ ∃ x y z e r Ψ, D.IsOmega3At D' x y z e r Ψ := by
  constructor
  · intro h
    obtain ⟨x, y, z, hxy, hyz, hxz, h1, h2, h3, hl, hiso⟩ := flipsTriangle_iff.1 h
    obtain ⟨e, r, hv⟩ := (iso_iff _ _).1 hiso
    exact ⟨x, y, z, e, r, _, isOmega3At_iff_isIsoVia.2
      ⟨⟨hxy, hyz, hxz⟩, ⟨h1, h2, h3⟩, hl, hv, rfl⟩⟩
  · rintro ⟨x, y, z, e, r, Ψ, h⟩
    exact flipsTriangle_of_isOmega3At h

/-- Forgetting the data of the move gives back the third Reidemeister move `Ω₃` of the codes: two
codes differ by the third move exactly when the second is the first after the move at some
triangle. -/
theorem isOmega3_iff_exists_isOmega3At :
    D.IsOmega3 D' ↔ ∃ x y z e r Ψ, D.IsOmega3At D' x y z e r Ψ :=
  isOmega3_iff_flipsTriangle.trans flipsTriangle_iff_exists_isOmega3At

/-- A move at a triangle is a Reidemeister move. -/
theorem isReidemeisterMove_of_isOmega3At (h : D.IsOmega3At D' x y z e r Ψ) :
    D.IsReidemeisterMove D' :=
  Or.inr (Or.inr (Or.inl (flipsTriangle_of_isOmega3At h)))

/-- The move keeps the number of components, the number of crossings and the number of
components without crossings. -/
theorem counts_of_isOmega3At (h : D.IsOmega3At D' x y z e r Ψ) :
    D.numComponentsB = D'.numComponentsB ∧ D'.numCrossings = D.numCrossings ∧
      D'.loops = D.loops :=
  ⟨(isOmega3_counts (Or.inl (flipsTriangle_of_isOmega3At h))).1, (Fin.equiv_iff_eq.1 ⟨e⟩).symm,
    h.2.2.2.2.2.2.2.2.2.2⟩

/-- The Kauffman bracket of a diagram does not change in the move: the bracket is invariant
under the third Reidemeister move. -/
theorem kauffmanBracket_eq_of_isOmega3At (h : D.IsOmega3At D' x y z e r Ψ) :
    LinkPoly.kauffmanBracket D = LinkPoly.kauffmanBracket D' :=
  LinkPoly.kauffmanBracket_eq_of_flipsTriangle (flipsTriangle_of_isOmega3At h)

/-- The move does not depend on which of the three strands lies on top: the mirror images of
the two diagrams differ by the move at the same triangle, with the same names and the same
correspondence of the ends of the arcs. -/
theorem isOmega3At_mirror (h : D.IsOmega3At D' x y z e r Ψ) :
    D.mirror.IsOmega3At D'.mirror x y z e r Ψ := by
  obtain ⟨hxy, hyz, hxz, h1, h2, h3, hl, hover, hΨ, hedge, hloops⟩ := h
  exact ⟨hxy, hyz, hxz, h1, h2, h3, fun hc => hl ⟨Bool.not_inj hc.1, Bool.not_inj hc.2⟩,
    fun u => congrArg (!·) (hover u), hΨ, hedge, hloops⟩

/-! ### The correspondence of the ends of the arcs -/

/-- The correspondence of the ends of the arcs is determined by the triangle and the naming of
the crossings and darts. -/
theorem eq_of_isOmega3At (h : D.IsOmega3At D' x y z e r Ψ) (h' : D.IsOmega3At D' x y z e r Ψ') :
    Ψ = Ψ' :=
  funext fun u => (h.2.2.2.2.2.2.2.2.1 u).trans (h'.2.2.2.2.2.2.2.2.1 u).symm

/-- The correspondence of the ends of the arcs is a bijection of the darts. -/
theorem bijective_of_isOmega3At (h : D.IsOmega3At D' x y z e r Ψ) : Function.Bijective Ψ := by
  obtain ⟨-, -, -, hv, rfl⟩ := isOmega3At_iff_isIsoVia.1 h
  exact hv.dartEquiv.bijective.comp (D.trianglePerm x y z).bijective

/-- At a crossing away from the triangle nothing happens: an end of an arc there becomes the
dart with the same place at the crossing that the crossing becomes. -/
theorem apply_of_fst_ne (h : D.IsOmega3At D' x y z e r Ψ) (u : D.Dart) (hx : u.1 ≠ x.1)
    (hy : u.1 ≠ y.1) (hz : u.1 ≠ z.1) : Ψ u = (e u.1, u.2 + r u.1) := by
  have n : ∀ {v w : D.Dart}, u.1 ≠ v.1 → u.1 ≠ w.1 → Equiv.swap v w u = u := fun h1 h2 =>
    Equiv.swap_apply_of_ne_of_ne (fun e => h1 (congrArg Prod.fst e))
      (fun e => h2 (congrArg Prod.fst e))
  have hu : D.trianglePerm x y z u = u := by
    unfold trianglePerm
    simp only [Equiv.Perm.mul_apply]
    rw [n (v := D.opp (D.rot z)) hz hx, n (v := D.rot z) (w := D.opp x) hz hx,
      n (v := D.opp (D.rot y)) hy hz, n (v := D.rot y) (w := D.opp z) hy hz,
      n (v := D.opp (D.rot x)) hx hy, n (v := D.rot x) (w := D.opp y) hx hy]
  rw [h.2.2.2.2.2.2.2.2.1 u, hu]

/-- At the triangle the passages are exchanged: the end of a side at the dart after a corner
becomes the dart opposite to the next corner, and the outer end of a strand opposite to a corner
becomes the dart after the corner before it.  So the side from the dart after `x` to `y` becomes
the arc of `D'` that leaves the crossing of `x` at the dart after the one opposite to `x` and
ends at the dart opposite to `y`: a side of a triangle of `D'` whose corners are the darts
opposite to `x`, `y`, `z`. -/
theorem apply_of_isOmega3At (h : D.IsOmega3At D' x y z e r Ψ) :
    Ψ (D.rot x) = (e y.1, y.2 + 2 + r y.1) ∧ Ψ y = (e x.1, x.2 + 1 + 2 + r x.1) ∧
      Ψ (D.rot y) = (e z.1, z.2 + 2 + r z.1) ∧ Ψ z = (e y.1, y.2 + 1 + 2 + r y.1) ∧
      Ψ (D.rot z) = (e x.1, x.2 + 2 + r x.1) ∧ Ψ x = (e z.1, z.2 + 1 + 2 + r z.1) ∧
      Ψ (D.opp y) = (e x.1, x.2 + 1 + r x.1) ∧ Ψ (D.opp z) = (e y.1, y.2 + 1 + r y.1) ∧
      Ψ (D.opp x) = (e z.1, z.2 + 1 + r z.1) := by
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, inv⟩ := trianglePerm_apply D h.1 h.2.1 h.2.2.1
  have hΨ := h.2.2.2.2.2.2.2.2.1
  have w₁ : D.trianglePerm x y z (D.opp y) = D.rot x := by
    have h := inv (D.rot x)
    rw [v₁] at h
    exact h
  have w₂ : D.trianglePerm x y z y = D.opp (D.rot x) := by
    have h := inv (D.opp (D.rot x))
    rw [v₂] at h
    exact h
  have w₃ : D.trianglePerm x y z (D.opp z) = D.rot y := by
    have h := inv (D.rot y)
    rw [v₃] at h
    exact h
  have w₄ : D.trianglePerm x y z z = D.opp (D.rot y) := by
    have h := inv (D.opp (D.rot y))
    rw [v₄] at h
    exact h
  have w₅ : D.trianglePerm x y z (D.opp x) = D.rot z := by
    have h := inv (D.rot z)
    rw [v₅] at h
    exact h
  have w₆ : D.trianglePerm x y z x = D.opp (D.rot z) := by
    have h := inv (D.opp (D.rot z))
    rw [v₆] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΨ, v₁]; rfl
  · rw [hΨ, w₂]; rfl
  · rw [hΨ, v₃]; rfl
  · rw [hΨ, w₄]; rfl
  · rw [hΨ, v₅]; rfl
  · rw [hΨ, w₆]; rfl
  · rw [hΨ, w₁]; rfl
  · rw [hΨ, w₃]; rfl
  · rw [hΨ, w₅]; rfl

/-- The move can be undone: the darts of `D'` opposite to the old corners are the corners of a
triangle of `D'`, the move at this triangle with the inverse naming gives `D` again, and its
correspondence of the ends of the arcs is inverse to that of the move. -/
theorem isOmega3At_symm (h : D.IsOmega3At D' x y z e r Ψ) :
    ∃ Ψ' : D'.Dart → D.Dart,
      D'.IsOmega3At D (e x.1, x.2 + 2 + r x.1) (e y.1, y.2 + 2 + r y.1) (e z.1, z.2 + 2 + r z.1)
        e.symm (fun k => -r (e.symm k)) Ψ' ∧ ∀ u, Ψ' (Ψ u) = u := by
  obtain ⟨hxy, hyz, hxz, h1, h2, h3, hl, hover, hΨ, hedge, hloops⟩ := h
  obtain ⟨v₁, v₂, v₃, v₄, v₅, v₆, inv⟩ := trianglePerm_apply D hxy hyz hxz
  -- the naming `φ` of the darts, and its inverse `ψ`
  let φ : D.Dart → D'.Dart := fun u => (e u.1, u.2 + r u.1)
  let ψ : D'.Dart → D.Dart := fun v => (e.symm v.1, v.2 + -r (e.symm v.1))
  have ψφ : ∀ d, ψ (φ d) = d := fun d => by
    show (e.symm (e d.1), d.2 + r d.1 + -r (e.symm (e d.1))) = d
    rw [Equiv.symm_apply_apply, add_neg_cancel_right]
  have φψ : ∀ v, φ (ψ v) = v := fun v => by
    show (e (e.symm v.1), v.2 + -r (e.symm v.1) + r (e.symm v.1)) = v
    rw [Equiv.apply_symm_apply, neg_add_cancel_right]
  have hψ : Function.Injective ψ := fun a b hab => by rw [← φψ a, ← φψ b, hab]
  have hr : ∀ v : D'.Dart, ψ (D'.rot v) = D.rot (ψ v) := fun v =>
    Prod.ext rfl (add_right_comm _ _ _)
  have ho : ∀ v : D'.Dart, ψ (D'.opp v) = D.opp (ψ v) := fun v =>
    Prod.ext rfl (add_right_comm _ _ _)
  -- the exchange of passages of `D'` at the new triangle is that of `D` with the new names
  have conj : ∀ v, ψ (D'.trianglePerm (φ (D.opp x)) (φ (D.opp y)) (φ (D.opp z)) v) =
      D.trianglePerm x y z (ψ v) := by
    intro v
    have h : ∀ a b c : D'.Dart,
        ψ (D'.trianglePerm a b c v) = D.trianglePerm (ψ a) (ψ b) (ψ c) (ψ v) := by
      intro a b c
      unfold trianglePerm
      simp only [Equiv.Perm.mul_apply, ← hψ.swap_apply, hr, ho]
    rw [h, ψφ, ψφ, ψφ, trianglePerm_opp D hxy hyz hxz]
  have back : ∀ u, ψ (D'.trianglePerm (φ (D.opp x)) (φ (D.opp y)) (φ (D.opp z)) (Ψ u)) = u :=
    fun u => by
      rw [conj, hΨ]
      show D.trianglePerm x y z (ψ (φ (D.trianglePerm x y z u))) = u
      rw [ψφ, inv]
  -- a side of the old triangle, seen from the other side, is a side of the new one
  have side : ∀ {a b : D.Dart}, D.edge (D.rot a) = b →
      D.trianglePerm x y z (D.rot a) = D.opp b → D.trianglePerm x y z (D.opp (D.rot a)) = b →
      D'.edge (D'.rot (φ (D.opp a))) = φ (D.opp b) := by
    intro a b hab va wa
    have wb : D.trianglePerm x y z b = D.opp (D.rot a) := by rw [← wa, inv]
    have e₁ : D'.rot (φ (D.opp a)) = Ψ b := by
      rw [hΨ, wb]
      exact Prod.ext rfl (by
        show a.2 + 2 + r a.1 + 1 = a.2 + 1 + 2 + r a.1
        abel)
    have e₂ : D.edge b = D.rot a := by rw [← hab, D.edge_edge]
    rw [e₁, hedge, e₂, hΨ, va]
  have ov : ∀ d : D.Dart, D'.isOver (φ (D.opp d)) = D.isOver d := fun d =>
    (hover (D.opp d)).trans (isOver_opp D d)
  refine ⟨fun v => ψ (D'.trianglePerm (φ (D.opp x)) (φ (D.opp y)) (φ (D.opp z)) v),
    ⟨fun h => hxy (e.injective h), fun h => hyz (e.injective h), fun h => hxz (e.injective h),
      side h1 v₁ v₂, side h2 v₃ v₄, side h3 v₅ v₆,
      fun hc => hl ⟨((ov x).symm.trans hc.1).trans (ov y), ((ov y).symm.trans hc.2).trans (ov z)⟩,
      fun v => ((congrArg D'.isOver (φψ v)).symm.trans (hover (ψ v))).symm, fun _ => rfl, ?_,
      hloops.symm⟩, back⟩
  intro v
  obtain ⟨u, rfl⟩ : ∃ u, Ψ u = v := ⟨D.trianglePerm x y z (ψ v), by
    rw [hΨ, inv]
    exact φψ v⟩
  show D.edge (ψ (D'.trianglePerm (φ (D.opp x)) (φ (D.opp y)) (φ (D.opp z)) (Ψ u))) =
    ψ (D'.trianglePerm (φ (D.opp x)) (φ (D.opp y)) (φ (D.opp z)) (D'.edge (Ψ u)))
  rw [back, hedge, back]

/-! ### Examples -/

/-- A move: the strand of `trefoilChanged` moved across the triangle with corners at the darts
`1` of the crossings `2`, `1`, `0` gives `threeCurls`, with the same names for the crossings and
darts; the ends of the arcs correspond by the exchange of passages. -/
theorem isOmega3At_trefoilChanged :
    trefoilChanged.IsOmega3At threeCurls ((2 : Fin 3), 1) ((1 : Fin 3), 1) ((0 : Fin 3), 1)
      (finCongr rfl) (fun _ => 0) (fun u =>
        (finCongr rfl
            (trefoilChanged.trianglePerm ((2 : Fin 3), 1) ((1 : Fin 3), 1) ((0 : Fin 3), 1) u).1,
          (trefoilChanged.trianglePerm ((2 : Fin 3), 1) ((1 : Fin 3), 1) ((0 : Fin 3), 1)
            u).2)) := by
  decide

/-- The move back, at the triangle of `threeCurls` with corners at the darts `3`. -/
theorem isOmega3At_threeCurls :
    threeCurls.IsOmega3At trefoilChanged ((2 : Fin 3), 3) ((1 : Fin 3), 3) ((0 : Fin 3), 3)
      (finCongr rfl) (fun _ => 0) (fun u =>
        (finCongr rfl
            (threeCurls.trianglePerm ((2 : Fin 3), 3) ((1 : Fin 3), 3) ((0 : Fin 3), 3) u).1,
          (threeCurls.trianglePerm ((2 : Fin 3), 3) ((1 : Fin 3), 3) ((0 : Fin 3), 3) u).2)) := by
  decide

/-- In the move on `trefoilChanged` the side of the triangle from `(2, 2)` to `(1, 1)` becomes
the arc of `threeCurls` from `(1, 3)` to `(2, 0)`, and the outer arc from `(0, 0)` to `(1, 3)`
becomes the curl from `(2, 1)` to `(2, 2)` at the crossing `2`. -/
theorem apply_trefoilChanged (Ψ : trefoilChanged.Dart → threeCurls.Dart)
    (h : trefoilChanged.IsOmega3At threeCurls ((2 : Fin 3), 1) ((1 : Fin 3), 1) ((0 : Fin 3), 1)
      (finCongr rfl) (fun _ => 0) Ψ) :
    Ψ ((2 : Fin 3), 2) = (((1 : Fin 3), 3) : threeCurls.Dart) ∧
      Ψ ((1 : Fin 3), 1) = (((2 : Fin 3), 0) : threeCurls.Dart) ∧
      Ψ ((0 : Fin 3), 0) = (((2 : Fin 3), 1) : threeCurls.Dart) ∧
      Ψ ((1 : Fin 3), 3) = (((2 : Fin 3), 2) : threeCurls.Dart) := by
  obtain rfl := eq_of_isOmega3At h isOmega3At_trefoilChanged
  decide

/-- The correspondence of the ends of the arcs is not the naming of the darts: with the darts
keeping their places the same data are not a move. -/
theorem not_isOmega3At_trefoilChanged_id :
    ¬ trefoilChanged.IsOmega3At threeCurls ((2 : Fin 3), 1) ((1 : Fin 3), 1) ((0 : Fin 3), 1)
      (finCongr rfl) (fun _ => 0) (fun u => (finCongr rfl u.1, u.2)) := by
  decide

/-- The corners of the triangle are named counterclockwise: with two of them exchanged there is
no move from `trefoilChanged` to `threeCurls`, whatever the naming. -/
theorem not_isOmega3At_trefoilChanged_clockwise (e : trefoilChanged.Crossing ≃ threeCurls.Crossing)
    (r : trefoilChanged.Crossing → ZMod 4) (Ψ : trefoilChanged.Dart → threeCurls.Dart) :
    ¬ trefoilChanged.IsOmega3At threeCurls ((1 : Fin 3), 1) ((2 : Fin 3), 1) ((0 : Fin 3), 1)
      e r Ψ := by
  rintro ⟨-, -, -, h1, -⟩
  revert h1
  decide

/-- The move does not add a component without crossings: `threeCurls` with a circle added is
not `trefoilChanged` after the move. -/
theorem not_isOmega3At_trefoilChanged_loops :
    ¬ trefoilChanged.IsOmega3At { threeCurls with loops := 1 } ((2 : Fin 3), 1) ((1 : Fin 3), 1)
      ((0 : Fin 3), 1) (finCongr rfl) (fun _ => 0) (fun u =>
        (finCongr rfl
            (trefoilChanged.trianglePerm ((2 : Fin 3), 1) ((1 : Fin 3), 1) ((0 : Fin 3), 1) u).1,
          (trefoilChanged.trianglePerm ((2 : Fin 3), 1) ((1 : Fin 3), 1) ((0 : Fin 3), 1)
            u).2)) := by
  decide

/-- More generally no code is a code after a move with a component without crossings added. -/
theorem not_isOmega3At_loops (D : PD) (x y z : D.Dart) (e : D.Crossing ≃ D.Crossing)
    (r : D.Crossing → ZMod 4) (Ψ : D.Dart → D.Dart) :
    ¬ D.IsOmega3At { D with loops := D.loops + 1 } x y z e r Ψ := fun h =>
  absurd h.2.2.2.2.2.2.2.2.2.2 (Nat.succ_ne_self _)

/-- The standard diagram of the trefoil has a face with three sides, with corners at the darts
`(0, 1)`, `(2, 1)`, `(1, 1)`, but each of its strands passes over the next: even the code with
this triangle flipped is not the trefoil after a move. -/
theorem not_isOmega3At_trefoilLeft_flipTriangle :
    ¬ trefoilLeft.IsOmega3At
      (trefoilLeft.flipTriangle ((0 : Fin 3), 1) ((2 : Fin 3), 1) ((1 : Fin 3), 1))
      ((0 : Fin 3), 1) ((2 : Fin 3), 1) ((1 : Fin 3), 1) (finCongr rfl) (fun _ => 0) (fun u =>
        (finCongr rfl
            (trefoilLeft.trianglePerm ((0 : Fin 3), 1) ((2 : Fin 3), 1) ((1 : Fin 3), 1) u).1,
          (trefoilLeft.trianglePerm ((0 : Fin 3), 1) ((2 : Fin 3), 1) ((1 : Fin 3), 1) u).2)) := by
  decide

/-- No move applies at the triangles of the standard diagram of the trefoil, and no move gives
this diagram. -/
theorem not_isOmega3At_trefoilLeft (D : PD) :
    (∀ x y z e r Ψ, ¬ trefoilLeft.IsOmega3At D x y z e r Ψ) ∧
      ∀ x y z e r Ψ, ¬ D.IsOmega3At trefoilLeft x y z e r Ψ :=
  ⟨fun _ _ _ _ _ _ h => (not_isOmega3_trefoil D).1 (Or.inl (flipsTriangle_of_isOmega3At h)),
    fun _ _ _ _ _ _ h => (not_isOmega3_trefoil D).2.1 (Or.inl (flipsTriangle_of_isOmega3At h))⟩

/-- The corners of the triangle lie at three crossings: in the circle with a curl on each side
the arcs leaving after the darts `(0, 1)`, `(1, 0)`, `(0, 3)` end at the next of these darts, and
their strands are not all over or all under, but two of the darts lie at one crossing, and no
code is the circle after a move at these darts, whatever the naming. -/
theorem not_isOmega3At_oppositeCurlsPos :
    (oppositeCurlsPos.edge (oppositeCurlsPos.rot ((0 : Fin 2), 1)) =
          (((1 : Fin 2), 0) : oppositeCurlsPos.Dart) ∧
        oppositeCurlsPos.edge (oppositeCurlsPos.rot ((1 : Fin 2), 0)) =
          (((0 : Fin 2), 3) : oppositeCurlsPos.Dart) ∧
        oppositeCurlsPos.edge (oppositeCurlsPos.rot ((0 : Fin 2), 3)) =
          (((0 : Fin 2), 1) : oppositeCurlsPos.Dart)) ∧
      ¬ (oppositeCurlsPos.isOver ((0 : Fin 2), 1) = oppositeCurlsPos.isOver ((1 : Fin 2), 0) ∧
        oppositeCurlsPos.isOver ((1 : Fin 2), 0) = oppositeCurlsPos.isOver ((0 : Fin 2), 3)) ∧
      ∀ (D' : PD) (e : oppositeCurlsPos.Crossing ≃ D'.Crossing)
        (r : oppositeCurlsPos.Crossing → ZMod 4) (Ψ : oppositeCurlsPos.Dart → D'.Dart),
        ¬ oppositeCurlsPos.IsOmega3At D' ((0 : Fin 2), 1) ((1 : Fin 2), 0) ((0 : Fin 2), 3) e r Ψ :=
  ⟨by decide, by decide, fun _ _ _ _ h => h.2.2.1 rfl⟩

/-! ### The names of the corners, of the crossings and of the darts -/

/-- The corners of the triangle may be named starting from any of them: the move at the triangle
with corners `y`, `z`, `x` is the move at the triangle with corners `x`, `y`, `z`. -/
theorem isOmega3At_rotate (h : D.IsOmega3At D' x y z e r Ψ) : D.IsOmega3At D' y z x e r Ψ := by
  obtain ⟨hxy, hyz, hxz, h1, h2, h3, hl, hover, hΨ, hedge, hloops⟩ := h
  refine ⟨hyz, hxz.symm, hxy.symm, h2, h3, h1, fun hc => hl ⟨(hc.1.trans hc.2).symm, hc.1⟩,
    hover, ?_, hedge, hloops⟩
  intro u
  rw [trianglePerm_rotate D hxy hyz hxz]
  exact hΨ u

/-- The code `D` with the crossing `k` renamed `e k` and its darts turned by `r k`: the same
diagram with other names. -/
def relabelled (D : PD) (e : Equiv.Perm D.Crossing) (r : D.Crossing → ZMod 4) : PD where
  numCrossings := D.numCrossings
  edge d :=
    (e (D.edge (e.symm d.1, d.2 - r (e.symm d.1))).1,
      (D.edge (e.symm d.1, d.2 - r (e.symm d.1))).2 +
        r (D.edge (e.symm d.1, d.2 - r (e.symm d.1))).1)
  edge_edge d := by simp [D.edge_edge]
  edge_ne d h := by
    apply D.edge_ne (e.symm d.1, d.2 - r (e.symm d.1))
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    have h1' : (D.edge (e.symm d.1, d.2 - r (e.symm d.1))).1 = e.symm d.1 := by
      have h3 := congrArg e.symm h1
      rwa [Equiv.symm_apply_apply] at h3
    refine Prod.ext h1' ?_
    rw [h1'] at h2
    exact eq_sub_of_add_eq h2
  isOver d := D.isOver (e.symm d.1, d.2 - r (e.symm d.1))
  isOver_rot c i := by
    have h := D.isOver_rot (e.symm c) (i - r (e.symm c))
    rwa [sub_add_eq_add_sub] at h
  loops := D.loops
  planar := ⟨⟨fun d => by simp [D.edge_edge], planar_of_relabel D.edge_edge _ e r
    (fun c i => by simp) ((isPlanarPairing_iff D.edge_edge).1 D.planar.out)⟩⟩

/-- A move exists at every triangle whose strands lie in three layers, and its result is
determined up to the names: the code with the triangle flipped, with any names for its crossings
and darts, is the code after the move with this naming, the ends of the arcs corresponding by the
exchange of passages followed by the renaming. -/
theorem isOmega3At_relabelled_flipTriangle (D : PD) {x y z : D.Dart} (hxy : x.1 ≠ y.1)
    (hyz : y.1 ≠ z.1) (hxz : x.1 ≠ z.1) (h1 : D.edge (D.rot x) = y) (h2 : D.edge (D.rot y) = z)
    (h3 : D.edge (D.rot z) = x) (hl : ¬ (D.isOver x = D.isOver y ∧ D.isOver y = D.isOver z))
    (e : Equiv.Perm D.Crossing) (r : D.Crossing → ZMod 4) :
    D.IsOmega3At (relabelled (D.flipTriangle x y z) e r) x y z e r fun u =>
      (e (D.trianglePerm x y z u).1,
        (D.trianglePerm x y z u).2 + r (D.trianglePerm x y z u).1) := by
  have hv : (D.flipTriangle x y z).IsIsoVia (relabelled (D.flipTriangle x y z) e r) e r := by
    refine ⟨rfl, fun c i => ?_, fun c i => ?_⟩
    · show (e ((D.flipTriangle x y z).edge (e.symm (e c), i + r c - r (e.symm (e c)))).1,
        ((D.flipTriangle x y z).edge (e.symm (e c), i + r c - r (e.symm (e c)))).2 +
          r ((D.flipTriangle x y z).edge (e.symm (e c), i + r c - r (e.symm (e c)))).1) = _
      rw [Equiv.symm_apply_apply, add_sub_cancel_right]
      rfl
    · show (D.flipTriangle x y z).isOver (e.symm (e c), i + r c - r (e.symm (e c))) = _
      rw [Equiv.symm_apply_apply, add_sub_cancel_right]
  exact isOmega3At_iff_isIsoVia.2 ⟨⟨hxy, hyz, hxz⟩, ⟨h1, h2, h3⟩, hl, hv, rfl⟩

/-- The standard diagram of the figure-eight knot with its first crossing changed: a diagram
with four crossings in which the face with corners at the darts `(0, 1)`, `(1, 3)`, `(3, 3)` has
three sides and strands in three layers, and the crossing `2` lies away from it. -/
def eightChanged : PD := figureEight.crossingChange (0 : Fin 4)

/-- The code `eightChanged` with the strand moved across that face, the crossing `k` renamed
`k + 1` and the darts of the crossings `0`, `1`, `2`, `3` turned by `1`, `2`, `3`, `0`. -/
def eightMoved : PD :=
  relabelled (eightChanged.flipTriangle ((0 : Fin 4), 1) ((1 : Fin 4), 3) ((3 : Fin 4), 3))
    (finRotate 4) ![1, 2, 3, 0]

/-- The crossing of `eightMoved` that the crossing `k` of `eightChanged` becomes: `k + 1`. -/
def eightNames : eightChanged.Crossing ≃ eightMoved.Crossing := finRotate 4

/-- The turns of the darts at the crossings `0`, `1`, `2`, `3` of `eightChanged`: `1`, `2`, `3`,
`0`. -/
def eightTurns : eightChanged.Crossing → ZMod 4 := ![1, 2, 3, 0]

/-- A move with four crossings and with names that change: `eightMoved` is `eightChanged` after
the move at the triangle with corners `(0, 1)`, `(1, 3)`, `(3, 3)`, the crossing `k` becoming the
crossing `k + 1` with its darts turned by `1`, `2`, `3`, `0`. -/
theorem isOmega3At_eightChanged :
    eightChanged.IsOmega3At eightMoved ((0 : Fin 4), 1) ((1 : Fin 4), 3) ((3 : Fin 4), 3)
      eightNames eightTurns (fun u =>
        (eightNames
            (eightChanged.trianglePerm ((0 : Fin 4), 1) ((1 : Fin 4), 3) ((3 : Fin 4), 3) u).1,
          (eightChanged.trianglePerm ((0 : Fin 4), 1) ((1 : Fin 4), 3) ((3 : Fin 4), 3) u).2 +
            eightTurns
              (eightChanged.trianglePerm ((0 : Fin 4), 1) ((1 : Fin 4), 3) ((3 : Fin 4), 3)
                u).1)) :=
  isOmega3At_relabelled_flipTriangle eightChanged (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (finRotate 4) ![1, 2, 3, 0]

/-- In this move the end `(2, 0)` of an arc at the crossing away from the triangle becomes the
dart `(3, 3)`: the crossing `2` becomes the crossing `3` and its darts are turned by `3`.  The
end `(0, 2)` of the side that ends at the corner `(1, 3)`, one place after the corner `(0, 1)`,
becomes the dart `(2, 3)`, which is the dart opposite to the corner `(1, 3)` with its new
name. -/
theorem apply_eightChanged (Ψ : eightChanged.Dart → eightMoved.Dart)
    (h : eightChanged.IsOmega3At eightMoved ((0 : Fin 4), 1) ((1 : Fin 4), 3) ((3 : Fin 4), 3)
      eightNames eightTurns Ψ) :
    Ψ ((2 : Fin 4), 0) = (((3 : Fin 4), 3) : eightMoved.Dart) ∧
      Ψ ((0 : Fin 4), 2) = (((2 : Fin 4), 3) : eightMoved.Dart) := by
  obtain rfl := eq_of_isOmega3At h isOmega3At_eightChanged
  decide

/-- The names matter: `eightMoved` is not `eightChanged` after the move at the same triangle
with the crossings keeping their names, nor with the darts keeping their places, whatever the
correspondence of the ends of the arcs. -/
theorem not_isOmega3At_eightChanged (Ψ : eightChanged.Dart → eightMoved.Dart) :
    ¬ eightChanged.IsOmega3At eightMoved ((0 : Fin 4), 1) ((1 : Fin 4), 3) ((3 : Fin 4), 3)
        (finCongr rfl) eightTurns Ψ ∧
      ¬ eightChanged.IsOmega3At eightMoved ((0 : Fin 4), 1) ((1 : Fin 4), 3) ((3 : Fin 4), 3)
        eightNames (fun _ => 0) Ψ := by
  constructor
  · rintro ⟨-, -, -, -, -, -, -, hover, -⟩
    revert hover
    decide
  · rintro ⟨-, -, -, -, -, -, -, hover, -⟩
    revert hover
    decide

end TriangleMove

end PD

end Diagram
