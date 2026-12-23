/-
Placing diagrams into the holes of a diagram, then smoothings and cobordisms into the holes of
these: the result is the same, up to a renaming of the closed curves, as placing the smoothings
and cobordisms into the holes of the substituted diagram.
-/
import Canon.Lemmas.BarNatan.PlanarMapCompClosed
import Canon.Lemmas.BarNatan.CompAssoc
import Canon.Lemmas.BarNatan.LoopIso
import Canon.Lemmas.BarNatan.PlanarSubst
import Canon.Lemmas.BarNatan.PlanarMapId
import Canon.Lemmas.BarNatan.PlanarCheckerboard
import Canon.Lemmas.BarNatan.PlanarCrossingless
import Canon.Lemmas.BarNatan.PlanarRelations

/-!
# Associativity of planar composition

Let `D` be an arc diagram and let `E i` be arc diagrams placed into its holes.  Placing smoothings
into the holes of the `E i` and the results into the holes of `D` gives the *nested* smoothing;
placing the same smoothings into the holes of the substituted diagram `D.subst E` gives the
*flat* smoothing.  Both have the same arcs, and their loops correspond: closed arcs and loops of
the pieces are matched, and closed curves are matched when they are the same curve among all the
marked points of `D`, of the `E i` and of the smoothings.  The same holds for cobordisms: the
surface obtained in two stages and the surface obtained from the substituted diagram have the
same components, weights and closed components, so the two cobordisms differ by the renaming of
the loops.

## Main definitions and results

* `BarNatan.ArcDiagram.nestedSmoothing`, `BarNatan.ArcDiagram.nestedMap`: smoothings and
  cobordisms placed in two stages.
* `BarNatan.ArcDiagram.nestCurve`: the curves among all marked points.
* `BarNatan.ArcDiagram.nestLoopEquiv`: the bijection between the loops of the nested and of the
  flat smoothing.
* `BarNatan.ArcDiagram.nestedSmoothing_pair`: the two smoothings have the same arcs.
* `BarNatan.ArcDiagram.nestGlue_iff_mapGlue`: the surface obtained in two stages and the surface
  obtained from the substituted diagram have the same components.
* `BarNatan.ArcDiagram.exists_subst_map_iso_of`: planar composition is associative on
  cobordisms, up to isomorphisms natural in the cobordisms.
* `BarNatan.ArcDiagram.exists_subst_map_iso`: the same for planar arc diagrams.
-/

namespace BarNatan

section CurveEnd

variable {Z X : Type*} {a b : Z → Z}

open Classical in
/-- Where the curve through a point ends, for a system of curves whose free ends are listed by
`inc`: at a chosen free end, or nowhere when the curve is closed. -/
noncomputable def curveEnd (ha : Function.Involutive a) (hb : Function.Involutive b) (inc : X → Z)
    (hinc : ∀ z, b z = z → ∃ x, inc x = z) (z : Z) : X ⊕ ClosedCurve ha hb :=
  if h : ∃ x, (curveSetoid ha hb).r z (inc x) then Sum.inl h.choose
  else Sum.inr ⟨Quotient.mk _ z, fun z' hz' hfix => h (by
    obtain ⟨x, hx⟩ := hinc z' hfix
    exact ⟨x, hx ▸ (curveSetoid ha hb).symm (Quotient.exact hz')⟩)⟩

variable (ha : Function.Involutive a) (hb : Function.Involutive b) (inc : X → Z)
  (hinc : ∀ z, b z = z → ∃ x, inc x = z)

/-- A point lies on the curve of the free end chosen for it. -/
theorem curveSetoid_of_curveEnd_eq_inl {z : Z} {x : X}
    (h : curveEnd ha hb inc hinc z = Sum.inl x) : (curveSetoid ha hb).r z (inc x) := by
  unfold curveEnd at h
  by_cases h' : ∃ x, (curveSetoid ha hb).r z (inc x)
  · rw [dif_pos h'] at h
    obtain rfl := Sum.inl_injective h
    exact h'.choose_spec
  · rw [dif_neg h'] at h
    exact absurd h Sum.inr_ne_inl

/-- A point on a curve with a free end is given a free end. -/
theorem exists_curveEnd_eq_inl {z : Z} {x : X} (h : (curveSetoid ha hb).r z (inc x)) :
    ∃ x', curveEnd ha hb inc hinc z = Sum.inl x' := by
  unfold curveEnd
  rw [dif_pos ⟨x, h⟩]
  exact ⟨_, rfl⟩

/-- A point is given a closed curve exactly when it lies on it. -/
theorem curveEnd_eq_inr_iff (hfix : ∀ x, b (inc x) = inc x) {z : Z} {γ : ClosedCurve ha hb} :
    curveEnd ha hb inc hinc z = Sum.inr γ ↔ Quotient.mk _ z = γ.1 := by
  constructor
  · intro h
    unfold curveEnd at h
    by_cases h' : ∃ x, (curveSetoid ha hb).r z (inc x)
    · rw [dif_pos h'] at h
      exact absurd h Sum.inl_ne_inr
    · rw [dif_neg h'] at h
      exact congrArg Subtype.val (Sum.inr_injective h)
  · intro h
    unfold curveEnd
    have h' : ¬ ∃ x, (curveSetoid ha hb).r z (inc x) := by
      rintro ⟨x, hx⟩
      exact γ.2 (inc x) (by rw [← h]; exact (Quotient.sound hx).symm) (hfix x)
    rw [dif_neg h']
    exact congrArg Sum.inr (Subtype.ext h)

variable [Fintype Z] [DecidableEq Z]

/-- Two free ends on one curve are equal or are the two ends of the curve. -/
theorem eq_or_eq_of_curveSetoid_inc (hinj : Function.Injective inc)
    (hfix : ∀ x, b (inc x) = inc x) (p : X → X) (hp : ∀ x, inc (p x) = through a b (inc x))
    {x y : X} (h : (curveSetoid ha hb).r (inc x) (inc y)) : y = x ∨ y = p x := by
  rcases eq_or_eq_through_of_curveSetoid ha hb (hfix x) (hfix y) h with h1 | h1
  · exact Or.inl (hinj h1)
  · exact Or.inr (hinj (h1.trans (hp x).symm))

/-- Points on one curve are given the same closed curve, or the same free end, or the two ends
of their curve. -/
theorem curveEnd_congr (hinj : Function.Injective inc) (hfix : ∀ x, b (inc x) = inc x) (p : X → X)
    (hp : ∀ x, inc (p x) = through a b (inc x)) {z z' : Z} (h : (curveSetoid ha hb).r z z') :
    curveEnd ha hb inc hinc z' = curveEnd ha hb inc hinc z ∨
      ∃ x, curveEnd ha hb inc hinc z = Sum.inl x ∧ curveEnd ha hb inc hinc z' = Sum.inl (p x) := by
  rcases hz : curveEnd ha hb inc hinc z with x | γ
  · have h1 := curveSetoid_of_curveEnd_eq_inl ha hb inc hinc hz
    obtain ⟨x', hx'⟩ := exists_curveEnd_eq_inl ha hb inc hinc
      ((curveSetoid ha hb).trans ((curveSetoid ha hb).symm h) h1)
    have h2 := curveSetoid_of_curveEnd_eq_inl ha hb inc hinc hx'
    have h3 : (curveSetoid ha hb).r (inc x) (inc x') :=
      (curveSetoid ha hb).trans ((curveSetoid ha hb).symm h1) ((curveSetoid ha hb).trans h h2)
    rcases eq_or_eq_of_curveSetoid_inc ha hb inc hinj hfix p hp h3 with rfl | rfl
    · exact Or.inl hx'
    · exact Or.inr ⟨x, rfl, hx'⟩
  · left
    rw [curveEnd_eq_inr_iff ha hb inc hinc hfix] at hz ⊢
    rw [← hz]
    exact (Quotient.sound h).symm

/-- A free end is given itself or the other end of its curve. -/
theorem curveEnd_inc (hinj : Function.Injective inc) (hfix : ∀ x, b (inc x) = inc x) (p : X → X)
    (hp : ∀ x, inc (p x) = through a b (inc x)) (x : X) :
    curveEnd ha hb inc hinc (inc x) = Sum.inl x ∨
      curveEnd ha hb inc hinc (inc x) = Sum.inl (p x) := by
  obtain ⟨x', hx'⟩ := exists_curveEnd_eq_inl ha hb inc hinc (z := inc x) (x := x)
    ((curveSetoid ha hb).refl _)
  have h2 := curveSetoid_of_curveEnd_eq_inl ha hb inc hinc hx'
  rcases eq_or_eq_of_curveSetoid_inc ha hb inc hinj hfix p hp h2 with rfl | rfl
  · exact Or.inl hx'
  · exact Or.inr hx'

end CurveEnd

namespace ArcDiagram

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- Two marked points, of an arc diagram or of the outer circles of the smoothings placed into its
holes, lie on one curve of the resulting smoothing. -/
abbrev smoothingCurve (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) :
    Setoid (SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :=
  curveSetoid (substArc_involutive D fun i => (O i).toArcDiagram) substSeam_involutive

/-- Where the curve through a marked point of an arc diagram, or of the outer circle of a
smoothing placed into one of its holes, ends: at a chosen marked point of the outer circle, or
nowhere when the curve is closed. -/
noncomputable def smoothingEndOf (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i))
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    Fin k ⊕ D.SubstLoop fun i => (O i).toArcDiagram :=
  curveEnd (substArc_involutive D fun i => (O i).toArcDiagram) substSeam_involutive
    (fun q => Sum.inl (Sum.inl q))
    (fun _ h => (exists_eq_inl_inl_of_substSeam_eq h).imp fun _ hq => hq.symm) z

omit [Fintype ι] [DecidableEq ι] in
/-- A marked point lies on the curve of the end chosen for it. -/
theorem smoothingCurve_of_smoothingEndOf_eq_inl (D : ArcDiagram ι ks k)
    (O : ∀ i, Smoothing (ks i)) {z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)}
    {q : Fin k} (h : D.smoothingEndOf O z = Sum.inl q) :
    (D.smoothingCurve O).r z (Sum.inl (Sum.inl q)) :=
  curveSetoid_of_curveEnd_eq_inl _ _ (fun q => Sum.inl (Sum.inl q)) _ h

omit [Fintype ι] [DecidableEq ι] in
/-- A marked point is given a closed curve exactly when it lies on it. -/
theorem smoothingEndOf_eq_inr_iff (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i))
    {z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)}
    {γ : D.SubstLoop fun i => (O i).toArcDiagram} :
    D.smoothingEndOf O z = Sum.inr γ ↔ Quotient.mk _ z = γ.1 :=
  curveEnd_eq_inr_iff _ _ (fun q => Sum.inl (Sum.inl q)) _ fun _ => rfl

/-- Marked points on one curve are given the same closed curve, the same end, or the two ends of
their curve. -/
theorem smoothingEndOf_congr (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i))
    {z z' : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : (D.smoothingCurve O).r z z') :
    D.smoothingEndOf O z' = D.smoothingEndOf O z ∨
      ∃ q, D.smoothingEndOf O z = Sum.inl q ∧
        D.smoothingEndOf O z' = Sum.inl (D.smoothingPair O q) :=
  curveEnd_congr _ _ (fun q => Sum.inl (Sum.inl q)) _
    (fun _ _ h => Sum.inl_injective (Sum.inl_injective h)) (fun _ => rfl)
    (D.smoothingPair O) (fun q => (D.through_inl_inl O q).symm) h

/-- A marked point of the outer circle is given itself or the other end of its curve. -/
theorem smoothingEndOf_inl_inl (D : ArcDiagram ι ks k) (O : ∀ i, Smoothing (ks i)) (q : Fin k) :
    D.smoothingEndOf O (Sum.inl (Sum.inl q)) = Sum.inl q ∨
      D.smoothingEndOf O (Sum.inl (Sum.inl q)) = Sum.inl (D.smoothingPair O q) :=
  curveEnd_inc _ _ (fun q => Sum.inl (Sum.inl q)) _
    (fun _ _ h => Sum.inl_injective (Sum.inl_injective h)) (fun _ => rfl)
    (D.smoothingPair O) (fun q => (D.through_inl_inl O q).symm) q

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- Different marked points of a substituted diagram are different marked points of its
pieces. -/
theorem substIncl_injective :
    Function.Injective (substIncl (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls)) := by
  intro x y h
  have h1 := congrArg (substProj x) h
  rwa [substProj_substIncl, substProj_substIncl] at h1

/-- Where the curve through a marked point, made of arcs of a diagram and of the diagrams placed
into its holes, ends: at a chosen marked point of the substituted diagram, or nowhere when the
curve is closed. -/
noncomputable def substEndOf (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (z : SubstEnd ι ks k κ ls) : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k ⊕ SubstLoop D E :=
  curveEnd (substArc_involutive D E) substSeam_involutive substIncl
    (fun _ h => exists_substIncl_eq h) z

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- A marked point lies on the curve of the end chosen for it. -/
theorem curveSetoid_of_substEndOf_eq_inl (D : ArcDiagram ι ks k)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) {z : SubstEnd ι ks k κ ls}
    {x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k} (h : substEndOf D E z = Sum.inl x) :
    (curveSetoid (substArc_involutive D E) substSeam_involutive).r z (substIncl x) :=
  curveSetoid_of_curveEnd_eq_inl _ _ _ _ h

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- A marked point is given a closed curve exactly when it lies on it. -/
theorem substEndOf_eq_inr_iff (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    {z : SubstEnd ι ks k κ ls} {γ : SubstLoop D E} :
    substEndOf D E z = Sum.inr γ ↔ Quotient.mk _ z = γ.1 :=
  curveEnd_eq_inr_iff _ _ _ _ substSeam_substIncl

/-- Marked points on one curve are given the same closed curve, the same end, or the two ends of
their curve. -/
theorem substEndOf_congr (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    {z z' : SubstEnd ι ks k κ ls}
    (h : (curveSetoid (substArc_involutive D E) substSeam_involutive).r z z') :
    substEndOf D E z' = substEndOf D E z ∨
      ∃ x, substEndOf D E z = Sum.inl x ∧ substEndOf D E z' = Sum.inl ((D.subst E).pair x) :=
  curveEnd_congr _ _ _ _ substIncl_injective substSeam_substIncl (D.subst E).pair
    (substIncl_subst_pair D E) h

/-- A marked point of the substituted diagram is given itself or the other end of its arc. -/
theorem substEndOf_substIncl (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) :
    substEndOf D E (substIncl x) = Sum.inl x ∨
      substEndOf D E (substIncl x) = Sum.inl ((D.subst E).pair x) :=
  curveEnd_inc _ _ _ _ substIncl_injective substSeam_substIncl (D.subst E).pair
    (substIncl_subst_pair D E) x

/-- The smoothing obtained by placing smoothings into the holes of the diagrams `E i` and the
results into the holes of `D`. -/
def nestedSmoothing (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) : Smoothing k :=
  D.smoothing fun i => (E i).smoothing fun j => O ⟨i, j⟩

/-- The cobordism obtained by placing cobordisms into the holes of the diagrams `E i` and the
results into the holes of `D`. -/
def nestedMap (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    {O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)} (C : ∀ x, Cobordism (O x) (O' x)) :
    Cobordism (D.nestedSmoothing E O) (D.nestedSmoothing E O') :=
  D.map fun i => (E i).map fun j => C ⟨i, j⟩

/-- The marked points of a diagram and of the diagrams placed into its holes, together with the
boundary points of the smoothings placed into the holes of these. -/
abbrev NestEnd (ι : Type) (ks : ι → ℕ) (k : ℕ) (κ : ι → Type) (ls : ∀ i, κ i → ℕ) : Type :=
  SubstEnd ι ks k κ ls ⊕ Σ x : Σ i, κ i, Fin (ls x.1 x.2)

/-- The arcs of a diagram, of the diagrams placed into its holes and of the smoothings placed
into the holes of these. -/
def nestArc (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) : NestEnd ι ks k κ ls → NestEnd ι ks k κ ls :=
  Sum.map (substArc D E) (Sigma.map id fun x => (O x).pair)

/-- The seam between a diagram and the diagrams placed into its holes, on all marked points. -/
def nestSeam : NestEnd ι ks k κ ls → NestEnd ι ks k κ ls :=
  Sum.map substSeam id

/-- The seam between the diagrams placed into the holes and the smoothings placed into the holes
of these: the `p`-th marked point of a hole is identified with the `p`-th boundary point of the
smoothing placed there. -/
def nestInnerSeam : NestEnd ι ks k κ ls → NestEnd ι ks k κ ls
  | Sum.inl (Sum.inl x) => Sum.inl (Sum.inl x)
  | Sum.inl (Sum.inr ⟨i, Sum.inl p⟩) => Sum.inl (Sum.inr ⟨i, Sum.inl p⟩)
  | Sum.inl (Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩) => Sum.inr ⟨⟨i, j⟩, p⟩
  | Sum.inr ⟨⟨i, j⟩, p⟩ => Sum.inl (Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩)

/-- Two marked points are adjacent when they are the ends of an arc or are identified along one of
the two seams. -/
def nestAdj (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) (w w' : NestEnd ι ks k κ ls) : Prop :=
  w' = nestArc D E O w ∨ w' = nestSeam w ∨ w' = nestInnerSeam w

/-- Two marked points are related when they lie on one curve made of the arcs of the diagram, of
the diagrams placed into its holes and of the smoothings placed into the holes of these. -/
def nestCurve (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) : Setoid (NestEnd ι ks k κ ls) :=
  Relation.EqvGen.setoid (nestAdj D E O)

/-- A marked point of the substituted diagram or of the outer circle of a smoothing placed into
one of its holes, among all marked points. -/
def flatIncl : SubstEnd (Σ i, κ i) (fun x => ls x.1 x.2) k (fun _ => Fin 0) (fun _ i => i.elim0) →
    NestEnd ι ks k κ ls
  | Sum.inl x => Sum.inl (substIncl x)
  | Sum.inr ⟨x, Sum.inl p⟩ => Sum.inr ⟨x, p⟩
  | Sum.inr ⟨_, Sum.inr y⟩ => y.1.elim0

/-- A marked point of the diagram placed into the hole `i` or of the outer circle of a smoothing
placed into one of its holes, among all marked points. -/
def innerIncl (i : ι) : SubstEnd (κ i) (ls i) (ks i) (fun _ => Fin 0) (fun _ j => j.elim0) →
    NestEnd ι ks k κ ls
  | Sum.inl x => Sum.inl (Sum.inr ⟨i, x⟩)
  | Sum.inr ⟨j, Sum.inl p⟩ => Sum.inr ⟨⟨i, j⟩, p⟩
  | Sum.inr ⟨_, Sum.inr y⟩ => y.1.elim0

/-- A marked point of a diagram or of the outer circle of a smoothing placed into one of its
holes, among all marked points, when that smoothing is made of a diagram and of smoothings. -/
def outerIncl : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0) → NestEnd ι ks k κ ls
  | Sum.inl x => Sum.inl (Sum.inl x)
  | Sum.inr ⟨i, Sum.inl p⟩ => Sum.inl (Sum.inr ⟨i, Sum.inl p⟩)
  | Sum.inr ⟨_, Sum.inr y⟩ => y.1.elim0

section Push

variable (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
  (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2))

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- The two ends of an arc lie on one curve. -/
theorem nestCurve_nestArc (w : NestEnd ι ks k κ ls) :
    (nestCurve D E O).r w (nestArc D E O w) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- Points identified along the outer seam lie on one curve. -/
theorem nestCurve_nestSeam (w : NestEnd ι ks k κ ls) : (nestCurve D E O).r w (nestSeam w) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] in
/-- Points identified along the inner seam lie on one curve. -/
theorem nestCurve_nestInnerSeam (w : NestEnd ι ks k κ ls) :
    (nestCurve D E O).r w (nestInnerSeam w) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))

omit [DecidableEq ι] [∀ i, DecidableEq (κ i)] in
/-- Marked points on one curve made of arcs of `D` and of the `E i` lie on one curve. -/
theorem nestCurve_inl_of_curveSetoid {z z' : SubstEnd ι ks k κ ls}
    (h : (curveSetoid (substArc_involutive D E) substSeam_involutive).r z z') :
    (nestCurve D E O).r (Sum.inl z) (Sum.inl z') :=
  Quotient.exact (curveSetoid_eq_of_forall (substArc_involutive D E) substSeam_involutive
    (fun z => Quotient.mk (nestCurve D E O) (Sum.inl z))
    (fun z => (Quotient.sound (nestCurve_nestArc D E O (Sum.inl z))).symm)
    (fun z => (Quotient.sound (nestCurve_nestSeam D E O (Sum.inl z))).symm) h)

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (κ i)] in
/-- Marked points on one curve of the smoothing placed into the hole `i` lie on one curve. -/
theorem nestCurve_innerIncl_of_curve (i : ι)
    {z z' : SubstEnd (κ i) (ls i) (ks i) (fun _ => Fin 0) (fun _ j => j.elim0)}
    (h : ((E i).smoothingCurve fun j => O ⟨i, j⟩).r z z') :
    (nestCurve D E O).r (innerIncl i z) (innerIncl i z') := by
  refine Quotient.exact (curveSetoid_eq_of_forall _ _
    (fun z => Quotient.mk (nestCurve D E O) (innerIncl i z)) (fun z => ?_) (fun z => ?_) h)
  · rcases z with x | ⟨j, p | y⟩
    · exact (Quotient.sound (nestCurve_nestArc D E O (Sum.inl (Sum.inr ⟨i, x⟩)))).symm
    · exact (Quotient.sound (nestCurve_nestArc D E O (Sum.inr ⟨⟨i, j⟩, p⟩))).symm
    · exact y.1.elim0
  · rcases z with (q | ⟨j, p⟩) | ⟨j, p | y⟩
    · rfl
    · exact (Quotient.sound (nestCurve_nestInnerSeam D E O
        (Sum.inl (Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩)))).symm
    · exact (Quotient.sound (nestCurve_nestInnerSeam D E O (Sum.inr ⟨⟨i, j⟩, p⟩))).symm
    · exact y.1.elim0

/-- Marked points on one curve of the smoothing obtained from the substituted diagram lie on one
curve. -/
theorem nestCurve_flatIncl_of_curve
    {z z' : SubstEnd (Σ i, κ i) (fun x => ls x.1 x.2) k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : ((D.subst E).smoothingCurve O).r z z') :
    (nestCurve D E O).r (flatIncl z) (flatIncl z') := by
  refine Quotient.exact (curveSetoid_eq_of_forall _ _
    (fun z => Quotient.mk (nestCurve D E O) (flatIncl z)) (fun z => ?_) (fun z => ?_) h)
  · rcases z with x | ⟨x, p | y⟩
    · refine (Quotient.sound ?_).symm
      change (nestCurve D E O).r (Sum.inl (substIncl x)) (Sum.inl (substIncl ((D.subst E).pair x)))
      rw [substIncl_subst_pair]
      exact nestCurve_inl_of_curveSetoid D E O (curveSetoid_through _ _ (substSeam_substIncl x))
    · exact (Quotient.sound (nestCurve_nestArc D E O (Sum.inr ⟨x, p⟩))).symm
    · exact y.1.elim0
  · rcases z with (q | ⟨⟨i, j⟩, p⟩) | ⟨⟨i, j⟩, p | y⟩
    · rfl
    · exact (Quotient.sound (nestCurve_nestInnerSeam D E O
        (Sum.inl (Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩)))).symm
    · exact (Quotient.sound (nestCurve_nestInnerSeam D E O (Sum.inr ⟨⟨i, j⟩, p⟩))).symm
    · exact y.1.elim0

omit [DecidableEq ι] in
/-- Marked points on one curve of the smoothing obtained by placing into the holes of `D` the
smoothings made of the `E i` lie on one curve. -/
theorem nestCurve_outerIncl_of_curve
    (hE : ∀ i P q, ((E i).smoothing P).pair q = (E i).smoothingPair P q)
    {z z' : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : (D.smoothingCurve fun i => (E i).smoothing fun j => O ⟨i, j⟩).r z z') :
    (nestCurve D E O).r (outerIncl z) (outerIncl z') := by
  refine Quotient.exact (curveSetoid_eq_of_forall _ _
    (fun z => Quotient.mk (nestCurve D E O) (outerIncl z)) (fun z => ?_) (fun z => ?_) h)
  · rcases z with x | ⟨i, p | y⟩
    · exact (Quotient.sound (nestCurve_nestArc D E O (Sum.inl (Sum.inl x)))).symm
    · refine (Quotient.sound ?_).symm
      change (nestCurve D E O).r (Sum.inl (Sum.inr ⟨i, Sum.inl p⟩))
        (Sum.inl (Sum.inr ⟨i, Sum.inl (((E i).smoothing fun j => O ⟨i, j⟩).pair p)⟩))
      rw [hE]
      exact nestCurve_innerIncl_of_curve D E O i
        ((E i).curveSetoid_smoothingPair (fun j => O ⟨i, j⟩) p)
    · exact y.1.elim0
  · rcases z with (q | ⟨i, p⟩) | ⟨i, p | y⟩
    · rfl
    · exact (Quotient.sound (nestCurve_nestSeam D E O (Sum.inl (Sum.inl (Sum.inr ⟨i, p⟩))))).symm
    · exact (Quotient.sound (nestCurve_nestSeam D E O (Sum.inl (Sum.inr ⟨i, Sum.inl p⟩)))).symm
    · exact y.1.elim0

end Push

section Class

variable (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
  (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2))

/-- The curve of the smoothing obtained from the substituted diagram, or the closed curve made of
arcs of `D` and of the `E i`, on which a marked point lies. -/
noncomputable def flatClass : NestEnd ι ks k κ ls →
    Quotient ((D.subst E).smoothingCurve O) ⊕ SubstLoop D E
  | Sum.inl z => Sum.map (fun x => Quotient.mk _ (Sum.inl x)) id (substEndOf D E z)
  | Sum.inr ⟨x, p⟩ => Sum.inl (Quotient.mk _ (Sum.inr ⟨x, Sum.inl p⟩))

/-- Marked points on one curve made of arcs of `D` and of the `E i` have the same class. -/
theorem flatClass_inl_congr {z z' : SubstEnd ι ks k κ ls}
    (h : (curveSetoid (substArc_involutive D E) substSeam_involutive).r z z') :
    flatClass D E O (Sum.inl z') = flatClass D E O (Sum.inl z) := by
  rcases substEndOf_congr D E h with h1 | ⟨x, h1, h2⟩
  · exact congrArg (Sum.map _ _) h1
  · change Sum.map _ _ (substEndOf D E z') = Sum.map _ _ (substEndOf D E z)
    rw [h1, h2]
    exact congrArg Sum.inl (Quotient.sound ((curveSetoid _ _).symm
      (curveSetoid_apply_a _ _ (Sum.inl x))))

/-- The class of a marked point of the substituted diagram. -/
theorem flatClass_inl_substIncl (x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) :
    flatClass D E O (Sum.inl (substIncl x)) = Sum.inl (Quotient.mk _ (Sum.inl x)) := by
  rcases substEndOf_substIncl D E x with h1 | h1
  · change Sum.map _ _ (substEndOf D E (substIncl x)) = _
    rw [h1]
    rfl
  · change Sum.map _ _ (substEndOf D E (substIncl x)) = _
    rw [h1]
    exact congrArg Sum.inl (Quotient.sound ((curveSetoid _ _).symm
      (curveSetoid_apply_a _ _ (Sum.inl x))))

/-- The class of a marked point of the smoothing obtained from the substituted diagram. -/
theorem flatClass_flatIncl
    (z : SubstEnd (Σ i, κ i) (fun x => ls x.1 x.2) k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    flatClass D E O (flatIncl z) = Sum.inl (Quotient.mk _ z) := by
  rcases z with x | ⟨x, p | y⟩
  · exact flatClass_inl_substIncl D E O x
  · rfl
  · exact y.1.elim0

/-- The class of a marked point on a closed curve made of arcs of `D` and of the `E i`. -/
theorem flatClass_inl_of_mk_eq {z : SubstEnd ι ks k κ ls} {γ : SubstLoop D E}
    (h : Quotient.mk _ z = γ.1) : flatClass D E O (Sum.inl z) = Sum.inr γ := by
  change Sum.map _ _ (substEndOf D E z) = _
  rw [(substEndOf_eq_inr_iff D E).2 h]
  rfl

/-- Adjacent marked points have the same class. -/
theorem flatClass_eq_of_nestAdj {w w' : NestEnd ι ks k κ ls} (h : nestAdj D E O w w') :
    flatClass D E O w = flatClass D E O w' := by
  rcases h with rfl | rfl | rfl
  · rcases w with z | ⟨x, p⟩
    · exact (flatClass_inl_congr D E O (curveSetoid_apply_a _ _ z)).symm
    · exact congrArg Sum.inl (Quotient.sound (curveSetoid_apply_a
        (substArc_involutive (D.subst E) fun x => (O x).toArcDiagram) substSeam_involutive
        (Sum.inr ⟨x, Sum.inl p⟩)))
  · rcases w with z | ⟨x, p⟩
    · exact (flatClass_inl_congr D E O (curveSetoid_apply_b _ _ z)).symm
    · rfl
  · rcases w with ((q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩) | ⟨⟨i, j⟩, p⟩
    · rfl
    · rfl
    · rfl
    · refine (flatClass_inl_substIncl D E O (Sum.inr ⟨⟨i, j⟩, p⟩)).trans ?_
      exact congrArg Sum.inl (Quotient.sound (curveSetoid_apply_b
        (substArc_involutive (D.subst E) fun x => (O x).toArcDiagram) substSeam_involutive
        (Sum.inl (Sum.inr ⟨⟨i, j⟩, p⟩))))
    · refine Eq.trans ?_ (flatClass_inl_substIncl D E O (Sum.inr ⟨⟨i, j⟩, p⟩)).symm
      exact congrArg Sum.inl (Quotient.sound (curveSetoid_apply_b
        (substArc_involutive (D.subst E) fun x => (O x).toArcDiagram) substSeam_involutive
        (Sum.inr ⟨⟨i, j⟩, Sum.inl p⟩)))

/-- Marked points on one curve have the same class. -/
theorem flatClass_eq_of_nestCurve {w w' : NestEnd ι ks k κ ls} (h : (nestCurve D E O).r w w') :
    flatClass D E O w = flatClass D E O w' :=
  Relation.EqvGen.eq_of_forall_eq (flatClass D E O)
    (fun _ _ h => flatClass_eq_of_nestAdj D E O h) h

/-- A marked point lies on the curve of the points of its class. -/
theorem nestCurve_flatIncl_of_flatClass {w : NestEnd ι ks k κ ls}
    {z : SubstEnd (Σ i, κ i) (fun x => ls x.1 x.2) k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : flatClass D E O w = Sum.inl (Quotient.mk _ z)) :
    (nestCurve D E O).r w (flatIncl z) := by
  rcases w with z₀ | ⟨x, p⟩
  · rcases hz : substEndOf D E z₀ with x | γ
    · have h1 : flatClass D E O (Sum.inl z₀) = Sum.inl (Quotient.mk _ (Sum.inl x)) := by
        change Sum.map _ _ (substEndOf D E z₀) = _
        rw [hz]
        rfl
      rw [h1] at h
      exact (nestCurve D E O).trans
        (nestCurve_inl_of_curveSetoid D E O (curveSetoid_of_substEndOf_eq_inl D E hz))
        (nestCurve_flatIncl_of_curve D E O (z := Sum.inl x) (Quotient.exact (Sum.inl_injective h)))
    · have h1 : flatClass D E O (Sum.inl z₀) = Sum.inr γ := by
        change Sum.map _ _ (substEndOf D E z₀) = _
        rw [hz]
        rfl
      rw [h1] at h
      exact absurd h Sum.inr_ne_inl
  · exact nestCurve_flatIncl_of_curve D E O (z := Sum.inr ⟨x, Sum.inl p⟩)
      (Quotient.exact (Sum.inl_injective h))

/-- A marked point whose class is a closed curve made of arcs of `D` and of the `E i` lies on
that curve. -/
theorem nestCurve_inl_of_flatClass {w : NestEnd ι ks k κ ls} {γ : SubstLoop D E}
    {z : SubstEnd ι ks k κ ls} (h : flatClass D E O w = Sum.inr γ) (hz : Quotient.mk _ z = γ.1) :
    (nestCurve D E O).r w (Sum.inl z) := by
  rcases w with z₀ | ⟨x, p⟩
  · rcases hz₀ : substEndOf D E z₀ with x | γ'
    · have h1 : flatClass D E O (Sum.inl z₀) = Sum.inl (Quotient.mk _ (Sum.inl x)) := by
        change Sum.map _ _ (substEndOf D E z₀) = _
        rw [hz₀]
        rfl
      rw [h1] at h
      exact absurd h Sum.inl_ne_inr
    · have h1 : flatClass D E O (Sum.inl z₀) = Sum.inr γ' := by
        change Sum.map _ _ (substEndOf D E z₀) = _
        rw [hz₀]
        rfl
      rw [h1] at h
      obtain rfl := Sum.inr_injective h
      exact nestCurve_inl_of_curveSetoid D E O
        (Quotient.exact (((substEndOf_eq_inr_iff D E).1 hz₀).trans hz.symm))
  · exact absurd h Sum.inl_ne_inr

end Class

section NestClass

variable (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
  (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2))

/-- The class of a marked point of the smoothing placed into the hole `i` of `D`: the curve of
the nested smoothing on which the chosen end of its curve lies, or its curve when it is closed. -/
noncomputable def innerClass (i : ι)
    (z : SubstEnd (κ i) (ls i) (ks i) (fun _ => Fin 0) (fun _ j => j.elim0)) :
    Quotient (D.smoothingCurve fun i => (E i).smoothing fun j => O ⟨i, j⟩) ⊕
      Σ i, (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram :=
  Sum.map (fun q => Quotient.mk _ (Sum.inr ⟨i, Sum.inl q⟩)) (fun γ => ⟨i, γ⟩)
    ((E i).smoothingEndOf (fun j => O ⟨i, j⟩) z)

/-- The curve of the nested smoothing, or the closed curve of one of the smoothings placed into
the holes of `D`, on which a marked point lies. -/
noncomputable def nestClass : NestEnd ι ks k κ ls →
    Quotient (D.smoothingCurve fun i => (E i).smoothing fun j => O ⟨i, j⟩) ⊕
      Σ i, (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram
  | Sum.inl (Sum.inl x) => Sum.inl (Quotient.mk _ (Sum.inl x))
  | Sum.inl (Sum.inr ⟨i, x⟩) => innerClass D E O i (Sum.inl x)
  | Sum.inr ⟨⟨i, j⟩, p⟩ => innerClass D E O i (Sum.inr ⟨j, Sum.inl p⟩)

omit [Fintype ι] [DecidableEq ι] in
/-- The class of a marked point of the smoothing placed into the hole `i`. -/
theorem nestClass_innerIncl (i : ι)
    (z : SubstEnd (κ i) (ls i) (ks i) (fun _ => Fin 0) (fun _ j => j.elim0)) :
    nestClass D E O (innerIncl i z) = innerClass D E O i z := by
  rcases z with x | ⟨j, p | y⟩
  · rfl
  · rfl
  · exact y.1.elim0

variable (hE : ∀ i P q, ((E i).smoothing P).pair q = (E i).smoothingPair P q)

omit [Fintype ι] [DecidableEq ι] in
include hE in
/-- Marked points on one curve of the smoothing placed into a hole have the same class. -/
theorem innerClass_congr (i : ι)
    {z z' : SubstEnd (κ i) (ls i) (ks i) (fun _ => Fin 0) (fun _ j => j.elim0)}
    (h : ((E i).smoothingCurve fun j => O ⟨i, j⟩).r z z') :
    innerClass D E O i z' = innerClass D E O i z := by
  rcases (E i).smoothingEndOf_congr (fun j => O ⟨i, j⟩) h with h1 | ⟨q, h1, h2⟩
  · exact congrArg (Sum.map _ _) h1
  · unfold innerClass
    rw [h1, h2, ← hE]
    exact congrArg Sum.inl (Quotient.sound ((curveSetoid _ _).symm (curveSetoid_apply_a
      (substArc_involutive D fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram)
      substSeam_involutive (Sum.inr ⟨i, Sum.inl q⟩))))

omit [Fintype ι] [DecidableEq ι] in
include hE in
/-- The class of a marked point of the outer circle of the smoothing placed into a hole. -/
theorem innerClass_inl_inl (i : ι) (q : Fin (ks i)) :
    innerClass D E O i (Sum.inl (Sum.inl q)) =
      Sum.inl (Quotient.mk _ (Sum.inr ⟨i, Sum.inl q⟩)) := by
  rcases (E i).smoothingEndOf_inl_inl (fun j => O ⟨i, j⟩) q with h1 | h1
  · unfold innerClass
    rw [h1]
    rfl
  · unfold innerClass
    rw [h1, ← hE]
    exact congrArg Sum.inl (Quotient.sound ((curveSetoid _ _).symm (curveSetoid_apply_a
      (substArc_involutive D fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram)
      substSeam_involutive (Sum.inr ⟨i, Sum.inl q⟩))))

omit [Fintype ι] [DecidableEq ι] in
include hE in
/-- The class of a marked point of the nested smoothing. -/
theorem nestClass_outerIncl (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    nestClass D E O (outerIncl z) = Sum.inl (Quotient.mk _ z) := by
  rcases z with x | ⟨i, p | y⟩
  · rfl
  · exact innerClass_inl_inl D E O hE i p
  · exact y.1.elim0

omit [Fintype ι] [DecidableEq ι] in
/-- The class of a marked point on a closed curve of the smoothing placed into a hole. -/
theorem innerClass_of_mk_eq (i : ι)
    {z : SubstEnd (κ i) (ls i) (ks i) (fun _ => Fin 0) (fun _ j => j.elim0)}
    {γ : (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram} (h : Quotient.mk _ z = γ.1) :
    innerClass D E O i z = Sum.inr ⟨i, γ⟩ := by
  unfold innerClass
  rw [((E i).smoothingEndOf_eq_inr_iff fun j => O ⟨i, j⟩).2 h]
  rfl

omit [Fintype ι] [DecidableEq ι] in
include hE in
/-- Adjacent marked points have the same class. -/
theorem nestClass_eq_of_nestAdj {w w' : NestEnd ι ks k κ ls} (h : nestAdj D E O w w') :
    nestClass D E O w = nestClass D E O w' := by
  rcases h with rfl | rfl | rfl
  · rcases w with (x | ⟨i, x⟩) | ⟨⟨i, j⟩, p⟩
    · exact congrArg Sum.inl (Quotient.sound (curveSetoid_apply_a
        (substArc_involutive D fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram)
        substSeam_involutive (Sum.inl x)))
    · exact (innerClass_congr D E O hE i (curveSetoid_apply_a
        (substArc_involutive (E i) fun j => (O ⟨i, j⟩).toArcDiagram)
        substSeam_involutive (Sum.inl x))).symm
    · exact (innerClass_congr D E O hE i (curveSetoid_apply_a
        (substArc_involutive (E i) fun j => (O ⟨i, j⟩).toArcDiagram)
        substSeam_involutive (Sum.inr ⟨j, Sum.inl p⟩))).symm
  · rcases w with ((q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩) | ⟨⟨i, j⟩, p⟩
    · rfl
    · refine Eq.trans ?_ (innerClass_inl_inl D E O hE i p).symm
      exact congrArg Sum.inl (Quotient.sound (curveSetoid_apply_b
        (substArc_involutive D fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram)
        substSeam_involutive (Sum.inl (Sum.inr ⟨i, p⟩))))
    · refine (innerClass_inl_inl D E O hE i p).trans ?_
      exact congrArg Sum.inl (Quotient.sound (curveSetoid_apply_b
        (substArc_involutive D fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram)
        substSeam_involutive (Sum.inr ⟨i, Sum.inl p⟩)))
    · rfl
    · rfl
  · rcases w with ((q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩) | ⟨⟨i, j⟩, p⟩
    · rfl
    · rfl
    · rfl
    · exact (innerClass_congr D E O hE i (curveSetoid_apply_b
        (substArc_involutive (E i) fun j => (O ⟨i, j⟩).toArcDiagram)
        substSeam_involutive (Sum.inl (Sum.inr ⟨j, p⟩)))).symm
    · exact (innerClass_congr D E O hE i (curveSetoid_apply_b
        (substArc_involutive (E i) fun j => (O ⟨i, j⟩).toArcDiagram)
        substSeam_involutive (Sum.inr ⟨j, Sum.inl p⟩))).symm

omit [Fintype ι] [DecidableEq ι] in
include hE in
/-- Marked points on one curve have the same class. -/
theorem nestClass_eq_of_nestCurve {w w' : NestEnd ι ks k κ ls} (h : (nestCurve D E O).r w w') :
    nestClass D E O w = nestClass D E O w' :=
  Relation.EqvGen.eq_of_forall_eq (nestClass D E O)
    (fun _ _ h => nestClass_eq_of_nestAdj D E O hE h) h

omit [DecidableEq ι] in
include hE in
/-- A marked point of the smoothing placed into a hole lies on the curve of the points of its
class. -/
theorem nestCurve_innerIncl_of_innerClass (i : ι)
    {z₀ : SubstEnd (κ i) (ls i) (ks i) (fun _ => Fin 0) (fun _ j => j.elim0)}
    {z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : innerClass D E O i z₀ = Sum.inl (Quotient.mk _ z)) :
    (nestCurve D E O).r (innerIncl i z₀) (outerIncl z) := by
  rcases hz : (E i).smoothingEndOf (fun j => O ⟨i, j⟩) z₀ with q | γ
  · unfold innerClass at h
    rw [hz] at h
    exact (nestCurve D E O).trans
      (nestCurve_innerIncl_of_curve D E O i
        ((E i).smoothingCurve_of_smoothingEndOf_eq_inl (fun j => O ⟨i, j⟩) hz))
      (nestCurve_outerIncl_of_curve D E O hE (z := Sum.inr ⟨i, Sum.inl q⟩)
        (Quotient.exact (Sum.inl_injective h)))
  · unfold innerClass at h
    rw [hz] at h
    exact absurd h Sum.inr_ne_inl

omit [DecidableEq ι] in
include hE in
/-- A marked point lies on the curve of the points of its class. -/
theorem nestCurve_outerIncl_of_nestClass {w : NestEnd ι ks k κ ls}
    {z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (h : nestClass D E O w = Sum.inl (Quotient.mk _ z)) :
    (nestCurve D E O).r w (outerIncl z) := by
  rcases w with (x | ⟨i, x⟩) | ⟨⟨i, j⟩, p⟩
  · exact nestCurve_outerIncl_of_curve D E O hE (z := Sum.inl x)
      (Quotient.exact (Sum.inl_injective h))
  · exact nestCurve_innerIncl_of_innerClass D E O hE i (z₀ := Sum.inl x) h
  · exact nestCurve_innerIncl_of_innerClass D E O hE i (z₀ := Sum.inr ⟨j, Sum.inl p⟩) h

omit [Fintype ι] [DecidableEq ι] in
/-- A marked point of the smoothing placed into a hole whose class is a closed curve of that
smoothing lies on that curve. -/
theorem nestCurve_innerIncl_of_innerClass_inr (i i' : ι)
    {z₀ : SubstEnd (κ i') (ls i') (ks i') (fun _ => Fin 0) (fun _ j => j.elim0)}
    {γ : (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram}
    {z : SubstEnd (κ i) (ls i) (ks i) (fun _ => Fin 0) (fun _ j => j.elim0)}
    (h : innerClass D E O i' z₀ = Sum.inr ⟨i, γ⟩) (hz : Quotient.mk _ z = γ.1) :
    (nestCurve D E O).r (innerIncl i' z₀) (innerIncl i z) := by
  rcases hz₀ : (E i').smoothingEndOf (fun j => O ⟨i', j⟩) z₀ with q | γ'
  · unfold innerClass at h
    rw [hz₀] at h
    exact absurd h Sum.inl_ne_inr
  · unfold innerClass at h
    rw [hz₀] at h
    have h2 : (⟨i', γ'⟩ : Σ i, (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram) = ⟨i, γ⟩ :=
      Sum.inr_injective h
    obtain rfl : i' = i := congrArg Sigma.fst h2
    obtain rfl : γ' = γ := eq_of_heq (Sigma.mk.inj h2).2
    exact nestCurve_innerIncl_of_curve D E O i' (Quotient.exact
      ((((E i').smoothingEndOf_eq_inr_iff fun j => O ⟨i', j⟩).1 hz₀).trans hz.symm))

omit [Fintype ι] [DecidableEq ι] in
/-- A marked point whose class is a closed curve of the smoothing placed into a hole lies on that
curve. -/
theorem nestCurve_innerIncl_of_nestClass {w : NestEnd ι ks k κ ls} (i : ι)
    {γ : (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram}
    {z : SubstEnd (κ i) (ls i) (ks i) (fun _ => Fin 0) (fun _ j => j.elim0)}
    (h : nestClass D E O w = Sum.inr ⟨i, γ⟩) (hz : Quotient.mk _ z = γ.1) :
    (nestCurve D E O).r w (innerIncl i z) := by
  rcases w with (x | ⟨i', x⟩) | ⟨⟨i', j⟩, p⟩
  · exact absurd h Sum.inl_ne_inr
  · exact nestCurve_innerIncl_of_innerClass_inr D E O i i' (z₀ := Sum.inl x) h hz
  · exact nestCurve_innerIncl_of_innerClass_inr D E O i i' (z₀ := Sum.inr ⟨j, Sum.inl p⟩) h hz

end NestClass

section LoopClass

variable (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
  (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2))

/-- The curve, among all marked points, of a closed curve of the smoothing obtained from the
substituted diagram or of a closed curve made of arcs of `D` and of the `E i`. -/
noncomputable def flatLoopClass :
    ((D.subst E).SubstLoop fun x => (O x).toArcDiagram) ⊕ SubstLoop D E →
      Quotient (nestCurve D E O)
  | Sum.inl γ => Quotient.mk _ (flatIncl γ.1.out)
  | Sum.inr γ => Quotient.mk _ (Sum.inl γ.1.out)

/-- The curve, among all marked points, of a closed curve of the nested smoothing or of a closed
curve of one of the smoothings placed into the holes of `D`. -/
noncomputable def nestLoopClass :
    (D.SubstLoop fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram) ⊕
      (Σ i, (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram) → Quotient (nestCurve D E O)
  | Sum.inl γ => Quotient.mk _ (outerIncl γ.1.out)
  | Sum.inr ⟨i, γ⟩ => Quotient.mk _ (innerIncl i γ.1.out)

/-- A marked point lies on the curve of a closed curve of the flat picture exactly when its class
is that closed curve. -/
theorem mk_eq_flatLoopClass_iff (w : NestEnd ι ks k κ ls)
    (c : ((D.subst E).SubstLoop fun x => (O x).toArcDiagram) ⊕ SubstLoop D E) :
    Quotient.mk _ w = flatLoopClass D E O c ↔ flatClass D E O w = Sum.map Subtype.val id c := by
  rcases c with γ | γ
  · constructor
    · intro h
      rw [flatClass_eq_of_nestCurve D E O (Quotient.exact h), flatClass_flatIncl,
        Quotient.out_eq]
      rfl
    · intro h
      refine Quotient.sound (nestCurve_flatIncl_of_flatClass D E O ?_)
      rw [h, Quotient.out_eq]
      rfl
  · constructor
    · intro h
      rw [flatClass_eq_of_nestCurve D E O (Quotient.exact h)]
      exact flatClass_inl_of_mk_eq D E O (Quotient.out_eq _)
    · intro h
      exact Quotient.sound (nestCurve_inl_of_flatClass D E O h (Quotient.out_eq _))

variable (hE : ∀ i P q, ((E i).smoothing P).pair q = (E i).smoothingPair P q)

omit [DecidableEq ι] in
include hE in
/-- A marked point lies on the curve of a closed curve of the nested picture exactly when its
class is that closed curve. -/
theorem mk_eq_nestLoopClass_iff (w : NestEnd ι ks k κ ls)
    (c : (D.SubstLoop fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram) ⊕
      (Σ i, (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram)) :
    Quotient.mk _ w = nestLoopClass D E O c ↔ nestClass D E O w = Sum.map Subtype.val id c := by
  rcases c with γ | ⟨i, γ⟩
  · constructor
    · intro h
      rw [nestClass_eq_of_nestCurve D E O hE (Quotient.exact h), nestClass_outerIncl D E O hE,
        Quotient.out_eq]
      rfl
    · intro h
      refine Quotient.sound (nestCurve_outerIncl_of_nestClass D E O hE ?_)
      rw [h, Quotient.out_eq]
      rfl
  · constructor
    · intro h
      rw [nestClass_eq_of_nestCurve D E O hE (Quotient.exact h), nestClass_innerIncl]
      exact innerClass_of_mk_eq D E O i (Quotient.out_eq _)
    · intro h
      exact Quotient.sound (nestCurve_innerIncl_of_nestClass D E O i h (Quotient.out_eq _))

/-- Different closed curves of the flat picture lie on different curves. -/
theorem flatLoopClass_injective : Function.Injective (flatLoopClass D E O) := by
  intro c c' h
  obtain ⟨w, hw⟩ := Quotient.exists_rep (flatLoopClass D E O c)
  have h1 := (mk_eq_flatLoopClass_iff D E O w c).1 hw
  have h2 := (mk_eq_flatLoopClass_iff D E O w c').1 (hw.trans h)
  exact Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩ (h1.symm.trans h2)

omit [DecidableEq ι] in
include hE in
/-- Different closed curves of the nested picture lie on different curves. -/
theorem nestLoopClass_injective : Function.Injective (nestLoopClass D E O) := by
  intro c c' h
  obtain ⟨w, hw⟩ := Quotient.exists_rep (nestLoopClass D E O c)
  have h1 := (mk_eq_nestLoopClass_iff D E O hE w c).1 hw
  have h2 := (mk_eq_nestLoopClass_iff D E O hE w c').1 (hw.trans h)
  exact Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩ (h1.symm.trans h2)

/-- The curves of the closed curves of the flat picture are the curves through no marked point of
the outer circle. -/
theorem exists_flatLoopClass_eq_iff (w : NestEnd ι ks k κ ls) :
    (∃ c, flatLoopClass D E O c = Quotient.mk _ w) ↔
      ∀ q : Fin k, ¬ (nestCurve D E O).r w (Sum.inl (Sum.inl (Sum.inl q))) := by
  constructor
  · rintro ⟨c, hc⟩ q hq
    have h1 := (mk_eq_flatLoopClass_iff D E O w c).1 hc.symm
    rw [flatClass_eq_of_nestCurve D E O hq] at h1
    have h2 := flatClass_flatIncl D E O (Sum.inl (Sum.inl q))
    rw [show flatIncl (ι := ι) (ks := ks) (k := k) (κ := κ) (ls := ls) (Sum.inl (Sum.inl q)) =
      Sum.inl (Sum.inl (Sum.inl q)) from rfl, h1] at h2
    rcases c with γ | γ
    · exact γ.2 (Sum.inl (Sum.inl q)) (Sum.inl_injective h2).symm rfl
    · exact absurd h2 Sum.inr_ne_inl
  · intro h
    rcases hw : flatClass D E O w with c' | γ
    · induction c' using Quotient.ind with
      | _ z =>
        have hcl : ∀ z', Quotient.mk ((D.subst E).smoothingCurve O) z' = Quotient.mk _ z →
            substSeam z' ≠ z' := by
          intro z' hz' hfix
          obtain ⟨q, rfl⟩ := exists_eq_inl_inl_of_substSeam_eq hfix
          exact h q ((nestCurve D E O).trans (nestCurve_flatIncl_of_flatClass D E O hw)
            (nestCurve_flatIncl_of_curve D E O ((D.subst E).smoothingCurve O |>.symm
              (Quotient.exact hz'))))
        exact ⟨Sum.inl ⟨Quotient.mk _ z, hcl⟩,
          ((mk_eq_flatLoopClass_iff D E O w (Sum.inl ⟨Quotient.mk _ z, hcl⟩)).2 hw).symm⟩
    · exact ⟨Sum.inr γ, ((mk_eq_flatLoopClass_iff D E O w (Sum.inr γ)).2 hw).symm⟩

omit [DecidableEq ι] in
include hE in
/-- The curves of the closed curves of the nested picture are the curves through no marked point
of the outer circle. -/
theorem exists_nestLoopClass_eq_iff (w : NestEnd ι ks k κ ls) :
    (∃ c, nestLoopClass D E O c = Quotient.mk _ w) ↔
      ∀ q : Fin k, ¬ (nestCurve D E O).r w (Sum.inl (Sum.inl (Sum.inl q))) := by
  constructor
  · rintro ⟨c, hc⟩ q hq
    have h1 := (mk_eq_nestLoopClass_iff D E O hE w c).1 hc.symm
    rw [nestClass_eq_of_nestCurve D E O hE hq] at h1
    have h2 : nestClass D E O (Sum.inl (Sum.inl (Sum.inl q))) =
        Sum.inl (Quotient.mk _ (Sum.inl (Sum.inl q))) := rfl
    rw [h1] at h2
    rcases c with γ | γ
    · exact γ.2 (Sum.inl (Sum.inl q)) (Sum.inl_injective h2).symm rfl
    · exact absurd h2 Sum.inr_ne_inl
  · intro h
    rcases hw : nestClass D E O w with c' | ⟨i, γ⟩
    · induction c' using Quotient.ind with
      | _ z =>
        have hcl : ∀ z', Quotient.mk
            (D.smoothingCurve fun i => (E i).smoothing fun j => O ⟨i, j⟩) z' = Quotient.mk _ z →
            substSeam z' ≠ z' := by
          intro z' hz' hfix
          obtain ⟨q, rfl⟩ := exists_eq_inl_inl_of_substSeam_eq hfix
          exact h q ((nestCurve D E O).trans (nestCurve_outerIncl_of_nestClass D E O hE hw)
            (nestCurve_outerIncl_of_curve D E O hE ((curveSetoid _ _).symm
              (Quotient.exact hz'))))
        exact ⟨Sum.inl ⟨Quotient.mk _ z, hcl⟩,
          ((mk_eq_nestLoopClass_iff D E O hE w (Sum.inl ⟨Quotient.mk _ z, hcl⟩)).2 hw).symm⟩
    · exact ⟨Sum.inr ⟨i, γ⟩, ((mk_eq_nestLoopClass_iff D E O hE w (Sum.inr ⟨i, γ⟩)).2 hw).symm⟩

include hE in
/-- The closed curves of the two pictures lie on the same curves. -/
theorem range_nestLoopClass :
    Set.range (nestLoopClass D E O) = Set.range (flatLoopClass D E O) := by
  ext c
  induction c using Quotient.ind with
  | _ w =>
    rw [Set.mem_range, Set.mem_range, exists_nestLoopClass_eq_iff D E O hE,
      exists_flatLoopClass_eq_iff]

/-- The bijection between the closed curves of the nested picture and those of the flat picture
which lie on the same curve. -/
noncomputable def curveLoopEquiv :
    (D.SubstLoop fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram) ⊕
      (Σ i, (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram) ≃
    ((D.subst E).SubstLoop fun x => (O x).toArcDiagram) ⊕ SubstLoop D E :=
  (Equiv.ofInjective _ (nestLoopClass_injective D E O hE)).trans
    ((Equiv.setCongr (range_nestLoopClass D E O hE)).trans
      (Equiv.ofInjective _ (flatLoopClass_injective D E O)).symm)

/-- Closed curves that correspond lie on the same curve. -/
theorem flatLoopClass_curveLoopEquiv
    (c : (D.SubstLoop fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram) ⊕
      (Σ i, (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram)) :
    flatLoopClass D E O (curveLoopEquiv D E O hE c) = nestLoopClass D E O c :=
  Equiv.apply_ofInjective_symm (flatLoopClass_injective D E O) _

end LoopClass

section LoopEquiv

variable (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
  (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2))

/-- A numbering of the closed arcs of the substituted diagram: the closed arcs of `D`, those of
the `E i`, and the closed curves made of arcs of `D` and of the `E i`. -/
noncomputable def substLoopsEquiv :
    Fin D.loops ⊕ (Σ i, Fin (E i).loops) ⊕ SubstLoop D E ≃ Fin (D.subst E).loops :=
  Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    exact (add_assoc _ _ _).symm)

/-- A closed curve of the flat picture, as a loop of the smoothing obtained from the substituted
diagram. -/
noncomputable def flatCurveLoop :
    ((D.subst E).SubstLoop fun x => (O x).toArcDiagram) ⊕ SubstLoop D E →
      ((D.subst E).smoothing O).Loop
  | Sum.inl γ => Sum.inr (Sum.inr γ)
  | Sum.inr γ => Sum.inl (substLoopsEquiv D E (Sum.inr (Sum.inr γ)))

/-- A closed curve of the nested picture, as a loop of the nested smoothing. -/
def nestCurveLoop :
    (D.SubstLoop fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram) ⊕
      (Σ i, (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram) → (D.nestedSmoothing E O).Loop
  | Sum.inl γ => Sum.inr (Sum.inr γ)
  | Sum.inr ⟨i, γ⟩ => Sum.inr (Sum.inl ⟨i, Sum.inr (Sum.inr γ)⟩)

variable (hE : ∀ i P q, ((E i).smoothing P).pair q = (E i).smoothingPair P q)

/-- The loop of the smoothing obtained from the substituted diagram that a loop of the nested
smoothing is. -/
noncomputable def nestToFlatLoop :
    (D.nestedSmoothing E O).Loop → ((D.subst E).smoothing O).Loop
  | Sum.inl l => Sum.inl (substLoopsEquiv D E (Sum.inl l))
  | Sum.inr (Sum.inl ⟨i, Sum.inl n⟩) => Sum.inl (substLoopsEquiv D E (Sum.inr (Sum.inl ⟨i, n⟩)))
  | Sum.inr (Sum.inl ⟨i, Sum.inr (Sum.inl ⟨j, l⟩)⟩) => Sum.inr (Sum.inl ⟨⟨i, j⟩, l⟩)
  | Sum.inr (Sum.inl ⟨i, Sum.inr (Sum.inr γ)⟩) =>
    flatCurveLoop D E O (curveLoopEquiv D E O hE (Sum.inr ⟨i, γ⟩))
  | Sum.inr (Sum.inr γ) => flatCurveLoop D E O (curveLoopEquiv D E O hE (Sum.inl γ))

/-- The loop of the nested smoothing that a closed arc of the substituted diagram is. -/
noncomputable def countToNestLoop :
    Fin D.loops ⊕ (Σ i, Fin (E i).loops) ⊕ SubstLoop D E → (D.nestedSmoothing E O).Loop
  | Sum.inl l => Sum.inl l
  | Sum.inr (Sum.inl ⟨i, n⟩) => Sum.inr (Sum.inl ⟨i, Sum.inl n⟩)
  | Sum.inr (Sum.inr γ) => nestCurveLoop D E O ((curveLoopEquiv D E O hE).symm (Sum.inr γ))

/-- The loop of the nested smoothing that a loop of the smoothing obtained from the substituted
diagram is. -/
noncomputable def flatToNestLoop :
    ((D.subst E).smoothing O).Loop → (D.nestedSmoothing E O).Loop
  | Sum.inl n => countToNestLoop D E O hE ((substLoopsEquiv D E).symm n)
  | Sum.inr (Sum.inl ⟨⟨i, j⟩, l⟩) => Sum.inr (Sum.inl ⟨i, Sum.inr (Sum.inl ⟨j, l⟩)⟩)
  | Sum.inr (Sum.inr γ) => nestCurveLoop D E O ((curveLoopEquiv D E O hE).symm (Sum.inl γ))

/-- A closed curve of the nested picture is sent to the closed curve of the flat picture that
corresponds to it. -/
theorem nestToFlatLoop_nestCurveLoop
    (c : (D.SubstLoop fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram) ⊕
      (Σ i, (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram)) :
    nestToFlatLoop D E O hE (nestCurveLoop D E O c) =
      flatCurveLoop D E O (curveLoopEquiv D E O hE c) := by
  rcases c with γ | ⟨i, γ⟩ <;> rfl

/-- A closed curve of the flat picture is sent to the closed curve of the nested picture that
corresponds to it. -/
theorem flatToNestLoop_flatCurveLoop
    (c : ((D.subst E).SubstLoop fun x => (O x).toArcDiagram) ⊕ SubstLoop D E) :
    flatToNestLoop D E O hE (flatCurveLoop D E O c) =
      nestCurveLoop D E O ((curveLoopEquiv D E O hE).symm c) := by
  rcases c with γ | γ
  · rfl
  · change countToNestLoop D E O hE ((substLoopsEquiv D E).symm (substLoopsEquiv D E _)) = _
    rw [Equiv.symm_apply_apply]
    rfl

/-- The bijection between the loops of the nested smoothing and the loops of the smoothing
obtained from the substituted diagram: closed arcs and loops of the pieces are matched, and
closed curves are matched when they lie on the same curve. -/
noncomputable def nestLoopEquiv :
    (D.nestedSmoothing E O).Loop ≃ ((D.subst E).smoothing O).Loop where
  toFun := nestToFlatLoop D E O hE
  invFun := flatToNestLoop D E O hE
  left_inv := by
    rintro (l | ⟨i, (n | ⟨j, l⟩ | γ)⟩ | γ)
    · change countToNestLoop D E O hE ((substLoopsEquiv D E).symm (substLoopsEquiv D E _)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · change countToNestLoop D E O hE ((substLoopsEquiv D E).symm (substLoopsEquiv D E _)) = _
      rw [Equiv.symm_apply_apply]
      rfl
    · rfl
    · change flatToNestLoop D E O hE (flatCurveLoop D E O _) = _
      rw [flatToNestLoop_flatCurveLoop, Equiv.symm_apply_apply]
      rfl
    · change flatToNestLoop D E O hE (flatCurveLoop D E O _) = _
      rw [flatToNestLoop_flatCurveLoop, Equiv.symm_apply_apply]
      rfl
  right_inv := by
    rintro (n | ⟨⟨i, j⟩, l⟩ | γ)
    · change nestToFlatLoop D E O hE (countToNestLoop D E O hE ((substLoopsEquiv D E).symm n)) = _
      rcases hn : (substLoopsEquiv D E).symm n with l | ⟨i, m⟩ | γ
      · have h1 : n = substLoopsEquiv D E (Sum.inl l) := by
          rw [← hn, Equiv.apply_symm_apply]
        rw [h1]
        rfl
      · have h1 : n = substLoopsEquiv D E (Sum.inr (Sum.inl ⟨i, m⟩)) := by
          rw [← hn, Equiv.apply_symm_apply]
        rw [h1]
        rfl
      · have h1 : n = substLoopsEquiv D E (Sum.inr (Sum.inr γ)) := by
          rw [← hn, Equiv.apply_symm_apply]
        rw [h1]
        change nestToFlatLoop D E O hE (nestCurveLoop D E O _) = _
        rw [nestToFlatLoop_nestCurveLoop, Equiv.apply_symm_apply]
        rfl
    · rfl
    · change nestToFlatLoop D E O hE (nestCurveLoop D E O _) = _
      rw [nestToFlatLoop_nestCurveLoop, Equiv.apply_symm_apply]
      rfl

include hE in
/-- The nested smoothing and the smoothing obtained from the substituted diagram have the same
arcs. -/
theorem nestedSmoothing_pair (hD : ∀ P q, (D.smoothing P).pair q = D.smoothingPair P q)
    (hDE : ∀ P q, ((D.subst E).smoothing P).pair q = (D.subst E).smoothingPair P q) (q : Fin k) :
    ((D.subst E).smoothing O).pair q = (D.nestedSmoothing E O).pair q := by
  rw [hDE, nestedSmoothing, hD]
  have h1 := nestCurve_outerIncl_of_curve D E O hE
    (D.curveSetoid_smoothingPair (fun i => (E i).smoothing fun j => O ⟨i, j⟩) q)
  have h2 := flatClass_eq_of_nestCurve D E O h1
  have h3 := flatClass_flatIncl D E O (Sum.inl (Sum.inl q))
  have h4 := flatClass_flatIncl D E O (Sum.inl (Sum.inl
    (D.smoothingPair (fun i => (E i).smoothing fun j => O ⟨i, j⟩) q)))
  have h5 : ((D.subst E).smoothingCurve O).r (Sum.inl (Sum.inl q)) (Sum.inl (Sum.inl
      (D.smoothingPair (fun i => (E i).smoothing fun j => O ⟨i, j⟩) q))) :=
    Quotient.exact (Sum.inl_injective (h3.symm.trans (h2.trans h4)))
  rcases eq_or_eq_through_of_curveSetoid _ _ rfl rfl h5 with h6 | h6
  · exact absurd (Sum.inl_injective (Sum.inl_injective h6)) (D.smoothingPair_ne _ q)
  · rw [(D.subst E).through_inl_inl O q] at h6
    exact (Sum.inl_injective (Sum.inl_injective h6)).symm

end LoopEquiv

section Clauses

variable {O O' : ∀ i, Smoothing (ks i)} (D : ArcDiagram ι ks k) (C : ∀ i, Cobordism (O i) (O' i))

/-- Ports on one component of a cobordism in a hole lie on one component. -/
theorem mapGlue_holePort (i : ι) {p p' : Port (O i) (O' i)} (h : (C i).rel.r p p') :
    (D.mapGlue C).r (D.holePort O O' i p) (D.holePort O O' i p') :=
  Relation.EqvGen.rel _ _ (Or.inl ⟨i, p, p', rfl, rfl, h⟩)

/-- The vertical lines over the two ends of an arc lie on one component. -/
theorem mapGlue_endVertex_pair (x : ArcEnd ι ks k) :
    (D.mapGlue C).r (D.endVertex O O' x) (D.endVertex O O' (D.pair x)) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inl ⟨x, rfl, rfl⟩))

/-- The bottom and the top of the cylinder over a closed arc lie on one component. -/
theorem mapGlue_botLoop_topLoop (l : Fin D.loops) :
    (D.mapGlue C).r (D.botLoop O O' (Sum.inl l)) (D.topLoop O O' (Sum.inl l)) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inl ⟨l, rfl, rfl⟩)))

/-- A loop of a bottom smoothing lies on the component of its port. -/
theorem mapGlue_botLoop_holePort (i : ι) (l : (O i).Loop) :
    (D.mapGlue C).r (D.botLoop O O' (Sum.inr (Sum.inl ⟨i, l⟩)))
      (D.holePort O O' i (Sum.inr (Sum.inl l))) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩))))

/-- A loop of a top smoothing lies on the component of its port. -/
theorem mapGlue_topLoop_holePort (i : ι) (l : (O' i).Loop) :
    (D.mapGlue C).r (D.topLoop O O' (Sum.inr (Sum.inl ⟨i, l⟩)))
      (D.holePort O O' i (Sum.inr (Sum.inr l))) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩)))))

/-- A closed curve of the bottom lies on the component of the vertical lines over its points. -/
theorem mapGlue_botLoop_seamVertex (γ : D.SubstLoop fun i => (O i).toArcDiagram)
    {z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)} (hz : Quotient.mk _ z = γ.1) :
    (D.mapGlue C).r (D.botLoop O O' (Sum.inr (Sum.inr γ))) (D.seamVertex O O' z) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨γ, z, hz, rfl, rfl⟩))))))

/-- A closed curve of the top lies on the component of the vertical lines over its points. -/
theorem mapGlue_topLoop_seamVertex (γ : D.SubstLoop fun i => (O' i).toArcDiagram)
    {z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)} (hz : Quotient.mk _ z = γ.1) :
    (D.mapGlue C).r (D.topLoop O O' (Sum.inr (Sum.inr γ))) (D.seamVertex O O' z) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨γ, z, hz, rfl, rfl⟩)))))))

/-- The vertical lines over the two ends of an arc of the bottom lie on one component. -/
theorem mapGlue_outPort_pair (q : Fin k) :
    (D.mapGlue C).r (D.outPort O O' (Sum.inl q))
      (D.outPort O O' (Sum.inl ((D.smoothing O).pair q))) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨q, rfl, rfl⟩))))))))

/-- The vertical lines over the two ends of an arc of the top lie on one component. -/
theorem mapGlue_outPort_pair' (q : Fin k) :
    (D.mapGlue C).r (D.outPort O O' (Sum.inl q))
      (D.outPort O O' (Sum.inl ((D.smoothing O').pair q))) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨q, rfl, rfl⟩))))))))

end Clauses

section Flat

variable (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
  {O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)} (C : ∀ x, Cobordism (O x) (O' x))

/-- The place, of the surface obtained by placing cobordisms into the holes of the substituted
diagram, of a marked point of `D` or of the `E i`: the vertical line over the chosen end of its
curve, or the closed arc that its curve is. -/
noncomputable def substVertex (O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2))
    (z : SubstEnd ι ks k κ ls) : (D.subst E).MapVertex O O' :=
  Sum.elim ((D.subst E).endVertex O O')
    (fun γ => (D.subst E).botLoop O O' (Sum.inl (substLoopsEquiv D E (Sum.inr (Sum.inr γ)))))
    (substEndOf D E z)

/-- Marked points on one curve made of arcs of `D` and of the `E i` have places on one
component. -/
theorem mapGlue_substVertex_of_curveSetoid {z z' : SubstEnd ι ks k κ ls}
    (h : (curveSetoid (substArc_involutive D E) substSeam_involutive).r z z') :
    ((D.subst E).mapGlue C).r (substVertex D E O O' z) (substVertex D E O O' z') := by
  rcases substEndOf_congr D E h with h1 | ⟨x, h1, h2⟩
  · unfold substVertex
    rw [h1]
  · unfold substVertex
    rw [h1, h2]
    exact (D.subst E).mapGlue_endVertex_pair C x

/-- The place of a marked point of the substituted diagram lies on the component of its vertical
line. -/
theorem mapGlue_substVertex_substIncl (x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) :
    ((D.subst E).mapGlue C).r (substVertex D E O O' (substIncl x))
      ((D.subst E).endVertex O O' x) := by
  rcases substEndOf_substIncl D E x with h1 | h1
  · unfold substVertex
    rw [h1]
    exact ((D.subst E).mapGlue C).refl _
  · unfold substVertex
    rw [h1]
    exact ((D.subst E).mapGlue C).symm ((D.subst E).mapGlue_endVertex_pair C x)

/-- The place, of the surface obtained by placing cobordisms into the holes of the substituted
diagram, of a marked point of `D`, of the `E i` or of the smoothings. -/
noncomputable def nestEndVertex (O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) :
    NestEnd ι ks k κ ls → (D.subst E).MapVertex O O'
  | Sum.inl z => substVertex D E O O' z
  | Sum.inr ⟨x, p⟩ => (D.subst E).holePort O O' x (Sum.inl p)

/-- Marked points adjacent along the bottom have places on one component. -/
theorem mapGlue_nestEndVertex_of_nestAdj {w w' : NestEnd ι ks k κ ls} (h : nestAdj D E O w w') :
    ((D.subst E).mapGlue C).r (nestEndVertex D E O O' w) (nestEndVertex D E O O' w') := by
  rcases h with rfl | rfl | rfl
  · rcases w with z | ⟨x, p⟩
    · exact mapGlue_substVertex_of_curveSetoid D E C (curveSetoid_apply_a _ _ z)
    · exact (D.subst E).mapGlue_holePort C x ((C x).rel_pair p)
  · rcases w with z | ⟨x, p⟩
    · exact mapGlue_substVertex_of_curveSetoid D E C (curveSetoid_apply_b _ _ z)
    · exact ((D.subst E).mapGlue C).refl _
  · rcases w with ((q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩) | ⟨⟨i, j⟩, p⟩
    · exact ((D.subst E).mapGlue C).refl _
    · exact ((D.subst E).mapGlue C).refl _
    · exact ((D.subst E).mapGlue C).refl _
    · exact mapGlue_substVertex_substIncl D E C (Sum.inr ⟨⟨i, j⟩, p⟩)
    · exact ((D.subst E).mapGlue C).symm
        (mapGlue_substVertex_substIncl D E C (Sum.inr ⟨⟨i, j⟩, p⟩))

/-- Marked points adjacent along the top have places on one component. -/
theorem mapGlue_nestEndVertex_of_nestAdj' {w w' : NestEnd ι ks k κ ls}
    (h : nestAdj D E O' w w') :
    ((D.subst E).mapGlue C).r (nestEndVertex D E O O' w) (nestEndVertex D E O O' w') := by
  rcases h with rfl | rfl | rfl
  · rcases w with z | ⟨x, p⟩
    · exact mapGlue_substVertex_of_curveSetoid D E C (curveSetoid_apply_a _ _ z)
    · exact (D.subst E).mapGlue_holePort C x ((C x).rel_pair' p)
  · exact mapGlue_nestEndVertex_of_nestAdj D E C (Or.inr (Or.inl rfl))
  · exact mapGlue_nestEndVertex_of_nestAdj D E C (Or.inr (Or.inr rfl))

/-- Marked points on one curve of the bottom have places on one component. -/
theorem mapGlue_nestEndVertex_of_nestCurve {w w' : NestEnd ι ks k κ ls}
    (h : (nestCurve D E O).r w w') :
    ((D.subst E).mapGlue C).r (nestEndVertex D E O O' w) (nestEndVertex D E O O' w') :=
  Relation.EqvGen.map_of_forall (nestEndVertex D E O O')
    (fun _ _ h => mapGlue_nestEndVertex_of_nestAdj D E C h) h

/-- Marked points on one curve of the top have places on one component. -/
theorem mapGlue_nestEndVertex_of_nestCurve' {w w' : NestEnd ι ks k κ ls}
    (h : (nestCurve D E O').r w w') :
    ((D.subst E).mapGlue C).r (nestEndVertex D E O O' w) (nestEndVertex D E O O' w') :=
  Relation.EqvGen.map_of_forall (nestEndVertex D E O O')
    (fun _ _ h => mapGlue_nestEndVertex_of_nestAdj' D E C h) h

/-- The place of a marked point of the smoothing obtained from the substituted diagram lies on
the component of its vertical line. -/
theorem mapGlue_nestEndVertex_flatIncl
    (z : SubstEnd (Σ i, κ i) (fun x => ls x.1 x.2) k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    ((D.subst E).mapGlue C).r (nestEndVertex D E O O' (flatIncl z))
      ((D.subst E).seamVertex O O' z) := by
  rcases z with x | ⟨x, p | y⟩
  · exact mapGlue_substVertex_substIncl D E C x
  · exact ((D.subst E).mapGlue C).refl _
  · exact y.1.elim0

/-- A closed curve of the flat picture at the bottom lies on the component of the places of the
marked points on its curve. -/
theorem mapGlue_botLoop_flatCurveLoop
    (c : ((D.subst E).SubstLoop fun x => (O x).toArcDiagram) ⊕ SubstLoop D E)
    {w : NestEnd ι ks k κ ls} (hw : Quotient.mk _ w = flatLoopClass D E O c) :
    ((D.subst E).mapGlue C).r ((D.subst E).botLoop O O' (flatCurveLoop D E O c))
      (nestEndVertex D E O O' w) := by
  rcases c with γ | γ
  · refine ((D.subst E).mapGlue C).trans ((D.subst E).mapGlue_botLoop_seamVertex C γ
      (Quotient.out_eq _)) (((D.subst E).mapGlue C).symm ?_)
    exact ((D.subst E).mapGlue C).trans
      (mapGlue_nestEndVertex_of_nestCurve D E C (Quotient.exact hw))
      (mapGlue_nestEndVertex_flatIncl D E C _)
  · have h1 := mapGlue_nestEndVertex_of_nestCurve D E C (Quotient.exact hw)
    refine ((D.subst E).mapGlue C).symm (((D.subst E).mapGlue C).trans h1 ?_)
    change ((D.subst E).mapGlue C).r (substVertex D E O O' _) _
    unfold substVertex
    rw [(substEndOf_eq_inr_iff D E).2 (Quotient.out_eq γ.1)]
    exact ((D.subst E).mapGlue C).refl _

/-- A closed curve of the flat picture at the top lies on the component of the places of the
marked points on its curve. -/
theorem mapGlue_topLoop_flatCurveLoop
    (c : ((D.subst E).SubstLoop fun x => (O' x).toArcDiagram) ⊕ SubstLoop D E)
    {w : NestEnd ι ks k κ ls} (hw : Quotient.mk _ w = flatLoopClass D E O' c) :
    ((D.subst E).mapGlue C).r ((D.subst E).topLoop O O' (flatCurveLoop D E O' c))
      (nestEndVertex D E O O' w) := by
  rcases c with γ | γ
  · refine ((D.subst E).mapGlue C).trans ((D.subst E).mapGlue_topLoop_seamVertex C γ
      (Quotient.out_eq _)) (((D.subst E).mapGlue C).symm ?_)
    exact ((D.subst E).mapGlue C).trans
      (mapGlue_nestEndVertex_of_nestCurve' D E C (Quotient.exact hw))
      (mapGlue_nestEndVertex_flatIncl D E C _)
  · have h1 := mapGlue_nestEndVertex_of_nestCurve' D E C (Quotient.exact hw)
    refine ((D.subst E).mapGlue C).symm (((D.subst E).mapGlue C).trans h1 ?_)
    change ((D.subst E).mapGlue C).r (substVertex D E O O' _) _
    unfold substVertex
    rw [(substEndOf_eq_inr_iff D E).2 (Quotient.out_eq γ.1)]
    exact (D.subst E).mapGlue_botLoop_topLoop C _

end Flat

section Nest

variable (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
  {O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)} (C : ∀ x, Cobordism (O x) (O' x))

/-- The places of the surface obtained by placing cobordisms into the holes of the `E i` and the
results into the holes of `D`, all at once: the places of the surface for `D`, then the places of
the surfaces for the `E i`. -/
abbrev NestVertex (O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) : Type :=
  D.MapVertex (fun i => (E i).smoothing fun j => O ⟨i, j⟩)
      (fun i => (E i).smoothing fun j => O' ⟨i, j⟩) ⊕
    Σ i, (E i).MapVertex (fun j => O ⟨i, j⟩) (fun j => O' ⟨i, j⟩)

/-- The adjacency of the surface obtained in two stages, on all its places: the adjacencies
outside the holes of `D`, the adjacencies of the surfaces for the `E i`, and each port of the
cobordism in a hole of `D` joined to that port as a place of the surface for `E i`. -/
def nestGlueAdj : D.NestVertex E O O' → D.NestVertex E O O' → Prop :=
  Relation.totalRel
    (D.mapAdjRest (fun i => (E i).smoothing fun j => O ⟨i, j⟩)
      (fun i => (E i).smoothing fun j => O' ⟨i, j⟩))
    (fun i => (E i).mapAdj fun j => C ⟨i, j⟩)
    (fun i => (E i).outPort (fun j => O ⟨i, j⟩) (fun j => O' ⟨i, j⟩))
    (fun i => D.holePort (fun i => (E i).smoothing fun j => O ⟨i, j⟩)
      (fun i => (E i).smoothing fun j => O' ⟨i, j⟩) i)

/-- Two places of the surface obtained in two stages are related when they lie on the same
component. -/
def nestGlue : Setoid (D.NestVertex E O O') :=
  Relation.EqvGen.setoid (D.nestGlueAdj E C)

/-- An adjacency outside the holes of `D`, in the surface obtained in two stages. -/
theorem nestGlue_inl {u v : D.MapVertex (fun i => (E i).smoothing fun j => O ⟨i, j⟩)
    (fun i => (E i).smoothing fun j => O' ⟨i, j⟩)}
    (h : D.mapAdjRest (fun i => (E i).smoothing fun j => O ⟨i, j⟩)
      (fun i => (E i).smoothing fun j => O' ⟨i, j⟩) u v) :
    (D.nestGlue E C).r (Sum.inl u) (Sum.inl v) :=
  Relation.EqvGen.rel _ _ (Relation.totalRel_inl _ _ _ _ h)

/-- Places on one component of the surface for `E i` lie on one component of the surface obtained
in two stages. -/
theorem nestGlue_inr {i : ι} {u v : (E i).MapVertex (fun j => O ⟨i, j⟩) (fun j => O' ⟨i, j⟩)}
    (h : ((E i).mapGlue fun j => C ⟨i, j⟩).r u v) :
    (D.nestGlue E C).r (Sum.inr ⟨i, u⟩) (Sum.inr ⟨i, v⟩) :=
  Relation.eqvGen_totalRel_inr _ _ _ _ h

/-- A port of the cobordism in a hole of `D` lies on the component of that port as a place of the
surface for `E i`. -/
theorem nestGlue_port (i : ι) (p : Port ((E i).smoothing fun j => O ⟨i, j⟩)
    ((E i).smoothing fun j => O' ⟨i, j⟩)) :
    (D.nestGlue E C).r (Sum.inl (D.holePort _ _ i p)) (Sum.inr ⟨i, (E i).outPort _ _ p⟩) :=
  Relation.EqvGen.rel _ _ (Relation.totalRel_port
    (D.mapAdjRest (fun i => (E i).smoothing fun j => O ⟨i, j⟩)
      (fun i => (E i).smoothing fun j => O' ⟨i, j⟩))
    (fun i => (E i).mapAdj fun j => C ⟨i, j⟩)
    (fun i => (E i).outPort (fun j => O ⟨i, j⟩) (fun j => O' ⟨i, j⟩))
    (fun i => D.holePort (fun i => (E i).smoothing fun j => O ⟨i, j⟩)
      (fun i => (E i).smoothing fun j => O' ⟨i, j⟩) i) i p)

/-- The place, of the surface obtained in two stages, of a marked point of `D`, of the `E i` or
of the smoothings: the vertical line over it. -/
def nestEndPlace (O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) :
    NestEnd ι ks k κ ls → D.NestVertex E O O'
  | Sum.inl (Sum.inl x) => Sum.inl (D.endVertex _ _ x)
  | Sum.inl (Sum.inr ⟨i, x⟩) => Sum.inr ⟨i, (E i).endVertex _ _ x⟩
  | Sum.inr ⟨⟨i, j⟩, p⟩ => Sum.inr ⟨i, (E i).holePort _ _ j (Sum.inl p)⟩

/-- Marked points adjacent along the bottom have places on one component of the surface obtained
in two stages. -/
theorem nestGlue_nestEndPlace_of_nestAdj {w w' : NestEnd ι ks k κ ls}
    (h : nestAdj D E O w w') :
    (D.nestGlue E C).r (D.nestEndPlace E O O' w) (D.nestEndPlace E O O' w') := by
  rcases h with rfl | rfl | rfl
  · rcases w with (x | ⟨i, x⟩) | ⟨⟨i, j⟩, p⟩
    · exact D.nestGlue_inl E C (Or.inl ⟨x, rfl, rfl⟩)
    · exact D.nestGlue_inr E C ((E i).mapGlue_endVertex_pair _ x)
    · exact D.nestGlue_inr E C ((E i).mapGlue_holePort _ j ((C ⟨i, j⟩).rel_pair p))
  · rcases w with ((q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩) | ⟨⟨i, j⟩, p⟩
    · exact (D.nestGlue E C).refl _
    · exact D.nestGlue_port E C i (Sum.inl p)
    · exact (D.nestGlue E C).symm (D.nestGlue_port E C i (Sum.inl p))
    · exact (D.nestGlue E C).refl _
    · exact (D.nestGlue E C).refl _
  · rcases w with ((q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩) | ⟨⟨i, j⟩, p⟩
    · exact (D.nestGlue E C).refl _
    · exact (D.nestGlue E C).refl _
    · exact (D.nestGlue E C).refl _
    · exact (D.nestGlue E C).refl _
    · exact (D.nestGlue E C).refl _

/-- Marked points adjacent along the top have places on one component of the surface obtained in
two stages. -/
theorem nestGlue_nestEndPlace_of_nestAdj' {w w' : NestEnd ι ks k κ ls}
    (h : nestAdj D E O' w w') :
    (D.nestGlue E C).r (D.nestEndPlace E O O' w) (D.nestEndPlace E O O' w') := by
  rcases h with rfl | rfl | rfl
  · rcases w with (x | ⟨i, x⟩) | ⟨⟨i, j⟩, p⟩
    · exact D.nestGlue_inl E C (Or.inl ⟨x, rfl, rfl⟩)
    · exact D.nestGlue_inr E C ((E i).mapGlue_endVertex_pair _ x)
    · exact D.nestGlue_inr E C ((E i).mapGlue_holePort _ j ((C ⟨i, j⟩).rel_pair' p))
  · exact D.nestGlue_nestEndPlace_of_nestAdj E C (Or.inr (Or.inl rfl))
  · exact D.nestGlue_nestEndPlace_of_nestAdj E C (Or.inr (Or.inr rfl))

/-- Marked points on one curve of the bottom have places on one component of the surface obtained
in two stages. -/
theorem nestGlue_nestEndPlace_of_nestCurve {w w' : NestEnd ι ks k κ ls}
    (h : (nestCurve D E O).r w w') :
    (D.nestGlue E C).r (D.nestEndPlace E O O' w) (D.nestEndPlace E O O' w') :=
  Relation.EqvGen.map_of_forall (D.nestEndPlace E O O')
    (fun _ _ h => D.nestGlue_nestEndPlace_of_nestAdj E C h) h

/-- Marked points on one curve of the top have places on one component of the surface obtained
in two stages. -/
theorem nestGlue_nestEndPlace_of_nestCurve' {w w' : NestEnd ι ks k κ ls}
    (h : (nestCurve D E O').r w w') :
    (D.nestGlue E C).r (D.nestEndPlace E O O' w) (D.nestEndPlace E O O' w') :=
  Relation.EqvGen.map_of_forall (D.nestEndPlace E O O')
    (fun _ _ h => D.nestGlue_nestEndPlace_of_nestAdj' E C h) h

/-- The place of a marked point of the nested smoothing lies on the component of its vertical
line. -/
theorem nestGlue_nestEndPlace_outerIncl
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (D.nestGlue E C).r (D.nestEndPlace E O O' (outerIncl z)) (Sum.inl (D.seamVertex _ _ z)) := by
  rcases z with x | ⟨i, p | y⟩
  · exact (D.nestGlue E C).refl _
  · exact (D.nestGlue E C).symm (D.nestGlue_port E C i (Sum.inl p))
  · exact y.1.elim0

/-- The place of a marked point of the smoothing placed into the hole `i` is its vertical line in
the surface for `E i`. -/
theorem nestEndPlace_innerIncl (i : ι)
    (z : SubstEnd (κ i) (ls i) (ks i) (fun _ => Fin 0) (fun _ j => j.elim0)) :
    D.nestEndPlace E O O' (innerIncl i z) = Sum.inr ⟨i, (E i).seamVertex _ _ z⟩ := by
  rcases z with x | ⟨j, p | y⟩
  · rfl
  · rfl
  · exact y.1.elim0

/-- A loop of the bottom of the cobordism in a hole of `D` lies on the component of that loop as
a place of the surface for `E i`. -/
theorem nestGlue_botLoop_inner (i : ι) (l : ((E i).smoothing fun j => O ⟨i, j⟩).Loop) :
    (D.nestGlue E C).r (Sum.inl (D.botLoop _ _ (Sum.inr (Sum.inl ⟨i, l⟩))))
      (Sum.inr ⟨i, (E i).botLoop _ _ l⟩) :=
  (D.nestGlue E C).trans (D.nestGlue_inl E C (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩))))
    (D.nestGlue_port E C i (Sum.inr (Sum.inl l)))

/-- A loop of the top of the cobordism in a hole of `D` lies on the component of that loop as a
place of the surface for `E i`. -/
theorem nestGlue_topLoop_inner (i : ι) (l : ((E i).smoothing fun j => O' ⟨i, j⟩).Loop) :
    (D.nestGlue E C).r (Sum.inl (D.topLoop _ _ (Sum.inr (Sum.inl ⟨i, l⟩))))
      (Sum.inr ⟨i, (E i).topLoop _ _ l⟩) :=
  (D.nestGlue E C).trans
    (D.nestGlue_inl E C (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, l, rfl, rfl⟩)))))
    (D.nestGlue_port E C i (Sum.inr (Sum.inr l)))

variable (hE : ∀ i P q, ((E i).smoothing P).pair q = (E i).smoothingPair P q)

/-- A closed curve of the nested picture at the bottom lies on the component of the places of
the marked points on its curve. -/
theorem nestGlue_botLoop_nestCurveLoop
    (c : (D.SubstLoop fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram) ⊕
      (Σ i, (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram))
    {w : NestEnd ι ks k κ ls} (hw : Quotient.mk _ w = nestLoopClass D E O c) :
    (D.nestGlue E C).r (Sum.inl (D.botLoop _ _ (nestCurveLoop D E O c)))
      (D.nestEndPlace E O O' w) := by
  rcases c with γ | ⟨i, γ⟩
  · have h1 := D.nestGlue_nestEndPlace_of_nestCurve E C (Quotient.exact hw)
    refine (D.nestGlue E C).symm ((D.nestGlue E C).trans h1 ((D.nestGlue E C).symm ?_))
    exact (D.nestGlue E C).trans
      (D.nestGlue_inl E C (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨γ, _, Quotient.out_eq γ.1, rfl, rfl⟩))))))
      ((D.nestGlue E C).symm (D.nestGlue_nestEndPlace_outerIncl E C _))
  · have h1 := D.nestGlue_nestEndPlace_of_nestCurve E C (Quotient.exact hw)
    refine (D.nestGlue E C).symm ((D.nestGlue E C).trans h1 ((D.nestGlue E C).symm ?_))
    rw [nestEndPlace_innerIncl]
    exact (D.nestGlue E C).trans (D.nestGlue_botLoop_inner E C i _)
      (D.nestGlue_inr E C ((E i).mapGlue_botLoop_seamVertex _ γ (Quotient.out_eq γ.1)))

/-- A closed curve of the nested picture at the top lies on the component of the places of the
marked points on its curve. -/
theorem nestGlue_topLoop_nestCurveLoop
    (c : (D.SubstLoop fun i => ((E i).smoothing fun j => O' ⟨i, j⟩).toArcDiagram) ⊕
      (Σ i, (E i).SubstLoop fun j => (O' ⟨i, j⟩).toArcDiagram))
    {w : NestEnd ι ks k κ ls} (hw : Quotient.mk _ w = nestLoopClass D E O' c) :
    (D.nestGlue E C).r (Sum.inl (D.topLoop _ _ (nestCurveLoop D E O' c)))
      (D.nestEndPlace E O O' w) := by
  rcases c with γ | ⟨i, γ⟩
  · have h1 := D.nestGlue_nestEndPlace_of_nestCurve' E C (Quotient.exact hw)
    refine (D.nestGlue E C).symm ((D.nestGlue E C).trans h1 ((D.nestGlue E C).symm ?_))
    exact (D.nestGlue E C).trans
      (D.nestGlue_inl E C (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨γ, _, Quotient.out_eq γ.1, rfl, rfl⟩)))))))
      ((D.nestGlue E C).symm (D.nestGlue_nestEndPlace_outerIncl E C _))
  · have h1 := D.nestGlue_nestEndPlace_of_nestCurve' E C (Quotient.exact hw)
    refine (D.nestGlue E C).symm ((D.nestGlue E C).trans h1 ((D.nestGlue E C).symm ?_))
    rw [nestEndPlace_innerIncl]
    exact (D.nestGlue E C).trans (D.nestGlue_topLoop_inner E C i _)
      (D.nestGlue_inr E C ((E i).mapGlue_topLoop_seamVertex _ γ (Quotient.out_eq γ.1)))

end Nest

section Compare

variable (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
  {O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)} (C : ∀ x, Cobordism (O x) (O' x))
  (hE : ∀ i P q, ((E i).smoothing P).pair q = (E i).smoothingPair P q)

omit [DecidableEq ι] in
include hE in
/-- A marked point on a closed curve of the nested smoothing lies on the curve of that closed
curve. -/
theorem mk_outerIncl_eq_nestLoopClass (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2))
    {γ : D.SubstLoop fun i => ((E i).smoothing fun j => O ⟨i, j⟩).toArcDiagram}
    {z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)} (hz : Quotient.mk _ z = γ.1) :
    Quotient.mk (nestCurve D E O) (outerIncl z) = nestLoopClass D E O (Sum.inl γ) :=
  (mk_eq_nestLoopClass_iff D E O hE _ _).2 (by
    rw [nestClass_outerIncl D E O hE, hz]
    rfl)

omit [DecidableEq ι] in
include hE in
/-- A marked point on a closed curve of the smoothing placed into a hole lies on the curve of
that closed curve. -/
theorem mk_innerIncl_eq_nestLoopClass (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) {i : ι}
    {γ : (E i).SubstLoop fun j => (O ⟨i, j⟩).toArcDiagram}
    {z : SubstEnd (κ i) (ls i) (ks i) (fun _ => Fin 0) (fun _ j => j.elim0)}
    (hz : Quotient.mk _ z = γ.1) :
    Quotient.mk (nestCurve D E O) (innerIncl i z) = nestLoopClass D E O (Sum.inr ⟨i, γ⟩) :=
  (mk_eq_nestLoopClass_iff D E O hE _ _).2 (by
    rw [nestClass_innerIncl]
    exact innerClass_of_mk_eq D E O i hz)

/-- A marked point on a closed curve of the smoothing obtained from the substituted diagram lies
on the curve of that closed curve. -/
theorem mk_flatIncl_eq_flatLoopClass (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2))
    {γ : (D.subst E).SubstLoop fun x => (O x).toArcDiagram}
    {z : SubstEnd (Σ i, κ i) (fun x => ls x.1 x.2) k (fun _ => Fin 0) (fun _ i => i.elim0)}
    (hz : Quotient.mk _ z = γ.1) :
    Quotient.mk (nestCurve D E O) (flatIncl z) = flatLoopClass D E O (Sum.inl γ) :=
  (mk_eq_flatLoopClass_iff D E O _ _).2 (by
    rw [flatClass_flatIncl, hz]
    rfl)

/-- A marked point on a closed curve made of arcs of `D` and of the `E i` lies on the curve of
that closed curve. -/
theorem mk_inl_eq_flatLoopClass (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2))
    {γ : SubstLoop D E} {z : SubstEnd ι ks k κ ls} (hz : Quotient.mk _ z = γ.1) :
    Quotient.mk (nestCurve D E O) (Sum.inl z) = flatLoopClass D E O (Sum.inr γ) :=
  (mk_eq_flatLoopClass_iff D E O _ _).2 (flatClass_inl_of_mk_eq D E O hz)

/-- The place, of the surface for the substituted diagram, of a port of the cobordism in the hole
`i` of `D`. -/
noncomputable def holeToFlat (O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) (i : ι) :
    Port ((E i).smoothing fun j => O ⟨i, j⟩) ((E i).smoothing fun j => O' ⟨i, j⟩) →
      (D.subst E).MapVertex O O'
  | Sum.inl q => substVertex D E O O' (Sum.inr ⟨i, Sum.inl q⟩)
  | Sum.inr (Sum.inl l) =>
    (D.subst E).botLoop O O' (nestLoopEquiv D E O hE (Sum.inr (Sum.inl ⟨i, l⟩)))
  | Sum.inr (Sum.inr l) =>
    (D.subst E).topLoop O O' (nestLoopEquiv D E O' hE (Sum.inr (Sum.inl ⟨i, l⟩)))

/-- The place, of the surface for the substituted diagram, of a place of the surface obtained in
two stages. -/
noncomputable def nestToFlatVertex (O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) :
    D.NestVertex E O O' → (D.subst E).MapVertex O O'
  | Sum.inl (Sum.inl x) => (D.subst E).outPort O O'
      (Sum.map id (Sum.map (nestLoopEquiv D E O hE) (nestLoopEquiv D E O' hE)) x)
  | Sum.inl (Sum.inr ⟨i, p⟩) => holeToFlat D E hE O O' i p
  | Sum.inr ⟨i, Sum.inl p⟩ => holeToFlat D E hE O O' i p
  | Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩ => (D.subst E).holePort O O' ⟨i, j⟩ p

/-- The place of the vertical line over a marked point of `D`. -/
theorem mapGlue_nestToFlatVertex_endVertex (x : ArcEnd ι ks k) :
    ((D.subst E).mapGlue C).r (nestToFlatVertex D E hE O O' (Sum.inl (D.endVertex _ _ x)))
      (substVertex D E O O' (Sum.inl x)) := by
  rcases x with q | ⟨i, p⟩
  · exact ((D.subst E).mapGlue C).symm (mapGlue_substVertex_substIncl D E C (Sum.inl q))
  · exact mapGlue_substVertex_of_curveSetoid D E C
      (curveSetoid_apply_b (substArc_involutive D E) substSeam_involutive
        (Sum.inr ⟨i, Sum.inl p⟩))

/-- The place of the vertical line over a marked point of the nested smoothing. -/
theorem mapGlue_nestToFlatVertex_seamVertex
    (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    ((D.subst E).mapGlue C).r (nestToFlatVertex D E hE O O' (Sum.inl (D.seamVertex _ _ z)))
      (nestEndVertex D E O O' (outerIncl z)) := by
  rcases z with x | ⟨i, p | y⟩
  · exact mapGlue_nestToFlatVertex_endVertex D E C hE x
  · exact ((D.subst E).mapGlue C).refl _
  · exact y.1.elim0

/-- The place of the vertical line over a marked point of `E i`. -/
theorem mapGlue_nestToFlatVertex_inner_endVertex (i : ι) (x : ArcEnd (κ i) (ls i) (ks i)) :
    ((D.subst E).mapGlue C).r
      (nestToFlatVertex D E hE O O' (Sum.inr ⟨i, (E i).endVertex _ _ x⟩))
      (substVertex D E O O' (Sum.inr ⟨i, x⟩)) := by
  rcases x with q | ⟨j, p⟩
  · exact ((D.subst E).mapGlue C).refl _
  · exact ((D.subst E).mapGlue C).symm
      (mapGlue_substVertex_substIncl D E C (Sum.inr ⟨⟨i, j⟩, p⟩))

/-- The place of the vertical line over a marked point of the smoothing placed into a hole. -/
theorem mapGlue_nestToFlatVertex_inner_seamVertex (i : ι)
    (z : SubstEnd (κ i) (ls i) (ks i) (fun _ => Fin 0) (fun _ j => j.elim0)) :
    ((D.subst E).mapGlue C).r
      (nestToFlatVertex D E hE O O' (Sum.inr ⟨i, (E i).seamVertex _ _ z⟩))
      (nestEndVertex D E O O' (innerIncl i z)) := by
  rcases z with x | ⟨j, p | y⟩
  · exact mapGlue_nestToFlatVertex_inner_endVertex D E C hE i x
  · exact ((D.subst E).mapGlue C).refl _
  · exact y.1.elim0

/-- Adjacent places of the surface obtained in two stages have places on one component of the
surface for the substituted diagram. -/
theorem mapGlue_nestToFlatVertex_of_nestGlueAdj
    (hD : ∀ P q, (D.smoothing P).pair q = D.smoothingPair P q)
    (hDE : ∀ P q, ((D.subst E).smoothing P).pair q = (D.subst E).smoothingPair P q)
    {u v : D.NestVertex E O O'} (h : D.nestGlueAdj E C u v) :
    ((D.subst E).mapGlue C).r (nestToFlatVertex D E hE O O' u)
      (nestToFlatVertex D E hE O O' v) := by
  rcases h with ⟨x, y, rfl, rfl, hT⟩ | ⟨i, w, w', rfl, rfl, hR⟩ | ⟨i, p, rfl, rfl⟩
  · rcases hT with ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ |
      ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
    · exact ((D.subst E).mapGlue C).trans (mapGlue_nestToFlatVertex_endVertex D E C hE x)
        (((D.subst E).mapGlue C).trans
          (mapGlue_substVertex_of_curveSetoid D E C (curveSetoid_apply_a _ _ (Sum.inl x)))
          (((D.subst E).mapGlue C).symm
            (mapGlue_nestToFlatVertex_endVertex D E C hE (D.pair x))))
    · exact (D.subst E).mapGlue_botLoop_topLoop C _
    · exact ((D.subst E).mapGlue C).refl _
    · exact ((D.subst E).mapGlue C).refl _
    · have h1 := mapGlue_botLoop_flatCurveLoop D E C (curveLoopEquiv D E O hE (Sum.inl γ))
        (w := outerIncl z) (by
          rw [flatLoopClass_curveLoopEquiv]
          exact mk_outerIncl_eq_nestLoopClass D E hE O hz)
      exact ((D.subst E).mapGlue C).trans h1 (((D.subst E).mapGlue C).symm
        (mapGlue_nestToFlatVertex_seamVertex D E C hE z))
    · have h1 := mapGlue_topLoop_flatCurveLoop D E C (curveLoopEquiv D E O' hE (Sum.inl γ))
        (w := outerIncl z) (by
          rw [flatLoopClass_curveLoopEquiv]
          exact mk_outerIncl_eq_nestLoopClass D E hE O' hz)
      exact ((D.subst E).mapGlue C).trans h1 (((D.subst E).mapGlue C).symm
        (mapGlue_nestToFlatVertex_seamVertex D E C hE z))
    · have h1 := (D.subst E).mapGlue_outPort_pair C q
      rw [nestedSmoothing_pair D E O hE hD hDE q] at h1
      exact h1
    · have h1 := (D.subst E).mapGlue_outPort_pair' C q
      rw [nestedSmoothing_pair D E O' hE hD hDE q] at h1
      exact h1
  · rcases hR with ⟨j, p, p', rfl, rfl, hp⟩ | ⟨x, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨j, l, rfl, rfl⟩ |
      ⟨j, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
    · exact (D.subst E).mapGlue_holePort C ⟨i, j⟩ hp
    · exact ((D.subst E).mapGlue C).trans
        (mapGlue_nestToFlatVertex_inner_endVertex D E C hE i x)
        (((D.subst E).mapGlue C).trans
          (mapGlue_substVertex_of_curveSetoid D E C
            (curveSetoid_apply_a (substArc_involutive D E) substSeam_involutive
              (Sum.inr ⟨i, x⟩)))
          (((D.subst E).mapGlue C).symm
            (mapGlue_nestToFlatVertex_inner_endVertex D E C hE i ((E i).pair x))))
    · exact (D.subst E).mapGlue_botLoop_topLoop C _
    · exact (D.subst E).mapGlue_botLoop_holePort C ⟨i, j⟩ l
    · exact (D.subst E).mapGlue_topLoop_holePort C ⟨i, j⟩ l
    · have h1 := mapGlue_botLoop_flatCurveLoop D E C (curveLoopEquiv D E O hE (Sum.inr ⟨i, γ⟩))
        (w := innerIncl i z) (by
          rw [flatLoopClass_curveLoopEquiv]
          exact mk_innerIncl_eq_nestLoopClass D E hE O hz)
      exact ((D.subst E).mapGlue C).trans h1 (((D.subst E).mapGlue C).symm
        (mapGlue_nestToFlatVertex_inner_seamVertex D E C hE i z))
    · have h1 := mapGlue_topLoop_flatCurveLoop D E C (curveLoopEquiv D E O' hE (Sum.inr ⟨i, γ⟩))
        (w := innerIncl i z) (by
          rw [flatLoopClass_curveLoopEquiv]
          exact mk_innerIncl_eq_nestLoopClass D E hE O' hz)
      exact ((D.subst E).mapGlue C).trans h1 (((D.subst E).mapGlue C).symm
        (mapGlue_nestToFlatVertex_inner_seamVertex D E C hE i z))
    · have h1 := nestCurve_innerIncl_of_curve D E O i
        ((E i).curveSetoid_smoothingPair (fun j => O ⟨i, j⟩) q)
      rw [← hE] at h1
      exact mapGlue_nestEndVertex_of_nestCurve D E C h1
    · have h1 := nestCurve_innerIncl_of_curve D E O' i
        ((E i).curveSetoid_smoothingPair (fun j => O' ⟨i, j⟩) q)
      rw [← hE] at h1
      exact mapGlue_nestEndVertex_of_nestCurve' D E C h1
  · exact ((D.subst E).mapGlue C).refl _

/-- The place, of the surface obtained in two stages, of a place of the surface for the
substituted diagram. -/
noncomputable def flatToNestVertex (O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) :
    (D.subst E).MapVertex O O' → D.NestVertex E O O'
  | Sum.inl x => Sum.inl (D.outPort _ _
      (Sum.map id (Sum.map (nestLoopEquiv D E O hE).symm (nestLoopEquiv D E O' hE).symm) x))
  | Sum.inr ⟨⟨i, j⟩, p⟩ => Sum.inr ⟨i, (E i).holePort _ _ j p⟩

/-- The place of the vertical line over a marked point of the substituted diagram. -/
theorem flatToNestVertex_endVertex (x : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k) :
    flatToNestVertex D E hE O O' ((D.subst E).endVertex O O' x) =
      D.nestEndPlace E O O' (Sum.inl (substIncl x)) := by
  rcases x with q | ⟨⟨i, j⟩, p⟩ <;> rfl

/-- The place of the vertical line over a marked point of the smoothing obtained from the
substituted diagram. -/
theorem flatToNestVertex_seamVertex
    (z : SubstEnd (Σ i, κ i) (fun x => ls x.1 x.2) k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    flatToNestVertex D E hE O O' ((D.subst E).seamVertex O O' z) =
      D.nestEndPlace E O O' (flatIncl z) := by
  rcases z with x | ⟨⟨i, j⟩, p | y⟩
  · exact flatToNestVertex_endVertex D E hE x
  · rfl
  · exact y.1.elim0

/-- The place of a marked point of `D` or of the `E i`, carried to the surface for the
substituted diagram and back, lies on the component of its vertical line. -/
theorem nestGlue_flatToNestVertex_substVertex (z : SubstEnd ι ks k κ ls) :
    (D.nestGlue E C).r (flatToNestVertex D E hE O O' (substVertex D E O O' z))
      (D.nestEndPlace E O O' (Sum.inl z)) := by
  rcases hz : substEndOf D E z with x | γ
  · have h1 : substVertex D E O O' z = (D.subst E).endVertex O O' x := by
      unfold substVertex
      rw [hz]
      rfl
    rw [h1, flatToNestVertex_endVertex]
    exact D.nestGlue_nestEndPlace_of_nestCurve E C ((nestCurve D E O).symm
      (nestCurve_inl_of_curveSetoid D E O (curveSetoid_of_substEndOf_eq_inl D E hz)))
  · have h1 : substVertex D E O O' z =
        (D.subst E).botLoop O O' (Sum.inl (substLoopsEquiv D E (Sum.inr (Sum.inr γ)))) := by
      unfold substVertex
      rw [hz]
      rfl
    rw [h1]
    change (D.nestGlue E C).r (Sum.inl (D.botLoop _ _ (countToNestLoop D E O hE
      ((substLoopsEquiv D E).symm (substLoopsEquiv D E (Sum.inr (Sum.inr γ))))))) _
    rw [Equiv.symm_apply_apply]
    exact D.nestGlue_botLoop_nestCurveLoop E C ((curveLoopEquiv D E O hE).symm (Sum.inr γ)) (by
      rw [← flatLoopClass_curveLoopEquiv D E O hE, Equiv.apply_symm_apply]
      exact mk_inl_eq_flatLoopClass D E O ((substEndOf_eq_inr_iff D E).1 hz))

/-- Adjacent places of the surface for the substituted diagram have places on one component of
the surface obtained in two stages. -/
theorem nestGlue_flatToNestVertex_of_mapAdj
    (hD : ∀ P q, (D.smoothing P).pair q = D.smoothingPair P q)
    (hDE : ∀ P q, ((D.subst E).smoothing P).pair q = (D.subst E).smoothingPair P q)
    {u v : (D.subst E).MapVertex O O'} (h : (D.subst E).mapAdj C u v) :
    (D.nestGlue E C).r (flatToNestVertex D E hE O O' u) (flatToNestVertex D E hE O O' v) := by
  rcases h with ⟨⟨i, j⟩, p, p', rfl, rfl, hp⟩ | ⟨x, rfl, rfl⟩ | ⟨n, rfl, rfl⟩ |
    ⟨⟨i, j⟩, l, rfl, rfl⟩ | ⟨⟨i, j⟩, l, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ | ⟨γ, z, hz, rfl, rfl⟩ |
    ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩
  · exact D.nestGlue_inr E C ((E i).mapGlue_holePort _ j hp)
  · rw [flatToNestVertex_endVertex, flatToNestVertex_endVertex, substIncl_subst_pair]
    exact D.nestGlue_nestEndPlace_of_nestCurve E C (nestCurve_inl_of_curveSetoid D E O
      (curveSetoid_through _ _ (substSeam_substIncl x)))
  · change (D.nestGlue E C).r
      (Sum.inl (D.botLoop _ _ (countToNestLoop D E O hE ((substLoopsEquiv D E).symm n))))
      (Sum.inl (D.topLoop _ _ (countToNestLoop D E O' hE ((substLoopsEquiv D E).symm n))))
    rcases (substLoopsEquiv D E).symm n with l | ⟨i, m⟩ | γ
    · exact D.nestGlue_inl E C (Or.inr (Or.inl ⟨l, rfl, rfl⟩))
    · exact (D.nestGlue E C).trans (D.nestGlue_botLoop_inner E C i (Sum.inl m))
        ((D.nestGlue E C).trans (D.nestGlue_inr E C ((E i).mapGlue_botLoop_topLoop _ m))
          ((D.nestGlue E C).symm (D.nestGlue_topLoop_inner E C i (Sum.inl m))))
    · have hb := D.nestGlue_botLoop_nestCurveLoop E C
        ((curveLoopEquiv D E O hE).symm (Sum.inr γ)) (w := Sum.inl γ.1.out) (by
          rw [← flatLoopClass_curveLoopEquiv D E O hE, Equiv.apply_symm_apply]
          exact mk_inl_eq_flatLoopClass D E O (Quotient.out_eq _))
      have ht := D.nestGlue_topLoop_nestCurveLoop E C
        ((curveLoopEquiv D E O' hE).symm (Sum.inr γ)) (w := Sum.inl γ.1.out) (by
          rw [← flatLoopClass_curveLoopEquiv D E O' hE, Equiv.apply_symm_apply]
          exact mk_inl_eq_flatLoopClass D E O' (Quotient.out_eq _))
      exact (D.nestGlue E C).trans hb ((D.nestGlue E C).symm ht)
  · exact (D.nestGlue E C).trans (D.nestGlue_botLoop_inner E C i (Sum.inr (Sum.inl ⟨j, l⟩)))
      (D.nestGlue_inr E C ((E i).mapGlue_botLoop_holePort (fun j => C ⟨i, j⟩) j l))
  · exact (D.nestGlue E C).trans (D.nestGlue_topLoop_inner E C i (Sum.inr (Sum.inl ⟨j, l⟩)))
      (D.nestGlue_inr E C ((E i).mapGlue_topLoop_holePort (fun j => C ⟨i, j⟩) j l))
  · rw [flatToNestVertex_seamVertex]
    exact D.nestGlue_botLoop_nestCurveLoop E C ((curveLoopEquiv D E O hE).symm (Sum.inl γ)) (by
      rw [← flatLoopClass_curveLoopEquiv D E O hE, Equiv.apply_symm_apply]
      exact mk_flatIncl_eq_flatLoopClass D E O hz)
  · rw [flatToNestVertex_seamVertex]
    exact D.nestGlue_topLoop_nestCurveLoop E C ((curveLoopEquiv D E O' hE).symm (Sum.inl γ)) (by
      rw [← flatLoopClass_curveLoopEquiv D E O' hE, Equiv.apply_symm_apply]
      exact mk_flatIncl_eq_flatLoopClass D E O' hz)
  · change (D.nestGlue E C).r (Sum.inl (D.outPort _ _ (Sum.inl q)))
      (Sum.inl (D.outPort _ _ (Sum.inl (((D.subst E).smoothing O).pair q))))
    rw [nestedSmoothing_pair D E O hE hD hDE q]
    exact D.nestGlue_inl E C (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨q, rfl, rfl⟩)))))))
  · change (D.nestGlue E C).r (Sum.inl (D.outPort _ _ (Sum.inl q)))
      (Sum.inl (D.outPort _ _ (Sum.inl (((D.subst E).smoothing O').pair q))))
    rw [nestedSmoothing_pair D E O' hE hD hDE q]
    exact D.nestGlue_inl E C (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨q, rfl, rfl⟩)))))))

/-- The place of a port of the cobordism in a hole of `D`, carried to the surface for the
substituted diagram and back, lies on the component of that port. -/
theorem nestGlue_flatToNestVertex_holeToFlat (i : ι)
    (p : Port ((E i).smoothing fun j => O ⟨i, j⟩) ((E i).smoothing fun j => O' ⟨i, j⟩)) :
    (D.nestGlue E C).r (flatToNestVertex D E hE O O' (holeToFlat D E hE O O' i p))
      (Sum.inr ⟨i, (E i).outPort _ _ p⟩) := by
  rcases p with q | l | l
  · exact nestGlue_flatToNestVertex_substVertex D E C hE (Sum.inr ⟨i, Sum.inl q⟩)
  · have h1 : flatToNestVertex D E hE O O' (holeToFlat D E hE O O' i (Sum.inr (Sum.inl l))) =
        Sum.inl (D.botLoop _ _ (Sum.inr (Sum.inl ⟨i, l⟩))) :=
      congrArg (fun y => (Sum.inl (Sum.inl (Sum.inr (Sum.inl y))) : D.NestVertex E O O'))
        (Equiv.symm_apply_apply (nestLoopEquiv D E O hE) (Sum.inr (Sum.inl ⟨i, l⟩)))
    rw [h1]
    exact D.nestGlue_botLoop_inner E C i l
  · have h1 : flatToNestVertex D E hE O O' (holeToFlat D E hE O O' i (Sum.inr (Sum.inr l))) =
        Sum.inl (D.topLoop _ _ (Sum.inr (Sum.inl ⟨i, l⟩))) :=
      congrArg (fun y => (Sum.inl (Sum.inl (Sum.inr (Sum.inr y))) : D.NestVertex E O O'))
        (Equiv.symm_apply_apply (nestLoopEquiv D E O' hE) (Sum.inr (Sum.inl ⟨i, l⟩)))
    rw [h1]
    exact D.nestGlue_topLoop_inner E C i l

/-- A place of the surface obtained in two stages, carried to the surface for the substituted
diagram and back, lies on its own component. -/
theorem nestGlue_flatToNestVertex_nestToFlatVertex (u : D.NestVertex E O O') :
    (D.nestGlue E C).r (flatToNestVertex D E hE O O' (nestToFlatVertex D E hE O O' u)) u := by
  rcases u with (x | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩
  · have h1 : flatToNestVertex D E hE O O' (nestToFlatVertex D E hE O O' (Sum.inl (Sum.inl x))) =
        Sum.inl (Sum.inl x) := by
      rcases x with q | l | l
      · rfl
      · exact congrArg (fun y => (Sum.inl (Sum.inl (Sum.inr (Sum.inl y))) : D.NestVertex E O O'))
          (Equiv.symm_apply_apply (nestLoopEquiv D E O hE) l)
      · exact congrArg (fun y => (Sum.inl (Sum.inl (Sum.inr (Sum.inr y))) : D.NestVertex E O O'))
          (Equiv.symm_apply_apply (nestLoopEquiv D E O' hE) l)
    exact Eq.mpr (congrArg (fun y => (D.nestGlue E C).r y (Sum.inl (Sum.inl x))) h1)
      ((D.nestGlue E C).refl _)
  · exact (D.nestGlue E C).trans (nestGlue_flatToNestVertex_holeToFlat D E C hE i p)
      ((D.nestGlue E C).symm (D.nestGlue_port E C i p))
  · exact nestGlue_flatToNestVertex_holeToFlat D E C hE i p
  · exact (D.nestGlue E C).refl _

/-- **Gluing in two stages and gluing at once.**  Two places of the surface obtained by placing
cobordisms into the holes of the `E i` and the results into the holes of `D` lie on one component
exactly when their places in the surface for the substituted diagram do. -/
theorem nestGlue_iff_mapGlue (hD : ∀ P q, (D.smoothing P).pair q = D.smoothingPair P q)
    (hDE : ∀ P q, ((D.subst E).smoothing P).pair q = (D.subst E).smoothingPair P q)
    (u v : D.NestVertex E O O') :
    (D.nestGlue E C).r u v ↔
      ((D.subst E).mapGlue C).r (nestToFlatVertex D E hE O O' u)
        (nestToFlatVertex D E hE O O' v) := by
  constructor
  · intro h
    exact Relation.EqvGen.map_of_forall (nestToFlatVertex D E hE O O')
      (fun _ _ h => mapGlue_nestToFlatVertex_of_nestGlueAdj D E C hE hD hDE h) h
  · intro h
    have h1 := Relation.EqvGen.map_of_forall (flatToNestVertex D E hE O O')
      (fun _ _ h => nestGlue_flatToNestVertex_of_mapAdj D E C hE hD hDE h) h
    exact (D.nestGlue E C).trans
      ((D.nestGlue E C).symm (nestGlue_flatToNestVertex_nestToFlatVertex D E C hE u))
      ((D.nestGlue E C).trans h1 (nestGlue_flatToNestVertex_nestToFlatVertex D E C hE v))

end Compare

section Final

variable (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
  {O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)} (C : ∀ x, Cobordism (O x) (O' x))
  (hE : ∀ i P q, ((E i).smoothing P).pair q = (E i).smoothingPair P q)

/-- The adjacency of the surface obtained by placing into the holes of `D` the cobordisms made of
the `E i` is the second stage of a gluing in two stages, the first stage gluing the surface for
every `E i`. -/
theorem mapAdj_nested_eq_stageRel :
    D.mapAdj (fun i => (E i).map fun j => C ⟨i, j⟩) =
      Relation.stageRel
        (D.mapAdjRest (fun i => (E i).smoothing fun j => O ⟨i, j⟩)
          (fun i => (E i).smoothing fun j => O' ⟨i, j⟩))
        (fun i => (E i).mapAdj fun j => C ⟨i, j⟩)
        (fun i => (E i).outPort (fun j => O ⟨i, j⟩) (fun j => O' ⟨i, j⟩))
        (fun i => D.holePort (fun i => (E i).smoothing fun j => O ⟨i, j⟩)
          (fun i => (E i).smoothing fun j => O' ⟨i, j⟩) i) := by
  funext u v
  exact propext or_comm

/-- The components of the surface obtained by placing into the holes of `D` the cobordisms made
of the `E i` are those of the surface obtained in two stages. -/
theorem mapGlue_nested_iff_nestGlue
    (u v : D.MapVertex (fun i => (E i).smoothing fun j => O ⟨i, j⟩)
      (fun i => (E i).smoothing fun j => O' ⟨i, j⟩)) :
    (D.mapGlue fun i => (E i).map fun j => C ⟨i, j⟩).r u v ↔
      (D.nestGlue E C).r (Sum.inl u) (Sum.inl v) := by
  change Relation.EqvGen (D.mapAdj fun i => (E i).map fun j => C ⟨i, j⟩) u v ↔ _
  rw [mapAdj_nested_eq_stageRel]
  exact Relation.eqvGen_twoStage_iff _ _ _ _ u v

/-- A place of the surface for `E i` lies on the component of a place of the surface for `D`
exactly when it is joined, in the surface for `E i`, to a port of the cobordism in the hole `i`
which lies on that component. -/
theorem nestGlue_inr_inl_iff (i : ι)
    (w : (E i).MapVertex (fun j => O ⟨i, j⟩) (fun j => O' ⟨i, j⟩))
    (a : D.MapVertex (fun i => (E i).smoothing fun j => O ⟨i, j⟩)
      (fun i => (E i).smoothing fun j => O' ⟨i, j⟩)) :
    (D.nestGlue E C).r (Sum.inr ⟨i, w⟩) (Sum.inl a) ↔
      ∃ p, ((E i).mapGlue fun j => C ⟨i, j⟩).r ((E i).outPort _ _ p) w ∧
        (D.mapGlue fun i => (E i).map fun j => C ⟨i, j⟩).r (D.holePort _ _ i p) a := by
  have h := Relation.eqvGen_totalRel_inr_inl_iff
    (D.mapAdjRest (fun i => (E i).smoothing fun j => O ⟨i, j⟩)
      (fun i => (E i).smoothing fun j => O' ⟨i, j⟩))
    (fun i => (E i).mapAdj fun j => C ⟨i, j⟩)
    (fun i => (E i).outPort (fun j => O ⟨i, j⟩) (fun j => O' ⟨i, j⟩))
    (fun i => D.holePort (fun i => (E i).smoothing fun j => O ⟨i, j⟩)
      (fun i => (E i).smoothing fun j => O' ⟨i, j⟩) i) w a
  rw [← mapAdj_nested_eq_stageRel D E C] at h
  exact h

/-- The components of the cobordism obtained in two stages are those of the cobordism obtained
from the substituted diagram, after the renaming of the loops. -/
theorem nestedMap_rel_iff (hD : ∀ P q, (D.smoothing P).pair q = D.smoothingPair P q)
    (hDE : ∀ P q, ((D.subst E).smoothing P).pair q = (D.subst E).smoothingPair P q)
    (x y : Port (D.nestedSmoothing E O) (D.nestedSmoothing E O')) :
    (D.nestedMap E C).rel.r x y ↔
      ((D.subst E).map C).rel.r
        (Sum.map id (Sum.map (nestLoopEquiv D E O hE) (nestLoopEquiv D E O' hE)) x)
        (Sum.map id (Sum.map (nestLoopEquiv D E O hE) (nestLoopEquiv D E O' hE)) y) := by
  change (D.mapGlue fun i => (E i).map fun j => C ⟨i, j⟩).r (D.outPort _ _ x)
    (D.outPort _ _ y) ↔ _
  rw [mapGlue_nested_iff_nestGlue, nestGlue_iff_mapGlue D E C hE hD hDE]
  exact Iff.rfl

/-- The closed components of the cobordism obtained in two stages are those of the cobordism
obtained from the substituted diagram. -/
theorem nestedMap_closed : (D.nestedMap E C).closed = ((D.subst E).map C).closed := by
  change ∑ i, ∑ j, (C ⟨i, j⟩).closed = ∑ y : Σ i, κ i, (C y).closed
  rw [Fintype.sum_sigma]

/-- The weights of the components of the cobordism obtained in two stages are those of the
cobordism obtained from the substituted diagram, after the renaming of the loops. -/
theorem nestedMap_weight (t : ArcEnd ι ks k → Bool) (ht : D.IsCheckerboard t)
    (u : ∀ i, ArcEnd (κ i) (ls i) (ks i) → Bool) (hu : ∀ i, (E i).IsCheckerboard (u i))
    (v : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k → Bool) (hv : (D.subst E).IsCheckerboard v)
    (hD : ∀ P q, (D.smoothing P).pair q = D.smoothingPair P q)
    (hDE : ∀ P q, ((D.subst E).smoothing P).pair q = (D.subst E).smoothingPair P q)
    (x : Port (D.nestedSmoothing E O) (D.nestedSmoothing E O')) :
    (D.nestedMap E C).weight x = ((D.subst E).map C).weight
      (Sum.map id (Sum.map (nestLoopEquiv D E O hE) (nestLoopEquiv D E O' hE)) x) := by
  classical
  rw [weight_map (D.subst E) v hv (hDE O) (hDE O') C]
  have h1 : (D.nestedMap E C).weight x =
      D.mapWeight (fun i => (E i).map fun j => C ⟨i, j⟩)
        (D.mapCls (fun i => (E i).map fun j => C ⟨i, j⟩) (D.outPort _ _ x)) :=
    weight_map D t ht (hD _) (hD _) (fun i => (E i).map fun j => C ⟨i, j⟩) x
  rw [h1]
  change ∑ i, ((E i).map fun j => C ⟨i, j⟩).weightIn (Finset.univ.filter fun p =>
      D.holePort _ _ i p ∈ D.mapCls (fun i => (E i).map fun j => C ⟨i, j⟩) (D.outPort _ _ x)) =
    ∑ y : Σ i, κ i, (C y).weightIn (Finset.univ.filter fun p =>
      (D.subst E).holePort O O' y p ∈ (D.subst E).mapCls C ((D.subst E).outPort O O'
        (Sum.map id (Sum.map (nestLoopEquiv D E O hE) (nestLoopEquiv D E O' hE)) x)))
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine weightIn_map (E i) (fun j => C ⟨i, j⟩)
    (fun y => weight_map (E i) (u i) (hu i) (hE i _) (hE i _) _ y) _
    (fun j => Finset.univ.filter fun p =>
      (D.subst E).holePort O O' ⟨i, j⟩ p ∈ (D.subst E).mapCls C ((D.subst E).outPort O O'
        (Sum.map id (Sum.map (nestLoopEquiv D E O hE) (nestLoopEquiv D E O' hE)) x)))
    (fun j p => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_mapCls]
  have h2 := nestGlue_iff_mapGlue D E C hE hD hDE (Sum.inr ⟨i, (E i).holePort _ _ j p⟩)
    (Sum.inl (D.outPort _ _ x))
  have h3 := nestGlue_inr_inl_iff D E C i ((E i).holePort _ _ j p) (D.outPort _ _ x)
  constructor
  · intro h
    obtain ⟨y, hy1, hy2⟩ := h3.1 (h2.2 (((D.subst E).mapGlue C).symm h))
    exact ⟨y, (D.mapGlue _).symm hy2, hy1⟩
  · rintro ⟨y, hy1, hy2⟩
    exact ((D.subst E).mapGlue C).symm (h2.1 (h3.2 ⟨y, hy2, (D.mapGlue _).symm hy1⟩))

/-- The nested smoothing and the smoothing obtained from the substituted diagram differ by a
renaming of their loops. -/
noncomputable def nestIso (hD : ∀ P q, (D.smoothing P).pair q = D.smoothingPair P q)
    (hDE : ∀ P q, ((D.subst E).smoothing P).pair q = (D.subst E).smoothingPair P q)
    (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) :
    (D.nestedSmoothing E O).Iso ((D.subst E).smoothing O) :=
  ⟨fun q => (nestedSmoothing_pair D E O hE hD hDE q).symm, nestLoopEquiv D E O hE⟩

/-- **Planar composition is associative on cobordisms**, up to the renaming of the closed curves:
placing cobordisms into the holes of `D.subst E` is, through isomorphisms `ρ O` natural in the
cobordisms, the same as placing them into the holes of the `E i` and the results into the holes
of `D`. -/
theorem exists_subst_map_iso_of (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (t : ArcEnd ι ks k → Bool) (ht : D.IsCheckerboard t)
    (u : ∀ i, ArcEnd (κ i) (ls i) (ks i) → Bool) (hu : ∀ i, (E i).IsCheckerboard (u i))
    (v : ArcEnd (Σ i, κ i) (fun x => ls x.1 x.2) k → Bool) (hv : (D.subst E).IsCheckerboard v)
    (hD : ∀ (P : ∀ i, Smoothing (ks i)) (q : Fin k), (D.smoothing P).pair q = D.smoothingPair P q)
    (hE : ∀ (i : ι) (P : ∀ j, Smoothing (ls i j)) (q : Fin (ks i)),
      ((E i).smoothing P).pair q = (E i).smoothingPair P q)
    (hDE : ∀ (P : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) (q : Fin k),
      ((D.subst E).smoothing P).pair q = (D.subst E).smoothingPair P q) :
    ∃ (ρ : ∀ O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2),
        Cobordism (D.nestedSmoothing E O) ((D.subst E).smoothing O))
      (ρ' : ∀ O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2),
        Cobordism ((D.subst E).smoothing O) (D.nestedSmoothing E O)),
      (∀ O, (ρ O).comp (ρ' O) = Cobordism.id _) ∧ (∀ O, (ρ' O).comp (ρ O) = Cobordism.id _) ∧
        ∀ (O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) (C : ∀ x, Cobordism (O x) (O' x)),
          (ρ O).comp ((D.subst E).map C) = (D.nestedMap E C).comp (ρ O') := by
  refine ⟨fun O => Cobordism.ofIso (nestIso D E hE hD hDE O),
    fun O => Cobordism.ofIso (nestIso D E hE hD hDE O).symm, ?_, ?_, ?_⟩
  · intro O
    exact Cobordism.ofIso_comp_ofIso_symm _
  · intro O
    exact Cobordism.ofIso_symm_comp_ofIso _
  · intro O O' C
    refine Cobordism.ofIso_comp_eq_comp_ofIso_of_weight (nestIso D E hE hD hDE O)
      (nestIso D E hE hD hDE O') (D.nestedMap E C) ((D.subst E).map C) (fun x y => ?_)
      (fun x => ?_) (nestedMap_closed D E C).symm
    · have hx : Sum.map id (Sum.map (nestLoopEquiv D E O hE) (nestLoopEquiv D E O' hE))
          ((portEquiv (nestIso D E hE hD hDE O) (nestIso D E hE hD hDE O')).symm x) = x :=
        (portEquiv (nestIso D E hE hD hDE O) (nestIso D E hE hD hDE O')).apply_symm_apply x
      have hy : Sum.map id (Sum.map (nestLoopEquiv D E O hE) (nestLoopEquiv D E O' hE))
          ((portEquiv (nestIso D E hE hD hDE O) (nestIso D E hE hD hDE O')).symm y) = y :=
        (portEquiv (nestIso D E hE hD hDE O) (nestIso D E hE hD hDE O')).apply_symm_apply y
      have h := nestedMap_rel_iff D E C hE hD hDE
        ((portEquiv (nestIso D E hE hD hDE O) (nestIso D E hE hD hDE O')).symm x)
        ((portEquiv (nestIso D E hE hD hDE O) (nestIso D E hE hD hDE O')).symm y)
      rw [hx, hy] at h
      exact h.symm
    · have hx : Sum.map id (Sum.map (nestLoopEquiv D E O hE) (nestLoopEquiv D E O' hE))
          ((portEquiv (nestIso D E hE hD hDE O) (nestIso D E hE hD hDE O')).symm x) = x :=
        (portEquiv (nestIso D E hE hD hDE O) (nestIso D E hE hD hDE O')).apply_symm_apply x
      have h := nestedMap_weight D E C hE t ht u hu v hv hD hDE
        ((portEquiv (nestIso D E hE hD hDE O) (nestIso D E hE hD hDE O')).symm x)
      rw [hx] at h
      exact h.symm

end Final

/-- **Planar composition of planar arc diagrams is associative on cobordisms**, up to the
renaming of the closed curves: for planar arc diagrams `D` and `E i`, placing cobordisms into the
holes of `D.subst E` is, through isomorphisms `ρ O` natural in the cobordisms, the same as
placing them into the holes of the `E i` and the results into the holes of `D`. -/
theorem exists_subst_map_iso (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (hD : D.IsDrawable) (hE : ∀ i, (E i).IsDrawable) :
    ∃ (ρ : ∀ O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2),
        Cobordism (D.nestedSmoothing E O) ((D.subst E).smoothing O))
      (ρ' : ∀ O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2),
        Cobordism ((D.subst E).smoothing O) (D.nestedSmoothing E O)),
      (∀ O, (ρ O).comp (ρ' O) = Cobordism.id _) ∧ (∀ O, (ρ' O).comp (ρ O) = Cobordism.id _) ∧
        ∀ (O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)) (C : ∀ x, Cobordism (O x) (O' x)),
          (ρ O).comp ((D.subst E).map C) = (D.nestedMap E C).comp (ρ O') := by
  by_cases h : Nonempty (∀ x : Σ i, κ i, Smoothing (ls x.1 x.2))
  · obtain ⟨O₀⟩ := h
    have hls : ∀ x : Σ i, κ i, Even (ls x.1 x.2) := fun x => (O₀ x).even
    have hks : ∀ i, Even (ks i) := fun i => ((E i).smoothing fun j => O₀ ⟨i, j⟩).even
    obtain ⟨t, ht⟩ := hD.exists_isCheckerboard hks
    have hu : ∀ i, ∃ u : ArcEnd (κ i) (ls i) (ks i) → Bool, (E i).IsCheckerboard u :=
      fun i => (hE i).exists_isCheckerboard fun j => hls ⟨i, j⟩
    choose u hu using hu
    obtain ⟨v, hv⟩ := (hD.subst hE).exists_isCheckerboard hls
    exact exists_subst_map_iso_of D E t ht u hu v hv hD.smoothing_pair
      (fun i => (hE i).smoothing_pair) (hD.subst hE).smoothing_pair
  · exact ⟨fun O => (h ⟨O⟩).elim, fun O => (h ⟨O⟩).elim, fun O => (h ⟨O⟩).elim,
      fun O => (h ⟨O⟩).elim, fun O => (h ⟨O⟩).elim⟩

end ArcDiagram

end BarNatan
