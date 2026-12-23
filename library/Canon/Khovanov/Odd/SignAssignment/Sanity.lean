/-
Tests for the types of faces and the sign assignments of odd Khovanov homology.
-/
import Canon.Khovanov.Odd.SignAssignment
import Canon.Khovanov.Odd.Homology.Sanity
import Canon.Lemmas.Khovanov.LadybugFace
import Canon.Lemmas.Khovanov.LadybugPlanar
import Canon.Diagram.Witnesses.Standard
import Canon.Lemmas.Khovanov.Odd.DifferentialSquare
import Canon.Lemmas.Khovanov.Odd.PointSignExists
import Canon.Lemmas.Khovanov.Odd.TypeAssignments

/-!
# Tests for faces and sign assignments

Diagrams with two crossings are used.  For two overlapping circles the one square is a
ladybug configuration, of type X or Y by the arrows; for the Hopf diagram the square is of type
C or A by the arrows.  Two curls give a square of type A and their mirror image one of type C,
whatever the arrows.
-/

noncomputable section

namespace OddKhovanov

namespace SignAssignmentSanity

open Diagram EdgeMapSanity HomologySanity

/-- Two round circles, one lying over the other. -/
abbrev overlap : PD := Example.hopf.crossingChange (0 : Fin 2)

/-- Property. The two sides of a face start at its source, follow each other and end at one
state, which has the 1-smoothing at both crossings; the four edges are different. -/
theorem face_sides {D : PD} (f : Face D) :
    f.edge₁.source = f.source ∧ f.edge₃.source = f.source ∧
      f.edge₂.source = f.edge₁.target ∧ f.edge₄.source = f.edge₃.target ∧
      f.edge₂.target = f.edge₄.target ∧
      f.edge₁ ≠ f.edge₂ ∧ f.edge₁ ≠ f.edge₃ ∧ f.edge₁.crossing = f.fst ∧
      f.edge₂.crossing = f.snd := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, rfl, rfl⟩
  · exact Function.update_comm f.fst_ne_snd true true f.source
  all_goals exact fun h => f.fst_ne_snd (congrArg Edge.crossing h)

/-- Property. A composite applies the edge maps along the side in turn and lives at the last
vertex. -/
theorem path_apply {R : Type} [CommRing R] {D : PD} (a : Arrows D) (f : Face D)
    (x : (∀ s, CircleExterior R D s)) :
    f.path R a x =
      single f.edge₂.target (edgeMap R a f.edge₂ (edgeMap R a f.edge₁ (x f.edge₁.source))) := by
  have h : ∀ y : CircleExterior R D f.edge₁.target, single f.edge₁.target y f.edge₂.source = y :=
    fun y => (single_apply f.edge₁.target f.edge₁.target y).1
  show single f.edge₂.target (edgeMap R a f.edge₂
    (single f.edge₁.target (edgeMap R a f.edge₁ (x f.edge₁.source)) f.edge₂.source)) = _
  rw [h]

/-- Property. The same for the other side. -/
theorem path'_apply {R : Type} [CommRing R] {D : PD} (a : Arrows D) (f : Face D)
    (x : (∀ s, CircleExterior R D s)) :
    f.path' R a x =
      single f.edge₄.target (edgeMap R a f.edge₄ (edgeMap R a f.edge₃ (x f.edge₃.source))) := by
  have h : ∀ y : CircleExterior R D f.edge₃.target, single f.edge₃.target y f.edge₄.source = y :=
    fun y => (single_apply f.edge₃.target f.edge₃.target y).1
  show single f.edge₄.target (edgeMap R a f.edge₄
    (single f.edge₃.target (edgeMap R a f.edge₃ (x f.edge₃.source)) f.edge₄.source)) = _
  rw [h]

/-- Property. Two consecutive edges of the cube run along one of the two sides of a square, at
any vertex. -/
theorem exists_face {D : PD} {e e' : Edge D} (h : e.target = e'.source) :
    ∃ f : Face D, (f.edge₁ = e ∧ f.edge₂ = e') ∨ (f.edge₃ = e ∧ f.edge₄ = e') :=
  KhovanovOdd.exists_face_of_target_eq_source h

/-- Property. Two resolutions that differ at exactly two crossings, both with the 0-smoothing in
the first, are the first and last corner of exactly one face: squares are not counted twice. -/
theorem existsUnique_face {D : PD} {s : D.State} {c c' : D.Crossing} (hne : c ≠ c')
    (hs : s c = false) (hs' : s c' = false) :
    ∃! f : Face D, f.source = s ∧ f.edge₂.target =
      Function.update (Function.update s c true) c' true := by
  have key : ∀ f : Face D, f.source = s →
      f.edge₂.target = Function.update (Function.update s c true) c' true →
        (f.fst = c ∧ f.snd = c') ∨ (f.fst = c' ∧ f.snd = c) := by
    intro f hf ht
    have hc : ∀ x, Function.update (Function.update s f.fst true) f.snd true x =
        Function.update (Function.update s c true) c' true x := fun x => by
      rw [← ht, ← hf]
      rfl
    have h1 := hc f.fst
    have h2 := hc f.snd
    have h1' : s f.fst = false := hf ▸ f.source_fst
    have h2' : s f.snd = false := hf ▸ f.source_snd
    have := f.fst_ne_snd
    rw [Function.update_of_ne this, Function.update_self, Function.update_apply,
      Function.update_apply, h1'] at h1
    rw [Function.update_self, Function.update_apply, Function.update_apply, h2'] at h2
    grind
  rcases hne.lt_or_gt with hlt | hlt
  · refine ⟨⟨s, c, c', hlt, hs, hs'⟩, ⟨rfl, rfl⟩, ?_⟩
    rintro f ⟨hf, ht⟩
    rcases key f hf ht with ⟨e, e'⟩ | ⟨e, e'⟩
    · exact Face.ext hf e e'
    · exact absurd (e ▸ e' ▸ f.fst_lt_snd) hlt.asymm
  · refine ⟨⟨s, c', c, hlt, hs', hs⟩,
      ⟨rfl, show Function.update (Function.update s c' true) c true = _ from
        Function.update_comm hne.symm true true s⟩, ?_⟩
    rintro f ⟨hf, ht⟩
    rcases key f hf ht with ⟨e, e'⟩ | ⟨e, e'⟩
    · exact absurd (e ▸ e' ▸ f.fst_lt_snd) hlt.asymm
    · exact Face.ext hf e e'

/-- The edge from a state that changes one crossing. -/
abbrev firstEdge {D : PD} {s : D.State} {u : D.Crossing} (hu : s u = false) : Edge D :=
  ⟨(s, u), hu⟩

/-- The edge that follows the first one and changes another crossing. -/
abbrev nextEdge {D : PD} {s : D.State} {u v : D.Crossing}
    (hv : Function.update s u true v = false) : Edge D :=
  ⟨(Function.update s u true, v), hv⟩

/-- Two edge maps in succession, at a chain. -/
theorem comp_apply_edges {R : Type} [CommRing R] {D : PD} (a : Arrows D) {s : D.State}
    {u v : D.Crossing} (hu : s u = false) (hv : Function.update s u true v = false)
    (x : (∀ s, CircleExterior R D s)) :
    (edgeHom R a (nextEdge hv) ∘ₗ edgeHom R a (firstEdge hu)) x =
      single (nextEdge hv).target
        (edgeMap R a (nextEdge hv) (edgeMap R a (firstEdge hu) (x s))) := by
  have h : ∀ y : CircleExterior R D (firstEdge hu).target,
      single (firstEdge hu).target y (nextEdge hv).source = y :=
    fun y => (single_apply (firstEdge hu).target (firstEdge hu).target y).1
  show single (nextEdge hv).target (edgeMap R a (nextEdge hv)
    (single (firstEdge hu).target (edgeMap R a (firstEdge hu) (x (firstEdge hu).source))
      (nextEdge hv).source)) = _
  rw [h]

/-- A composite that merges and then splits. -/
theorem comp_merge_split {R : Type} [CommRing R] {D : PD} (a : Arrows D) {s : D.State}
    {u v : D.Crossing} (hu : s u = false) (hv : Function.update s u true v = false) (t : D.State)
    (ht : (nextEdge hv).target = t) (h₁ : ¬ (firstEdge hu).IsSplit) (h₂ : (nextEdge hv).IsSplit)
    (x : (∀ s, CircleExterior R D s)) :
    (edgeHom R a (nextEdge hv) ∘ₗ edgeHom R a (firstEdge hu)) x =
      single t ((circleGen R D t (a.turnedTail v) - circleGen R D t (a.turnedHead v)) *
        transferHom R D (firstEdge hu).target t
          (transferHom R D s (firstEdge hu).target (x s))) := by
  subst ht
  rw [comp_apply_edges, edgeMap, edgeMap,
    if_pos (show (nextEdge hv).IsSplit from h₂), if_neg (show ¬ (firstEdge hu).IsSplit from h₁)]
  rfl

/-- A composite that splits a circle and merges the two parts again is zero. -/
theorem comp_split_merge {R : Type} [CommRing R] {D : PD} (a : Arrows D) {s : D.State}
    {u v : D.Crossing} (hu : s u = false) (hv : Function.update s u true v = false)
    (h₁ : (firstEdge hu).IsSplit) (h₂ : ¬ (nextEdge hv).IsSplit)
    (hq : D.dartCircle (nextEdge hv).target (a.turnedTail u) =
      D.dartCircle (nextEdge hv).target (a.turnedHead u)) :
    edgeHom R a (nextEdge hv) ∘ₗ edgeHom R a (firstEdge hu) = 0 := by
  refine LinearMap.ext fun x => ?_
  rw [comp_apply_edges, LinearMap.zero_apply]
  rw [edgeMap.eq_def R a (firstEdge hu), if_pos (show (firstEdge hu).IsSplit from h₁),
    splitDifference,
    LinearMap.comp_apply, LinearMap.mulLeft_apply]
  obtain ⟨hmul, -, hg, -⟩ := edgeMap_merge (R := R) a (nextEdge hv) h₂
  have h0 : edgeMap R a (nextEdge hv) (circleGen R D (nextEdge hv).source (a.turnedTail u) -
      circleGen R D (nextEdge hv).source (a.turnedHead u)) = 0 := by
    rw [map_sub, hg, hg, circleGen, circleGen, hq, sub_self]
  refine (congrArg (single (nextEdge hv).target) ((hmul _ _).trans ?_)).trans (Pi.single_zero _)
  exact (congrArg (· * _) h0).trans (zero_mul _)

/-- The squares of two overlapping circles. -/
theorem face_overlap (f : Face overlap) : f.source = (fun _ => false) := by
  have key : ∀ (s : overlap.State) (x y : overlap.Crossing), x ≠ y → s x = false → s y = false →
      ∀ c, s c = false := by
    decide +kernel
  exact funext (key _ _ _ f.fst_ne_snd f.source_fst f.source_snd)

/-- The squares of the Hopf diagram. -/
theorem face_hopf (f : Face Example.hopf) : f.source = (fun _ => false) := by
  have key : ∀ (s : Example.hopf.State) (x y : Example.hopf.Crossing),
      x ≠ y → s x = false → s y = false →
        ∀ c, s c = false := by
    decide +kernel
  exact funext (key _ _ _ f.fst_ne_snd f.source_fst f.source_snd)

/-- The square of two overlapping circles. -/
def overlapFace : Face overlap :=
  ⟨fun _ => false, (0 : Fin 2), (1 : Fin 2), show (0 : Fin 2) < 1 by decide, rfl, rfl⟩

/-- The square of the Hopf diagram. -/
def hopfFace : Face Example.hopf :=
  ⟨fun _ => false, (0 : Fin 2), (1 : Fin 2), show (0 : Fin 2) < 1 by decide, rfl, rfl⟩

/-- Value. On two overlapping circles the square is of type X exactly when the two arrows have
the same label, and of type Y exactly when they have different labels. -/
theorem type_overlap (a : Arrows overlap) (f : Face overlap) :
    (IsTypeX a f ↔ a (0 : Fin 2) = a (1 : Fin 2)) ∧
      (IsTypeY a f ↔ a (0 : Fin 2) ≠ a (1 : Fin 2)) := by
  obtain ⟨s, x, y, hxy, hx, hy⟩ := f
  revert a s x y
  unfold IsTypeX IsTypeY
  decide +kernel

/-- The Hopf diagram has one square. -/
theorem face_hopf_eq (f : Face Example.hopf) : f = hopfFace := by
  obtain ⟨s, x, y, hxy, hx, hy⟩ := f
  obtain rfl : s = fun _ => false := face_hopf ⟨s, x, y, hxy, hx, hy⟩
  have key : ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 := by decide
  obtain ⟨e, e'⟩ := key x y hxy
  exact Face.ext rfl e e'

/-- Value. The cube of three crossings has six squares. -/
theorem nat_card_face_trefoil : Nat.card (Face Example.trefoilLeft) = 6 := by
  let e : Face Example.trefoilLeft ≃ {p : Example.trefoilLeft.State ×
      Example.trefoilLeft.Crossing × Example.trefoilLeft.Crossing //
        p.2.1 < p.2.2 ∧ p.1 p.2.1 = false ∧ p.1 p.2.2 = false} :=
    ⟨fun f => ⟨(f.source, f.fst, f.snd), f.fst_lt_snd, f.source_fst, f.source_snd⟩,
      fun p => ⟨p.1.1, p.1.2.1, p.1.2.2, p.2.1, p.2.2.1, p.2.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide +kernel

/-- Value. With both labels `false` the square of two overlapping circles
is of type X; with two different labels it is of type Y. -/
theorem type_overlap_value :
    IsTypeX (fun _ => false : Arrows overlap) overlapFace ∧
      IsTypeY (fun c => decide (c.val = 1) : Arrows overlap) overlapFace :=
  ⟨(type_overlap _ _).1.2 rfl, (type_overlap _ _).2.2 (by decide)⟩

/-- The arcs of two overlapping circles with the darts at the crossing `1` numbered from the
opposite end. -/
def turnedEdge : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (0, 0) => (1, 1)
  | (0, 1) => (1, 0)
  | (0, 2) => (1, 3)
  | (0, 3) => (1, 2)
  | (1, 0) => (0, 1)
  | (1, 1) => (0, 0)
  | (1, 2) => (0, 3)
  | (1, 3) => (0, 2)

instance : Fact (IsPlanarPairing turnedEdge) := ⟨by decide⟩

/-- Two overlapping circles, with the darts at the crossing `1` numbered from the opposite end. -/
def overlapTurned : PD where
  numCrossings := 2
  edge := turnedEdge
  isOver := PD.overOfOdd fun c => decide (c = 1)
  isOver_rot := PD.overOfOdd_rot _
  loops := 0

/-- Value. When the darts at the crossing `1` are numbered from the opposite end the two labels of
an arrow there change places: the square is then of type X exactly when the labels differ and of
type Y exactly when they are the same. -/
theorem type_overlapTurned (a : Arrows overlapTurned) (f : Face overlapTurned) :
    (IsTypeX a f ↔ a (0 : Fin 2) ≠ a (1 : Fin 2)) ∧
      (IsTypeY a f ↔ a (0 : Fin 2) = a (1 : Fin 2)) := by
  obtain ⟨s, x, y, hxy, hx, hy⟩ := f
  revert a s x y
  unfold IsTypeX IsTypeY
  decide +kernel

/-- Value. On two overlapping circles both composites vanish, so the square is neither of type A
nor of type C. -/
theorem path_overlap (a : Arrows overlap) (f : Face overlap) :
    f.path ℤ a = 0 ∧ f.path' ℤ a = 0 ∧ ¬ IsTypeA a f ∧ ¬ IsTypeC a f := by
  obtain ⟨s, x, y, hxy, hx, hy⟩ := f
  have hne : x ≠ y := ne_of_lt hxy
  have key : ∀ (u v : overlap.Crossing), u ≠ v → ∀ (hu : s u = false)
      (hv : Function.update s u true v = false),
      edgeHom ℤ a (nextEdge hv) ∘ₗ edgeHom ℤ a (firstEdge hu) = 0 := by
    clear hxy hx hy hne x y
    intro u v huv hu hv
    refine comp_split_merge a hu hv ?_ ?_ ?_
    · revert s u v; unfold Edge.IsSplit; decide +kernel
    · revert s u v; unfold Edge.IsSplit; decide +kernel
    · revert a s u v
      unfold Arrows.turnedTail Arrows.turnedHead Arrows.tail Arrows.head
      decide +kernel
  have h := key x y hne hx ((Function.update_of_ne hne.symm true s).trans hy)
  have h' := key y x hne.symm hy ((Function.update_of_ne hne true s).trans hx)
  exact ⟨h, h', fun hA => hA.1 h, fun hC => hC.1 h⟩

/-- A composite on the square of the Hopf diagram, as a product. -/
theorem comp_hopf (a : Arrows Example.hopf) {u v : Example.hopf.Crossing} (huv : u ≠ v)
    (hu : (fun _ => false : Example.hopf.State) u = false)
    (hv : Function.update (fun _ => false : Example.hopf.State) u true v = false)
    (x : (∀ s, CircleExterior ℤ Example.hopf s)) :
    (edgeHom ℤ a (nextEdge (s := fun _ => false) hv) ∘ₗ
      edgeHom ℤ a (firstEdge (s := fun _ => false) (u := u) hu)) x = single (fun _ => true)
      ((circleGen ℤ Example.hopf (fun _ => true) (a.turnedTail v) -
          circleGen ℤ Example.hopf (fun _ => true) (a.turnedHead v)) *
        transferHom ℤ Example.hopf (Function.update (fun _ => false) (0 : Fin 2) true)
            (fun _ => true)
          (transferHom ℤ Example.hopf (fun _ => false)
            (Function.update (fun _ => false) (0 : Fin 2) true) (x fun _ => false))) := by
  rw [comp_merge_split (s := fun _ => false) a hu hv (fun _ => true) ?_ ?_ ?_]
  · have hT : ∀ (w : Example.hopf.Crossing) (C : Example.hopf.Circle fun _ => false),
        circleTransfer Example.hopf (Function.update (fun _ => false) w true) (fun _ => true)
            (circleTransfer Example.hopf (fun _ => false)
              (Function.update (fun _ => false) w true) C) =
          circleTransfer Example.hopf (Function.update (fun _ => false) (0 : Fin 2) true)
            (fun _ => true) (circleTransfer Example.hopf (fun _ => false)
              (Function.update (fun _ => false) (0 : Fin 2) true) C) := by
      decide +kernel
    have e : ∀ (w : Example.hopf.Crossing) (z : CircleExterior ℤ Example.hopf fun _ => false),
        transferHom ℤ Example.hopf (Function.update (fun _ => false) w true) (fun _ => true)
            (transferHom ℤ Example.hopf (fun _ => false)
              (Function.update (fun _ => false) w true) z) =
          transferHom ℤ Example.hopf (Function.update (fun _ => false) (0 : Fin 2) true)
            (fun _ => true) (transferHom ℤ Example.hopf (fun _ => false)
              (Function.update (fun _ => false) (0 : Fin 2) true) z) := by
      intro w z
      simp only [transferHom, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
        ← Finsupp.lmapDomain_comp]
      rw [show circleTransfer Example.hopf (Function.update (fun _ => false) w true)
            (fun _ => true) ∘
          circleTransfer Example.hopf (fun _ => false) (Function.update (fun _ => false) w true) =
        _ from funext (hT w)]
      rfl
    exact congrArg (single _) (congrArg (_ * ·) (e u _))
  all_goals
    clear x
    revert u v
    decide +kernel

/-- The two composites on the square of the Hopf diagram, as products. -/
theorem path_hopf (a : Arrows Example.hopf) (f : Face Example.hopf)
    (x : (∀ s, CircleExterior ℤ Example.hopf s)) :
    (f.path ℤ a x = single (fun _ => true)
      ((circleGen ℤ Example.hopf (fun _ => true) (a.turnedTail f.snd) -
          circleGen ℤ Example.hopf (fun _ => true) (a.turnedHead f.snd)) *
        transferHom ℤ Example.hopf (Function.update (fun _ => false) (0 : Fin 2) true)
            (fun _ => true)
          (transferHom ℤ Example.hopf (fun _ => false)
            (Function.update (fun _ => false) (0 : Fin 2) true) (x fun _ => false)))) ∧
    f.path' ℤ a x = single (fun _ => true)
      ((circleGen ℤ Example.hopf (fun _ => true) (a.turnedTail f.fst) -
          circleGen ℤ Example.hopf (fun _ => true) (a.turnedHead f.fst)) *
        transferHom ℤ Example.hopf (Function.update (fun _ => false) (0 : Fin 2) true)
            (fun _ => true)
          (transferHom ℤ Example.hopf (fun _ => false)
            (Function.update (fun _ => false) (0 : Fin 2) true) (x fun _ => false))) := by
  rw [face_hopf_eq f]
  exact ⟨comp_hopf a hopfFace.fst_ne_snd rfl _ x, comp_hopf a hopfFace.fst_ne_snd.symm rfl _ x⟩

/-- Value. On the Hopf diagram the square is of type C exactly when the two arrows have the same
label and of type A exactly when they have different labels; it is of neither type X nor Y. -/
theorem type_hopf (a : Arrows Example.hopf) (f : Face Example.hopf) :
    (IsTypeC a f ↔ a (0 : Fin 2) = a (1 : Fin 2)) ∧
      (IsTypeA a f ↔ a (0 : Fin 2) ≠ a (1 : Fin 2)) ∧ ¬ IsTypeX a f ∧ ¬ IsTypeY a f := by
  have hlad : ¬ KhovanovB.IsLadybug Example.hopf f.source f.fst f.snd := by
    generalize f.source = s, f.fst = u, f.snd = v
    revert s u v
    decide +kernel
  have hd : ∀ (b : Arrows Example.hopf) (v : Example.hopf.Crossing),
      Example.hopf.dartCircle (fun _ => true) (Arrows.turnedTail b v) ≠
        Example.hopf.dartCircle (fun _ => true) (Arrows.turnedHead b v) := by
    unfold Arrows.turnedTail Arrows.turnedHead Arrows.tail Arrows.head
    decide +kernel
  have hne2 : f.path ℤ a + f.path ℤ a ≠ 0 := by
    intro h
    have h1 := congrFun (LinearMap.congr_fun h (single (fun _ => false) 1)) fun _ => true
    rw [LinearMap.add_apply, Pi.add_apply, (path_hopf a f _).1, LinearMap.zero_apply,
      Pi.zero_apply,
      (single_apply (fun _ => false) (fun _ => false) _).1, map_one, map_one, mul_one,
      (single_apply (fun _ => true) (fun _ => true) _).1, circleGen, circleGen, ← map_sub,
      ← map_add, ExteriorAlgebra.ι_eq_zero_iff] at h1
    have h2 := DFunLike.congr_fun h1
      (Example.hopf.dartCircle (fun _ => true) (a.turnedTail f.snd))
    simp [Finsupp.single_eq_of_ne (hd a f.snd)] at h2
  have hne : f.path ℤ a ≠ 0 := fun h => hne2 (by rw [h, add_zero])
  have hcirc : ∀ (b : Arrows Example.hopf),
      (b (0 : Fin 2) = b (1 : Fin 2) → ∀ v w : Example.hopf.Crossing,
        Example.hopf.dartCircle (fun _ => true) (Arrows.turnedTail b v) =
            Example.hopf.dartCircle (fun _ => true) (Arrows.turnedTail b w) ∧
          Example.hopf.dartCircle (fun _ => true) (Arrows.turnedHead b v) =
            Example.hopf.dartCircle (fun _ => true) (Arrows.turnedHead b w)) ∧
      (b (0 : Fin 2) ≠ b (1 : Fin 2) → ∀ v w : Example.hopf.Crossing, v ≠ w →
        Example.hopf.dartCircle (fun _ => true) (Arrows.turnedTail b v) =
            Example.hopf.dartCircle (fun _ => true) (Arrows.turnedHead b w)) := by
    unfold Arrows.turnedTail Arrows.turnedHead Arrows.tail Arrows.head
    decide +kernel
  have hC : a (0 : Fin 2) = a (1 : Fin 2) → f.path ℤ a = f.path' ℤ a := by
    intro h
    refine LinearMap.ext fun x => ?_
    rw [(path_hopf a f x).1, (path_hopf a f x).2]
    simp only [circleGen, ((hcirc a).1 h f.snd f.fst).1, ((hcirc a).1 h f.snd f.fst).2]
  have hA : a (0 : Fin 2) ≠ a (1 : Fin 2) → f.path ℤ a = -f.path' ℤ a := by
    intro h
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.neg_apply, (path_hopf a f x).1, (path_hopf a f x).2]
    simp only [circleGen, (hcirc a).2 h f.snd f.fst f.fst_ne_snd.symm,
      ← (hcirc a).2 h f.fst f.snd f.fst_ne_snd, single, ← Pi.single_neg]
    exact congrArg (Pi.single _) (by rw [← neg_mul, neg_sub])
  refine ⟨⟨fun hc => ?_, fun h => ⟨hne, hC h⟩⟩, ⟨fun ha => ?_, fun h => ⟨hne, hA h⟩⟩,
    fun h => hlad h.1, fun h => hlad h.1⟩
  · by_contra h
    exact hne2 (by nth_rw 1 [hA h]; rw [hc.2, neg_add_cancel])
  · intro h
    exact hne2 (by nth_rw 1 [ha.2]; rw [hC h, neg_add_cancel])

/-- Property. Writing the two crossings in increasing order loses nothing: a face is of type X
exactly when its crossings in the other order meet the same conditions. -/
theorem type_symm {D : PD} (a : Arrows D) (f : Face D) :
    IsTypeX a f ↔ KhovanovB.IsLadybug D f.source f.snd f.fst ∧
      KhovanovB.LadybugMatched D f.source f.snd f.fst
        (D.dartCircle _ (a.turnedTail f.snd)) (D.dartCircle _ (a.turnedTail f.fst)) := by
  constructor <;> rintro ⟨⟨hne, ha, hb, hall, hsep⟩, hm⟩ <;>
    exact ⟨⟨hne.symm, hb, ha, fun i j => (hall j i).symm,
      KhovanovB.LadybugFace.ne_swap D.isPlanar hne ha hb hall hsep⟩,
      (KhovanovB.LadybugFace.matched_symm D.isPlanar hne ha hb hall hsep _ _).1 hm⟩

/-- Property. The types A and C read the same from either side of the square. -/
theorem typeA_typeC_symm {D : PD} (a : Arrows D) (f : Face D) :
    (IsTypeA a f ↔ f.path' ℤ a ≠ 0 ∧ f.path' ℤ a = -f.path ℤ a) ∧
      (IsTypeC a f ↔ f.path' ℤ a ≠ 0 ∧ f.path' ℤ a = f.path ℤ a) := by
  refine ⟨⟨fun ⟨h, e⟩ => ?_, fun ⟨h, e⟩ => ?_⟩, ⟨fun ⟨h, e⟩ => ?_, fun ⟨h, e⟩ => ?_⟩⟩
  · exact ⟨fun h' => h (by rw [e, h', neg_zero]), by rw [e, neg_neg]⟩
  · exact ⟨fun h' => h (by rw [e, h', neg_zero]), by rw [e, neg_neg]⟩
  · exact ⟨e ▸ h, e.symm⟩
  · exact ⟨e ▸ h, e.symm⟩

/-- At a ladybug configuration the right pair matches the circle at the tail of a turned arrow
either with the circle at the tail of the other one or with that at its head, not with both. -/
theorem matched_tail_iff_not_matched_head {D : PD} (a : Arrows D) {s : D.State}
    {x y : D.Crossing} (h : KhovanovB.IsLadybug D s x y) :
    KhovanovB.LadybugMatched D s x y
        (D.dartCircle _ (a.turnedTail x)) (D.dartCircle _ (a.turnedTail y)) ↔
      ¬ KhovanovB.LadybugMatched D s x y
        (D.dartCircle _ (a.turnedTail x)) (D.dartCircle _ (a.turnedHead y)) := by
  obtain ⟨hne, ha, hb, hall, hsep⟩ := h
  have hsp : D.dartCircle (Function.update s y true) (y, 0) ≠
      D.dartCircle (Function.update s y true) (y, 2) :=
    KhovanovB.LadybugFace.split_fst D.isPlanar hb (fun i j => (hall j i).symm)
  have htu : D.dartCircle (Function.update s y true) (a.turnedTail y) ≠
      D.dartCircle (Function.update s y true) (a.turnedHead y) := by
    have ho : D.opp (a.turnedTail y) = a.turnedHead y := by
      unfold Arrows.turnedTail Arrows.turnedHead Arrows.tail Arrows.head PD.rot PD.opp
      cases a y <;> simp <;> decide
    rw [← ho]
    exact KhovanovB.LadybugFace.dartCircle_ne_opp hsp _
  constructor
  · rintro ⟨i, hi, e₁, e₂⟩ ⟨j, hj, e₁', e₂'⟩
    have hij := KhovanovB.LadybugFace.right_inj_fst D.isPlanar ha hall hi hj (e₁.symm.trans e₁')
    exact htu (e₂.trans ((congrArg _ (by rw [hij])).trans e₂'.symm))
  · intro hY
    obtain ⟨j, hj, e⟩ := KhovanovB.LadybugFace.exists_right_fst ha (a.turnedTail x).2
    refine ⟨j, hj, e, ?_⟩
    by_contra hne'
    refine hY ⟨j, hj, e, ?_⟩
    obtain ⟨k, hk⟩ := KhovanovB.LadybugFace.through_snd D.isPlanar hne ha hb hall hsep j
    rw [hk] at hne' ⊢
    have k₁ := KhovanovB.LadybugFace.dartCircle_eq_or (D := D) (Function.update s y true) y k
    have k₂ := KhovanovB.LadybugFace.dartCircle_eq_or (D := D)
      (Function.update s y true) y (a.turnedTail y).2
    have k₃ := KhovanovB.LadybugFace.dartCircle_eq_or (D := D)
      (Function.update s y true) y (a.turnedHead y).2
    have e₁ : (y, (a.turnedTail y).2) = a.turnedTail y := rfl
    have e₂ : (y, (a.turnedHead y).2) = a.turnedHead y := rfl
    rw [e₁] at k₂
    rw [e₂] at k₃
    rcases k₁ with k₁ | k₁ <;> rcases k₂ with k₂ | k₂ <;> rcases k₃ with k₃ | k₃ <;> simp_all

/-- Property. No face is of both types X and Y, and every ladybug configuration is of one of
them. -/
theorem typeX_iff_not_typeY {D : PD} (a : Arrows D) (f : Face D)
    (h : KhovanovB.IsLadybug D f.source f.fst f.snd) : IsTypeX a f ↔ ¬ IsTypeY a f :=
  ⟨fun hX hY => (matched_tail_iff_not_matched_head a h).1 hX.2 hY.2,
    fun hY => ⟨h, (matched_tail_iff_not_matched_head a h).2 fun hm => hY ⟨h, hm⟩⟩⟩

/-- A reversed arrow, turned, starts where the turned arrow ends. -/
theorem turned_reversed {D : PD} (a b : Arrows D) {c : D.Crossing} (h : b c = !a c) :
    b.turnedTail c = a.turnedHead c ∧ b.turnedHead c = a.turnedTail c := by
  simp only [Arrows.turnedTail, Arrows.turnedHead, Arrows.tail, Arrows.head, h]
  cases a c <;> exact ⟨rfl, rfl⟩

/-- An arrow that is kept, turned, keeps its ends. -/
theorem turned_kept {D : PD} (a b : Arrows D) {c : D.Crossing} (h : b c = a c) :
    b.turnedTail c = a.turnedTail c ∧ b.turnedHead c = a.turnedHead c := by
  simp only [Arrows.turnedTail, Arrows.turnedHead, Arrows.tail, Arrows.head, h, and_self]

/-- Reversing an arrow moves the under dart at the tail of the turned arrow to the opposite
one. -/
theorem underTail_eq_flipArrows {D : PD} (a : Arrows D) (S : D.Crossing → Bool) :
    underTail (fun c => S c != a c) = KhovanovOdd.flipArrows (underTail a) S := by
  funext c
  obtain ⟨i, e, e'⟩ := turned_pair a c
  unfold KhovanovOdd.flipArrows
  cases hS : S c
  · have h := turned_kept a (fun c => S c != a c) (c := c) (by simp [hS])
    simp only [underTail, h.1, Bool.false_eq_true, if_false, add_zero]
  · have h := turned_reversed a (fun c => S c != a c) (c := c) (by simp [hS])
    simp only [underTail, h.1, e, e', KhovanovB.LadybugFace.isOver_add_two D c i, if_true]
    split_ifs <;> ring

/-- Away from ladybug configurations, type A is the prescribed product `1` and type C the
product `-1`, in either convention. -/
theorem typeA_typeC_iff_squareSign {D : PD} (a : Arrows D) (f : Face D) (ty : Bool)
    (hf : ¬ KhovanovB.IsLadybug D f.source f.fst f.snd) :
    (IsTypeA a f ↔ KhovanovOdd.squareSign D (underTail a) ty f.source f.fst f.snd = 1) ∧
      (IsTypeC a f ↔ KhovanovOdd.squareSign D (underTail a) ty f.source f.fst f.snd = -1) := by
  have hA := fun h => squareSign_eq_one_of a ty f (Or.inl h)
  have hC := fun h => squareSign_eq_neg_one_of a ty f (Or.inl h)
  rcases (face_type a f).1 with h | h | h | h
  · exact ⟨iff_of_true h (hA h),
      iff_of_false (fun h' => by have := (hA h).symm.trans (hC h'); norm_num at this)
        (by rw [hA h]; norm_num)⟩
  · exact ⟨iff_of_false (fun h' => by have := (hA h').symm.trans (hC h); norm_num at this)
      (by rw [hC h]; norm_num), iff_of_true h (hC h)⟩
  · exact absurd h.1 hf
  · exact absurd h.1 hf

/-- Property. For a checkerboard colouring of the diagram, reversing the arrows at the crossings
of one of the two kinds exchanges types X and Y on all faces at once and keeps types A and C, so
that neither label is told from the other by the diagram alone. -/
theorem exists_arrows_exchange {D : PD} (a : Arrows D) :
    ∃ b : Arrows D, ∀ f : Face D, (IsTypeX a f ↔ IsTypeY b f) ∧ (IsTypeY a f ↔ IsTypeX b f) ∧
      (IsTypeA a f ↔ IsTypeA b f) ∧ (IsTypeC a f ↔ IsTypeC b f) := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  refine ⟨fun c => (D.isOver (c, 0) != χ (c, 0)) != a c, fun f => ?_⟩
  set b : Arrows D := fun c => (D.isOver (c, 0) != χ (c, 0)) != a c with hb'
  -- the prescribed products of `b` are those of `a` for the other convention
  have hsq : KhovanovOdd.squareSign D (underTail b) false f.source f.fst f.snd =
      KhovanovOdd.squareSign D (underTail a) true f.source f.fst f.snd := by
    have hk := isOver_underTail a
    have e : underTail b = KhovanovOdd.flipArrows (underTail a) (D.checkerState χ) :=
      underTail_eq_flipArrows a _
    have p := KhovanovOdd.pointSquare_not h1 h2 (underTail a) true f.fst_ne_snd f.source_fst
      f.source_snd
    rw [← KhovanovOdd.parityCorrection_mul_squareSign hk _ f.fst_ne_snd f.source_fst f.source_snd,
      ← e, ← KhovanovOdd.parityCorrection_mul_squareSign (isOver_underTail b) _ f.fst_ne_snd
        f.source_fst f.source_snd] at p
    refine (mul_left_cancel₀ (fun h0 => ?_) p).symm
    simp only [mul_eq_zero] at h0
    rcases h0 with (h0 | h0) | (h0 | h0) <;>
      exact zero_ne_one (by rw [← KhovanovOdd.parityCorrection_mul_self, h0, mul_zero])
  by_cases h : KhovanovB.IsLadybug D f.source f.fst f.snd
  swap
  · refine ⟨iff_of_false (fun h' => h h'.1) fun h' => h h'.1,
      iff_of_false (fun h' => h h'.1) fun h' => h h'.1, ?_⟩
    obtain ⟨hAa, hCa⟩ := typeA_typeC_iff_squareSign a f true h
    obtain ⟨hAb, hCb⟩ := typeA_typeC_iff_squareSign b f false h
    rw [hAa, hCa, hAb, hCb, hsq]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hXY : IsTypeX a f ↔ IsTypeY b f := by
    obtain ⟨hne, ha, hb, hall, hsep⟩ := h
    have hw := KhovanovB.LadybugFace.checkerboard_ne D.isPlanar h1 h2 hne ha hb hall hsep
    cases hx : (D.isOver (f.fst, 0) != χ (f.fst, 0))
    · -- the arrow at the second crossing is reversed
      have hy : (D.isOver (f.snd, 0) != χ (f.snd, 0)) = true := by
        rw [hx] at hw
        simpa using hw
      have e₁ := turned_kept a b (c := f.fst) (by simp only [hb', hx]; cases a f.fst <;> rfl)
      have e₂ := turned_reversed a b (c := f.snd) (by simp only [hb', hy]; cases a f.snd <;> rfl)
      unfold IsTypeX IsTypeY
      rw [e₁.1, e₂.2]
    · -- the arrow at the first crossing is reversed
      have hy : (D.isOver (f.snd, 0) != χ (f.snd, 0)) = false := by
        rw [hx] at hw
        simpa using hw
      have e₁ := turned_reversed a b (c := f.fst) (by simp only [hb', hx]; cases a f.fst <;> rfl)
      have e₂ := turned_kept a b (c := f.snd) (by simp only [hb', hy]; cases a f.snd <;> rfl)
      have hsw : KhovanovB.IsLadybug D f.source f.snd f.fst :=
        ⟨hne.symm, hb, ha, fun i j => (hall j i).symm,
          KhovanovB.LadybugFace.ne_swap D.isPlanar hne ha hb hall hsep⟩
      have symm := KhovanovB.LadybugFace.matched_symm D.isPlanar hne ha hb hall hsep
      have k₁ := matched_tail_iff_not_matched_head a hsw
      have k₂ := matched_tail_iff_not_matched_head b
        (⟨hne, ha, hb, hall, hsep⟩ : KhovanovB.IsLadybug D f.source f.fst f.snd)
      rw [e₁.1, e₂.1, e₂.2] at k₂
      unfold IsTypeX IsTypeY
      rw [e₁.1, e₂.2]
      exact and_congr_right fun _ => ((symm _ _).trans (k₁.trans (not_congr (symm _ _).symm))).trans
        ((not_congr k₂).trans not_not)
  refine ⟨hXY, by rw [typeX_iff_not_typeY b f h, ← hXY, typeX_iff_not_typeY a f h, not_not], ?_⟩
  -- the composites around a ladybug configuration vanish
  have h0 : ∀ c : Arrows D, f.path ℤ c = 0 := fun c =>
    ((face_type c f).2 ((em _).imp_right (not_imp_comm.1 (typeX_iff_not_typeY c f h).2))).1
  exact ⟨iff_of_false (fun h' => h'.1 (h0 a)) fun h' => h'.1 (h0 b),
    iff_of_false (fun h' => h'.1 (h0 a)) fun h' => h'.1 (h0 b)⟩

/-- Property. The two labels give one theory: the homology for an assignment of type X is that
for an assignment of type Y, in every bidegree and for all arrows on the two sides. -/
theorem homology_typeX_typeY {D : PD} (o : D.Orientation) (a b : Arrows D)
    (ε ε' : Edge D → ℤˣ) (h : IsTypeXAssignment a ε) (h' : IsTypeYAssignment b ε') (i j : ℤ) :
    Nonempty (homology ℤ D o a ε i j ≃ₗ[ℤ] homology ℤ D o b ε' i j) :=
  nonempty_homology_equiv_typeX_typeY o a b ε ε' (Or.inl h) (Or.inr h') i j

/-- Property. Reversing the arrow at the second crossing of a ladybug turns type X into type Y. -/
theorem type_reverse {D : PD} (a : Arrows D) (f : Face D) (h : IsTypeX a f) :
    IsTypeY (Function.update a f.snd (!a f.snd)) f := by
  have h₁ : Arrows.turnedTail (Function.update a f.snd (!a f.snd)) f.fst = a.turnedTail f.fst := by
    simp [Arrows.turnedTail, Arrows.tail, Function.update_of_ne f.fst_ne_snd]
  have h₂ : Arrows.turnedHead (Function.update a f.snd (!a f.snd)) f.snd = a.turnedTail f.snd := by
    simp only [Arrows.turnedTail, Arrows.turnedHead, Arrows.tail, Arrows.head, Function.update_self]
    cases a f.snd <;> rfl
  exact ⟨h.1, by rw [h₁, h₂]; exact h.2⟩

/-- Where a crossing has the 0-smoothing, the strand at the head of its arrow passes through the
under dart of the strand at the tail of the turned arrow, and the strand at the tail through the
opposite under dart. -/
theorem dartCircle_head_tail {D : PD} (a : Arrows D) {c : D.Crossing} {t : D.State}
    (ht : t c = false) :
    D.dartCircle t (a.head c) = D.dartCircle t (c, underTail a c) ∧
      D.dartCircle t (a.tail c) = D.dartCircle t (c, underTail a c + 2) := by
  have hsm : ∀ i, D.isOver (c, i) = true → D.dartCircle t (c, i - 1) = D.dartCircle t (c, i) :=
    fun i h => by
      rw [← D.dartCircle_smooth t (c, i)]
      unfold PD.smooth
      rw [if_neg (by simp [h, ht])]
  obtain ⟨i, e₁, e₂⟩ : ∃ i, a.tail c = (c, i) ∧ a.head c = (c, i + 2) := by
    unfold Arrows.tail Arrows.head
    cases a c
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
  have e₃ : a.turnedTail c = (c, i + 1) := by rw [Arrows.turnedTail, e₁]; rfl
  have ho := KhovanovB.LadybugFace.isOver_add_two D c i
  unfold underTail
  rw [e₁, e₂, e₃, D.isOver_rot]
  cases h : D.isOver (c, i)
  · simp only [Bool.not_false, if_true]
    rw [show i + 1 + 1 = i + 2 by ring,
      show i + 2 + 2 = i by rw [add_assoc, show (2 : ZMod 4) + 2 = 0 from rfl, add_zero]]
    exact ⟨rfl, rfl⟩
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    constructor
    · rw [← hsm (i + 2) (ho.trans h), show i + 2 - 1 = i + 1 by ring]
    · rw [← hsm i h, show i - 1 = i + 1 + 2 by
        rw [add_assoc, show (1 : ZMod 4) + 2 = -1 from rfl, sub_eq_add_neg]]

/-- Property. At a ladybug configuration types X and Y are told apart, at either of the two middle
vertices of the square, by the relation between the two arrows: for type X the turned arrow starts
on the circle at which the other arrow ends. -/
theorem typeX_iff_relation {D : PD} (a : Arrows D) (f : Face D)
    (h : KhovanovB.IsLadybug D f.source f.fst f.snd) :
    (IsTypeX a f ↔ D.dartCircle f.edge₁.target (a.turnedTail f.fst) =
        D.dartCircle f.edge₁.target (a.head f.snd)) ∧
      (IsTypeX a f ↔ D.dartCircle f.edge₃.target (a.turnedTail f.snd) =
        D.dartCircle f.edge₃.target (a.head f.fst)) := by
  obtain ⟨hne, ha, hb, hall, hsep⟩ := h
  show (IsTypeX a f ↔ D.dartCircle (Function.update f.source f.fst true) (a.turnedTail f.fst) =
        D.dartCircle (Function.update f.source f.fst true) (a.head f.snd)) ∧
      (IsTypeX a f ↔ D.dartCircle (Function.update f.source f.snd true) (a.turnedTail f.snd) =
        D.dartCircle (Function.update f.source f.snd true) (a.head f.fst))
  rw [dartCircle_turnedTail a f.fst (Function.update_self ..),
    dartCircle_turnedTail a f.snd (Function.update_self ..),
    (dartCircle_head_tail a ((Function.update_of_ne hne.symm true f.source).trans hb)).1,
    (dartCircle_head_tail a ((Function.update_of_ne hne true f.source).trans ha)).1]
  have key := KhovanovB.LadybugFace.dartCircle_under_iff D.isPlanar hne ha hb hall hsep
    (isOver_underTail a f.fst) (isOver_underTail a f.snd)
  have hX : IsTypeX a f ↔
      D.dartCircle (Function.update f.source f.snd true) (f.fst, underTail a f.fst) =
        D.dartCircle (Function.update f.source f.snd true) (f.snd, underTail a f.snd) := by
    constructor
    · rintro ⟨-, i, hi, e₁, e₂⟩
      rw [dartCircle_turnedTail a f.fst (Function.update_self ..)] at e₁
      rw [dartCircle_turnedTail a f.snd (Function.update_self ..)] at e₂
      rw [KhovanovB.LadybugFace.right_inj_fst D.isPlanar ha hall
        ((KhovanovB.LadybugFace.smooth_eq_succ_iff _ _ _).2
          ((isOver_underTail a f.fst).trans ha.symm)) hi e₁]
      exact e₂.symm
    · intro e
      exact ⟨⟨hne, ha, hb, hall, hsep⟩, underTail a f.fst,
        (KhovanovB.LadybugFace.smooth_eq_succ_iff _ _ _).2
          ((isOver_underTail a f.fst).trans ha.symm),
        dartCircle_turnedTail a f.fst (Function.update_self ..),
        (dartCircle_turnedTail a f.snd (Function.update_self ..)).trans e.symm⟩
  exact ⟨hX.trans key.symm, hX.trans eq_comm⟩

/-- Property. With `xᵢ` for tail minus head of the arrow at a crossing and `yⱼ` for that of the
turned arrow, one has `yⱼ + xᵢ = 0` at both middle vertices of a square of type X and `yⱼ - xᵢ = 0`
at both middle vertices of a square of type Y. -/
theorem relation_typeX_typeY {R : Type} [CommRing R] {D : PD} (a : Arrows D) (f : Face D) :
    (IsTypeX a f →
      splitDifference R a f.edge₁ + (circleGen R D f.edge₁.target (a.tail f.snd) -
          circleGen R D f.edge₁.target (a.head f.snd)) = 0 ∧
        splitDifference R a f.edge₃ + (circleGen R D f.edge₃.target (a.tail f.fst) -
          circleGen R D f.edge₃.target (a.head f.fst)) = 0) ∧
      (IsTypeY a f →
      splitDifference R a f.edge₁ - (circleGen R D f.edge₁.target (a.tail f.snd) -
          circleGen R D f.edge₁.target (a.head f.snd)) = 0 ∧
        splitDifference R a f.edge₃ - (circleGen R D f.edge₃.target (a.tail f.fst) -
          circleGen R D f.edge₃.target (a.head f.fst)) = 0) := by
  -- two circles at the crossing of the edge and at the other crossing
  have two : ∀ {s : D.State} {c d : D.Crossing} (hc : s c = false)
      (_ : D.dartCircle s (c, 0) = D.dartCircle s (c, 2))
      (_ : D.dartCircle s (d, 0) = D.dartCircle s (c, 0))
      (_ : D.dartCircle s (d, 2) = D.dartCircle s (c, 0))
      (_ : D.dartCircle (Function.update s c true) (a.tail d) ≠
        D.dartCircle (Function.update s c true) (a.head d)),
      (D.dartCircle (Function.update s c true) (a.turnedTail c) =
          D.dartCircle (Function.update s c true) (a.head d) →
        D.dartCircle (Function.update s c true) (a.turnedHead c) =
          D.dartCircle (Function.update s c true) (a.tail d)) ∧
      (D.dartCircle (Function.update s c true) (a.turnedTail c) ≠
          D.dartCircle (Function.update s c true) (a.head d) →
        D.dartCircle (Function.update s c true) (a.turnedHead c) =
            D.dartCircle (Function.update s c true) (a.head d) ∧
          D.dartCircle (Function.update s c true) (a.turnedTail c) =
            D.dartCircle (Function.update s c true) (a.tail d)) := by
    intro s c d hc h h0 h2 hd
    rcases KhovanovB.LadybugFace.merge_or_split D.isPlanar s c hc with ⟨hne, -, -⟩ | ⟨-, hn, hr⟩
    · exact absurd h hne
    set t := Function.update s c true
    have hcd : ∀ i, D.dartCircle s (d, i) = D.dartCircle s (c, 0) := fun i =>
      (KhovanovB.LadybugFace.dartCircle_eq_or s d i).elim (·.trans h0) (·.trans h2)
    have hcc : ∀ i, D.dartCircle s (c, i) = D.dartCircle s (c, 0) := fun i =>
      (KhovanovB.LadybugFace.dartCircle_eq_or s c i).elim id (·.trans h.symm)
    have hd' : ∀ i, D.dartCircle t (d, i) = D.dartCircle t (c, 0) ∨
        D.dartCircle t (d, i) = D.dartCircle t (c, 2) := fun i => by
      rcases (hr (d, i) (c, 0)).1 (hcd i) with e | ⟨e, -⟩
      · exact Or.inl e
      · exact e
    have hT := KhovanovB.LadybugFace.dartCircle_eq_or t c (a.turnedTail c).2
    have hH := KhovanovB.LadybugFace.dartCircle_eq_or t c (a.turnedHead c).2
    have hne : D.dartCircle t (a.turnedTail c) ≠ D.dartCircle t (a.turnedHead c) := fun e =>
      hn ((turnedTail_eq_turnedHead_iff a t).1 e)
    have e₁ : (c, (a.turnedTail c).2) = a.turnedTail c := rfl
    have e₂ : (c, (a.turnedHead c).2) = a.turnedHead c := rfl
    rw [e₁] at hT
    rw [e₂] at hH
    rcases hT with hT | hT <;> rcases hH with hH | hH <;>
      rcases hd' (a.tail d).2 with kt | kt <;> rcases hd' (a.head d).2 with kh | kh <;>
      simp_all [Arrows.tail, Arrows.head]
  have cgen : ∀ {t : D.State} {x y : D.Dart}, D.dartCircle t x = D.dartCircle t y →
      circleGen R D t x = circleGen R D t y := fun h => by rw [circleGen, circleGen, h]
  have main : ∀ h : KhovanovB.IsLadybug D f.source f.fst f.snd,
      (IsTypeX a f →
        splitDifference R a f.edge₁ + (circleGen R D f.edge₁.target (a.tail f.snd) -
            circleGen R D f.edge₁.target (a.head f.snd)) = 0 ∧
          splitDifference R a f.edge₃ + (circleGen R D f.edge₃.target (a.tail f.fst) -
            circleGen R D f.edge₃.target (a.head f.fst)) = 0) ∧
        (¬ IsTypeX a f →
        splitDifference R a f.edge₁ - (circleGen R D f.edge₁.target (a.tail f.snd) -
            circleGen R D f.edge₁.target (a.head f.snd)) = 0 ∧
          splitDifference R a f.edge₃ - (circleGen R D f.edge₃.target (a.tail f.fst) -
            circleGen R D f.edge₃.target (a.head f.fst)) = 0) := by
    intro h
    have hrel := typeX_iff_relation a f h
    obtain ⟨hne, ha, hb, hall, hsep⟩ := h
    have hx : D.dartCircle f.edge₁.target (a.tail f.snd) ≠
        D.dartCircle f.edge₁.target (a.head f.snd) :=
      fun e => hsep ((tail_eq_head_iff a _ _).1 e)
    have hy : D.dartCircle f.edge₃.target (a.tail f.fst) ≠
        D.dartCircle f.edge₃.target (a.head f.fst) :=
      fun e => KhovanovB.LadybugFace.ne_swap D.isPlanar hne ha hb hall hsep
        ((tail_eq_head_iff a _ _).1 e)
    have t₁ := two (d := f.snd) ha ((hall 0 0).trans (hall 2 0).symm) (hall 0 0).symm
      (hall 0 2).symm hx
    have t₃ := two (d := f.fst) hb ((hall 0 0).symm.trans (hall 0 2)) (hall 0 0) (hall 2 0) hy
    constructor
    · intro hX
      constructor
      · show circleGen R D f.edge₁.target (a.turnedTail f.fst) -
          circleGen R D f.edge₁.target (a.turnedHead f.fst) + _ = 0
        rw [cgen (hrel.1.1 hX), cgen (t := f.edge₁.target) (t₁.1 (hrel.1.1 hX))]
        exact (sub_add_sub_cancel _ _ _).trans (sub_self _)
      · show circleGen R D f.edge₃.target (a.turnedTail f.snd) -
          circleGen R D f.edge₃.target (a.turnedHead f.snd) + _ = 0
        rw [cgen (hrel.2.1 hX), cgen (t := f.edge₃.target) (t₃.1 (hrel.2.1 hX))]
        exact (sub_add_sub_cancel _ _ _).trans (sub_self _)
    · intro hX
      constructor
      · show circleGen R D f.edge₁.target (a.turnedTail f.fst) -
          circleGen R D f.edge₁.target (a.turnedHead f.fst) - _ = 0
        rw [cgen (t := f.edge₁.target) (t₁.2 fun e => hX (hrel.1.2 e)).2, cgen (t := f.edge₁.target) (t₁.2 fun e => hX (hrel.1.2 e)).1]
        exact sub_self _
      · show circleGen R D f.edge₃.target (a.turnedTail f.snd) -
          circleGen R D f.edge₃.target (a.turnedHead f.snd) - _ = 0
        rw [cgen (t := f.edge₃.target) (t₃.2 fun e => hX (hrel.2.2 e)).2, cgen (t := f.edge₃.target) (t₃.2 fun e => hX (hrel.2.2 e)).1]
        exact sub_self _
  exact ⟨fun hX => (main hX.1).1 hX,
    fun hY => (main hY.1).2 fun hX => (typeX_iff_not_typeY a f hY.1).1 hX hY⟩

/-- Value. On two overlapping circles with equal labels the turned arrow at the first crossing
starts on the circle at which the arrow at the second ends, and with different labels it does
not. -/
theorem relation_overlap (a : Arrows overlap) :
    overlap.dartCircle (Function.update (fun _ => false) (0 : Fin 2) true)
        (a.turnedTail (0 : Fin 2)) =
      overlap.dartCircle (Function.update (fun _ => false) (0 : Fin 2) true)
        (a.head (1 : Fin 2)) ↔ a (0 : Fin 2) = a (1 : Fin 2) := by
  revert a
  unfold Arrows.turnedTail Arrows.tail Arrows.head
  decide +kernel

/-- The signs that are `-1` on one edge and `1` on the others. -/
def flipAt {D : PD} (e₀ : Edge D) : Edge D → ℤˣ := fun e => if e = e₀ then -1 else 1

/-- On a square the signs `-1` on one of its edges make it odd. -/
theorem sign_flipAt_overlap (f : Face overlap) : f.sign (flipAt overlapFace.edge₁) = -1 := by
  obtain ⟨s, x, y, hxy, hx, hy⟩ := f
  revert s x y
  unfold Face.sign flipAt Face.edge₁ Face.edge₂ Face.edge₃ Face.edge₄ overlapFace
  decide +kernel

/-- On a square of the Hopf diagram the signs `-1` on one edge make it odd. -/
theorem sign_flipAt_hopf (f : Face Example.hopf) : f.sign (flipAt hopfFace.edge₁) = -1 := by
  obtain ⟨s, x, y, hxy, hx, hy⟩ := f
  revert s x y
  unfold Face.sign flipAt Face.edge₁ Face.edge₂ Face.edge₃ Face.edge₄ hopfFace
  decide +kernel

/-- All signs `1` make every face even. -/
theorem sign_one {D : PD} (f : Face D) : f.sign (fun _ => (1 : ℤˣ)) = 1 := by simp [Face.sign]

/-- Value. On two overlapping circles all signs `1` form an assignment of type X exactly when
the square is of type X, and of type Y exactly when it is of type Y. -/
theorem assignment_overlap_one (a : Arrows overlap) :
    (IsTypeXAssignment a (fun _ => 1) ↔ a (0 : Fin 2) = a (1 : Fin 2)) ∧
      (IsTypeYAssignment a (fun _ => 1) ↔ a (0 : Fin 2) ≠ a (1 : Fin 2)) := by
  constructor <;> refine ⟨fun h => ?_, fun h f => ⟨fun _ => sign_one f, ?_⟩⟩
  · by_contra hne
    have := (h overlapFace).2 (Or.inr ((type_overlap a _).2.2 hne))
    simp [sign_one] at this
  · rintro (hC | hY)
    · exact absurd hC (path_overlap a f).2.2.2
    · exact absurd h ((type_overlap a f).2.1 hY)
  · intro he
    have := (h overlapFace).2 (Or.inr ((type_overlap a _).1.2 he))
    simp [sign_one] at this
  · rintro (hC | hX)
    · exact absurd hC (path_overlap a f).2.2.2
    · exact absurd ((type_overlap a f).1.1 hX) h

/-- Value. On two overlapping circles both types of assignment exist for all arrows. -/
theorem exists_assignments_overlap (a : Arrows overlap) :
    (∃ ε, IsTypeXAssignment a ε) ∧ ∃ ε, IsTypeYAssignment a ε := by
  by_cases h : a (0 : Fin 2) = a (1 : Fin 2)
  · refine ⟨⟨_, (assignment_overlap_one a).1.2 h⟩, flipAt overlapFace.edge₁, fun f =>
      ⟨?_, fun _ => sign_flipAt_overlap f⟩⟩
    rintro (hA | hY)
    · exact absurd hA (path_overlap a f).2.2.1
    · exact absurd h ((type_overlap a f).2.1 hY)
  · refine ⟨⟨flipAt overlapFace.edge₁, fun f => ⟨?_, fun _ => sign_flipAt_overlap f⟩⟩,
      _, (assignment_overlap_one a).2.2 h⟩
    rintro (hA | hX)
    · exact absurd hA (path_overlap a f).2.2.1
    · exact absurd ((type_overlap a f).1.1 hX) h

/-- Value. On the Hopf diagram all signs `1` form an assignment of either type exactly when the
arrows differ, that is when the square is of type A. -/
theorem assignment_hopf_one (a : Arrows Example.hopf) :
    (IsTypeXAssignment a (fun _ => 1) ↔ a (0 : Fin 2) ≠ a (1 : Fin 2)) ∧
      (IsTypeYAssignment a (fun _ => 1) ↔ a (0 : Fin 2) ≠ a (1 : Fin 2)) := by
  constructor <;> refine ⟨fun h he => ?_, fun h f => ⟨fun _ => sign_one f, ?_⟩⟩
  · have := (h hopfFace).2 (Or.inl ((type_hopf a _).1.2 he))
    simp [sign_one] at this
  · rintro (hC | hY)
    · exact absurd ((type_hopf a f).1.1 hC) h
    · exact absurd hY (type_hopf a f).2.2.2
  · have := (h hopfFace).2 (Or.inl ((type_hopf a _).1.2 he))
    simp [sign_one] at this
  · rintro (hC | hX)
    · exact absurd ((type_hopf a f).1.1 hC) h
    · exact absurd hX (type_hopf a f).2.2.1

/-- Value. On the Hopf diagram with equal arrows one sign `-1` gives an assignment of both
types. -/
theorem assignment_hopf_flip (a : Arrows Example.hopf) (h : a (0 : Fin 2) = a (1 : Fin 2)) :
    IsTypeXAssignment a (flipAt hopfFace.edge₁) ∧ IsTypeYAssignment a (flipAt hopfFace.edge₁) := by
  refine ⟨fun f => ⟨?_, fun _ => sign_flipAt_hopf f⟩, fun f => ⟨?_, fun _ => sign_flipAt_hopf f⟩⟩
  · rintro (hA | hX)
    · exact absurd h ((type_hopf a f).2.1.1 hA)
    · exact absurd hX (type_hopf a f).2.2.1
  · rintro (hA | hY)
    · exact absurd h ((type_hopf a f).2.1.1 hA)
    · exact absurd hY (type_hopf a f).2.2.2

/-- Value. On two overlapping circles one sign `-1` gives an assignment of type X exactly when the
square is of type Y, and of type Y exactly when it is of type X: a square of type X must be even
for the first, one of type Y for the second. -/
theorem assignment_overlap_flip (a : Arrows overlap) :
    (IsTypeXAssignment a (flipAt overlapFace.edge₁) ↔ a (0 : Fin 2) ≠ a (1 : Fin 2)) ∧
      (IsTypeYAssignment a (flipAt overlapFace.edge₁) ↔ a (0 : Fin 2) = a (1 : Fin 2)) := by
  constructor <;> refine ⟨fun h => ?_, fun h f => ⟨?_, fun _ => sign_flipAt_overlap f⟩⟩
  · intro he
    have := (h overlapFace).1 (Or.inr ((type_overlap a _).1.2 he))
    simp [sign_flipAt_overlap] at this
  · rintro (hA | hX)
    · exact absurd hA (path_overlap a f).2.2.1
    · exact absurd ((type_overlap a f).1.1 hX) h
  · by_contra hne
    have := (h overlapFace).1 (Or.inr ((type_overlap a _).2.2 hne))
    simp [sign_flipAt_overlap] at this
  · rintro (hA | hY)
    · exact absurd hA (path_overlap a f).2.2.1
    · exact absurd h ((type_overlap a f).2.1 hY)

/-- Value. On the Hopf diagram with different arrows, where the square is of type A, one sign
`-1` gives an assignment of neither type. -/
theorem not_assignment_hopf_flip (a : Arrows Example.hopf)
    (h : a (0 : Fin 2) ≠ a (1 : Fin 2)) :
    ¬ IsTypeXAssignment a (flipAt hopfFace.edge₁) ∧
      ¬ IsTypeYAssignment a (flipAt hopfFace.edge₁) := by
  constructor <;> intro hε <;>
    (have := (hε hopfFace).1 (Or.inl ((type_hopf a _).2.1.2 h)); simp [sign_flipAt_hopf] at this)

/-- Value. On the Hopf diagram all signs `1` make the square anticommute exactly when the arrows
differ. -/
theorem anticommuting_hopf_one (a : Arrows Example.hopf) :
    IsAnticommuting a (fun _ => 1) ↔ a (0 : Fin 2) ≠ a (1 : Fin 2) := by
  simp only [IsAnticommuting, mul_one, Units.val_one, one_smul]
  refine ⟨fun h => (type_hopf a hopfFace).2.1.1 ⟨?_, eq_neg_of_add_eq_zero_left (h hopfFace)⟩,
    fun h f => ?_⟩
  · intro h0
    rcases em (a (0 : Fin 2) = a (1 : Fin 2)) with he | he
    · exact ((type_hopf a hopfFace).1.2 he).1 h0
    · exact ((type_hopf a hopfFace).2.1.2 he).1 h0
  · rw [((type_hopf a f).2.1.2 h).2, neg_add_cancel]

/-- Value. On two overlapping circles every choice of signs makes the square anticommute, its
composites being zero. -/
theorem anticommuting_overlap (a : Arrows overlap) (ε : Edge overlap → ℤˣ) :
    IsAnticommuting a ε := fun f => by
  simp [(path_overlap a f).1, (path_overlap a f).2.1]

/-- Property. Every face is of one of the four types, of at most one of the types A and C, and
of neither when it is a ladybug configuration; on the faces of types X and Y both composites
vanish. -/
theorem face_types {D : PD} (a : Arrows D) (f : Face D) :
    (IsTypeA a f ∨ IsTypeC a f ∨ IsTypeX a f ∨ IsTypeY a f) ∧
      ¬ (IsTypeA a f ∧ IsTypeC a f) ∧
      (IsTypeX a f ∨ IsTypeY a f →
        f.path ℤ a = 0 ∧ f.path' ℤ a = 0 ∧ ¬ IsTypeA a f ∧ ¬ IsTypeC a f) := by
  refine ⟨(face_type a f).1, fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨hne, hA⟩, -, hC⟩ := h
    rcases face_kind ℤ a false f with ⟨-, hn, -⟩ | ⟨h0, -, -⟩
    · refine two_ne_zero (hn 2 ?_)
      rw [two_smul]
      nth_rewrite 1 [hA]
      rw [← hC, neg_add_cancel]
    · exact hne h0
  · obtain ⟨h0, h0'⟩ := (face_type a f).2 h
    exact ⟨h0, h0', fun hA => hA.1 h0, fun hC => hC.1 h0⟩

/-- The diagram of the unknot with two curls. -/
abbrev curls : PD := Example.twoCrossingUnknot.crossingChange (0 : Fin 2)

/-- The square of the two curls. -/
def curlsFace : Face curls :=
  ⟨fun _ => false, (0 : Fin 2), (1 : Fin 2), show (0 : Fin 2) < 1 by decide, rfl, rfl⟩

/-- The square of the mirror image of the two curls. -/
def mirrorCurlsFace : Face curls.mirror :=
  ⟨fun _ => false, (0 : Fin 2), (1 : Fin 2), show (0 : Fin 2) < 1 by decide, rfl, rfl⟩

/-- Value. Two curls that both split give a face of type A, and two that both merge a face of
type C, for all arrows. -/
theorem type_curls (a : Arrows curls) (b : Arrows curls.mirror) :
    IsTypeA a curlsFace ∧ IsTypeC b mirrorCurlsFace := by
  have h := face_split_split (R := ℤ) (a := a) (f := curlsFace) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h' := face_merge_merge (R := ℤ) (a := b) (f := mirrorCurlsFace) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨⟨fun h0 => one_ne_zero (h.1 1 (by rw [h0, smul_zero])), by simpa using h.2⟩,
    ⟨fun h0 => one_ne_zero (h'.1 1 (by rw [h0, smul_zero])), by simpa using h'.2⟩⟩

/-- Property. Sign assignments of both types exist for every diagram and all arrows, and each
makes every face anticommute. -/
theorem exists_assignments_anticommuting {D : PD} (a : Arrows D) :
    (∃ ε, IsTypeXAssignment a ε ∧ IsAnticommuting a ε) ∧
      ∃ ε, IsTypeYAssignment a ε ∧ IsAnticommuting a ε := by
  obtain ⟨ε, hε⟩ := exists_isTypeXAssignment a
  obtain ⟨ε', hε'⟩ := exists_isTypeYAssignment a
  exact ⟨⟨ε, hε, isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment (Or.inl hε)⟩,
    ⟨ε', hε', isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment (Or.inr hε')⟩⟩

/-- Property. Every assignment of either type makes every face anticommute. -/
theorem anticommuting_of_assignment {D : PD} (a : Arrows D) (ε : Edge D → ℤˣ)
    (h : IsTypeXAssignment a ε ∨ IsTypeYAssignment a ε) : IsAnticommuting a ε :=
  isAnticommuting_of_isTypeXAssignment_or_isTypeYAssignment h

/-- Value. On the Hopf diagram the square of the differential for the signs `1` is the sum of the
two composites around the square, so it is not zero when the arrows are equal. -/
theorem differential_sq_hopf_ne (a : Arrows Example.hopf) (h : a (0 : Fin 2) = a (1 : Fin 2)) :
    differential ℤ a (fun _ => 1) ∘ₗ differential ℤ a (fun _ => 1) ≠ 0 := by
  have hsum : differential ℤ a (fun _ => 1) ∘ₗ differential ℤ a (fun _ => 1) =
      hopfFace.path ℤ a + hopfFace.path' ℤ a := by
    have hu : (Finset.univ : Finset (Edge Example.hopf)) =
        {hopfFace.edge₁, hopfFace.edge₂, hopfFace.edge₃, hopfFace.edge₄} := by
      unfold Face.edge₁ Face.edge₂ Face.edge₃ Face.edge₄ hopfFace
      decide +kernel
    have hne : ∀ e e' : Edge Example.hopf, e.target ≠ e'.source →
        edgeHom ℤ a e' ∘ₗ edgeHom ℤ a e = 0 := fun e e' =>
      KhovanovOdd.edgeHom_comp_of_ne a
    simp only [differential, Units.val_one, Int.cast_one, one_smul, hu]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_pair]
    · simp only [LinearMap.add_comp, LinearMap.comp_add, Face.path, Face.path']
      simp (disch := decide +kernel) only [hne, add_zero, zero_add]
    all_goals decide +kernel
  intro h0
  refine absurd ((anticommuting_hopf_one a).1 fun f => ?_) (not_not.2 h)
  simp only [mul_one, Units.val_one, one_smul]
  rw [face_hopf_eq f, ← hsum, h0]

end SignAssignmentSanity

end OddKhovanov

end
