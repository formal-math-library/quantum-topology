/-
The sutured Khovanov homology of a tangle, from its resolutions and from its closure.
-/
import Canon.Khovanov.TangleHomology
import Canon.Lemmas.Checks.AnnularKhovanov.TangleComplex
import Canon.Lemmas.Khovanov.AnnularBraidRankOne
import Canon.Lemmas.Khovanov.AnnularFiltration
import Canon.Lemmas.Khovanov.Odd.ModTwoComparison

/-!
# The tangle complex and the complex of the closure

The sutured Khovanov homology `KhovanovB.tangleSKhPiece` of an `n`-strand tangle is the part of
annular degree `n` of the homology of its closure.  Grigsby and Ni define it from the resolutions of
a diagram of the tangle itself (`Checks.TangleComplex.boundary`).  The two agree: the generators of
annular degree `n` of the closure are the resolutions that do not backtrack, with `v₊` on the
circles of the arcs and any labels on the other circles, and on them the differential of the closure
is the boundary map of the tangle.

## Main results

* `Checks.TangleComplex.ClosureCode`: an annular code is a code of the closure of a diagram.
* `Checks.TangleComplex.ClosureCode.annularDifferential_toClosure`: the complexes agree.
* `Checks.TangleComplex.nonempty_tangleSKhPiece_linearEquiv`: so do their homologies, in every
  bidegree.
-/

noncomputable section

namespace Checks.TangleComplex

open Diagram Function

variable {n : ℕ}

/-- Two points of the diagram lie on one arc of its closure: they are joined by arcs of the diagram
and by the gluing of the end points of the bottom line to those above them. -/
def seamSetoid (D : TangleB.PD n n) : Setoid (Point D) :=
  Relation.EqvGen.setoid fun x y =>
    (∃ d, x = Sum.inl d ∧ y = Sum.inl (D.edge d)) ∨
      ∃ i, x = endPoint D (Sum.inl i) ∧ y = endPoint D (Sum.inr i)

/-- The annular code `A` is a code of the closure of the tangle diagram `D`, in which the bottom
line of the strip is glued to its top line to give an annulus: the crossings are those of `D`, the
arcs are those of `D` joined at the glued end points, and the path from the inner to the outer
boundary runs along the glued line. -/
structure ClosureCode (D : TangleB.PD n n) (A : AnnularPD) where
  /-- A crossing of the diagram as a crossing of the closure. -/
  crossing : D.Crossing ≃ A.toPD.Crossing
  /-- The arcs of the closure. -/
  arc : Quotient (seamSetoid D) ≃ A.toPD.Edge
  /-- The ends at a crossing are numbered alike in the diagram and in its closure. -/
  arc_strand : ∀ c k, arc (Quotient.mk _ (strand D c k)) = A.toPD.edgeOf (crossing c, k)
  /-- The strand in front at a crossing is kept. -/
  isOver_crossing : ∀ c k, A.toPD.isOver (crossing c, k) = D.isOver (c, k)
  /-- The path crosses the closure at the glued end points. -/
  length_gamma : A.gamma.length = n
  /-- The path crosses the glued end points in their order. -/
  sideEdge_gamma : ∀ i, A.toPD.sideEdge (A.gamma.get i) =
    arc (Quotient.mk _ (endPoint D (Sum.inl (Fin.cast length_gamma i))))

namespace ClosureCode

variable {D : TangleB.PD n n} {A : AnnularPD} (K : ClosureCode D A)

/-- The circle of a state of the closure through a point of the tangle. -/
def pointCircle (t : A.toPD.State) (x : Point D) : A.toPD.Circle t :=
  A.toPD.circleOf t (K.arc (Quotient.mk _ x))

/-- The circle through an end at a crossing. -/
theorem pointCircle_strand (t : A.toPD.State) (c : D.Crossing) (k : ZMod 4) :
    K.pointCircle t (strand D c k) = A.toPD.dartCircle t (K.crossing c, k) := by
  rw [pointCircle, K.arc_strand, A.toPD.circleOf_edgeOf]

/-- Every circle of the closure passes through a point of the tangle. -/
theorem pointCircle_surjective (t : A.toPD.State) : Surjective (K.pointCircle t) := by
  intro C
  obtain ⟨e, rfl⟩ := A.toPD.circleOf_surjective t C
  obtain ⟨x, hx⟩ := Quotient.exists_rep (K.arc.symm e)
  exact ⟨x, by rw [pointCircle, hx, Equiv.apply_symm_apply]⟩

/-- The two ends of an arc of the diagram lie on one circle. -/
theorem pointCircle_edge (t : A.toPD.State) (d : D.Dart) :
    K.pointCircle t (Sum.inl (D.edge d)) = K.pointCircle t (Sum.inl d) :=
  congrArg (fun q => A.toPD.circleOf t (K.arc q)) (Quotient.sound
    (show seamSetoid D _ _ from Relation.EqvGen.rel _ _ (Or.inl ⟨d, rfl, rfl⟩))).symm

/-- Glued end points lie on one circle. -/
theorem pointCircle_top (t : A.toPD.State) (i : Fin n) :
    K.pointCircle t (endPoint D (Sum.inr i)) = K.pointCircle t (endPoint D (Sum.inl i)) :=
  congrArg (fun q => A.toPD.circleOf t (K.arc q)) (Quotient.sound
    (show seamSetoid D _ _ from Relation.EqvGen.rel _ _ (Or.inr ⟨i, rfl, rfl⟩))).symm

/-- The circles met by the path are those through the end points. -/
theorem meetingCircle_eq (t : A.toPD.State) (i : Fin A.gamma.length) :
    A.meetingCircle t i = K.pointCircle t (endPoint D (Sum.inl (Fin.cast K.length_gamma i))) := by
  rw [AnnularPD.meetingCircle, K.sideEdge_gamma, pointCircle]

variable {s : D.State} {t : A.toPD.State}

/-- The arcs that replace a crossing are the same in the diagram and in its closure. -/
theorem smooth_crossing (hst : ∀ c, t (K.crossing c) = s c) (w : D.Crossing × ZMod 4) :
    A.toPD.smooth t (K.crossing w.1, w.2) =
      (K.crossing (D.smooth s w).1, (D.smooth s w).2) := by
  unfold Diagram.PD.smooth TangleB.PD.smooth
  simp only [K.isOver_crossing, hst]
  split_ifs <;> rfl

/-- Components lie on circles. -/
theorem pointCircle_eq_of_component_eq (hst : ∀ c, t (K.crossing c) = s c) {x y : Point D}
    (h : component D s x = component D s y) : K.pointCircle t x = K.pointCircle t y := by
  refine eq_of_component_eq (K.pointCircle_edge t) (fun w => ?_) h
  rw [show (Sum.inl (Sum.inl (D.smooth s w)) : Point D) =
    strand D (D.smooth s w).1 (D.smooth s w).2 from rfl, pointCircle_strand,
    show (Sum.inl (Sum.inl w) : Point D) = strand D w.1 w.2 from rfl, pointCircle_strand,
    ← K.smooth_crossing hst, A.toPD.dartCircle_smooth]

/-- In a resolution that does not backtrack a circle of the closure contains one component. -/
theorem component_eq_of_pointCircle_eq (hst : ∀ c, t (K.crossing c) = s c)
    (hs : ¬ Backtracks D s) {x y : Point D} (h : K.pointCircle t x = K.pointCircle t y) :
    component D s x = component D s y := by
  obtain ⟨g, hg⟩ : ∃ g : Quotient (seamSetoid D) → Component D s,
      ∀ x, g (Quotient.mk _ x) = component D s x := by
    refine ⟨Quotient.lift (component D s) fun x y hxy => ?_, fun _ => rfl⟩
    have hxy' : Relation.EqvGen _ x y := hxy
    induction hxy' with
    | rel x y h =>
      rcases h with ⟨d, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
      · exact (component_edge d).symm
      · exact (component_top_eq_bottom hs i).symm
    | refl x => rfl
    | symm x y _ ih => exact (ih ‹_›).symm
    | trans x y z h₁ h₂ ih₁ ih₂ => exact (ih₁ h₁).trans (ih₂ h₂)
  have hgd : ∀ c k, g (K.arc.symm (A.toPD.edgeOf (K.crossing c, k))) =
      component D s (strand D c k) := fun c k => by
    rw [← K.arc_strand, Equiv.symm_apply_apply, hg]
  have key : ∀ e e', A.toPD.circleOf t e = A.toPD.circleOf t e' →
      g (K.arc.symm e) = g (K.arc.symm e') := by
    rintro (q | l) (q' | l') he
    · induction q using Quotient.ind with | _ d
      induction q' using Quotient.ind with | _ d'
      have hdd : Relation.EqvGen _ d d' := (A.toPD.dartCircle_eq_iff_circleSetoid t d d').1 he
      clear he
      induction hdd with
      | rel d d' h =>
        rcases h with rfl | rfl
        · refine congrArg (fun e => g (K.arc.symm e)) ?_
          exact congrArg Sum.inl (Quotient.sound (Or.inr rfl))
        · obtain ⟨⟨c, k⟩, rfl⟩ : ∃ w : D.Crossing × ZMod 4, (K.crossing w.1, w.2) = d :=
            ⟨(K.crossing.symm d.1, d.2), by simp⟩
          have h1 := hgd c k
          have h2 := hgd (D.smooth s (c, k)).1 (D.smooth s (c, k)).2
          rw [← K.smooth_crossing hst] at h2
          exact h1.trans ((component_smooth (c, k)).symm.trans h2.symm)
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    · induction q using Quotient.ind with | _ d
      exact absurd he (A.toPD.dartCircle_ne_loopCircle t d l')
    · induction q' using Quotient.ind with | _ d'
      exact absurd he.symm (A.toPD.dartCircle_ne_loopCircle t d' l)
    · rw [A.toPD.loopCircle_injective t he]
  have := key _ _ h
  rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hg, hg] at this

/-- The path meets each circle at most once exactly when the resolution does not backtrack. -/
theorem meetingCircle_injective_iff (hst : ∀ c, t (K.crossing c) = s c) :
    Injective (A.meetingCircle t) ↔ ¬ Backtracks D s := by
  constructor
  · rintro h ⟨i, j, hij, he⟩
    have h1 := K.pointCircle_eq_of_component_eq hst he
    rw [K.pointCircle_top, K.pointCircle_top] at h1
    have h2 : A.meetingCircle t (Fin.cast K.length_gamma.symm i) =
        A.meetingCircle t (Fin.cast K.length_gamma.symm j) := by
      rw [K.meetingCircle_eq, K.meetingCircle_eq]
      exact h1
    exact hij (Fin.cast_injective _ (h h2))
  · intro h i j hij
    rw [K.meetingCircle_eq, K.meetingCircle_eq] at hij
    exact Fin.cast_injective _ (component_bottom_injective h
      (K.component_eq_of_pointCircle_eq hst h hij))

/-- The arcs are the components on the circles that the path meets. -/
theorem isArc_iff (hst : ∀ c, t (K.crossing c) = s c) (hs : ¬ Backtracks D s) (x : Point D) :
    IsArc (component D s x) ↔ ∃ i, A.meetingCircle t i = K.pointCircle t x := by
  constructor
  · rintro ⟨p, hp⟩
    rw [← K.pointCircle_eq_of_component_eq hst hp]
    rcases p with i | i
    · exact ⟨Fin.cast K.length_gamma.symm i, K.meetingCircle_eq t _⟩
    · exact ⟨Fin.cast K.length_gamma.symm i, (K.meetingCircle_eq t _).trans
        (K.pointCircle_top t i).symm⟩
  · rintro ⟨i, hi⟩
    rw [K.meetingCircle_eq] at hi
    exact ⟨_, K.component_eq_of_pointCircle_eq hst hs hi⟩

/-- The generators of the top annular degree. -/
theorem kDegree_eq_iff {x : KhovanovB.EnhancedState A.toPD}
    (hst : ∀ c, x.state (K.crossing c) = s c) :
    KhovanovB.kDegree A x = n ↔
      ¬ Backtracks D s ∧ ∀ i, x.label (A.meetingCircle x.state i) = false := by
  have hess : Injective (A.meetingCircle x.state) → ∀ C,
      A.IsEssential x.state C ↔ ∃ i, A.meetingCircle x.state i = C := by
    intro hinj C
    constructor
    · intro h
      obtain ⟨i, hi⟩ := Finset.card_pos.1 h.pos
      exact ⟨i, (Finset.mem_filter.1 hi).2⟩
    · rintro ⟨i, rfl⟩
      have h1 : (Finset.univ.filter fun j => A.meetingCircle x.state j =
          A.meetingCircle x.state i) = {i} := by
        ext j
        simp [hinj.eq_iff]
      unfold AnnularPD.IsEssential
      rw [h1, Finset.card_singleton]
      exact odd_one
  rw [← K.meetingCircle_injective_iff hst]
  constructor
  · intro h
    rw [← K.length_gamma] at h
    obtain ⟨hinj, hlab⟩ := KhovanovB.injective_meetingCircle_of_kDegree_eq h
    exact ⟨hinj, fun i => hlab _ ((hess hinj _).2 ⟨i, rfl⟩)⟩
  · rintro ⟨hinj, hlab⟩
    have h1 : (Finset.univ.filter fun C => A.IsEssential x.state C ∧ x.label C = false) =
        Finset.univ.image (A.meetingCircle x.state) := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hess hinj]
      constructor
      · exact fun h => h.1
      · rintro ⟨i, rfl⟩
        exact ⟨⟨i, rfl⟩, hlab i⟩
    have h2 : (Finset.univ.filter fun C => A.IsEssential x.state C ∧ x.label C = true) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun C _ h => ?_
      obtain ⟨i, rfl⟩ := (hess hinj C).1 h.1
      rw [hlab] at h
      exact Bool.false_ne_true h.2
    unfold KhovanovB.kDegree
    rw [h1, h2, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      K.length_gamma, Finset.card_empty, Nat.cast_zero, sub_zero]

/-- Changing the resolution of a crossing in the diagram and in its closure. -/
theorem update_crossing (hst : ∀ c, t (K.crossing c) = s c) (c c' : D.Crossing) :
    update t (K.crossing c) true (K.crossing c') = update s c true c' := by
  by_cases h : c' = c
  · subst h
    rw [update_self, update_self]
  · rw [update_of_ne h, update_of_ne (K.crossing.injective.ne h), hst]

include K in
/-- Between resolutions that do not backtrack two components are merged or one is split. -/
theorem merge_or_split {c : D.Crossing} (hc : s c = false) (hs : ¬ Backtracks D s)
    (hs' : ¬ Backtracks D (update s c true)) :
    (component D s (strand D c 0) ≠ component D s (strand D c 2) ∧
      ∀ x y, component D s x = component D s y →
        component D (update s c true) x = component D (update s c true) y) ∨
    (component D s (strand D c 0) = component D s (strand D c 2) ∧
      (∀ x y, component D (update s c true) x = component D (update s c true) y →
        component D s x = component D s y) ∧
      ∀ x y, component D s x = component D s y →
        component D (update s c true) x = component D (update s c true) y ∨
        (component D (update s c true) x = component D (update s c true) (strand D c 0) ∨
          component D (update s c true) x = component D (update s c true) (strand D c 2)) ∧
        (component D (update s c true) y = component D (update s c true) (strand D c 0) ∨
          component D (update s c true) y = component D (update s c true) (strand D c 2))) := by
  obtain ⟨t, hst⟩ : ∃ t : A.toPD.State, ∀ c, t (K.crossing c) = s c :=
    ⟨s ∘ K.crossing.symm, fun c => by simp⟩
  have hst' := K.update_crossing hst c
  have e1 : ∀ x y, K.pointCircle t x = K.pointCircle t y ↔ component D s x = component D s y :=
    fun x y => ⟨K.component_eq_of_pointCircle_eq hst hs, K.pointCircle_eq_of_component_eq hst⟩
  have e2 : ∀ x y, K.pointCircle (update t (K.crossing c) true) x =
      K.pointCircle (update t (K.crossing c) true) y ↔
        component D (update s c true) x = component D (update s c true) y :=
    fun x y => ⟨K.component_eq_of_pointCircle_eq hst' hs', K.pointCircle_eq_of_component_eq hst'⟩
  rcases A.toPD.isPlanar.circleOf_merge_or_split t (K.crossing c) (by rw [hst, hc]) with
    ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩
  · refine Or.inl ⟨?_, fun x y => ?_⟩
    · rw [← K.arc_strand, ← K.arc_strand] at h1
      exact fun h => h1 ((e1 _ _).2 h)
    · rw [← e1, ← e2]
      exact fun h => (h3 _ _).2 (Or.inl h)
  · simp only [← K.arc_strand] at h1 h3
    refine Or.inr ⟨(e1 _ _).1 h1, fun x y => ?_, fun x y => ?_⟩
    · rw [← e1, ← e2]
      exact fun h => (h3 _ _).2 (Or.inl h)
    · simp only [← e1, ← e2]
      exact (h3 _ _).1

include K in
/-- Between resolutions that do not backtrack there is exactly one map as on the page. -/
theorem existsUnique_isEdgeMap {c : D.Crossing} (hc : s c = false) (hs : ¬ Backtracks D s)
    (hs' : ¬ Backtracks D (update s c true)) : ∃! F, IsEdgeMap D s c F := by
  rcases K.merge_or_split hc hs hs' with ⟨hne, h⟩ | ⟨heq, h1, h2⟩
  · obtain ⟨f, -, hm⟩ := exists_isMergeMap h
    refine ⟨(ExteriorAlgebra.map f).toLinearMap, ⟨fun _ => ⟨_, hm, rfl⟩, fun h => absurd h hne⟩, ?_⟩
    intro F hF
    obtain ⟨m, hm', rfl⟩ := hF.1 hne
    rw [hm'.unique hm]
  · obtain ⟨m, F, hm, hF⟩ := exists_splitMap h1 h2
    refine ⟨F, ⟨fun h => absurd heq h, fun _ => ⟨m, hm, hF⟩⟩, ?_⟩
    intro F' hF'
    obtain ⟨m', hm', hF'⟩ := hF'.2 heq
    obtain rfl := hm'.unique hm
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := hm'.surjective v
    rw [hF, hF']

include K in
/-- Between resolutions that do not backtrack `edgeMap` has the property that defines it. -/
theorem isEdgeMap_edgeMap {c : D.Crossing} (hc : s c = false) (hs : ¬ Backtracks D s)
    (hs' : ¬ Backtracks D (update s c true)) : IsEdgeMap D s c (edgeMap D s c) :=
  Classical.epsilon_spec (K.existsUnique_isEdgeMap hc hs hs').exists

/-- A point of the tangle on a given circle of a state of the closure. -/
def circlePoint (t : A.toPD.State) : A.toPD.Circle t → Point D :=
  surjInv (K.pointCircle_surjective t)

/-- The chosen point lies on the circle. -/
theorem pointCircle_circlePoint (t : A.toPD.State) (C : A.toPD.Circle t) :
    K.pointCircle t (K.circlePoint t C) = C :=
  surjInv_eq (K.pointCircle_surjective t) C

/-- The map from the exterior algebra on the circles of a state of the closure to that of the
resolution of the tangle, which sends a circle to the component on it; arcs are zero. -/
def proj (s : D.State) (t : A.toPD.State) :
    OddKhovanov.CircleExterior (ZMod 2) A.toPD t →ₐ[ZMod 2] Vertex D s :=
  ExteriorAlgebra.map (Finsupp.linearCombination (ZMod 2) fun C => vec D s (K.circlePoint t C))

/-- A circle goes to the component on it. -/
theorem proj_single (hst : ∀ c, t (K.crossing c) = s c) (hs : ¬ Backtracks D s) (x : Point D) :
    K.proj s t (ExteriorAlgebra.ι (ZMod 2) (Finsupp.single (K.pointCircle t x) 1)) =
      gen D s x := by
  rw [proj, ExteriorAlgebra.map_apply_ι, Finsupp.linearCombination_single, one_smul, gen, vec, vec,
    K.component_eq_of_pointCircle_eq hst hs (K.pointCircle_circlePoint t _)]

/-- The circle through an end at a crossing goes to the component through this end. -/
theorem proj_circleGen (hst : ∀ c, t (K.crossing c) = s c) (hs : ¬ Backtracks D s)
    (c : D.Crossing) (k : ZMod 4) :
    K.proj s t (OddKhovanov.circleGen (ZMod 2) A.toPD t (K.crossing c, k)) =
      gen D s (strand D c k) := by
  rw [OddKhovanov.circleGen, ← K.pointCircle_strand, K.proj_single hst hs]

/-- **The maps from a resolution to its successor agree**: the map of the tangle is induced by the
map of the closure modulo the arcs. -/
theorem edgeMap_proj (hst : ∀ c, t (K.crossing c) = s c) {c : D.Crossing} (hc : s c = false)
    (hs : ¬ Backtracks D s) (hs' : ¬ Backtracks D (update s c true))
    (a : OddKhovanov.Arrows A.toPD) (ht : t (K.crossing c) = false)
    (ω : OddKhovanov.CircleExterior (ZMod 2) A.toPD t) :
    edgeMap D s c (K.proj s t ω) =
      K.proj (update s c true) (update t (K.crossing c) true)
        (OddKhovanov.edgeMap (ZMod 2) a ⟨(t, K.crossing c), ht⟩ ω) := by
  have hst' := K.update_crossing hst c
  have hF := K.isEdgeMap_edgeMap hc hs hs'
  have e1 : ∀ x y, K.pointCircle t x = K.pointCircle t y ↔ component D s x = component D s y :=
    fun x y => ⟨K.component_eq_of_pointCircle_eq hst hs, K.pointCircle_eq_of_component_eq hst⟩
  by_cases heq : A.toPD.dartCircle t (K.crossing c, 0) = A.toPD.dartCircle t (K.crossing c, 2)
  · obtain ⟨hne, g, hg, -, hga, hgp⟩ := KhovanovOdd.exists_circleMap_split A.toPD.isPlanar ht heq
    obtain ⟨m, hm, hF⟩ := hF.2 ((e1 _ _).1 (by rw [pointCircle_strand, pointCircle_strand, heq]))
    have hmap : OddKhovanov.edgeMap (ZMod 2) a ⟨(t, K.crossing c), ht⟩ ω =
        OddKhovanov.splitDifference (ZMod 2) a ⟨(t, K.crossing c), ht⟩ *
          OddKhovanov.transferHom (ZMod 2) A.toPD t (update t (K.crossing c) true) ω := by
      rw [OddKhovanov.edgeMap,
        if_pos (show OddKhovanov.Edge.IsSplit ⟨(t, K.crossing c), ht⟩ from heq)]
      rfl
    have hlift : K.proj s t ω = m (K.proj (update s c true) (update t (K.crossing c) true)
        (OddKhovanov.transferHom (ZMod 2) A.toPD t (update t (K.crossing c) true) ω)) := by
      refine AlgHom.congr_fun (φ₂ := m.comp ((K.proj (update s c true)
        (update t (K.crossing c) true)).comp (OddKhovanov.transferHom (ZMod 2) A.toPD t
          (update t (K.crossing c) true)))) (ExteriorAlgebra.hom_ext (Finsupp.lhom_ext' fun C =>
            LinearMap.ext_ring ?_)) ω
      obtain ⟨y, hy⟩ := K.pointCircle_surjective (update t (K.crossing c) true)
        (OddKhovanov.circleTransfer A.toPD t (update t (K.crossing c) true) C)
      have hC : C = K.pointCircle t y := by
        rw [← KhovanovOdd.circleMap_circleTransfer hg C, ← hy]
        exact hg _
      change K.proj s t (ExteriorAlgebra.ι (ZMod 2) (Finsupp.single C 1)) =
        m (K.proj _ _ (OddKhovanov.transferHom (ZMod 2) A.toPD t _
          (ExteriorAlgebra.ι (ZMod 2) (Finsupp.single C 1))))
      rw [OddKhovanov.transferHom, ExteriorAlgebra.map_apply_ι, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, ← hy, K.proj_single hst' hs', hm, hC, K.proj_single hst hs]
    rw [hmap, map_mul, hlift, hF]
    congr 1
    rw [OddKhovanov.splitDifference, map_sub, ZModModule.sub_eq_add]
    rcases KhovanovOdd.dartCircle_turned a _ (K.crossing c) hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [OddKhovanov.circleGen, h1, OddKhovanov.circleGen, h2, ← OddKhovanov.circleGen,
        ← OddKhovanov.circleGen, K.proj_circleGen hst' hs', K.proj_circleGen hst' hs']
    · rw [OddKhovanov.circleGen, h1, OddKhovanov.circleGen, h2, ← OddKhovanov.circleGen,
        ← OddKhovanov.circleGen, K.proj_circleGen hst' hs', K.proj_circleGen hst' hs', add_comm]
  · obtain ⟨-, f, hf, -, -, -⟩ := KhovanovOdd.exists_circleMap_merge A.toPD.isPlanar ht heq
    obtain ⟨m, hm, hF⟩ := hF.1 fun h => heq (by
      rw [← pointCircle_strand, ← pointCircle_strand, (e1 _ _).2 h])
    have hmap : OddKhovanov.edgeMap (ZMod 2) a ⟨(t, K.crossing c), ht⟩ ω =
        OddKhovanov.transferHom (ZMod 2) A.toPD t (update t (K.crossing c) true) ω := by
      rw [OddKhovanov.edgeMap,
        if_neg (show ¬ OddKhovanov.Edge.IsSplit ⟨(t, K.crossing c), ht⟩ from heq)]
      rfl
    rw [hmap, hF]
    refine AlgHom.congr_fun (φ₁ := m.comp (K.proj s t)) (φ₂ := (K.proj (update s c true)
      (update t (K.crossing c) true)).comp (OddKhovanov.transferHom (ZMod 2) A.toPD t
        (update t (K.crossing c) true))) (ExteriorAlgebra.hom_ext (Finsupp.lhom_ext' fun C =>
          LinearMap.ext_ring ?_)) ω
    obtain ⟨x, rfl⟩ := K.pointCircle_surjective t C
    change m (K.proj s t (ExteriorAlgebra.ι (ZMod 2) (Finsupp.single (K.pointCircle t x) 1))) =
      K.proj _ _ (OddKhovanov.transferHom (ZMod 2) A.toPD t _
        (ExteriorAlgebra.ι (ZMod 2) (Finsupp.single (K.pointCircle t x) 1)))
    rw [OddKhovanov.transferHom, ExteriorAlgebra.map_apply_ι, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, KhovanovOdd.circleTransfer_eq hf, K.proj_single hst hs, hm]
    exact (K.proj_single hst' hs' x).symm.trans (congrArg (fun C => K.proj _ _
      (ExteriorAlgebra.ι (ZMod 2) (Finsupp.single C 1))) (hf _).symm)

/-- The map from the chains of the closure to those of the tangle. -/
def total : (∀ t, OddKhovanov.CircleExterior (ZMod 2) A.toPD t) →ₗ[ZMod 2] Chains D :=
  LinearMap.pi fun s => (K.proj s.1 (s.1 ∘ K.crossing.symm)).toLinearMap ∘ₗ
    LinearMap.proj (s.1 ∘ K.crossing.symm)

open Classical in
/-- The map of the chains at one state whose resolution does not backtrack. -/
theorem total_single (hst : ∀ c, t (K.crossing c) = s c) (hs : ¬ Backtracks D s)
    (u : OddKhovanov.CircleExterior (ZMod 2) A.toPD t) :
    K.total (Pi.single t u) = Pi.single (⟨s, hs⟩ : {s : D.State // ¬ Backtracks D s})
      (K.proj s t u) := by
  obtain rfl : t = s ∘ K.crossing.symm := funext fun c => by
    rw [comp_apply, ← hst, Equiv.apply_symm_apply]
  funext s'
  change K.proj s'.1 _ (Pi.single (s ∘ K.crossing.symm) u (s'.1 ∘ K.crossing.symm)) = _
  by_cases h : s' = ⟨s, hs⟩
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne, map_zero]
    intro h'
    exact h (Subtype.ext (K.crossing.symm.surjective.injective_comp_right h'))

open Classical in
/-- The chains at a state whose resolution backtracks go to zero. -/
theorem total_single_of_backtracks (hst : ∀ c, t (K.crossing c) = s c) (hs : Backtracks D s)
    (u : OddKhovanov.CircleExterior (ZMod 2) A.toPD t) : K.total (Pi.single t u) = 0 := by
  funext s'
  change K.proj s'.1 _ (Pi.single t u (s'.1 ∘ K.crossing.symm)) = 0
  rw [Pi.single_eq_of_ne, map_zero]
  rintro rfl
  refine s'.2 ?_
  rwa [show s'.1 = s from funext fun c => by rw [← hst, comp_apply, Equiv.symm_apply_apply]]

open Classical in
/-- **The differentials agree** at a state whose resolution does not backtrack. -/
theorem total_differential (hst : ∀ c, t (K.crossing c) = s c) (hs : ¬ Backtracks D s)
    (a : OddKhovanov.Arrows A.toPD) (ε : OddKhovanov.Edge A.toPD → ℤˣ)
    (ω : OddKhovanov.CircleExterior (ZMod 2) A.toPD t) :
    K.total (OddKhovanov.differential (ZMod 2) a ε (Pi.single t ω)) =
      boundary D (Pi.single (⟨s, hs⟩ : {s : D.State // ¬ Backtracks D s}) (K.proj s t ω)) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp only [OddKhovanov.differential, LinearMap.sum_apply,
    KhovanovOdd.intCast_units_eq_one h2, one_smul, map_sum, boundary]
  obtain ⟨f, hf⟩ : ∃ f : A.toPD.State × A.toPD.Crossing → Chains D, ∀ p, f p =
      if h : p.1 p.2 = false then
        K.total (OddKhovanov.edgeHom (ZMod 2) a ⟨p, h⟩ (Pi.single t ω)) else 0 := ⟨_, fun _ => rfl⟩
  have hl : ∑ e : OddKhovanov.Edge A.toPD, K.total (OddKhovanov.edgeHom (ZMod 2) a e
      (Pi.single t ω)) = ∑ c : D.Crossing, f (t, K.crossing c) := by
    rw [Finset.sum_congr rfl fun e _ => ((hf e.1).trans (dif_pos e.2)).symm,
      ← Finset.sum_subtype (Finset.univ.filter fun p : A.toPD.State × A.toPD.Crossing =>
        p.1 p.2 = false) (fun p => by simp) f, Finset.sum_filter_of_ne (fun p _ hp => by
          by_contra h
          exact hp ((hf p).trans (dif_neg h))), Fintype.sum_prod_type,
      Finset.sum_eq_single t (fun t₁ _ h₁ => Finset.sum_eq_zero fun c _ => ?_)
        (fun h => absurd (Finset.mem_univ _) h), ← Equiv.sum_comp K.crossing]
    rw [hf]
    split_ifs with h
    · change K.total (Pi.single _ (OddKhovanov.edgeMap (ZMod 2) a ⟨(t₁, c), h⟩
        (Pi.single t ω t₁))) = 0
      rw [Pi.single_eq_of_ne h₁, map_zero, Pi.single_zero, map_zero]
    · rfl
  rw [hl, Finset.sum_eq_single ⟨s, hs⟩ (fun s₁ _ h₁ => Finset.sum_eq_zero fun c _ => ?_)
    (fun h => absurd (Finset.mem_univ _) h)]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [hf]
    by_cases hc : s c = false
    · have ht : t (K.crossing c) = false := (hst c).trans hc
      rw [dif_pos ht]
      change K.total (Pi.single _ (OddKhovanov.edgeMap (ZMod 2) a ⟨(t, K.crossing c), ht⟩
        (Pi.single t ω t))) = _
      rw [Pi.single_eq_same]
      by_cases hs' : Backtracks D (update s c true)
      · rw [K.total_single_of_backtracks (K.update_crossing hst c) hs',
          dif_neg fun h => h.2 hs']
        rfl
      · rw [K.total_single (K.update_crossing hst c) hs', dif_pos ⟨hc, hs'⟩]
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_same,
          K.edgeMap_proj hst hc hs hs' a ht]
        rfl
    · rw [dif_neg fun h => hc ((hst c).symm.trans h), dif_neg fun h => hc h.1]
      rfl
  · split_ifs with h
    · rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_eq_of_ne h₁,
        map_zero, map_zero]
    · rfl

/-- A wedge in which the circle of an arc occurs goes to zero. -/
theorem proj_circleBasis_eq_zero (hst : ∀ c, t (K.crossing c) = s c) (hs : ¬ Backtracks D s)
    {l : A.toPD.Circle t → Bool} {x : Point D} (hx : IsArc (component D s x))
    (hl : l (K.pointCircle t x) = true) :
    K.proj s t (KhovanovOdd.circleBasis (ZMod 2) A.toPD t l) = 0 := by
  have h := KhovanovOdd.ι_mul_labelBasis
    (Finsupp.basisSingleOne (R := ZMod 2) (ι := A.toPD.Circle t)) rfl (K.pointCircle t x)
    (update l (K.pointCircle t x) false)
  rw [update_self, if_neg Bool.false_ne_true, update_idem, ← hl, update_eq_self] at h
  rw [KhovanovOdd.circleBasis, ← h, map_mul, Finsupp.coe_basisSingleOne, K.proj_single hst hs,
    gen_eq_zero hx, zero_mul]

open Classical in
/-- A wedge of circles that are not met goes to the wedge of the same circles. -/
theorem proj_circleBasis (hst : ∀ c, t (K.crossing c) = s c) (hs : ¬ Backtracks D s)
    {l : A.toPD.Circle t → Bool} {l' : ClosedComponent D s → Bool}
    (hl : ∀ x, l (K.pointCircle t x) =
      if h : IsArc (component D s x) then false else l' ⟨component D s x, h⟩) :
    K.proj s t (KhovanovOdd.circleBasis (ZMod 2) A.toPD t l) =
      KhovanovOdd.labelBasis (circleSpaceBasis D s) l' := by
  obtain ⟨f, hf⟩ : ∃ f : ClosedComponent D s → A.toPD.Circle t,
      ∀ T x, component D s x = T.1 → f T = K.pointCircle t x :=
    ⟨fun T => K.pointCircle t T.1.out, fun T x hx => K.pointCircle_eq_of_component_eq hst
      ((Quotient.out_eq T.1).trans hx.symm)⟩
  have hinj : Injective f := by
    rintro ⟨T, hT⟩ ⟨T', hT'⟩ h
    induction T using Quotient.ind with | _ x
    induction T' using Quotient.ind with | _ y
    rw [hf _ x rfl, hf _ y rfl] at h
    exact Subtype.ext (K.component_eq_of_pointCircle_eq hst hs h)
  obtain ⟨q, hq⟩ : ∃ q : Vertex D s →ₐ[ZMod 2] OddKhovanov.CircleExterior (ZMod 2) A.toPD t,
      ∀ T, q (ExteriorAlgebra.ι (ZMod 2) (circleSpaceBasis D s T)) =
        ExteriorAlgebra.ι (ZMod 2) (Finsupp.basisSingleOne (R := ZMod 2) (f T)) :=
    ⟨ExteriorAlgebra.map ((circleSpaceBasis D s).constr (ZMod 2) fun T =>
      Finsupp.basisSingleOne (R := ZMod 2) (f T)), fun T => by
        rw [ExteriorAlgebra.map_apply_ι, Module.Basis.constr_basis]⟩
  have hpq : (K.proj s t).comp q = AlgHom.id _ _ := by
    refine ExteriorAlgebra.hom_ext ((circleSpaceBasis D s).ext fun T => ?_)
    change K.proj s t (q (ExteriorAlgebra.ι (ZMod 2) (circleSpaceBasis D s T))) =
      ExteriorAlgebra.ι (ZMod 2) (circleSpaceBasis D s T)
    obtain ⟨T, hT⟩ := T
    induction T using Quotient.ind with | _ x
    rw [hq, Finsupp.coe_basisSingleOne, hf _ x rfl, K.proj_single hst hs, circleSpaceBasis,
      quotientBasis_apply]
    rfl
  have h := (KhovanovOdd.algHom_labelBasis (circleSpaceBasis D s) rfl
    (Finsupp.basisSingleOne (R := ZMod 2)) q f hq l').1 hinj.injOn
  have hl' : l = fun C => decide (∃ T, l' T = true ∧ f T = C) := by
    funext C
    obtain ⟨x, rfl⟩ := K.pointCircle_surjective t C
    rw [hl]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    constructor
    · intro h
      split_ifs at h with hx
      exact ⟨_, h, hf _ x rfl⟩
    · rintro ⟨⟨T, hT⟩, h1, h2⟩
      induction T using Quotient.ind with | _ y
      rw [hf _ y rfl] at h2
      have h3 := K.component_eq_of_pointCircle_eq hst hs h2
      rw [dif_neg fun h => hT (by rw [← h3] at h; exact h)]
      rw [← h1]
      exact congrArg l' (Subtype.ext h3.symm)
  rw [hl', KhovanovOdd.circleBasis, ← h]
  exact AlgHom.congr_fun hpq _

/-- On a generator of the top annular degree the circles of the arcs are labelled `v₊`. -/
theorem label_pointCircle_eq_false {x : KhovanovB.EnhancedState A.toPD}
    (hx : KhovanovB.kDegree A x = n) {p : Point D}
    (hp : IsArc (component D (x.state ∘ K.crossing) p)) :
    x.label (K.pointCircle x.state p) = false := by
  obtain ⟨hs, hlab⟩ := (K.kDegree_eq_iff fun _ => rfl).1 hx
  obtain ⟨i, hi⟩ := (K.isArc_iff (fun _ => rfl) hs p).1 hp
  rw [← hi, hlab]

/-- The labels that a generator of the closure puts on the circles of the tangle. -/
def closedLabel (x : KhovanovB.EnhancedState A.toPD) :
    ClosedComponent D (x.state ∘ K.crossing) → Bool :=
  fun T => x.label (K.pointCircle x.state T.1.out)

open Classical in
/-- The labels of a generator of the top annular degree. -/
theorem label_pointCircle {x : KhovanovB.EnhancedState A.toPD} (hx : KhovanovB.kDegree A x = n)
    (p : Point D) : x.label (K.pointCircle x.state p) =
      if h : IsArc (component D (x.state ∘ K.crossing) p) then false
      else K.closedLabel x ⟨component D (x.state ∘ K.crossing) p, h⟩ := by
  split_ifs with h
  · exact K.label_pointCircle_eq_false hx h
  · exact congrArg x.label
      (K.pointCircle_eq_of_component_eq (fun _ => rfl) (Quotient.out_eq _).symm)

/-- A generator of the top annular degree as a resolution of the tangle that does not backtrack,
with labels on its circles. -/
def topIndex (x : {x : KhovanovB.EnhancedState A.toPD // KhovanovB.kDegree A x = n}) :
    (s : {s : D.State // ¬ Backtracks D s}) × (ClosedComponent D s.1 → Bool) :=
  ⟨⟨x.1.state ∘ K.crossing, ((K.kDegree_eq_iff fun _ => rfl).1 x.2).1⟩, K.closedLabel x.1⟩

/-- The generators of the top annular degree are the labelled circles of the resolutions that do not
backtrack. -/
theorem topIndex_bijective : Bijective K.topIndex := by
  classical
  constructor
  · rintro ⟨⟨t, l⟩, hx⟩ ⟨⟨t', l'⟩, hx'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj h
    obtain rfl : t = t' := K.crossing.surjective.injective_comp_right (congrArg Subtype.val h1)
    have h3 := eq_of_heq h2
    have : l = l' := by
      funext C
      obtain ⟨p, rfl⟩ := K.pointCircle_surjective t C
      by_cases hp : IsArc (component D (t ∘ K.crossing) p)
      · exact (K.label_pointCircle_eq_false hx hp).trans (K.label_pointCircle_eq_false hx' hp).symm
      · have e1 := K.label_pointCircle hx p
        have e2 := K.label_pointCircle hx' p
        rw [dif_neg hp] at e1 e2
        exact e1.trans ((congrFun h3 _).trans e2.symm)
    subst this
    rfl
  · rintro ⟨⟨s, hs⟩, l⟩
    obtain ⟨t, rfl⟩ : ∃ t : A.toPD.State, t ∘ K.crossing = s :=
      ⟨s ∘ K.crossing.symm, funext fun c => by simp⟩
    have hcomp : ∀ x, component D (t ∘ K.crossing) (K.circlePoint t (K.pointCircle t x)) =
        component D (t ∘ K.crossing) x := fun x =>
      K.component_eq_of_pointCircle_eq (fun _ => rfl) hs (K.pointCircle_circlePoint t _)
    obtain ⟨l', hl'⟩ : ∃ l' : A.toPD.Circle t → Bool, ∀ x, l' (K.pointCircle t x) =
        if h : IsArc (component D (t ∘ K.crossing) x) then false else l ⟨_, h⟩ := by
      refine ⟨fun C => if h : IsArc (component D (t ∘ K.crossing) (K.circlePoint t C)) then false
        else l ⟨_, h⟩, fun x => ?_⟩
      simp only [hcomp]
    have hx : KhovanovB.kDegree A ⟨t, l'⟩ = n := by
      refine (K.kDegree_eq_iff fun _ => rfl).2 ⟨hs, fun i => ?_⟩
      obtain ⟨x, hx⟩ := K.pointCircle_surjective t (A.meetingCircle t i)
      refine (congrArg l' hx.symm).trans ((hl' x).trans (dif_pos ?_))
      exact (K.isArc_iff (fun _ => rfl) hs x).2 ⟨i, hx.symm⟩
    refine ⟨⟨⟨t, l'⟩, hx⟩, congrArg (Sigma.mk _) (funext fun T => ?_)⟩
    have h := hl' T.1.out
    simp only [show component D (t ∘ K.crossing) T.1.out = T.1 from Quotient.out_eq T.1] at h
    exact h.trans (dif_neg T.2)

open Classical in
/-- The generators of the top annular degree give a basis of the chains of the tangle. -/
def chainBasis : Module.Basis {x : KhovanovB.EnhancedState A.toPD // KhovanovB.kDegree A x = n}
    (ZMod 2) (Chains D) :=
  (Pi.basis fun s : {s : D.State // ¬ Backtracks D s} =>
    KhovanovOdd.labelBasis (circleSpaceBasis D s.1)).reindex
      (Equiv.ofBijective K.topIndex K.topIndex_bijective).symm

/-- A generator of the top annular degree goes to its basis vector, all others go to zero. -/
theorem total_chainBasis (x : KhovanovB.EnhancedState A.toPD) :
    K.total (KhovanovOdd.chainBasis (ZMod 2) A.toPD x) =
      if h : KhovanovB.kDegree A x = n then K.chainBasis ⟨x, h⟩ else 0 := by
  classical
  rw [KhovanovOdd.chainBasis_apply, LinearMap.coe_single]
  split_ifs with h
  · rw [chainBasis, Module.Basis.reindex_apply, Equiv.symm_symm, Equiv.ofBijective_apply,
      Pi.basis_apply]
    have hs := ((K.kDegree_eq_iff fun _ => rfl).1 h).1
    rw [K.total_single (fun _ => rfl) hs, K.proj_circleBasis (fun _ => rfl) hs
      (K.label_pointCircle h)]
    rfl
  · by_cases hs : Backtracks D (x.state ∘ K.crossing)
    · exact K.total_single_of_backtracks (fun _ => rfl) hs _
    · have hlab : ∃ i, x.label (A.meetingCircle x.state i) = true := by
        by_contra hcon
        simp only [not_exists, Bool.not_eq_true] at hcon
        exact h ((K.kDegree_eq_iff fun _ => rfl).2 ⟨hs, hcon⟩)
      obtain ⟨i, hi⟩ := hlab
      obtain ⟨p, hp⟩ := K.pointCircle_surjective x.state (A.meetingCircle x.state i)
      rw [K.total_single (fun _ => rfl) hs, K.proj_circleBasis_eq_zero (fun _ => rfl) hs
        ((K.isArc_iff (fun _ => rfl) hs p).2 ⟨i, hp.symm⟩) (by rw [hp, hi]), Pi.single_zero]

/-- The chains of the tangle as chains of its closure. -/
def toClosure : Chains D →ₗ[ZMod 2] (KhovanovB.EnhancedState A.toPD → ZMod 2) :=
  LinearMap.pi fun x => if h : KhovanovB.kDegree A x = n then K.chainBasis.coord ⟨x, h⟩ else 0

/-- The coefficients of a chain of the tangle in the closure. -/
theorem toClosure_apply (θ : Chains D) (x : KhovanovB.EnhancedState A.toPD) :
    K.toClosure θ x = if h : KhovanovB.kDegree A x = n then K.chainBasis.repr θ ⟨x, h⟩ else 0 := by
  rw [toClosure, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- The basis vector of a generator is this generator. -/
theorem toClosure_chainBasis (x : {x : KhovanovB.EnhancedState A.toPD // KhovanovB.kDegree A x = n})
    (y : KhovanovB.EnhancedState A.toPD) :
    K.toClosure (K.chainBasis x) y = if y = x.1 then 1 else 0 := by
  classical
  rw [toClosure_apply]
  by_cases h : y = x.1
  · subst h
    simp [x.2]
  · rw [if_neg h]
    split_ifs with hy
    · rw [Module.Basis.repr_self, Finsupp.single_apply,
        if_neg fun h' => h (congrArg Subtype.val h').symm]
    · rfl

/-- Different chains of the tangle are different chains of the closure. -/
theorem toClosure_injective : Injective K.toClosure := by
  refine (injective_iff_map_eq_zero _).2 fun θ hθ => ?_
  refine (LinearEquiv.map_eq_zero_iff K.chainBasis.repr).1 (Finsupp.ext fun x => ?_)
  have := congrFun hθ x.1
  rwa [toClosure_apply, dif_pos x.2] at this

/-- **The complex of the tangle is the part of top annular degree of the complex of its
closure.** -/
theorem annularDifferential_toClosure (θ : Chains D) :
    KhovanovB.annularDifferential (ZMod 2) A (K.toClosure θ) = K.toClosure (boundary D θ) := by
  classical
  refine LinearMap.congr_fun (f := KhovanovB.annularDifferential (ZMod 2) A ∘ₗ K.toClosure)
    (g := K.toClosure ∘ₗ boundary D) (K.chainBasis.ext fun x => funext fun z => ?_) θ
  have hs := ((K.kDegree_eq_iff fun _ => rfl).1 x.2).1
  have h1 : K.toClosure (K.chainBasis x) = Pi.single x.1 1 := funext fun y => by
    rw [toClosure_chainBasis, Pi.single_apply]
  have h2 : boundary D (K.chainBasis x) = ∑ y, ((KhovanovB.incidence A.toPD x.1 y : ℤ) : ZMod 2) •
      K.total (KhovanovOdd.chainBasis (ZMod 2) A.toPD y) := by
    have e1 := K.total_chainBasis x.1
    rw [dif_pos x.2, KhovanovOdd.chainBasis_apply, LinearMap.coe_single,
      K.total_single (fun _ => rfl) hs] at e1
    rw [← e1, ← K.total_differential (fun _ => rfl) hs (fun _ => false) (fun _ => 1),
      ← LinearMap.coe_single (ZMod 2), ← KhovanovOdd.chainBasis_apply,
      ← (KhovanovOdd.chainBasis (ZMod 2) A.toPD).sum_repr (OddKhovanov.differential _ _ _ _),
      map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, KhovanovOdd.repr_differential_chainBasis rfl]
  have h3 : ∀ y, K.toClosure (K.total (KhovanovOdd.chainBasis (ZMod 2) A.toPD y)) z =
      if z = y ∧ KhovanovB.kDegree A z = n then 1 else 0 := by
    intro y
    rw [total_chainBasis]
    by_cases hy : KhovanovB.kDegree A y = n
    · rw [dif_pos hy, toClosure_chainBasis]
      exact if_congr ⟨fun h => ⟨h, h ▸ hy⟩, And.left⟩ rfl rfl
    · rw [dif_neg hy, map_zero, if_neg]
      · rfl
      · rintro ⟨rfl, h⟩
        exact hy h
  change KhovanovB.annularDifferential (ZMod 2) A (K.toClosure (K.chainBasis x)) z =
    K.toClosure (boundary D (K.chainBasis x)) z
  rw [h1, h2, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, h3, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [KhovanovB.annularDifferential, KhovanovB.kComponent, Matrix.vecMulLinear_apply,
    Matrix.single_vecMul, one_smul, Matrix.row_apply, Matrix.of_apply, add_zero, x.2]
  by_cases hz : KhovanovB.kDegree A z = n
  · simp only [hz, and_true, if_true, Finset.sum_ite_eq, Finset.mem_univ]
    rfl
  · simp [hz]

/-- The numbers of circles labelled `v₋` agree. -/
theorem card_closedLabel {x : KhovanovB.EnhancedState A.toPD} (hx : KhovanovB.kDegree A x = n) :
    (Finset.univ.filter fun T => K.closedLabel x T = true).card =
      (Finset.univ.filter fun C => x.label C = true).card := by
  classical
  have hs := ((K.kDegree_eq_iff fun _ => rfl).1 hx).1
  refine Finset.card_bij (fun T _ => K.pointCircle x.state T.1.out) (fun T hT => ?_)
    (fun T _ T' _ h => ?_) fun C hC => ?_
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hT).2⟩
  · have := K.component_eq_of_pointCircle_eq (fun _ => rfl) hs h
    exact Subtype.ext ((Quotient.out_eq _).symm.trans (this.trans (Quotient.out_eq _)))
  · obtain ⟨p, rfl⟩ := K.pointCircle_surjective x.state C
    have h := (Finset.mem_filter.1 hC).2
    rw [K.label_pointCircle hx] at h
    split_ifs at h with hp
    exact ⟨⟨_, hp⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩,
      K.pointCircle_eq_of_component_eq (fun _ => rfl) (Quotient.out_eq _)⟩

/-- The circles of the closure are the components. -/
theorem card_component (hst : ∀ c, t (K.crossing c) = s c) (hs : ¬ Backtracks D s) :
    Nat.card (Component D s) = Fintype.card (A.toPD.Circle t) := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective (fun T => K.pointCircle t T.out) ⟨fun T T' h => ?_,
    fun C => ?_⟩)
  · exact (Quotient.out_eq T).symm.trans ((K.component_eq_of_pointCircle_eq hst hs h).trans
      (Quotient.out_eq T'))
  · obtain ⟨p, rfl⟩ := K.pointCircle_surjective t C
    exact ⟨component D s p, K.pointCircle_eq_of_component_eq hst (Quotient.out_eq _)⟩

/-- The degrees of a chain are those of its generators in the closure. -/
theorem mem_chainPiece_iff (o : A.toPD.Orientation) (i j : ℤ) (θ : Chains D) :
    θ ∈ chainPiece D (Finset.univ.filter fun c => A.toPD.sign o c = 1).card
        (Finset.univ.filter fun c => A.toPD.sign o c = -1).card i j ↔
      ∀ x, K.toClosure θ x ≠ 0 → x.homologicalDegree o = i ∧ x.quantumDegree o = j := by
  classical
  have hdeg : ∀ x (_ : KhovanovB.kDegree A x = n), (x.homologicalDegree o = i ∧
      x.quantumDegree o = j) ↔
        ((Finset.univ.filter fun c => (x.state ∘ K.crossing) c = true).card : ℤ) -
            (Finset.univ.filter fun c => A.toPD.sign o c = -1).card = i ∧
        (Nat.card (Component D (x.state ∘ K.crossing)) : ℤ) -
            2 * (Finset.univ.filter fun T => K.closedLabel x T = true).card +
            (Finset.univ.filter fun c => (x.state ∘ K.crossing) c = true).card +
          (Finset.univ.filter fun c => A.toPD.sign o c = 1).card -
            2 * (Finset.univ.filter fun c => A.toPD.sign o c = -1).card = j := by
    intro x hx
    have h1 : (Finset.univ.filter fun c => (x.state ∘ K.crossing) c = true).card =
        (Finset.univ.filter fun c => x.state c = true).card :=
      Finset.card_equiv K.crossing fun c => by simp
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (A.toPD.Circle x.state))) (fun C => x.label C = true)
    simp only [Bool.not_eq_true, Finset.card_univ] at h2
    rw [K.card_closedLabel hx, h1,
      K.card_component (s := x.state ∘ K.crossing) (fun _ => rfl)
        ((K.kDegree_eq_iff fun _ => rfl).1 hx).1]
    simp only [KhovanovB.EnhancedState.homologicalDegree, KhovanovB.EnhancedState.quantumDegree,
      KhovanovB.EnhancedState.pDegree]
    omega
  simp only [chainPiece, Submodule.mem_pi, Set.mem_univ, true_implies,
    KhovanovOdd.mem_iSup_exteriorPower_iff (circleSpaceBasis D _)]
  have hrepr : ∀ x : {x : KhovanovB.EnhancedState A.toPD // KhovanovB.kDegree A x = n},
      K.toClosure θ x.1 = (KhovanovOdd.labelBasis (circleSpaceBasis D (K.topIndex x).1.1)).repr
        (θ (K.topIndex x).1) (K.topIndex x).2 := by
    intro x
    rw [toClosure_apply, dif_pos x.2, chainBasis, Module.Basis.repr_reindex_apply, Pi.basis_repr]
    rfl
  constructor
  · intro h x hx
    by_cases hk : KhovanovB.kDegree A x = n
    · rw [hdeg x hk]
      exact h (K.topIndex ⟨x, hk⟩).1 (K.topIndex ⟨x, hk⟩).2 (by rw [← hrepr]; exact hx)
    · rw [toClosure_apply, dif_neg hk] at hx
      exact absurd rfl hx
  · intro h s l hl
    obtain ⟨x, hx⟩ := K.topIndex_bijective.2 ⟨s, l⟩
    have h' := hrepr x
    rw [hx] at h'
    have h'' := (hdeg x.1 x.2).1 (h x.1 (by rw [h']; exact hl))
    obtain ⟨rfl, rfl⟩ := Sigma.mk.inj hx
    exact h''

/-- A cycle of the tangle is a cycle of the closure. -/
def cycleMap : LinearMap.ker (boundary D) →ₗ[ZMod 2]
    LinearMap.ker (KhovanovB.annularDifferential (ZMod 2) A) :=
  K.toClosure.restrict fun θ hθ => by
    rw [LinearMap.mem_ker, annularDifferential_toClosure, LinearMap.mem_ker.1 hθ, map_zero]

/-- A chain of the tangle that is a boundary in the closure is a boundary in the tangle. -/
theorem mem_range_boundary_iff (θ : Chains D) : θ ∈ LinearMap.range (boundary D) ↔
    K.toClosure θ ∈ LinearMap.range (KhovanovB.annularDifferential (ZMod 2) A) := by
  constructor
  · rintro ⟨η, rfl⟩
    exact ⟨K.toClosure η, K.annularDifferential_toClosure η⟩
  · rintro ⟨w, hw⟩
    have hsupp : Cancellation.SupportedIn (KhovanovB.kDegree A) (n : ℤ) (K.toClosure θ) := by
      intro x hx
      by_contra hk
      exact hx (by rw [toClosure_apply, dif_neg hk])
    obtain ⟨η, hη⟩ : ∃ η, K.toClosure η =
        Cancellation.restrictTo (KhovanovB.kDegree A) (n : ℤ) w := by
      refine ⟨K.chainBasis.equivFun.symm fun x => w x.1, funext fun x => ?_⟩
      rw [toClosure_apply, Cancellation.restrictTo_apply]
      split_ifs with h
      · rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      · rfl
    refine ⟨η, K.toClosure_injective ?_⟩
    have h := Cancellation.restrictTo_comp_of_mapsTo (σ := id) injective_id
      (fun k _ hf => KhovanovB.annularDifferential_supportedIn_kDegree A (ZMod 2) k hf) (n : ℤ) w
    rw [← annularDifferential_toClosure, hη, ← h, hw, id,
      Cancellation.restrictTo_of_supportedIn hsupp, if_pos rfl]

/-- A cycle of the tangle is a boundary exactly when its class in the closure is zero. -/
theorem ker_class_cycleMap :
    LinearMap.ker (KhovanovB.SKh.class (ZMod 2) A ∘ₗ K.cycleMap) =
      (LinearMap.range (boundary D)).submoduleOf (LinearMap.ker (boundary D)) := by
  ext θ
  rw [LinearMap.mem_ker, LinearMap.comp_apply, KhovanovB.SKh.class]
  refine (Submodule.Quotient.mk_eq_zero _).trans ?_
  exact (K.mem_range_boundary_iff θ).symm

/-- The map of the homology of the tangle to that of its closure. -/
def homologyMap : Homology D →ₗ[ZMod 2] KhovanovB.SKh (ZMod 2) A :=
  Submodule.liftQ _ (KhovanovB.SKh.class (ZMod 2) A ∘ₗ K.cycleMap) K.ker_class_cycleMap.ge

/-- The homology of the tangle is a part of the homology of its closure. -/
theorem homologyMap_injective : Injective K.homologyMap :=
  LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ K.ker_class_cycleMap.le)

/-- The parts of one bidegree correspond. -/
theorem map_homologyMap (o : A.toPD.Orientation) (i j : ℤ) :
    (homologyPiece D (Finset.univ.filter fun c => A.toPD.sign o c = 1).card
      (Finset.univ.filter fun c => A.toPD.sign o c = -1).card i j).map K.homologyMap =
        KhovanovB.skhPiece (ZMod 2) A o i j n := by
  ext v
  rw [KhovanovB.skhPiece_eq_classesIn]
  refine Iff.trans ?_ Cancellation.mem_classesIn_iff.symm
  constructor
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    refine ⟨K.cycleMap θ, fun x hx => ?_, rfl⟩
    have h := (K.mem_chainPiece_iff o i j θ.1).1 hθ x hx
    have hk : KhovanovB.kDegree A x = n := by
      by_contra hk
      exact hx ((K.toClosure_apply θ.1 x).trans (dif_neg hk))
    rw [KhovanovB.orientedTriDegree, h.1, h.2, hk]
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨θ, hθ⟩ : ∃ θ, K.toClosure θ = z.1 := by
      refine ⟨K.chainBasis.equivFun.symm fun x => z.1 x.1, funext fun x => ?_⟩
      rw [toClosure_apply]
      split_ifs with h
      · rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
      · by_contra hne
        exact h (congrArg (fun t => t.2.2) (hz x (Ne.symm hne)))
    have hcyc : θ ∈ LinearMap.ker (boundary D) := by
      refine LinearMap.mem_ker.2 (K.toClosure_injective ?_)
      rw [← annularDifferential_toClosure, hθ, LinearMap.mem_ker.1 z.2, map_zero]
    refine ⟨Submodule.mkQ _ ⟨θ, hcyc⟩, ⟨⟨θ, hcyc⟩, ?_, rfl⟩, ?_⟩
    · refine (K.mem_chainPiece_iff o i j θ).2 fun x hx => ?_
      have := hz x (by rwa [← hθ])
      exact ⟨congrArg (fun t => t.1) this, congrArg (fun t => t.2.1) this⟩
    · exact congrArg (KhovanovB.SKh.class (ZMod 2) A) (Subtype.ext hθ)

end ClosureCode

/-- The diagram of two strands with one crossing. -/
def oneCrossing : TangleB.PD 2 2 where
  numCrossings := 1
  edge := Sum.elim
    (fun w => Sum.inr (if w.2 = 0 then Sum.inl 0 else if w.2 = 1 then Sum.inl 1
      else if w.2 = 2 then Sum.inr 1 else Sum.inr 0))
    (Sum.elim (fun i => Sum.inl (0, if i = 0 then 0 else 1))
      fun i => Sum.inl (0, if i = 0 then 3 else 2))
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => false
  loops := 0

/-- The code of its closure, with the path that meets the two strands where they are glued. -/
def oneCrossingClosure : AnnularPD where
  toPD :=
    { numCrossings := 1
      edge := fun d => (0, 3 - d.2)
      isOver := PD.overOfOdd fun _ => false
      loops := 0
      planar := ⟨by decide⟩ }
  gamma := [Sum.inl (0, 0), Sum.inl (0, 1)]

/-- The strand of the closure of `oneCrossing` on which a point lies. -/
def oneCrossingStrand : Point oneCrossing → Fin 2 :=
  Sum.elim (Sum.elim (fun w => if w.2 = 0 ∨ w.2 = 3 then 0 else 1) (Sum.elim id id))
    fun l => l.elim0

/-- Points of `oneCrossing` on one arc of the closure lie on one strand. -/
theorem oneCrossingStrand_eq {x y : Point oneCrossing} (h : seamSetoid oneCrossing x y) :
    oneCrossingStrand x = oneCrossingStrand y := by
  have h' : Relation.EqvGen _ x y := h
  clear h
  induction h' with
  | rel x y h =>
    rcases h with ⟨d, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · revert d
      decide
    · rfl
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every point of `oneCrossing` is joined to the end of its strand on the bottom line. -/
theorem seamSetoid_oneCrossingStrand (x : Point oneCrossing) : seamSetoid oneCrossing
    (endPoint oneCrossing (Sum.inl (oneCrossingStrand x))) x := by
  have he : ∀ d, seamSetoid oneCrossing (Sum.inl d) (Sum.inl (oneCrossing.edge d)) := fun d =>
    Relation.EqvGen.rel _ _ (Or.inl ⟨d, rfl, rfl⟩)
  have ht : ∀ i, seamSetoid oneCrossing (endPoint oneCrossing (Sum.inl i))
      (endPoint oneCrossing (Sum.inr i)) := fun i => Relation.EqvGen.rel _ _ (Or.inr ⟨i, rfl, rfl⟩)
  rcases x with (⟨c, k⟩ | i | i) | l
  · have hk : ∀ c k, (∃ i, oneCrossing.edge (Sum.inr (Sum.inl i)) = Sum.inl (c, k) ∧
        oneCrossingStrand (Sum.inl (Sum.inl (c, k))) = i) ∨
        ∃ i, oneCrossing.edge (Sum.inr (Sum.inr i)) = Sum.inl (c, k) ∧
          oneCrossingStrand (Sum.inl (Sum.inl (c, k))) = i := by decide
    rcases hk c k with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
    · rw [h2, ← h1]
      exact he _
    · rw [h2, ← h1]
      exact Setoid.trans' _ (ht i) (he _)
  · exact Setoid.refl' _ _
  · exact ht i
  · exact l.elim0

/-- `oneCrossingClosure` is the code of the closure of `oneCrossing`. -/
def oneCrossingClosureCode : ClosureCode oneCrossing oneCrossingClosure where
  crossing := Equiv.refl (Fin 1)
  arc := Equiv.trans
    { toFun := Quotient.lift oneCrossingStrand fun _ _ => oneCrossingStrand_eq
      invFun := fun i => Quotient.mk _ (endPoint oneCrossing (Sum.inl i))
      left_inv := fun q => by
        induction q using Quotient.ind with | _ x
        exact Quotient.sound (seamSetoid_oneCrossingStrand x)
      right_inv := fun _ => rfl }
    (Equiv.ofBijective
      (fun i => oneCrossingClosure.toPD.edgeOf ((0 : Fin 1), if i = 0 then 0 else 1)) (by decide))
  arc_strand := by decide
  isOver_crossing := by decide
  length_gamma := rfl
  sideEdge_gamma := by decide

/-- **The sutured Khovanov homology of a tangle from its own resolutions.**  Let `A` be a diagram of
the closure of the tangle `T` and let it be the closure of the diagram `D`.  Then the part of
`SKh(T)` of each bidegree, which `KhovanovB.tangleSKhPiece` reads off `A`, is the homology of the
complex of the resolutions of `D` in this bidegree. -/
theorem nonempty_tangleSKhPiece_linearEquiv {c : ℕ} (T : Knot.BalancedTangle n c) {A : AnnularPD}
    {o : A.toPD.Orientation} (hA : T.IsOrientedClosureDiagram A o) {D : TangleB.PD n n}
    (K : ClosureCode D A) (i j : ℤ) :
    Nonempty (KhovanovB.tangleSKhPiece (ZMod 2) T hA i j ≃ₗ[ZMod 2]
      homologyPiece D (Finset.univ.filter fun c => A.toPD.sign o c = 1).card
        (Finset.univ.filter fun c => A.toPD.sign o c = -1).card i j) :=
  ⟨((Submodule.equivMapOfInjective K.homologyMap K.homologyMap_injective _).trans
    (LinearEquiv.ofEq _ _ (K.map_homologyMap o i j))).symm⟩

end Checks.TangleComplex
