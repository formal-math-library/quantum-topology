/-
The facets of a foam as surfaces with boundary: their corners and their boundary sides.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BoundaryLink
import Canon.Lemmas.LinkPoly.FoamEvaluation.DegreeStar

/-!
# Facets as surfaces with boundary

A facet of a foam is a surface with boundary, glued from its triangles along the regular edges only.
A point of it is therefore a class of corners of triangles, two corners at one vertex being next to
each other when a regular edge lies between them.  Around a vertex these classes are the sectors
into which the bindings cut the foam there.  A sector is a closed disc around a regular point, or it
lies between a side along a binding or the boundary that starts at the vertex and one that ends
there.

## Main statements

* `Checks.FoamDegree.IsInner`: the vertices off the boundary of the foam.
* `Checks.FoamDegree.NextCorner`, `Checks.FoamDegree.SurfacePoint`: the points of the facets.
* `Checks.FoamDegree.exists_end`, `Checks.FoamDegree.exists_start`: the two sides of a sector.
* `Checks.FoamDegree.exists_common_sector`: at a vertex two bindings have a common sector.
-/

namespace Checks.FoamDegree

section Chain

variable {X J : Type*} {s t : X → J} {R : J → Prop}

/-- The arc `y` starts where the arc `x` ends, at one of the joints `R`. -/
def Follows (s t : X → J) (R : J → Prop) (x y : X) : Prop :=
  t x = s y ∧ R (s y)

/-- Arcs read backwards form the same chains. -/
theorem eqvGen_follows_swap {x y : X} (h : Relation.EqvGen (Follows s t R) x y) :
    Relation.EqvGen (Follows t s R) x y := by
  induction h with
  | rel x y h => exact .symm _ _ (.rel _ _ ⟨h.1.symm, h.1 ▸ h.2⟩)
  | refl x => exact .refl x
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A chain has at most one arc that starts at no joint. -/
theorem eq_of_free (ht : ∀ x y, t x = t y → R (t x) → x = y) {x y : X}
    (h : Relation.EqvGen (Follows s t R) x y) (hx : ¬ R (s x)) (hy : ¬ R (s y)) : x = y := by
  have key : ∀ a b, Relation.EqvGen (Follows s t R) a b →
      (Relation.ReflTransGen (Follows s t R) x a ↔ Relation.ReflTransGen (Follows s t R) x b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      refine ⟨fun h => h.tail hab, fun h => ?_⟩
      rcases h.cases_tail with rfl | ⟨c, hc, hcb⟩
      · exact absurd hab.2 hx
      · rwa [ht a c (hab.1.trans hcb.1.symm) (hab.1 ▸ hab.2)]
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  rcases ((key x y h).1 .refl).cases_tail with e | ⟨c, -, hc⟩
  · exact e.symm
  · exact absurd hc.2 hy

/-- A finite chain with an arc that starts at no joint has one that ends at no joint. -/
theorem exists_free [Finite X] (ht : ∀ x y, t x = t y → R (t x) → x = y)
    (hst : ∀ x, R (t x) → ∃ y, s y = t x) {x : X} (hx : ¬ R (s x)) :
    ∃ y, Relation.EqvGen (Follows s t R) x y ∧ ¬ R (t y) := by
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  choose f hf using fun y : {y // Relation.EqvGen (Follows s t R) x y} => hst y.1 (hno y.1 y.2)
  let g : {y // Relation.EqvGen (Follows s t R) x y} → {y // Relation.EqvGen (Follows s t R) x y} :=
    fun y => ⟨f y, y.2.trans _ _ _ (.rel _ _ ⟨(hf y).symm, by rw [hf y]; exact hno y.1 y.2⟩)⟩
  have hg : Function.Injective g := fun y z h => Subtype.ext <|
    ht _ _ ((hf y).symm.trans ((congrArg (fun u => s u.1) h).trans (hf z))) (hno y.1 y.2)
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.1 hg ⟨x, .refl x⟩
  exact hx (by
    have e : s x = t y.1 := (congrArg (fun u => s u.1) hy).symm.trans (hf y)
    rw [e]; exact hno y.1 y.2)

end Chain

open GlFoam Triangulation Foam

variable {α : Type} [DecidableEq α] {F : Foam α}

/-- The side of the same triangle that ends where `s` starts. -/
def before (s : F.Side) : F.Side := (s.1, s.2 - 1)

/-- The side of the same triangle that starts where `s` ends. -/
def after (s : F.Side) : F.Side := (s.1, s.2 + 1)

/-- The side before the side after `s` is `s`. -/
theorem before_after (s : F.Side) : before (after s) = s := by simp [before, after]

/-- The side after the side before `s` is `s`. -/
theorem after_before (s : F.Side) : after (before s) = s := by simp [before, after]

/-- The side before `s` ends where `s` starts. -/
theorem head_before (s : F.Side) : head F.vertex (before s) = tail F.vertex s := by
  simp [before, head, tail]

/-- The side after `s` starts where `s` ends. -/
theorem tail_after (s : F.Side) : tail F.vertex (after s) = head F.vertex s := rfl

/-- Corners of triangles, each given by the side that starts there, are next to each other: they lie
at one vertex on the two sides of a regular edge. -/
def NextCorner (c c' : F.Side) : Prop :=
  tail F.vertex c = tail F.vertex c' ∧ tail F.vertex (before c) = head F.vertex c' ∧
    Triangulation.IsRegular F.vertex c'

variable (F) in
/-- The points of the facets of a foam, as surfaces with boundary: the vertices of the triangles
when these are glued across the regular edges only. -/
def SurfacePoint : Type := Quot (NextCorner (F := F))

/-- The point of a facet at the start of a side of one of its triangles. -/
def surfacePoint (c : F.Side) : SurfacePoint F := Quot.mk _ c

/-- The edge between two vertices is regular. -/
def Joint (F : Foam α) (p : α × α) : Prop :=
  ∃ s : F.Side, edge F.vertex s = s(p.1, p.2) ∧ Triangulation.IsRegular F.vertex s

/-- The edge that starts at a corner, seen from its vertex. -/
def startJoint (c : F.Side) : α × α := (tail F.vertex c, head F.vertex c)

/-- The edge that ends at a corner, seen from its vertex. -/
def endJoint (c : F.Side) : α × α := (tail F.vertex c, tail F.vertex (before c))

/-- Whether a side is regular depends only on its edge. -/
theorem isRegular_congr {s s' : F.Side} (h : edge F.vertex s' = edge F.vertex s) :
    Triangulation.IsRegular F.vertex s' ↔ Triangulation.IsRegular F.vertex s := by
  unfold Triangulation.IsRegular
  rw [sidesAlong_congr h]

/-- Whether a side lies along a binding depends only on its edge. -/
theorem isBinding_congr {s s' : F.Side} (h : edge F.vertex s' = edge F.vertex s) :
    IsBinding F.vertex s' ↔ IsBinding F.vertex s := by
  unfold IsBinding
  rw [sidesAlong_congr h]

/-- The edge that starts at a corner is a joint exactly when it is regular. -/
theorem joint_start {c : F.Side} :
    Joint F (startJoint c) ↔ Triangulation.IsRegular F.vertex c :=
  ⟨fun ⟨_, h, hs⟩ => (isRegular_congr h.symm).2 hs, fun h => ⟨c, rfl, h⟩⟩

/-- The edge that ends at a corner is a joint exactly when it is regular. -/
theorem joint_end {c : F.Side} :
    Joint F (endJoint c) ↔ Triangulation.IsRegular F.vertex (before c) := by
  have e : edge F.vertex (before c) = s(tail F.vertex c, tail F.vertex (before c)) := by
    rw [edge, head_before, Sym2.eq_swap]
  exact ⟨fun ⟨_, h, hs⟩ => (isRegular_congr (e.trans h.symm)).2 hs, fun h => ⟨_, e, h⟩⟩

/-- Seen from the end of a side, its edge is a joint exactly when it is regular. -/
theorem joint_end_after {c : F.Side} :
    Joint F (endJoint (after c)) ↔ Triangulation.IsRegular F.vertex c := by
  rw [joint_end, before_after]

/-- A binding is not regular. -/
theorem not_isRegular_of_isBinding {s : F.Side} (h : IsBinding F.vertex s) :
    ¬ Triangulation.IsRegular F.vertex s := by
  unfold IsBinding Triangulation.IsRegular at *
  omega

/-- The boundary is not regular. -/
theorem not_isRegular_of_isBoundary {s : F.Side} (h : IsBoundary F.vertex s) :
    ¬ Triangulation.IsRegular F.vertex s := by
  unfold IsBoundary Triangulation.IsRegular at *
  omega

/-- A side that is not regular lies along a binding or on the boundary. -/
theorem binding_or_boundary {s : F.Side} (h : ¬ Triangulation.IsRegular F.vertex s) :
    IsBinding F.vertex s ∨ IsBoundary F.vertex s := by
  have h1 : 0 < (sidesAlong F.vertex s).card := Finset.card_pos.2 ⟨s, mem_sidesAlong_self s⟩
  have h2 := F.sides_le s
  unfold Triangulation.IsRegular at h
  unfold IsBinding IsBoundary
  omega

/-- The vertex is an inner point of the foam: no side of the boundary passes through it. -/
def IsInner (F : Foam α) (v : α) : Prop :=
  ∀ s : F.Side, v ∈ edge F.vertex s → ¬ IsBoundary F.vertex s

/-- The vertices of a closed foam are inner points. -/
theorem isInner_of_isClosed (hF : F.IsClosed) (v : α) : IsInner F v := fun s _ => hF s

/-- At an inner point an edge that is not regular lies along a binding. -/
theorem IsInner.isBinding {v : α} (hv : IsInner F v) {s : F.Side} (hs : v ∈ edge F.vertex s)
    (h : ¬ Triangulation.IsRegular F.vertex s) : IsBinding F.vertex s :=
  (binding_or_boundary h).resolve_right (hv s hs)

/-- Two sides along a regular edge in one direction are one. -/
theorem eq_of_isRegular {s s' : F.Side} (h : Triangulation.IsRegular F.vertex s)
    (h1 : tail F.vertex s' = tail F.vertex s) (h2 : head F.vertex s' = head F.vertex s) :
    s = s' := by
  by_contra hne
  exact tail_ne_head s (h1.symm.trans (F.regular_opposite s s' hne (by rw [edge, edge, h1, h2]) h))

/-- Two corners are next to each other when one follows the other across a regular edge. -/
theorem nextCorner_eq : NextCorner (F := F) = Follows startJoint endJoint (Joint F) := by
  funext c c'
  refine propext ⟨fun h => ⟨Prod.ext h.1 h.2.1, joint_start.2 h.2.2⟩, fun h => ?_⟩
  exact ⟨congrArg Prod.fst h.1, congrArg Prod.snd h.1, joint_start.1 h.2⟩

/-- Two corners are one point of a facet exactly when a chain of regular edges joins them. -/
theorem surfacePoint_eq_iff {c c' : F.Side} : surfacePoint c = surfacePoint c' ↔
    Relation.EqvGen (Follows startJoint endJoint (Joint F)) c c' := by
  rw [← nextCorner_eq]
  exact ⟨fun h => Quot.eqvGen_exact h, fun h => Quot.eqvGen_sound h⟩

/-- Corners that are one point of a facet lie at one vertex. -/
theorem tail_eq_of_surfacePoint {c c' : F.Side} (h : surfacePoint c = surfacePoint c') :
    tail F.vertex c = tail F.vertex c' :=
  congrArg (Quot.lift (fun c : F.Side => tail F.vertex c) fun _ _ h => h.1) h

/-- Corners that are one point of a facet lie in this facet. -/
theorem facet_eq_of_surfacePoint {c c' : F.Side} (h : surfacePoint c = surfacePoint c') :
    F.facet c.1 = F.facet c'.1 := by
  refine congrArg (Quot.lift (fun c : F.Side => F.facet c.1) fun c c' h => ?_) h
  exact facet_eq_of_regular (s := c') (s' := before c) h.2.2
    (by rw [edge, edge, head_before, h.1, h.2.1, Sym2.eq_swap])

/-- Two corners that start with the same regular edge, seen from the same vertex, are equal. -/
theorem start_inj (x y : F.Side) (h : startJoint x = startJoint y) (hR : Joint F (startJoint x)) :
    x = y :=
  eq_of_isRegular (joint_start.1 hR) (congrArg Prod.fst h).symm (congrArg Prod.snd h).symm

/-- Two corners that end with the same regular edge, seen from the same vertex, are equal. -/
theorem end_inj (x y : F.Side) (h : endJoint x = endJoint y) (hR : Joint F (endJoint x)) :
    x = y := by
  have e : before x = before y := eq_of_isRegular (joint_end.1 hR) (congrArg Prod.snd h).symm
    (by rw [head_before, head_before]; exact (congrArg Prod.fst h).symm)
  rw [← after_before x, e, after_before]

/-- Across a regular edge at the end of a corner lies a corner that starts with this edge. -/
theorem exists_start_eq (c : F.Side) (hR : Joint F (endJoint c)) :
    ∃ d : F.Side, startJoint d = endJoint c := by
  obtain ⟨d, -, h1, h2, -⟩ := exists_opposite (joint_end.1 hR)
  exact ⟨d, Prod.ext (h1.trans (head_before c)) h2⟩

/-- Across a regular edge at the start of a corner lies a corner that ends with this edge. -/
theorem exists_end_eq (c : F.Side) (hR : Joint F (startJoint c)) :
    ∃ d : F.Side, endJoint d = startJoint c := by
  obtain ⟨d, -, h1, h2, -⟩ := exists_opposite (joint_start.1 hR)
  exact ⟨after d, Prod.ext (by rw [endJoint, tail_after, h2]; rfl)
    (by rw [endJoint, before_after, h1]; rfl)⟩

/-- A sector has at most one side that is not regular and starts at the vertex. -/
theorem eq_of_surfacePoint {x y : F.Side} (h : surfacePoint x = surfacePoint y)
    (hx : ¬ Triangulation.IsRegular F.vertex x) (hy : ¬ Triangulation.IsRegular F.vertex y) :
    x = y :=
  eq_of_free end_inj (surfacePoint_eq_iff.1 h) (fun h => hx (joint_start.1 h))
    fun h => hy (joint_start.1 h)

/-- A sector has at most one side that is not regular and ends at the vertex. -/
theorem eq_of_surfacePoint_after {x y : F.Side}
    (h : surfacePoint (after x) = surfacePoint (after y))
    (hx : ¬ Triangulation.IsRegular F.vertex x) (hy : ¬ Triangulation.IsRegular F.vertex y) :
    x = y := by
  have key := eq_of_free start_inj (eqvGen_follows_swap (surfacePoint_eq_iff.1 h))
    (fun h => hx (joint_end_after.1 h)) fun h => hy (joint_end_after.1 h)
  rw [← before_after x, key, before_after]

/-- A sector with a side that is not regular and starts at the vertex has one that ends there. -/
theorem exists_end {x : F.Side} (hx : ¬ Triangulation.IsRegular F.vertex x) :
    ∃ y, ¬ Triangulation.IsRegular F.vertex y ∧ surfacePoint x = surfacePoint (after y) := by
  obtain ⟨y, hy, hy'⟩ := exists_free end_inj exists_start_eq fun h => hx (joint_start.1 h)
  refine ⟨before y, fun h => hy' (joint_end.2 h), ?_⟩
  rw [after_before]
  exact surfacePoint_eq_iff.2 hy

/-- A sector with a side that is not regular and ends at the vertex has one that starts there. -/
theorem exists_start {y : F.Side} (hy : ¬ Triangulation.IsRegular F.vertex y) :
    ∃ x, ¬ Triangulation.IsRegular F.vertex x ∧ surfacePoint x = surfacePoint (after y) := by
  obtain ⟨x, hx, hx'⟩ := exists_free start_inj exists_end_eq fun h => hy (joint_end_after.1 h)
  exact ⟨x, fun h => hx' (joint_start.2 h),
    (surfacePoint_eq_iff.2 (eqvGen_follows_swap hx)).symm⟩

/-- One of the two sides of a triangle at a corner has its other end at `z`. -/
def Touches (c : F.Side) (z : α) : Prop :=
  head F.vertex c = z ∨ tail F.vertex (before c) = z

/-- Corners at one vertex on the two sides of a regular edge are one point of a facet. -/
theorem surfacePoint_eq_of_touches {v z : α} {c c' : F.Side} (hc : tail F.vertex c = v)
    (hc' : tail F.vertex c' = v) (hz : Touches c z) (hz' : Touches c' z) (hR : Joint F (v, z)) :
    surfacePoint c = surfacePoint c' := by
  have e1 : ∀ {d : F.Side}, tail F.vertex d = v → head F.vertex d = z → startJoint d = (v, z) :=
    fun h h' => Prod.ext h h'
  have e2 : ∀ {d : F.Side}, tail F.vertex d = v → tail F.vertex (before d) = z →
      endJoint d = (v, z) := fun h h' => Prod.ext h h'
  have mix : ∀ {d d' : F.Side}, tail F.vertex d = v → tail F.vertex (before d) = z →
      tail F.vertex d' = v → head F.vertex d' = z → surfacePoint d = surfacePoint d' :=
    fun h h' k k' => Quot.sound ⟨h.trans k.symm, h'.trans k'.symm, joint_start.1 (e1 k k' ▸ hR)⟩
  rcases hz with h | h <;> rcases hz' with h' | h'
  · rw [start_inj c c' ((e1 hc h).trans (e1 hc' h').symm) (e1 hc h ▸ hR)]
  · exact (mix hc' h' hc h).symm
  · exact mix hc h hc' h'
  · rw [end_inj c c' ((e2 hc h).trans (e2 hc' h').symm) (e2 hc h ▸ hR)]

/-- Two points of a link that are joined there lie at one corner. -/
theorem exists_corner {v : α} {z z' : neighbours F.vertex v} (h : (linkGraph F.vertex v).Adj z z') :
    ∃ c : F.Side, tail F.vertex c = v ∧ Touches c (z : α) ∧ Touches c (z' : α) := by
  obtain ⟨⟨s, b⟩, h1, h2, h3⟩ := exists_dart_of_adj h
  cases b
  · exact ⟨after s, h1, Or.inr (by rw [before_after]; exact h2), Or.inl h3⟩
  · exact ⟨s, h1, Or.inl h2, Or.inr h3⟩

/-- Every side at a vertex bounds a corner there. -/
theorem exists_corner_of_edge {v z : α} {s : F.Side} (h : edge F.vertex s = s(v, z)) :
    ∃ c : F.Side, tail F.vertex c = v ∧ Touches c z := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨s, h1, Or.inl h2⟩
  · exact ⟨after s, h2, Or.inr (by rw [before_after]; exact h1)⟩

/-- The arcs of a link at one of its points are as many as the sides along the edge there. -/
theorem ncard_neighborSet {v : α} (z : neighbours F.vertex v) {s : F.Side}
    (hs : edge F.vertex s = s(v, (z : α))) :
    ((linkGraph F.vertex v).neighborSet z).ncard = (sidesAlong F.vertex s).card := by
  have corner : ∀ e ∈ (sidesAlong F.vertex s : Set F.Side), ∃ d : F.Dart, d.1 = e ∧
      dartPoint F.vertex d = v ∧ dartNode d = (z : α) := fun e he => by
    rcases Sym2.eq_iff.1 ((mem_sidesAlong.1 (Finset.mem_coe.1 he)).trans hs) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(e, true), rfl, h1, h2⟩
    · exact ⟨(e, false), rfl, h2, h1⟩
  choose d hd hdv hdz using corner
  have mem : ∀ e he, dartNode (otherCorner (d e he)) ∈ neighbours F.vertex v := fun e he => by
    have h := dartNode_mem_neighbours (otherCorner (d e he))
    rwa [dartPoint_otherCorner, hdv] at h
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_congr (fun e he => ⟨_, mem e he⟩) (fun e he => ?_) (fun e e' he he' h => ?_)
    fun y hy => ?_).symm
  · refine ⟨fun h => dartNode_otherCorner_ne (d e he) ?_, (d e he).1.1, ?_, ?_, ?_⟩
    · exact (congrArg Subtype.val h).symm.trans (hdz e he).symm
    · rw [← hdv e he]; exact (dartPoint_mem _).1
    · rw [← hdz e he]; exact (dartPoint_mem _).2
    · show dartNode (otherCorner (d e he)) ∈ _
      rw [← otherCorner_fst]; exact (dartPoint_mem (otherCorner _)).2
  · rw [← hd e he, ← hd e' he', dart_eq_of_nodes ((hdv e he).trans (hdv e' he').symm)
      ((hdz e he).trans (hdz e' he').symm) (congrArg Subtype.val h)]
  · obtain ⟨e, h1, h2, h3⟩ := exists_dart_of_adj hy
    have he : e.1 ∈ (sidesAlong F.vertex s : Set F.Side) :=
      Finset.mem_coe.2 (mem_sidesAlong.2 (by rw [edge_eq, h1, h2, hs]))
    exact ⟨e.1, he, Subtype.ext ((congrArg (fun d : F.Dart => dartNode (otherCorner d))
      (dart_ext (hd e.1 he) ((hdv e.1 he).trans h1.symm))).trans h3)⟩

/-- The branch points of a link are the bindings at the vertex. -/
theorem mem_branchPoints_iff {v : α} (z : neighbours F.vertex v) {s : F.Side}
    (hs : edge F.vertex s = s(v, (z : α))) :
    z ∈ branchPoints (linkGraph F.vertex v) ↔ IsBinding F.vertex s := by
  rw [branchPoints, Set.mem_ofPred_eq, ncard_neighborSet z hs, IsBinding]

/-- Away from the branch points of the link of an inner point the edges are regular. -/
theorem joint_of_notMem {v : α} (hv : IsInner F v) (z : neighbours F.vertex v)
    (hz : z ∉ branchPoints (linkGraph F.vertex v)) : Joint F (v, z) := by
  obtain ⟨s, hs⟩ := z.2
  exact ⟨s, hs, by_contra fun h => hz ((mem_branchPoints_iff z hs).2
    (hv.isBinding (hs ▸ Sym2.mem_mk_left _ _) h))⟩

/-- The edge of a side that is not regular is no joint. -/
theorem not_joint {v z : α} {p : F.Side} (hp : ¬ Triangulation.IsRegular F.vertex p)
    (h : edge F.vertex p = s(v, z)) : ¬ Joint F (v, z) := fun ⟨_, hs, hr⟩ =>
  hp ((isRegular_congr (h.trans hs.symm)).2 hr)

/-- Along a walk in the link a sector reaches the end of the walk or an edge that is not regular. -/
theorem exists_touches_of_walk {v : α} {x w : neighbours F.vertex v}
    (r : (linkGraph F.vertex v).Walk x w) {c : F.Side} (hc : tail F.vertex c = v)
    (hx : Touches c (x : α)) :
    (∃ c', surfacePoint c' = surfacePoint c ∧ Touches c' (w : α)) ∨
      ∃ c' z, surfacePoint c' = surfacePoint c ∧ Touches c' z ∧ ¬ Joint F (v, z) := by
  induction r generalizing c with
  | nil => exact Or.inl ⟨c, rfl, hx⟩
  | @cons x y w hxy r ih =>
    by_cases hR : Joint F (v, (x : α))
    · obtain ⟨d, hd, hdx, hdy⟩ := exists_corner hxy
      rw [surfacePoint_eq_of_touches hc hd hx hdx hR]
      exact ih hd hdy
    · exact Or.inr ⟨c, x, rfl, hx, hR⟩

/-- A sector that touches an edge that is not regular has a side along it. -/
theorem exists_side_of_touches {v z : α} {c : F.Side} (hc : tail F.vertex c = v)
    (hz : Touches c z) (hR : ¬ Joint F (v, z)) :
    (¬ Triangulation.IsRegular F.vertex c ∧ edge F.vertex c = s(v, z)) ∨
      (¬ Triangulation.IsRegular F.vertex (before c) ∧ edge F.vertex (before c) = s(v, z)) := by
  rcases hz with h | h
  · have e : edge F.vertex c = s(v, z) := by rw [edge, hc, h]
    exact Or.inl ⟨fun hr => hR ⟨c, e, hr⟩, e⟩
  · have e : edge F.vertex (before c) = s(v, z) := by rw [edge, head_before, hc, h, Sym2.eq_swap]
    exact Or.inr ⟨fun hr => hR ⟨_, e, hr⟩, e⟩

/-- The vertices at the ends of a side at a vertex are neighbours of it. -/
theorem mem_neighbours {v z : α} {s : F.Side} (h : edge F.vertex s = s(v, z)) :
    z ∈ neighbours F.vertex v := ⟨s, h⟩

/-- A vertex with a neighbour is one of the vertices of the triangles. -/
theorem mem_points_of_neighbour {v : α} (x : neighbours F.vertex v) : v ∈ points F.vertex := by
  obtain ⟨d, rfl, -⟩ := exists_dart_of_neighbour x
  obtain ⟨k, hk⟩ := (dartPoint_mem d).1
  exact Finset.mem_image.2 ⟨(d.1.1, k), Finset.mem_univ _, hk⟩

/-- Any two points of the link of a vertex are joined by a walk. -/
theorem exists_walk {v : α} (x w : neighbours F.vertex v) :
    Nonempty ((linkGraph F.vertex v).Walk x w) :=
  (F.link v (mem_points_of_neighbour x)).elim (fun h => h.1.preconnected x w)
    fun h => h.1.connected.preconnected x w

/-- Around a vertex at which all edges are regular all corners are one point of a facet. -/
theorem surfacePoint_eq_of_regular {v : α}
    (hv : ∀ s : F.Side, v ∈ edge F.vertex s → Triangulation.IsRegular F.vertex s) {c c' : F.Side}
    (hc : tail F.vertex c = v) (hc' : tail F.vertex c' = v) : surfacePoint c = surfacePoint c' := by
  have hJ : ∀ (z : α) (s : F.Side), edge F.vertex s = s(v, z) → Joint F (v, z) := fun z s hs =>
    ⟨s, hs, hv s (hs ▸ Sym2.mem_mk_left _ _)⟩
  have ec : edge F.vertex c = s(v, head F.vertex c) := by rw [edge, hc]
  have ec' : edge F.vertex c' = s(v, head F.vertex c') := by rw [edge, hc']
  obtain ⟨r⟩ := exists_walk (v := v) ⟨_, mem_neighbours ec⟩ ⟨_, mem_neighbours ec'⟩
  rcases exists_touches_of_walk r hc (Or.inl rfl) with ⟨d, hd, hdz⟩ | ⟨d, z, hd, hdz, hR⟩
  · exact hd.symm.trans (surfacePoint_eq_of_touches ((tail_eq_of_surfacePoint hd).trans hc) hc' hdz
      (Or.inl rfl) (hJ _ _ ec'))
  · have hdv := (tail_eq_of_surfacePoint hd).trans hc
    rcases exists_side_of_touches hdv hdz hR with ⟨hb, e⟩ | ⟨hb, e⟩ <;>
      exact absurd (hv _ (e ▸ Sym2.mem_mk_left _ _)) hb

/-- Around a vertex with an edge that is not regular every sector has a side along such an edge that
starts there. -/
theorem exists_start_of_corner {v : α} {p : F.Side} (hp : ¬ Triangulation.IsRegular F.vertex p)
    (hpv : v ∈ edge F.vertex p) {c : F.Side} (hc : tail F.vertex c = v) :
    ∃ x, ¬ Triangulation.IsRegular F.vertex x ∧ surfacePoint x = surfacePoint c := by
  obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 hpv
  have ec : edge F.vertex c = s(v, head F.vertex c) := by rw [edge, hc]
  obtain ⟨d, w, hd, hdw, hR⟩ : ∃ c' w, surfacePoint c' = surfacePoint c ∧ Touches c' w ∧
      ¬ Joint F (v, w) := by
    obtain ⟨r⟩ := exists_walk (v := v) ⟨_, mem_neighbours ec⟩ ⟨_, mem_neighbours hz⟩
    rcases exists_touches_of_walk r hc (Or.inl rfl) with ⟨d, hd, hdz⟩ | h
    · exact ⟨d, z, hd, hdz, not_joint hp hz⟩
    · exact h
  rcases exists_side_of_touches ((tail_eq_of_surfacePoint hd).trans hc) hdw hR with
    ⟨hb, -⟩ | ⟨hb, -⟩
  · exact ⟨d, hb, hd⟩
  · obtain ⟨x, hx, hxd⟩ := exists_start hb
    exact ⟨x, hx, hxd.trans (by rw [after_before, hd])⟩

/-- **Any two bindings at an inner point have a common sector there.**  It lies between a side along
one of them that starts at the vertex and a side along the other that ends there. -/
theorem exists_common_sector {v : α} (hv : IsInner F v) {p q : F.Side} (hp : IsBinding F.vertex p)
    (hq : IsBinding F.vertex q) (hpv : v ∈ edge F.vertex p) (hqv : v ∈ edge F.vertex q)
    (hpq : edge F.vertex p ≠ edge F.vertex q) :
    ∃ x y : F.Side, tail F.vertex x = v ∧ head F.vertex y = v ∧
      surfacePoint x = surfacePoint (after y) ∧
      ((edge F.vertex x = edge F.vertex p ∧ edge F.vertex y = edge F.vertex q) ∨
        (edge F.vertex x = edge F.vertex q ∧ edge F.vertex y = edge F.vertex p)) := by
  obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.1 hpv
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hqv
  let u' : neighbours F.vertex v := ⟨u, mem_neighbours hu⟩
  let w' : neighbours F.vertex v := ⟨w, mem_neighbours hw⟩
  have huB := (mem_branchPoints_iff u' hu).2 hp
  have hwB := (mem_branchPoints_iff w' hw).2 hq
  have huw : u' ≠ w' := fun h => hpq (by rw [hu, hw, show u = w from congrArg Subtype.val h])
  obtain ⟨r, hr⟩ : ∃ r : (linkGraph F.vertex v).Walk u' w',
      ∀ y ∈ r.support, y ∈ branchPoints (linkGraph F.vertex v) → y = u' ∨ y = w' := by
    have hvp := mem_points_of_neighbour u'
    have key := (F.link v hvp).resolve_right fun h => by
      obtain ⟨s, hs, hsv⟩ := (F.isBoundaryLink_iff hvp).1 h
      exact hv s hsv hs
    exact key.2.2.2.2 u' huB w' hwB huw
  -- follow the walk, keeping a sector that touches the first binding
  have walk : ∀ {x : neighbours F.vertex v} (r : (linkGraph F.vertex v).Walk x w'),
      (∀ y ∈ r.support, y ∈ branchPoints (linkGraph F.vertex v) → y = u' ∨ y = w') →
      ∀ c c₀ : F.Side, tail F.vertex c = v → Touches c (x : α) → surfacePoint c₀ = surfacePoint c →
        Touches c₀ u → ∃ c₀ c₁ : F.Side, tail F.vertex c₀ = v ∧ surfacePoint c₀ = surfacePoint c₁ ∧
          Touches c₀ u ∧ Touches c₁ w := by
    intro x r
    generalize hw₀ : w' = w₀ at r
    induction r with
    | nil =>
      subst hw₀
      exact fun _ c c₀ hc hx h0 h0u => ⟨c₀, c, (tail_eq_of_surfacePoint h0).trans hc, h0, h0u, hx⟩
    | @cons x y w₀ hxy r ih =>
      intro hB c c₀ hc hx h0 h0u
      obtain ⟨d, hd, hdx, hdy⟩ := exists_corner hxy
      have hB' : ∀ y ∈ r.support, y ∈ branchPoints (linkGraph F.vertex v) → y = u' ∨ y = w₀ :=
        fun y hy => hB y (by simp [hy])
      by_cases hxB : x ∈ branchPoints (linkGraph F.vertex v)
      · rcases hB x (by simp) hxB with e | e
        · exact ih hw₀ hB' d d hd hdy rfl (by rw [e] at hdx; exact hdx)
        · exact ⟨c₀, c, (tail_eq_of_surfacePoint h0).trans hc, h0, h0u,
            by rw [e, ← hw₀] at hx; exact hx⟩
      · exact ih hw₀ hB' d c₀ hd hdy
          (h0.trans (surfacePoint_eq_of_touches hc hd hx hdx (joint_of_notMem hv x hxB))) h0u
  obtain ⟨c₀, c₁, h0, h01, h0u, h1w⟩ : ∃ c₀ c₁ : F.Side, tail F.vertex c₀ = v ∧
      surfacePoint c₀ = surfacePoint c₁ ∧ Touches c₀ u ∧ Touches c₁ w := by
    obtain ⟨c, hc, hcu⟩ := exists_corner_of_edge hu
    exact walk r hr c c hc hcu rfl hcu
  have h1 := (tail_eq_of_surfacePoint h01).symm.trans h0
  rcases exists_side_of_touches h0 h0u (not_joint (not_isRegular_of_isBinding hp) hu) with
      ⟨a, ea⟩ | ⟨a, ea⟩ <;>
    rcases exists_side_of_touches h1 h1w (not_joint (not_isRegular_of_isBinding hq) hw) with
      ⟨b, eb⟩ | ⟨b, eb⟩
  · exact absurd (hu.trans (ea.symm.trans (by rw [eq_of_surfacePoint h01 a b, eb, hw]))) hpq
  · exact ⟨c₀, before c₁, h0, (head_before c₁).trans h1, by rw [after_before, h01],
      Or.inl ⟨ea.trans hu.symm, eb.trans hw.symm⟩⟩
  · exact ⟨c₁, before c₀, h1, (head_before c₀).trans h0, by rw [after_before, h01],
      Or.inr ⟨eb.trans hw.symm, ea.trans hu.symm⟩⟩
  · refine absurd (hu.trans (ea.symm.trans ?_)) hpq
    rw [eq_of_surfacePoint_after (x := before c₀) (y := before c₁)
      (by rw [after_before, after_before, h01]) a b, eb, hw]

end Checks.FoamDegree
