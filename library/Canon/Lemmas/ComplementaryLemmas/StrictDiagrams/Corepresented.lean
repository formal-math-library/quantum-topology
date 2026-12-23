import Canon.Lemmas.ComplementaryLemmas.StrictDiagrams.TwoCocycles
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration

/-!
# Maps from a corepresented diagram of sets

The sections of a diagram of sets are its elements, a discrete left fibration over the nerve.  If
an object `a` represents the diagram, the representing element is initial, and two maps to a
diagram of spaces with one vertex at `a` are homotopic.

See more: Lurie, *Higher topos theory*, Proposition 4.4.4.5.

## Main results

* `ComplementaryLemmas.StrictDiagrams.isStronglyInitial_elementVertex`
* `ComplementaryLemmas.StrictDiagrams.areHomotopic_of_bijective`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  InfinityCat InfinityCat.LeftStraighten

noncomputable section

namespace ComplementaryLemmas.StrictDiagrams

variable {I : Type u} [SmallCategory I] {P : I ⥤ Type u}

/-- Sections of sets with the same first member are equal. -/
theorem pointSection_ext {m : ℕ} {s : ComposableArrows I m} {v v' : PointSection P s}
    (h : member v 0 = member v' 0) : v = v' := by
  rw [eq_ofPoint v, eq_ofPoint v', h]

/-- The first member of the section of a point is the point. -/
theorem member_ofPoint {m : ℕ} (s : ComposableArrows I m) (x : P.obj (s.obj 0)) :
    member (ofPoint s x) 0 = x := by
  change P.map (s.map (𝟙 0)) x = x
  rw [s.map_id, P.map_id]
  rfl

variable (P) in
/-- The elements of a diagram of sets, as a simplicial set over the nerve. -/
abbrev elements : Over (nerve I : SSet.{u}) :=
  (sections (discreteDiagram P)).obj

/-- The vertex of an element. -/
def elementVertex {b : I} (y : P.obj b) : (elements P).left _⦋0⦌ :=
  ⟨nerveEquiv.symm b, ofPoint (P := P) (nerveEquiv.symm b : ComposableArrows I 0) y⟩

/-- Every vertex is the vertex of an element. -/
theorem eq_elementVertex (t : (elements P).left _⦋0⦌) :
    t = elementVertex (b := (t.1 : ComposableArrows I 0).obj 0)
      (member (s := (t.1 : ComposableArrows I 0)) t.2 0) := by
  obtain ⟨s, v⟩ := t
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective s
  exact congrArg (Sigma.mk _) (eq_ofPoint (s := (nerveEquiv.symm b : ComposableArrows I 0)) v)

/-- Different elements have different vertices. -/
theorem elementVertex_injective {b : I} {y y' : P.obj b}
    (h : elementVertex y = elementVertex y') : y = y' := by
  have h' := eq_of_heq (Sigma.mk.inj h).2
  have := congrArg (fun v : PointSection P (nerveEquiv.symm b : ComposableArrows I 0) =>
    member v 0) h'
  exact (member_ofPoint _ _).symm.trans (this.trans (member_ofPoint _ _))

/-- The sections of a diagram of sets form a discrete left fibration. -/
theorem isDiscreteLeftFibration_elements : IsDiscreteLeftFibration (elements P).hom := by
  rintro n t ⟨s, v⟩ hx
  let t' : ComposableArrows I n := t
  obtain rfl : s = vertexOf t 0 := hx
  let x : P.obj (t'.obj 0) := member (s := (vertexOf t 0 : ComposableArrows I 0)) v 0
  refine ⟨⟨t, ofPoint (P := P) t' x⟩, ⟨rfl, ?_⟩, ?_⟩
  · refine congrArg (Sigma.mk _) (pointSection_ext (s := (vertexOf t 0 : ComposableArrows I 0)) ?_)
    exact member_ofPoint t' x
  · rintro ⟨t₁, v₁⟩ ⟨h₁, h₂⟩
    obtain rfl : t₁ = t := h₁
    refine congrArg (Sigma.mk _) (pointSection_ext (s := t') ?_)
    have h' := eq_of_heq (Sigma.mk.inj h₂).2
    have := congrArg (fun v : PointSection P (vertexOf t₁ 0 : ComposableArrows I 0) =>
      member v 0) h'
    exact Eq.trans this (member_ofPoint t' x).symm

/-- The edge of an element and a morphism. -/
def elementEdge {a b : I} (y : P.obj a) (f : a ⟶ b) : (elements P).left _⦋1⦌ :=
  ⟨ComposableArrows.mk₁ f, ofPoint (P := P) (ComposableArrows.mk₁ f) y⟩

/-- The edge of an element starts at the element. -/
theorem elementEdge_δ_one {a b : I} (y : P.obj a) (f : a ⟶ b) :
    (elements P).left.δ 1 (elementEdge y f) = elementVertex y :=
  (eq_elementVertex _).trans (congrArg (elementVertex (b := a))
    (member_ofPoint (ComposableArrows.mk₁ f) y))

/-- The edge of an element ends at its image. -/
theorem elementEdge_δ_zero {a b : I} (y : P.obj a) (f : a ⟶ b) :
    (elements P).left.δ 0 (elementEdge y f) = elementVertex (P.map f y) :=
  eq_elementVertex _

/-- The vertices over an object are its elements. -/
theorem exists_eq_elementVertex {b : I} {t : (elements P).left _⦋0⦌}
    (h : (elements P).hom.app _ t = nerveEquiv.symm b) : ∃ y : P.obj b, t = elementVertex y := by
  obtain ⟨s, v⟩ := t
  obtain rfl : s = nerveEquiv.symm b := h
  exact ⟨_, eq_elementVertex _⟩

/-- The edges over a morphism are the edges of elements of its source. -/
theorem exists_eq_elementEdge {a b : I} {f : a ⟶ b} {e : (elements P).left _⦋1⦌}
    (h : (elements P).hom.app _ e = ComposableArrows.mk₁ f) :
    ∃ y : P.obj a, e = elementEdge y f := by
  obtain ⟨s, v⟩ := e
  obtain rfl : s = ComposableArrows.mk₁ f := h
  exact ⟨_, congrArg (Sigma.mk _) (eq_ofPoint (s := ComposableArrows.mk₁ f) v)⟩

/-- A representing element is a strongly initial vertex. -/
theorem isStronglyInitial_elementVertex {a : I} {y : P.obj a}
    (h : ∀ b, Function.Bijective fun f : a ⟶ b => P.map f y) :
    IsStronglyInitial (elementVertex y) := by
  refine (isDiscreteLeftFibration_elements.isStronglyInitial_iff (D := I) (elementVertex y) a
    rfl).2 fun t b ht => ?_
  obtain ⟨z, rfl⟩ := exists_eq_elementVertex ht
  obtain ⟨f, rfl⟩ := (h b).2 z
  refine ⟨f, ⟨elementEdge y f, rfl, elementEdge_δ_one y f, elementEdge_δ_zero y f⟩, ?_⟩
  rintro f' ⟨e, h', h₁, h₀⟩
  obtain ⟨y', rfl⟩ := exists_eq_elementEdge h'
  obtain rfl := elementVertex_injective ((elementEdge_δ_one y' f').symm.trans h₁)
  exact (h b).1 (elementVertex_injective ((elementEdge_δ_zero y' f').symm.trans h₀))

/-- If a diagram of spaces has one vertex at an object, its sections have one vertex there. -/
theorem sections_vertex_eq {F : I ⥤ InfinityCat.Kan.{u}} {a : I}
    [Subsingleton ((F.obj a).obj _⦋0⦌)] {t t' : (sections F).obj.left _⦋0⦌}
    (h : (sections F).obj.hom.app _ t = nerveEquiv.symm a)
    (h' : (sections F).obj.hom.app _ t' = nerveEquiv.symm a) : t = t' := by
  have e : (nerveEquiv.symm a : (nerve I : SSet.{u}) _⦋0⦌) =
      (nerve I).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (nerveEquiv.symm a) := rfl
  obtain ⟨y, rfl⟩ := DiagramRectification.exists_valueSection_eq
    (F := F ⋙ ObjectProperty.ι _) a t (h.trans e)
  obtain ⟨y', rfl⟩ := DiagramRectification.exists_valueSection_eq
    (F := F ⋙ ObjectProperty.ι _) a t' (h'.trans e)
  exact congrArg _ (Subsingleton.elim (α := (F.obj a).obj _⦋0⦌) y y')

/-- Let `P` be represented by an object `a`. Any two maps from `P` to a diagram of spaces with one
vertex at `a` are homotopic. -/
theorem areHomotopic_of_bijective {a : I} {y : P.obj a}
    (h : ∀ b, Function.Bijective fun f : a ⟶ b => P.map f y) {F : I ⥤ InfinityCat.Kan.{u}}
    [Subsingleton ((F.obj a).obj _⦋0⦌)] (f g : sections (discreteDiagram P) ⟶ sections F) :
    AreHomotopic f g := by
  have e (q : sections (discreteDiagram P) ⟶ sections F) :
      (sections F).obj.hom.app _ (q.hom.left.app _ (elementVertex y)) = nerveEquiv.symm a :=
    congrArg (fun k : (elements P).left ⟶ nerve I => k.app _ (elementVertex y)) (Over.w q.hom)
  obtain ⟨H, h₀, h₁, hH⟩ := (sections F).property.exists_homotopy_of_isStronglyInitial
    (isStronglyInitial_elementVertex h) f.hom.left g.hom.left
    ((Over.w f.hom).trans (Over.w g.hom).symm) (sections_vertex_eq (e f) (e g))
  exact ⟨H, hH.trans (congrArg _ (Over.w f.hom)), h₀, h₁⟩

end ComplementaryLemmas.StrictDiagrams
