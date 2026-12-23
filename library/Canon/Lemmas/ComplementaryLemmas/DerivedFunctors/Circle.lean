import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.AllPoints
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Unipotent
import Mathlib.CategoryTheory.Action

/-!
# A site on which the multiplicative group is a circle

On the site of a space with two indiscrete points and its two points, with functions to the field of
three elements, the points of the multiplicative group form a circle with four edges. A unipotent
local system of rank two on the circle is an extension of constant ones, but it is not a retract of
an object pulled back along a functor that takes an edge to an initial object, such as the quotient
map of the group by its translations.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry.Perfectoid
  AlgebraicGeometry.Perfectoid.PerfdData

universe v w'

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

/-- The multiplicative group. -/
def multiplicativeGroup {C : Type v} [SmallCategory C] (P : PerfdData.{v, v, v} C) :
    Cᵒᵖ ⥤ Type v where
  obj T := (P.ring.obj T)ˣ
  map f := TypeCat.ofHom (Units.map (P.ring.map f).hom.toMonoidHom)
  map_id T := by ext x; exact congrArg (fun g => g.hom x.1) (P.ring.map_id T)
  map_comp f g := by ext x; exact congrArg (fun h => h.hom x.1) (P.ring.map_comp f g)

/-- There is exactly one isomorphism between two points of a torsor. -/
abbrev uniqueTorsorHom {G : Type v} [Group G] (a b : Core (ActionCategory G G)) :
    Unique (a ⟶ b) where
  default :=
    let x : G := a.of.back
    let y : G := b.of.back
    ⟨(Groupoid.isoEquivHom a.of b.of).symm ⟨y * x⁻¹, inv_mul_cancel_right y x⟩⟩
  uniq f := Core.hom_ext (Subtype.ext (eq_mul_inv_of_mul_eq (G := G) f.iso.hom.2))

/-- A space with two indiscrete points, and its two points. -/
def circleSpace : WalkingCospan ⥤ Type :=
  cospan (TypeCat.ofHom fun _ : PUnit => false) (TypeCat.ofHom fun _ : PUnit => true)

/-- The two points of an indiscrete space, with functions to a field of three elements. -/
def circleSite : PerfdData.{0, 0, 0} WalkingCospan where
  space := circleSpace ⋙ TopCat.trivial
  ring := (cospan (CommRingCat.ofHom (RingHom.fst (ZMod 3) (ZMod 3))).op
    (CommRingCat.ofHom (RingHom.snd (ZMod 3) (ZMod 3))).op).leftOp
  IsAffinoid _ := True
  openImmersion := MorphismProperty.isomorphisms _
  isOpenEmbedding f hf :=
    have : IsIso f := hf
    (TopCat.homeoOfIso (asIso ((circleSpace ⋙ TopCat.trivial).map f))).isOpenEmbedding
  compactSpace {X} _ := by
    have : Finite ((circleSpace ⋙ TopCat.trivial).obj X) := by
      obtain _ | _ | _ := X
      · exact inferInstanceAs (Finite Bool)
      · exact inferInstanceAs (Finite PUnit)
      · exact inferInstanceAs (Finite PUnit)
    exact Finite.compactSpace
  exists_point {X Y Z} f g x y h := by
    obtain _ | i := f
    · exact ⟨_, y, g, 𝟙 _, by simp, h.symm, by simp⟩
    obtain _ | j := g
    · exact ⟨_, x, 𝟙 _, WidePullbackShape.Hom.term i, by simp, by simp, h⟩
    obtain _ | _ := i <;> obtain _ | _ := j
    · exact ⟨_, x, 𝟙 _, 𝟙 _, rfl, rfl, rfl⟩
    · exact (Bool.false_ne_true h).elim
    · exact (Bool.false_ne_true h.symm).elim
    · exact ⟨_, x, 𝟙 _, 𝟙 _, rfl, rfl, rfl⟩

/-- The points of the multiplicative group on the circle site: a circle of four edges. -/
abbrev circle : Cat.{0, 0} :=
  (allPoints WalkingCospan).obj (multiplicativeGroup circleSite ⋙ typeToCat)

/-- An arrow of the circle is an identity or goes from an edge to a vertex. -/
lemma eq_or_of_hom {x y : circle} (f : x ⟶ y) :
    x = y ∨ x.base = op none ∧ ∃ i, y.base = op (some i) := by
  obtain ⟨⟨X⟩, ⟨⟨s⟩⟩⟩ := x
  obtain ⟨⟨Y⟩, ⟨⟨t⟩⟩⟩ := y
  have h := map_pointBase f
  obtain ⟨b, hb⟩ : ∃ b : Y ⟶ X, pointBase f = b.op := ⟨(pointBase f).unop, rfl⟩
  rw [hb] at h
  obtain _ | i := b
  · left
    obtain rfl : s = t := (congrArg (fun g => g s)
      ((multiplicativeGroup circleSite).map_id (op _))).symm.trans h
    rfl
  · exact Or.inr ⟨rfl, i, rfl⟩

section Cocycle

variable (k : Type) [Field k]

open Classical in
/-- The edge at which the unipotent functor is twisted. -/
def twistEdge : ∀ X : WalkingCospan, (circleSite.ring.obj (op X))ˣ → k
  | none, s => if s = -1 then 1 else 0
  | some _, _ => 0

/-- The vertices at which the unipotent functor is twisted. -/
def twistVertex : WalkingCospan → k
  | some .left => 1
  | _ => 0

/-- The cocycle on the circle which is one on one edge, at one of its two vertices. -/
def twist (x y : circle) : k :=
  twistVertex k y.base.unop * twistEdge k x.base.unop x.fiber.of.as

lemma twist_self (x : circle) : twist k x x = 0 := by
  obtain ⟨⟨_ | i⟩, s⟩ := x
  · exact zero_mul _
  · exact mul_zero _

lemma twist_comp {x y z : circle} (f : x ⟶ y) (g : y ⟶ z) :
    twist k x z = twist k x y + twist k y z := by
  obtain rfl | ⟨-, i, hi⟩ := eq_or_of_hom f
  · rw [twist_self, zero_add]
  · obtain rfl | ⟨hy, -⟩ := eq_or_of_hom g
    · rw [twist_self, add_zero]
    · exact nomatch hi.symm.trans hy

/-- The unipotent functor of rank two on the circle. -/
def circleUnipotent : circle ⥤ ModuleCat k :=
  unipotent (fun {x y} _ => twist k x y) (twist_self k) (twist_comp k)

variable {k} {u v : circle → k}
  (h : ∀ ⦃y z : circle⦄ (_ : y ⟶ z), u z = u y + twist k y z * v y ∧ v z = v y)

/-- An edge of the circle. -/
abbrev edge (s : (ZMod 3 × ZMod 3)ˣ) : circle :=
  pointOf (T := op none) s

include h in
/-- Two edges with the same vertex on the left. -/
lemma eq_of_left {s t : (ZMod 3 × ZMod 3)ˣ} (hst : s.1.1 = t.1.1) :
    u (edge s) + twistEdge k none s * v (edge s) = u (edge t) + twistEdge k none t * v (edge t) ∧
      v (edge s) = v (edge t) := by
  have e : (multiplicativeGroup circleSite).map (WalkingCospan.Hom.inl).op s =
    (multiplicativeGroup circleSite).map (WalkingCospan.Hom.inl).op t := Units.ext hst
  have h₁ := h (pointMap (x := s) (WalkingCospan.Hom.inl).op rfl)
  have h₂ := h (pointMap (x := t) (WalkingCospan.Hom.inl).op e.symm)
  have h₃ (r : (ZMod 3 × ZMod 3)ˣ) : twist k (edge r) (pointOf
    ((multiplicativeGroup circleSite).map (WalkingCospan.Hom.inl).op s)) = twistEdge k none r :=
      one_mul _
  rw [h₃] at h₁ h₂
  exact ⟨h₁.1.symm.trans h₂.1, h₁.2.symm.trans h₂.2⟩

include h in
/-- Two edges with the same vertex on the right. -/
lemma eq_of_right {s t : (ZMod 3 × ZMod 3)ˣ} (hst : s.1.2 = t.1.2) :
    u (edge s) = u (edge t) ∧ v (edge s) = v (edge t) := by
  have e : (multiplicativeGroup circleSite).map (WalkingCospan.Hom.inr).op s =
    (multiplicativeGroup circleSite).map (WalkingCospan.Hom.inr).op t := Units.ext hst
  have h₁ := h (pointMap (x := s) (WalkingCospan.Hom.inr).op rfl)
  have h₂ := h (pointMap (x := t) (WalkingCospan.Hom.inr).op e.symm)
  have h₃ (r : (ZMod 3 × ZMod 3)ˣ) : twist k (edge r) (pointOf
    ((multiplicativeGroup circleSite).map (WalkingCospan.Hom.inr).op s)) = 0 := zero_mul _
  rw [h₃, zero_mul, add_zero] at h₁ h₂
  exact ⟨h₁.1.symm.trans h₂.1, h₁.2.symm.trans h₂.2⟩

include h in
/-- The cocycle is not a coboundary: its sum around the circle is one. -/
lemma eq_zero_of_family : v (edge 1) = 0 := by
  let b : (ZMod 3 × ZMod 3)ˣ := ⟨(1, -1), (1, -1), by decide, by decide⟩
  obtain ⟨h₁, h₁'⟩ := eq_of_left h (s := 1) (t := b) rfl
  obtain ⟨h₂, h₂'⟩ := eq_of_right h (s := b) (t := -1) rfl
  obtain ⟨h₃, h₃'⟩ := eq_of_left h (s := -1) (t := -b) rfl
  obtain ⟨h₄, h₄'⟩ := eq_of_right h (s := -b) (t := 1) (by decide)
  have hne {s : (ZMod 3 × ZMod 3)ˣ} (hs : s ≠ -1) : twistEdge k none s = 0 := if_neg hs
  have heq : twistEdge k none (-1 : (ZMod 3 × ZMod 3)ˣ) = 1 := if_pos rfl
  rw [hne (by decide), hne (by decide)] at h₁
  rw [heq, hne (by decide)] at h₃
  linear_combination h₁' + h₂' + h₃ + h₄ + h₁ + h₂

end Cocycle

variable (k : Type) [Field k] [∀ X : Cat.{0, 0}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{0} k)]

/-- The space with two points is final. -/
def isTerminalOne : IsTerminal WalkingCospan.one :=
  IsTerminal.ofUniqueHom
    (fun X => match X with
      | none => 𝟙 _
      | some i => WidePullbackShape.Hom.term i)
    fun _ _ => Subsingleton.elim _ _

/-- The unipotent local system of rank two on the circle is not a retract of an object pulled back
along a functor that takes an edge to an initial object. -/
theorem isEmpty_retract_circleUnipotent {Y : Cat.{0, 0}} {q : circle ⥤ Y}
    (hq : IsInitial (q.obj (edge 1))) (N : Sheaves k Y) :
    IsEmpty (Retract ((DerivedCategory.singleFunctor _ 0).obj (circleUnipotent k))
      ((restrict k q).obj N)) :=
  isEmpty_retract_unipotent _ _ _ _ hq (fun _ _ h => eq_zero_of_family h) N

end ComplementaryLemmas.DerivedFunctors
