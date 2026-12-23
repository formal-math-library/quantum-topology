import Canon.HigherCat.HoCat.Sanity
import Canon.Lemmas.HigherCat.EdgeClass

/-!
# Classes of edges and the composition relation of a simplicial space

An arrow of the simplicial space of the levels `X_{m, 0, …, 0}` of an (n+1)-uple simplicial
space `X`, a point of `X_{1, 0, …, 0}`, gives a morphism of the homotopy category of `X`: the
class of the arrow with constant paths. This file relates these morphisms to the composition
relation between path components of the spaces of arrows of that simplicial space.

* If the path component of an arrow has a right inverse for the composition relation, its class
  has a right inverse; likewise on the left. So the class of an invertible arrow is an
  isomorphism.
* In a Segal space the converse holds: an arrow whose class is an isomorphism is invertible.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace HoCatSanity

section Transport

variable (Z : SimplicialObject SSet.{u})

/-- A right inverse of the path component of an arrow `f`, taken between the end points of `f`,
gives a right inverse of the class of the point of `f` between any names of its end points. -/
theorem exists_isComposite_point_left {x y : (Z _⦋0⦌) _⦋0⦌} (f : (Z _⦋1⦌) _⦋0⦌)
    (hs : edgeSource Z f = x) (ht : edgeTarget Z f = y)
    (h : ∃ g : SSet.π₀ (mapSpace Z (edgeTarget Z f) (edgeSource Z f)),
      IsComposite Z (SSet.π₀.mk (mapSpace.ofEdge Z f)) g
        (SSet.π₀.mk (mapSpace.idPoint Z (edgeSource Z f)))) :
    ∃ g : SSet.π₀ (mapSpace Z y x),
      IsComposite Z (SSet.π₀.mk (mapSpace.point Z f hs ht)) g
        (SSet.π₀.mk (mapSpace.idPoint Z x)) := by
  subst hs ht
  exact h

/-- A left inverse of the path component of an arrow `f`, taken between the end points of `f`,
gives a left inverse of the class of the point of `f` between any names of its end points. -/
theorem exists_isComposite_point_right {x y : (Z _⦋0⦌) _⦋0⦌} (f : (Z _⦋1⦌) _⦋0⦌)
    (hs : edgeSource Z f = x) (ht : edgeTarget Z f = y)
    (h : ∃ g : SSet.π₀ (mapSpace Z (edgeTarget Z f) (edgeSource Z f)),
      IsComposite Z g (SSet.π₀.mk (mapSpace.ofEdge Z f))
        (SSet.π₀.mk (mapSpace.idPoint Z (edgeTarget Z f)))) :
    ∃ g : SSet.π₀ (mapSpace Z y x),
      IsComposite Z g (SSet.π₀.mk (mapSpace.point Z f hs ht))
        (SSet.π₀.mk (mapSpace.idPoint Z y)) := by
  subst hs ht
  exact h

/-- A right inverse of the class of the point of an arrow `f`, between any names of its end
points, is a right inverse of the path component of `f` between its own end points. -/
theorem exists_isComposite_ofEdge_left {x y : (Z _⦋0⦌) _⦋0⦌} (f : (Z _⦋1⦌) _⦋0⦌)
    (hs : edgeSource Z f = x) (ht : edgeTarget Z f = y)
    (h : ∃ g : SSet.π₀ (mapSpace Z y x),
      IsComposite Z (SSet.π₀.mk (mapSpace.point Z f hs ht)) g
        (SSet.π₀.mk (mapSpace.idPoint Z x))) :
    ∃ g : SSet.π₀ (mapSpace Z (edgeTarget Z f) (edgeSource Z f)),
      IsComposite Z (SSet.π₀.mk (mapSpace.ofEdge Z f)) g
        (SSet.π₀.mk (mapSpace.idPoint Z (edgeSource Z f))) := by
  subst hs ht
  exact h

/-- A left inverse of the class of the point of an arrow `f`, between any names of its end
points, is a left inverse of the path component of `f` between its own end points. -/
theorem exists_isComposite_ofEdge_right {x y : (Z _⦋0⦌) _⦋0⦌} (f : (Z _⦋1⦌) _⦋0⦌)
    (hs : edgeSource Z f = x) (ht : edgeTarget Z f = y)
    (h : ∃ g : SSet.π₀ (mapSpace Z y x),
      IsComposite Z g (SSet.π₀.mk (mapSpace.point Z f hs ht))
        (SSet.π₀.mk (mapSpace.idPoint Z y))) :
    ∃ g : SSet.π₀ (mapSpace Z (edgeTarget Z f) (edgeSource Z f)),
      IsComposite Z g (SSet.π₀.mk (mapSpace.ofEdge Z f))
        (SSet.π₀.mk (mapSpace.idPoint Z (edgeTarget Z f))) := by
  subst hs ht
  exact h

end Transport

section General

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1))

/-- If the path component of an arrow `a` has a right inverse for the composition relation,
then the class of `a` in the homotopy category has a right inverse: a morphism back whose
composite after the class of `a` is the identity of the source. -/
theorem hoCat.exists_homMk_comp_eq_id {x y : X.Obj} (a : (X.homSpace x y).Obj)
    (h : ∃ g : SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero x)),
      IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero x)
        (SSet.π₀.mk a) g (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero x)))) :
    ∃ g : hoCat.mk y ⟶ hoCat.mk x, hoCat.homMk a ≫ g = 𝟙 (hoCat.mk x) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective g
  refine ⟨hoCat.homMk (x := y) (y := x) b, ?_⟩
  rw [← hoCat.homMk_idHom]
  refine hoCat.homMk_comp_of_isComposite X (x := x) (y := y) (z := x) a b _ ?_
  rw [idHom_eq_idPoint]
  exact hg

/-- If the path component of an arrow `a` has a left inverse for the composition relation, then
the class of `a` in the homotopy category has a left inverse: a morphism back whose composite
before the class of `a` is the identity of the target. -/
theorem hoCat.exists_comp_homMk_eq_id {x y : X.Obj} (a : (X.homSpace x y).Obj)
    (h : ∃ g : SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero x)),
      IsComposite X.zeroSlice (x := X.objZero y) (y := X.objZero x) (z := X.objZero y)
        g (SSet.π₀.mk a) (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero y)))) :
    ∃ g : hoCat.mk y ⟶ hoCat.mk x, g ≫ hoCat.homMk a = 𝟙 (hoCat.mk y) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective g
  refine ⟨hoCat.homMk (x := y) (y := x) b, ?_⟩
  rw [← hoCat.homMk_idHom]
  refine hoCat.homMk_comp_of_isComposite X (x := y) (y := x) (z := y) b a _ ?_
  rw [idHom_eq_idPoint]
  exact hg

/-- If the path component of an arrow `f` has a right inverse for the composition relation,
then the class of `f` in the homotopy category has a right inverse: a morphism back whose
composite after the class of `f` is the identity of the source. -/
theorem hoCat.exists_homOfEdge_comp_eq_id {x y : X.Obj} (f : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice f = X.objZero x) (ht : edgeTarget X.zeroSlice f = X.objZero y)
    (h : ∃ g : SSet.π₀ (mapSpace X.zeroSlice (edgeTarget X.zeroSlice f)
        (edgeSource X.zeroSlice f)),
      IsComposite X.zeroSlice (SSet.π₀.mk (mapSpace.ofEdge X.zeroSlice f)) g
        (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (edgeSource X.zeroSlice f)))) :
    ∃ g : hoCat.mk y ⟶ hoCat.mk x, hoCat.homOfEdge f hs ht ≫ g = 𝟙 (hoCat.mk x) := by
  have h' := exists_isComposite_point_left X.zeroSlice f hs ht h
  rw [← hoCat.π₀_mk_edgeArrow] at h'
  exact hoCat.exists_homMk_comp_eq_id X (hoCat.edgeArrow X f hs ht) h'

/-- If the path component of an arrow `f` has a left inverse for the composition relation, then
the class of `f` in the homotopy category has a left inverse: a morphism back whose composite
before the class of `f` is the identity of the target. -/
theorem hoCat.exists_comp_homOfEdge_eq_id {x y : X.Obj} (f : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice f = X.objZero x) (ht : edgeTarget X.zeroSlice f = X.objZero y)
    (h : ∃ g : SSet.π₀ (mapSpace X.zeroSlice (edgeTarget X.zeroSlice f)
        (edgeSource X.zeroSlice f)),
      IsComposite X.zeroSlice g (SSet.π₀.mk (mapSpace.ofEdge X.zeroSlice f))
        (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (edgeTarget X.zeroSlice f)))) :
    ∃ g : hoCat.mk y ⟶ hoCat.mk x, g ≫ hoCat.homOfEdge f hs ht = 𝟙 (hoCat.mk y) := by
  have h' := exists_isComposite_point_right X.zeroSlice f hs ht h
  rw [← hoCat.π₀_mk_edgeArrow] at h'
  exact hoCat.exists_comp_homMk_eq_id X (hoCat.edgeArrow X f hs ht) h'

/-- The class of an invertible arrow is an isomorphism of the homotopy category. -/
theorem hoCat.isIso_homOfEdge_of_isInvertible {x y : X.Obj} (f : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource X.zeroSlice f = X.objZero x) (ht : edgeTarget X.zeroSlice f = X.objZero y)
    (h : IsInvertible X.zeroSlice f) : IsIso (hoCat.homOfEdge f hs ht) := by
  obtain ⟨g, hg⟩ := hoCat.exists_homOfEdge_comp_eq_id X f hs ht h.1
  obtain ⟨k, hk⟩ := hoCat.exists_comp_homOfEdge_eq_id X f hs ht h.2
  have hkg : k = g := by
    calc k = k ≫ hoCat.homOfEdge f hs ht ≫ g := by rw [hg, Category.comp_id]
      _ = g := by rw [← Category.assoc, hk, Category.id_comp]
  exact ⟨g, hg, hkg ▸ hk⟩

end General

section Segal

variable (X : NUpleSimplicialSpace.{u} 1)

/-- In a Segal space, an arrow whose class in the homotopy category is an isomorphism has a
right inverse and a left inverse for the composition relation between path components: the
inverse is the class of an arrow, and the two composites are read off from composition
witnesses. -/
theorem hoCat.exists_isComposite_of_isIso_homMk (hX : IsSegalSpace X.zeroSlice) {x y : X.Obj}
    (a : (X.homSpace x y).Obj) (h : IsIso (hoCat.homMk a)) :
    (∃ g : SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero x)),
      IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero x)
        (SSet.π₀.mk a) g (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero x)))) ∧
    ∃ g : SSet.π₀ (mapSpace X.zeroSlice (X.objZero y) (X.objZero x)),
      IsComposite X.zeroSlice (x := X.objZero y) (y := X.objZero x) (z := X.objZero y)
        g (SSet.π₀.mk a) (SSet.π₀.mk (mapSpace.idPoint X.zeroSlice (X.objZero y))) := by
  obtain ⟨g, hg₁, hg₂⟩ := h
  obtain ⟨b, rfl⟩ := hoCat.exists_eq_homMk_of_isSegalSpace X hX g
  rw [← hoCat.homMk_idHom] at hg₁ hg₂
  have h₁ := (hoCat.homMk_comp_eq_iff_isComposite X hX (x := x) (y := y) (z := x) a b _).1 hg₁
  have h₂ := (hoCat.homMk_comp_eq_iff_isComposite X hX (x := y) (y := x) (z := y) b a _).1 hg₂
  rw [idHom_eq_idPoint] at h₁ h₂
  exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩

/-- In a Segal space, an arrow whose class in the homotopy category is an isomorphism is
invertible. -/
theorem hoCat.isInvertible_of_isIso_homOfEdge (hX : IsSegalSpace X.zeroSlice) {x y : X.Obj}
    (f : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource X.zeroSlice f = X.objZero x)
    (ht : edgeTarget X.zeroSlice f = X.objZero y) (h : IsIso (hoCat.homOfEdge f hs ht)) :
    IsInvertible X.zeroSlice f := by
  rw [hoCat.homOfEdge_eq_homMk] at h
  have h' := hoCat.exists_isComposite_of_isIso_homMk X hX (hoCat.edgeArrow X f hs ht) h
  rw [hoCat.π₀_mk_edgeArrow] at h'
  exact ⟨exists_isComposite_ofEdge_left X.zeroSlice f hs ht h'.1,
    exists_isComposite_ofEdge_right X.zeroSlice f hs ht h'.2⟩

/-- In a Segal space, the class of an arrow in the homotopy category is an isomorphism exactly
when the arrow is invertible. -/
theorem hoCat.isIso_homOfEdge_iff_isInvertible (hX : IsSegalSpace X.zeroSlice) {x y : X.Obj}
    (f : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource X.zeroSlice f = X.objZero x)
    (ht : edgeTarget X.zeroSlice f = X.objZero y) :
    IsIso (hoCat.homOfEdge f hs ht) ↔ IsInvertible X.zeroSlice f :=
  ⟨hoCat.isInvertible_of_isIso_homOfEdge X hX f hs ht,
    hoCat.isIso_homOfEdge_of_isInvertible X f hs ht⟩

end Segal

end HigherCat
