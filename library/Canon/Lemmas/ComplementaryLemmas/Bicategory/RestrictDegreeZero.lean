/-
Graded 2-functors restricted to the 2-morphisms of degree zero.
-/
import Canon.Lemmas.Bicategory.GradedAdditive
import Canon.Lemmas.Bicategory.GradedCompletion

/-!
# Graded 2-functors on the 2-morphisms of degree zero

A graded additive 2-functor `Ψ` between graded bicategories preserves the degrees of the
2-morphisms, so it restricts to the 2-morphisms of degree zero.

* `ComplementaryLemmas.restrictDegreeZero h`: the restriction of `Ψ` to the parts of degree zero.
* `ComplementaryLemmas.completionToDegreeZero G`: the idempotent completion of the part of degree zero
  as the part of degree zero of the graded idempotent completion.
-/

namespace ComplementaryLemmas

open CategoryTheory Bicategory

universe w v u w' v' u'

section

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)] {G : Grading C}

/-- An isomorphism of degree zero of `C`, as an isomorphism of the part of degree zero. -/
def degreeZeroIso {a b : DegreeZero G} {f g : a ⟶ b}
    (e : DegreeZero.Hom.hom f ≅ DegreeZero.Hom.hom g) (he : e.hom ∈ G.deg _ _ 0) : f ≅ g where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, Grading.mem_of_eq neg_zero (Grading.inv_mem_neg G e he)⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

variable {M : Type u'} [Bicategory.{w', v'} M] [∀ a b : M, Preadditive (a ⟶ b)] {G' : Grading M}
  {Ψ : Pseudofunctor C M}

/-- The restriction of a graded additive 2-functor `Ψ` to the 2-morphisms of degree zero: it does
what `Ψ` does on objects, 1-morphisms and 2-morphisms of degree zero. -/
def restrictDegreeZero (h : G.IsAdditivePseudofunctor G' Ψ) :
    Pseudofunctor (DegreeZero G) (DegreeZero G') where
  obj a := Ψ.obj a.as
  map f := Ψ.map (DegreeZero.Hom.hom f)
  map₂ η := ⟨Ψ.map₂ η.1, h.map₂_mem η.2⟩
  map₂_id _ := Subtype.ext (Ψ.map₂_id _)
  map₂_comp η θ := Subtype.ext (Ψ.map₂_comp η.1 θ.1)
  mapId a := degreeZeroIso (Ψ.mapId a.as) (h.mapId_hom_mem _)
  mapComp f g := degreeZeroIso (Ψ.mapComp f.hom g.hom) (h.mapComp_hom_mem _ _)
  map₂_whisker_left f _ _ η := Subtype.ext (Ψ.map₂_whisker_left f.hom η.1)
  map₂_whisker_right η h := Subtype.ext (Ψ.map₂_whisker_right η.1 h.hom)
  map₂_associator f g h := Subtype.ext (Ψ.map₂_associator f.hom g.hom h.hom)
  map₂_left_unitor f := Subtype.ext (Ψ.map₂_left_unitor f.hom)
  map₂_right_unitor f := Subtype.ext (Ψ.map₂_right_unitor f.hom)

end

/-- The idempotent completion of the part of degree zero of a graded bicategory `C`, as the part of
degree zero of the graded idempotent completion of `C`: it does nothing on objects and on
1-morphisms, and takes a 2-morphism to its underlying 2-morphism of `C`. -/
def completionToDegreeZero {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]
    (G : Grading C) : Pseudofunctor (LocalIdempotentCompletion (DegreeZero G))
      (DegreeZero (GradedCompletion.grading G)) where
  obj a := (DegreeZero.toGradedCompletion G).obj a
  map P := (DegreeZero.toGradedCompletion G).map P
  map₂ φ := ⟨(DegreeZero.toGradedCompletion G).map₂ φ, φ.f.2⟩
  map₂_id P := Subtype.ext ((DegreeZero.toGradedCompletion G).map₂_id P)
  map₂_comp φ ψ := Subtype.ext ((DegreeZero.toGradedCompletion G).map₂_comp φ ψ)
  mapId a := degreeZeroIso (G := GradedCompletion.grading G)
    ((DegreeZero.toGradedCompletion G).mapId a) ((GradedCompletion.grading G).id_mem _)
  mapComp P Q := degreeZeroIso (G := GradedCompletion.grading G)
    ((DegreeZero.toGradedCompletion G).mapComp P Q) ((GradedCompletion.grading G).id_mem _)
  map₂_whisker_left P _ _ φ := Subtype.ext ((DegreeZero.toGradedCompletion G).map₂_whisker_left P φ)
  map₂_whisker_right φ R := Subtype.ext ((DegreeZero.toGradedCompletion G).map₂_whisker_right φ R)
  map₂_associator P Q R := Subtype.ext ((DegreeZero.toGradedCompletion G).map₂_associator P Q R)
  map₂_left_unitor P := Subtype.ext ((DegreeZero.toGradedCompletion G).map₂_left_unitor P)
  map₂_right_unitor P := Subtype.ext ((DegreeZero.toGradedCompletion G).map₂_right_unitor P)

end ComplementaryLemmas
