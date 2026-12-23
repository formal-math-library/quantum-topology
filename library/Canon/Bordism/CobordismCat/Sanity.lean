/-
Tests for the cobordism category.
-/
import Canon.Bordism.CobordismCat
import Canon.Bordism.Category.Sanity
import Canon.Bordism.TwoDim
import Canon.Bordism.Witnesses.SignedCountInvariant
import Canon.Lemmas.Bordism.IntervalBordism

/-!
# Tests for `Canon.Bordism.CobordismCat`

The morphisms: every morphism is the class of a cobordism; two cobordisms give the same morphism
exactly when they are diffeomorphic compatibly with the boundaries; there is a morphism from `M`
to `N` exactly when `M` and `N` are cobordant, and then also one from `N` to `M`.

Composition and identities: the composite of two classes is the class of the gluing, and of
every gluing; the identity is the class of the cylinder, a cobordism from `M` to itself is the
identity exactly when it is diffeomorphic to the cylinder, and composing with a cylinder changes
nothing.

The reversed manifold: the cylinder over `M` also bounds `-M ⊔ M`, so it gives a morphism from
`-M ⊔ M` to the empty manifold and one from the empty manifold to `M ⊔ -M`.

Examples: the disc and the pair of pants are morphisms between unions of circles; manifolds
which are diffeomorphic by an orientation-preserving diffeomorphism are isomorphic objects; a
closed manifold of dimension `d + 1` is an endomorphism of the empty manifold, and the sphere is
not the identity; the empty manifold is isomorphic to no other object, although the disc is a
morphism from it to the circle; in dimension zero the objects are finite sets of points, and
there is no morphism from the point to the empty manifold.
-/

namespace BordismB.CobordismCatSanity

open CategoryTheory ClosedOrientedManifold

open scoped Manifold ContDiff

variable {d : ℕ}

/-! ### Morphisms -/

/-- Every morphism of the cobordism category is the class of a cobordism. -/
theorem exists_eq_mk {X Y : cobordismCat d} (f : X ⟶ Y) : ∃ W : BordismB X Y, f = Hom.mk W := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  exact ⟨W, rfl⟩

/-- Two cobordisms give the same morphism exactly when they are equivalent: a diffeomorphism
between them preserves the orientations and respects the identifications of the ends. -/
theorem mk_eq_mk_iff {X Y : cobordismCat d} (W W' : BordismB X Y) :
    (Hom.mk W : X ⟶ Y) = Hom.mk W' ↔ W.Equiv W' :=
  Hom.mk_eq_mk_iff

/-- There is a morphism from `X` to `Y` exactly when `X` and `Y` are cobordant. -/
theorem nonempty_hom_iff (X Y : cobordismCat d) :
    Nonempty (X ⟶ Y) ↔ Nonempty (BordismB X Y) :=
  ⟨fun ⟨f⟩ => (Hom.exists_rep f).elim fun W _ => ⟨W⟩, fun ⟨W⟩ => ⟨Hom.mk W⟩⟩

/-- If there is a morphism from `X` to `Y`, there is one from `Y` to `X`: a cobordism read
backwards, with the opposite orientation. -/
theorem nonempty_hom_symm {X Y : cobordismCat d} (h : Nonempty (X ⟶ Y)) : Nonempty (Y ⟶ X) := by
  obtain ⟨W⟩ := (nonempty_hom_iff X Y).1 h
  exact ⟨Hom.mk W.reverse⟩

/-! ### Composition and identities -/

/-- The composite of the classes of two cobordisms is the class of their gluing along the common
end. -/
theorem mk_comp_mk {X Y Z : cobordismCat d} (W : BordismB X Y) (W' : BordismB Y Z) :
    ((Hom.mk W : X ⟶ Y) ≫ (Hom.mk W' : Y ⟶ Z) : X ⟶ Z) = (Hom.mk (glue W W') : X ⟶ Z) :=
  Hom.mk_comp_mk W W'

/-- The composite of the classes of two cobordisms is the class of every cobordism which is a
gluing of them along the common end. -/
theorem mk_comp_mk_eq_of_isGluing {X Y Z : cobordismCat d} {W : BordismB X Y}
    {W' : BordismB Y Z} {V : BordismB X Z} {j : W.carrier → V.carrier}
    {j' : W'.carrier → V.carrier} (h : IsGluing W W' V j j') :
    ((Hom.mk W : X ⟶ Y) ≫ (Hom.mk W' : Y ⟶ Z) : X ⟶ Z) = (Hom.mk V : X ⟶ Z) :=
  Hom.mk_comp_mk_eq_of_isGluing h

/-- The identity of `X` is the class of the cylinder over `X`. -/
theorem id_eq_mk_cylinder (X : cobordismCat d) : 𝟙 X = (Hom.mk (cylinder X) : X ⟶ X) :=
  rfl

/-- A cobordism from `X` to itself gives the identity exactly when it is equivalent to the
cylinder over `X`. -/
theorem mk_eq_id_iff {X : cobordismCat d} (C : BordismB X X) :
    (Hom.mk C : X ⟶ X) = 𝟙 X ↔ C.Equiv (cylinder X) := by
  rw [id_eq_mk_cylinder]
  exact Hom.mk_eq_mk_iff

/-- Gluing the cylinder over the source to a cobordism does not change its class. -/
theorem mk_cylinder_comp_mk {X Y : cobordismCat d} (W : BordismB X Y) :
    ((Hom.mk (cylinder X) : X ⟶ X) ≫ (Hom.mk W : X ⟶ Y) : X ⟶ Y) = (Hom.mk W : X ⟶ Y) :=
  Category.id_comp (X := X) (Y := Y) (Hom.mk W)

/-- Gluing the cylinder over the target to a cobordism does not change its class. -/
theorem mk_comp_mk_cylinder {X Y : cobordismCat d} (W : BordismB X Y) :
    ((Hom.mk W : X ⟶ Y) ≫ (Hom.mk (cylinder Y) : Y ⟶ Y) : X ⟶ Y) = (Hom.mk W : X ⟶ Y) :=
  Category.comp_id (X := X) (Y := Y) (Hom.mk W)

/-! ### The reversed manifold -/

/-- The cylinder over `M` bounds `-M ⊔ M`: it gives a morphism from `-M ⊔ M` to the empty
manifold. -/
theorem nonempty_hom_reverse_sum_self (M : ClosedOrientedManifold d) :
    Nonempty ((show cobordismCat d from M.reverse.sum M) ⟶ (show cobordismCat d from empty d)) :=
  ⟨Hom.mk (cylinder M).bendOut⟩

/-- The cylinder over `M` bounds `M ⊔ -M`: it gives a morphism from the empty manifold to
`M ⊔ -M`. -/
theorem nonempty_hom_empty_sum_reverse (M : ClosedOrientedManifold d) :
    Nonempty ((show cobordismCat d from empty d) ⟶ (show cobordismCat d from M.sum M.reverse)) :=
  ⟨Hom.mk (cylinder M).bendIn⟩

/-! ### Examples -/

/-- The disc is a morphism from the empty manifold to the circle. -/
theorem nonempty_hom_empty_circle :
    Nonempty ((show cobordismCat 1 from empty 1) ⟶ (show cobordismCat 1 from circle)) :=
  ⟨Hom.mk disc⟩

/-- The pair of pants is a morphism from two circles to one circle. -/
theorem nonempty_hom_circle_sum_circle :
    Nonempty ((show cobordismCat 1 from circle.sum circle) ⟶ (show cobordismCat 1 from circle)) :=
  ⟨Hom.mk pants⟩

/-- Manifolds which are diffeomorphic by an orientation-preserving diffeomorphism are isomorphic
objects of the cobordism category. -/
theorem nonempty_iso_of_diffeomorph {M N : ClosedOrientedManifold d}
    (f : M.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ N.carrier) (hf : M.orientation.Preserves N.orientation f) :
    Nonempty ((show cobordismCat d from M) ≅ (show cobordismCat d from N)) :=
  ⟨isoOfDiffeo f hf⟩

/-- **Morphisms are more than their existence.**  In every dimension some object has an
endomorphism which is not the identity: the sphere, a closed manifold read as a cobordism from
the empty manifold to itself. -/
theorem exists_hom_ne_id (d : ℕ) : ∃ (X : cobordismCat d) (f : X ⟶ X), f ≠ 𝟙 X :=
  ⟨empty d, Hom.mk (sphere d), CategorySanity.mk_sphere_ne_id d⟩

/-- The empty manifold is isomorphic to no manifold with a point. -/
theorem isEmpty_iso_empty (N : ClosedOrientedManifold d) [Nonempty N.carrier] :
    IsEmpty ((show cobordismCat d from empty d) ≅ (show cobordismCat d from N)) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨W, hW⟩ := Hom.exists_rep e.hom
  have : Nonempty W.carrier :=
    ⟨W.outCollar (Manifold.halfLineMk 0, Classical.arbitrary N.carrier)⟩
  refine CategorySanity.not_isIso_mk_of_nonempty W ?_
  rw [hW]
  exact e.isIso_hom

/-- **Morphisms are not invertible.**  There are two objects with a morphism from the first to
the second which are not isomorphic: the empty manifold and the circle, joined by the disc. -/
theorem exists_hom_and_isEmpty_iso : ∃ X Y : cobordismCat 1, Nonempty (X ⟶ Y) ∧ IsEmpty (X ≅ Y) :=
  have : Nonempty circle.carrier := ⟨(1 : Circle)⟩
  ⟨empty 1, circle, nonempty_hom_empty_circle, isEmpty_iso_empty circle⟩

/-- In dimension zero the objects are finite sets of points. -/
theorem finite_carrier (X : cobordismCat 0) : Finite (ClosedOrientedManifold.carrier X) :=
  Manifold.finite_of_chartedSpace_euclidean_zero (show ClosedOrientedManifold 0 from X).carrier

/-- There is no morphism from the positive point to the empty manifold: the number of points of
a closed oriented manifold of dimension zero, counted with signs, is the same at the two ends of
a cobordism. -/
theorem isEmpty_hom_point_empty :
    IsEmpty ((show cobordismCat 0 from point) ⟶ (show cobordismCat 0 from empty 0)) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨W, -⟩ := Hom.exists_rep f
  have h := signedCount_eq_of_bordism W
  have h0 : signedCount (empty 0) = 0 := finsum_of_isEmpty _
  rw [signedCount_point, h0] at h
  exact one_ne_zero h

/-- **Not all objects are joined by a morphism.**  In dimension zero there are two objects with
no morphism from the first to the second. -/
theorem exists_isEmpty_hom : ∃ X Y : cobordismCat 0, IsEmpty (X ⟶ Y) :=
  ⟨point, empty 0, isEmpty_hom_point_empty⟩

end BordismB.CobordismCatSanity
