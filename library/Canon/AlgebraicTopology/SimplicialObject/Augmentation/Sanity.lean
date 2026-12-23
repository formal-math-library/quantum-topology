import Canon.AlgebraicTopology.SimplicialObject.Augmentation
import Mathlib.AlgebraicTopology.SimplexCategory.Augmented.Basic
import Mathlib.CategoryTheory.Adjunction.Comma
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the trivial augmentation functor

* Dropping the augmentation of a trivially augmented simplicial object gives the object back; its
  point is the terminal object and its augmentation is the unique morphism.
* The trivial augmentation is right adjoint to dropping the augmentation, and it is the only right
  adjoint up to isomorphism. An augmented simplicial object is the trivial augmentation of its
  underlying simplicial object exactly when its point is terminal.
* In terms of presheaves on the augmented simplex category: the trivial augmentation is right
  adjoint to the restriction along the inclusion of the simplex category, its value is a right
  Kan extension along that inclusion, and a presheaf comes from it exactly when its value at the
  initial object is terminal.
* For simplicial sets the point is a one-point set. The discrete simplicial set on `Bool` keeps
  its two vertices, which the augmentation identifies; the same simplicial set augmented over
  `Bool` itself is not a trivial augmentation.
-/

namespace CategoryTheory.SimplicialObject.trivAugmentation

universe v u

open CategoryTheory Limits Opposite Simplicial

section General

variable (C : Type u) [Category.{v} C] [HasTerminal C]

/-- Dropping the augmentation after the trivial augmentation is the identity. -/
theorem comp_drop : trivAugmentation C ⋙ Augmented.drop = 𝟭 (SimplicialObject C) :=
  rfl

/-- The point of a trivially augmented simplicial object is the terminal object. -/
theorem point_obj (X : SimplicialObject C) :
    Augmented.point.obj ((trivAugmentation C).obj X) = ⊤_ C :=
  rfl

/-- The augmentation of a trivially augmented simplicial object is, in every degree, the unique
morphism to the terminal object. -/
theorem hom_app (X : SimplicialObject C) (n : SimplexCategoryᵒᵖ) :
    ((trivAugmentation C).obj X).hom.app n = terminal.from (X.obj n) :=
  rfl

/-- Morphisms from the simplicial object underlying an augmented one `A` to `X` correspond to
morphisms from `A` to the trivial augmentation of `X`. -/
noncomputable def homEquiv (A : Augmented C) (X : SimplicialObject C) :
    (Augmented.drop.obj A ⟶ X) ≃ (A ⟶ (trivAugmentation C).obj X) where
  toFun f :=
    { left := f
      right := terminal.from _
      w := by ext; exact terminal.hom_ext _ _ }
  invFun g := g.left
  left_inv _ := rfl
  right_inv _ := Augmented.hom_ext _ _ rfl (terminal.hom_ext _ _)

/-- The correspondence takes a morphism to the trivial augmentation to its underlying morphism of
simplicial objects. -/
theorem homEquiv_symm_apply (A : Augmented C) (X : SimplicialObject C)
    (g : A ⟶ (trivAugmentation C).obj X) : (homEquiv C A X).symm g = Augmented.drop.map g :=
  rfl

/-- The trivial augmentation is right adjoint to dropping the augmentation. -/
noncomputable def adjunction : Augmented.drop ⊣ trivAugmentation C :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv C
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ =>
        Augmented.hom_ext _ _ rfl (terminal.hom_ext _ _) }

/-- The bijections of the adjunction are the ones above. -/
theorem adjunction_homEquiv (A : Augmented C) (X : SimplicialObject C) :
    (adjunction C).homEquiv A X = homEquiv C A X :=
  congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv _) A) X

/-- The counit of the adjunction is the identity. -/
theorem adjunction_counit_app (X : SimplicialObject C) : (adjunction C).counit.app X = 𝟙 X :=
  rfl

/-- Every right adjoint of the functor dropping the augmentation is isomorphic to the trivial
augmentation. -/
theorem nonempty_iso_of_adjunction (G : SimplicialObject C ⥤ Augmented C)
    (adj : Augmented.drop ⊣ G) : Nonempty (G ≅ trivAugmentation C) :=
  ⟨adj.rightAdjointUniq (adjunction C)⟩

variable {C}

/-- An augmented simplicial object is isomorphic to the trivial augmentation of its underlying
simplicial object exactly when its point is a terminal object. -/
theorem nonempty_iso_obj_iff (A : Augmented C) :
    Nonempty (A ≅ (trivAugmentation C).obj (Augmented.drop.obj A)) ↔
      Nonempty (IsTerminal (Augmented.point.obj A)) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨IsTerminal.ofIso terminalIsTerminal (Augmented.point.mapIso e).symm⟩
  · rintro ⟨hT⟩
    exact ⟨Comma.isoMk (Iso.refl _) (hT.uniqueUpToIso terminalIsTerminal)
      (by ext; exact terminal.hom_ext _ _)⟩

/-- A presheaf `P` on the augmented simplex category is, as an augmented simplicial object, the
trivial augmentation of its restriction to the simplex category exactly when its value at the
initial object is terminal. -/
theorem nonempty_iso_presheaf_iff (P : AugmentedSimplexCategoryᵒᵖ ⥤ C) :
    Nonempty (AugmentedSimplexCategory.equivAugmentedSimplicialObject.functor.obj P ≅
        (trivAugmentation C).obj (AugmentedSimplexCategory.inclusion.op ⋙ P)) ↔
      Nonempty (IsTerminal (P.obj (op WithInitial.star))) :=
  nonempty_iso_obj_iff (AugmentedSimplexCategory.equivAugmentedSimplicialObject.functor.obj P)

variable (C)

/-- On presheaves, the restriction along the inclusion of the simplex category into the augmented
simplex category is left adjoint to the trivial augmentation. -/
noncomputable def presheafAdjunction :
    (Functor.whiskeringLeft _ _ C).obj AugmentedSimplexCategory.inclusion.op ⊣
      trivAugmentation C ⋙ AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse :=
  AugmentedSimplexCategory.equivAugmentedSimplicialObject.toAdjunction.comp (adjunction C)

/-- The presheaf on the augmented simplex category given by the trivial augmentation of `X` is a
right Kan extension of `X` along the inclusion of the simplex category. -/
theorem isRightKanExtension (X : SimplicialObject C) :
    ((trivAugmentation C ⋙ AugmentedSimplexCategory.equivAugmentedSimplicialObject.inverse).obj
      X).IsRightKanExtension ((presheafAdjunction C).counit.app X) :=
  ⟨⟨mkTerminalOfRightAdjoint _ (presheafAdjunction C) X⟩⟩

end General

section Sets

/-- For a simplicial set, the point of the trivial augmentation is a one-point set. -/
theorem card_point (X : SSet.{u}) :
    Nat.card (Augmented.point.obj ((trivAugmentation (Type u)).obj X)) = 1 :=
  Nat.card_unique (α := ⊤_ (Type u))

/-- The trivial augmentation of the discrete simplicial set on `Bool` still has two vertices. -/
theorem card_zero_simplices_const_bool :
    Nat.card ((Augmented.drop.obj ((trivAugmentation Type).obj
      ((SimplicialObject.const Type).obj Bool))).obj (op ⦋0⦌)) = 2 :=
  (Nat.card_eq_fintype_card (α := Bool)).trans Fintype.card_bool

/-- The augmentation of the trivial augmentation of the discrete simplicial set on `Bool` sends
both vertices to the same point. -/
theorem const_bool_hom_app :
    ((trivAugmentation Type).obj ((SimplicialObject.const Type).obj Bool)).hom.app (op ⦋0⦌) true =
      ((trivAugmentation Type).obj ((SimplicialObject.const Type).obj Bool)).hom.app (op ⦋0⦌)
        false :=
  Subsingleton.elim (α := ⊤_ Type) _ _

/-- The discrete simplicial set on `Bool`, augmented over `Bool` by the identity, is not a trivial
augmentation: its point has two elements. -/
theorem isEmpty_const_bool_iso (X : SSet.{0}) :
    IsEmpty (Augmented.const.obj Bool ≅ (trivAugmentation Type).obj X) := by
  refine ⟨fun e => ?_⟩
  have e' : Bool ≃ (⊤_ Type) := (Augmented.point.mapIso e).toEquiv
  exact absurd (e'.injective (Subsingleton.elim (e' true) (e' false))) (by decide)

end Sets

end CategoryTheory.SimplicialObject.trivAugmentation
