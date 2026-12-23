import Canon.HigherCat.Completion
import Canon.HigherCat.DwyerKan.Sanity
import Canon.Lemmas.HigherCat.ToConstGamma

/-!
# Tests of completion maps

* A completion map is a Dwyer–Kan equivalence from an n-fold Segal space to a complete one; with
  no direction it is a weak homotopy equivalence to a Kan complex.
* Examples: a complete n-fold Segal space is its own completion, by the identity map, and only
  a complete one is: so are the discrete `(∞, n)`-category on a set and the nerve of the order
  `0 < 1`. A functor induces a completion of nerves exactly when it is an equivalence onto a
  category whose only isomorphisms are identities: the category with two isomorphic objects is
  completed by the point. An equivalence from a category to a groupoid completes the nerve as a
  single space.
* Non-examples: the identity of the nerve of the category with two isomorphic objects is not a
  completion, its target being incomplete, and the collapse of the order `0 < 1` to a point is
  not one, although the point is complete: it is no Dwyer–Kan equivalence.
* Universality: a functor into a category whose only isomorphisms are identities factors
  through a completion functor in exactly one way; with no direction, a completion induces a
  bijection on homotopy classes of maps into every Kan complex. So completions of nerves and
  completions of spaces are unique.
* Completions are compatible with products and with isomorphisms of the source, and every
  object of a completion is equivalent to the image of an object.
-/

namespace HigherCat

universe v u

open CategoryTheory Simplicial Opposite NUpleSimplicialSpace MonoidalCategory
  CartesianMonoidalCategory

/-! ### The form of the definition -/

section Form

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n}

/-- A completion map is a map that exhibits its target as a completion of its source. -/
theorem isCompletionMap_iff_isCompletion (c : X ⟶ Y) : IsCompletionMap c ↔ IsCompletion c :=
  Iff.rfl

/-- A completion map is a Dwyer–Kan equivalence from an n-fold Segal space to a complete n-fold
Segal space. -/
theorem isCompletionMap_iff (c : X ⟶ Y) :
    IsCompletionMap c ↔ IsNFoldSegal X ∧ IsCompleteNFoldSegal Y ∧ IsDwyerKanEquivalence c :=
  Iff.rfl

end Form

/-- Without any direction, a completion map of a single space is a weak homotopy equivalence
into a Kan complex. -/
theorem isCompletionMap_zero_iff {X Y : NUpleSimplicialSpace.{u} 0} (c : X ⟶ Y) :
    IsCompletionMap c ↔
      SSet.KanComplex (Y.obj (op (zeroIndex 0))) ∧
        IsWeakEquivalence (c.app (op (zeroIndex 0))) :=
  isCompletion_zero_iff c

/-! ### Examples -/

/-- The identity map of an n-uple simplicial space is a completion map exactly when the space
is a complete n-fold Segal space: a complete n-fold Segal space is its own completion. -/
theorem isCompletionMap_id_iff {n : ℕ} (X : NUpleSimplicialSpace.{u} n) :
    IsCompletionMap (𝟙 X) ↔ IsCompleteNFoldSegal X :=
  isCompletion_id_iff X

/-- The discrete `(∞, n)`-category on a set, the constant diagram at the set regarded as a
discrete space, is its own completion: its completion map is the identity. -/
theorem isCompletionMap_id_const_discrete (n : ℕ) (S : Type u) :
    IsCompletionMap (𝟙 (NUpleSimplicialSpace.const n (discrete.obj S))) :=
  (isCompletion_id_iff _).2 (isCompleteNFoldSegal_const_of_kanComplex n (discrete.obj S))

/-- The nerve of a partially ordered set, such as the nerve of the order `0 < 1`, is its own
completion: its completion map is the identity. -/
theorem isCompletionMap_id_nerve_of_partialOrder (P : Type u) [PartialOrder P] :
    IsCompletionMap (𝟙 (discreteSpace.obj (nerve P))) :=
  (isCompletion_id_iff _).2 ((isCompleteNFoldSegal_ofSimplicial_iff (nerve P ⋙ discrete)).2
    (isCompleteSegalSpace_nerve_comp_discrete_of_partialOrder P))

/-- A functor induces a completion map between the nerves of its source and target, with
discrete levels, exactly when it is an equivalence of categories and every isomorphism of the
target is an identity arrow. -/
theorem isCompletionMap_nerveMap_iff {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) :
    IsCompletionMap (discreteSpace.map (nerveMap F)) ↔
      F.IsEquivalence ∧ ∀ (a b : D) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h :=
  isCompletion_nerveMap_iff F

/-- The nerve of the category with two objects and exactly one arrow between any two of them is
completed by the point: the functor to the one-point category induces a completion map. -/
theorem isCompletionMap_nerveMap_star_codiscrete_bool :
    IsCompletionMap (discreteSpace.map (nerveMap (Functor.star (Codiscrete Bool)))) :=
  isCompletion_nerveMap_codiscrete_bool.1

/-- An equivalence from a category to a groupoid induces a completion map between their nerves
regarded as single spaces. -/
theorem isCompletionMap_const_nerveMap {C G : Type u} [Category.{v} C] [Groupoid.{v} G]
    (F : C ⥤ G) [F.IsEquivalence] :
    IsCompletionMap ((Functor.const (Fin 0 → SimplexCategory)ᵒᵖ).map (nerveMap F)) :=
  isCompletion_const_nerveMap F

/-! ### Non-examples -/

/-- The target of a completion map is complete: the identity map of the nerve of the category
with two isomorphic objects, a Dwyer–Kan equivalence between Segal spaces, is not a completion
map. -/
theorem not_isCompletionMap_id_nerve_codiscrete_bool :
    ¬ IsCompletionMap (𝟙 (discreteSpace.obj (nerve (Codiscrete Bool)))) :=
  isCompletion_nerveMap_codiscrete_bool.2

/-- A completion map is a Dwyer–Kan equivalence: the collapse of the nerve of the order `0 < 1`
to the point, a map from a Segal space to a complete Segal space, is not a completion map. -/
theorem not_isCompletionMap_nerveMap_star_fin_two :
    ¬ IsCompletionMap (discreteSpace.map (nerveMap (Functor.star (Fin 2)))) :=
  fun h => isDwyerKanEquivalence_nerveMap_star_fin_two.2 h.2.2

/-! ### Universality and uniqueness -/

/-- Naturally isomorphic functors into a category whose only isomorphisms are identity arrows
are equal. -/
theorem eq_of_iso_of_forall_isIso_eq_eqToHom {A T : Type u} [Category.{v} A] [Category.{v} T]
    (hT : ∀ (a b : T) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) {G G' : A ⥤ T}
    (α : G ≅ G') : G = G' := by
  have ho : ∀ x, G.obj x = G'.obj x := fun x => (hT _ _ (α.hom.app x) inferInstance).1
  have hm : ∀ x, α.hom.app x = eqToHom (ho x) := fun x => by
    obtain ⟨_, h⟩ := hT _ _ (α.hom.app x) inferInstance
    exact h
  refine CategoryTheory.Functor.ext ho fun x y f => ?_
  have hn := α.hom.naturality f
  rw [hm x, hm y] at hn
  rw [← Category.assoc, ← hn, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The universal property of a completion, for nerves of categories: if a functor `F` induces
a completion map of the nerve of its source, every functor from that source into a category
whose only isomorphisms are identity arrows, a category with complete nerve, factors through
`F` in exactly one way. -/
theorem IsCompletionMap.existsUnique_comp_eq_of_nerveMap {C D E : Type u} [Category.{v} C]
    [Category.{v} D] [Category.{v} E] {F : C ⥤ D}
    (hF : IsCompletionMap (discreteSpace.map (nerveMap F)))
    (hE : ∀ (a b : E) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) (G : C ⥤ E) :
    ∃! H : D ⥤ E, F ⋙ H = G := by
  obtain ⟨hEq, -⟩ := (isCompletionMap_nerveMap_iff F).1 hF
  refine ⟨F.inv ⋙ G, ?_, fun H hH => ?_⟩
  · exact eq_of_iso_of_forall_isIso_eq_eqToHom hE
      ((Functor.associator F F.inv G).symm ≪≫
        Functor.isoWhiskerRight F.asEquivalence.unitIso.symm G ≪≫ G.leftUnitor)
  · subst hH
    exact eq_of_iso_of_forall_isIso_eq_eqToHom hE
      (H.leftUnitor.symm ≪≫ Functor.isoWhiskerRight F.asEquivalence.counitIso.symm H ≪≫
        Functor.associator F.inv F H)

/-- The universal property of a completion, without any direction: a completion map of a single
space induces a bijection between the homotopy classes of maps into every Kan complex. -/
theorem IsCompletionMap.bijective_precomp_of_zero {X Y : NUpleSimplicialSpace.{u} 0}
    {c : X ⟶ Y} (h : IsCompletionMap c) (W : SSet.{u}) [SSet.KanComplex W] :
    Function.Bijective (HomotopyClass.precomp (c.app (op (zeroIndex 0))) W) :=
  ((isCompletionMap_zero_iff c).1 h).2 W

/-- A completion of the nerve of a category by the nerve of a category is unique up to
isomorphism: two such completion maps differ by an isomorphism of their targets. -/
theorem IsCompletionMap.exists_iso_of_nerveMap {C D D' : Type u} [Category.{v} C]
    [Category.{v} D] [Category.{v} D'] {F : C ⥤ D} {F' : C ⥤ D'}
    (hF : IsCompletionMap (discreteSpace.map (nerveMap F)))
    (hF' : IsCompletionMap (discreteSpace.map (nerveMap F'))) :
    ∃ e : discreteSpace.obj (nerve D) ≅ discreteSpace.obj (nerve D'),
      discreteSpace.map (nerveMap F) ≫ e.hom = discreteSpace.map (nerveMap F') :=
  IsCompletion.exists_iso_of_nerveMap hF hF'

/-- Without any direction the completion of a space is unique up to weak homotopy equivalence:
between the targets of two completion maps of the same space there is a weak homotopy
equivalence that carries one map to the other up to homotopy. -/
theorem IsCompletionMap.exists_isWeakEquivalence_of_zero {X Y Y' : NUpleSimplicialSpace.{u} 0}
    {c : X ⟶ Y} {c' : X ⟶ Y'} (hc : IsCompletionMap c) (hc' : IsCompletionMap c') :
    ∃ g : Y.obj (op (zeroIndex 0)) ⟶ Y'.obj (op (zeroIndex 0)),
      HomotopyClass.mk (c.app (op (zeroIndex 0)) ≫ g) =
        HomotopyClass.mk (c'.app (op (zeroIndex 0))) ∧ IsWeakEquivalence g :=
  IsCompletion.exists_isWeakEquivalence_of_zero hc hc'

/-! ### First properties -/

section Properties

variable {n : ℕ}

/-- Every object of the completion is equivalent to the image of an object of the n-fold Segal
space that is completed. -/
theorem IsCompletionMap.exists_isEquivalentObj {X Y : NUpleSimplicialSpace.{u} (n + 1)}
    {c : X ⟶ Y} (h : IsCompletionMap c) (y : Y.Obj) :
    ∃ x : X.Obj, IsEquivalentObj Y (objMap c x) y :=
  IsCompletion.exists_isEquivalentObj h y

/-- The completion of a product is the product of the completions: the levelwise product of two
completion maps is a completion map. -/
theorem IsCompletionMap.tensorHom {X X' Y Y' : NUpleSimplicialSpace.{u} n} {c : X ⟶ Y}
    {c' : X' ⟶ Y'} (hc : IsCompletionMap c) (hc' : IsCompletionMap c') :
    IsCompletionMap (c ⊗ₘ c') :=
  IsCompletion.tensorHom hc hc'

/-- Isomorphic n-fold Segal spaces have the same completions: a completion map stays one when
an isomorphism from an n-fold Segal space is put before it. -/
theorem IsCompletionMap.isIso_comp {W X Y : NUpleSimplicialSpace.{u} n} (g : W ⟶ X) [IsIso g]
    (hW : IsNFoldSegal W) {c : X ⟶ Y} (h : IsCompletionMap c) : IsCompletionMap (g ≫ c) :=
  IsCompletion.isIso_comp g hW h

end Properties

end HigherCat
