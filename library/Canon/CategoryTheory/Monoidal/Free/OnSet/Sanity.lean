/-
Tests for free symmetric monoidal categories on a set, in the form with families of objects.
-/
import Canon.CategoryTheory.Monoidal.Free.OnSet
import Canon.CategoryTheory.Monoidal.Free.Presentation.Sanity
import Canon.Lemmas.CategoryTheory.Monoidal.FreeSymmetric.Universal
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for free symmetric monoidal categories on a set, through families of objects

* The form with families agrees with the form with functors out of the discrete category
  (`IsFreeSymmetricMonoidal`).
* The universal property unfolded: every family of objects is, up to isomorphism, the family of
  values of a symmetric monoidal functor, and a family of maps between two families of values is
  the family of components of exactly one monoidal transformation.
* In a free pair the objects of the family are pairwise non-isomorphic, none is isomorphic to the
  unit object, and the symmetry of each with itself is not the identity.
* Two free pairs on the same set are related by symmetric monoidal functors inverse to each other
  up to isomorphism.
* Examples: the formal tensor words in the elements of a set with the one-letter words, in
  particular the words in two signs and the words without letters; the category with one object
  and one morphism, on the empty set.
* Objects as lists: in every free pair each object is isomorphic to the tensor product of a
  list of members of the family, two lists give isomorphic products exactly when one is a
  rearrangement of the other, every morphism is invertible, and morphisms join only
  rearrangements; for the two signs, no morphism joins `+ -` to `+ +`.
* Non-examples: the unit object as a family with one member; one of the two letters of the words
  in two signs.
-/

namespace CategoryTheory.FreeSymmetricMonoidalOnSetSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal FreeSymmetricMonoidalCategory

section General

universe w₀ v₀ u₀ v' u'

variable {G₀ : Type w₀} {F : Type u₀} [Category.{v₀} F] [MonoidalCategory F] [SymmetricCategory F]
  {I : G₀ → F}

/-- Precomposition with a family is restriction along the functor from the discrete category,
followed by the passage from functors out of a discrete category to families. -/
theorem restrict_comp_inverse (C : Type u') [Category.{v'} C] [MonoidalCategory C]
    [SymmetricCategory C] (I : G₀ → F) :
    StrongBraidedFunctor.restrict (C := C) (Discrete.functor I) ⋙
      (piEquivalenceFunctorDiscrete G₀ C).inverse = StrongBraidedFunctor.restrictFamily I :=
  rfl

/-- **The two forms agree.** A family `I` of objects makes `F` a free symmetric monoidal
category on `G₀` exactly when the functor `Discrete.functor I` from the discrete category does,
in the sense of `IsFreeSymmetricMonoidal`. -/
theorem isFreeSymmetricMonoidalOnSet_iff_isFreeSymmetricMonoidal (I : G₀ → F) :
    IsFreeSymmetricMonoidalOnSet.{w₀, v₀, u₀, v', u'} I ↔
      IsFreeSymmetricMonoidal.{w₀, v₀, u₀, v', u'} G₀ F (Discrete.functor I) := by
  constructor
  · intro h
    refine ⟨fun C _ _ _ => ?_⟩
    have := h.isEquivalence_restrictFamily C
    rw [← restrict_comp_inverse C I] at this
    exact Functor.isEquivalence_of_comp_right _ (piEquivalenceFunctorDiscrete G₀ C).inverse
  · intro h
    refine ⟨fun C _ _ _ => ?_⟩
    have := h.universal C
    rw [← restrict_comp_inverse C I]
    infer_instance

/-! ### The universal property, unfolded -/

/-- Existence of lifts: over a free `(F, I)`, every family of objects of a symmetric monoidal
category `C` indexed by `G₀` is, up to isomorphism, the family of values at the objects `I g`
of a strong symmetric monoidal functor `F ⥤ C`. -/
theorem exists_strongBraidedFunctor_iso (h : IsFreeSymmetricMonoidalOnSet.{w₀, v₀, u₀, v', u'} I)
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C] (x : G₀ → C) :
    ∃ Φ : StrongBraidedFunctor F C, ∀ g, Nonempty (Φ.obj.obj (I g) ≅ x g) := by
  have := h.isEquivalence_restrictFamily C
  exact ⟨_, fun g => ⟨Pi.isoApp
    ((StrongBraidedFunctor.restrictFamily (C := C) I).objObjPreimageIso x) g⟩⟩

/-- Transformations: over a free `(F, I)`, between two strong symmetric monoidal functors
`F ⥤ C` every family of maps between the values at the objects `I g` is the family of components
of exactly one monoidal transformation. -/
theorem existsUnique_hom_app_eq (h : IsFreeSymmetricMonoidalOnSet.{w₀, v₀, u₀, v', u'} I)
    (C : Type u') [Category.{v'} C] [MonoidalCategory C] [SymmetricCategory C]
    (Φ Ψ : StrongBraidedFunctor F C) (a : ∀ g, Φ.obj.obj (I g) ⟶ Ψ.obj.obj (I g)) :
    ∃! θ : Φ ⟶ Ψ, ∀ g, θ.hom.hom.hom.app (I g) = a g := by
  have := h.isEquivalence_restrictFamily C
  let R := StrongBraidedFunctor.restrictFamily (C := C) I
  let α : R.obj Φ ⟶ R.obj Ψ := a
  refine ⟨R.preimage α, fun g => congrFun (R.map_preimage α) g, fun θ hθ => R.map_injective ?_⟩
  exact (funext hθ : R.map θ = α).trans (R.map_preimage α).symm

/-! ### Properties of a free pair -/

/-- The objects of a free family are pairwise non-isomorphic: the family of sets which is empty
at `g` and a point elsewhere is the family of values of a symmetric monoidal functor to sets. -/
theorem eq_of_iso (h : IsFreeSymmetricMonoidalOnSet.{w₀, v₀, u₀, 0, 1} I) {g g' : G₀}
    (e : I g ≅ I g') : g = g' := by
  by_contra hne
  obtain ⟨Φ, hΦ⟩ := exists_strongBraidedFunctor_iso h Type fun k => PLift (k ≠ g)
  obtain ⟨i⟩ := hΦ g
  obtain ⟨i'⟩ := hΦ g'
  let j : PLift (g' ≠ g) ≅ PLift (g ≠ g) := i'.symm ≪≫ (Φ.obj.toFunctor.mapIso e).symm ≪≫ i
  exact (j.hom ⟨fun hg => hne hg.symm⟩).down rfl

/-- No object of a free family is isomorphic to the unit object: a strong monoidal functor to
sets sends the unit to a one-point set, and the constant family of empty sets is a family of
values. -/
theorem not_nonempty_iso_tensorUnit (h : IsFreeSymmetricMonoidalOnSet.{w₀, v₀, u₀, 0, 1} I)
    (g : G₀) : ¬ Nonempty (I g ≅ 𝟙_ F) := by
  rintro ⟨e⟩
  obtain ⟨Φ, hΦ⟩ := exists_strongBraidedFunctor_iso h Type fun _ => PEmpty
  obtain ⟨i⟩ := hΦ g
  have := Φ.property.1
  let j : (PUnit : Type) ≅ PEmpty :=
    asIso (ε Φ.obj.toFunctor) ≪≫ (Φ.obj.toFunctor.mapIso e).symm ≪≫ i
  exact (j.hom PUnit.unit).elim

/-- The symmetry of an object of a free family with itself is not the identity: the exchange of
the two factors of `Bool × Bool` is not, and the constant family `Bool` is a family of values. -/
theorem braiding_hom_ne_id (h : IsFreeSymmetricMonoidalOnSet.{w₀, v₀, u₀, 0, 1} I) (g : G₀) :
    (β_ (I g) (I g)).hom ≠ 𝟙 (I g ⊗ I g) := by
  intro hβ
  obtain ⟨Φ, hΦ⟩ := exists_strongBraidedFunctor_iso h Type fun _ => Bool
  obtain ⟨i⟩ := hΦ g
  have := Φ.property.2 (I g) (I g)
  have hb := Functor.LaxBraided.braided (F := Φ.obj.toFunctor) (I g) (I g)
  rw [hβ, Functor.map_id, Category.comp_id] at hb
  have hβ' : (β_ (Φ.obj.obj (I g)) (Φ.obj.obj (I g))).hom = 𝟙 _ := by
    rw [← cancel_mono (μ Φ.obj.toFunctor (I g) (I g)), Category.id_comp]
    exact hb.symm
  have hnat := BraidedCategory.braiding_naturality i.inv i.inv
  rw [hβ', Category.comp_id] at hnat
  have hB : (β_ (Bool : Type) Bool).hom = 𝟙 _ := by
    rw [← cancel_mono (i.inv ⊗ₘ i.inv), Category.id_comp]
    exact hnat.symm
  have := congrArg (fun f : (Bool : Type) ⊗ Bool ⟶ Bool ⊗ Bool => (f (true, false)).1) hB
  exact Bool.noConfusion this

end General

/-! ### Uniqueness -/

section Uniqueness

universe w₀ v u

variable {G₀ : Type w₀} {F : Type u} [Category.{v} F] [MonoidalCategory F] [SymmetricCategory F]
  {I : G₀ → F} {F' : Type u} [Category.{v} F'] [MonoidalCategory F'] [SymmetricCategory F']
  {I' : G₀ → F'}

/-- **Uniqueness.** Two free pairs `(F, I)` and `(F', I')` on the same set are related by strong
symmetric monoidal functors in both directions, which carry each family to the other up to
isomorphism and whose two composites are isomorphic to the identity functors. -/
theorem exists_comparison (h : IsFreeSymmetricMonoidalOnSet.{w₀, v, u, v, u} I)
    (h' : IsFreeSymmetricMonoidalOnSet.{w₀, v, u, v, u} I') :
    ∃ (Ψ : StrongBraidedFunctor F F') (Ψ' : StrongBraidedFunctor F' F),
      (∀ g, Nonempty (Ψ.obj.obj (I g) ≅ I' g)) ∧ (∀ g, Nonempty (Ψ'.obj.obj (I' g) ≅ I g)) ∧
      Nonempty (Ψ.obj.toFunctor ⋙ Ψ'.obj.toFunctor ≅ 𝟭 F) ∧
      Nonempty (Ψ'.obj.toFunctor ⋙ Ψ.obj.toFunctor ≅ 𝟭 F') := by
  obtain ⟨Ψ, Ψ', ⟨e⟩, ⟨e'⟩, i, i'⟩ := FreeOnSetSanity.exists_comparison
    ((isFreeSymmetricMonoidalOnSet_iff_isFreeSymmetricMonoidal I).1 h)
    ((isFreeSymmetricMonoidalOnSet_iff_isFreeSymmetricMonoidal I').1 h')
  exact ⟨Ψ, Ψ', fun g => ⟨e.app ⟨g⟩⟩, fun g => ⟨e'.app ⟨g⟩⟩, i, i'⟩

/-- In particular the categories of two free pairs on the same set are equivalent, by an
equivalence that carries each `I g` to an object isomorphic to `I' g`. -/
theorem exists_equivalence (h : IsFreeSymmetricMonoidalOnSet.{w₀, v, u, v, u} I)
    (h' : IsFreeSymmetricMonoidalOnSet.{w₀, v, u, v, u} I') :
    ∃ E : F ≌ F', ∀ g, Nonempty (E.functor.obj (I g) ≅ I' g) := by
  obtain ⟨Ψ, Ψ', hΨ, -, ⟨i⟩, ⟨i'⟩⟩ := exists_comparison h h'
  exact ⟨CategoryTheory.Equivalence.mk Ψ.obj.toFunctor Ψ'.obj.toFunctor i.symm i', hΨ⟩

end Uniqueness

/-! ### Examples -/

section Examples

universe u v' u'

/-- **The term model is free.** For every set `G`, the symmetric monoidal category of formal
tensor words in the elements of `G`, with the family of its one-letter words, is a free symmetric
monoidal category on `G`. -/
theorem isFreeSymmetricMonoidalOnSet_of (G : Type u) :
    IsFreeSymmetricMonoidalOnSet.{u, u, u, v', u'}
      (of : G → FreeSymmetricMonoidalCategory G) :=
  (isFreeSymmetricMonoidalOnSet_iff_isFreeSymmetricMonoidal of).2
    ⟨fun C _ _ _ => isEquivalence_restrict_ι G C⟩

/-- The free symmetric monoidal category on the two signs: the words in `true` and `false`,
with the two one-letter words. -/
theorem isFreeSymmetricMonoidalOnSet_of_bool :
    IsFreeSymmetricMonoidalOnSet.{0, 0, 0, v', u'}
      (fun b : Bool => (of b : FreeSymmetricMonoidalCategory Bool)) :=
  isFreeSymmetricMonoidalOnSet_of Bool

/-- In the free symmetric monoidal category on the two signs, the two one-letter words are not
isomorphic. -/
theorem not_nonempty_iso_of_true_of_false :
    ¬ Nonempty ((of true : FreeSymmetricMonoidalCategory Bool) ≅ of false) := fun ⟨e⟩ =>
  Bool.noConfusion (eq_of_iso isFreeSymmetricMonoidalOnSet_of_bool e)

/-- In the free symmetric monoidal category on the two signs, exchanging the two letters of
the word `true ⊗ true` is not the identity. -/
theorem braiding_of_true_ne_id :
    (β_ (of true : FreeSymmetricMonoidalCategory Bool) (of true)).hom ≠ 𝟙 _ :=
  braiding_hom_ne_id isFreeSymmetricMonoidalOnSet_of_bool true

/-- The free symmetric monoidal category on the empty set: the family without members of the
category of words without letters. -/
theorem isFreeSymmetricMonoidalOnSet_of_pempty :
    IsFreeSymmetricMonoidalOnSet.{0, 0, 0, 0, 1}
      (of : PEmpty.{1} → FreeSymmetricMonoidalCategory PEmpty.{1}) :=
  isFreeSymmetricMonoidalOnSet_of PEmpty

/-- A model that is not made of formal words: the category with one object and one morphism is
a free symmetric monoidal category on the empty set, by the family without members. -/
theorem isFreeSymmetricMonoidalOnSet_d1 (I : PEmpty.{1} → FreeEndUnitExample.D1) :
    IsFreeSymmetricMonoidalOnSet.{0, 0, 0, v', u'} I := by
  obtain rfl : I = PEmpty.elim := funext fun x => x.elim
  exact (isFreeSymmetricMonoidalOnSet_iff_isFreeSymmetricMonoidal _).2
    FreeEndUnitExample.isFreeSymmetricMonoidal_d1

end Examples

/-! ### Objects as lists, morphisms as rearrangements

In the source's model of the free symmetric monoidal category on a set the objects are the lists
of elements of the set and the morphisms are the permutations that respect the entries.  The
tests below recover this from the universal property, for every free pair: each object is
isomorphic to the tensor product of a list of members of the family, two lists give isomorphic
products exactly when one is a rearrangement of the other, every morphism is invertible, and a
morphism between two such products exists only between rearrangements. -/

section ListTensor

universe w v₁ u₁ v₂ u₂

variable {G : Type w} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- The tensor product of the products of two lists of objects is isomorphic to the product of
the joined list. -/
theorem nonempty_foldr_tensor_append_iso (l l' : List C) :
    Nonempty (l.foldr (· ⊗ ·) (𝟙_ C) ⊗ l'.foldr (· ⊗ ·) (𝟙_ C) ≅
      (l ++ l').foldr (· ⊗ ·) (𝟙_ C)) := by
  induction l with
  | nil => exact ⟨λ_ _⟩
  | cons X l ih =>
    obtain ⟨e⟩ := ih
    exact ⟨α_ _ _ _ ≪≫ whiskerLeftIso X e⟩

/-- A strong monoidal functor carries the tensor product of a list of objects to the tensor
product of the list of their values, and of any objects isomorphic to these. -/
theorem nonempty_map_foldr_tensor_iso {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    (Φ : C ⥤ D) [Φ.LaxMonoidal] [IsIso (ε Φ)] [∀ X Y, IsIso (μ Φ X Y)] (x : G → C) (y : G → D)
    (hxy : ∀ g, Nonempty (Φ.obj (x g) ≅ y g)) (l : List G) :
    Nonempty (Φ.obj ((l.map x).foldr (· ⊗ ·) (𝟙_ C)) ≅ (l.map y).foldr (· ⊗ ·) (𝟙_ D)) := by
  induction l with
  | nil => exact ⟨(asIso (ε Φ)).symm⟩
  | cons g l ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨a⟩ := hxy g
    exact ⟨(asIso (μ Φ (x g) ((l.map x).foldr (· ⊗ ·) (𝟙_ C)))).symm ≪≫ (a ⊗ᵢ e)⟩

/-- In a braided monoidal category the tensor products of a list of objects and of a
rearrangement of it are isomorphic. -/
theorem nonempty_foldr_tensor_iso_of_perm [BraidedCategory C] (x : G → C) {l l' : List G}
    (h : l.Perm l') :
    Nonempty ((l.map x).foldr (· ⊗ ·) (𝟙_ C) ≅ (l'.map x).foldr (· ⊗ ·) (𝟙_ C)) := by
  induction h with
  | nil => exact ⟨Iso.refl _⟩
  | cons g _ ih =>
    obtain ⟨e⟩ := ih
    exact ⟨whiskerLeftIso (x g) e⟩
  | swap g g' l =>
    exact ⟨(α_ _ _ _).symm ≪≫ whiskerRightIso (β_ (x g') (x g)) _ ≪≫ α_ _ _ _⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁⟩ := ih₁
    obtain ⟨e₂⟩ := ih₂
    exact ⟨e₁ ≪≫ e₂⟩

end ListTensor

section Words

universe u

variable {G : Type u}

/-- Every object of the category of formal tensor words is isomorphic to the tensor product of
a list of one-letter words. -/
theorem exists_iso_foldr_tensor_of (X : FreeSymmetricMonoidalCategory G) :
    ∃ l : List G, Nonempty (X ≅ (l.map of).foldr (· ⊗ ·) (𝟙_ _)) := by
  induction X with
  | of x => exact ⟨[x], ⟨(ρ_ _).symm⟩⟩
  | unit => exact ⟨[], ⟨Iso.refl _⟩⟩
  | tensor X Y hX hY =>
    obtain ⟨l, ⟨e⟩⟩ := hX
    obtain ⟨l', ⟨e'⟩⟩ := hY
    obtain ⟨a⟩ := nonempty_foldr_tensor_append_iso (l.map of) (l'.map of)
    exact ⟨l ++ l', ⟨(e ⊗ᵢ e') ≪≫ a ≪≫ eqToIso (by rw [List.map_append])⟩⟩

/-- Every morphism of the category of formal tensor words is invertible. -/
theorem isIso_hom {X Y : FreeSymmetricMonoidalCategory G} (f : X ⟶ Y) : IsIso f := by
  induction f using Hom.inductionOn with
  | id X => infer_instance
  | α_hom X Y Z => infer_instance
  | α_inv X Y Z => infer_instance
  | l_hom X => infer_instance
  | l_inv X => infer_instance
  | ρ_hom X => infer_instance
  | ρ_inv X => infer_instance
  | β X Y => infer_instance
  | comp f g hf hg => infer_instance
  | whiskerLeft X f hf => infer_instance
  | whiskerRight f Z hf => infer_instance

end Words

section FreeLists

universe w₀ v₀ u₀ u

/-- **Objects are lists, up to rearrangement.** In a free pair the tensor products of two lists
of members of the family are isomorphic exactly when one list is a rearrangement of the
other. -/
theorem nonempty_iso_foldr_tensor_iff {G₀ : Type w₀} {F : Type u₀} [Category.{v₀} F]
    [MonoidalCategory F] [SymmetricCategory F] {I : G₀ → F}
    (h : IsFreeSymmetricMonoidalOnSet.{w₀, v₀, u₀, w₀, w₀} I) (l l' : List G₀) :
    Nonempty ((l.map I).foldr (· ⊗ ·) (𝟙_ F) ≅ (l'.map I).foldr (· ⊗ ·) (𝟙_ F)) ↔
      l.Perm l' := by
  refine ⟨?_, nonempty_foldr_tensor_iso_of_perm I⟩
  rintro ⟨e⟩
  let : SymmetricCategory (Discrete (Multiplicative (Multiset G₀))) :=
    { symmetry := fun _ _ => Subsingleton.elim _ _ }
  obtain ⟨Φ, hΦ⟩ := exists_strongBraidedFunctor_iso h (Discrete (Multiplicative (Multiset G₀)))
    fun g => ⟨Multiplicative.ofAdd {g}⟩
  have := Φ.property.1
  have := Φ.property.2
  have hl : ∀ l : List G₀, (l.map fun g => (⟨Multiplicative.ofAdd {g}⟩ :
      Discrete (Multiplicative (Multiset G₀)))).foldr (· ⊗ ·) (𝟙_ _) =
        ⟨Multiplicative.ofAdd (l : Multiset G₀)⟩ := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons, List.foldr_cons, ih]
      rfl
  have key : ∀ l : List G₀, Nonempty (Φ.obj.obj ((l.map I).foldr (· ⊗ ·) (𝟙_ F)) ≅
      ⟨Multiplicative.ofAdd (l : Multiset G₀)⟩) := fun l => by
    obtain ⟨a⟩ := nonempty_map_foldr_tensor_iso Φ.obj.toFunctor I _ hΦ l
    exact ⟨a ≪≫ eqToIso (hl l)⟩
  obtain ⟨a⟩ := key l
  obtain ⟨a'⟩ := key l'
  exact Quotient.exact (Discrete.eq_of_hom (a.symm ≪≫ Φ.obj.toFunctor.mapIso e ≪≫ a').hom)

variable {G₀ : Type u} {F : Type u} [Category.{u} F] [MonoidalCategory F] [SymmetricCategory F]
  {I : G₀ → F}

/-- **Objects are lists.** In a free pair every object is isomorphic to the tensor product of a
list of members of the family. -/
theorem exists_iso_foldr_tensor (h : IsFreeSymmetricMonoidalOnSet.{u, u, u, u, u} I) (X : F) :
    ∃ l : List G₀, Nonempty (X ≅ (l.map I).foldr (· ⊗ ·) (𝟙_ F)) := by
  obtain ⟨Ψ, Ψ', -, hΨ', ⟨i⟩, -⟩ := exists_comparison h (isFreeSymmetricMonoidalOnSet_of G₀)
  have := Ψ'.property.1
  have := Ψ'.property.2
  obtain ⟨l, ⟨e⟩⟩ := exists_iso_foldr_tensor_of (Ψ.obj.obj X)
  obtain ⟨a⟩ := nonempty_map_foldr_tensor_iso Ψ'.obj.toFunctor of I hΨ' l
  exact ⟨l, ⟨(i.app X).symm ≪≫ Ψ'.obj.toFunctor.mapIso e ≪≫ a⟩⟩

/-- **Morphisms are invertible.** In a free pair every morphism is an isomorphism. -/
theorem isIso_of_isFreeSymmetricMonoidalOnSet (h : IsFreeSymmetricMonoidalOnSet.{u, u, u, u, u} I)
    {X Y : F} (f : X ⟶ Y) : IsIso f := by
  obtain ⟨Ψ, Ψ', -, -, ⟨i⟩, -⟩ := exists_comparison h (isFreeSymmetricMonoidalOnSet_of G₀)
  have := isIso_hom (Ψ.obj.toFunctor.map f)
  have : IsIso ((Ψ.obj.toFunctor ⋙ Ψ'.obj.toFunctor).map f) := by
    rw [Functor.comp_map]
    infer_instance
  exact (NatIso.isIso_map_iff i f).1 this

/-- In a free pair a morphism between the tensor products of two lists of members of the family
exists only when one list is a rearrangement of the other. -/
theorem perm_of_hom_foldr_tensor (h : IsFreeSymmetricMonoidalOnSet.{u, u, u, u, u} I)
    {l l' : List G₀}
    (f : (l.map I).foldr (· ⊗ ·) (𝟙_ F) ⟶ (l'.map I).foldr (· ⊗ ·) (𝟙_ F)) : l.Perm l' :=
  have := isIso_of_isFreeSymmetricMonoidalOnSet h f
  (nonempty_iso_foldr_tensor_iff h l l').1 ⟨asIso f⟩

/-- Two signs: in a free symmetric monoidal category on the two signs there is no morphism from
the product `+ -` to the product `+ +`. -/
theorem isEmpty_hom_true_false_true_true {F : Type} [Category.{0} F] [MonoidalCategory F]
    [SymmetricCategory F] {I : Bool → F} (h : IsFreeSymmetricMonoidalOnSet.{0, 0, 0, 0, 0} I) :
    IsEmpty (I true ⊗ I false ⟶ I true ⊗ I true) :=
  ⟨fun f => absurd (perm_of_hom_foldr_tensor h (l := [true, false]) (l' := [true, true])
    (I true ◁ (ρ_ (I false)).hom ≫ f ≫ I true ◁ (ρ_ (I true)).inv)) (by decide)⟩

end FreeLists

/-! ### Non-examples -/

section NonExamples

universe v₀ u₀

/-- The family whose only member is the unit object is never free, in any symmetric monoidal
category. -/
theorem not_isFreeSymmetricMonoidalOnSet_tensorUnit (F : Type u₀) [Category.{v₀} F]
    [MonoidalCategory F] [SymmetricCategory F] :
    ¬ IsFreeSymmetricMonoidalOnSet.{0, v₀, u₀, 0, 1} (fun _ : Unit => 𝟙_ F) := fun h =>
  not_nonempty_iso_tensorUnit h () ⟨Iso.refl _⟩

/-- The category of words without letters is not free on a one-point set through its unit
object: it is free on the empty set. -/
theorem not_isFreeSymmetricMonoidalOnSet_tensorUnit_pempty :
    ¬ IsFreeSymmetricMonoidalOnSet.{0, 0, 0, 0, 1}
      (fun _ : Unit => 𝟙_ (FreeSymmetricMonoidalCategory PEmpty.{1})) :=
  not_isFreeSymmetricMonoidalOnSet_tensorUnit _

/-- A free symmetric monoidal category is not free on a part of its generators: the category
of words in the two signs is not free on the one-point set through the letter `true`.  The
two monoidal transformations of the functor to sets with both letters sent to `Bool`, the
identity and the one exchanging the two elements at the letter `false`, have the same component
at the letter `true`. -/
theorem not_isFreeSymmetricMonoidalOnSet_of_true :
    ¬ IsFreeSymmetricMonoidalOnSet.{0, 0, 0, 0, 1}
      (fun _ : Unit => (of true : FreeSymmetricMonoidalCategory Bool)) := by
  intro h
  let Φ : StrongBraidedFunctor (FreeSymmetricMonoidalCategory Bool) Type :=
    projectStrong fun _ => (Bool : Type)
  let θ : Φ ⟶ Φ := extendHom Φ Φ fun b => if b then 𝟙 _ else TypeCat.ofHom not
  obtain ⟨τ, -, hτ⟩ := existsUnique_hom_app_eq h Type Φ Φ fun _ => 𝟙 _
  have h₁ : θ = τ := hτ θ fun _ => rfl
  have h₂ : 𝟙 Φ = τ := hτ (𝟙 Φ) fun _ => rfl
  have h₃ : θ = 𝟙 Φ := h₁.trans h₂.symm
  have h₄ := congrArg (fun φ : Φ ⟶ Φ => φ.hom.hom.hom.app (of false)) h₃
  have h₅ := congrArg (fun f : (Bool : Type) ⟶ Bool => f true) h₄
  exact Bool.noConfusion h₅

end NonExamples

end CategoryTheory.FreeSymmetricMonoidalOnSetSanity
