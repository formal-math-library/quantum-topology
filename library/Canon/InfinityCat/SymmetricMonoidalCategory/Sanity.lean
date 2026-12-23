import Canon.InfinityCat.SymmetricMonoidalCategory
import Canon.InfinityCat.SymmetricMonoidal.Sanity

/-!
# Tests for the type of symmetric monoidal infinity-categories

* A map to the nerve of pointed finite sets underlies a symmetric monoidal infinity-category
  exactly when it satisfies `IsSymmetricMonoidal`, and then the symmetric monoidal
  infinity-category is determined by the map.
* Examples: the unit (the identity of the nerve of pointed finite sets), a commutative monoid
  (its elements are the simplices of the underlying infinity-category in every dimension, and
  its multiplication is the tensor product), the truth values with disjunction, and a thick
  point, whose Segal maps are equivalences and not isomorphisms.
* Maps that underlie no symmetric monoidal infinity-category: a map with empty source, the
  inclusion of the vertex `{*}`, and the coCartesian fibration of the constant functor at a set
  with two elements, which fails the Segal condition.
* Properties: the projection is a coCartesian fibration and an inner fibration, the Segal
  condition holds, every fibre has an object, and the underlying infinity-category is a
  quasicategory.
-/

namespace InfinityCat

namespace SymmetricMonoidalInfinityCategorySanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

/-! ### The link with the condition on a map -/

/-- A map `p` from a simplicial set `C` to the nerve of pointed finite sets is the projection
of a symmetric monoidal infinity-category with total space `C` exactly when `p` is a coCartesian
fibration satisfying the Segal condition. -/
theorem exists_total_proj_eq_iff {C : SSet.{u}} (p : C ⟶ NFin.{u}) :
    (∃ S : SymmetricMonoidalInfinityCategory.{u},
      (⟨S.total, S.proj⟩ : Σ X : SSet.{u}, X ⟶ NFin.{u}) = ⟨C, p⟩) ↔ IsSymmetricMonoidal p := by
  refine ⟨?_, fun h => ⟨⟨C, p, h⟩, rfl⟩⟩
  rintro ⟨⟨X, q, hq⟩, h⟩
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  exact hq

/-- A symmetric monoidal infinity-category is determined by its total space and its
projection: the condition carries no further datum. -/
theorem ext_of_total_proj_eq (S T : SymmetricMonoidalInfinityCategory.{u})
    (h : (⟨S.total, S.proj⟩ : Σ X : SSet.{u}, X ⟶ NFin.{u}) = ⟨T.total, T.proj⟩) : S = T := by
  obtain ⟨X, p, hp⟩ := S
  obtain ⟨Y, q, hq⟩ := T
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  obtain rfl := eq_of_heq h
  rfl

/-! ### Examples -/

/-- The unit symmetric monoidal infinity-category: the identity of the nerve of pointed finite
sets, whose underlying infinity-category is a point. -/
def unit : SymmetricMonoidalInfinityCategory.{u} where
  total := NFin.{u}
  proj := 𝟙 _
  isSymmetricMonoidal := SymmetricMonoidalSanity.isSymmetricMonoidal_id

/-- The underlying infinity-category of the unit is the point `{*, 1}`. -/
theorem underlying_unit :
    underlying unit.{u}.proj = Subcomplex.ofSimplex (NFin.pt 1) :=
  rfl

/-- The symmetric monoidal infinity-category of a commutative monoid `M`: the nerve of the
category of elements of the functor `{*, 1, …, n} ↦ M^n`, over the nerve of pointed finite
sets. -/
def ofCommMonoid (M : Type u) [CommMonoid M] : SymmetricMonoidalInfinityCategory.{u} where
  total := nerve (SymmetricMonoidalSanity.monoidFunctor M).Elements
  proj := nerveMap (CategoryOfElements.π (SymmetricMonoidalSanity.monoidFunctor M))
  isSymmetricMonoidal := SymmetricMonoidalSanity.isSymmetricMonoidal_monoid M

/-- The simplices of the underlying infinity-category of the symmetric monoidal
infinity-category of a commutative monoid `M`, in every dimension, are the elements of `M`. -/
def underlyingOfCommMonoidEquiv (M : Type u) [CommMonoid M] (Δ : SimplexCategoryᵒᵖ) :
    ((underlying (ofCommMonoid M).proj : SSet.{u}).obj Δ) ≃ M :=
  SymmetricMonoidalSanity.underlyingMonoidEquiv M Δ

/-- The tensor product of the symmetric monoidal infinity-category of a commutative monoid is
the multiplication: the map induced by the multiplication of `M` is a functor associated to
the edge of the map that sends the points `1` and `2` of `{*, 1, 2}` to `1`, and it sends the
simplex attached to a pair `x` to the simplex attached to the product `x 0 * x 1`. -/
theorem tensor_ofCommMonoid (M : Type u) [CommMonoid M] :
    IsAssociatedFunctor (ofCommMonoid M).proj (NFin.fold 2)
        (fibreElementsMap (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.fold 2)) ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : Fin 2 → M),
        underlyingOfCommMonoidEquiv M Δ
          ((fibreElementsMap (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.fold 2)).app Δ
            ((fibreElementsEquiv (SymmetricMonoidalSanity.monoidFunctor M) (FinPtd.of 2) Δ).symm
              x)) = x 0 * x 1 :=
  ⟨SymmetricMonoidalSanity.isAssociatedFunctor_fold_monoid M,
    SymmetricMonoidalSanity.underlyingMonoidEquiv_fold M⟩

/-- The symmetric monoidal infinity-category of truth values, ordered by implication, with
disjunction as tensor product. -/
def truthValues : SymmetricMonoidalInfinityCategory.{u} where
  total := _
  proj := PropFam.proj.{u}
  isSymmetricMonoidal := SymmetricMonoidalSanity.isSymmetricMonoidal_truthValues

/-- The objects of the underlying infinity-category of the truth values are the propositions,
and the tensor product of two of them is their disjunction. -/
theorem truthValues_val :
    Function.Bijective
        (PropFam.val.{u} : (underlying truthValues.{u}.proj : SSet.{u}) _⦋0⦌ → Prop) ∧
      ∀ p : Fin 2 → Prop,
        PropFam.val ((PropFam.pushMap.{u} (m := 2) (k := 1) (FinPtd.fold.{u} 2)).app _
          (SymmetricMonoidalSanity.familyVertex p)) ↔ p 0 ∨ p 1 :=
  ⟨SymmetricMonoidalSanity.bijective_val, SymmetricMonoidalSanity.val_pushMap_fold⟩

/-- A thick point: the product of the nerve of pointed finite sets with the nerve of the
category with objects the elements of a nonempty type `A` and exactly one morphism between any
two objects. -/
def thickPoint (A : Type u) [Nonempty A] : SymmetricMonoidalInfinityCategory.{u} where
  total := NFin.{u} ⊗ nerve (Codiscrete A)
  proj := fst NFin.{u} (nerve (Codiscrete A))
  isSymmetricMonoidal := SymmetricMonoidalSanity.isSymmetricMonoidal_fst_nerve_codiscrete A

/-- The Segal maps are equivalences and need not be isomorphisms: for a thick point on a type
with two elements, the Segal map over `{*}` is an equivalence and not an isomorphism. -/
theorem isEquivalence_segal_zero_thickPoint_and_not_isIso (A : Type u) [Nontrivial A]
    (F : Fin 0 → ((fibre (thickPoint A).proj (NFin.pt 0) : SSet.{u}) ⟶
      fibre (thickPoint A).proj (NFin.pt 1))) :
    IsEquivalence (Pi.lift F) ∧ ¬ IsIso (Pi.lift F) :=
  SymmetricMonoidalSanity.isEquivalence_segal_zero_and_not_isIso A F

/-! ### Maps that underlie no symmetric monoidal infinity-category -/

/-- Every fibre of a symmetric monoidal infinity-category has an object; in particular the
total space is not empty, and over `{*, 1}` the underlying infinity-category has an object, a
unit. -/
theorem exists_vertex_over_pt (S : SymmetricMonoidalInfinityCategory.{u}) (n : ℕ) :
    ∃ x : S.total _⦋0⦌, S.proj.app _ x = NFin.pt n :=
  have := S.isSymmetricMonoidal
  SymmetricMonoidalSanity.exists_vertex_over_pt S.proj n

/-- The inclusion of the vertex `{*}` of the nerve of pointed finite sets is the projection of
no symmetric monoidal infinity-category: the edge from `{*}` to `{*, 1}` has no lift. -/
theorem total_proj_ne_ofSimplex_pt_zero (S : SymmetricMonoidalInfinityCategory.{u}) :
    (⟨S.total, S.proj⟩ : Σ X : SSet.{u}, X ⟶ NFin.{u}) ≠
      ⟨(Subcomplex.ofSimplex (NFin.pt.{u} 0) : SSet.{u}),
        (Subcomplex.ofSimplex (NFin.pt.{u} 0)).ι⟩ := fun h =>
  SymmetricMonoidalSanity.not_isSymmetricMonoidal_ofSimplex_pt_zero
    ((exists_total_proj_eq_iff _).1 ⟨S, h⟩)

/-- The nerve of the category of elements of the constant functor at a set with two elements,
a coCartesian fibration over the nerve of pointed finite sets, is the projection of no
symmetric monoidal infinity-category: its fibre over `{*}` has two objects and is a set, so it
is not equivalent to a point. -/
theorem total_proj_ne_nerveMap_π_const (S : SymmetricMonoidalInfinityCategory.{u}) :
    (⟨S.total, S.proj⟩ : Σ X : SSet.{u}, X ⟶ NFin.{u}) ≠
      ⟨nerve ((Functor.const FinPtd.{u}).obj (ULift.{u} Bool)).Elements,
        nerveMap (CategoryOfElements.π ((Functor.const FinPtd.{u}).obj (ULift.{u} Bool)))⟩ :=
  fun h =>
  SymmetricMonoidalSanity.isCoCartesianFibration_and_not_isSymmetricMonoidal_const.2
    ((exists_total_proj_eq_iff _).1 ⟨S, h⟩)

/-! ### Properties -/

section Properties

variable (S : SymmetricMonoidalInfinityCategory.{u})

/-- The projection of a symmetric monoidal infinity-category is a coCartesian fibration. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration S.proj :=
  S.isSymmetricMonoidal.isCoCartesianFibration

/-- The projection of a symmetric monoidal infinity-category is an inner fibration, so that
the total space is a quasicategory over the nerve of a category. -/
theorem innerFibration_proj : InnerFibration S.proj :=
  have := S.isSymmetricMonoidal
  SymmetricMonoidalSanity.innerFibration S.proj

/-- The Segal condition: for every `n` the maps `ρ^i` have associated functors from the fibre
over `{*, 1, …, n}` to the fibre over `{*, 1}` that together form an equivalence to the
`n`-fold product. -/
theorem segal (n : ℕ) :
    ∃ F : Fin n → ((fibre S.proj (NFin.pt n) : SSet.{u}) ⟶ fibre S.proj (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor S.proj (NFin.rho n i) (F i)) ∧ IsEquivalence (Pi.lift F) :=
  S.isSymmetricMonoidal.segal n

/-- The underlying infinity-category of a symmetric monoidal infinity-category, its fibre over
`{*, 1}`, is a quasicategory. -/
theorem quasicategory_underlying : Quasicategory (underlying S.proj : SSet.{u}) :=
  have := S.isSymmetricMonoidal
  SymmetricMonoidalSanity.quasicategory_underlying S.proj

end Properties

end SymmetricMonoidalInfinityCategorySanity

end InfinityCat
