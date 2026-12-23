import Canon.InfinityCat.CommutativeAlgebraObject
import Canon.InfinityCat.LaxSymmetricMonoidalFunctor.Sanity
import Canon.Lemmas.InfinityCat.ConstantSections
import Canon.InfinityCat.Models.TypeFamiliesSections
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.InfinityCat.Models.TypeProductsMonoidal
import Canon.Lemmas.InfinityCat.TypeFamiliesMonoidal

/-!
# Tests of commutative algebra objects

* A commutative algebra object is a section, it sends the edges of the maps `ρ^i` to
  coCartesian edges, so that its value on `{*, 1, …, n}` is the family of `n` copies of its
  value on `{*, 1}`, and this value lies in the underlying infinity-category.
* Commutative algebra objects are the non-unital right-lax symmetric monoidal functors from the
  unit symmetric monoidal infinity-category, and the composite of a commutative algebra object
  with such a functor is a commutative algebra object.  The only commutative algebra object of
  the unit symmetric monoidal infinity-category is the identity.
* For a partial order with finite joins as tensor products, every element is a commutative
  algebra object, by the constant families; the edge that it assigns to the map from `{*}` to
  `{*, 1}`, its unit, is coCartesian only for the least element, so that these sections are
  not symmetric monoidal functors from the unit.
* For sets with the disjoint union, every set is a commutative algebra object, with the fold
  map as multiplication.  For sets with the cartesian product, a commutative monoid `A` is a
  commutative algebra object whose multiplication, the image of the edge that folds
  `{*, 1, 2}` onto `{*, 1}`, is the addition of `A`.
* A section need not be a commutative algebra object: the pointed finite sets themselves give
  a section of the families of sets that is not one.  A constant map is not one either.
-/

namespace InfinityCat

universe u w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory

namespace SymmetricMonoidalInfinityCategory

/-! ### Formal properties -/

section General

variable {C C₂ : SymmetricMonoidalInfinityCategory.{u}}

/-- A commutative algebra object is a section of the map to the nerve of pointed finite
sets. -/
theorem comp_proj_of_isCommutativeAlgebraObject {E : NFin.{u} ⟶ C.total}
    (hE : C.IsCommutativeAlgebraObject E) : E ≫ C.proj = 𝟙 NFin.{u} :=
  hE.1

/-- A commutative algebra object sends a simplex of the nerve of pointed finite sets to a
simplex over it. -/
theorem proj_app_of_isCommutativeAlgebraObject {E : NFin.{u} ⟶ C.total}
    (hE : C.IsCommutativeAlgebraObject E) {Δ : SimplexCategoryᵒᵖ} (x : NFin.{u}.obj Δ) :
    C.proj.app Δ (E.app Δ x) = x :=
  congrArg (fun φ : NFin.{u} ⟶ NFin.{u} => φ.app Δ x) hE.1

/-- A commutative algebra object sends the edges of the maps `ρ^i` to coCartesian edges: its
value on `{*, 1, …, n}` is the family of `n` copies of its value on `{*, 1}`. -/
theorem isCoCartesianEdge_app_rho_of_isCommutativeAlgebraObject {E : NFin.{u} ⟶ C.total}
    (hE : C.IsCommutativeAlgebraObject E) (n : ℕ) (i : Fin n) :
    IsCoCartesianEdge C.proj (E.app _ (NFin.rho.{u} n i).edge) :=
  hE.2 _ (FinPtd.isInert_rho n i)

/-- The value of a commutative algebra object on `{*, 1}`, the object of the algebra, lies in
the underlying infinity-category. -/
theorem app_pt_one_mem_underlying_of_isCommutativeAlgebraObject {E : NFin.{u} ⟶ C.total}
    (hE : C.IsCommutativeAlgebraObject E) :
    E.app _ (NFin.pt.{u} 1) ∈ (underlying C.proj).obj (op ⦋0⦌) := by
  change C.proj.app _ (E.app _ (NFin.pt.{u} 1)) ∈ (Subcomplex.ofSimplex (NFin.pt 1)).obj _
  rw [proj_app_of_isCommutativeAlgebraObject hE]
  exact Subcomplex.mem_ofSimplex_obj _

/-- Commutative algebra objects are the non-unital right-lax symmetric monoidal functors from
the unit symmetric monoidal infinity-category, the identity of the nerve of pointed finite
sets. -/
theorem isCommutativeAlgebraObject_iff_isNonUnitalRightLaxFunctor_unit
    (E : NFin.{u} ⟶ C.total) :
    C.IsCommutativeAlgebraObject E ↔
      SymmetricMonoidalInfinityCategorySanity.unit.{u}.IsNonUnitalRightLaxFunctor C E :=
  ⟨fun h => ⟨h.1, fun e _ hin => h.2 e hin⟩,
    fun h => ⟨h.1, fun e hin => h.2 e (isCoCartesianEdge_id e) hin⟩⟩

/-- The composite of a commutative algebra object with a non-unital right-lax symmetric
monoidal functor is a commutative algebra object. -/
theorem isCommutativeAlgebraObject_comp {E : NFin.{u} ⟶ C.total} {F : C.total ⟶ C₂.total}
    (hE : C.IsCommutativeAlgebraObject E) (hF : C.IsNonUnitalRightLaxFunctor C₂ F) :
    C₂.IsCommutativeAlgebraObject (E ≫ F) := by
  refine ⟨by rw [Category.assoc, hF.1, hE.1], fun e hin => hF.2 _ (hE.2 e hin) ?_⟩
  exact (proj_app_of_isCommutativeAlgebraObject hE e).symm ▸ hin

/-- The only commutative algebra object of the unit symmetric monoidal infinity-category is
the identity. -/
theorem isCommutativeAlgebraObject_unit_iff (E : NFin.{u} ⟶ NFin.{u}) :
    SymmetricMonoidalInfinityCategorySanity.unit.{u}.IsCommutativeAlgebraObject E ↔
      E = 𝟙 NFin.{u} :=
  ⟨fun h => (Category.comp_id E).symm.trans h.1, by
    rintro rfl
    exact ⟨Category.id_comp _, fun e _ => isCoCartesianEdge_id e⟩⟩

end General

/-! ### Partial orders with finite joins: every element -/

section Join

variable {L : Type w} [SemilatticeSup L] [OrderBot L]

/-- For a partial order with finite joins as tensor products, every element `x` is a
commutative algebra object, by the section of the constant families at `x`. -/
theorem isCommutativeAlgebraObject_constSection_join (x : L) :
    (of (JoinFam.proj L)).IsCommutativeAlgebraObject (nerveMap (JoinFam.constSection x)) := by
  refine ⟨JoinFam.nerveMap_constSection_comp_proj x, fun e hin => ?_⟩
  obtain ⟨m, n, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (congrArg (IsCoCartesianEdge (JoinFam.proj L))
    (nerveMap_app_mk₁ (JoinFam.constSection x) α)).mpr
      (JoinFam.isCoCartesianEdge_constSection_of_isInert x α hin)

/-- The unit of the commutative algebra object of an element `x`, its edge over the map from
`{*}` to `{*, 1}`, is coCartesian only if `x` is the least element, the unit object: a
commutative algebra object need not send all edges to coCartesian edges. -/
theorem eq_bot_of_isCoCartesianEdge_constSection_fold_zero (x : L)
    (h : IsCoCartesianEdge (JoinFam.proj L)
      ((nerveMap (JoinFam.constSection x)).app _ (NFin.fold.{w} 0).edge)) : x = ⊥ :=
  JoinFam.eq_bot_of_isCoCartesianEdge_constSection x _ (0 : Fin 1)
    ((congrArg (IsCoCartesianEdge (JoinFam.proj L))
      (nerveMap_app_mk₁ (JoinFam.constSection x) (FinPtd.fold.{w} 0))).mp h)

/-- The proposition `True` is a commutative algebra object for the disjunction as tensor
product. -/
theorem isCommutativeAlgebraObject_constSection_true :
    (of (JoinFam.proj Prop)).IsCommutativeAlgebraObject (nerveMap (JoinFam.constSection True)) :=
  isCommutativeAlgebraObject_constSection_join True

/-- The proposition `False`, the unit object, is a commutative algebra object for the
disjunction as tensor product. -/
theorem isCommutativeAlgebraObject_constSection_false :
    (of (JoinFam.proj Prop)).IsCommutativeAlgebraObject
      (nerveMap (JoinFam.constSection False)) :=
  isCommutativeAlgebraObject_constSection_join False

/-- The commutative algebra object of the proposition `True`, for the disjunction as tensor
product, is not a symmetric monoidal functor from the unit symmetric monoidal
infinity-category. -/
theorem isCommutativeAlgebraObject_and_not_isSymmetricMonoidalFunctor_constSection_true :
    (of (JoinFam.proj Prop)).IsCommutativeAlgebraObject (nerveMap (JoinFam.constSection True)) ∧
      ¬ SymmetricMonoidalInfinityCategorySanity.unit.{0}.IsSymmetricMonoidalFunctor
        (of (JoinFam.proj Prop)) (nerveMap (JoinFam.constSection True)) :=
  ⟨isCommutativeAlgebraObject_constSection_join True, fun h =>
    absurd (eq_bot_of_isCoCartesianEdge_constSection_fold_zero True
      (h.2 _ (isCoCartesianEdge_id _))) (by simp)⟩

/-- The constant map at the empty family of propositions is not a commutative algebra object:
it is not a section. -/
theorem not_isCommutativeAlgebraObject_const_emptyFam :
    ¬ (of (JoinFam.proj Prop)).IsCommutativeAlgebraObject
      (nerveMap ((Functor.const FinPtd.{0}).obj (JoinFam.emptyFam Prop))) := by
  rintro ⟨h, -⟩
  have h1 := congrArg (fun φ : NFin.{0} ⟶ NFin.{0} => φ.app (op ⦋0⦌) (NFin.pt 1)) h
  have h2 := congrArg (fun x : ComposableArrows FinPtd.{0} 0 => (x.obj 0).card) h1
  exact absurd h2 (by decide)

end Join

/-! ### Sets with the disjoint union and with the cartesian product -/

/-- For sets with the disjoint union as tensor product, every set `X` is a commutative algebra
object, by the section of the constant families at `X`. -/
theorem isCommutativeAlgebraObject_constSection_type (X : Type) :
    (of TypeFam.proj).IsCommutativeAlgebraObject (nerveMap (TypeFam.constSection X)) := by
  refine ⟨TypeFam.nerveMap_constSection_comp_proj X, fun e hin => ?_⟩
  obtain ⟨m, n, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (congrArg (IsCoCartesianEdge TypeFam.proj)
    (nerveMap_app_mk₁ (TypeFam.constSection X) α)).mpr
      (TypeFam.isCoCartesianEdge_constSection_of_isInert X α hin)

/-- The multiplication of the commutative algebra object of a nonempty set, its edge over the
map that folds `{*, 1, 2}` onto `{*, 1}`, is not coCartesian: it is the fold map from the
disjoint union of two copies of the set, which is not a bijection. -/
theorem not_isCoCartesianEdge_constSection_type_fold (X : Type) [Nonempty X] :
    ¬ IsCoCartesianEdge TypeFam.proj
      ((nerveMap (TypeFam.constSection X)).app _ (NFin.fold.{1} 2).edge) := fun h =>
  TypeFam.not_isCoCartesianEdge_constSection_fold X
    ((congrArg (IsCoCartesianEdge TypeFam.proj)
      (nerveMap_app_mk₁ (TypeFam.constSection X) (FinPtd.fold.{1} 2))).mp h)

/-- A commutative monoid `A` is a commutative algebra object of the sets with the cartesian
product as tensor product: the section sends `{*, 1, …, n}` to the family of `n` copies of the
finitely supported functions from a point to `A`, that is of `A`. -/
theorem isCommutativeAlgebraObject_free (A : Type) [AddCommMonoid A] :
    (of TypeProd.proj).IsCommutativeAlgebraObject
      (nerveMap (TypeFam.constSection PUnit ⋙ TypeProd.free A)) :=
  isCommutativeAlgebraObject_comp (C := of TypeFam.proj) (C₂ := of TypeProd.proj)
    (isCommutativeAlgebraObject_constSection_type PUnit)
    (isNonUnitalRightLaxFunctor_of_isSymmetricMonoidalFunctor
      (TypeProd.isSymMonFunctor_nerveMap_free A))

/-- The multiplication of the commutative algebra object of a commutative monoid `A`, the
image of the edge of the map that folds `{*, 1, 2}` onto `{*, 1}`, is the edge of the addition
of `A`, from the pair of two copies of `A` to `A`. -/
theorem nerveMap_free_app_fold (A : Type) [AddCommMonoid A] :
    (nerveMap (TypeFam.constSection PUnit ⋙ TypeProd.free A)).app _ (NFin.fold.{1} 2).edge =
      ComposableArrows.mk₁ (TypeProd.addHom A) :=
  (nerveMap_app_mk₁ (TypeFam.constSection PUnit ⋙ TypeProd.free A) (FinPtd.fold.{1} 2)).trans
    (congrArg ComposableArrows.mk₁ (TypeProd.free_map_constSection_fold A))

/-- The addition of a commutative monoid, as a morphism of families of sets for the cartesian
product, sends a pair to its sum. -/
theorem addHom_map (A : Type) [AddCommMonoid A] (x : Fin 2 → (PUnit →₀ A)) :
    (TypeProd.addHom A).map 0 (fun i _ => x i) = x 0 + x 1 :=
  rfl

/-! ### A section that is not a commutative algebra object -/

/-- The pointed finite sets themselves give a section of the families of sets, with the
disjoint union as tensor product, that is not a commutative algebra object: it does not send
the edge of `ρ^0` out of `{*, 1, 2}` to a coCartesian edge. -/
theorem not_isCommutativeAlgebraObject_optionSection :
    nerveMap TypeFam.optionSection ≫ TypeFam.proj = 𝟙 NFin.{1} ∧
      ¬ (of TypeFam.proj).IsCommutativeAlgebraObject (nerveMap TypeFam.optionSection) := by
  refine ⟨TypeFam.nerveMap_optionSection_comp_proj, fun h => ?_⟩
  have he := h.2 (ComposableArrows.mk₁ (FinPtd.rho.{1} 2 0)) (FinPtd.isInert_rho.{1} 2 0)
  exact TypeFam.not_isCoCartesianEdge_optionSection_rho
    ((congrArg (IsCoCartesianEdge TypeFam.proj)
      (nerveMap_app_mk₁ TypeFam.optionSection (FinPtd.rho.{1} 2 0))).mp he)

end SymmetricMonoidalInfinityCategory

end InfinityCat
