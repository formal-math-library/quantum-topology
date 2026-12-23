import Canon.InfinityCat.SymmetricMonoidalFunctor
import Canon.InfinityCat.SymmetricMonoidalCategory.Sanity
import Canon.Lemmas.InfinityCat.JoinFamiliesMonotone
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOf

/-!
# Tests of symmetric monoidal functors

* The condition is that of `IsSymMonFunctor` on the two projections; identities and composites
  are symmetric monoidal functors, which commute with the projections, preserve the underlying
  infinity-categories and are the vertices of the simplicial set of symmetric monoidal
  functors.
* For partial orders with finite joins as tensor products, the functor of a monotone map is
  symmetric monoidal exactly when the map preserves the least element, the unit, and the joins
  of two elements, the tensor products: this is the notion for monoidal posets.  The constant
  map `0` of the natural numbers with the maximum is symmetric monoidal; the constant map `1`
  preserves the tensor products and not the unit, and the conjunction of two propositions
  preserves the unit and not the tensor products, so neither is symmetric monoidal although
  both commute with the projections.
* A homomorphism of commutative monoids gives a symmetric monoidal functor; on the truth
  values the constant functor at the false proposition is symmetric monoidal and the constant
  functor at the true proposition is not; the unit symmetric monoidal infinity-category has
  the identity as its only symmetric monoidal functor to itself.
-/

namespace InfinityCat

namespace SymmetricMonoidalInfinityCategory

universe u w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory

/-! ### The condition and its formal properties -/

section General

variable {C₁ C₂ C₃ : SymmetricMonoidalInfinityCategory.{u}}

/-- For the symmetric monoidal infinity-categories of two maps to the nerve of pointed finite
sets, the symmetric monoidal functors are those of `IsSymMonFunctor`. -/
theorem isSymmetricMonoidalFunctor_of_iff {C D : SSet.{u}} (p : C ⟶ NFin.{u})
    (q : D ⟶ NFin.{u}) [IsSymmetricMonoidal p] [IsSymmetricMonoidal q] (F : C ⟶ D) :
    (of p).IsSymmetricMonoidalFunctor (of q) F ↔ IsSymMonFunctor p q F :=
  Iff.rfl

/-- The identity is a symmetric monoidal functor. -/
theorem isSymmetricMonoidalFunctor_id (C : SymmetricMonoidalInfinityCategory.{u}) :
    C.IsSymmetricMonoidalFunctor C (𝟙 C.total) :=
  SymmetricMonoidalSanity.isSymMonFunctor_id C.proj

/-- The composite of two symmetric monoidal functors is a symmetric monoidal functor. -/
theorem isSymmetricMonoidalFunctor_comp {F : C₁.total ⟶ C₂.total} {G : C₂.total ⟶ C₃.total}
    (hF : C₁.IsSymmetricMonoidalFunctor C₂ F) (hG : C₂.IsSymmetricMonoidalFunctor C₃ G) :
    C₁.IsSymmetricMonoidalFunctor C₃ (F ≫ G) :=
  SymmetricMonoidalSanity.isSymMonFunctor_comp hF hG

/-- A symmetric monoidal functor commutes with the maps to the nerve of pointed finite
sets. -/
theorem comp_proj_of_isSymmetricMonoidalFunctor {F : C₁.total ⟶ C₂.total}
    (hF : C₁.IsSymmetricMonoidalFunctor C₂ F) : F ≫ C₂.proj = C₁.proj :=
  hF.1

/-- A symmetric monoidal functor sends coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_app_of_isSymmetricMonoidalFunctor {F : C₁.total ⟶ C₂.total}
    (hF : C₁.IsSymmetricMonoidalFunctor C₂ F) {e : C₁.total _⦋1⦌}
    (he : IsCoCartesianEdge C₁.proj e) : IsCoCartesianEdge C₂.proj (F.app _ e) :=
  hF.2 e he

/-- A symmetric monoidal functor sends the underlying infinity-category of its source into the
underlying infinity-category of its target. -/
theorem app_mem_underlying_of_isSymmetricMonoidalFunctor {F : C₁.total ⟶ C₂.total}
    (hF : C₁.IsSymmetricMonoidalFunctor C₂ F) {Δ : SimplexCategoryᵒᵖ} {x : C₁.total.obj Δ}
    (hx : x ∈ (underlying C₁.proj).obj Δ) : F.app Δ x ∈ (underlying C₂.proj).obj Δ :=
  SymmetricMonoidalSanity.app_mem_underlying hF hx

/-- The symmetric monoidal functors are the vertices of the simplicial set of symmetric
monoidal functors. -/
theorem homVertexEquiv_mem_funTensor_iff (F : C₁.total ⟶ C₂.total) :
    homVertexEquiv C₁.total C₂.total F ∈ (FunTensor C₁.proj C₂.proj).obj _ ↔
      C₁.IsSymmetricMonoidalFunctor C₂ F :=
  SymmetricMonoidalSanity.vertex_mem_funTensor_iff C₁.proj C₂.proj F

end General

/-! ### Partial orders with finite joins -/

section Join

variable {L L' : Type w} [SemilatticeSup L] [OrderBot L] [SemilatticeSup L'] [OrderBot L']

/-- Between partial orders with finite joins as tensor products, the functor of a monotone
map is a symmetric monoidal functor exactly when the map preserves the least element, the
unit, and the joins of two elements, the tensor products. -/
theorem isSymmetricMonoidalFunctor_mapMonotone_iff (φ : L →o L') :
    (of (JoinFam.proj L)).IsSymmetricMonoidalFunctor (of (JoinFam.proj L'))
        (nerveMap (JoinFam.mapMonotone φ)) ↔
      φ ⊥ = ⊥ ∧ ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y :=
  JoinFam.isSymMonFunctor_nerveMap_mapMonotone_iff φ

end Join

/-- The constant map `0` of the natural numbers, with the maximum as tensor product, gives a
symmetric monoidal functor, although it forgets the order. -/
theorem isSymmetricMonoidalFunctor_const_zero :
    (of (JoinFam.proj ℕ)).IsSymmetricMonoidalFunctor (of (JoinFam.proj ℕ))
      (nerveMap (JoinFam.mapMonotone (OrderHom.const ℕ (0 : ℕ)))) :=
  (isSymmetricMonoidalFunctor_mapMonotone_iff _).2 ⟨rfl, fun _ _ => rfl⟩

/-- The constant map `1` of the natural numbers, with the maximum as tensor product, gives a
map over the nerve of pointed finite sets that is not a symmetric monoidal functor: it
preserves the tensor products and not the unit `0`. -/
theorem not_isSymmetricMonoidalFunctor_const_one :
    ¬ (of (JoinFam.proj ℕ)).IsSymmetricMonoidalFunctor (of (JoinFam.proj ℕ))
      (nerveMap (JoinFam.mapMonotone (OrderHom.const ℕ (1 : ℕ)))) :=
  fun h => absurd ((isSymmetricMonoidalFunctor_mapMonotone_iff _).1 h).1 (by decide)

/-- The conjunction of two propositions gives a map over the nerve of pointed finite sets,
from the pairs of propositions to the propositions with disjunction as tensor products, that
is not a symmetric monoidal functor: it preserves the unit and not the tensor products. -/
theorem not_isSymmetricMonoidalFunctor_andHom :
    nerveMap (JoinFam.mapMonotone JoinFam.andHom) ≫ JoinFam.proj Prop =
        JoinFam.proj (Prop × Prop) ∧
      ¬ (of (JoinFam.proj (Prop × Prop))).IsSymmetricMonoidalFunctor (of (JoinFam.proj Prop))
        (nerveMap (JoinFam.mapMonotone JoinFam.andHom)) :=
  ⟨rfl, fun h => JoinFam.andHom_sup_ne
    (((isSymmetricMonoidalFunctor_mapMonotone_iff _).1 h).2 _ _)⟩

/-! ### Monoids, truth values and the unit -/

/-- A homomorphism of commutative monoids gives a symmetric monoidal functor between their
symmetric monoidal infinity-categories. -/
theorem isSymmetricMonoidalFunctor_monoidHom {M N : Type u} [CommMonoid M] [CommMonoid N]
    (f : M →* N) :
    (SymmetricMonoidalInfinityCategorySanity.ofCommMonoid M).IsSymmetricMonoidalFunctor
      (SymmetricMonoidalInfinityCategorySanity.ofCommMonoid N)
      (nerveMap (CategoryOfElements.map (SymmetricMonoidalSanity.monoidFunctorMap f))) :=
  SymmetricMonoidalSanity.isSymMonFunctor_monoidHom f

/-- On the truth values, with disjunction as tensor product, the functor that replaces every
member of a family by the false proposition, the unit, is symmetric monoidal, and the functor
that replaces every member by the true proposition is not. -/
theorem isSymmetricMonoidalFunctor_constFamily_iff (P : Prop) :
    SymmetricMonoidalInfinityCategorySanity.truthValues.{u}.IsSymmetricMonoidalFunctor
        SymmetricMonoidalInfinityCategorySanity.truthValues
        (nerveMap (SymmetricMonoidalSanity.constFamily P)) ↔ ¬ P := by
  by_cases hP : P
  · have h1 : P = True := propext ⟨fun _ => trivial, fun _ => hP⟩
    subst h1
    exact ⟨fun h => absurd h SymmetricMonoidalSanity.not_isSymMonFunctor_nerveMap_constFamily_true,
      fun h => absurd trivial h⟩
  · have h1 : P = False := propext ⟨hP, False.elim⟩
    subst h1
    exact ⟨fun _ => hP, fun _ => SymmetricMonoidalSanity.isSymMonFunctor_nerveMap_constFamily_false⟩

/-- The only symmetric monoidal functor from the unit symmetric monoidal infinity-category to
itself is the identity. -/
theorem isSymmetricMonoidalFunctor_unit_iff (F : NFin.{u} ⟶ NFin.{u}) :
    SymmetricMonoidalInfinityCategorySanity.unit.{u}.IsSymmetricMonoidalFunctor
        SymmetricMonoidalInfinityCategorySanity.unit F ↔ F = 𝟙 NFin.{u} :=
  SymmetricMonoidalSanity.isSymMonFunctor_id_id_iff F

end SymmetricMonoidalInfinityCategory

end InfinityCat
