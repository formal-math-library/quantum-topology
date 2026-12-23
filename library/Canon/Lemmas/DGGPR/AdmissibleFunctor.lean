/-
Functors on admissible decorated cobordisms over semisimple and other categories.
-/
import Canon.DGGPR.AdmissibleCobordism
import Canon.DGGPR.CobordismFunctor
import Canon.DGGPR.GraphFunctor

/-!
# Functors on the admissible cobordism category

Over a semisimple category a functor on the admissible cobordism category is one on all decorated
cobordisms, and over any other category one on those with a projectively coloured edge in every
component away from the incoming boundary.

## Main results

* `DGGPR.isAdmissibleFunctor_iff_isGraphFunctor`: semisimple categories.
* `DGGPR.isAdmissibleFunctor_iff_isAdmissibleTQFT`: the others.
-/

open CategoryTheory MonoidalCategory

universe w' w v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {V : Type w}
  [Category.{w'} V] [MonoidalCategory V] [SymmetricCategory V] {obj : DecoratedSurface C → V}
  {map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissibleCobordism → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ V ≅ obj DecoratedSurface.empty}

/-- **Semisimple categories.**  If every object is projective, a functor on the admissible cobordism
category is a functor on all decorated cobordisms. -/
theorem isAdmissibleFunctor_iff_isGraphFunctor (hP : ∀ X : C, Projective X) :
    IsAdmissibleFunctor obj map μ ε ↔ IsGraphFunctor obj (fun M => map M (.inl hP)) μ ε :=
  ⟨fun h => ⟨fun M N X => h.map_comp M N X _ _ _, fun M N X => h.μ_natural M N X _ _ _,
    fun M N => h.map_congr M N _ _, fun S I => h.map_id S I _,
    fun S T U A => h.associativity S T U A _, fun S A => h.left_unitality S A _,
    fun S A => h.right_unitality S A _, fun S T A => h.braided S T A _⟩,
  fun h => ⟨fun M N X _ _ _ => h.map_comp M N X, fun M N X _ _ _ => h.μ_natural M N X,
    fun M N _ _ => h.map_congr M N, fun S I _ => h.map_id S I,
    fun S T U A _ => h.associativity S T U A, fun S A _ => h.left_unitality S A,
    fun S A _ => h.right_unitality S A, fun S T A _ => h.braided S T A⟩⟩

/-- **Other categories.**  If some object is not projective, a functor on the admissible cobordism
category is one on the cobordisms with a projectively coloured edge in every component away from the
incoming boundary. -/
theorem isAdmissibleFunctor_iff_isAdmissibleTQFT (hP : ¬ ∀ X : C, Projective X) :
    IsAdmissibleFunctor obj map μ ε ↔ IsAdmissibleTQFT obj (fun M hM => map M (.inr hM)) μ ε :=
  ⟨fun h => ⟨fun M N X _ _ _ => h.map_comp M N X _ _ _, fun M N X _ _ _ => h.μ_natural M N X _ _ _,
    fun M N _ _ => h.map_congr M N _ _, fun S I _ => h.map_id S I _,
    fun S T U A _ => h.associativity S T U A _, fun S A _ => h.left_unitality S A _,
    fun S A _ => h.right_unitality S A _, fun S T A _ => h.braided S T A _⟩,
  fun h => ⟨
    fun M N X h₁ h₂ h₃ => h.map_comp M N X (h₁.resolve_left hP) (h₂.resolve_left hP)
      (h₃.resolve_left hP),
    fun M N X h₁ h₂ h₃ => h.μ_natural M N X (h₁.resolve_left hP) (h₂.resolve_left hP)
      (h₃.resolve_left hP),
    fun M N h₁ h₂ => h.map_congr M N (h₁.resolve_left hP) (h₂.resolve_left hP),
    fun S I h₁ => h.map_id S I (h₁.resolve_left hP),
    fun S T U A h₁ => h.associativity S T U A (h₁.resolve_left hP),
    fun S A h₁ => h.left_unitality S A (h₁.resolve_left hP),
    fun S A h₁ => h.right_unitality S A (h₁.resolve_left hP),
    fun S T A h₁ => h.braided S T A (h₁.resolve_left hP)⟩⟩

end DGGPR
