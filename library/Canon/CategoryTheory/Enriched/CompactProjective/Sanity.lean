/-
Tests for compact projective objects of an enriched category.
-/
import Canon.CategoryTheory.Enriched.CompactProjective
import Canon.Lemmas.ComplementaryLemmas.CompactProjective.FreeLinear
import Canon.Lemmas.ComplementaryLemmas.CompactProjective.Ordinary
import Canon.Lemmas.ComplementaryLemmas.CompactProjective.VectorSpace
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Tests for compact projective objects

* In a closed symmetric monoidal category, enriched over itself, the compact projective objects are
  the objects with a dual. So the unit is one, and among the vector spaces over a field they are the
  spaces of finite dimension.
* In an ordinary category, enriched over the sets, they are the objects out of which the hom-functor
  preserves colimits.
* The enriched hom-functor out of a compact projective object preserves copowers. There is an object
  out of which it preserves the colimits of all diagrams and not the copowers.
-/

namespace CategoryTheory.Enriched

universe w u u₁

open Limits MonoidalCategory Opposite ComplementaryLemmas.CompactProjective ComplementaryLemmas.Copower

section Self

attribute [local instance] MonoidalClosed.enrichedCategorySelf

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V] [SymmetricCategory V]

/-- In a closed symmetric monoidal category, enriched over itself, the compact projective objects
are the objects with a dual. -/
theorem isCompactProjective_self_iff (x : V) :
    IsCompactProjective V x ↔ Nonempty (HasLeftDual x) :=
  preservesWeightedColimits_iff_hasLeftDual x

/-- The unit object is compact projective. -/
theorem isCompactProjective_tensorUnit : IsCompactProjective V (𝟙_ V) :=
  (isCompactProjective_self_iff _).2 ⟨inferInstance⟩

/-- A vector space is compact projective exactly if it has finite dimension. -/
theorem isCompactProjective_moduleCat_iff_finite (k : Type u) [Field k] (M : ModuleCat.{u} k) :
    IsCompactProjective (ModuleCat.{u} k) M ↔ Module.Finite k M :=
  preservesWeightedColimits_iff_finite M

/-- The one-point set is compact projective. -/
theorem isCompactProjective_punit : IsCompactProjective (Type w) (PUnit : Type w) :=
  isCompactProjective_tensorUnit

/-- The empty set is not compact projective. -/
theorem not_isCompactProjective_pempty : ¬ IsCompactProjective (Type w) (PEmpty : Type w) := by
  rw [isCompactProjective_self_iff]
  rintro ⟨⟨d, _⟩⟩
  exact PEmpty.elim (η_ d (PEmpty : Type w) PUnit.unit).2

/-- The enriched hom-functor out of a compact projective object preserves copowers: if `t` is the
copower of `y` by `v`, then composition is an isomorphism from `X(x, y) ⊗ v` to `X(x, t)`. -/
theorem isIso_of_isCompactProjective {X : Type u₁} [EnrichedCategory V X] {x y t : X} {v : V}
    (h : IsCompactProjective V x) (e : v ⟶ (y ⟶[V] t)) (ht : IsTensor v y t e) :
    IsIso ((x ⟶[V] y) ◁ e ≫ eComp V x y t) :=
  isIso_of_preservesWeightedColimits h e ht

/-- The sets of natural numbers are a closed symmetric monoidal category with the inclusions as
arrows and the set of sums as tensor product. The enriched hom-functor out of the set `{1}`
preserves the colimits of all diagrams, and yet `{1}` is not compact projective, because copowers
are not preserved. -/
theorem preservesColimits_and_not_isCompactProjective :
    PreservesColimitsOfSize.{0, 0}
        (closedEnrichedCoyoneda NatSet (NatSet.mk fun n => n = 1)).forget ∧
      ¬ IsCompactProjective NatSet (NatSet.mk fun n => n = 1) := by
  refine ⟨⟨fun {J _} => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩, not_preservesWeightedColimits_one⟩
  let U : Cocone K :=
    { pt := ForgetEnrichment.of NatSet
        (NatSet.mk fun m => ∃ j, m ∈ ForgetEnrichment.to NatSet (K.obj j))
      ι := { app j := ForgetEnrichment.homOf NatSet (homOfLE (by
               rintro _ rfl m hm
               exact ⟨j, hm⟩))
             naturality _ _ _ := NatSet.hom_eq _ _ } }
  exact
    { desc s := ForgetEnrichment.homOf NatSet (homOfLE (by
        rintro _ rfl m hm
        obtain ⟨j, hj⟩ := leOfHom (ForgetEnrichment.homTo NatSet (hc.desc U)) rfl _ (hm 1 rfl)
        refine leOfHom (ForgetEnrichment.homTo NatSet (s.ι.app j)) rfl _ ?_
        rintro _ rfl
        exact hj))
      fac _ _ := NatSet.hom_eq _ _
      uniq _ _ _ := NatSet.hom_eq _ _ }

end Self

section Ordinary

attribute [local instance 10] enrichedCategoryTypeOfCategory

/-- An object of an ordinary category, enriched over the sets, is compact projective exactly if the
hom-functor out of it preserves small colimits. -/
theorem isCompactProjective_type_iff {X : Type u} [Category.{w} X] (x : X) :
    IsCompactProjective (Type w) x ↔ PreservesColimitsOfSize.{w, w} (coyoneda.obj (op x)) :=
  preservesWeightedColimits_iff_preservesColimits x

/-- Representable presheaves of sets are compact projective. -/
theorem isCompactProjective_yoneda {D : Type w} [SmallCategory D] (d : D) :
    IsCompactProjective (Type w) (yoneda.obj d) := by
  rw [isCompactProjective_type_iff]
  have e : coyoneda.obj (op (yoneda.obj d)) ≅ (evaluation Dᵒᵖ (Type w)).obj (op d) :=
    NatIso.ofComponents (fun F => (yonedaEquiv (X := d) (F := F)).toIso) fun α => by
      ext f
      exact yonedaEquiv_comp f α
  exact preservesColimits_of_natIso e.symm

end Ordinary

section Linear

attribute [local instance 10] linearEnrichment

/-- For a cocomplete linear category over a field, enriched over the vector spaces by its linear
structure, this is the notion `PrTensor.IsCompactProjective`. -/
theorem isCompactProjective_iff_prTensor {k : Type u} [Field k] {C : Type (u + 1)} [Category.{u} C]
    [Preadditive C] [Linear k C] [HasColimitsOfSize.{u, u} C] (x : C) :
    IsCompactProjective (ModuleCat.{u} k) x ↔ PrTensor.IsCompactProjective k x :=
  preservesWeightedColimits_iff_isCompactProjective x

end Linear

end CategoryTheory.Enriched
