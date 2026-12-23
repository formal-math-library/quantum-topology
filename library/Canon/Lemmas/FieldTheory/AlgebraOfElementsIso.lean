/-
Prefactorization algebras of the same elements.
-/
import Canon.FieldTheory.WeissDescent

/-!
# Prefactorization algebras of the same elements

## Main results

* `PrefactorizationAlgebra.IsAlgebraOfElements.iff_exists_equiv`: the algebras of given elements are
  those isomorphic to one of them, compatibly with the maps to the module of the elements.
-/

open TopologicalSpace

universe u v v' w

namespace PrefactorizationAlgebra

variable {R : Type*} [CommRing R] {X : Type w} [TopologicalSpace X] {V : Type u} [AddCommGroup V]
  [Module R V] {F : PrefactorizationAlgebra.{v} R X} {F' : PrefactorizationAlgebra.{v'} R X}
  {e : ∀ U p, (F.obj U).X p →ₗ[R] V} {e' : ∀ U p, (F'.obj U).X p →ₗ[R] V}
  {S : Opens X → ℤ → Set V} {one : V} {mul : V → V → V} {d : V → V}

/-- **The elements determine the algebra.**  A prefactorization algebra with maps to the module is
the algebra of the same elements as `F` exactly when it is isomorphic to `F` over the module: by
linear bijections that commute with the maps to the module, the differentials, the extensions and
the products, and take the unit to the unit. -/
theorem IsAlgebraOfElements.iff_exists_equiv (hF : F.IsAlgebraOfElements e S one mul d) :
    F'.IsAlgebraOfElements e' S one mul d ↔ ∃ φ : ∀ U p, (F.obj U).X p ≃ₗ[R] (F'.obj U).X p,
      (∀ U p a, e' U p (φ U p a) = e U p a) ∧
      (∀ U p a, φ U (p + 1) ((F.obj U).d p (p + 1) a) = (F'.obj U).d p (p + 1) (φ U p a)) ∧
      (∀ {U W : Opens X} (h : U ≤ W) p a,
        φ W p ((F.extend h).f p a) = (F'.extend h).f p (φ U p a)) ∧
      (∀ {U U' W : Opens X} (hU : U ≤ W) (hU' : U' ≤ W) (h : Disjoint U U') {p q r : ℤ}
        (hr : p + q = r) (a : (F.obj U).X p) (b : (F.obj U').X q),
        φ W r (F.mul hU hU' h hr a b) = F'.mul hU hU' h hr (φ U p a) (φ U' q b)) ∧
      φ ⊥ 0 F.one = F'.one := by
  constructor
  · intro hF'
    let φ (U : Opens X) (p : ℤ) : (F.obj U).X p ≃ₗ[R] (F'.obj U).X p :=
      (LinearEquiv.ofInjective (e U p) (hF.injective U p)).trans <|
        (LinearEquiv.ofEq _ _ <| SetLike.coe_injective <|
          (hF.range_eq U p).trans (hF'.range_eq U p).symm).trans
            (LinearEquiv.ofInjective (e' U p) (hF'.injective U p)).symm
    have he (U : Opens X) (p : ℤ) (a) : e' U p (φ U p a) = e U p a :=
      LinearEquiv.ofInjective_symm_apply (e' U p) (h := hF'.injective U p) _
    refine ⟨φ, he, fun U p a => hF'.injective _ _ ?_, fun h p a => hF'.injective _ _ ?_,
      fun {U U' W} hU hU' h {p q r} hr a b => hF'.injective _ _ ?_, hF'.injective _ _ ?_⟩ <;>
    simp only [he, hF.map_d, hF'.map_d, hF.map_extend, hF'.map_extend, hF.map_mul, hF'.map_mul,
      hF.map_one, hF'.map_one]
  · rintro ⟨φ, he, hd, hext, hmul, hone⟩
    have hs (U : Opens X) (p : ℤ) : e' U p = e U p ∘ₗ (φ U p).symm :=
      LinearMap.ext fun b => by simp [← he]
    refine ⟨fun U p => ?_, fun U p => ?_, fun {U W} h p b => ?_, fun U p b => ?_,
      fun {U U' W} hU hU' h {p q r} hr a b => ?_, ?_⟩
    · rw [hs, LinearMap.coe_comp]
      exact (hF.injective U p).comp (φ U p).symm.injective
    · rw [hs, LinearMap.coe_comp, ← hF.range_eq]
      exact (φ U p).symm.surjective.range_comp _
    · obtain ⟨a, rfl⟩ := (φ U p).surjective b
      rw [← hext, he, he, hF.map_extend]
    · obtain ⟨a, rfl⟩ := (φ U p).surjective b
      rw [← hd, he, he, hF.map_d]
    · obtain ⟨a, rfl⟩ := (φ _ p).surjective a
      obtain ⟨b, rfl⟩ := (φ _ q).surjective b
      rw [← hmul, he, he, he, hF.map_mul]
    · rw [← hone, he, hF.map_one]

end PrefactorizationAlgebra
