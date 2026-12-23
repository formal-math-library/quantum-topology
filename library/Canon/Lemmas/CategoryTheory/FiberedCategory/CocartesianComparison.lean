import Mathlib.CategoryTheory.FiberedCategory.Cocartesian
import Mathlib.CategoryTheory.NatIso

/-!
# Comparison of functorial cocartesian lifts

Two natural families of strongly cocartesian arrows over the same arrows of the base, from
functors that are identified over the identities, have identified targets, compatibly and
naturally.

## Main results

* `CategoryTheory.Functor.exists_natIso_of_isStronglyCocartesian`
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒳 : Type u₂} [Category.{v₂} 𝒳] (π : 𝒳 ⥤ 𝒮)
  {C : Type u₃} [Category.{v₃} C] {P Q : C ⥤ 𝒮} (θ : P ⟶ Q) {A A' B B' : C ⥤ 𝒳}

/-- **Comparison of the targets of functorial cocartesian lifts.** -/
theorem exists_natIso_of_isStronglyCocartesian (ε : A ≅ B)
    (hε : ∀ c, π.IsHomLift (𝟙 (P.obj c)) (ε.hom.app c)) (a : A ⟶ A') (b : B ⟶ B')
    (ha : ∀ c, π.IsStronglyCocartesian (θ.app c) (a.app c))
    (hb : ∀ c, π.IsStronglyCocartesian (θ.app c) (b.app c))
    (hA : ∀ {c c' : C} (f : c ⟶ c'), π.IsHomLift (Q.map f) (A'.map f))
    (hB : ∀ {c c' : C} (f : c ⟶ c'), π.IsHomLift (Q.map f) (B'.map f)) :
    ∃ ν : A' ≅ B', a ≫ ν.hom = ε.hom ≫ b ∧ ∀ c, π.IsHomLift (𝟙 (Q.obj c)) (ν.hom.app c) := by
  have hbc : ∀ c, π.IsCocartesian (θ.app c) (ε.hom.app c ≫ b.app c) := fun c => by
    have : π.IsHomLift (𝟙 (P.obj c)) (ε.app c).hom := hε c
    have := hb c
    exact IsCocartesian.of_iso_comp π (θ.app c) (b.app c) (φ' := ε.app c)
  have hac : ∀ c, π.IsCocartesian (θ.app c) (a.app c) := fun c => by
    have := ha c
    infer_instance
  have hex : ∀ c, ∃ ν : A'.obj c ≅ B'.obj c, π.IsHomLift (𝟙 (Q.obj c)) ν.hom ∧
      a.app c ≫ ν.hom = ε.hom.app c ≫ b.app c := fun c => by
    have := hac c
    have := hbc c
    exact ⟨IsCocartesian.codomainUniqueUpToIso π (θ.app c) (a.app c) (ε.hom.app c ≫ b.app c),
      IsCocartesian.map_isHomLift π (θ.app c) (a.app c) _,
      IsCocartesian.fac π (θ.app c) (a.app c) _⟩
  choose ν hν hfac using hex
  refine ⟨NatIso.ofComponents ν fun {c c'} f => ?_,
    NatTrans.ext (funext fun c => hfac c), hν⟩
  have := ha c
  have := hA f
  have := hB f
  have := hν c
  have := hν c'
  have h₁ : π.IsHomLift (Q.map f) (A'.map f ≫ (ν c').hom) :=
    IsHomLift.comp_lift_id_right π (Q.map f) (A'.map f) (ν c').hom
  have h₂ : π.IsHomLift (Q.map f) ((ν c).hom ≫ B'.map f) :=
    IsHomLift.comp_lift_id_left π (Q.map f) (B'.map f) (ν c).hom
  refine IsStronglyCocartesian.ext π (θ.app c) (a.app c) (Q.map f) ?_
  rw [← Category.assoc, ← a.naturality f, Category.assoc, hfac c', ← Category.assoc,
    ε.hom.naturality f, Category.assoc, b.naturality f, reassoc_of% (hfac c)]

end CategoryTheory.Functor
