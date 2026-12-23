/-
Restriction to sieves for categories fibred in groupoids, the identity functor and the top sieve.
-/
import Canon.CategoryTheory.FiberedCategory.Stack.Descent.Restriction

/-!
# Restriction to sieves in special cases

For a category fibred in groupoids every functor over the base is cartesian, so restriction of
cartesian functors to a sieve is restriction of all functors over the base.  For the identity
functor of any category there is exactly one functor over the base from each category over it, so
restriction to a sieve is always an equivalence.  So is restriction to the sieve of all arrows, for
every functor.

## Main results

* `ComplementaryLemmas.StackDescent.isEquivalence_restrictToSieve_iff`: categories fibred in groupoids.
* `ComplementaryLemmas.StackDescent.isEquivalence_restrictToSieve_id`: the identity functor.
* `ComplementaryLemmas.StackDescent.isEquivalence_restrictToSieve_top`: the sieve of all arrows.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Functor

namespace ComplementaryLemmas.StackDescent

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

/-- For a category fibred in groupoids every functor over the base is cartesian. -/
theorem isEquivalence_ι_cartesianFunctors (𝒜 : BasedCategory.{v₃, u₃} 𝒮) (p : 𝒳 ⥤ 𝒮)
    [p.IsFiberedInGroupoids] : (cartesianFunctors 𝒜 p).ι.IsEquivalence where
  essSurj := ⟨fun F =>
    ⟨⟨F, fun _ _ g => IsFiberedInGroupoids.isStronglyCartesian (p := p) (F.map g)⟩, ⟨Iso.refl _⟩⟩⟩

/-- **For a category fibred in groupoids the two forms of restriction to a sieve agree.** -/
theorem isEquivalence_restrictToSieve_iff (p : 𝒳 ⥤ 𝒮) [p.IsFiberedInGroupoids] {S : 𝒮}
    (R : Sieve S) :
    (restrictToSieve p R).IsEquivalence ↔ (p.restrictionFunctor R).IsEquivalence := by
  have h₁ := isEquivalence_ι_cartesianFunctors (BasedCategory.ofFunctor (Over.forget S)) p
  have h₂ := isEquivalence_ι_cartesianFunctors (sieveBasedCategory R) p
  have h : restrictToSieve p R ⋙ (cartesianFunctors (sieveBasedCategory R) p).ι =
      (cartesianFunctors (BasedCategory.ofFunctor (Over.forget S)) p).ι ⋙
        p.restrictionFunctor R := rfl
  constructor
  · intro h₃
    have : ((cartesianFunctors (BasedCategory.ofFunctor (Over.forget S)) p).ι ⋙
        p.restrictionFunctor R).IsEquivalence := by
      rw [← h]
      infer_instance
    exact isEquivalence_of_comp_left
      (cartesianFunctors (BasedCategory.ofFunctor (Over.forget S)) p).ι (p.restrictionFunctor R)
  · intro h₃
    have : (restrictToSieve p R ⋙
        (cartesianFunctors (sieveBasedCategory R) p).ι).IsEquivalence := by
      rw [h]
      infer_instance
    exact isEquivalence_of_comp_right (restrictToSieve p R)
      (cartesianFunctors (sieveBasedCategory R) p).ι

section Identity

/-- For the identity functor the arrow over a given arrow is unique. -/
theorem eq_of_isHomLift_id {R S : 𝒮} {f : R ⟶ S} {a b : 𝒮} {φ ψ : a ⟶ b}
    (hφ : (𝟭 𝒮).IsHomLift f φ) (hψ : (𝟭 𝒮).IsHomLift f ψ) : φ = ψ :=
  (IsHomLift.fac' (𝟭 𝒮) f φ).trans (IsHomLift.fac' (𝟭 𝒮) f ψ).symm

/-- For the identity functor every arrow is strongly cartesian. -/
theorem isStronglyCartesian_id {a b : 𝒮} (φ : a ⟶ b) :
    (𝟭 𝒮).IsStronglyCartesian ((𝟭 𝒮).map φ) φ where
  universal_property' {a'} g φ' hφ' := by
    refine ⟨g, ⟨IsHomLift.map (𝟭 𝒮) g, eq_of_isHomLift_id ?_ hφ'⟩, fun χ hχ =>
      eq_of_isHomLift_id hχ.1 (IsHomLift.map (𝟭 𝒮) g)⟩
    exact IsHomLift.map (𝟭 𝒮) (g ≫ φ)

variable {𝒜 : BasedCategory.{v₃, u₃} 𝒮}

/-- The projection to the base, as a cartesian functor to the identity functor. -/
def projection (𝒜 : BasedCategory.{v₃, u₃} 𝒮) : (cartesianFunctors 𝒜 (𝟭 𝒮)).FullSubcategory :=
  ⟨{ toFunctor := 𝒜.p, w := rfl }, fun _ _ g => isStronglyCartesian_id (𝒜.p.map g)⟩

/-- There is one cartesian functor to the identity functor. -/
theorem eq_projection (σ : (cartesianFunctors 𝒜 (𝟭 𝒮)).FullSubcategory) : σ = projection 𝒜 := by
  obtain ⟨⟨F, hF⟩, -⟩ := σ
  obtain rfl : F = 𝒜.p := hF
  rfl

/-- There is one morphism between cartesian functors to the identity functor. -/
theorem subsingleton_hom (σ τ : (cartesianFunctors 𝒜 (𝟭 𝒮)).FullSubcategory) :
    Subsingleton (σ ⟶ τ) :=
  ⟨fun α β => ObjectProperty.hom_ext _ (BasedNatTrans.ext _ _ (NatTrans.ext (funext fun Y =>
    eq_of_isHomLift_id (α.hom.isHomLift' Y) (β.hom.isHomLift' Y))))⟩

/-- **For the identity functor restriction to every sieve is an equivalence.** -/
theorem isEquivalence_restrictToSieve_id {S : 𝒮} (R : Sieve S) :
    (restrictToSieve (𝟭 𝒮) R).IsEquivalence where
  faithful := ⟨fun {σ τ _ _} _ => (subsingleton_hom σ τ).elim _ _⟩
  full := ⟨fun {σ τ} β => by
    obtain rfl : σ = τ := (eq_projection σ).trans (eq_projection τ).symm
    exact ⟨𝟙 σ, (subsingleton_hom _ _).elim _ _⟩⟩
  essSurj := ⟨fun σ =>
    ⟨projection _, ⟨eqToIso ((eq_projection _).trans (eq_projection σ).symm)⟩⟩⟩

end Identity

section Top

/-- An arrow to `D`, as an object of the sieve of all arrows. -/
def toTop (D : 𝒮) : BasedFunctor (BasedCategory.ofFunctor (Over.forget D))
    (sieveBasedCategory (⊤ : Sieve D)) where
  toFunctor := ObjectProperty.lift _ (𝟭 (Over D)) fun _ => trivial
  w := rfl

/-- **Restriction to the sieve of all arrows is an equivalence.** -/
theorem isEquivalence_restrictToSieve_top (p : 𝒳 ⥤ 𝒮) (D : 𝒮) :
    (restrictToSieve p (⊤ : Sieve D)).IsEquivalence where
  faithful := ⟨fun h => ObjectProperty.hom_ext _ (BasedNatTrans.ext _ _
    (NatTrans.ext (funext fun Y =>
      congrArg (fun γ => γ.hom.toNatTrans.app ((toTop D).obj Y)) h)))⟩
  full := ⟨fun β => ⟨ObjectProperty.homMk (BasedCategory.whiskerLeft (toTop D) β.hom), rfl⟩⟩
  essSurj := ⟨fun σ => ⟨⟨(toTop D).comp σ.obj, fun _ _ g => σ.property ((toTop D).map g)⟩,
    ⟨Iso.refl _⟩⟩⟩

end Top

end ComplementaryLemmas.StackDescent
