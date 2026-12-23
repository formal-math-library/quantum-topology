/-
Descent data on the empty sieve.
-/
import Canon.CategoryTheory.FiberedCategory.Stack.Descent.Restriction

/-!
# Descent data on the empty sieve

All descent data on the empty sieve are uniquely isomorphic. So restriction to the empty sieve on
`D` is faithful, full or essentially surjective according to the number of arrows between the
objects over `D`, and of these objects.

## Main results

* `ComplementaryLemmas.StackDescent.full_restrictToSieve_bot`,
  `ComplementaryLemmas.StackDescent.subsingleton_hom_of_faithful`,
  `ComplementaryLemmas.StackDescent.essSurj_restrictToSieve_bot`: the three properties of restriction to
  the empty sieve.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Functor

namespace ComplementaryLemmas.StackDescent

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳] {p : 𝒳 ⥤ 𝒮} {D : 𝒮}

/-- Between two descent data on the empty sieve there is exactly one morphism. -/
theorem nonempty_unique_hom_bot
    (σ τ : (cartesianFunctors (sieveBasedCategory (⊥ : Sieve D)) p).FullSubcategory) :
    Nonempty (Unique (σ ⟶ τ)) :=
  ⟨{ default := ObjectProperty.homMk
      { app := fun Y => Y.property.elim
        naturality := fun Y => Y.property.elim
        isHomLift' := fun Y => Y.property.elim }
     uniq := fun _ => ObjectProperty.hom_ext _
      (BasedNatTrans.ext _ _ (NatTrans.ext (funext fun Y => Y.property.elim))) }⟩

/-- Restriction to the empty sieve is essentially surjective if there is an object over `D` with
its pullbacks. -/
theorem essSurj_restrictToSieve_bot
    (σ : (cartesianFunctors (BasedCategory.ofFunctor (Over.forget D)) p).FullSubcategory) :
    (restrictToSieve p (⊥ : Sieve D)).EssSurj where
  mem_essImage τ := by
    have h := fun σ τ => (nonempty_unique_hom_bot (p := p) (D := D) σ τ).some
    exact ⟨σ, ⟨(h _ _).default, (h _ _).default, ((h _ _).uniq _).trans ((h _ _).uniq _).symm,
      ((h _ _).uniq _).trans ((h _ _).uniq _).symm⟩⟩

/-- Restriction to the empty sieve is full if any two objects over `D` are joined by an arrow. -/
theorem full_restrictToSieve_bot
    (h : ∀ σ τ : (cartesianFunctors (BasedCategory.ofFunctor (Over.forget D)) p).FullSubcategory,
      Nonempty (σ ⟶ τ)) :
    (restrictToSieve p (⊥ : Sieve D)).Full where
  map_surjective {σ τ} β := by
    obtain ⟨u⟩ := nonempty_unique_hom_bot ((restrictToSieve p ⊥).obj σ)
      ((restrictToSieve p ⊥).obj τ)
    exact ⟨(h σ τ).some, (u.uniq _).trans (u.uniq β).symm⟩

/-- If restriction to the empty sieve is faithful, then any two arrows over the identity of `D`
between the same objects are equal. -/
theorem subsingleton_hom_of_faithful [h : (restrictToSieve p (⊥ : Sieve D)).Faithful]
    (σ τ : (cartesianFunctors (BasedCategory.ofFunctor (Over.forget D)) p).FullSubcategory) :
    Subsingleton (σ ⟶ τ) := by
  obtain ⟨u⟩ := nonempty_unique_hom_bot ((restrictToSieve p ⊥).obj σ) ((restrictToSieve p ⊥).obj τ)
  exact ⟨fun α β => h.map_injective ((u.uniq _).trans (u.uniq _).symm)⟩

section Point

variable {𝒜 : BasedCategory.{v₃, u₃} (Discrete PUnit.{1})}

/-- Every arrow of a category over the point lies over every arrow of the point. -/
theorem isHomLift_star {R S : Discrete PUnit.{1}} (f : R ⟶ S) {x y : 𝒳} (φ : x ⟶ y) :
    (Functor.star 𝒳).IsHomLift f φ :=
  IsHomLift.of_fac _ _ _ rfl rfl (Subsingleton.elim _ _)

/-- Every category over the point is fibred. -/
theorem isFibered_star : (Functor.star 𝒳 : 𝒳 ⥤ Discrete PUnit.{1}).IsFibered :=
  IsFibered.of_exists_isStronglyCartesian fun x _ f =>
    have := isHomLift_star f (𝟙 x)
    ⟨x, 𝟙 x, IsStronglyCartesian.of_isIso (Functor.star 𝒳) f (𝟙 x)⟩

/-- An object of a category over the point, as a cartesian functor. -/
def constant (𝒜 : BasedCategory.{v₃, u₃} (Discrete PUnit.{1})) (x : 𝒳) :
    (cartesianFunctors 𝒜 (Functor.star 𝒳)).FullSubcategory :=
  ⟨{ toFunctor := (Functor.const _).obj x, w := Functor.punit_ext' _ _ },
    fun _ _ _ =>
      have := isHomLift_star ((Functor.star 𝒳).map (𝟙 x)) (𝟙 x)
      IsStronglyCartesian.of_isIso (Functor.star 𝒳) ((Functor.star 𝒳).map (𝟙 x)) (𝟙 x)⟩

/-- An arrow of a category over the point, as a morphism of cartesian functors. -/
def constantMap (𝒜 : BasedCategory.{v₃, u₃} (Discrete PUnit.{1})) {x y : 𝒳} (φ : x ⟶ y) :
    constant 𝒜 x ⟶ constant 𝒜 y :=
  ObjectProperty.homMk
    { toNatTrans := (Functor.const _).map φ
      isHomLift' := fun _ => isHomLift_star _ φ }

/-- Over the point a sieve is empty or contains all arrows. -/
theorem eq_bot_or_eq_top {D : Discrete PUnit.{1}} (R : Sieve D) : R = ⊥ ∨ R = ⊤ := by
  by_cases h : R (𝟙 D)
  · exact .inr (Sieve.id_mem_iff_eq_top.1 h)
  · refine .inl (eq_bot_iff.2 fun Y g hg => h ?_)
    rw [Subsingleton.elim (𝟙 D) (eqToHom (Subsingleton.elim _ _) ≫ g)]
    exact R.downward_closed hg _

end Point

end ComplementaryLemmas.StackDescent
