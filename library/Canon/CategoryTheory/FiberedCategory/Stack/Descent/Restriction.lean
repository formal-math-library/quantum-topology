import Canon.ClassicalLanglands.AlgebraicStack

/-!
# Restriction of cartesian functors to a sieve

For a functor `p` to `𝒮` and an object `S` of `𝒮`, the cartesian functors over `𝒮` from the category
of arrows into `S` are the objects over `S`, each with a choice of its pullbacks. The cartesian
functors from a sieve on `S` are the descent data relative to the sieve.

## Main definitions

* `ComplementaryLemmas.cartesianFunctors`: the cartesian functors from a category over `𝒮`, all of whose
  arrows are cartesian.
* `ComplementaryLemmas.restrictToSieve`: restriction of these functors from the category of arrows into `S`
  to a sieve on `S`.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory

namespace ComplementaryLemmas

variable {𝒮 : Type u₁} {𝒳 : Type u₂} [Category.{v₁} 𝒮] [Category.{v₂} 𝒳]

/-- The functors over `𝒮` from `𝒜` to the source of `p` that send every arrow to a strongly
cartesian one. If all arrows of `𝒜` are cartesian, as for a sieve, these are the cartesian
functors. -/
def cartesianFunctors (𝒜 : BasedCategory.{v₃, u₃} 𝒮) (p : 𝒳 ⥤ 𝒮) :
    ObjectProperty (BasedFunctor 𝒜 (BasedCategory.ofFunctor p)) :=
  fun F => ∀ ⦃a b : 𝒜.obj⦄ (g : a ⟶ b), p.IsStronglyCartesian (p.map (F.map g)) (F.map g)

/-- Restriction of cartesian functors from the category of all arrows into `S` to a sieve on `S`. -/
def restrictToSieve (p : 𝒳 ⥤ 𝒮) {S : 𝒮} (R : Sieve S) :
    (cartesianFunctors (BasedCategory.ofFunctor (Over.forget S)) p).FullSubcategory ⥤
      (cartesianFunctors (Functor.sieveBasedCategory R) p).FullSubcategory :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ p.restrictionFunctor R)
    fun F _ _ _ => F.property _

end ComplementaryLemmas
