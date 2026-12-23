/-
The one-object bicategory of an algebra and the pseudofunctor of a multiplicative map.
-/
import Canon.Lemmas.Bicategory.Examples
import Mathlib.Algebra.Algebra.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Scalars and multiplicative maps on the one-object bicategories of rings

The 2-morphisms of `RingBicat R` are the elements of the commutative ring `R`. When `R` is an
algebra over `k`, its category of 1-morphisms is linear over `k`. A multiplicative map from `R` to
`S`, additive or not, gives a pseudofunctor from `RingBicat R` to `RingBicat S`.

## Main definitions

* `CategoryTheory.Bicategory.RingBicat.algebraLinear`: the scalars.
* `CategoryTheory.Bicategory.RingBicat.ofMonoidHom`: the pseudofunctor.
-/

universe u v w

namespace CategoryTheory.Bicategory.RingBicat

/-- For an algebra `R` over `k` the categories of 1-morphisms of `RingBicat R` are linear over
`k`. -/
@[instance_reducible]
def algebraLinear (k : Type w) [CommRing k] {R : Type u} [CommRing R] [Algebra k R]
    (a b : RingBicat R) : Linear k (a ⟶ b) where
  homModule _ _ := (inferInstance : Module k R)
  smul_comp _ _ _ r x y := smul_mul_assoc r (x : R) y
  comp_smul _ _ _ x r y := mul_smul_comm r (x : R) y

/-- The pseudofunctor of a multiplicative map, which it applies to the 2-morphisms. -/
def ofMonoidHom {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →* S) :
    Pseudofunctor (RingBicat R) (RingBicat S) where
  obj _ := star S
  map _ := one S
  map₂ η := cell (φ η)
  map₂_id _ := φ.map_one
  map₂_comp η θ := φ.map_mul η θ
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left _ _ _ η := ((one_mul (φ η * 1)).trans (mul_one (φ η))).symm
  map₂_whisker_right η _ := ((one_mul (φ η * 1)).trans (mul_one (φ η))).symm
  map₂_associator _ _ _ := φ.map_one.trans
    (show (1 : S) = 1 * (1 * (1 * (1 * 1))) by simp only [mul_one])
  map₂_left_unitor _ := φ.map_one.trans (show (1 : S) = 1 * (1 * 1) by simp only [mul_one])
  map₂_right_unitor _ := φ.map_one.trans (show (1 : S) = 1 * (1 * 1) by simp only [mul_one])

end CategoryTheory.Bicategory.RingBicat
