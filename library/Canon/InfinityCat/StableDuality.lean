import Canon.InfinityCat.StableTensorProduct
import Canon.InfinityCat.TensoredMappingObject

/-!
# Duality of presentable stable infinity-categories

Presentable stable infinity-categories have a tensor product with the category `Sp` of spectra as
its unit.  A duality between `C` and `D` is a pairing `C ⊗ D ⟶ Sp` together with an object `u` of
`D ⊗ C`, the value at the sphere of a morphism `Sp ⟶ D ⊗ C`, subject to the two triangle
identities.  These are written with functors of several variables: `(d, c, d') ↦ e (c, d') • d` is
extended along `D × C ⟶ D ⊗ C` to a functor `(D ⊗ C) × D ⟶ D`, and at `u` it has to be the
identity of `D`; likewise for `C`.

## Main definitions

* `InfinityCat.IsStableDuality S e`: the pairing `e` exhibits `C` and `D` as dual to each other.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityFoundations (spectra)

namespace InfinityCat

section Contraction

variable {U D C T : SSet.{u}}

/-- The functor `((d, c), d') ↦ a (e (c, d'), d)`. -/
def contractLeft (a : U ⊗ D ⟶ D) (e : C ⊗ D ⟶ U) : (D ⊗ C) ⊗ D ⟶ D :=
  lift (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ e) (fst _ _ ≫ fst _ _) ≫ a

/-- The functor `((d, c), c') ↦ a (e (c', d), c)`. -/
def contractRight (a : U ⊗ C ⟶ C) (e : C ⊗ D ⟶ U) : (D ⊗ C) ⊗ C ⟶ C :=
  lift (lift (snd _ _) (fst _ _ ≫ fst _ _) ≫ e) (fst _ _ ≫ snd _ _) ≫ a

/-- The object `u` of the target of `P : D × C ⟶ T` and the pairing `e` satisfy both triangle
identities: the two contractions extend along `P` to functors that preserve colimits in each
variable and are naturally equivalent to the identity at `u`. -/
def HasTriangleIdentities (P : D ⊗ C ⟶ T) (aD : U ⊗ D ⟶ D) (aC : U ⊗ C ⟶ C) (e : C ⊗ D ⟶ U)
    (u : T _⦋0⦌) : Prop :=
  (∃ Q : T ⊗ D ⟶ D, PreservesColimitsInEachVariable.{w} Q ∧
      AreNaturallyEquivalent ((P ▷ D) ≫ Q) (contractLeft aD e) ∧
      AreNaturallyEquivalent (lift (SSet.const u) (𝟙 D) ≫ Q) (𝟙 D)) ∧
    ∃ Q : T ⊗ C ⟶ C, PreservesColimitsInEachVariable.{w} Q ∧
      AreNaturallyEquivalent ((P ▷ C) ≫ Q) (contractRight aC e) ∧
      AreNaturallyEquivalent (lift (SSet.const u) (𝟙 C) ≫ Q) (𝟙 C)

end Contraction

/-- Let `C` and `D` be presentable stable infinity-categories and `S` the sphere spectrum.  A
functor `e : C × D ⟶ Sp` *is a duality between `C` and `D`* when it preserves colimits in each
variable, so that it is a morphism `C ⊗ D ⟶ Sp`, and there is an object `u` of the tensor product
`D ⊗ C`, the value at `S` of a morphism `Sp ⟶ D ⊗ C`, such that the two satisfy both triangle
identities up to natural equivalence.  So `e` is a duality exactly when its extension `C ⊗ D ⟶ Sp`
and some functor `Sp ⟶ D ⊗ C` that preserves colimits have composites `C ⟶ C ⊗ D ⊗ C ⟶ C` and
`D ⟶ D ⊗ C ⊗ D ⟶ D` equivalent to the identities:
`InfinityCat.isStableDuality_iff_exists_isDualityDatum`.

See more: gaitsgory-rozenblyum-vol1 p.97
Convention: cocomplete means presentable, as on GR p.88. A map out of a tensor product is the several-variable functor it classifies, one out of spectra its value at the sphere; one tensor product is asked, all being equivalent -/
def IsStableDuality {C D : SSet.{w + 1}} (S : spectra.{w} _⦋0⦌) (e : C ⊗ D ⟶ spectra.{w}) :
    Prop :=
  PreservesColimitsInEachVariable.{w} e ∧
    ∃ (T : SSet.{w + 1}) (P : D ⊗ C ⟶ T) (aD : spectra.{w} ⊗ D ⟶ D) (ηD : D ⊗ Δ[1] ⟶ D)
      (aC : spectra.{w} ⊗ C ⟶ C) (ηC : C ⊗ Δ[1] ⟶ C) (u : T _⦋0⦌),
      IsStableTensorProduct.{w} P ∧ IsUnitor.{w} S aD ηD ∧ IsUnitor.{w} S aC ηC ∧
        HasTriangleIdentities.{w} P aD aC e u

end InfinityCat
