import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Canon.DrinfeldCategory.Monoidal
import Canon.Lemmas.DrinfeldCategory.Hexagon

/-!
# The braided monoidal category of a series with the pentagon and hexagon relations

The monoidal category of topologically free `g`-modules of an invertible invariant series of the
third tensor power of `U(g)` with the pentagon relation and the counit condition is braided when
the hexagon relations for `exp(ℏ t / 2)` hold as well.

## Main definitions

* `TopologicallyFreeLieModule.braidedOfHexagon`: the braiding of
  `TopologicallyFreeLieModule.monoidalOfPentagon`.
-/

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

namespace TopologicallyFreeLieModule

open UniversalEnvelopingAlgebra

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

variable [Algebra ℚ k]

/-- The braiding of the monoidal category of a series `Φ` by the braiding morphisms of an
invariant tensor `t`, when `Φ` and its inverse `Ψ` satisfy the two hexagon relations. -/
@[instance_reducible]
noncomputable def braidedOfHexagon {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
    {Φ Ψ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)} (h₁ : IsUnit Φ)
    (h₂ : ∀ n, PowerSeries.coeff n Φ ∈ UniversalEnvelopingAlgebra.invariants k g 3)
    (hp : PowerSeries.map (legs k g (Fin.succEmb 3)).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom Φ =
      PowerSeries.map (comulAt k g 2).toRingHom Φ * PowerSeries.map (comulAt k g 0).toRingHom Φ)
    (hc : PowerSeries.map (counitAt k g 1).toRingHom Φ = 1)
    (hΦΨ : Φ * Ψ = 1) (hΨΦ : Ψ * Φ = 1)
    (hf : PowerSeries.map
          (tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
        PowerSeries.map
          (tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3))).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t))
    (hr : PowerSeries.map
          (tensorPowerMap k g (![some 1, some 2, some 0] : Fin 3 → Option (Fin 3))).toRingHom Ψ *
        PowerSeries.map (comulAt k g 0).toRingHom (expHalf k g t) * Ψ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
        PowerSeries.map
          (tensorPowerMap k g (![some 0, some 2, some 1] : Fin 3 → Option (Fin 3))).toRingHom Ψ *
        PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (expHalf k g t)) :
    @BraidedCategory (TopologicallyFreeLieModule k g) _ (monoidalOfPentagon h₁ h₂ hp hc) :=
  letI := monoidalOfPentagon h₁ h₂ hp hc
  { braiding := fun X Y => braidIso t X Y
    braiding_naturality_right := fun X {Y Z} f => Subtype.ext <| by
      change FormalHom.comp (braidSeries t X Z) (FormalHom.lTensor X.V f.1) =
        FormalHom.comp (FormalHom.rTensor X.V f.1) (braidSeries t X Y)
      exact braidSeries_comp_lTensor t X f.2
    braiding_naturality_left := fun {X Y} f Z => Subtype.ext <| by
      change FormalHom.comp (braidSeries t Y Z) (FormalHom.rTensor Z.V f.1) =
        FormalHom.comp (FormalHom.lTensor Z.V f.1) (braidSeries t X Z)
      exact braidSeries_comp_rTensor t f.2 Z
    hexagon_forward := fun X Y Z => Subtype.ext <| by
      change FormalHom.comp
          (FormalHom.comp (assocSeries Φ Y Z X) (braidSeries t X (tensorObj Y Z)))
          (assocSeries Φ X Y Z) =
        FormalHom.comp
          (FormalHom.comp (FormalHom.lTensor Y.V (braidSeries t X Z)) (assocSeries Φ Y X Z))
          (FormalHom.rTensor Z.V (braidSeries t X Y))
      exact (hexagon_forward_iff ht h₁ h₂ X Y Z).2 (by rw [hf])
    hexagon_reverse := fun X Y Z => Subtype.ext <| by
      change FormalHom.comp
          (FormalHom.comp (assocInvSeries Φ Z X Y) (braidSeries t (tensorObj X Y) Z))
          (assocInvSeries Φ X Y Z) =
        FormalHom.comp
          (FormalHom.comp (FormalHom.rTensor Y.V (braidSeries t X Z)) (assocInvSeries Φ X Z Y))
          (FormalHom.lTensor X.V (braidSeries t Y Z))
      exact (hexagon_reverse_iff ht h₂ hΦΨ hΨΦ X Y Z).2 (by rw [hr]) }

end TopologicallyFreeLieModule
